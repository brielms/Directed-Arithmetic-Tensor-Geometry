/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# DATG.Core.SpreadThresholds — Kahn–Kalai Thresholds, Spread Lemmas, and Improved Sunflowers

Purely finite hypergraph, product-measure, LP-duality, spread-lemma, and sunflower engine —
zero `MeasureTheory`, zero Shannon entropy machinery, and zero target-specific specializations.

## Scholarly Attribution
- **Jeff Kahn & Gil Kalai (2007)**, *Thresholds and expectation thresholds*,
  Combin. Probab. Comput. 16(3):495–502.
- **Michel Talagrand (2010)**, *Are many small sets explicitly small?*,
  Proc. 42nd ACM STOC, 13–35 (expectation-threshold and fractional-cover formulations).
- **Keith Frankston, Jeff Kahn, Bhargav Narayanan & Jinyoung Park (2021)**,
  *Thresholds versus fractional expectation-thresholds*, Ann. of Math. (2) 194(2):475–495
  (`arXiv:1910.13433v2`), Proposition 1.5 (LP duality between fractional covers and spread measures).
- **Jinyoung Park & Huy Tuan Pham (2024)**, *A proof of the Kahn–Kalai conjecture*,
  J. Amer. Math. Soc. 37(1):235–243 (`arXiv:2203.17207v2`), Lemma 2.1, Theorem 1.4, and Theorem 1.1.
- **Elchanan Mossel, Jonathan Niles-Weed, Nike Sun & Ilias Zadik (2022)**,
  *A second moment proof of the spread lemma* (`arXiv:2209.11347v2`), Theorem 2.1 (Bayesian-planting
  truncated second-moment coupling) and Theorem 1.2 (constant-probability spread lemma).
- **Ryan Alweiss, Shachar Lovett, Kewen Wu & Jiapeng Zhang (2021)**,
  *Improved bounds for the sunflower lemma*, Ann. of Math. (2) 194(3):795–815 (`arXiv:1908.08483`).
- **Anup Rao (2020)**, *Coding for sunflowers*, Discrete Anal. 2020:2, 8 pp. (`arXiv:1909.04774v2`),
  Lemma 4 (optimal `log(ℓ / δ)` tail dependence for spread measures; presented here directly via
  Gibbs's inequality without binary prefix-free codes).
- **Tolson Bell, Suchakree Chueluecha & Lutz Warnke (2021)**, *Note on sunflowers*,
  Discrete Math. 344(7):112367 (`arXiv:2009.09327v2`), Lemma 2 and Theorem 1.
- **Paul Erdős & Richard Rado (1960)**, *Intersection theorems for systems of sets*,
  J. London Math. Soc. 35:85–90.

## Contents
1. **Finite Up-Sets, Product Measure `μ_p`, Uniform Measure, Covers, & Thresholds:**
   `prodProb`, `unifProb`, `IsUpSet`, `IsPSmallCover`, `expectThreshold`, `IsFracCover`,
   `fracExpectThreshold`, `IsSpread`, monotonicity, Chebyshev & Chernoff binomial lower-tail bounds,
   existence/uniqueness of `threshold X F = p_c(F)`, and `q(F) ≤ q_f(F) ≤ p_c(F)`.
2. **FKNP Proposition 1.5 LP Duality (via `DATG.Core.DPCG.vonNeumann_minimax`):**
   `exists_spread_measure_iff_not_fracCover`, `exists_two_mul_spread_of_not_weaklyPSmall`,
   and `fknp_prop_1_5_of_qFrac_le`.
3. **Park–Pham Minimum-Fragment Lemma & Kahn–Kalai Threshold Theorem:**
   `minFrag`, `park_pham_fragment_cover`, sequential uniform sampling symmetry,
   `park_pham_const_tail`, `park_pham_uniform_subset_theorem` (`1 - 8 (log ℓ)^{-2/5}`),
   and `kahn_kalai_threshold_theorem` (`p_c(F) ≤ (26 · 2^24) q(F) log ℓ(F)`).
4. **Mossel–Niles-Weed–Sun–Zadik (2022) Bayesian-Planting & Truncated Second-Moment Spread Lemma:**
   `mnsz_planted_coupling` (Theorem 2.1, sharp factor `6 ≤ 7`) and `mnsz_spread_lemma_const`
   (Theorem 1.2, `μ_p(⟨supp ν⟩) ≥ 9/10` for `p ≥ 2^23 κ log ℓ`).
5. **Rao (2020) Optimal `log(ℓ / δ)` Spread Lemma:**
   `rao_spread_fragment_step`, `rao_uniform_spread_lemma`, and `mnsz_spread_lemma`
   (`μ_p(⟨supp ν⟩) ≥ 1 - δ` for `p ≥ 2^38 κ log(ℓ / δ)`).
6. **Bell–Chueluecha–Warnke (2021) Improved Sunflower Lemma:**
   `IsSunflower`, `IsRSpreadFamily`, `bcw_spread_disjoint_sets`, and `improved_sunflower_lemma`
   (`|F| > (2^24 p log(k + 1))^k → IsSunflower F p` for all `p k : ℕ`).
-/

namespace DATG.Core.SpreadThresholds

open Finset
open scoped BigOperators Classical
open DATG.Core.DPCG

/-! ### Elementary Numerical Helpers -/

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) < Real.log 4 := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  linarith

private lemma inv_eleven_lt_log_ten_ninths : (1 : ℝ) / 11 < Real.log ((10 : ℝ) / 9) := by
  have he : Real.exp 1 < ((10 : ℝ) / 9) ^ (11 : ℕ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) < Real.log (((10 : ℝ) / 9) ^ (11 : ℕ)) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma half_lt_log_three_halves_mul_three : (1 : ℝ) / 3 < Real.log ((3 : ℝ) / 2) := by
  have he : Real.exp 1 < ((3 : ℝ) / 2) ^ (3 : ℕ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) < Real.log (((3 : ℝ) / 2) ^ (3 : ℕ)) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma nat_succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    omega

private lemma geom_sum_half_le_two (n : ℕ) : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have hgs := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) n
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
  rw [hgs, show ((1 : ℝ) / 2 - 1) = -(1 / 2) by norm_num]
  linarith

private lemma exists_pos_of_sum_pos' {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push Not at hall
  linarith [Finset.sum_nonpos hall]

private lemma sum_union_le_add' {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i hi _ => hf i hi)

private lemma choose_le_exp_div_pow (n m : ℕ) (hm : 0 < m) :
    (Nat.choose n m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfact : (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) ≤ (n : ℝ) ^ m := by
    have hnat : Nat.choose n m * Nat.factorial m = Nat.descFactorial n m := by
      rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    rw [show (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) = (Nat.descFactorial n m : ℝ) by
      exact_mod_cast hnat]
    exact_mod_cast Nat.descFactorial_le_pow n m
  have htaylor : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) m) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    exact le_trans (Finset.single_le_sum (f := fun k => (m : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun _ _ => by positivity) hmem) h
  have hexpm : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    simp [← Real.exp_nat_mul]
  have hfpos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have h1 : (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (Nat.factorial m : ℝ) := by
    rw [← hexpm]; exact (div_le_iff₀ hfpos).1 htaylor
  have h2 : (Nat.choose n m : ℝ) * (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m := by
    calc (Nat.choose n m : ℝ) * (m : ℝ) ^ m
        ≤ (Nat.choose n m : ℝ) * ((Real.exp 1) ^ m * (Nat.factorial m : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ m * ((Nat.choose n m : ℝ) * (Nat.factorial m : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hmpos m)]
  exact h2

/-- Finite two-variable Hölder inequality via weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`). -/
private lemma holder_two_var {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * (f i ^ α * g i ^ (1 - α)) ≤
      (∑ i ∈ s, w i * f i) ^ α * (∑ i ∈ s, w i * g i) ^ (1 - α) := by
  set A := ∑ i ∈ s, w i * f i
  set B := ∑ i ∈ s, w i * g i
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi)
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hg i hi)
  by_cases hA0 : A = 0
  · have hzero : ∀ i ∈ s, w i * (f i ^ α * g i ^ (1 - α)) = 0 := by
      intro i hi
      have hi0 : w i * f i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hf j hj)).1 hA0 i hi
      rcases mul_eq_zero.1 hi0 with hwi | hfi
      · simp [hwi]
      · simp [hfi, Real.zero_rpow hα0.ne']
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, hA0, Real.zero_rpow hα0.ne', zero_mul]
  · by_cases hB0 : B = 0
    · have hzero : ∀ i ∈ s, w i * (f i ^ α * g i ^ (1 - α)) = 0 := by
        intro i hi
        have hi0 : w i * g i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hg j hj)).1 hB0 i hi
        rcases mul_eq_zero.1 hi0 with hwi | hgi
        · simp [hwi]
        · simp [hgi, Real.zero_rpow (sub_pos.2 hα1).ne']
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, hB0,
        Real.zero_rpow (sub_pos.2 hα1).ne', mul_zero]
    · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
      have hterm : ∀ i ∈ s,
          (f i / A) ^ α * (g i / B) ^ (1 - α) ≤ α * (f i / A) + (1 - α) * (g i / B) := by
        intro i hi
        exact Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_pos.2 hα1).le
          (div_nonneg (hf i hi) hApos.le) (div_nonneg (hg i hi) hBpos.le) (by ring)
      have hdiv : ∑ i ∈ s, w i * ((f i / A) ^ α * (g i / B) ^ (1 - α)) ≤ 1 := by
        calc ∑ i ∈ s, w i * ((f i / A) ^ α * (g i / B) ^ (1 - α))
            ≤ ∑ i ∈ s, w i * (α * (f i / A) + (1 - α) * (g i / B)) :=
              Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm i hi) (hw i hi)
          _ = α * ((∑ i ∈ s, w i * f i) / A) + (1 - α) * ((∑ i ∈ s, w i * g i) / B) := by
              have h1 : ∑ i ∈ s, w i * (α * (f i / A)) = α * ((∑ i ∈ s, w i * f i) / A) := by
                rw [Finset.sum_div, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
              have h2 : ∑ i ∈ s, w i * ((1 - α) * (g i / B)) = (1 - α) * ((∑ i ∈ s, w i * g i) / B) := by
                rw [Finset.sum_div, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
              simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
          _ = 1 := by
              rw [div_self hApos.ne', div_self hBpos.ne']; ring
      have hden_pos : 0 < A ^ α * B ^ (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos hApos α) (Real.rpow_pos_of_pos hBpos (1 - α))
      have hlhs : ∑ i ∈ s, w i * (f i ^ α * g i ^ (1 - α)) =
          (A ^ α * B ^ (1 - α)) * ∑ i ∈ s, w i * ((f i / A) ^ α * (g i / B) ^ (1 - α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (hf i hi) hApos.le, Real.div_rpow (hg i hi) hBpos.le]
        field_simp [(Real.rpow_pos_of_pos hApos α).ne',
          (Real.rpow_pos_of_pos hBpos (1 - α)).ne']
      rw [hlhs]
      calc (A ^ α * B ^ (1 - α)) * ∑ i ∈ s, w i * ((f i / A) ^ α * (g i / B) ^ (1 - α))
          ≤ (A ^ α * B ^ (1 - α)) * 1 := mul_le_mul_of_nonneg_left hdiv hden_pos.le
        _ = A ^ α * B ^ (1 - α) := mul_one _

/-- Elementary finite Gibbs inequality (no entropy library needed):
if `p_i ≥ 0`, `w_i > 0` on `s`, `∑ p_i = 1`, and `∑ w_i ≤ 1`, then
`0 ≤ ∑ p_i * log(p_i / w_i)`. -/
private lemma gibbs_nonneg {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hw : ∀ i ∈ s, 0 < w i)
    (hpsum : ∑ i ∈ s, p i = 1) (hwsum : ∑ i ∈ s, w i ≤ 1) :
    0 ≤ ∑ i ∈ s, p i * Real.log (p i / w i) := by
  have hle : ∑ i ∈ s, p i * Real.log (w i / p i) ≤ 0 := by
    calc ∑ i ∈ s, p i * Real.log (w i / p i)
        ≤ ∑ i ∈ s, p i * (w i / p i - 1) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hw i hi) (hp i hi))) (hp i hi).le
      _ = ∑ i ∈ s, (w i - p i) :=
          Finset.sum_congr rfl fun i hi => by field_simp [(hp i hi).ne']
      _ = ∑ i ∈ s, w i - ∑ i ∈ s, p i := Finset.sum_sub_distrib _ _
      _ ≤ 0 := by linarith
  have hneg : ∑ i ∈ s, p i * Real.log (p i / w i) = -∑ i ∈ s, p i * Real.log (w i / p i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : Real.log (p i / w i) = -Real.log (w i / p i) := by
      rw [← Real.log_inv, inv_div]
    rw [this]; ring
  linarith

/-! ### Section 1: Finite Up-Sets, Product Measure `μ_p`, Covers, Thresholds & Spread Measures -/

section Basics

variable {α : Type*}

/-- Upward closure `⟨H⟩` of a hypergraph `H` inside `X.powerset`. -/
noncomputable def upSet (X : Finset α) (H : Finset (Finset α)) : Finset (Finset α) :=
  X.powerset.filter fun T => ∃ S ∈ H, S ⊆ T

lemma mem_upSet {X T : Finset α} {H : Finset (Finset α)} :
    T ∈ upSet X H ↔ T ⊆ X ∧ ∃ S ∈ H, S ⊆ T := by
  simp [upSet, Finset.mem_powerset]

/-- A subfamily `F ⊆ X.powerset` is an increasing property (up-set) on `X`. -/
def IsUpSet (X : Finset α) (F : Finset (Finset α)) : Prop :=
  (∀ A ∈ F, A ⊆ X) ∧ ∀ A ∈ F, ∀ B, A ⊆ B → B ⊆ X → B ∈ F

/-- A nontrivial up-set is neither empty nor the whole power set `X.powerset`. -/
def IsNontrivialUpSet (X : Finset α) (F : Finset (Finset α)) : Prop :=
  IsUpSet X F ∧ F.Nonempty ∧ F ≠ X.powerset

/-- A hypergraph `H` on `X` is `ℓ`-bounded if every edge lies in `X` and has size at most `ℓ`. -/
def IsBoundedHypergraph (X : Finset α) (H : Finset (Finset α)) (ℓ : ℝ) : Prop :=
  (∀ S ∈ H, S ⊆ X) ∧ ∀ S ∈ H, (S.card : ℝ) ≤ ℓ

lemma upSet_isUpSet (X : Finset α) (H : Finset (Finset α)) : IsUpSet X (upSet X H) := by
  refine ⟨fun A hA => (mem_upSet.1 hA).1, fun A hA B hAB hBX => ?_⟩
  rcases (mem_upSet.1 hA).2 with ⟨S, hSH, hSA⟩
  exact mem_upSet.2 ⟨hBX, S, hSH, hSA.trans hAB⟩

lemma upSet_mono {X : Finset α} {H₁ H₂ : Finset (Finset α)} (h : H₁ ⊆ H₂) :
    upSet X H₁ ⊆ upSet X H₂ := by
  intro T hT
  rcases mem_upSet.1 hT with ⟨hTX, S, hS, hST⟩
  exact mem_upSet.2 ⟨hTX, S, h hS, hST⟩

lemma upSet_eq_self_of_isUpSet {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F) :
    upSet X F = F := by
  ext T
  simp only [mem_upSet]
  constructor
  · rintro ⟨hTX, S, hSF, hST⟩; exact hF.2 S hSF T hST hTX
  · intro hTF; exact ⟨hF.1 T hTF, T, hTF, Subset.rfl⟩

lemma not_empty_mem_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : ∅ ∉ F := by
  intro h0
  apply hF.2.2
  ext T
  simp only [Finset.mem_powerset]
  exact ⟨fun hT => hF.1.1 T hT, fun hTX => hF.1.2 ∅ h0 T (empty_subset T) hTX⟩

lemma card_pos_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : 0 < X.card := by
  obtain ⟨A, hA⟩ := hF.2.1
  have hAne : A.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (fun h => not_empty_mem_of_nontrivial hF (h ▸ hA))
  exact Finset.card_pos.2 (hAne.mono (hF.1.1 A hA))

lemma mem_univ_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : X ∈ F := by
  obtain ⟨A, hA⟩ := hF.2.1
  exact hF.1.2 A hA X (hF.1.1 A hA) Subset.rfl

/-- Minimal elements of a family `F`. -/
noncomputable def minElements (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter fun A => ∀ B ∈ F, B ⊆ A → B = A

lemma minElements_subset (F : Finset (Finset α)) : minElements F ⊆ F :=
  Finset.filter_subset _ _

lemma exists_minElement_subset {F : Finset (Finset α)} {A : Finset α} (hA : A ∈ F) :
    ∃ B ∈ minElements F, B ⊆ A := by
  let sub := F.filter (· ⊆ A)
  have hne : sub.Nonempty := ⟨A, Finset.mem_filter.2 ⟨hA, Subset.rfl⟩⟩
  obtain ⟨B, hBsub, hBmin⟩ := sub.exists_min_image Finset.card hne
  rcases Finset.mem_filter.1 hBsub with ⟨hBF, hBA⟩
  refine ⟨B, Finset.mem_filter.2 ⟨hBF, ?_⟩, hBA⟩
  intro C hCF hCB
  have hCsub : C ∈ sub := Finset.mem_filter.2 ⟨hCF, hCB.trans hBA⟩
  exact Finset.eq_of_subset_of_card_le hCB (hBmin C hCsub)

lemma upSet_minElements_eq {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F) :
    upSet X (minElements F) = F := by
  ext T
  simp only [mem_upSet]
  constructor
  · rintro ⟨hTX, S, hS, hST⟩
    exact hF.2 S (minElements_subset F hS) T hST hTX
  · intro hTF
    obtain ⟨S, hS, hST⟩ := exists_minElement_subset hTF
    exact ⟨hF.1 T hTF, S, hS, hST⟩

/-- The Kahn–Kalai size parameter `ℓ(F) = max(2, max_{S ∈ min(F)} |S|)`. -/
noncomputable def minElemBound (F : Finset (Finset α)) : ℕ :=
  max 2 ((minElements F).sup Finset.card)

lemma two_le_minElemBound (F : Finset (Finset α)) : 2 ≤ minElemBound F :=
  le_max_left _ _

lemma minElements_isBounded {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F) :
    IsBoundedHypergraph X (minElements F) (minElemBound F : ℝ) := by
  refine ⟨fun S hS => hF.1 S (minElements_subset F hS), fun S hS => ?_⟩
  exact_mod_cast le_trans (Finset.le_sup (f := Finset.card) hS) (le_max_right 2 _)

/-! #### Product Measure `μ_p` and Uniform `m`-Subset Measure -/

/-- Point mass of the `p`-biased product measure `μ_p` on `X.powerset`. -/
noncomputable def prodWeight (X : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (X.card - A.card)

/-- Probability of a family `F` under the `p`-biased product measure `μ_p` on `X`. -/
noncomputable def prodProb (X : Finset α) (p : ℝ) (F : Finset (Finset α)) : ℝ :=
  ∑ A ∈ F, prodWeight X p A

/-- Expectation of `f` under the `p`-biased product measure `μ_p` on `X`. -/
noncomputable def prodExpect (X : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ A ∈ X.powerset, prodWeight X p A * f A

/-- Probability of `F` under a uniformly random `m`-subset of `X`. -/
noncomputable def unifProb (X : Finset α) (m : ℕ) (F : Finset (Finset α)) : ℝ :=
  ((X.powersetCard m ∩ F).card : ℝ) / (Nat.choose X.card m : ℝ)

/-- Expectation of `f` under a uniformly random `m`-subset of `X`. -/
noncomputable def unifExpect (X : Finset α) (m : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ W ∈ X.powersetCard m, f W) / (Nat.choose X.card m : ℝ)

lemma prodWeight_nonneg {X A : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ prodWeight X p A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

lemma prodProb_nonneg {X : Finset α} {F : Finset (Finset α)} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ prodProb X p F :=
  Finset.sum_nonneg fun _ _ => prodWeight_nonneg hp0 hp1

lemma prodWeight_insert_notMem {X S : Finset α} {a : α} {p : ℝ}
    (ha : a ∉ X) (hSX : S ⊆ X) :
    prodWeight (insert a X) p S = (1 - p) * prodWeight X p S := by
  have hle : S.card ≤ X.card := Finset.card_le_card hSX
  have hsub : (insert a X).card - S.card = (X.card - S.card) + 1 := by
    rw [Finset.card_insert_of_notMem ha]; omega
  unfold prodWeight
  rw [hsub, pow_succ]
  ring

lemma prodWeight_insert_mem {X S : Finset α} {a : α} {p : ℝ} (ha : a ∉ X) :
    prodWeight (insert a X) p (insert a S) =
      if a ∈ S then prodWeight (insert a X) p S else p * prodWeight X p S := by
  by_cases haS : a ∈ S
  · simp [haS, Finset.insert_eq_of_mem haS]
  · simp only [haS, ↓reduceIte]
    have hsub : (insert a X).card - (insert a S).card = X.card - S.card := by
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS]; omega
    unfold prodWeight
    rw [hsub, Finset.card_insert_of_notMem haS, pow_succ]
    ring

lemma prodExpect_empty (p : ℝ) (f : Finset α → ℝ) :
    prodExpect (∅ : Finset α) p f = f ∅ := by
  simp [prodExpect, prodWeight]

lemma prodExpect_insert {X : Finset α} {a : α} (ha : a ∉ X) (p : ℝ) (f : Finset α → ℝ) :
    prodExpect (insert a X) p f =
      (1 - p) * prodExpect X p f + p * prodExpect X p (fun S => f (insert a S)) := by
  unfold prodExpect
  rw [Finset.powerset_insert]
  have hdisj : Disjoint X.powerset (X.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.1 hS2 with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.1 hS1 (Finset.mem_insert_self a T))
  rw [Finset.sum_union hdisj]
  have h1 : ∑ S ∈ X.powerset, prodWeight (insert a X) p S * f S =
      (1 - p) * ∑ S ∈ X.powerset, prodWeight X p S * f S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [prodWeight_insert_notMem ha (Finset.mem_powerset.1 hS)]; ring
  have hinj : Set.InjOn (insert a) (X.powerset : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
    have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
    ext x
    have hx := Finset.ext_iff.1 hEq x
    simp only [Finset.mem_insert] at hx
    by_cases hxa : x = a
    · subst hxa; simp [ha1, ha2]
    · simpa [hxa] using hx
  have h2 : ∑ S ∈ X.powerset.image (insert a), prodWeight (insert a X) p S * f S =
      p * ∑ S ∈ X.powerset, prodWeight X p S * f (insert a S) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
    have hw := prodWeight_insert_mem (X := X) (S := S) (a := a) (p := p) ha
    simp only [haS, ↓reduceIte] at hw
    rw [hw]; ring
  rw [h1, h2]

lemma sum_prodWeight_eq_one (X : Finset α) (p : ℝ) :
    ∑ S ∈ X.powerset, prodWeight X p S = 1 := by
  have h : prodExpect X p (fun _ => (1 : ℝ)) = 1 := by
    induction X using Finset.induction_on with
    | empty => simp [prodExpect_empty]
    | insert a X ha ih => rw [prodExpect_insert ha, ih]; ring
  simpa [prodExpect] using h

lemma prodProb_powerset (X : Finset α) (p : ℝ) :
    prodProb X p X.powerset = 1 :=
  sum_prodWeight_eq_one X p

lemma prodProb_empty (X : Finset α) (p : ℝ) :
    prodProb X p ∅ = 0 := by
  simp [prodProb]

lemma prodProb_mono_set {X : Finset α} {F₁ F₂ : Finset (Finset α)} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : F₁ ⊆ F₂) :
    prodProb X p F₁ ≤ prodProb X p F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => prodWeight_nonneg hp0 hp1

lemma prodProb_le_one {X : Finset α} {F : Finset (Finset α)} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : ∀ A ∈ F, A ⊆ X) :
    prodProb X p F ≤ 1 := by
  rw [← prodProb_powerset X p]
  exact prodProb_mono_set hp0 hp1 (fun A hA => Finset.mem_powerset.2 (hF A hA))

lemma prodProb_eq_prodExpect {X : Finset α} {F : Finset (Finset α)} {p : ℝ}
    (hF : ∀ A ∈ F, A ⊆ X) :
    prodProb X p F = prodExpect X p (fun A => if A ∈ F then (1 : ℝ) else 0) := by
  unfold prodProb prodExpect
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => ⟨hF A h, h⟩, fun h => h.2⟩

lemma prodProb_sdiff_eq_one_sub {X : Finset α} {F : Finset (Finset α)} {p : ℝ}
    (hF : ∀ A ∈ F, A ⊆ X) :
    prodProb X p (X.powerset \ F) = 1 - prodProb X p F := by
  have hsub : F ⊆ X.powerset := fun A hA => Finset.mem_powerset.2 (hF A hA)
  have hsum : prodProb X p (X.powerset \ F) + prodProb X p F = prodProb X p X.powerset := by
    unfold prodProb
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  linarith [prodProb_powerset X p]

lemma prodExpect_const (X : Finset α) (p c : ℝ) :
    prodExpect X p (fun _ => c) = c := by
  unfold prodExpect
  rw [← Finset.sum_mul, sum_prodWeight_eq_one, one_mul]

lemma prodExpect_add (X : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    prodExpect X p (fun A => f A + g A) = prodExpect X p f + prodExpect X p g := by
  unfold prodExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma prodExpect_sub (X : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    prodExpect X p (fun A => f A - g A) = prodExpect X p f - prodExpect X p g := by
  unfold prodExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma prodExpect_const_mul (X : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    prodExpect X p (fun A => c * f A) = c * prodExpect X p f := by
  unfold prodExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma prodExpect_sum {ι : Type*} (I : Finset ι) (X : Finset α) (p : ℝ)
    (f : ι → Finset α → ℝ) :
    prodExpect X p (fun A => ∑ i ∈ I, f i A) = ∑ i ∈ I, prodExpect X p (f i) := by
  unfold prodExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma prodExpect_congr {X : Finset α} {p : ℝ} {f g : Finset α → ℝ}
    (h : ∀ A ⊆ X, f A = g A) :
    prodExpect X p f = prodExpect X p g := by
  unfold prodExpect
  refine Finset.sum_congr rfl fun A hA => by rw [h A (Finset.mem_powerset.1 hA)]

lemma prodExpect_mono {X : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ A ⊆ X, f A ≤ g A) :
    prodExpect X p f ≤ prodExpect X p g :=
  Finset.sum_le_sum fun A hA =>
    mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.1 hA)) (prodWeight_nonneg hp0 hp1)

lemma prodExpect_indicator_superset {X S : Finset α} (hSX : S ⊆ X) (p : ℝ) :
    prodExpect X p (fun A => if S ⊆ A then (1 : ℝ) else 0) = p ^ S.card := by
  induction X using Finset.induction_on generalizing S with
  | empty =>
    have hS : S = ∅ := Finset.subset_empty.1 hSX
    subst hS
    simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha]
    by_cases haS : a ∈ S
    · let S' := S.erase a
      have hS'X : S' ⊆ X := fun x hx =>
        (Finset.mem_insert.1 (hSX (Finset.mem_erase.1 hx).2)).resolve_left (Finset.mem_erase.1 hx).1
      have h1 : prodExpect X p (fun A => if S ⊆ A then (1 : ℝ) else 0) = 0 := by
        rw [prodExpect_congr (g := fun _ => (0 : ℝ)) (fun A hAX => by
          have : ¬ S ⊆ A := fun h => ha (hAX (h haS))
          simp [this]), prodExpect_const]
      have h2 : prodExpect X p (fun A => if S ⊆ insert a A then (1 : ℝ) else 0) =
          prodExpect X p (fun A => if S' ⊆ A then (1 : ℝ) else 0) := by
        refine prodExpect_congr fun A _ => ?_
        have hiff : S ⊆ insert a A ↔ S' ⊆ A := by
          constructor
          · intro h x hx
            rcases Finset.mem_erase.1 hx with ⟨hxa, hxS⟩
            exact (Finset.mem_insert.1 (h hxS)).resolve_left hxa
          · intro h x hx
            by_cases hxa : x = a
            · exact hxa ▸ Finset.mem_insert_self a A
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.2 ⟨hxa, hx⟩))
        simp [hiff]
      rw [h1, h2, ih hS'X]
      have hc : S.card = S'.card + 1 := (Finset.card_erase_add_one haS).symm
      rw [hc, pow_succ]
      ring
    · have hS'X : S ⊆ X := fun x hx =>
        (Finset.mem_insert.1 (hSX hx)).resolve_left (fun h => haS (h ▸ hx))
      have h2 : prodExpect X p (fun A => if S ⊆ insert a A then (1 : ℝ) else 0) =
          prodExpect X p (fun A => if S ⊆ A then (1 : ℝ) else 0) := by
        refine prodExpect_congr fun A _ => ?_
        have hiff : S ⊆ insert a A ↔ S ⊆ A := by
          constructor
          · intro h x hx
            exact (Finset.mem_insert.1 (h hx)).resolve_left (fun hxa => haS (hxa ▸ hx))
          · intro h; exact h.trans (Finset.subset_insert a A)
        simp [hiff]
      rw [h2, ih hS'X]
      ring

lemma prodProb_upSet_singleton {X S : Finset α} (hSX : S ⊆ X) (p : ℝ) :
    prodProb X p (upSet X {S}) = p ^ S.card := by
  rw [prodProb_eq_prodExpect (fun A hA => (mem_upSet.1 hA).1)]
  rw [prodExpect_congr (g := fun A => if S ⊆ A then (1 : ℝ) else 0) (fun A hAX => by
    simp [mem_upSet, hAX])]
  exact prodExpect_indicator_superset hSX p

/-- Union bound on `μ_p(⟨G⟩)`. -/
lemma prodProb_upSet_le_sum {X : Finset α} {G : Finset (Finset α)} (hGX : ∀ S ∈ G, S ⊆ X)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prodProb X p (upSet X G) ≤ ∑ S ∈ G, p ^ S.card := by
  rw [prodProb_eq_prodExpect (fun A hA => (mem_upSet.1 hA).1)]
  have hle : prodExpect X p (fun A => if A ∈ upSet X G then (1 : ℝ) else 0) ≤
      prodExpect X p (fun A => ∑ S ∈ G, if S ⊆ A then (1 : ℝ) else 0) := by
    refine prodExpect_mono hp0 hp1 fun A _ => ?_
    by_cases hA : A ∈ upSet X G
    · rcases (mem_upSet.1 hA).2 with ⟨S, hSG, hSA⟩
      simp only [hA, ↓reduceIte]
      have hsingle : (if S ⊆ A then (1 : ℝ) else 0) ≤
          ∑ T ∈ G, if T ⊆ A then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun T => if T ⊆ A then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hSG
      simpa [hSA] using hsingle
    · simp only [hA, ↓reduceIte]
      exact Finset.sum_nonneg fun T _ => by split_ifs <;> norm_num
  calc prodExpect X p (fun A => if A ∈ upSet X G then (1 : ℝ) else 0)
      ≤ prodExpect X p (fun A => ∑ S ∈ G, if S ⊆ A then (1 : ℝ) else 0) := hle
    _ = ∑ S ∈ G, prodExpect X p (fun A => if S ⊆ A then (1 : ℝ) else 0) :=
        prodExpect_sum G X p _
    _ = ∑ S ∈ G, p ^ S.card :=
        Finset.sum_congr rfl fun S hS => prodExpect_indicator_superset (hGX S hS) p

/-- Product expectation of a function of `A ∪ B` for two independent product samples. -/
lemma prodExpect_union (X : Finset α) (p q : ℝ) (f : Finset α → ℝ) :
    prodExpect X p (fun A => prodExpect X q (fun B => f (A ∪ B))) =
      prodExpect X (p + q - p * q) f := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha]
    have h1 : prodExpect X p (fun A => prodExpect (insert a X) q (fun B => f (A ∪ B))) =
        (1 - q) * prodExpect X (p + q - p * q) f +
        q * prodExpect X (p + q - p * q) (fun C => f (insert a C)) := by
      have heq : ∀ A ⊆ X, prodExpect (insert a X) q (fun B => f (A ∪ B)) =
          (1 - q) * prodExpect X q (fun B => f (A ∪ B)) +
          q * prodExpect X q (fun B => f (insert a (A ∪ B))) := by
        intro A _
        rw [prodExpect_insert ha]
        congr 2
        exact prodExpect_congr fun B _ => by rw [Finset.union_insert]
      rw [prodExpect_congr heq, prodExpect_add, prodExpect_const_mul, prodExpect_const_mul,
        ih f, ih (fun C => f (insert a C))]
    have h2 : prodExpect X p (fun A => prodExpect (insert a X) q (fun B => f (insert a A ∪ B))) =
        prodExpect X (p + q - p * q) (fun C => f (insert a C)) := by
      have heq : ∀ A ⊆ X, prodExpect (insert a X) q (fun B => f (insert a A ∪ B)) =
          prodExpect X q (fun B => f (insert a (A ∪ B))) := by
        intro A _
        rw [prodExpect_insert ha]
        have hA1 : prodExpect X q (fun B => f (insert a A ∪ B)) =
            prodExpect X q (fun B => f (insert a (A ∪ B))) :=
          prodExpect_congr fun B _ => by rw [Finset.insert_union]
        have hA2 : prodExpect X q (fun B => f (insert a A ∪ insert a B)) =
            prodExpect X q (fun B => f (insert a (A ∪ B))) :=
          prodExpect_congr fun B _ => by
            congr 1; ext x; simp
        rw [hA1, hA2]; ring
      rw [prodExpect_congr heq, ih (fun C => f (insert a C))]
    rw [h1, h2, prodExpect_insert ha]
    ring

/-- Monotonicity of `prodProb` in `p` for monotone up-sets. -/
lemma prodExpect_mono_p {X : Finset α} {f : Finset α → ℝ}
    (hf : ∀ A B, A ⊆ B → B ⊆ X → f A ≤ f B) {p₁ p₂ : ℝ}
    (hp0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) :
    prodExpect X p₁ f ≤ prodExpect X p₂ f := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha, prodExpect_insert ha]
    have hfa : ∀ A B, A ⊆ B → B ⊆ X → f A ≤ f B := fun A B hAB hBX =>
      hf A B hAB (hBX.trans (Finset.subset_insert a X))
    have hfb : ∀ A B, A ⊆ B → B ⊆ X → f (insert a A) ≤ f (insert a B) := fun A B hAB hBX =>
      hf (insert a A) (insert a B) (Finset.insert_subset_insert a hAB)
        (Finset.insert_subset_insert a hBX)
    have hstep1 : prodExpect X p₁ f ≤ prodExpect X p₂ f := ih hfa
    have hstep2 : prodExpect X p₁ (fun S => f (insert a S)) ≤
        prodExpect X p₂ (fun S => f (insert a S)) := ih hfb
    have hgap : prodExpect X p₂ f ≤ prodExpect X p₂ (fun S => f (insert a S)) :=
      prodExpect_mono (le_trans hp0 h12) hp1 fun S hSX =>
        hf S (insert a S) (Finset.subset_insert a S) (Finset.insert_subset_insert a hSX)
    nlinarith

lemma prodProb_mono_p_of_isUpSet {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F)
    {p₁ p₂ : ℝ} (hp0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) :
    prodProb X p₁ F ≤ prodProb X p₂ F := by
  rw [prodProb_eq_prodExpect hF.1, prodProb_eq_prodExpect hF.1]
  refine prodExpect_mono_p (fun A B hAB hBX => ?_) hp0 h12 hp1
  by_cases hA : A ∈ F
  · simp [hA, hF.2 A hA B hAB hBX]
  · split_ifs <;> norm_num

/-- Strict monotonicity of `prodExpect X · f` for strictly nonconstant monotone functions on `(0, 1)`. -/
lemma prodExpect_strictMono_p {X : Finset α} {f : Finset α → ℝ}
    (hf : ∀ A B, A ⊆ B → B ⊆ X → f A ≤ f B) (hstrict : f ∅ < f X)
    {p₁ p₂ : ℝ} (hp0 : 0 < p₁) (h12 : p₁ < p₂) (hp1 : p₂ < 1) :
    prodExpect X p₁ f < prodExpect X p₂ f := by
  induction X using Finset.induction_on generalizing f with
  | empty => exact absurd hstrict (lt_irrefl _)
  | insert a X ha ih =>
    rw [prodExpect_insert ha, prodExpect_insert ha]
    have hfa : ∀ A B, A ⊆ B → B ⊆ X → f A ≤ f B := fun A B hAB hBX =>
      hf A B hAB (hBX.trans (Finset.subset_insert a X))
    have hfb : ∀ A B, A ⊆ B → B ⊆ X → f (insert a A) ≤ f (insert a B) := fun A B hAB hBX =>
      hf (insert a A) (insert a B) (Finset.insert_subset_insert a hAB)
        (Finset.insert_subset_insert a hBX)
    have h1 := prodExpect_mono_p hfa (le_of_lt hp0) (le_of_lt h12) (le_of_lt hp1)
    have h2 := prodExpect_mono_p hfb (le_of_lt hp0) (le_of_lt h12) (le_of_lt hp1)
    have hgap : prodExpect X p₂ f ≤ prodExpect X p₂ (fun S => f (insert a S)) :=
      prodExpect_mono (le_of_lt (lt_trans hp0 h12)) (le_of_lt hp1) fun S hSX =>
        hf S (insert a S) (Finset.subset_insert a S) (Finset.insert_subset_insert a hSX)
    have hmid : f ∅ ≤ f X := hfa ∅ X (empty_subset X) Subset.rfl
    have hmid' : f X ≤ f (insert a X) :=
      hf X (insert a X) (Finset.subset_insert a X) Subset.rfl
    by_cases hlt1 : f ∅ < f X
    · have hs1 := ih hfa hlt1
      nlinarith
    · have heq1 : f ∅ = f X := le_antisymm hmid (le_of_not_gt hlt1)
      have hlt2 : f X < f (insert a X) := by linarith
      have hpos : 0 < prodWeight X p₂ X :=
        mul_pos (pow_pos (lt_trans hp0 h12) _) (pow_pos (sub_pos.2 hp1) _)
      have hstrict_gap : prodExpect X p₂ f < prodExpect X p₂ (fun S => f (insert a S)) := by
        unfold prodExpect
        refine Finset.sum_lt_sum (fun S hS => ?_) ⟨X, Finset.mem_powerset.2 Subset.rfl, ?_⟩
        · exact mul_le_mul_of_nonneg_left
            (hf S (insert a S) (Finset.subset_insert a S)
              (Finset.insert_subset_insert a (Finset.mem_powerset.1 hS)))
            (prodWeight_nonneg (le_of_lt (lt_trans hp0 h12)) (le_of_lt hp1))
        · exact mul_lt_mul_of_pos_left hlt2 hpos
      nlinarith

lemma prodProb_zero_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : prodProb X 0 F = 0 := by
  unfold prodProb
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAne : A.card ≠ 0 := fun hc =>
    not_empty_mem_of_nontrivial hF (Finset.card_eq_zero.1 hc ▸ hA)
  simp [prodWeight, zero_pow hAne]

lemma prodProb_one_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : prodProb X 1 F = 1 := by
  have hle := prodProb_le_one zero_le_one le_rfl hF.1.1
  have hge : prodWeight X 1 X ≤ prodProb X 1 F :=
    Finset.single_le_sum (f := prodWeight X 1) (fun _ _ => prodWeight_nonneg zero_le_one le_rfl)
      (mem_univ_of_nontrivial hF)
  have hwx : prodWeight X 1 X = 1 := by simp [prodWeight]
  linarith

lemma prodProb_strictMono_p_of_nontrivial {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) {p₁ p₂ : ℝ} (hp0 : 0 ≤ p₁) (h12 : p₁ < p₂) (hp1 : p₂ ≤ 1) :
    prodProb X p₁ F < prodProb X p₂ F := by
  have hmemX : X ∈ F := mem_univ_of_nontrivial hF
  have hnot0 : ∅ ∉ F := not_empty_mem_of_nontrivial hF
  by_cases h0 : p₁ = 0
  · subst h0
    rw [prodProb_zero_of_nontrivial hF]
    have hpos : 0 < prodWeight X p₂ X := by
      unfold prodWeight
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact pow_pos h12 X.card
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := prodWeight X p₂)
      (fun _ _ => prodWeight_nonneg (le_of_lt h12) hp1) hmemX)
  · by_cases h1 : p₂ = 1
    · subst h1
      rw [prodProb_one_of_nontrivial hF]
      have hcomp_ne : (X.powerset \ F).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact hF.2.2 (Subset.antisymm (fun A hA => Finset.mem_powerset.2 (hF.1.1 A hA)) he)
      obtain ⟨B, hB⟩ := hcomp_ne
      have hBpos : 0 < prodWeight X p₁ B :=
        mul_pos (pow_pos (lt_of_le_of_ne hp0 (Ne.symm h0)) _)
          (pow_pos (sub_pos.2 (lt_of_lt_of_le h12 hp1)) _)
      have hcpos : 0 < prodProb X p₁ (X.powerset \ F) :=
        lt_of_lt_of_le hBpos (Finset.single_le_sum (f := prodWeight X p₁)
          (fun _ _ => prodWeight_nonneg hp0 (le_of_lt h12)) hB)
      linarith [prodProb_sdiff_eq_one_sub (p := p₁) hF.1.1]
    · rw [prodProb_eq_prodExpect hF.1.1, prodProb_eq_prodExpect hF.1.1]
      refine prodExpect_strictMono_p (fun A B hAB hBX => ?_) ?_
        (lt_of_le_of_ne hp0 (Ne.symm h0)) h12 (lt_of_le_of_ne hp1 h1)
      · by_cases hA : A ∈ F
        · simp [hA, hF.1.2 A hA B hAB hBX]
        · split_ifs <;> norm_num
      · simp [hnot0, hmemX]

lemma continuous_prodProb (X : Finset α) (F : Finset (Finset α)) :
    Continuous (fun p : ℝ => prodProb X p F) := by
  unfold prodProb prodWeight
  fun_prop

/-- Existence and uniqueness of the threshold `p_c(F) ∈ [0, 1]` with `μ_{p_c}(F) = 1/2`. -/
theorem existsUnique_threshold {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) :
    ∃! p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ prodProb X p F = 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (prodProb X 0 F) (prodProb X 1 F) := by
    rw [prodProb_zero_of_nontrivial hF, prodProb_one_of_nontrivial hF]
    constructor <;> norm_num
  obtain ⟨p, hp, hval⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_prodProb X F).continuousOn hmem
  refine ⟨p, ⟨hp, hval⟩, fun q ⟨hq, hqval⟩ => ?_⟩
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · exact absurd (prodProb_strictMono_p_of_nontrivial hF hq.1 hlt hp.2) (by linarith)
  · rfl
  · exact absurd (prodProb_strictMono_p_of_nontrivial hF hp.1 hgt hq.2) (by linarith)

/-- The threshold `p_c(F)` of an up-set `F` on `X`. -/
noncomputable def threshold (X : Finset α) (F : Finset (Finset α)) : ℝ :=
  sInf { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 1 / 2 ≤ prodProb X p F }

lemma threshold_spec {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) :
    threshold X F ∈ Set.Icc (0 : ℝ) 1 ∧ prodProb X (threshold X F) F = 1 / 2 := by
  obtain ⟨p, ⟨hp, hval⟩, _⟩ := existsUnique_threshold hF
  have hS_eq : { q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ 1 / 2 ≤ prodProb X q F } = Set.Icc p 1 := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hq0, hq1, hqv⟩
      refine ⟨?_, hq1⟩
      by_contra hlt
      push Not at hlt
      linarith [prodProb_strictMono_p_of_nontrivial hF hq0 hlt hp.2]
    · rintro ⟨hpq, hq1⟩
      exact ⟨le_trans hp.1 hpq, hq1,
        hval ▸ prodProb_mono_p_of_isUpSet hF.1 hp.1 hpq hq1⟩
  have hthr : threshold X F = p := by
    unfold threshold
    rw [hS_eq, csInf_Icc hp.2]
  rw [hthr]
  exact ⟨hp, hval⟩

/-- Conditioning `μ_p` on subset cardinality yields the uniform `k`-subset measure. -/
lemma prodProb_eq_sum_unifProb {X : Finset α} {F : Finset (Finset α)} (p : ℝ)
    (hF : ∀ A ∈ F, A ⊆ X) :
    prodProb X p F =
      ∑ k ∈ Finset.range (X.card + 1),
        (Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) * unifProb X k F := by
  have hpart : F = (Finset.range (X.card + 1)).biUnion (fun k => X.powersetCard k ∩ F) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_powersetCard]
    constructor
    · intro hA
      exact ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_card (hF A hA)), ⟨hF A hA, rfl⟩, hA⟩
    · rintro ⟨_, _, _, hA⟩; exact hA
  have hdisj : Set.PairwiseDisjoint (Finset.range (X.card + 1) : Set ℕ)
      (fun k => X.powersetCard k ∩ F) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (X.powersetCard k₁ ∩ F) (X.powersetCard k₂ ∩ F)
    rw [Finset.disjoint_left]
    intro A h1 h2
    have c1 := (Finset.mem_powersetCard.1 (Finset.mem_inter.1 h1).1).2
    have c2 := (Finset.mem_powersetCard.1 (Finset.mem_inter.1 h2).1).2
    exact hne (c1.symm.trans c2)
  conv_lhs => unfold prodProb; rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ X.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hcpos : (Nat.choose X.card k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk_le).ne'
  have hconst : ∑ A ∈ X.powersetCard k ∩ F, prodWeight X p A =
      ((X.powersetCard k ∩ F).card : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) := by
    have : ∀ A ∈ X.powersetCard k ∩ F, prodWeight X p A = p ^ k * (1 - p) ^ (X.card - k) := by
      intro A hA
      have hc := (Finset.mem_powersetCard.1 (Finset.mem_inter.1 hA).1).2
      simp [prodWeight, hc]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, unifProb]
  rw [show (Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) *
      (((X.powersetCard k ∩ F).card : ℝ) / (Nat.choose X.card k : ℝ)) =
    ((X.powersetCard k ∩ F).card : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) *
      ((Nat.choose X.card k : ℝ) / (Nat.choose X.card k : ℝ)) by ring,
    div_self hcpos, mul_one]

/-- Monotonicity of `unifProb X k F` in `k` for monotone up-sets (double counting). -/
lemma unifProb_step_le {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F)
    {k : ℕ} (hk : k < X.card) :
    unifProb X k F ≤ unifProb X (k + 1) F := by
  unfold unifProb
  have hc1 : (0 : ℝ) < Nat.choose X.card k := by exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have hc2 : (0 : ℝ) < Nat.choose X.card (k + 1) := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_div_iff₀ hc1 hc2]
  have hnat : (X.powersetCard k ∩ F).card * (X.card - k) ≤
      (X.powersetCard (k + 1) ∩ F).card * (k + 1) := by
    have hcnt : ∑ A ∈ X.powersetCard k ∩ F, (X \ A).card =
        ∑ B ∈ X.powersetCard (k + 1) ∩ F,
          (B.filter fun x => B.erase x ∈ X.powersetCard k ∩ F).card := by
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨A, x⟩ hp
        rcases Finset.mem_sigma.1 hp with ⟨hA, hx⟩
        rcases Finset.mem_inter.1 hA with ⟨hAk, hAF⟩
        rcases Finset.mem_powersetCard.1 hAk with ⟨hAX, hAc⟩
        rcases Finset.mem_sdiff.1 hx with ⟨hxX, hxA⟩
        have hBX : insert x A ⊆ X := Finset.insert_subset hxX hAX
        have hBc : (insert x A).card = k + 1 := by rw [Finset.card_insert_of_notMem hxA, hAc]
        have hBF : insert x A ∈ F := hF.2 A hAF (insert x A) (Finset.subset_insert x A) hBX
        refine Finset.mem_sigma.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_powersetCard.2 ⟨hBX, hBc⟩, hBF⟩,
          Finset.mem_filter.2 ⟨Finset.mem_insert_self x A, ?_⟩⟩
        rw [Finset.erase_insert hxA]; exact hA
      · rintro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ hEq
        have hx1 : x₁ ∉ A₁ := (Finset.mem_sdiff.1 (Finset.mem_sigma.1 hp₁).2).2
        have hx2 : x₂ ∉ A₂ := (Finset.mem_sdiff.1 (Finset.mem_sigma.1 hp₂).2).2
        have hfst : insert x₁ A₁ = insert x₂ A₂ := congr_arg Sigma.fst hEq
        have hsnd : x₁ = x₂ := by
          have := congr_arg Sigma.snd hEq
          simpa using this
        subst hsnd
        have hAeq : A₁ = A₂ := by
          have := congr_arg (fun s => s.erase x₁) hfst
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
        subst hAeq; rfl
      · rintro ⟨B, x⟩ hq
        rcases Finset.mem_sigma.1 hq with ⟨hB, hx⟩
        rcases Finset.mem_filter.1 hx with ⟨hxB, hAer⟩
        refine ⟨⟨B.erase x, x⟩, Finset.mem_sigma.2 ⟨hAer, Finset.mem_sdiff.2 ?_⟩, ?_⟩
        · exact ⟨(Finset.mem_powersetCard.1 (Finset.mem_inter.1 hB).1).1 hxB,
            Finset.notMem_erase x B⟩
        · ext y
          · simp [Finset.insert_erase hxB]
          · rfl
    have hlhs : ∑ A ∈ X.powersetCard k ∩ F, (X \ A).card =
        (X.powersetCard k ∩ F).card * (X.card - k) := by
      have : ∀ A ∈ X.powersetCard k ∩ F, (X \ A).card = X.card - k := by
        intro A hA
        rcases Finset.mem_powersetCard.1 (Finset.mem_inter.1 hA).1 with ⟨hAX, hAc⟩
        rw [Finset.card_sdiff_of_subset hAX, hAc]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hrhs : ∑ B ∈ X.powersetCard (k + 1) ∩ F,
          (B.filter fun x => B.erase x ∈ X.powersetCard k ∩ F).card ≤
        (X.powersetCard (k + 1) ∩ F).card * (k + 1) := by
      calc ∑ B ∈ X.powersetCard (k + 1) ∩ F,
              (B.filter fun x => B.erase x ∈ X.powersetCard k ∩ F).card
          ≤ ∑ B ∈ X.powersetCard (k + 1) ∩ F, (k + 1) :=
            Finset.sum_le_sum fun B hB =>
              le_trans (Finset.card_filter_le _ _)
                (le_of_eq (Finset.mem_powersetCard.1 (Finset.mem_inter.1 hB).1).2)
        _ = (X.powersetCard (k + 1) ∩ F).card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hch : Nat.choose X.card (k + 1) * (k + 1) = Nat.choose X.card k * (X.card - k) :=
    Nat.choose_succ_right_eq X.card k
  have hpos_k1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h1 : ((X.powersetCard k ∩ F).card : ℝ) * (X.card - k : ℕ) ≤
      ((X.powersetCard (k + 1) ∩ F).card : ℝ) * (k + 1 : ℕ) := by exact_mod_cast hnat
  have h2 : (Nat.choose X.card (k + 1) : ℝ) * (k + 1 : ℕ) =
      (Nat.choose X.card k : ℝ) * (X.card - k : ℕ) := by exact_mod_cast hch
  have hmul : ((X.powersetCard k ∩ F).card : ℝ) * (Nat.choose X.card (k + 1) : ℝ) * (k + 1 : ℕ) ≤
      ((X.powersetCard (k + 1) ∩ F).card : ℝ) * (Nat.choose X.card k : ℝ) * (k + 1 : ℕ) := by
    calc ((X.powersetCard k ∩ F).card : ℝ) * (Nat.choose X.card (k + 1) : ℝ) * (k + 1 : ℕ)
        = ((X.powersetCard k ∩ F).card : ℝ) * (Nat.choose X.card k : ℝ) * (X.card - k : ℕ) := by
          rw [mul_assoc, h2]; ring
      _ = ((X.powersetCard k ∩ F).card : ℝ) * (X.card - k : ℕ) * (Nat.choose X.card k : ℝ) := by
          ring
      _ ≤ ((X.powersetCard (k + 1) ∩ F).card : ℝ) * (k + 1 : ℕ) * (Nat.choose X.card k : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hc1)
      _ = ((X.powersetCard (k + 1) ∩ F).card : ℝ) * (Nat.choose X.card k : ℝ) * (k + 1 : ℕ) := by
          ring
  exact le_of_mul_le_mul_right hmul hpos_k1

lemma unifProb_mono_k {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ X.card) :
    unifProb X k F ≤ unifProb X m F := by
  induction hkm with
  | refl => exact le_rfl
  | @step _ hkm ih =>
    exact le_trans (ih (Nat.le_of_succ_le hm)) (unifProb_step_le hF (Nat.lt_of_succ_le hm))

/-- Conditioning `μ_p` on `{|A| ≥ m}` lower-bounds `μ_p(F)` by `unifProb X m F * μ_p(|A| ≥ m)`. -/
lemma prodProb_ge_unifProb_mul_tail {X : Finset α} {F : Finset (Finset α)} (hF : IsUpSet X F)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (_hm : m ≤ X.card) :
    unifProb X m F * prodProb X p (X.powerset.filter fun A => m ≤ A.card) ≤
      prodProb X p F := by
  rw [prodProb_eq_sum_unifProb p hF.1,
    prodProb_eq_sum_unifProb p (fun A hA => Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ X.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hw_nonneg : 0 ≤ (Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) := by
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg ?_ _))
    linarith
  by_cases hmk : m ≤ k
  · have hu : unifProb X k (X.powerset.filter fun A => m ≤ A.card) = 1 := by
      unfold unifProb
      have heq : X.powersetCard k ∩ X.powerset.filter (fun A => m ≤ A.card) = X.powersetCard k := by
        ext A; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset]
        exact ⟨fun h => h.1, fun h => ⟨h, h.1, h.2 ▸ hmk⟩⟩
      rw [heq, Finset.card_powersetCard]
      have hpos : (Nat.choose X.card k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk_le).ne'
      exact div_self hpos
    rw [hu, mul_one]
    calc unifProb X m F * ((Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)))
        = (Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) * unifProb X m F := by ring
      _ ≤ (Nat.choose X.card k : ℝ) * (p ^ k * (1 - p) ^ (X.card - k)) * unifProb X k F :=
          mul_le_mul_of_nonneg_left (unifProb_mono_k hF hmk hk_le) hw_nonneg
  · have hu : unifProb X k (X.powerset.filter fun A => m ≤ A.card) = 0 := by
      unfold unifProb
      have heq : X.powersetCard k ∩ X.powerset.filter (fun A => m ≤ A.card) = ∅ := by
        ext A; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hc⟩, _, hmA⟩
        exact hmk (hc ▸ hmA)
      simp [heq]
    rw [hu, mul_zero, mul_zero]
    exact mul_nonneg hw_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! #### Elementary Binomial Mean, Variance, Chebyshev & Chernoff Lower-Tail Bounds -/

lemma prodExpect_card (X : Finset α) (p : ℝ) :
    prodExpect X p (fun A => (A.card : ℝ)) = p * (X.card : ℝ) := by
  induction X using Finset.induction_on with
  | empty => simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha]
    have h2 : prodExpect X p (fun S => ((insert a S).card : ℝ)) =
        prodExpect X p (fun S => (S.card : ℝ) + 1) := by
      refine prodExpect_congr fun S hSX => ?_
      have haS : a ∉ S := fun h => ha (hSX h)
      rw [Finset.card_insert_of_notMem haS]; push_cast; ring
    rw [h2, prodExpect_add, prodExpect_const, ih, Finset.card_insert_of_notMem ha]
    push_cast; ring

lemma prodExpect_card_var (X : Finset α) (p : ℝ) :
    prodExpect X p (fun A => ((A.card : ℝ) - p * X.card) ^ 2) =
      p * (1 - p) * (X.card : ℝ) := by
  induction X using Finset.induction_on with
  | empty => simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha]
    have hc : ((insert a X).card : ℝ) = X.card + 1 := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    have h1 : prodExpect X p (fun S => ((S.card : ℝ) - p * (insert a X).card) ^ 2) =
        prodExpect X p (fun S => (((S.card : ℝ) - p * X.card) ^ 2 -
          2 * p * ((S.card : ℝ) - p * X.card)) + p ^ 2) :=
      prodExpect_congr fun S _ => by rw [hc]; ring
    have h2 : prodExpect X p (fun S => (((insert a S).card : ℝ) - p * (insert a X).card) ^ 2) =
        prodExpect X p (fun S => (((S.card : ℝ) - p * X.card) ^ 2 +
          2 * (1 - p) * ((S.card : ℝ) - p * X.card)) + (1 - p) ^ 2) := by
      refine prodExpect_congr fun S hSX => ?_
      have haS : a ∉ S := fun h => ha (hSX h)
      rw [Finset.card_insert_of_notMem haS, hc]; push_cast; ring
    have hmean0 : prodExpect X p (fun S => (S.card : ℝ) - p * X.card) = 0 := by
      rw [prodExpect_sub, prodExpect_card, prodExpect_const]; ring
    rw [h1, h2, prodExpect_add, prodExpect_sub, prodExpect_const_mul, prodExpect_const,
      prodExpect_add, prodExpect_add, prodExpect_const_mul, prodExpect_const, ih, hmean0, hc]
    ring

/-- Chebyshev lower-tail bound: `P(|X_p| < p|X|/2) ≤ 4 / (p|X|)`. -/
lemma prodProb_card_lt_half_mean_le_chebyshev {X : Finset α} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : 0 < X.card) :
    prodProb X p (X.powerset.filter fun A => (A.card : ℝ) < p * X.card / 2) ≤
      4 / (p * X.card) := by
  have hμ_pos : 0 < p * X.card := mul_pos hp0 (by exact_mod_cast hX)
  have hvar : prodExpect X p (fun A => ((A.card : ℝ) - p * X.card) ^ 2) ≤ p * X.card := by
    rw [prodExpect_card_var]
    nlinarith [show (0 : ℝ) ≤ X.card by positivity]
  have hmark : (p * X.card / 2) ^ 2 *
      prodProb X p (X.powerset.filter fun A => (A.card : ℝ) < p * X.card / 2) ≤
      prodExpect X p (fun A => ((A.card : ℝ) - p * X.card) ^ 2) := by
    rw [prodProb_eq_prodExpect (fun A hA => Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1),
      ← prodExpect_const_mul]
    refine prodExpect_mono (le_of_lt hp0) hp1 fun A _ => ?_
    by_cases hA : A ∈ X.powerset.filter fun A => (A.card : ℝ) < p * X.card / 2
    · have hlt : (A.card : ℝ) < p * X.card / 2 := (Finset.mem_filter.1 hA).2
      simp only [hA, ↓reduceIte, mul_one]; nlinarith
    · simp only [hA, ↓reduceIte, mul_zero]; exact sq_nonneg _
  rw [le_div_iff₀ hμ_pos]
  nlinarith

/-- Binomial MGF for `exp(-t · |X_p|)`. -/
lemma prodExpect_exp_neg_card (X : Finset α) (p t : ℝ) :
    prodExpect X p (fun A => Real.exp (-t * A.card)) = (1 - p + p * Real.exp (-t)) ^ X.card := by
  induction X using Finset.induction_on with
  | empty => simp [prodExpect_empty]
  | insert a X ha ih =>
    rw [prodExpect_insert ha]
    have h2 : prodExpect X p (fun S => Real.exp (-t * (insert a S).card)) =
        Real.exp (-t) * prodExpect X p (fun S => Real.exp (-t * S.card)) := by
      rw [← prodExpect_const_mul]
      refine prodExpect_congr fun S hSX => ?_
      have haS : a ∉ S := fun h => ha (hSX h)
      rw [Finset.card_insert_of_notMem haS]; push_cast
      rw [show -t * ((S.card : ℝ) + 1) = -t + -t * S.card by ring, Real.exp_add]
    rw [h2, ih, Finset.card_insert_of_notMem ha, pow_succ]
    ring

/-- Elementary multiplicative Chernoff lower-tail bound: `P(|X_p| ≤ p|X|/2) ≤ exp(-p|X|/8)`. -/
lemma prodProb_card_le_half_mean_le_chernoff {X : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prodProb X p (X.powerset.filter fun A => (A.card : ℝ) ≤ p * X.card / 2) ≤
      Real.exp (-p * X.card / 8) := by
  have he_lb : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
    norm_num at h
    exact h
  have hexp_neg1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3 / 8)]
    linarith
  have hmark : Real.exp (-p * X.card / 2) *
      prodProb X p (X.powerset.filter fun A => (A.card : ℝ) ≤ p * X.card / 2) ≤
      prodExpect X p (fun A => Real.exp (-(1 : ℝ) * A.card)) := by
    rw [prodProb_eq_prodExpect (fun A hA => Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1),
      ← prodExpect_const_mul]
    refine prodExpect_mono hp0 hp1 fun A _ => ?_
    by_cases hA : A ∈ X.powerset.filter fun A => (A.card : ℝ) ≤ p * X.card / 2
    · have hle : (A.card : ℝ) ≤ p * X.card / 2 := (Finset.mem_filter.1 hA).2
      simp only [hA, ↓reduceIte, mul_one]
      exact Real.exp_le_exp.2 (by linarith)
    · simp only [hA, ↓reduceIte, mul_zero]; exact (Real.exp_pos _).le
  have hmgf : prodExpect X p (fun A => Real.exp (-(1 : ℝ) * A.card)) ≤
      Real.exp (-5 * p * X.card / 8) := by
    rw [prodExpect_exp_neg_card]
    have hbase : 1 - p + p * Real.exp (-1) ≤ Real.exp (-5 * p / 8) := by
      have h1 : 1 - p + p * Real.exp (-1) ≤ 1 - 5 * p / 8 := by nlinarith [hexp_neg1]
      linarith [Real.add_one_le_exp (-5 * p / 8)]
    have hbase_nn : 0 ≤ 1 - p + p * Real.exp (-1) := by
      have : 0 ≤ p * Real.exp (-1) := mul_nonneg hp0 (Real.exp_pos (-1)).le
      linarith
    calc (1 - p + p * Real.exp (-1)) ^ X.card
        ≤ (Real.exp (-5 * p / 8)) ^ X.card :=
          pow_le_pow_left₀ hbase_nn hbase X.card
      _ = Real.exp (X.card * (-5 * p / 8)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-5 * p * X.card / 8) := by congr 1; ring
  have hcomb := le_trans hmark hmgf
  calc prodProb X p (X.powerset.filter fun A => (A.card : ℝ) ≤ p * X.card / 2)
      ≤ Real.exp (-5 * p * X.card / 8) / Real.exp (-p * X.card / 2) :=
        (le_div_iff₀' (Real.exp_pos _)).2 hcomb
    _ = Real.exp (-5 * p * X.card / 8 - (-p * X.card / 2)) := (Real.exp_sub _ _).symm
    _ = Real.exp (-p * X.card / 8) := by congr 1; ring

/-! #### Covers, Expectation Thresholds & Spread Measures -/

/-- `G` is a `p`-small cover of `H` on `X`. -/
def IsPSmallCover (X : Finset α) (H G : Finset (Finset α)) (p : ℝ) : Prop :=
  (∀ S ∈ G, S ⊆ X) ∧ H ⊆ upSet X G ∧ ∑ S ∈ G, p ^ S.card ≤ 1 / 2

/-- A hypergraph/family `H` is `p`-small on `X`. -/
def IsPSmall (X : Finset α) (H : Finset (Finset α)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset α), IsPSmallCover X H G p

/-- A fractional cover `λ : 2^X → ℝ≥0` witnessing that `F` is weakly `q`-small. -/
def IsFracCover (X : Finset α) (F : Finset (Finset α)) (q : ℝ) (lam : Finset α → ℝ) : Prop :=
  (∀ S, 0 ≤ lam S) ∧
  (∀ A ∈ F, 1 ≤ ∑ S ∈ A.powerset, lam S) ∧
  ∑ S ∈ X.powerset, lam S * q ^ S.card ≤ 1 / 2

/-- A family `F` is weakly `q`-small on `X`. -/
def IsWeaklyPSmall (X : Finset α) (F : Finset (Finset α)) (q : ℝ) : Prop :=
  ∃ lam : Finset α → ℝ, IsFracCover X F q lam

/-- Expectation threshold `q(F) = sup { p ∈ [0, 1] : F is p-small }`. -/
noncomputable def expectThreshold (X : Finset α) (F : Finset (Finset α)) : ℝ :=
  sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsPSmall X F p }

/-- Fractional expectation threshold `q_f(F) = sup { p ∈ [0, 1] : F is weakly p-small }`. -/
noncomputable def fracExpectThreshold (X : Finset α) (F : Finset (Finset α)) : ℝ :=
  sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsWeaklyPSmall X F p }

/-- Finite probability distribution supported on `X.powerset`. -/
def IsProbDist (X : Finset α) (ν : Finset α → ℝ) : Prop :=
  (∀ S, 0 ≤ ν S) ∧ (∀ S, ¬ S ⊆ X → ν S = 0) ∧ ∑ S ∈ X.powerset, ν S = 1

/-- Support of a finite distribution `ν` on `X.powerset`. -/
noncomputable def supp (X : Finset α) (ν : Finset α → ℝ) : Finset (Finset α) :=
  X.powerset.filter fun A => 0 < ν A

/-- A distribution `ν` on `X.powerset` is `κ`-spread if `ν(⟨S⟩) ≤ κ ^ |S|` for every `S ⊆ X`. -/
def IsSpread (X : Finset α) (ν : Finset α → ℝ) (κ : ℝ) : Prop :=
  IsProbDist X ν ∧ ∀ S ⊆ X, ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A ≤ κ ^ S.card

lemma mem_supp_iff {X A : Finset α} {ν : Finset α → ℝ} :
    A ∈ supp X ν ↔ A ⊆ X ∧ 0 < ν A := by
  simp [supp, Finset.mem_powerset]

lemma sum_supp_eq_sum_powerset {X : Finset α} {ν : Finset α → ℝ} (hν : IsProbDist X ν)
    (f : Finset α → ℝ) :
    ∑ A ∈ supp X ν, ν A * f A = ∑ A ∈ X.powerset, ν A * f A := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun A hAX hA => ?_
  have hzero : ν A = 0 := by
    by_contra hne
    exact hA (Finset.mem_filter.2 ⟨hAX, lt_of_le_of_ne (hν.1 A) (Ne.symm hne)⟩)
  simp [hzero]

lemma isPSmall_upSet_iff {X : Finset α} {H : Finset (Finset α)} (hHX : ∀ S ∈ H, S ⊆ X)
    {p : ℝ} : IsPSmall X (upSet X H) p ↔ IsPSmall X H p := by
  constructor
  · rintro ⟨G, hGX, hsub, hcost⟩
    refine ⟨G, hGX, fun S hS => hsub (mem_upSet.2 ⟨hHX S hS, S, hS, Subset.rfl⟩), hcost⟩
  · rintro ⟨G, hGX, hsub, hcost⟩
    refine ⟨G, hGX, fun T hT => ?_, hcost⟩
    rcases mem_upSet.1 hT with ⟨hTX, S, hSH, hST⟩
    rcases mem_upSet.1 (hsub hSH) with ⟨_, U, hUG, hUS⟩
    exact mem_upSet.2 ⟨hTX, U, hUG, hUS.trans hST⟩

lemma isPSmall_antitone {X : Finset α} {H : Finset (Finset α)} {p₁ p₂ : ℝ}
    (hp0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h : IsPSmall X H p₂) : IsPSmall X H p₁ := by
  rcases h with ⟨G, hGX, hsub, hcost⟩
  exact ⟨G, hGX, hsub, le_trans (Finset.sum_le_sum fun S _ => pow_le_pow_left₀ hp0 h12 S.card) hcost⟩

lemma isWeaklyPSmall_antitone {X : Finset α} {F : Finset (Finset α)} {q₁ q₂ : ℝ}
    (hq0 : 0 ≤ q₁) (h12 : q₁ ≤ q₂) (h : IsWeaklyPSmall X F q₂) : IsWeaklyPSmall X F q₁ := by
  rcases h with ⟨lam, hnn, hcov, hcost⟩
  exact ⟨lam, hnn, hcov, le_trans (Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 h12 S.card) (hnn S)) hcost⟩

lemma isPSmall_implies_isWeaklyPSmall {X : Finset α} {F : Finset (Finset α)} {p : ℝ}
    (h : IsPSmall X F p) : IsWeaklyPSmall X F p := by
  rcases h with ⟨G, hGX, hsub, hcost⟩
  refine ⟨fun S => if S ∈ G then 1 else 0, fun S => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · intro A hAF
    rcases (mem_upSet.1 (hsub hAF)).2 with ⟨S, hSG, hSA⟩
    have hle : (if S ∈ G then (1 : ℝ) else 0) ≤
        ∑ T ∈ A.powerset, if T ∈ G then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun T => if T ∈ G then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_powerset.2 hSA)
    simpa [hSG] using hle
  · have heq : ∑ S ∈ X.powerset, (if S ∈ G then (1 : ℝ) else 0) * p ^ S.card =
        ∑ S ∈ G, p ^ S.card := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨hGX S h, h⟩⟩
    rw [heq]; exact hcost

lemma isPSmall_singletons_of_mul_le {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) {p : ℝ} (hp0 : 0 ≤ p) (h : (X.card : ℝ) * p ≤ 1 / 2) :
    IsPSmall X F p := by
  let G := X.image fun x => ({x} : Finset α)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.1 hS with ⟨x, hxX, rfl⟩
    exact Finset.singleton_subset_iff.2 hxX
  · intro A hAF
    obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.2
      (fun he => not_empty_mem_of_nontrivial hF (he ▸ hAF))
    exact mem_upSet.2 ⟨hF.1.1 A hAF, {x},
      Finset.mem_image_of_mem _ (hF.1.1 A hAF hxA), Finset.singleton_subset_iff.2 hxA⟩
  · calc ∑ S ∈ G, p ^ S.card
        ≤ ∑ x ∈ X, p ^ ({x} : Finset α).card :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by simp [hp0])
      _ = (X.card : ℝ) * p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := h

lemma card_mul_gt_half_of_not_isPSmall {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) {p : ℝ} (hp0 : 0 ≤ p) (hnot : ¬ IsPSmall X F p) :
    1 / 2 < (X.card : ℝ) * p := by
  by_contra hle; push Not at hle
  exact hnot (isPSmall_singletons_of_mul_le hF hp0 hle)

lemma isPSmall_implies_prob_le_half {X : Finset α} {F : Finset (Finset α)}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : IsPSmall X F p) :
    prodProb X p F ≤ 1 / 2 := by
  rcases h with ⟨G, hGX, hsub, hcost⟩
  exact le_trans (prodProb_mono_set hp0 hp1 hsub) (le_trans (prodProb_upSet_le_sum hGX hp0 hp1) hcost)

lemma isWeaklyPSmall_implies_prob_le_half {X : Finset α} {F : Finset (Finset α)}
    (hF : ∀ A ∈ F, A ⊆ X) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : IsWeaklyPSmall X F q) :
    prodProb X q F ≤ 1 / 2 := by
  rcases h with ⟨lam, hnn, hcov, hcost⟩
  rw [prodProb_eq_prodExpect hF]
  have hle : prodExpect X q (fun A => if A ∈ F then (1 : ℝ) else 0) ≤
      prodExpect X q (fun A => ∑ S ∈ X.powerset, lam S * if S ⊆ A then (1 : ℝ) else 0) := by
    refine prodExpect_mono hq0 hq1 fun A hAX => ?_
    have hsum_eq : ∑ S ∈ X.powerset, lam S * (if S ⊆ A then (1 : ℝ) else 0) =
        ∑ S ∈ A.powerset, lam S := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hAX, h⟩⟩
    rw [hsum_eq]
    by_cases hA : A ∈ F
    · simp only [hA, ↓reduceIte]; exact hcov A hA
    · simp only [hA, ↓reduceIte]; exact Finset.sum_nonneg fun S _ => hnn S
  calc prodExpect X q (fun A => if A ∈ F then (1 : ℝ) else 0)
      ≤ prodExpect X q (fun A => ∑ S ∈ X.powerset, lam S * if S ⊆ A then (1 : ℝ) else 0) := hle
    _ = ∑ S ∈ X.powerset, lam S * prodExpect X q (fun A => if S ⊆ A then (1 : ℝ) else 0) := by
        rw [prodExpect_sum]
        exact Finset.sum_congr rfl fun S _ => prodExpect_const_mul X q (lam S) _
    _ = ∑ S ∈ X.powerset, lam S * q ^ S.card :=
        Finset.sum_congr rfl fun S hS => by
          rw [prodExpect_indicator_superset (Finset.mem_powerset.1 hS) q]
    _ ≤ 1 / 2 := hcost

lemma expectThreshold_pos {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) : 0 < expectThreshold X F := by
  have hX : (0 : ℝ) < X.card := by exact_mod_cast card_pos_of_nontrivial hF
  let p0 : ℝ := 1 / (2 * (X.card : ℝ))
  have hp0_pos : 0 < p0 := by positivity
  have hp0_le1 : p0 ≤ 1 := by
    have : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos_of_nontrivial hF
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hmem : p0 ∈ { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsPSmall X F p } := by
    refine ⟨le_of_lt hp0_pos, hp0_le1, isPSmall_singletons_of_mul_le hF hp0_pos.le ?_⟩
    show (X.card : ℝ) * (1 / (2 * X.card)) ≤ 1 / 2
    field_simp; norm_num
  exact lt_of_lt_of_le hp0_pos (le_csSup ⟨1, fun _ h => h.2.1⟩ hmem)

lemma not_isPSmall_of_expectThreshold_lt {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) {q : ℝ} (hq : expectThreshold X F < q) :
    ¬ IsPSmall X F q := by
  intro hsmall
  by_cases hq1 : q ≤ 1
  · have hq0 : 0 ≤ q := le_trans (le_of_lt (expectThreshold_pos hF)) (le_of_lt hq)
    have hle : q ≤ expectThreshold X F :=
      le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨hq0, hq1, hsmall⟩
    linarith
  · push Not at hq1
    have hprob := isPSmall_implies_prob_le_half zero_le_one le_rfl
      (isPSmall_antitone zero_le_one (le_of_lt hq1) hsmall)
    rw [prodProb_one_of_nontrivial hF] at hprob; linarith

lemma expectThreshold_le_fracExpectThreshold {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) :
    expectThreshold X F ≤ fracExpectThreshold X F := by
  have hne : { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsPSmall X F p }.Nonempty :=
    ⟨0, le_rfl, zero_le_one, isPSmall_singletons_of_mul_le hF le_rfl (by simp)⟩
  refine csSup_le hne fun p ⟨hp0, hp1, hp⟩ => ?_
  exact le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨hp0, hp1, isPSmall_implies_isWeaklyPSmall hp⟩

lemma fracExpectThreshold_le_threshold {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) :
    fracExpectThreshold X F ≤ threshold X F := by
  have hne : { p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsWeaklyPSmall X F p }.Nonempty :=
    ⟨0, le_rfl, zero_le_one, isPSmall_implies_isWeaklyPSmall
      (isPSmall_singletons_of_mul_le hF le_rfl (by simp))⟩
  obtain ⟨hthr_mem, hthr_val⟩ := threshold_spec hF
  refine csSup_le hne fun p ⟨hp0, hp1, hp⟩ => ?_
  by_contra hgt; push Not at hgt
  have hle := isWeaklyPSmall_implies_prob_le_half hF.1.1 hp0 hp1 hp
  have hlt := prodProb_strictMono_p_of_nontrivial hF hthr_mem.1 hgt hp1
  linarith

end Basics

/-! ### Section 2: FKNP Proposition 1.5 LP Duality via `DATG.Core.DPCG.vonNeumann_minimax` -/

section FKNPDuality

variable {α : Type*}

/-- Canonical payoff matrix for the fractional-cover / spread-measure minimax game on `(X, F, q)`.
Rows are `A ∈ F`, columns are `S ∈ X.powerset`, payoff `1_{S ⊆ A} · q^{-|S|}`. -/
noncomputable def spreadGame (X : Finset α) (F : Finset (Finset α)) (q : ℝ)
    (A : {A : Finset α // A ∈ F}) (S : {S : Finset α // S ∈ X.powerset}) : ℝ :=
  if S.1 ⊆ A.1 then (q ^ S.1.card)⁻¹ else 0

private lemma exists_probDist_of_vDual_le {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (hFne : F.Nonempty) {q c : ℝ} (hq : 0 < q)
    (hdual : ∀ (_ : Nonempty {A : Finset α // A ∈ F}) (_ : Nonempty {S : Finset α // S ∈ X.powerset}),
      vDual (spreadGame X F q) ≤ c) :
    ∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧ IsProbDist X ν ∧
      ∀ S ⊆ X, ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A ≤ c * q ^ S.card := by
  have hneF : Nonempty {A : Finset α // A ∈ F} := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
  have hneP : Nonempty {S : Finset α // S ∈ X.powerset} := ⟨⟨∅, Finset.mem_powerset.2 (empty_subset X)⟩⟩
  obtain ⟨y, hy⟩ := exists_colMax_eq_vDual (spreadGame X F q)
  let ν : Finset α → ℝ := fun A => if h : A ∈ F then y ⟨A, h⟩ else 0
  refine ⟨ν, fun A hpos => by by_contra hAF; simp [ν, hAF] at hpos, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A; simp only [ν]; split_ifs with h
    · exact y.nonneg ⟨A, h⟩
    · exact le_rfl
  · intro A hAX; simp only [ν]; split_ifs with h
    · exact absurd (hFX A h) hAX
    · rfl
  · have hsub : F ⊆ X.powerset := fun A hA => Finset.mem_powerset.2 (hFX A hA)
    rw [(Finset.sum_subset hsub fun A _ hAF => by simp [ν, hAF]).symm, ← Finset.sum_attach F ν]
    have heq : ∑ a ∈ F.attach, ν a.1 = ∑ a : {A : Finset α // A ∈ F}, y a := by
      calc ∑ a ∈ F.attach, ν a.1 = ∑ A ∈ F, ν A := Finset.sum_attach F ν
        _ = ∑ a : {A : Finset α // A ∈ F}, ν a.1 := (Finset.sum_coe_sort F ν).symm
        _ = ∑ a : {A : Finset α // A ∈ F}, y a := Finset.sum_congr rfl fun a _ => by simp [ν, a.2]
    rw [heq, y.sum_eq_one]
  · intro S hSX
    let s : {S : Finset α // S ∈ X.powerset} := ⟨S, Finset.mem_powerset.2 hSX⟩
    have hcol : matTVec (spreadGame X F q) y s ≤ c :=
      le_trans (le_colMax (spreadGame X F q) y s) (hy ▸ hdual hneF hneP)
    have hmat : matTVec (spreadGame X F q) y s =
        (∑ A ∈ X.powerset.filter (S ⊆ ·), ν A) * (q ^ S.card)⁻¹ := by
      unfold matTVec spreadGame
      rw [Finset.sum_mul]
      have hlhs : ∑ a : {A : Finset α // A ∈ F},
            (if s.1 ⊆ a.1 then (q ^ s.1.card)⁻¹ else 0) * y a =
          ∑ A ∈ F, (if S ⊆ A then (q ^ S.card)⁻¹ else 0) * ν A := by
        rw [← Finset.sum_attach F]
        exact Finset.sum_congr rfl fun a _ => by simp [ν, s, a.2]
      rw [hlhs, Finset.sum_subset (fun A hA => Finset.mem_powerset.2 (hFX A hA))
        (fun A _ hAF => by simp [ν, hAF]), Finset.sum_filter]
      exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [hmat] at hcol
    have hqpow : 0 < q ^ S.card := pow_pos hq S.card
    calc ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A
        = (∑ A ∈ X.powerset.filter (S ⊆ ·), ν A) * (q ^ S.card)⁻¹ * q ^ S.card := by
          field_simp [hqpow.ne']
      _ ≤ c * q ^ S.card := mul_le_mul_of_nonneg_right hcol hqpow.le

private lemma vDual_le_of_exists_spread {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (_hFne : F.Nonempty)
    [Nonempty {A : Finset α // A ∈ F}] [Nonempty {S : Finset α // S ∈ X.powerset}]
    {q c : ℝ} (hq : 0 < q)
    {ν : Finset α → ℝ} (hν : IsProbDist X ν) (hsupp : ∀ A, 0 < ν A → A ∈ F)
    (hbound : ∀ S ⊆ X, ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A ≤ c * q ^ S.card) :
    vDual (spreadGame X F q) ≤ c := by
  have hsub : F ⊆ X.powerset := fun A hA => Finset.mem_powerset.2 (hFX A hA)
  let y : Simplex {A : Finset α // A ∈ F} :=
    { toFun := fun a => ν a.1
      nonneg := fun a => hν.1 a.1
      sum_eq_one := by
        have h1 : ∑ a : {A : Finset α // A ∈ F}, ν a.1 = ∑ A ∈ F, ν A :=
          Finset.sum_coe_sort F ν
        rw [h1, Finset.sum_subset hsub fun A _ hAF => by
          by_contra hne
          exact hAF (hsupp A (lt_of_le_of_ne (hν.1 A) (Ne.symm hne))), hν.2.2] }
  refine le_trans (vDual_le_colMax (spreadGame X F q) y) ?_
  rw [colMax_le_iff]
  intro s
  have hqpow : 0 < q ^ s.1.card := pow_pos hq s.1.card
  have hmat : matTVec (spreadGame X F q) y s =
      (∑ A ∈ X.powerset.filter (s.1 ⊆ ·), ν A) * (q ^ s.1.card)⁻¹ := by
    unfold matTVec spreadGame
    rw [Finset.sum_mul]
    have h1 : ∑ a : {A : Finset α // A ∈ F},
          (if s.1 ⊆ a.1 then (q ^ s.1.card)⁻¹ else 0) * y a =
        ∑ A ∈ F, (if s.1 ⊆ A then (q ^ s.1.card)⁻¹ else 0) * ν A := by
      rw [← Finset.sum_attach F]; rfl
    rw [h1, Finset.sum_subset hsub fun A _ hAF => by
      have hz : ν A = 0 := by
        by_contra hne
        exact hAF (hsupp A (lt_of_le_of_ne (hν.1 A) (Ne.symm hne)))
      simp [hz], Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  rw [hmat]
  calc (∑ A ∈ X.powerset.filter (s.1 ⊆ ·), ν A) * (q ^ s.1.card)⁻¹
      ≤ (c * q ^ s.1.card) * (q ^ s.1.card)⁻¹ :=
        mul_le_mul_of_nonneg_right (hbound s.1 (Finset.mem_powerset.1 s.2)) (inv_nonneg.2 hqpow.le)
    _ = c := by field_simp [hqpow.ne']

private lemma vPrimal_ge_iff_exists_fracCover {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (hFne : F.Nonempty)
    [Nonempty {A : Finset α // A ∈ F}] [Nonempty {S : Finset α // S ∈ X.powerset}]
    {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    c ≤ vPrimal (spreadGame X F q) ↔
      ∃ lam : Finset α → ℝ, (∀ S, 0 ≤ lam S) ∧
        (∀ A ∈ F, 1 ≤ ∑ S ∈ A.powerset, lam S) ∧
        ∑ S ∈ X.powerset, lam S * q ^ S.card ≤ c⁻¹ := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal (spreadGame X F q)
    let lam : Finset α → ℝ := fun S =>
      if h : S ∈ X.powerset then x ⟨S, h⟩ / (c * q ^ S.card) else 0
    refine ⟨lam, ?_, ?_, ?_⟩
    · intro S; simp only [lam]; split_ifs with h
      · exact div_nonneg (x.nonneg ⟨S, h⟩) (mul_nonneg hc.le (pow_nonneg hq.le _))
      · exact le_rfl
    · intro A hAF
      have hr : c ≤ matVec (spreadGame X F q) x ⟨A, hAF⟩ :=
        le_trans hv (hx ▸ rowMin_le (spreadGame X F q) x ⟨A, hAF⟩)
      have hsum : ∑ S ∈ A.powerset, lam S = c⁻¹ * matVec (spreadGame X F q) x ⟨A, hAF⟩ := by
        have h1 : ∑ S ∈ A.powerset, lam S =
            ∑ S ∈ X.powerset, if S ⊆ A then lam S else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => ⟨h.trans (hFX A hAF), h⟩, fun h => h.2⟩
        rw [h1, matVec, Finset.mul_sum, ← Finset.sum_attach X.powerset]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold spreadGame
        simp only [lam, s.2, ↓reduceDIte]
        by_cases hSA : s.1 ⊆ A
        · simp only [hSA, ↓reduceIte]; field_simp [hc.ne', (pow_pos hq s.1.card).ne']
        · simp [hSA]
      rw [hsum]
      calc (1 : ℝ) = c⁻¹ * c := by field_simp [hc.ne']
        _ ≤ c⁻¹ * matVec (spreadGame X F q) x ⟨A, hAF⟩ :=
            mul_le_mul_of_nonneg_left hr (inv_nonneg.2 hc.le)
    · have h1 : ∑ S ∈ X.powerset, lam S * q ^ S.card = c⁻¹ * ∑ s, x s := by
        rw [Finset.mul_sum, ← Finset.sum_attach X.powerset]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [lam, s.2, ↓reduceDIte]
        field_simp [hc.ne', (pow_pos hq s.1.card).ne']
      rw [h1, x.sum_eq_one, mul_one]
  · rintro ⟨lam, hnn, hcov, hcost⟩
    set W : ℝ := ∑ S ∈ X.powerset, lam S * q ^ S.card
    have hW_pos : 0 < W := by
      obtain ⟨A, hAF⟩ := hFne
      have hposA : 0 < ∑ S ∈ A.powerset, lam S := lt_of_lt_of_le one_pos (hcov A hAF)
      obtain ⟨S, hSA, hSpos⟩ := exists_pos_of_sum_pos' hposA
      exact lt_of_lt_of_le (mul_pos hSpos (pow_pos hq S.card))
        (Finset.single_le_sum (fun T _ => mul_nonneg (hnn T) (pow_nonneg hq.le T.card))
          (Finset.mem_powerset.2 ((Finset.mem_powerset.1 hSA).trans (hFX A hAF))))
    let x : Simplex {S : Finset α // S ∈ X.powerset} :=
      { toFun := fun s => lam s.1 * q ^ s.1.card / W
        nonneg := fun s => div_nonneg (mul_nonneg (hnn s.1) (pow_nonneg hq.le _)) hW_pos.le
        sum_eq_one := by
          rw [← Finset.sum_div]
          have : ∑ s : {S : Finset α // S ∈ X.powerset}, lam s.1 * q ^ s.1.card = W :=
            Finset.sum_coe_sort X.powerset (fun S => lam S * q ^ S.card)
          rw [this, div_self hW_pos.ne'] }
    refine le_trans ?_ (rowMin_le_vPrimal (spreadGame X F q) x)
    rw [le_rowMin_iff]
    intro a
    have hmat : matVec (spreadGame X F q) x a = (∑ S ∈ a.1.powerset, lam S) / W := by
      rw [matVec]
      have h1 : ∑ S ∈ a.1.powerset, lam S =
          ∑ S ∈ X.powerset, if S ⊆ a.1 then lam S else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => ⟨h.trans (hFX a.1 a.2), h⟩, fun h => h.2⟩
      rw [h1, Finset.sum_div, ← Finset.sum_attach X.powerset]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold spreadGame
      change (if s.1 ⊆ a.1 then (q ^ s.1.card)⁻¹ else 0) * (lam s.1 * q ^ s.1.card / W) =
        (if s.1 ⊆ a.1 then lam s.1 else 0) / W
      by_cases hsa : s.1 ⊆ a.1
      · simp only [hsa, ↓reduceIte]; field_simp [(pow_pos hq s.1.card).ne', hW_pos.ne']
      · simp [hsa]
    rw [hmat]
    calc c ≤ W⁻¹ := (le_inv_comm₀ hc hW_pos).2 hcost
      _ = 1 / W := (one_div W).symm
      _ ≤ (∑ S ∈ a.1.powerset, lam S) / W :=
          div_le_div_of_nonneg_right (hcov a.1 a.2) hW_pos.le

/-- **FKNP Proposition 1.5 (Exact LP Duality):** For any nonempty hypergraph `F` on `X` and `q > 0`,
`F` supports a `q`-spread probability distribution iff `F` admits no fractional cover of `q`-cost
strictly less than `1`. -/
theorem exists_spread_measure_iff_not_fracCover {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (hFne : F.Nonempty) {q : ℝ} (hq : 0 < q) :
    (∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧ IsSpread X ν q) ↔
      ¬ ∃ lam : Finset α → ℝ, (∀ S, 0 ≤ lam S) ∧
          (∀ A ∈ F, 1 ≤ ∑ S ∈ A.powerset, lam S) ∧
          ∑ S ∈ X.powerset, lam S * q ^ S.card < 1 := by
  have hneF : Nonempty {A : Finset α // A ∈ F} := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
  have hneP : Nonempty {S : Finset α // S ∈ X.powerset} := ⟨⟨∅, Finset.mem_powerset.2 (empty_subset X)⟩⟩
  constructor
  · rintro ⟨ν, hsupp, hν, hsp⟩ ⟨lam, hnn, hcov, hcost⟩
    have hdual : vDual (spreadGame X F q) ≤ 1 :=
      vDual_le_of_exists_spread hFX hFne hq hν hsupp (fun S hSX => by rw [one_mul]; exact hsp S hSX)
    set W : ℝ := ∑ S ∈ X.powerset, lam S * q ^ S.card
    have hW_pos : 0 < W := by
      obtain ⟨A, hAF⟩ := hFne
      obtain ⟨S, hSA, hSpos⟩ := exists_pos_of_sum_pos' (lt_of_lt_of_le one_pos (hcov A hAF))
      exact lt_of_lt_of_le (mul_pos hSpos (pow_pos hq S.card))
        (Finset.single_le_sum (fun T _ => mul_nonneg (hnn T) (pow_nonneg hq.le T.card))
          (Finset.mem_powerset.2 ((Finset.mem_powerset.1 hSA).trans (hFX A hAF))))
    have hge := (vPrimal_ge_iff_exists_fracCover hFX hFne hq (inv_pos.2 hW_pos)).2
      ⟨lam, hnn, hcov, by rw [inv_inv]⟩
    have hcv : 1 < W⁻¹ := one_lt_inv_iff₀.2 ⟨hW_pos, hcost⟩
    linarith [vonNeumann_minimax (spreadGame X F q)]
  · intro hnot
    have hvp : vPrimal (spreadGame X F q) ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨lam, hnn, hcov, hcost⟩ :=
        (vPrimal_ge_iff_exists_fracCover hFX hFne hq (lt_trans one_pos hgt)).1 le_rfl
      exact hnot ⟨lam, hnn, hcov, lt_of_le_of_lt hcost (inv_lt_one_of_one_lt₀ hgt)⟩
    obtain ⟨ν, hsupp, hν, hbound⟩ :=
      exists_probDist_of_vDual_le hFX hFne hq
        (fun _ _ => (vonNeumann_minimax (spreadGame X F q)) ▸ hvp)
    exact ⟨ν, hsupp, hν, fun S hSX => by simpa using hbound S hSX⟩

private lemma exists_two_mul_spread_of_vDual_le_two {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (hFne : F.Nonempty) {q : ℝ} (hq : 0 < q)
    (hvd : ∀ (_ : Nonempty {A : Finset α // A ∈ F}) (_ : Nonempty {S : Finset α // S ∈ X.powerset}),
      vDual (spreadGame X F q) ≤ 2) :
    ∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧ IsSpread X ν (2 * q) := by
  obtain ⟨ν, hsupp, hν, hbound⟩ := exists_probDist_of_vDual_le hFX hFne hq hvd
  refine ⟨ν, hsupp, hν, fun S hSX => ?_⟩
  by_cases hSe : S = ∅
  · subst hSe; simp [hν.2.2]
  · have hSc : 1 ≤ S.card := Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hSe)
    have h2pow : (2 : ℝ) ≤ 2 ^ S.card := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ S.card := pow_le_pow_right₀ (by norm_num) hSc
    calc ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A
        ≤ 2 * q ^ S.card := hbound S hSX
      _ ≤ 2 ^ S.card * q ^ S.card := mul_le_mul_of_nonneg_right h2pow (pow_nonneg hq.le _)
      _ = (2 * q) ^ S.card := (mul_pow 2 q S.card).symm

/-- **FKNP Proposition 1.5 (not weakly `q`-small form):** If `F` is nonempty on `X`, `q > 0`, and
`F` is not weakly `q`-small, then `F` supports a `(2q)`-spread probability distribution. -/
theorem exists_two_mul_spread_of_not_weaklyPSmall {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) (hFne : F.Nonempty) {q : ℝ} (hq : 0 < q)
    (hnot : ¬ IsWeaklyPSmall X F q) :
    ∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧ IsSpread X ν (2 * q) := by
  refine exists_two_mul_spread_of_vDual_le_two hFX hFne hq fun _ _ => ?_
  have hvp : vPrimal (spreadGame X F q) ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨lam, hnn, hcov, hcost⟩ :=
      (vPrimal_ge_iff_exists_fracCover hFX hFne hq (by norm_num : (0 : ℝ) < 2)).1 (le_of_lt hgt)
    exact hnot ⟨lam, hnn, hcov, by linarith⟩
  exact (vonNeumann_minimax (spreadGame X F q)) ▸ hvp

/-- **FKNP Proposition 1.5:** If `q_f(F) ≤ q` with `q > 0` for a nontrivial up-set `F`, then
`F` supports a `(2q)`-spread probability distribution. -/
theorem fknp_prop_1_5_of_qFrac_le {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) {q : ℝ} (hq : 0 < q) (hle : fracExpectThreshold X F ≤ q) :
    ∃ ν : Finset α → ℝ, (∀ A, 0 < ν A → A ∈ F) ∧ IsSpread X ν (2 * q) := by
  refine exists_two_mul_spread_of_vDual_le_two hF.1.1 hF.2.1 hq fun _ _ => ?_
  have hvp : vPrimal (spreadGame X F q) ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨lam, hnn, hcov, hcost⟩ :=
      (vPrimal_ge_iff_exists_fracCover hF.1.1 hF.2.1 hq (lt_trans (by norm_num) hgt)).1 le_rfl
    have hcost_lt : ∑ S ∈ X.powerset, lam S * q ^ S.card < 1 / 2 := by
      have : (vPrimal (spreadGame X F q))⁻¹ < 1 / 2 := by
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) hgt
      linarith
    have hcont : Continuous (fun r : ℝ => ∑ S ∈ X.powerset, lam S * r ^ S.card) := by fun_prop
    have hnhds : ∀ᶠ r in nhds q, ∑ S ∈ X.powerset, lam S * r ^ S.card < 1 / 2 :=
      hcont.continuousAt.eventually (Iio_mem_nhds hcost_lt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    let q' := q + ε / 2
    have hq'_lt : q < q' := by show q < q + ε / 2; linarith
    have hq'_mem : dist q' q < ε := by
      rw [Real.dist_eq, show q' - q = ε / 2 by ring, abs_of_pos (by linarith)]; linarith
    have hwk : IsWeaklyPSmall X F q' := ⟨lam, hnn, hcov, le_of_lt (hball hq'_mem)⟩
    have hq'_le1 : q' ≤ 1 := by
      by_contra hgt1; push Not at hgt1
      have h1 := isWeaklyPSmall_implies_prob_le_half hF.1.1 zero_le_one le_rfl
        (isWeaklyPSmall_antitone zero_le_one (le_of_lt hgt1) hwk)
      rw [prodProb_one_of_nontrivial hF] at h1; linarith
    have hq'_le : q' ≤ fracExpectThreshold X F :=
      le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨le_of_lt (lt_trans hq hq'_lt), hq'_le1, hwk⟩
    linarith
  exact (vonNeumann_minimax (spreadGame X F q)) ▸ hvp

end FKNPDuality

/-! ### Section 3: Park–Pham (2024) Minimum-Fragment Lemma & Kahn–Kalai Threshold Theorem -/

section ParkPham

variable {α : Type*}

/-- Minimum-fragment witness `S' ∈ H` with `S' ⊆ W ∪ S` minimizing `(S' \ W).card`. -/
noncomputable def minWitness (H : Finset (Finset α)) (S W : Finset α) : Finset α :=
  if h : (H.filter fun S' => S' ⊆ W ∪ S).Nonempty then
    ((H.filter fun S' => S' ⊆ W ∪ S).exists_min_image (fun S' => (S' \ W).card) h).choose
  else S

/-- The minimum `(S, W)`-fragment `T(S, W) = minWitness(H, S, W) \ W`. -/
noncomputable def minFrag (H : Finset (Finset α)) (S W : Finset α) : Finset α :=
  minWitness H S W \ W

lemma minWitness_spec {H : Finset (Finset α)} {S W : Finset α} (hS : S ∈ H) :
    minWitness H S W ∈ H ∧ minWitness H S W ⊆ W ∪ S ∧
      ∀ S' ∈ H, S' ⊆ W ∪ S → (minFrag H S W).card ≤ (S' \ W).card := by
  have hne : (H.filter fun S' => S' ⊆ W ∪ S).Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨hS, Finset.subset_union_right⟩⟩
  have hspec :=
    ((H.filter fun S' => S' ⊆ W ∪ S).exists_min_image (fun S' => (S' \ W).card) hne).choose_spec
  have hw : minWitness H S W =
      ((H.filter fun S' => S' ⊆ W ∪ S).exists_min_image (fun S' => (S' \ W).card) hne).choose := by
    simp [minWitness, hne]
  rw [minFrag, hw]
  rcases Finset.mem_filter.1 hspec.1 with ⟨h1, h2⟩
  exact ⟨h1, h2, fun S' hS' hsub => hspec.2 S' (Finset.mem_filter.2 ⟨hS', hsub⟩)⟩

lemma minFrag_disjoint {H : Finset (Finset α)} {S W : Finset α} :
    Disjoint W (minFrag H S W) := Finset.disjoint_sdiff

lemma minFrag_subset {H : Finset (Finset α)} {S W : Finset α} (hS : S ∈ H) :
    minFrag H S W ⊆ S := by
  intro x hx
  rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxW⟩
  exact (Finset.mem_union.1 ((minWitness_spec hS).2.1 hx1)).resolve_left hxW

lemma minFrag_card_le {H : Finset (Finset α)} {S W : Finset α} (hS : S ∈ H) :
    (minFrag H S W).card ≤ S.card :=
  Finset.card_le_card (minFrag_subset hS)

lemma minFrag_union_mem_upSet {X : Finset α} {H : Finset (Finset α)} {S W : Finset α}
    (hH : ∀ A ∈ H, A ⊆ X) (hS : S ∈ H) (hW : W ⊆ X) :
    W ∪ minFrag H S W ∈ upSet X H := by
  have hw := minWitness_spec (W := W) hS
  refine mem_upSet.2 ⟨Finset.union_subset hW ((minFrag_subset hS).trans (hH S hS)),
    minWitness H S W, hw.1, fun x hx => ?_⟩
  by_cases hxW : x ∈ W
  · exact Finset.mem_union_left _ hxW
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxW⟩)

/-- Park–Pham minimality property (16): any edge `Ŝ ∈ H` contained in `W ∪ T(S, W)`
contains the entire minimum fragment `T(S, W)`. -/
lemma minFrag_subset_of_edge_subset_union {H : Finset (Finset α)} {S W Shat : Finset α}
    (hS : S ∈ H) (hShat : Shat ∈ H) (hsub : Shat ⊆ W ∪ minFrag H S W) :
    minFrag H S W ⊆ Shat := by
  have hcomp : Shat ⊆ W ∪ S :=
    hsub.trans (Finset.union_subset_union_right (minFrag_subset hS))
  have hcard_le : (minFrag H S W).card ≤ (Shat \ W).card :=
    (minWitness_spec hS).2.2 Shat hShat hcomp
  have hsdiff_sub : Shat \ W ⊆ minFrag H S W := by
    intro x hx
    rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxW⟩
    exact (Finset.mem_union.1 (hsub hx1)).resolve_left hxW
  have heq : Shat \ W = minFrag H S W := Finset.eq_of_subset_of_card_le hsdiff_sub hcard_le
  rw [← heq]
  exact Finset.sdiff_subset

lemma minFrag_eq_empty_iff {H : Finset (Finset α)} {S W : Finset α} (hS : S ∈ H) :
    minFrag H S W = ∅ ↔ ∃ S' ∈ H, S' ⊆ W := by
  constructor
  · intro he
    refine ⟨minWitness H S W, (minWitness_spec hS).1, ?_⟩
    exact Finset.sdiff_eq_empty_iff_subset.1 he
  · rintro ⟨S', hS'H, hS'W⟩
    have hcomp : S' ⊆ W ∪ S := hS'W.trans Finset.subset_union_left
    have hle := (minWitness_spec hS).2.2 S' hS'H hcomp
    rw [Finset.sdiff_eq_empty_iff_subset.2 hS'W, Finset.card_empty] at hle
    exact Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)

/-- Canonical choice of an edge `Ŝ ∈ H` with `Ŝ ⊆ Z`, depending only on `Z`. -/
noncomputable def pickEdge (H : Finset (Finset α)) (Z : Finset α) : Finset α :=
  if h : ∃ S ∈ H, S ⊆ Z then h.choose else ∅

lemma pickEdge_spec {H : Finset (Finset α)} {Z : Finset α} (h : ∃ S ∈ H, S ⊆ Z) :
    pickEdge H Z ∈ H ∧ pickEdge H Z ⊆ Z := by
  simp only [pickEdge, h, ↓reduceDIte]
  exact h.choose_spec

/-- Large fragments `U(W) = { T(S, W) : S ∈ H, |T(S, W)| ≥ 0.9 ℓ }`. -/
noncomputable def fragCover (H : Finset (Finset α)) (ℓ : ℝ) (W : Finset α) : Finset (Finset α) :=
  (H.filter fun S => (9 : ℝ) / 10 * ℓ ≤ ((minFrag H S W).card : ℝ)).image (fun S => minFrag H S W)

/-- Residual hypergraph `H'(W) = { T(S, W) : S ∈ H, |T(S, W)| < 0.9 ℓ }`. -/
noncomputable def nextHypergraph (H : Finset (Finset α)) (ℓ : ℝ) (W : Finset α) :
    Finset (Finset α) :=
  (H.filter fun S => ((minFrag H S W).card : ℝ) < (9 : ℝ) / 10 * ℓ).image (fun S => minFrag H S W)

lemma nextHypergraph_isBounded {X : Finset α} {H : Finset (Finset α)} {ℓ : ℝ}
    (hH : IsBoundedHypergraph X H ℓ) (W : Finset α) :
    IsBoundedHypergraph (X \ W) (nextHypergraph H ℓ W) ((9 : ℝ) / 10 * ℓ) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    rcases Finset.mem_image.1 hT with ⟨S, hS, rfl⟩
    exact Finset.subset_sdiff.2
      ⟨(minFrag_subset (Finset.mem_filter.1 hS).1).trans (hH.1 S (Finset.mem_filter.1 hS).1),
       minFrag_disjoint.symm⟩
  · intro T hT
    rcases Finset.mem_image.1 hT with ⟨S, hS, rfl⟩
    exact le_of_lt (Finset.mem_filter.1 hS).2

lemma choose_add_mul_le (n w m : ℕ) :
    Nat.choose n (w + m) * ∏ j ∈ Finset.range m, (w + j + 1) =
      Nat.choose n w * ∏ j ∈ Finset.range m, (n - w - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep := Nat.choose_succ_right_eq n (w + m)
    rw [show w + (m + 1) = (w + m) + 1 by omega]
    calc Nat.choose n (w + m + 1) * ((∏ j ∈ Finset.range m, (w + j + 1)) * (w + m + 1))
        = (Nat.choose n (w + m + 1) * (w + m + 1)) * ∏ j ∈ Finset.range m, (w + j + 1) := by ring
      _ = (Nat.choose n (w + m) * (n - (w + m))) * ∏ j ∈ Finset.range m, (w + j + 1) := by
          rw [hstep]
      _ = (Nat.choose n (w + m) * ∏ j ∈ Finset.range m, (w + j + 1)) * (n - w - m) := by
          rw [Nat.sub_sub]; ring
      _ = (Nat.choose n w * ∏ j ∈ Finset.range m, (n - w - j)) * (n - w - m) := by rw [ih]
      _ = Nat.choose n w * ((∏ j ∈ Finset.range m, (n - w - j)) * (n - w - m)) := by ring

/-- Park–Pham Step 1 binomial ratio bound. -/
lemma choose_add_le_choose_mul_inv_pow {n N w m : ℕ} {L p : ℝ}
    (hLp : 0 < L * p) (hnN : n ≤ N) (hw : L * p * N ≤ (w : ℝ) + 1) :
    (Nat.choose n (w + m) : ℝ) ≤ (Nat.choose n w : ℝ) * (L * p)⁻¹ ^ m := by
  have hid : (Nat.choose n (w + m) : ℝ) * ∏ j ∈ Finset.range m, ((w + j + 1 : ℕ) : ℝ) =
      (Nat.choose n w : ℝ) * ∏ j ∈ Finset.range m, ((n - w - j : ℕ) : ℝ) := by
    exact_mod_cast choose_add_mul_le n w m
  have hden_lb : (L * p * (N : ℝ)) ^ m ≤ ∏ j ∈ Finset.range m, ((w + j + 1 : ℕ) : ℝ) := by
    calc (L * p * (N : ℝ)) ^ m
        = ∏ _j ∈ Finset.range m, (L * p * (N : ℝ)) := by simp [Finset.prod_const]
      _ ≤ ∏ j ∈ Finset.range m, ((w + j + 1 : ℕ) : ℝ) := by
          gcongr with j _
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnum_ub : ∏ j ∈ Finset.range m, ((n - w - j : ℕ) : ℝ) ≤ (N : ℝ) ^ m := by
    calc ∏ j ∈ Finset.range m, ((n - w - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range m, (N : ℝ) := by
          gcongr with j _
          exact_mod_cast le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hnN)
      _ = (N : ℝ) ^ m := by simp [Finset.prod_const]
  by_cases hN0 : N = 0
  · subst hN0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    subst hn0
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.choose_eq_zero_of_lt (show 0 < w + (m + 1) by omega), Nat.cast_zero]
      positivity
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hmul : (Nat.choose n (w + m) : ℝ) * (L * p * (N : ℝ)) ^ m ≤
        (Nat.choose n w : ℝ) * (N : ℝ) ^ m :=
      calc (Nat.choose n (w + m) : ℝ) * (L * p * (N : ℝ)) ^ m
          ≤ (Nat.choose n (w + m) : ℝ) * ∏ j ∈ Finset.range m, ((w + j + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hden_lb (Nat.cast_nonneg _)
        _ = (Nat.choose n w : ℝ) * ∏ j ∈ Finset.range m, ((n - w - j : ℕ) : ℝ) := hid
        _ ≤ (Nat.choose n w : ℝ) * (N : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hnum_ub (Nat.cast_nonneg _)
    rw [mul_pow] at hmul
    have hmul' : (Nat.choose n (w + m) : ℝ) * (L * p) ^ m ≤ (Nat.choose n w : ℝ) :=
      le_of_mul_le_mul_right (by linarith) (pow_pos hNpos m)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hLp m)]
    exact hmul'

/-- Geometric tail bound for Park–Pham Lemma 2.1. -/
lemma park_pham_geom_sum_lt {ℓ L : ℝ} (hℓ : 1 ≤ ℓ) (hL : (2 : ℝ) ^ 21 ≤ L) :
    ∑ m ∈ (Finset.range (Nat.floor ℓ + 1)).filter (fun m : ℕ => (9 : ℝ) / 10 * ℓ ≤ m),
      L⁻¹ ^ m * (2 : ℝ) ^ ℓ < L ^ (-(4 : ℝ) / 5 * ℓ) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hLge2 : (2 : ℝ) ≤ L := le_trans (by norm_num) hL
  let m0 : ℕ := Nat.ceil ((9 : ℝ) / 10 * ℓ)
  have hm0_ge : (9 : ℝ) / 10 * ℓ ≤ (m0 : ℝ) := Nat.le_ceil _
  let S := (Finset.range (Nat.floor ℓ + 1)).filter (fun m : ℕ => (9 : ℝ) / 10 * ℓ ≤ m)
  have hgeom : ∑ m ∈ S, L⁻¹ ^ m ≤ 2 * L⁻¹ ^ m0 := by
    have hsub : S ⊆ (Finset.range (Nat.floor ℓ + 1)).image (fun j => m0 + j) := by
      intro m hm
      have hm_le : m ≤ Nat.floor ℓ :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
      have hm_ge : m0 ≤ m := Nat.ceil_le.2 (Finset.mem_filter.1 hm).2
      exact Finset.mem_image.2 ⟨m - m0, Finset.mem_range.2 (by omega), by omega⟩
    calc ∑ m ∈ S, L⁻¹ ^ m
        ≤ ∑ m ∈ (Finset.range (Nat.floor ℓ + 1)).image (fun j => m0 + j), L⁻¹ ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ j ∈ Finset.range (Nat.floor ℓ + 1), L⁻¹ ^ (m0 + j) :=
          Finset.sum_image (fun _ _ _ _ h => by omega)
      _ = L⁻¹ ^ m0 * ∑ j ∈ Finset.range (Nat.floor ℓ + 1), L⁻¹ ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
      _ ≤ L⁻¹ ^ m0 * ∑ j ∈ Finset.range (Nat.floor ℓ + 1), ((1 : ℝ) / 2) ^ j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (by positivity)
              (by rw [one_div]; exact inv_anti₀ (by norm_num) hLge2) j) (by positivity)
      _ ≤ L⁻¹ ^ m0 * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_half_le_two _) (by positivity)
      _ = 2 * L⁻¹ ^ m0 := by ring
  have h1 : ∑ m ∈ S, L⁻¹ ^ m * (2 : ℝ) ^ ℓ ≤ 2 * L⁻¹ ^ m0 * (2 : ℝ) ^ ℓ := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hgeom (by positivity)
  have h2 : L⁻¹ ^ m0 ≤ L ^ (-(9 : ℝ) / 10 * ℓ) := by
    rw [inv_pow, ← Real.rpow_natCast L m0, ← Real.rpow_neg hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hstrict : 2 * (2 : ℝ) ^ ℓ < L ^ ((1 : ℝ) / 10 * ℓ) := by
    calc 2 * (2 : ℝ) ^ ℓ
        = (2 : ℝ) ^ (1 + ℓ) := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (2 * ℓ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < (2 : ℝ) ^ ((21 : ℝ) / 10 * ℓ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (21 : ℝ)) ^ ((1 : ℝ) / 10 * ℓ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      _ ≤ L ^ ((1 : ℝ) / 10 * ℓ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num at hL ⊢; exact hL) (by linarith)
  calc ∑ m ∈ S, L⁻¹ ^ m * (2 : ℝ) ^ ℓ
      ≤ 2 * L⁻¹ ^ m0 * (2 : ℝ) ^ ℓ := h1
    _ ≤ 2 * L ^ (-(9 : ℝ) / 10 * ℓ) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    _ = (2 * (2 : ℝ) ^ ℓ) * L ^ (-(9 : ℝ) / 10 * ℓ) := by ring
    _ < L ^ ((1 : ℝ) / 10 * ℓ) * L ^ (-(9 : ℝ) / 10 * ℓ) :=
        mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hLpos _)
    _ = L ^ (-(4 : ℝ) / 5 * ℓ) := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- **Park–Pham Lemma 2.1 (Minimum-Fragment Cover Expectation Bound):**
For any `ℓ`-bounded hypergraph `H` on `X` (`ℓ ≥ 1`, `|X| ≤ N`), any `L ≥ 2^21`, `p > 0`,
and `w ≤ |X|` with `L * p * N ≤ w + 1`, the expected `p`-cost of the large-fragment cover
`fragCover H ℓ W` for uniformly random `W ∈ X.powersetCard w` is strictly less than
`L ^ (-4/5 * ℓ)`. -/
theorem park_pham_fragment_cover {X : Finset α} {H : Finset (Finset α)} {ℓ L p : ℝ}
    {N w : ℕ} (hH : IsBoundedHypergraph X H ℓ) (hℓ : 1 ≤ ℓ) (hL : (2 : ℝ) ^ 21 ≤ L)
    (hp : 0 < p) (hXN : X.card ≤ N) (hw_le : w ≤ X.card) (hw_lb : L * p * (N : ℝ) ≤ (w : ℝ) + 1) :
    unifExpect X w (fun W => ∑ U ∈ fragCover H ℓ W, p ^ U.card) < L ^ (-(4 : ℝ) / 5 * ℓ) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hcpos : (0 : ℝ) < Nat.choose X.card w := by exact_mod_cast Nat.choose_pos hw_le
  unfold unifExpect
  rw [div_lt_iff₀ hcpos]
  let idx := (Finset.range (Nat.floor ℓ + 1)).filter (fun m : ℕ => (9 : ℝ) / 10 * ℓ ≤ m)
  have hreorg : ∑ W ∈ X.powersetCard w, ∑ U ∈ fragCover H ℓ W, p ^ U.card =
      ∑ m ∈ idx, p ^ m *
        ((X.powersetCard w).sigma (fun W => (fragCover H ℓ W).filter (fun U => U.card = m))).card := by
    have h1 : ∀ W ∈ X.powersetCard w, ∑ U ∈ fragCover H ℓ W, p ^ U.card =
        ∑ m ∈ idx, p ^ m * ((fragCover H ℓ W).filter (fun U => U.card = m)).card := by
      intro W _
      have hpart : fragCover H ℓ W =
          idx.biUnion (fun m => (fragCover H ℓ W).filter (fun U => U.card = m)) := by
        ext U; simp only [Finset.mem_biUnion, Finset.mem_filter, idx, Finset.mem_range]
        constructor
        · intro hU
          rcases Finset.mem_image.1 hU with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.1 hS with ⟨hSH, hge⟩
          have hle : (minFrag H S W).card ≤ Nat.floor ℓ :=
            Nat.le_floor (le_trans (by exact_mod_cast minFrag_card_le hSH) (hH.2 S hSH))
          exact ⟨(minFrag H S W).card, ⟨Nat.lt_succ_of_le hle, hge⟩, hU, rfl⟩
        · rintro ⟨_, _, hU, _⟩; exact hU
      have hdisj : Set.PairwiseDisjoint (idx : Set ℕ)
          (fun m => (fragCover H ℓ W).filter (fun U => U.card = m)) := by
        intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro U h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : ∀ U ∈ (fragCover H ℓ W).filter (fun U => U.card = m), p ^ U.card = p ^ m :=
        fun U hU => by rw [(Finset.mem_filter.1 hU).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Finset.card_sigma, Nat.cast_sum]
  have hcount : ∀ m ∈ idx,
      (((X.powersetCard w).sigma (fun W => (fragCover H ℓ W).filter (fun U => U.card = m))).card : ℝ) ≤
        (Nat.choose X.card (w + m) : ℝ) * (2 : ℝ) ^ ℓ := by
    intro m _
    let target := (X.powersetCard (w + m)).sigma (fun Z => (pickEdge H Z).powerset)
    have hcard_le : ((X.powersetCard w).sigma
        (fun W => (fragCover H ℓ W).filter (fun U => U.card = m))).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn (fun q => ⟨q.1 ∪ q.2, q.2⟩) ?_ ?_
      · rintro ⟨W, T⟩ hp
        rcases Finset.mem_sigma.1 hp with ⟨hW, hT⟩
        dsimp only at hW hT ⊢
        rcases Finset.mem_powersetCard.1 hW with ⟨hWX, hWc⟩
        rcases Finset.mem_filter.1 hT with ⟨hTcov, hTc⟩
        rcases Finset.mem_image.1 hTcov with ⟨S, hSf, hTeq⟩
        have hSH : S ∈ H := (Finset.mem_filter.1 hSf).1
        rw [← hTeq] at hTc ⊢
        have hZX : W ∪ minFrag H S W ⊆ X :=
          Finset.union_subset hWX ((minFrag_subset hSH).trans (hH.1 S hSH))
        have hZc : (W ∪ minFrag H S W).card = w + m := by
          rw [Finset.card_union_of_disjoint minFrag_disjoint, hWc, hTc]
        have hpick := pickEdge_spec (mem_upSet.1 (minFrag_union_mem_upSet hH.1 hSH hWX)).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨hZX, hZc⟩,
          Finset.mem_powerset.2 (minFrag_subset_of_edge_subset_union hSH hpick.1 hpick.2)⟩
      · rintro ⟨W₁, T₁⟩ hp₁ ⟨W₂, T₂⟩ hp₂ hEq
        dsimp only at hEq
        have hfst : W₁ ∪ T₁ = W₂ ∪ T₂ := congr_arg Sigma.fst hEq
        have hsnd : T₁ = T₂ := by
          have := congr_arg Sigma.snd hEq; simpa using this
        subst hsnd
        have hd1 : Disjoint W₁ T₁ := by
          rcases Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₁).2).1 with ⟨S, _, hTeq⟩
          dsimp only at hTeq; rw [← hTeq]; exact minFrag_disjoint
        have hd2 : Disjoint W₂ T₁ := by
          rcases Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).1 with ⟨S, _, hTeq⟩
          dsimp only at hTeq; rw [← hTeq]; exact minFrag_disjoint
        have hWeq : W₁ = W₂ := by
          have := congr_arg (fun s => s \ T₁) hfst
          simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
        subst hWeq; rfl
    have htarget_card : (target.card : ℝ) ≤ (Nat.choose X.card (w + m) : ℝ) * (2 : ℝ) ^ ℓ := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc ∑ Z ∈ X.powersetCard (w + m), ((pickEdge H Z).powerset.card : ℝ)
          ≤ ∑ _Z ∈ X.powersetCard (w + m), (2 : ℝ) ^ ℓ := by
            refine Finset.sum_le_sum fun Z _ => ?_
            rw [Finset.card_powerset, Nat.cast_pow, ← Real.rpow_natCast]
            have hle : ((pickEdge H Z).card : ℝ) ≤ ℓ := by
              by_cases h : ∃ S ∈ H, S ⊆ Z
              · exact hH.2 _ (pickEdge_spec h).1
              · simp [pickEdge, h]; linarith
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = (Nat.choose X.card (w + m) : ℝ) * (2 : ℝ) ^ ℓ := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    exact le_trans (by exact_mod_cast hcard_le) htarget_card
  rw [hreorg]
  calc ∑ m ∈ idx, p ^ m *
          (((X.powersetCard w).sigma (fun W => (fragCover H ℓ W).filter (fun U => U.card = m))).card : ℝ)
      ≤ ∑ m ∈ idx, p ^ m * ((Nat.choose X.card (w + m) : ℝ) * (2 : ℝ) ^ ℓ) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hcount m hm) (pow_nonneg hp.le m)
    _ ≤ ∑ m ∈ idx, p ^ m * (((Nat.choose X.card w : ℝ) * (L * p)⁻¹ ^ m) * (2 : ℝ) ^ ℓ) :=
        Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (choose_add_le_choose_mul_inv_pow (mul_pos hLpos hp) hXN hw_lb) (by positivity))
            (pow_nonneg hp.le m)
    _ = (Nat.choose X.card w : ℝ) * ∑ m ∈ idx, L⁻¹ ^ m * (2 : ℝ) ^ ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have : p ^ m * (L * p)⁻¹ ^ m = L⁻¹ ^ m := by
          rw [← mul_pow]; congr 1; field_simp [hp.ne', hLpos.ne']
        calc p ^ m * ((Nat.choose X.card w : ℝ) * (L * p)⁻¹ ^ m * (2 : ℝ) ^ ℓ)
            = (Nat.choose X.card w : ℝ) * ((p ^ m * (L * p)⁻¹ ^ m) * (2 : ℝ) ^ ℓ) := by ring
          _ = (Nat.choose X.card w : ℝ) * (L⁻¹ ^ m * (2 : ℝ) ^ ℓ) := by rw [this]
    _ < (Nat.choose X.card w : ℝ) * L ^ (-(4 : ℝ) / 5 * ℓ) :=
        mul_lt_mul_of_pos_left (park_pham_geom_sum_lt hℓ hL) hcpos
    _ = L ^ (-(4 : ℝ) / 5 * ℓ) * (Nat.choose X.card w : ℝ) := mul_comm _ _

/-- Multinomial symmetry: choosing disjoint uniform subsets of sizes `w₁, w₂` yields a uniformly
random `(w₁ + w₂)`-subset. -/
lemma unifExpect_two_step {X : Finset α} {w₁ w₂ : ℕ} (h : w₁ + w₂ ≤ X.card) (f : Finset α → ℝ) :
    unifExpect X w₁ (fun W₁ => unifExpect (X \ W₁) w₂ (fun W₂ => f (W₁ ∪ W₂))) =
      unifExpect X (w₁ + w₂) f := by
  have hc1 : (0 : ℝ) < Nat.choose X.card w₁ := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < Nat.choose (X.card - w₁) w₂ := by exact_mod_cast Nat.choose_pos (by omega)
  have hct : (0 : ℝ) < Nat.choose X.card (w₁ + w₂) := by exact_mod_cast Nat.choose_pos h
  have hc_sub : (0 : ℝ) < Nat.choose (w₁ + w₂) w₁ := by exact_mod_cast Nat.choose_pos (by omega)
  have hchoose_id : Nat.choose X.card w₁ * Nat.choose (X.card - w₁) w₂ =
      Nat.choose X.card (w₁ + w₂) * Nat.choose (w₁ + w₂) w₁ := by
    have h1 := Nat.choose_mul (n := X.card) (k := w₁ + w₂) (s := w₁) (by omega)
    simpa [Nat.add_sub_cancel_left] using h1.symm
  have hsum_id : ∑ W₁ ∈ X.powersetCard w₁, ∑ W₂ ∈ (X \ W₁).powersetCard w₂, f (W₁ ∪ W₂) =
      (Nat.choose (w₁ + w₂) w₁ : ℝ) * ∑ W ∈ X.powersetCard (w₁ + w₂), f W := by
    rw [← Finset.sum_sigma (s := X.powersetCard w₁) (t := fun W₁ => (X \ W₁).powersetCard w₂)
      (f := fun p => f (p.1 ∪ p.2))]
    have hfiber : ∑ p ∈ (X.powersetCard w₁).sigma (fun W₁ => (X \ W₁).powersetCard w₂), f (p.1 ∪ p.2) =
        ∑ W ∈ X.powersetCard (w₁ + w₂), ∑ W₁ ∈ W.powersetCard w₁, f W := by
      rw [← Finset.sum_sigma (s := X.powersetCard (w₁ + w₂)) (t := fun W => W.powersetCard w₁)
        (f := fun q => f q.1)]
      refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨W₁, W₂⟩ hp
        rcases Finset.mem_sigma.1 hp with ⟨h1, h2⟩
        rcases Finset.mem_powersetCard.1 h1 with ⟨h1X, h1c⟩
        rcases Finset.mem_powersetCard.1 h2 with ⟨h2sub, h2c⟩
        have hdisj : Disjoint W₁ W₂ := Finset.disjoint_left.2 fun x hx1 hx2 =>
          (Finset.mem_sdiff.1 (h2sub hx2)).2 hx1
        exact Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
          ⟨Finset.union_subset h1X (h2sub.trans Finset.sdiff_subset),
           by rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]⟩,
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, h1c⟩⟩
      · rintro ⟨W₁, W₂⟩ hp₁ ⟨W₁', W₂'⟩ hp₂ hEq
        have hfst : W₁ ∪ W₂ = W₁' ∪ W₂' := congr_arg Sigma.fst hEq
        have hsnd : W₁ = W₁' := by have := congr_arg Sigma.snd hEq; simpa using this
        subst hsnd
        have hd1 : Disjoint W₁ W₂ := Finset.disjoint_left.2 fun x hx1 hx2 =>
          (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp₁).2).1 hx2)).2 hx1
        have hd2 : Disjoint W₁ W₂' := Finset.disjoint_left.2 fun x hx1 hx2 =>
          (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp₂).2).1 hx2)).2 hx1
        have hW2 : W₂ = W₂' := by
          have := congr_arg (fun s => s \ W₁) hfst
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        subst hW2; rfl
      · rintro ⟨W, W₁⟩ hq
        rcases Finset.mem_sigma.1 hq with ⟨hW, hW1⟩
        rcases Finset.mem_powersetCard.1 hW with ⟨hWX, hWc⟩
        rcases Finset.mem_powersetCard.1 hW1 with ⟨hW1W, hW1c⟩
        refine ⟨⟨W₁, W \ W₁⟩, Finset.mem_sigma.2
          ⟨Finset.mem_powersetCard.2 ⟨hW1W.trans hWX, hW1c⟩,
           Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hWX Subset.rfl,
             by rw [Finset.card_sdiff_of_subset hW1W, hWc, hW1c]; omega⟩⟩, ?_⟩
        ext x
        · simp [Finset.union_sdiff_of_subset hW1W]
        · rfl
      · intro _ _; rfl
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.1 hW).2, nsmul_eq_mul]
  unfold unifExpect
  have hconst : ∀ W₁ ∈ X.powersetCard w₁,
      (Nat.choose (X \ W₁).card w₂ : ℝ) = (Nat.choose (X.card - w₁) w₂ : ℝ) := by
    intro W₁ hW₁
    rcases Finset.mem_powersetCard.1 hW₁ with ⟨hW1X, hW1c⟩
    rw [Finset.card_sdiff_of_subset hW1X, hW1c]
  have hlhs : ∑ W₁ ∈ X.powersetCard w₁,
        (∑ W₂ ∈ (X \ W₁).powersetCard w₂, f (W₁ ∪ W₂)) / (Nat.choose (X \ W₁).card w₂ : ℝ) =
      (∑ W₁ ∈ X.powersetCard w₁, ∑ W₂ ∈ (X \ W₁).powersetCard w₂, f (W₁ ∪ W₂)) /
        (Nat.choose (X.card - w₁) w₂ : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun W₁ hW₁ => by rw [hconst W₁ hW₁]
  rw [hlhs, hsum_id, div_div]
  have hcr : (Nat.choose X.card w₁ : ℝ) * (Nat.choose (X.card - w₁) w₂ : ℝ) =
      (Nat.choose X.card (w₁ + w₂) : ℝ) * (Nat.choose (w₁ + w₂) w₁ : ℝ) := by
    exact_mod_cast hchoose_id
  rw [mul_comm (Nat.choose (X.card - w₁) w₂ : ℝ), hcr]
  field_simp [hct.ne', hc_sub.ne']

/-- Park–Pham Section 2.2 iteration: for any schedule `sched = [(w_i, L_i)]` reducing `ℓ` below `1`,
there is a nonnegative function `covCost` on `m`-subsets (`m = ∑ w_i`) such that whenever `Z ∉ ⟨H⟩`,
`H` admits a cover of `p`-cost at most `covCost Z`, and `E[covCost Z] ≤ ∑ L_i ^ (-4/5 * ℓ_i)`. -/
lemma park_pham_iter_cover {N : ℕ} {p : ℝ} (hp : 0 < p) :
    ∀ (sched : List (ℕ × ℝ)) (X : Finset α) (H : Finset (Finset α)) (ℓ : ℝ),
      X.card ≤ N →
      (sched.map Prod.fst).sum ≤ X.card →
      IsBoundedHypergraph X H ℓ →
      (∀ i < sched.length, 1 ≤ ((9 : ℝ) / 10) ^ i * ℓ) →
      (∀ q ∈ sched, (2 : ℝ) ^ 21 ≤ q.2 ∧ q.2 * p * (N : ℝ) ≤ (q.1 : ℝ) + 1) →
      ((9 : ℝ) / 10) ^ sched.length * ℓ < 1 →
      ∃ covCost : Finset α → ℝ,
        (∀ Z ∈ X.powersetCard (sched.map Prod.fst).sum, 0 ≤ covCost Z) ∧
        (∀ Z ∈ X.powersetCard (sched.map Prod.fst).sum, Z ∉ upSet X H →
          ∃ G : Finset (Finset α), (∀ S ∈ G, S ⊆ X) ∧ H ⊆ upSet X G ∧
            ∑ S ∈ G, p ^ S.card ≤ covCost Z) ∧
        unifExpect X (sched.map Prod.fst).sum covCost ≤
          (Finset.range sched.length).sum (fun i =>
            ((sched.getD i (0, 1)).2) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) := by
  intro sched
  induction sched with
  | nil =>
    intro X H ℓ _ _ hH _ _ hlast
    simp only [List.map_nil, List.sum_nil, List.length_nil, pow_zero, one_mul,
      Finset.range_zero, Finset.sum_empty] at hlast ⊢
    refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_, by simp [unifExpect]⟩
    intro Z hZ hnot
    have hZX := (Finset.mem_powersetCard.1 hZ).1
    have hHempty : H = ∅ := by
      by_contra hne
      obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hSc : (S.card : ℝ) < 1 := lt_of_le_of_lt (hH.2 S hS) hlast
      have hSc0 : S.card = 0 := by
        by_contra hpos
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast Nat.pos_of_ne_zero hpos
        linarith
      exact hnot (mem_upSet.2 ⟨hZX, S, hS, (Finset.card_eq_zero.1 hSc0) ▸ empty_subset Z⟩)
    exact ⟨∅, by simp, by simp [hHempty], by simp⟩
  | cons hd tl ih =>
    intro X H ℓ hXN hsum hH hlb hsched hlast
    rcases hd with ⟨w, L⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hlb hlast ⊢
    set s := (tl.map Prod.fst).sum
    have hw_le : w ≤ X.card := by omega
    have hLspec := hsched (w, L) (List.mem_cons_self ..)
    have hℓ1 : 1 ≤ ℓ := by simpa using hlb 0 (Nat.zero_lt_succ _)
    have hstep_cost :
        unifExpect X w (fun W => ∑ U ∈ fragCover H ℓ W, p ^ U.card) ≤
          L ^ (-(4 : ℝ) / 5 * ℓ) :=
      le_of_lt (park_pham_fragment_cover hH hℓ1 hLspec.1 hp hXN hw_le hLspec.2)
    have hih_W : ∀ W ∈ X.powersetCard w,
        ∃ cW : Finset α → ℝ,
          (∀ R ∈ (X \ W).powersetCard s, 0 ≤ cW R) ∧
          (∀ R ∈ (X \ W).powersetCard s, R ∉ upSet (X \ W) (nextHypergraph H ℓ W) →
            ∃ G' : Finset (Finset α), (∀ S ∈ G', S ⊆ X \ W) ∧
              nextHypergraph H ℓ W ⊆ upSet (X \ W) G' ∧
              ∑ S ∈ G', p ^ S.card ≤ cW R) ∧
          unifExpect (X \ W) s cW ≤
            (Finset.range tl.length).sum (fun i =>
              ((tl.getD i (0, 1)).2) ^
                (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ)))) := by
      intro W hW
      rcases Finset.mem_powersetCard.1 hW with ⟨hWX, hWc⟩
      refine ih (X \ W) (nextHypergraph H ℓ W) ((9 : ℝ) / 10 * ℓ)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) hXN)
        (by rw [Finset.card_sdiff_of_subset hWX, hWc]; omega)
        (nextHypergraph_isBounded hH W)
        (fun i hi => by
          have h := hlb (i + 1) (Nat.succ_lt_succ hi)
          have hpow : ((9 : ℝ) / 10) ^ (i + 1) * ℓ =
              ((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ) := by rw [pow_succ]; ring
          linarith)
        (fun q hq => hsched q (List.mem_cons_of_mem _ hq))
        (by
          have hpow : ((9 : ℝ) / 10) ^ (tl.length + 1) * ℓ =
              ((9 : ℝ) / 10) ^ tl.length * ((9 : ℝ) / 10 * ℓ) := by rw [pow_succ]; ring
          linarith)
    let cPick : Finset α → Finset α → ℝ := fun W R =>
      if hW : W ∈ X.powersetCard w then (hih_W W hW).choose R else 0
    let pairCost : Finset α → Finset α → ℝ := fun W R =>
      (∑ U ∈ fragCover H ℓ W, p ^ U.card) + cPick W R
    let covCost : Finset α → ℝ := fun Z =>
      if hne : (Z.powersetCard w).Nonempty then
        ((Z.powersetCard w).image (fun W => pairCost W (Z \ W))).min' (hne.image _)
      else 0
    have hZ_ne : ∀ Z ∈ X.powersetCard (w + s), (Z.powersetCard w).Nonempty := by
      intro Z hZ
      have hZc : w ≤ Z.card := by rw [(Finset.mem_powersetCard.1 hZ).2]; omega
      exact Finset.powersetCard_nonempty.2 hZc
    refine ⟨covCost, ?_, ?_, ?_⟩
    · intro Z hZ
      have hne := hZ_ne Z hZ
      simp only [covCost, hne, ↓reduceDIte]
      have hmin_mem : ((Z.powersetCard w).image (fun W => pairCost W (Z \ W))).min'
          (hne.image _) ∈ (Z.powersetCard w).image (fun W => pairCost W (Z \ W)) :=
        Finset.min'_mem _ _
      obtain ⟨W, hWZ, hmin⟩ := Finset.mem_image.1 hmin_mem
      rw [← hmin]
      have hZX := (Finset.mem_powersetCard.1 hZ).1
      have hZc := (Finset.mem_powersetCard.1 hZ).2
      have hWZsub := (Finset.mem_powersetCard.1 hWZ).1
      have hWc := (Finset.mem_powersetCard.1 hWZ).2
      have hWp : W ∈ X.powersetCard w := Finset.mem_powersetCard.2 ⟨hWZsub.trans hZX, hWc⟩
      have hRp : Z \ W ∈ (X \ W).powersetCard s :=
        Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hZX Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hWZsub, hZc, hWc]; omega⟩
      have hc1 : 0 ≤ ∑ U ∈ fragCover H ℓ W, p ^ U.card :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _
      have hc2 : 0 ≤ cPick W (Z \ W) := by
        simp only [cPick, hWp, ↓reduceDIte]
        exact (hih_W W hWp).choose_spec.1 (Z \ W) hRp
      exact add_nonneg hc1 hc2
    · intro Z hZ hnotZ
      have hne := hZ_ne Z hZ
      simp only [covCost, hne, ↓reduceDIte]
      have hmin_mem : ((Z.powersetCard w).image (fun W => pairCost W (Z \ W))).min'
          (hne.image _) ∈ (Z.powersetCard w).image (fun W => pairCost W (Z \ W)) :=
        Finset.min'_mem _ _
      obtain ⟨W, hWZ, hmin⟩ := Finset.mem_image.1 hmin_mem
      rw [← hmin]
      have hZX := (Finset.mem_powersetCard.1 hZ).1
      have hZc := (Finset.mem_powersetCard.1 hZ).2
      have hWZsub := (Finset.mem_powersetCard.1 hWZ).1
      have hWc := (Finset.mem_powersetCard.1 hWZ).2
      have hWp : W ∈ X.powersetCard w := Finset.mem_powersetCard.2 ⟨hWZsub.trans hZX, hWc⟩
      have hRp : Z \ W ∈ (X \ W).powersetCard s :=
        Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hZX Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hWZsub, hZc, hWc]; omega⟩
      have hnotR : Z \ W ∉ upSet (X \ W) (nextHypergraph H ℓ W) := by
        intro hmemR
        rcases (mem_upSet.1 hmemR).2 with ⟨T, hTnext, hTR⟩
        rcases Finset.mem_image.1 hTnext with ⟨S, hSf, rfl⟩
        have hSH : S ∈ H := (Finset.mem_filter.1 hSf).1
        rcases (mem_upSet.1 (minFrag_union_mem_upSet hH.1 hSH (hWZsub.trans hZX))).2 with
          ⟨S', hS'H, hS'sub⟩
        have hS'Z : S' ⊆ Z :=
          hS'sub.trans (Finset.union_subset hWZsub (hTR.trans Finset.sdiff_subset))
        exact hnotZ (mem_upSet.2 ⟨hZX, S', hS'H, hS'Z⟩)
      obtain ⟨G', hG'X, hG'cov, hG'cost⟩ := (hih_W W hWp).choose_spec.2.1 (Z \ W) hRp hnotR
      let G := fragCover H ℓ W ∪ G'
      refine ⟨G, ?_, ?_, ?_⟩
      · intro U hUG
        rcases Finset.mem_union.1 hUG with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨S, hSf, rfl⟩
          exact (minFrag_subset (Finset.mem_filter.1 hSf).1).trans
            (hH.1 S (Finset.mem_filter.1 hSf).1)
        · exact (hG'X U h2).trans Finset.sdiff_subset
      · intro S hSH
        by_cases hbig : (9 : ℝ) / 10 * ℓ ≤ ((minFrag H S W).card : ℝ)
        · exact mem_upSet.2 ⟨hH.1 S hSH, minFrag H S W,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hSH, hbig⟩)),
            minFrag_subset hSH⟩
        · push Not at hbig
          have hTmem : minFrag H S W ∈ nextHypergraph H ℓ W :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hSH, hbig⟩)
          rcases (mem_upSet.1 (hG'cov hTmem)).2 with ⟨U, hUG', hUT⟩
          exact mem_upSet.2 ⟨hH.1 S hSH, U, Finset.mem_union_right _ hUG',
            hUT.trans (minFrag_subset hSH)⟩
      · calc ∑ U ∈ fragCover H ℓ W ∪ G', p ^ U.card
            ≤ ∑ U ∈ fragCover H ℓ W, p ^ U.card + ∑ U ∈ G', p ^ U.card :=
              sum_union_le_add' fun _ _ => pow_nonneg hp.le _
          _ ≤ ∑ U ∈ fragCover H ℓ W, p ^ U.card + (hih_W W hWp).choose (Z \ W) :=
              add_le_add le_rfl hG'cost
          _ = pairCost W (Z \ W) := by
              change _ = _ + (if hW : W ∈ X.powersetCard w then (hih_W W hW).choose (Z \ W) else 0)
              rw [dite_eq_left hWp]
    · have hpt : unifExpect X (w + s) covCost ≤
          unifExpect X w (fun W => unifExpect (X \ W) s (fun R => pairCost W R)) := by
        rw [← unifExpect_two_step hsum covCost]
        have hc1_pos : (0 : ℝ) ≤ Nat.choose X.card w := Nat.cast_nonneg _
        unfold unifExpect
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun W hW => ?_) hc1_pos
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R hR => ?_) (Nat.cast_nonneg _)
        rcases Finset.mem_powersetCard.1 hW with ⟨hWX, hWc⟩
        rcases Finset.mem_powersetCard.1 hR with ⟨hRsub, hRc⟩
        have hdisj : Disjoint W R := Finset.disjoint_left.2 fun x hx1 hx2 =>
          (Finset.mem_sdiff.1 (hRsub hx2)).2 hx1
        have hZmem : W ∪ R ∈ X.powersetCard (w + s) :=
          Finset.mem_powersetCard.2
            ⟨Finset.union_subset hWX (hRsub.trans Finset.sdiff_subset),
             by rw [Finset.card_union_of_disjoint hdisj, hWc, hRc]⟩
        have hne := hZ_ne (W ∪ R) hZmem
        simp only [covCost, hne, ↓reduceDIte]
        have hWmem : W ∈ (W ∪ R).powersetCard w :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hWc⟩
        have hle := Finset.min'_le _ (pairCost W ((W ∪ R) \ W))
          (Finset.mem_image_of_mem (fun W' => pairCost W' ((W ∪ R) \ W')) hWmem)
        simpa [Finset.union_sdiff_cancel_left hdisj] using hle
      have hsplit : unifExpect X w (fun W => unifExpect (X \ W) s (fun R => pairCost W R)) =
          unifExpect X w (fun W => ∑ U ∈ fragCover H ℓ W, p ^ U.card) +
          unifExpect X w (fun W => unifExpect (X \ W) s (cPick W)) := by
        unfold unifExpect
        rw [← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun W hW => ?_
        rcases Finset.mem_powersetCard.1 hW with ⟨hWX, hWc⟩
        have hcpos : (Nat.choose (X \ W).card s : ℝ) ≠ 0 := by
          have hsle : s ≤ (X \ W).card := by rw [Finset.card_sdiff_of_subset hWX, hWc]; omega
          exact_mod_cast (Nat.choose_pos hsle).ne'
        simp only [pairCost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard,
          nsmul_eq_mul, add_div]
        field_simp [hcpos]
      have htl_bound : unifExpect X w (fun W => unifExpect (X \ W) s (cPick W)) ≤
          (Finset.range tl.length).sum (fun i =>
            ((tl.getD i (0, 1)).2) ^
              (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ)))) := by
        unfold unifExpect
        have hcpos : (0 : ℝ) < Nat.choose X.card w := by exact_mod_cast Nat.choose_pos hw_le
        rw [div_le_iff₀ hcpos]
        calc ∑ W ∈ X.powersetCard w, unifExpect (X \ W) s (cPick W)
            ≤ ∑ _W ∈ X.powersetCard w,
                (Finset.range tl.length).sum (fun i =>
                  ((tl.getD i (0, 1)).2) ^
                    (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ)))) := by
              refine Finset.sum_le_sum fun W hW => ?_
              have heq : cPick W = (hih_W W hW).choose := by
                funext R; change (if h : W ∈ X.powersetCard w then (hih_W W h).choose R else 0) = _
                rw [dite_eq_left hW]
              rw [heq]; exact (hih_W W hW).choose_spec.2.2
          _ = _ * (Nat.choose X.card w : ℝ) := by
              rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      calc unifExpect X (w + s) covCost
          ≤ unifExpect X w (fun W => ∑ U ∈ fragCover H ℓ W, p ^ U.card) +
            unifExpect X w (fun W => unifExpect (X \ W) s (cPick W)) := by
            linarith [hpt, hsplit]
        _ ≤ L ^ (-(4 : ℝ) / 5 * ℓ) +
            (Finset.range tl.length).sum (fun i =>
              ((tl.getD i (0, 1)).2) ^
                (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ)))) :=
            add_le_add hstep_cost htl_bound
        _ = (Finset.range (tl.length + 1)).sum (fun i =>
              (((w, L) :: tl).getD i (0, 1)).2 ^
                (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) := by
            rw [Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, one_mul]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpow : ((9 : ℝ) / 10) ^ (i + 1) * ℓ =
                ((9 : ℝ) / 10) ^ i * ((9 : ℝ) / 10 * ℓ) := by rw [pow_succ]; ring
            rw [hpow]

/-- Markov corollary of `park_pham_iter_cover` when `H` is not `p`-small. -/
lemma park_pham_iter_prob_ge {X : Finset α} {H : Finset (Finset α)} {ℓ p : ℝ}
    {sched : List (ℕ × ℝ)} (hp : 0 < p) (hnot : ¬ IsPSmall X H p)
    (hsum : (sched.map Prod.fst).sum ≤ X.card)
    (hH : IsBoundedHypergraph X H ℓ)
    (hlb : ∀ i < sched.length, 1 ≤ ((9 : ℝ) / 10) ^ i * ℓ)
    (hsched : ∀ q ∈ sched, (2 : ℝ) ^ 21 ≤ q.2 ∧ q.2 * p * (X.card : ℝ) ≤ (q.1 : ℝ) + 1)
    (hlast : ((9 : ℝ) / 10) ^ sched.length * ℓ < 1) :
    1 - 2 * (Finset.range sched.length).sum (fun i =>
      ((sched.getD i (0, 1)).2) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) ≤
      unifProb X (sched.map Prod.fst).sum (upSet X H) := by
  obtain ⟨covCost, hnn, hcov, hexp⟩ :=
    park_pham_iter_cover hp sched X H ℓ le_rfl hsum hH hlb hsched hlast
  set m := (sched.map Prod.fst).sum
  have hcpos : (0 : ℝ) < Nat.choose X.card m := by exact_mod_cast Nat.choose_pos hsum
  have hcomp_le : (1 - unifProb X m (upSet X H)) ≤ 2 * unifExpect X m covCost := by
    have h1 : 1 - unifProb X m (upSet X H) =
        ((X.powersetCard m \ upSet X H).card : ℝ) / (Nat.choose X.card m : ℝ) := by
      unfold unifProb
      have hcard : (X.powersetCard m \ upSet X H).card + (X.powersetCard m ∩ upSet X H).card =
          (X.powersetCard m).card := by
        have hdisj : Disjoint (X.powersetCard m \ upSet X H) (X.powersetCard m ∩ upSet X H) :=
          Finset.disjoint_left.2 fun _ h1 h2 =>
            (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
        rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
      have hcard' : ((X.powersetCard m \ upSet X H).card : ℝ) +
          ((X.powersetCard m ∩ upSet X H).card : ℝ) = (Nat.choose X.card m : ℝ) := by
        rw [← Nat.cast_add, hcard, Finset.card_powersetCard]
      field_simp [hcpos.ne']; linarith
    rw [h1, unifExpect, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hcpos.le
    rw [Finset.mul_sum]
    calc ((X.powersetCard m \ upSet X H).card : ℝ)
        = ∑ _Z ∈ X.powersetCard m \ upSet X H, (1 : ℝ) := by simp
      _ ≤ ∑ Z ∈ X.powersetCard m \ upSet X H, 2 * covCost Z := by
          refine Finset.sum_le_sum fun Z hZ => ?_
          rcases Finset.mem_sdiff.1 hZ with ⟨hZm, hZnot⟩
          obtain ⟨G, hGX, hGcov, hGcost⟩ := hcov Z hZm hZnot
          have hgt : 1 / 2 < ∑ S ∈ G, p ^ S.card := by
            by_contra hle; push Not at hle
            exact hnot ⟨G, hGX, hGcov, hle⟩
          linarith
      _ ≤ ∑ Z ∈ X.powersetCard m, 2 * covCost Z :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun Z hZ _ => mul_nonneg (by norm_num) (hnn Z hZ)
  linarith

/-- Exponential lower bound on `(10/9)^k` for geometric tail sums. -/
private lemma exp_tail_sum_le {γ : ℕ} {L : ℝ} (hL : (2 : ℝ) ^ 21 ≤ L) :
    (Finset.range γ).sum (fun k => L ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) ≤
      2 * L ^ (-(4 : ℝ) / 5) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hratio : L ^ (-(4 : ℝ) / 45) ≤ 1 / 2 := by
    rw [show (-(4 : ℝ) / 45) = -((4 : ℝ) / 45) by ring, Real.rpow_neg hLpos.le, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((21 : ℝ) * (4 / 45)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (21 : ℝ)) ^ ((4 : ℝ) / 45) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ L ^ ((4 : ℝ) / 45) :=
          Real.rpow_le_rpow (by positivity) (by norm_num at hL ⊢; exact hL) (by norm_num)
  calc (Finset.range γ).sum (fun k => L ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k))
      ≤ (Finset.range γ).sum (fun k => L ^ (-(4 : ℝ) / 5 * (1 + (k : ℝ) / 9))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hbern : 1 + (k : ℝ) / 9 ≤ ((10 : ℝ) / 9) ^ k := by
          have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 9) k
          rw [show (1 : ℝ) + 1 / 9 = 10 / 9 by norm_num] at this
          linarith
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = L ^ (-(4 : ℝ) / 5) * (Finset.range γ).sum (fun k => (L ^ (-(4 : ℝ) / 45)) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
        congr 1; ring
    _ ≤ L ^ (-(4 : ℝ) / 5) * (Finset.range γ).sum (fun k => ((1 : ℝ) / 2) ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hratio k) (Real.rpow_nonneg hLpos.le _)
    _ ≤ L ^ (-(4 : ℝ) / 5) * 2 :=
        mul_le_mul_of_nonneg_left (geom_sum_half_le_two γ) (Real.rpow_nonneg hLpos.le _)
    _ = 2 * L ^ (-(4 : ℝ) / 5) := mul_comm _ _

/-- Constant-schedule Park–Pham bound: with `γ = ⌊log ℓ / log(10/9)⌋ + 1` and `w = ⌊L p n⌋`,
a uniformly random `min n (γ w)`-subset hits `⟨H⟩` with probability at least `1 - 4 L^(-4/5)`. -/
theorem park_pham_const_tail {X : Finset α} {H : Finset (Finset α)} {ℓ L p : ℝ}
    (hH : IsBoundedHypergraph X H ℓ) (hℓ : 1 ≤ ℓ) (hL : (2 : ℝ) ^ 21 ≤ L)
    (hp : 0 < p) (hnot : ¬ IsPSmall X H p) :
    let γ := Nat.floor (Real.log ℓ / Real.log ((10 : ℝ) / 9)) + 1
    let w := Nat.floor (L * p * (X.card : ℝ))
    1 - 4 * L ^ (-(4 : ℝ) / 5) ≤ unifProb X (min X.card (γ * w)) (upSet X H) := by
  intro γ w
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog_pos : 0 < Real.log ((10 : ℝ) / 9) := Real.log_pos (by norm_num)
  by_cases hbig : X.card < γ * w
  · rw [min_eq_left (le_of_lt hbig)]
    have hHne : H.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      exact hnot ⟨∅, by simp, by simp [he], by norm_num⟩
    obtain ⟨S, hS⟩ := hHne
    have hXmem : X ∈ upSet X H := mem_upSet.2 ⟨Subset.rfl, S, hS, hH.1 S hS⟩
    unfold unifProb
    have heq : X.powersetCard X.card ∩ upSet X H = {X} := by
      ext A; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_of_subset_of_card_le h.1.1 (by omega),
        fun h => by subst h; exact ⟨⟨Subset.rfl, rfl⟩, hXmem⟩⟩
    rw [heq]; simp only [Finset.card_singleton, Nat.choose_self, Nat.cast_one, div_one]
    have : 0 ≤ 4 * L ^ (-(4 : ℝ) / 5) := mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)
    linarith
  · push Not at hbig
    rw [min_eq_right hbig]
    let sched : List (ℕ × ℝ) := List.replicate γ (w, L)
    have hlen : sched.length = γ := List.length_replicate
    have hsum : (sched.map Prod.fst).sum = γ * w := by
      simp [sched, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hlb : ∀ i < γ, 1 ≤ ((9 : ℝ) / 10) ^ i * ℓ := by
      intro i hi
      have hi_le : (i : ℝ) ≤ Real.log ℓ / Real.log ((10 : ℝ) / 9) :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hi) (Nat.floor_le (div_nonneg (Real.log_nonneg hℓ) hlog_pos.le))
      have hmul : (i : ℝ) * Real.log ((10 : ℝ) / 9) ≤ Real.log ℓ :=
        (le_div_iff₀ hlog_pos).1 hi_le
      have hexp : ((10 : ℝ) / 9) ^ i ≤ ℓ := by
        rw [← Real.exp_log (lt_of_lt_of_le one_pos hℓ),
          ← Real.exp_log (by positivity : (0 : ℝ) < ((10 : ℝ) / 9) ^ i), Real.log_pow]
        exact Real.exp_le_exp.2 hmul
      calc (1 : ℝ) = ((9 : ℝ) / 10) ^ i * ((10 : ℝ) / 9) ^ i := by rw [← mul_pow]; norm_num
        _ ≤ ((9 : ℝ) / 10) ^ i * ℓ := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hlast : ((9 : ℝ) / 10) ^ γ * ℓ < 1 := by
      have hgt : Real.log ℓ / Real.log ((10 : ℝ) / 9) < (γ : ℝ) := by
        push_cast [γ]; exact Nat.lt_floor_add_one _
      have hmul : Real.log ℓ < (γ : ℝ) * Real.log ((10 : ℝ) / 9) := (div_lt_iff₀ hlog_pos).1 hgt
      have hexp : ℓ < ((10 : ℝ) / 9) ^ γ := by
        rw [← Real.exp_log (lt_of_lt_of_le one_pos hℓ),
          ← Real.exp_log (by positivity : (0 : ℝ) < ((10 : ℝ) / 9) ^ γ), Real.log_pow]
        exact Real.exp_lt_exp.2 hmul
      calc ((9 : ℝ) / 10) ^ γ * ℓ
          < ((9 : ℝ) / 10) ^ γ * ((10 : ℝ) / 9) ^ γ :=
            mul_lt_mul_of_pos_left hexp (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have hbound := park_pham_iter_prob_ge hp hnot (by rw [hsum]; exact hbig) hH
      (by rwa [hlen])
      (fun q hq => by
        rw [List.mem_replicate.1 hq |>.2]
        exact ⟨hL, (Nat.lt_floor_add_one _).le⟩)
      (by rwa [hlen])
    rw [hsum, hlen] at hbound
    have htail : (Finset.range γ).sum (fun i =>
        ((sched.getD i (0, 1)).2) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) ≤
        2 * L ^ (-(4 : ℝ) / 5) := by
      have heq1 : (Finset.range γ).sum (fun i =>
          ((sched.getD i (0, 1)).2) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) =
          (Finset.range γ).sum (fun i => L ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [List.getD, Finset.mem_range.1 hi, sched]
      rw [heq1, ← Finset.sum_range_reflect]
      calc (Finset.range γ).sum (fun k =>
              L ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ)))
          ≤ (Finset.range γ).sum (fun k => L ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < γ := Finset.mem_range.1 hk
            have hℓlast : 1 ≤ ((9 : ℝ) / 10) ^ (γ - 1) * ℓ := hlb (γ - 1) (by omega)
            have hfac : ((10 : ℝ) / 9) ^ k ≤ ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ := by
              have hsplit : ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ =
                  ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) := by
                have hadd : (γ - 1 - k) + k = γ - 1 := by omega
                calc ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ
                    = ((10 : ℝ) / 9) ^ k * ((9 : ℝ) / 10) ^ k * ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ := by
                      have : ((10 : ℝ) / 9) ^ k * ((9 : ℝ) / 10) ^ k = 1 := by
                        rw [← mul_pow]; norm_num
                      rw [this, one_mul]
                  _ = ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1 - k + k) * ℓ) := by
                      rw [pow_add]; ring
                  _ = ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) := by rw [hadd]
              rw [hsplit]
              calc ((10 : ℝ) / 9) ^ k = ((10 : ℝ) / 9) ^ k * 1 := (mul_one _).symm
                _ ≤ ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) :=
                    mul_le_mul_of_nonneg_left hℓlast (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 2 * L ^ (-(4 : ℝ) / 5) := exp_tail_sum_le hL
    linarith

/-- **Park–Pham Theorem 1.4 (Quantitative `1 - 8 (log ℓ)^{-2/5}` Form):**
For every `ℓ ≥ 2`, `p > 0`, and `ℓ`-bounded hypergraph `H` on `X` that is not `p`-small, there exists
`m ≤ (25 · 2^24 · p · log ℓ) · |X|` (capped at `|X|`) such that a uniformly random `m`-subset of `X`
belongs to `⟨H⟩` with probability at least `1 - 8 · (log ℓ)^{-2/5}`. -/
theorem park_pham_uniform_subset_theorem {X : Finset α} {H : Finset (Finset α)} {ℓ p : ℝ}
    (hH : IsBoundedHypergraph X H ℓ) (hℓ : 2 ≤ ℓ) (hp : 0 < p) (hnot : ¬ IsPSmall X H p) :
    ∃ m : ℕ, m ≤ X.card ∧
      (m : ℝ) ≤ (25 * (2 : ℝ) ^ 24) * p * Real.log ℓ * (X.card : ℝ) ∧
      1 - 8 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) ≤ unifProb X m (upSet X H) := by
  have hlogℓ_lb : (1 : ℝ) / 2 < Real.log ℓ :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hℓ)
  have hlogℓ_pos : 0 < Real.log ℓ := by linarith
  have hlog10_lb : (1 : ℝ) / 11 < Real.log ((10 : ℝ) / 9) := inv_eleven_lt_log_ten_ninths
  have hlog10_pos : 0 < Real.log ((10 : ℝ) / 9) := by linarith
  set L0 : ℝ := (2 : ℝ) ^ 24
  have hL0_ge : (2 : ℝ) ^ 21 ≤ L0 := by norm_num [L0]
  set γ : ℕ := Nat.floor (Real.log ℓ / Real.log ((10 : ℝ) / 9)) + 1
  set s : ℕ := Nat.ceil (Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9)))
  set sq : ℝ := max 1 (Real.sqrt (Real.log ℓ))
  let Lf : ℕ → ℝ := fun i => if i + s < γ then L0 else L0 * sq
  let wf : ℕ → ℕ := fun i => Nat.floor (Lf i * p * (X.card : ℝ))
  let sched : List (ℕ × ℝ) := (List.range γ).map (fun i => (wf i, Lf i))
  have hlen : sched.length = γ := by simp [sched]
  have hsum_le_bound : ((sched.map Prod.fst).sum : ℝ) ≤
      (25 * L0) * p * Real.log ℓ * (X.card : ℝ) := by
    have hmap : sched.map Prod.fst = (List.range γ).map wf := by
      simp [sched, List.map_map, Function.comp]
    have hlist_sum : (((List.range γ).map wf).sum : ℝ) = ∑ i ∈ Finset.range γ, (wf i : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
      simp only [Function.comp_apply, List.toFinset_range]
    rw [hmap, hlist_sum]
    have hwf_le : ∀ i, (wf i : ℝ) ≤ Lf i * p * (X.card : ℝ) :=
      fun i => Nat.floor_le (by
        have hLpos : 0 < Lf i := by
          unfold Lf; split_ifs <;> positivity
        positivity)
    have hγ_le : (γ : ℝ) ≤ 13 * Real.log ℓ := by
      have hfl : (Nat.floor (Real.log ℓ / Real.log ((10 : ℝ) / 9)) : ℝ) ≤
          Real.log ℓ / Real.log ((10 : ℝ) / 9) :=
        Nat.floor_le (div_nonneg hlogℓ_pos.le hlog10_pos.le)
      have hdiv : Real.log ℓ / Real.log ((10 : ℝ) / 9) ≤ 11 * Real.log ℓ := by
        rw [div_le_iff₀ hlog10_pos]; nlinarith
      push_cast [γ]; linarith
    have hsq_le : sq ≤ 2 * Real.sqrt (Real.log ℓ) := by
      unfold sq
      refine max_le ?_ (by linarith [Real.sqrt_nonneg (Real.log ℓ)])
      have : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log ℓ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hs_le : (s : ℝ) ≤ 6 * Real.sqrt (Real.log ℓ) := by
      have hceil : (s : ℝ) ≤ Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9)) + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      have hdiv : Real.log ℓ / Real.log ((10 : ℝ) / 9) ≤ 16 * Real.log ℓ := by
        rw [div_le_iff₀ hlog10_pos]; nlinarith
      have hrt : Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9)) ≤ 4 * Real.sqrt (Real.log ℓ) := by
        calc Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9))
            ≤ Real.sqrt (16 * Real.log ℓ) := Real.sqrt_le_sqrt hdiv
          _ = Real.sqrt 16 * Real.sqrt (Real.log ℓ) := Real.sqrt_mul (by norm_num) _
          _ = 4 * Real.sqrt (Real.log ℓ) := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt (Real.log ℓ) := by
        have : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log ℓ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      linarith
    have hLsum : ∑ i ∈ Finset.range γ, Lf i ≤ 25 * L0 * Real.log ℓ := by
      have hsplit : ∑ i ∈ Finset.range γ, Lf i ≤
          ∑ _i ∈ Finset.range γ, L0 +
          ∑ _i ∈ (Finset.range γ).filter (fun i => ¬ i + s < γ), L0 * sq := by
        rw [Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold Lf; split_ifs
        · linarith
        · linarith [show (0 : ℝ) ≤ L0 by positivity]
      have hcard_tail : ((Finset.range γ).filter (fun i => ¬ i + s < γ)).card ≤ s := by
        have hsub : (Finset.range γ).filter (fun i => ¬ i + s < γ) ⊆
            (Finset.range s).image (fun j => γ - 1 - j) := by
          intro i hi
          have hlt := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          have hge := (Finset.mem_filter.1 hi).2
          push Not at hge
          exact Finset.mem_image.2 ⟨γ - 1 - i, Finset.mem_range.2 (by omega), by omega⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      have hsq_s : (s : ℝ) * sq ≤ 12 * Real.log ℓ := by
        calc (s : ℝ) * sq
            ≤ (6 * Real.sqrt (Real.log ℓ)) * (2 * Real.sqrt (Real.log ℓ)) :=
              mul_le_mul hs_le hsq_le (le_trans zero_le_one (le_max_left _ _)) (by positivity)
          _ = 12 * (Real.sqrt (Real.log ℓ) * Real.sqrt (Real.log ℓ)) := by ring
          _ = 12 * Real.log ℓ := by rw [Real.mul_self_sqrt hlogℓ_pos.le]
      calc ∑ i ∈ Finset.range γ, Lf i
          ≤ (γ : ℝ) * L0 + (((Finset.range γ).filter (fun i => ¬ i + s < γ)).card : ℝ) * (L0 * sq) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hsplit
        _ ≤ (13 * Real.log ℓ) * L0 + (s : ℝ) * (L0 * sq) :=
            add_le_add (mul_le_mul_of_nonneg_right hγ_le (by positivity))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_tail) (by positivity))
        _ = 13 * L0 * Real.log ℓ + L0 * ((s : ℝ) * sq) := by ring
        _ ≤ 13 * L0 * Real.log ℓ + L0 * (12 * Real.log ℓ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_s (by positivity))
        _ = 25 * L0 * Real.log ℓ := by ring
    calc ∑ i ∈ Finset.range γ, (wf i : ℝ)
        ≤ ∑ i ∈ Finset.range γ, Lf i * p * (X.card : ℝ) :=
          Finset.sum_le_sum fun i _ => hwf_le i
      _ = (∑ i ∈ Finset.range γ, Lf i) * (p * (X.card : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (25 * L0 * Real.log ℓ) * (p * (X.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hLsum (by positivity)
      _ = (25 * L0) * p * Real.log ℓ * (X.card : ℝ) := by ring
  by_cases hbig : X.card < (sched.map Prod.fst).sum
  · refine ⟨X.card, le_rfl, le_trans (by exact_mod_cast hbig.le) hsum_le_bound, ?_⟩
    have hHne : H.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      exact hnot ⟨∅, by simp, by simp [he], by norm_num⟩
    obtain ⟨S, hS⟩ := hHne
    have hXmem : X ∈ upSet X H := mem_upSet.2 ⟨Subset.rfl, S, hS, hH.1 S hS⟩
    unfold unifProb
    have heq : X.powersetCard X.card ∩ upSet X H = {X} := by
      ext A; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_of_subset_of_card_le h.1.1 (by omega),
        fun h => by subst h; exact ⟨⟨Subset.rfl, rfl⟩, hXmem⟩⟩
    rw [heq]; simp only [Finset.card_singleton, Nat.choose_self, Nat.cast_one, div_one]
    have : 0 ≤ 8 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hlogℓ_pos.le _)
    linarith
  · push Not at hbig
    refine ⟨(sched.map Prod.fst).sum, hbig, hsum_le_bound, ?_⟩
    have hlb : ∀ i < γ, 1 ≤ ((9 : ℝ) / 10) ^ i * ℓ := by
      intro i hi
      have hi_le : (i : ℝ) ≤ Real.log ℓ / Real.log ((10 : ℝ) / 9) :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hi)
          (Nat.floor_le (div_nonneg hlogℓ_pos.le hlog10_pos.le))
      have hexp : ((10 : ℝ) / 9) ^ i ≤ ℓ := by
        rw [← Real.exp_log (lt_of_lt_of_le (by norm_num) hℓ),
          ← Real.exp_log (by positivity : (0 : ℝ) < ((10 : ℝ) / 9) ^ i), Real.log_pow]
        exact Real.exp_le_exp.2 ((le_div_iff₀ hlog10_pos).1 hi_le)
      calc (1 : ℝ) = ((9 : ℝ) / 10) ^ i * ((10 : ℝ) / 9) ^ i := by rw [← mul_pow]; norm_num
        _ ≤ ((9 : ℝ) / 10) ^ i * ℓ := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hlast : ((9 : ℝ) / 10) ^ γ * ℓ < 1 := by
      have hexp : ℓ < ((10 : ℝ) / 9) ^ γ := by
        rw [← Real.exp_log (lt_of_lt_of_le (by norm_num) hℓ),
          ← Real.exp_log (by positivity : (0 : ℝ) < ((10 : ℝ) / 9) ^ γ), Real.log_pow]
        exact Real.exp_lt_exp.2 ((div_lt_iff₀ hlog10_pos).1 (by push_cast [γ]; exact Nat.lt_floor_add_one _))
      calc ((9 : ℝ) / 10) ^ γ * ℓ
          < ((9 : ℝ) / 10) ^ γ * ((10 : ℝ) / 9) ^ γ :=
            mul_lt_mul_of_pos_left hexp (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have hbound := park_pham_iter_prob_ge hp hnot hbig hH (by rwa [hlen])
      (fun q hq => by
        rcases List.mem_map.1 hq with ⟨i, _, rfl⟩
        refine ⟨?_, (Nat.lt_floor_add_one _).le⟩
        unfold Lf; split_ifs
        · exact hL0_ge
        · calc (2 : ℝ) ^ 21 ≤ L0 := hL0_ge
            _ = L0 * 1 := (mul_one _).symm
            _ ≤ L0 * sq := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (by rwa [hlen])
    rw [hlen] at hbound
    -- Split the expected cover sum into Phase 1 (i + s < γ) and Phase 2 (i + s ≥ γ)
    have hsum_le : (Finset.range γ).sum (fun i =>
        ((sched.getD i (0, 1)).2) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ i * ℓ))) ≤
        4 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
      have heq_get : ∀ i ∈ Finset.range γ, (sched.getD i (0, 1)).2 = Lf i := by
        intro i hi
        simp [List.getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hi), sched]
      rw [Finset.sum_congr rfl fun i hi => by rw [heq_get i hi]]
      rw [← Finset.sum_range_reflect]
      have hℓlast : 1 ≤ ((9 : ℝ) / 10) ^ (γ - 1) * ℓ := hlb (γ - 1) (by omega)
      have hfac : ∀ k ∈ Finset.range γ,
          ((10 : ℝ) / 9) ^ k ≤ ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ := by
        intro k hk
        have hk_lt : k < γ := Finset.mem_range.1 hk
        have hadd : (γ - 1 - k) + k = γ - 1 := by omega
        have hsplit : ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ =
            ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) := by
          calc ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ
              = ((10 : ℝ) / 9) ^ k * ((9 : ℝ) / 10) ^ k * ((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ := by
                have : ((10 : ℝ) / 9) ^ k * ((9 : ℝ) / 10) ^ k = 1 := by
                  rw [← mul_pow]; norm_num
                rw [this, one_mul]
            _ = ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1 - k + k) * ℓ) := by
                rw [pow_add]; ring
            _ = ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) := by rw [hadd]
        rw [hsplit]
        calc ((10 : ℝ) / 9) ^ k = ((10 : ℝ) / 9) ^ k * 1 := (mul_one _).symm
          _ ≤ ((10 : ℝ) / 9) ^ k * (((9 : ℝ) / 10) ^ (γ - 1) * ℓ) :=
              mul_le_mul_of_nonneg_left hℓlast (by positivity)
      have hsplit : (Finset.range γ).sum (fun k =>
          (Lf (γ - 1 - k)) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ))) ≤
          (Finset.range γ).sum (fun k =>
            if s ≤ k then L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)
            else (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < γ := Finset.mem_range.1 hk
        have hcond : (γ - 1 - k) + s < γ ↔ s ≤ k := by omega
        unfold Lf
        simp only [hcond]
        split_ifs
        · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hfac k hk])
        · exact Real.rpow_le_rpow_of_exponent_le
            (by calc (1 : ℝ) ≤ L0 := by linarith
                  _ ≤ L0 * sq := by nlinarith [le_max_left (1 : ℝ) (Real.sqrt (Real.log ℓ))])
            (by linarith [hfac k hk])
      -- Bound Phase 1: ∑_{k ≥ s} L0 ^ (-4/5 * (10/9)^k) ≤ 2 * (log ℓ)^(-2/5)
      have hp1 : (Finset.range γ).sum (fun k =>
          if s ≤ k then L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k) else 0) ≤
          2 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.range γ).filter (fun k => s ≤ k) ⊆
            (Finset.range γ).image (fun j => s + j) := by
          intro k hk
          have hk_lt := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
          have hk_ge := (Finset.mem_filter.1 hk).2
          exact Finset.mem_image.2 ⟨k - s, Finset.mem_range.2 (by omega), by omega⟩
        have hpow_lb : Real.log ℓ / 22 ≤ ((10 : ℝ) / 9) ^ s := by
          have hs_mul : Real.sqrt (Real.log ℓ * Real.log ((10 : ℝ) / 9)) ≤
              (s : ℝ) * Real.log ((10 : ℝ) / 9) := by
            have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9)))) hlog10_pos.le
            have h2 : Real.sqrt (Real.log ℓ / Real.log ((10 : ℝ) / 9)) * Real.log ((10 : ℝ) / 9) =
                Real.sqrt (Real.log ℓ * Real.log ((10 : ℝ) / 9)) := by
              rw [Real.sqrt_div hlogℓ_pos.le]
              have hr := Real.mul_self_sqrt hlog10_pos.le
              field_simp [(Real.sqrt_pos.2 hlog10_pos).ne']
              rw [Real.sqrt_mul hlog10_pos.le, ← mul_assoc, hr, mul_comm]
            linarith
          have htay : ((s : ℝ) * Real.log ((10 : ℝ) / 9)) ^ 2 / 2 ≤
              Real.exp ((s : ℝ) * Real.log ((10 : ℝ) / 9)) := by
            have h := Real.sum_le_exp_of_nonneg
              (mul_nonneg (Nat.cast_nonneg s) hlog10_pos.le) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
            norm_num at h
            linarith [mul_nonneg (Nat.cast_nonneg s) hlog10_pos.le]
          have hsq : Real.log ℓ * Real.log ((10 : ℝ) / 9) ≤
              ((s : ℝ) * Real.log ((10 : ℝ) / 9)) ^ 2 := by
            have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_mul 2
            rwa [Real.sq_sqrt (mul_nonneg hlogℓ_pos.le hlog10_pos.le)] at h
          have heq_exp : Real.exp ((s : ℝ) * Real.log ((10 : ℝ) / 9)) = ((10 : ℝ) / 9) ^ s := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
          linarith [mul_le_mul_of_nonneg_left hlog10_lb.le hlogℓ_pos.le]
        have hL0_pow : L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s) ≤ (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < L0),
            Real.rpow_def_of_pos hlogℓ_pos]
          refine Real.exp_le_exp.2 ?_
          have hlogL0 : 12 ≤ Real.log L0 := by
            change 12 ≤ Real.log ((2 : ℝ) ^ (24 : ℕ))
            rw [Real.log_pow]; push_cast; linarith [half_lt_log_two]
          have hloglog : Real.log (Real.log ℓ) ≤ Real.log ℓ := by
            linarith [Real.log_le_sub_one_of_pos hlogℓ_pos]
          have h1 : Real.log ℓ / 22 * 12 ≤ ((10 : ℝ) / 9) ^ s * Real.log L0 :=
            mul_le_mul hpow_lb hlogL0 (by norm_num) (by positivity)
          nlinarith
        calc ∑ k ∈ (Finset.range γ).filter (fun k => s ≤ k),
                L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)
            ≤ ∑ k ∈ (Finset.range γ).image (fun j => s + j),
                L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (by positivity) _
          _ = ∑ j ∈ Finset.range γ, L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ (s + j)) :=
              Finset.sum_image (fun _ _ _ _ h => by omega)
          _ ≤ ∑ j ∈ Finset.range γ,
                (L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s)) ^ ((1 : ℝ) * ((10 : ℝ) / 9) ^ j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ L0), pow_add]
              exact le_of_eq (by congr 1; ring)
          _ ≤ ∑ j ∈ Finset.range γ,
                L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s) * ((1 : ℝ) / 2) ^ j := by
              refine Finset.sum_le_sum fun j _ => ?_
              set B := L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s)
              have hBpos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
              have hB_le : B ≤ 1 / 2 := by
                have h1 : B ≤ L0 ^ (-(4 : ℝ) / 5) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith)
                    (by linarith [one_le_pow₀ (n := s) (by norm_num : (1 : ℝ) ≤ 10 / 9)])
                refine le_trans h1 ?_
                rw [show -(4 : ℝ) / 5 = -((4 : ℝ) / 5) by ring,
                  Real.rpow_neg (by positivity : (0 : ℝ) ≤ L0), one_div]
                refine inv_anti₀ (by norm_num) ?_
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                  _ ≤ (2 : ℝ) ^ ((24 : ℝ) * (4 / 5)) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = L0 ^ ((4 : ℝ) / 5) := by
                      rw [show L0 = (2 : ℝ) ^ (24 : ℝ) by norm_num [L0],
                        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have hbern : 1 + (j : ℝ) / 9 ≤ ((10 : ℝ) / 9) ^ j := by
                have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 9) j
                rw [show (1 : ℝ) + 1 / 9 = 10 / 9 by norm_num] at h
                rw [show (j : ℝ) / 9 = (j : ℝ) * (1 / 9) by ring]
                exact h
              have hstep : B ^ ((1 : ℝ) * ((10 : ℝ) / 9) ^ j) ≤ B * (B ^ ((1 : ℝ) / 9)) ^ j := by
                rw [one_mul, ← Real.rpow_natCast (B ^ ((1 : ℝ) / 9)) j, ← Real.rpow_mul hBpos.le,
                  show B * B ^ ((1 : ℝ) / 9 * j) = B ^ (1 : ℝ) * B ^ ((1 : ℝ) / 9 * j) by rw [Real.rpow_one],
                  ← Real.rpow_add hBpos]
                exact Real.rpow_le_rpow_of_exponent_ge hBpos (by linarith) (by linarith)
              have hB9 : B ^ ((1 : ℝ) / 9) ≤ 1 / 2 := by
                calc B ^ ((1 : ℝ) / 9)
                    = L0 ^ (-(4 : ℝ) / 45 * ((10 : ℝ) / 9) ^ s) := by
                      simp only [B]; rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ L0)]; congr 1; ring
                  _ ≤ L0 ^ (-(4 : ℝ) / 45) :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith)
                        (by linarith [one_le_pow₀ (n := s) (by norm_num : (1 : ℝ) ≤ 10 / 9)])
                  _ ≤ 1 / 2 := by
                      rw [show (-(4 : ℝ) / 45) = -((4 : ℝ) / 45) by ring,
                        Real.rpow_neg (by positivity : (0 : ℝ) ≤ L0), one_div]
                      refine inv_anti₀ (by norm_num) ?_
                      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                        _ ≤ (2 : ℝ) ^ ((24 : ℝ) * (4 / 45)) :=
                            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                        _ = L0 ^ ((4 : ℝ) / 45) := by
                            rw [show L0 = (2 : ℝ) ^ (24 : ℝ) by norm_num [L0],
                              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              exact le_trans hstep
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hBpos.le _) hB9 j) hBpos.le)
          _ = L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s) *
                ∑ j ∈ Finset.range γ, ((1 : ℝ) / 2) ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ s) * 2 :=
              mul_le_mul_of_nonneg_left (geom_sum_half_le_two γ) (Real.rpow_nonneg (by positivity) _)
          _ ≤ 2 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by linarith
      -- Bound Phase 2: ∑_{k < s} (L0 * sq) ^ (-4/5 * (10/9)^k) ≤ 2 * (log ℓ)^(-2/5)
      have hp2 : (Finset.range γ).sum (fun k =>
          if s ≤ k then 0 else (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) ≤
          2 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
        have hL1_ge : (2 : ℝ) ^ 21 ≤ L0 * sq := by
          calc (2 : ℝ) ^ 21 ≤ L0 := hL0_ge
            _ = L0 * 1 := (mul_one _).symm
            _ ≤ L0 * sq := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        have hle1 : (Finset.range γ).sum (fun k =>
            if s ≤ k then 0 else (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) ≤
            (Finset.range γ).sum (fun k => (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) :=
          Finset.sum_le_sum fun k _ => by
            split_ifs
            · exact Real.rpow_nonneg (by positivity) _
            · exact le_rfl
        have hle2 := exp_tail_sum_le (γ := γ) hL1_ge
        have hL1_pow : (L0 * sq) ^ (-(4 : ℝ) / 5) ≤ (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
          have hrt_le : Real.sqrt (Real.log ℓ) ≤ L0 * sq := by
            calc Real.sqrt (Real.log ℓ) = 1 * Real.sqrt (Real.log ℓ) := (one_mul _).symm
              _ ≤ L0 * sq := mul_le_mul (by norm_num [L0]) (le_max_right _ _)
                  (Real.sqrt_nonneg _) (by positivity)
          calc (L0 * sq) ^ (-(4 : ℝ) / 5)
              ≤ (Real.sqrt (Real.log ℓ)) ^ (-(4 : ℝ) / 5) :=
                Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hlogℓ_pos) hrt_le (by norm_num)
            _ = ((Real.log ℓ) ^ ((1 : ℝ) / 2)) ^ (-(4 : ℝ) / 5) := by
                rw [Real.sqrt_eq_rpow]
            _ = (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by
                rw [← Real.rpow_mul hlogℓ_pos.le]; congr 1; ring
        linarith
      calc (Finset.range γ).sum (fun k =>
              (Lf (γ - 1 - k)) ^ (-(4 : ℝ) / 5 * (((9 : ℝ) / 10) ^ (γ - 1 - k) * ℓ)))
          ≤ (Finset.range γ).sum (fun k =>
              if s ≤ k then L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)
              else (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) := hsplit
        _ = (Finset.range γ).sum (fun k =>
              if s ≤ k then L0 ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k) else 0) +
            (Finset.range γ).sum (fun k =>
              if s ≤ k then 0 else (L0 * sq) ^ (-(4 : ℝ) / 5 * ((10 : ℝ) / 9) ^ k)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        _ ≤ 2 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) + 2 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) :=
            add_le_add hp1 hp2
        _ = 4 * (Real.log ℓ) ^ (-(2 : ℝ) / 5) := by ring
    linarith

/-- **Park–Pham (2024) Proof of the Kahn–Kalai Threshold Theorem (Theorem 1.1):**
With explicit universal constant `K = 26 * 2 ^ 24`, every finite set `X` and nontrivial increasing
property `F ⊆ X.powerset` satisfies
`p_c(F) ≤ K * q(F) * log(ℓ(F))`. -/
theorem kahn_kalai_threshold_theorem {X : Finset α} {F : Finset (Finset α)}
    (hF : IsNontrivialUpSet X F) :
    threshold X F ≤ (26 * (2 : ℝ) ^ 24) * expectThreshold X F * Real.log (minElemBound F : ℝ) := by
  set K : ℝ := 26 * (2 : ℝ) ^ 24
  set L0 : ℝ := (2 : ℝ) ^ 24
  set ℓ : ℝ := (minElemBound F : ℝ)
  have hℓ2 : 2 ≤ ℓ := by show (2 : ℝ) ≤ (minElemBound F : ℝ); exact_mod_cast two_le_minElemBound F
  have hlogℓ_lb : (1 : ℝ) / 2 < Real.log ℓ :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hℓ2)
  have hlogℓ_pos : 0 < Real.log ℓ := by linarith
  have hK_pos : 0 < K := by positivity
  obtain ⟨hthr_mem, hthr_val⟩ := threshold_spec hF
  by_contra hgt; push Not at hgt
  -- Pick q strictly between q(F) and p_c(F) / (K * log ℓ)
  set bound := threshold X F / (K * Real.log ℓ)
  have hq_lt_bound : expectThreshold X F < bound := by
    rw [lt_div_iff₀ (mul_pos hK_pos hlogℓ_pos)]; linarith
  let q : ℝ := (expectThreshold X F + bound) / 2
  have hq_gt : expectThreshold X F < q := by show expectThreshold X F < (expectThreshold X F + bound) / 2; linarith
  have hq_pos : 0 < q := lt_trans (expectThreshold_pos hF) hq_gt
  have hq_lt : q < bound := by show (expectThreshold X F + bound) / 2 < bound; linarith
  have hnotF : ¬ IsPSmall X F q := not_isPSmall_of_expectThreshold_lt hF hq_gt
  have hnotH : ¬ IsPSmall X (minElements F) q := by
    intro hs
    exact hnotF (by
      rw [← upSet_minElements_eq hF.1]
      exact (isPSmall_upSet_iff (minElements_isBounded hF.1).1).2 hs)
  have hnq : (1 : ℝ) / 2 < (X.card : ℝ) * q := card_mul_gt_half_of_not_isPSmall hF hq_pos.le hnotF
  set γ : ℕ := Nat.floor (Real.log ℓ / Real.log ((10 : ℝ) / 9)) + 1
  set w : ℕ := Nat.floor (L0 * q * (X.card : ℝ))
  set m : ℕ := γ * w
  set p' : ℝ := 2 * (γ : ℝ) * L0 * q
  have hlog10_lb : (1 : ℝ) / 11 < Real.log ((10 : ℝ) / 9) := inv_eleven_lt_log_ten_ninths
  have hγ_le : (γ : ℝ) ≤ 13 * Real.log ℓ := by
    have hfl := Nat.floor_le (div_nonneg hlogℓ_pos.le (by linarith : (0 : ℝ) ≤ Real.log ((10 : ℝ) / 9)))
    have hdiv : Real.log ℓ / Real.log ((10 : ℝ) / 9) ≤ 11 * Real.log ℓ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    push_cast [γ]; linarith
  have hp'_lt : p' < threshold X F := by
    calc p' = 2 * (γ : ℝ) * L0 * q := rfl
      _ ≤ 2 * (13 * Real.log ℓ) * L0 * q := by nlinarith
      _ = K * Real.log ℓ * q := by simp only [K, L0]; ring
      _ < K * Real.log ℓ * bound := mul_lt_mul_of_pos_left hq_lt (mul_pos hK_pos hlogℓ_pos)
      _ = threshold X F := mul_div_cancel₀ _ (mul_pos hK_pos hlogℓ_pos).ne'
  have hp'_le1 : p' ≤ 1 := le_trans hp'_lt.le hthr_mem.2
  have hp'_pos : 0 < p' := by
    have hγ_pos : 0 < γ := Nat.succ_pos _
    positivity
  have hm_le_half : (m : ℝ) ≤ p' * (X.card : ℝ) / 2 := by
    have hw_le : (w : ℝ) ≤ L0 * q * (X.card : ℝ) := Nat.floor_le (by positivity)
    calc (m : ℝ) = (γ : ℝ) * (w : ℝ) := by push_cast [m]; rfl
      _ ≤ (γ : ℝ) * (L0 * q * (X.card : ℝ)) := mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg _)
      _ = p' * (X.card : ℝ) / 2 := by simp only [p']; ring
  have hm_le_card : m ≤ X.card := by
    have : (m : ℝ) ≤ (X.card : ℝ) := by
      calc (m : ℝ) ≤ p' * (X.card : ℝ) / 2 := hm_le_half
        _ ≤ 1 * (X.card : ℝ) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
        _ ≤ (X.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) X.card]
    exact_mod_cast this
  have hconst := park_pham_const_tail (L := L0) (minElements_isBounded hF.1) (by linarith)
    (by norm_num [L0]) hq_pos hnotH
  dsimp only at hconst
  rw [min_eq_right hm_le_card, upSet_minElements_eq hF.1] at hconst
  have hL0_err : 4 * L0 ^ (-(4 : ℝ) / 5) ≤ 1 / 100 := by
    rw [show -(4 : ℝ) / 5 = -((4 : ℝ) / 5) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ L0)]
    have hbig : (400 : ℝ) ≤ L0 ^ ((4 : ℝ) / 5) := by
      calc (400 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((24 : ℝ) * (4 / 5)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = L0 ^ ((4 : ℝ) / 5) := by
            rw [show L0 = (2 : ℝ) ^ (24 : ℝ) by norm_num [L0],
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1 : ℝ) / 100 = 4 * (400 : ℝ)⁻¹ by norm_num]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hbig) (by norm_num)
  have hunif_ge : (99 : ℝ) / 100 ≤ unifProb X m F := by linarith
  have hmean_ge : (2000 : ℝ) ≤ p' * (X.card : ℝ) := by
    have hγ1 : (1 : ℝ) ≤ γ := by exact_mod_cast Nat.succ_pos _
    have h1 : L0 * ((X.card : ℝ) * q) ≤ p' * (X.card : ℝ) := by
      show L0 * ((X.card : ℝ) * q) ≤ 2 * (γ : ℝ) * L0 * q * (X.card : ℝ)
      nlinarith [show (0 : ℝ) ≤ L0 * q * (X.card : ℝ) by positivity]
    norm_num [L0] at h1
    linarith
  have hcheb := prodProb_card_lt_half_mean_le_chebyshev hp'_pos hp'_le1 (card_pos_of_nontrivial hF)
  have htail_ge : (99 : ℝ) / 100 ≤ prodProb X p' (X.powerset.filter fun A => m ≤ A.card) := by
    have hsub : X.powerset.filter (fun A => (A.card : ℝ) < p' * X.card / 2) ⊇
        X.powerset \ (X.powerset.filter fun A => m ≤ A.card) := by
      intro A hA
      rcases Finset.mem_sdiff.1 hA with ⟨hAX, hnotm⟩
      refine Finset.mem_filter.2 ⟨hAX, ?_⟩
      have hlt : A.card < m := by
        by_contra hge; push Not at hge
        exact hnotm (Finset.mem_filter.2 ⟨hAX, hge⟩)
      exact lt_of_lt_of_le (by exact_mod_cast hlt) hm_le_half
    have hbad : prodProb X p' (X.powerset \ (X.powerset.filter fun A => m ≤ A.card)) ≤ 1 / 500 := by
      calc prodProb X p' (X.powerset \ (X.powerset.filter fun A => m ≤ A.card))
          ≤ prodProb X p' (X.powerset.filter fun A => (A.card : ℝ) < p' * X.card / 2) :=
            prodProb_mono_set hp'_pos.le hp'_le1 hsub
        _ ≤ 4 / (p' * X.card) := hcheb
        _ ≤ 4 / 2000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmean_ge
        _ = 1 / 500 := by norm_num
    have hsdiff := prodProb_sdiff_eq_one_sub (X := X) (p := p')
      (F := X.powerset.filter fun A => m ≤ A.card)
      (fun A hA => Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)
    linarith
  have hprob_gt : (1 : ℝ) / 2 < prodProb X p' F := by
    have hcond := prodProb_ge_unifProb_mul_tail hF.1 hp'_pos.le hp'_le1 hm_le_card
    nlinarith
  have hmono := prodProb_strictMono_p_of_nontrivial hF hp'_pos.le hp'_lt hthr_mem.2
  linarith

end ParkPham

/-! ### Section 4: Mossel–Niles-Weed–Sun–Zadik (2022) Bayesian-Planting & Second-Moment Spread Lemma -/

section MNSZ

variable {α : Type*}

/-- Likelihood ratio (Radon–Nikodym derivative) `Z_y = ∑_{a' ⊆ y} ν(a') / q ^ |a'|`. -/
noncomputable def partitionFunc (X : Finset α) (ν : Finset α → ℝ) (q : ℝ) (y : Finset α) : ℝ :=
  ∑ a' ∈ X.powerset.filter (· ⊆ y), ν a' / q ^ a'.card

/-- Truncated likelihood ratio `Z_y(a, δ) = ∑_{a' ⊆ y, |a' ∩ a| > δ |a|} ν(a') / q ^ |a'|`. -/
noncomputable def partitionFuncTail (X : Finset α) (ν : Finset α → ℝ) (q δ : ℝ)
    (a y : Finset α) : ℝ :=
  ∑ a' ∈ X.powerset.filter (fun a' => a' ⊆ y ∧ δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
    ν a' / q ^ a'.card

/-- Conditional law of `A'` given observation `Y = y` in the planted model. -/
noncomputable def posteriorProb (X : Finset α) (ν : Finset α → ℝ) (q : ℝ)
    (y a' : Finset α) : ℝ :=
  if a' ⊆ y ∧ 0 < partitionFunc X ν q y then
    ν a' / (q ^ a'.card * partitionFunc X ν q y)
  else 0

/-- Joint law `P_q(a, v, a')` of signal `A ~ ν`, independent noise `V ~ μ_q`, and posterior sample
`A' ~ ν(· | A ∪ V)` in the MNSZ planted model. -/
noncomputable def plantedJoint (X : Finset α) (ν : Finset α → ℝ) (q : ℝ)
    (a v a' : Finset α) : ℝ :=
  ν a * prodWeight X q v * posteriorProb X ν q (a ∪ v) a'

private lemma sum_prodWeight_of_union_eq {X a y : Finset α} {q : ℝ}
    (haX : a ⊆ X) (hyX : y ⊆ X) (hq : 0 < q) :
    ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y), prodWeight X q v =
      if a ⊆ y then prodWeight X q y / q ^ a.card else 0 := by
  by_cases hay : a ⊆ y
  · simp only [hay, ↓reduceIte]
    have hbij : ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y), prodWeight X q v =
        ∑ u ∈ a.powerset, prodWeight X q ((y \ a) ∪ u) := by
      refine Finset.sum_bij (fun v _ => v ∩ a) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_powerset.2 Finset.inter_subset_right
      · intro v₁ hv₁ v₂ hv₂ hEq
        have u1 : a ∪ v₁ = y := (Finset.mem_filter.1 hv₁).2
        have u2 : a ∪ v₂ = y := (Finset.mem_filter.1 hv₂).2
        ext x
        have hx1 := Finset.ext_iff.1 u1 x
        have hx2 := Finset.ext_iff.1 u2 x
        have hxi := Finset.ext_iff.1 hEq x
        simp only [Finset.mem_union, Finset.mem_inter] at hx1 hx2 hxi
        by_cases hxa : x ∈ a
        · simpa [hxa] using hxi
        · have : x ∈ v₁ ↔ x ∈ y := by simpa [hxa] using hx1
          have : x ∈ v₂ ↔ x ∈ y := by simpa [hxa] using hx2
          tauto
      · intro u hu
        have hua : u ⊆ a := Finset.mem_powerset.1 hu
        refine ⟨(y \ a) ∪ u, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.union_subset (Finset.sdiff_subset.trans hyX) (hua.trans haX)), ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (h | ⟨hx, _⟩ | hx)
            · exact hay h
            · exact hx
            · exact hay (hua hx)
          · intro hx
            by_cases hxa : x ∈ a
            · exact Or.inl hxa
            · exact Or.inr (Or.inl ⟨hx, hxa⟩)
        · ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨_, hna⟩ | hxu, hxa⟩
            · exact absurd hxa hna
            · exact hxu
          · intro hxu; exact ⟨Or.inr hxu, hua hxu⟩
      · intro v hv
        have huv : a ∪ v = y := (Finset.mem_filter.1 hv).2
        congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        have hx := Finset.ext_iff.1 huv x
        simp only [Finset.mem_union] at hx
        by_cases hxa : x ∈ a
        · simp [hxa]
        · simpa [hxa] using hx
    rw [hbij]
    have hdisj_u : ∀ u ∈ a.powerset, Disjoint (y \ a) u := fun u hu =>
      Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_powerset.1 hu h2)
    have hfactor : ∀ u ∈ a.powerset, prodWeight X q ((y \ a) ∪ u) =
        (q ^ (y.card - a.card) * (1 - q) ^ (X.card - y.card)) *
          (q ^ u.card * (1 - q) ^ (a.card - u.card)) := by
      intro u hu
      have hcard_u : ((y \ a) ∪ u).card = (y.card - a.card) + u.card := by
        rw [Finset.card_union_of_disjoint (hdisj_u u hu), Finset.card_sdiff_of_subset hay]
      have hle_u : u.card ≤ a.card := Finset.card_le_card (Finset.mem_powerset.1 hu)
      have hle_ay : a.card ≤ y.card := Finset.card_le_card hay
      have hle_yX : y.card ≤ X.card := Finset.card_le_card hyX
      have hsub : X.card - ((y \ a) ∪ u).card = (X.card - y.card) + (a.card - u.card) := by omega
      unfold prodWeight
      rw [hsub, hcard_u, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hsum_a : ∑ u ∈ a.powerset, q ^ u.card * (1 - q) ^ (a.card - u.card) = 1 :=
      sum_prodWeight_eq_one a q
    rw [hsum_a, mul_one]
    unfold prodWeight
    have hle_ay : a.card ≤ y.card := Finset.card_le_card hay
    have hsplit : q ^ y.card = q ^ (y.card - a.card) * q ^ a.card := by
      rw [← pow_add, Nat.sub_add_cancel hle_ay]
    rw [hsplit]
    field_simp [(pow_pos hq a.card).ne']
  · simp only [hay, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have heq : a ∪ v = y := (Finset.mem_filter.1 hv).2
    exact absurd (heq ▸ Finset.subset_union_left) hay

private lemma partitionFunc_pos_of_mem {X a y : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hν : IsProbDist X ν) (haX : a ⊆ X) (ha_pos : 0 < ν a) (hay : a ⊆ y) (hq : 0 < q) :
    0 < partitionFunc X ν q y := by
  have hmem : a ∈ X.powerset.filter (· ⊆ y) := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 haX, hay⟩
  have hterm : 0 < ν a / q ^ a.card := div_pos ha_pos (pow_pos hq a.card)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun a' _ => div_nonneg (hν.1 a') (pow_nonneg hq.le a'.card)) hmem)

lemma plantedJoint_nonneg {X a v a' : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hν : IsProbDist X ν) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ plantedJoint X ν q a v a' := by
  unfold plantedJoint posteriorProb
  refine mul_nonneg (mul_nonneg (hν.1 a) (prodWeight_nonneg hq0.le hq1)) ?_
  split_ifs with h
  · exact div_nonneg (hν.1 a') (mul_nonneg (pow_nonneg hq0.le _) h.2.le)
  · exact le_rfl

lemma sum_posteriorProb_eq_one {X y : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hq : 0 < q) (hZ : 0 < partitionFunc X ν q y) :
    ∑ a' ∈ X.powerset, posteriorProb X ν q y a' = 1 := by
  unfold posteriorProb
  simp only [hZ, and_true, ← Finset.sum_filter]
  have hrew : ∑ a' ∈ X.powerset.filter (· ⊆ y), ν a' / (q ^ a'.card * partitionFunc X ν q y) =
      partitionFunc X ν q y / partitionFunc X ν q y := by
    unfold partitionFunc; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a' _ => by field_simp [(pow_pos hq a'.card).ne', hZ.ne']
  rw [hrew, div_self hZ.ne']

lemma planted_marginal_Y {X y : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (_hν : IsProbDist X ν) (hyX : y ⊆ X) (hq : 0 < q) :
    ∑ a ∈ X.powerset, ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
      ν a * prodWeight X q v = prodWeight X q y * partitionFunc X ν q y := by
  have hinner : ∀ a ∈ X.powerset,
      ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y), ν a * prodWeight X q v =
        if a ⊆ y then prodWeight X q y * (ν a / q ^ a.card) else 0 := by
    intro a haX
    rw [← Finset.mul_sum, sum_prodWeight_of_union_eq (Finset.mem_powerset.1 haX) hyX hq]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  rfl

lemma planted_marginal_A_V {X a v : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hν : IsProbDist X ν) (haX : a ⊆ X) (_hvX : v ⊆ X) (hq : 0 < q) :
    ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' = ν a * prodWeight X q v := by
  by_cases ha0 : ν a = 0
  · simp [plantedJoint, ha0]
  · have ha_pos : 0 < ν a := lt_of_le_of_ne (hν.1 a) (Ne.symm ha0)
    have hZ : 0 < partitionFunc X ν q (a ∪ v) :=
      partitionFunc_pos_of_mem hν haX ha_pos Finset.subset_union_left hq
    unfold plantedJoint
    rw [← Finset.mul_sum, sum_posteriorProb_eq_one hq hZ, mul_one]

/-- Bayes's rule marginal identity: under `plantedJoint`, `A'` has the exact same law `ν` as `A`. -/
lemma planted_marginal_A' {X a' : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hν : IsProbDist X ν) (ha'X : a' ⊆ X) (hq : 0 < q) :
    ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, plantedJoint X ν q a v a' = ν a' := by
  have hgroup : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, plantedJoint X ν q a v a' =
      ∑ y ∈ X.powerset, ∑ a ∈ X.powerset,
        ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
          ν a * prodWeight X q v * posteriorProb X ν q y a' := by
    have hre : ∀ a ∈ X.powerset, ∑ v ∈ X.powerset, plantedJoint X ν q a v a' =
        ∑ y ∈ X.powerset, ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
          ν a * prodWeight X q v * posteriorProb X ν q y a' := by
      intro a haX
      have hpart : X.powerset = X.powerset.biUnion (fun y => X.powerset.filter (fun v => a ∪ v = y)) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun hv => ⟨a ∪ v, Finset.union_subset (Finset.mem_powerset.1 haX) hv, hv, rfl⟩,
          fun ⟨_, _, hv, _⟩ => hv⟩
      have hdisj : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
          (fun y => X.powerset.filter (fun v => a ∪ v = y)) := by
        intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v hv => ?_
      simp [plantedJoint, (Finset.mem_filter.1 hv).2]
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
  rw [hgroup]
  have hy_eq : ∀ y ∈ X.powerset, ∑ a ∈ X.powerset,
        ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
          ν a * prodWeight X q v * posteriorProb X ν q y a' =
      if a' ⊆ y then prodWeight X q y * (ν a' / q ^ a'.card) else 0 := by
    intro y hyX
    have hpull : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
          ν a * prodWeight X q v * posteriorProb X ν q y a' =
        (∑ a ∈ X.powerset, ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
          ν a * prodWeight X q v) * posteriorProb X ν q y a' := by
      simp_rw [← Finset.sum_mul]
    rw [hpull, planted_marginal_Y hν (Finset.mem_powerset.1 hyX) hq]
    unfold posteriorProb
    by_cases ha'y : a' ⊆ y
    · by_cases hZ : 0 < partitionFunc X ν q y
      · simp only [ha'y, hZ, and_self, ↓reduceIte]
        field_simp [(pow_pos hq a'.card).ne', hZ.ne']
      · have hZ0 : partitionFunc X ν q y = 0 :=
          le_antisymm (le_of_not_gt hZ)
            (Finset.sum_nonneg fun b _ => div_nonneg (hν.1 b) (pow_nonneg hq.le b.card))
        have hνa'0 : ν a' = 0 := by
          by_contra hne
          linarith [partitionFunc_pos_of_mem hν ha'X (lt_of_le_of_ne (hν.1 a') (Ne.symm hne)) ha'y hq]
        simp [ha'y, hZ0, hνa'0]
    · simp [ha'y]
  rw [Finset.sum_congr rfl hy_eq, ← Finset.sum_filter]
  have hrew : ∑ y ∈ X.powerset.filter (a' ⊆ ·), prodWeight X q y * (ν a' / q ^ a'.card) =
      (ν a' / q ^ a'.card) * prodProb X q (upSet X {a'}) := by
    unfold prodProb; rw [Finset.mul_sum]
    have heq : X.powerset.filter (a' ⊆ ·) = upSet X {a'} := by
      ext y; simp [mem_upSet, Finset.mem_powerset]
    rw [heq]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hrew, prodProb_upSet_singleton ha'X q]
  field_simp [(pow_pos hq a'.card).ne']

/-- **MNSZ Theorem 2.1 (Bayesian-Planting / Truncated Second-Moment Coupling):**
For any `κ`-spread distribution `ν` on `X.powerset` (`κ > 0`) and `q ∈ (0, 1]` with
`δ := (κ / q)^{1/3} ≤ 1/7`, under `plantedJoint X ν q`:
- `A ~ ν`, `V ~ μ_q` independently, `A' ~ ν` marginally (hence `κ`-spread with same support),
- `A' ⊆ A ∪ V` on the support of `plantedJoint`, and
- `E[(|A' \ V| / |A|) · 1_{A ≠ ∅}] ≤ 6 δ ≤ 7 δ`. -/
theorem mnsz_planted_coupling {X : Finset α} {ν : Finset α → ℝ} {κ q : ℝ}
    (hsp : IsSpread X ν κ) (hκ : 0 < κ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : (κ / q) ^ ((1 : ℝ) / 3) ≤ 1 / 7) :
    let δ := (κ / q) ^ ((1 : ℝ) / 3)
    (∀ a ∈ X.powerset, ∀ v ∈ X.powerset, ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' =
      ν a * prodWeight X q v) ∧
    (∀ a' ∈ X.powerset, ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, plantedJoint X ν q a v a' = ν a') ∧
    (∀ a v a', 0 < plantedJoint X ν q a v a' → a' ⊆ a ∪ v ∧ 0 < ν a' ∧ 0 < ν a) ∧
    ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
      plantedJoint X ν q a v a' *
        (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0) ≤ 6 * δ := by
  intro δ
  have hν := hsp.1
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hκ hq0) _
  have hδ3 : δ ^ 3 = κ / q := by
    rw [show δ ^ 3 = ((κ / q) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by exact_mod_cast rfl,
      ← Real.rpow_mul (div_pos hκ hq0).le]
    norm_num
  refine ⟨fun a ha v hv => planted_marginal_A_V hν (Finset.mem_powerset.1 ha) (Finset.mem_powerset.1 hv) hq0,
    fun a' ha' => planted_marginal_A' hν (Finset.mem_powerset.1 ha') hq0,
    fun a v a' hpos => ?_, ?_⟩
  · unfold plantedJoint posteriorProb at hpos
    split_ifs at hpos with h
    · have ha_pos : 0 < ν a := by
        by_contra hle; push Not at hle
        have : ν a = 0 := le_antisymm hle (hν.1 a)
        simp [this] at hpos
      have ha'_pos : 0 < ν a' := by
        by_contra hle; push Not at hle
        have : ν a' = 0 := le_antisymm hle (hν.1 a')
        simp [this] at hpos
      exact ⟨h.1, ha'_pos, ha_pos⟩
    · simp at hpos
  · -- Step 1 (Lemma 2.4): bound E[Z_Y(A, δ)] ≤ 6 δ² via truncated second moment
    have hZtail_exp :
        ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
          ν a * prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v) ≤ 6 * δ ^ 2 := by
      -- Expand partitionFuncTail and swap sums over v
      have hexp : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
            ν a * prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v) =
          ∑ a ∈ X.powerset, ν a *
            ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
              ν a' / q ^ (a' ∩ a).card := by
        refine Finset.sum_congr rfl fun a haX => ?_
        have hswap : ∑ v ∈ X.powerset, prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v) =
            ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
              (ν a' / q ^ a'.card) *
                (∑ v ∈ X.powerset, prodWeight X q v * (if a' \ a ⊆ v then (1 : ℝ) else 0)) := by
          unfold partitionFuncTail
          calc ∑ v ∈ X.powerset, prodWeight X q v *
                  ∑ a' ∈ X.powerset.filter (fun a' => a' ⊆ a ∪ v ∧ δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                    ν a' / q ^ a'.card
              = ∑ v ∈ X.powerset,
                  ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                    prodWeight X q v * ((ν a' / q ^ a'.card) * (if a' \ a ⊆ v then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum]; simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
                congr 1; ext a'; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h3⟩, fun x hx =>
                    (Finset.mem_union.1 (h2 (Finset.mem_sdiff.1 hx).1)).resolve_left
                      (Finset.mem_sdiff.1 hx).2⟩
                · rintro ⟨⟨h1, h3⟩, hsd⟩
                  refine ⟨h1, fun x hx => ?_, h3⟩
                  by_cases hxa : x ∈ a
                  · exact Finset.mem_union_left _ hxa
                  · exact Finset.mem_union_right _ (hsd (Finset.mem_sdiff.2 ⟨hx, hxa⟩))
            _ = ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                  (ν a' / q ^ a'.card) *
                    (∑ v ∈ X.powerset, prodWeight X q v * (if a' \ a ⊆ v then (1 : ℝ) else 0)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        calc ∑ v ∈ X.powerset, ν a * prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v)
            = ν a * ∑ v ∈ X.powerset, prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ν a * ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                (ν a' / q ^ a'.card) * q ^ (a' \ a).card := by
              rw [hswap]; congr 1
              refine Finset.sum_congr rfl fun a' ha' => ?_
              have hsdX : a' \ a ⊆ X := Finset.sdiff_subset.trans (Finset.mem_powerset.1 (Finset.mem_filter.1 ha').1)
              congr 1; exact prodExpect_indicator_superset hsdX q
          _ = ν a * ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                ν a' / q ^ (a' ∩ a).card := by
              congr 1; refine Finset.sum_congr rfl fun a' _ => ?_
              have hc : (a' \ a).card + (a' ∩ a).card = a'.card :=
                Finset.card_sdiff_add_card_inter a' a
              have hpow : q ^ a'.card = q ^ (a' \ a).card * q ^ (a' ∩ a).card := by
                rw [← pow_add, hc]
              rw [hpow]; field_simp [(pow_pos hq0 (a' \ a).card).ne', (pow_pos hq0 (a' ∩ a).card).ne']
      rw [hexp]
      -- Bound the inner sum for each a by 6 δ² using κ-spreadness and binomial bound
      have hinner : ∀ a ∈ X.powerset,
          ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
            ν a' / q ^ (a' ∩ a).card ≤ 6 * δ ^ 2 := by
        intro a haX
        have ha_sub : a ⊆ X := Finset.mem_powerset.1 haX
        let idx := (Finset.range (a.card + 1)).filter (fun m : ℕ => δ * (a.card : ℝ) < (m : ℝ))
        have hpart : ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
              ν a' / q ^ (a' ∩ a).card =
            ∑ m ∈ idx, (∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a') / q ^ m := by
          have hp : X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)) =
              idx.biUnion (fun m => X.powerset.filter (fun a' => (a' ∩ a).card = m)) := by
            ext a'; simp only [Finset.mem_biUnion, Finset.mem_filter, idx, Finset.mem_range]
            constructor
            · rintro ⟨ha', hgt⟩
              exact ⟨(a' ∩ a).card,
                ⟨Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right), hgt⟩,
                ha', rfl⟩
            · rintro ⟨m, ⟨_, hgt⟩, ha', hc⟩; exact ⟨ha', hc ▸ hgt⟩
          have hd : Set.PairwiseDisjoint (idx : Set ℕ)
              (fun m => X.powerset.filter (fun a' => (a' ∩ a).card = m)) := by
            intro m₁ _ m₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro a' h1 h2
            exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
          rw [hp, Finset.sum_biUnion hd]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a' ha' => by rw [(Finset.mem_filter.1 ha').2]
        rw [hpart]
        have hterm : ∀ m ∈ idx,
            (∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a') / q ^ m ≤
              (3 * δ ^ 2) ^ m := by
          intro m hm
          have hgt : δ * (a.card : ℝ) < (m : ℝ) := (Finset.mem_filter.1 hm).2
          have hm_pos : 0 < m := by
            by_contra h0; push Not at h0
            have : m = 0 := Nat.eq_zero_of_le_zero h0
            subst this; simp at hgt
            linarith [mul_nonneg hδ_pos.le (Nat.cast_nonneg (α := ℝ) a.card)]
          have hcov_m : ∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a' ≤
              (Nat.choose a.card m : ℝ) * κ ^ m := by
            have h1 : ∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a' ≤
                ∑ S ∈ a.powersetCard m, ∑ a' ∈ X.powerset.filter (S ⊆ ·), ν a' := by
              calc ∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a'
                  ≤ ∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m),
                      ∑ S ∈ a.powersetCard m, if S ⊆ a' then ν a' else 0 := by
                    refine Finset.sum_le_sum fun a' ha' => ?_
                    have hmem : a' ∩ a ∈ a.powersetCard m :=
                      Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, (Finset.mem_filter.1 ha').2⟩
                    have hs := Finset.single_le_sum (f := fun S => if S ⊆ a' then ν a' else 0)
                      (fun S _ => by split_ifs; exact hν.1 a'; exact le_rfl) hmem
                    simpa [Finset.inter_subset_left] using hs
                _ ≤ ∑ a' ∈ X.powerset, ∑ S ∈ a.powersetCard m, if S ⊆ a' then ν a' else 0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun a' _ _ => Finset.sum_nonneg fun S _ => by split_ifs; exact hν.1 a'; exact le_rfl
                _ = ∑ S ∈ a.powersetCard m, ∑ a' ∈ X.powerset.filter (S ⊆ ·), ν a' := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun S _ => (Finset.sum_filter _ _).symm
            calc ∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a'
                ≤ ∑ S ∈ a.powersetCard m, ∑ a' ∈ X.powerset.filter (S ⊆ ·), ν a' := h1
              _ ≤ ∑ _S ∈ a.powersetCard m, κ ^ m :=
                  Finset.sum_le_sum fun S hS => by
                    rcases Finset.mem_powersetCard.1 hS with ⟨hSa, hSc⟩
                    simpa [hSc] using hsp.2 S (hSa.trans ha_sub)
              _ = (Nat.choose a.card m : ℝ) * κ ^ m := by
                  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          have hbin := choose_le_exp_div_pow a.card m hm_pos
          have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          have hratio : Real.exp 1 * (a.card : ℝ) / (m : ℝ) * κ / q ≤ 3 * δ ^ 2 := by
            have ham : (a.card : ℝ) / (m : ℝ) ≤ 1 / δ := by
              rw [div_le_div_iff₀ (by exact_mod_cast hm_pos) hδ_pos]; linarith
            calc Real.exp 1 * (a.card : ℝ) / (m : ℝ) * κ / q
                = Real.exp 1 * ((a.card : ℝ) / (m : ℝ)) * (κ / q) := by ring
              _ ≤ 3 * (1 / δ) * (κ / q) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul he3 ham (by positivity) (by norm_num)) (div_pos hκ hq0).le
              _ = 3 * (1 / δ) * δ ^ 3 := by rw [hδ3]
              _ = 3 * δ ^ 2 := by field_simp [hδ_pos.ne']
          calc (∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a') / q ^ m
              ≤ ((Nat.choose a.card m : ℝ) * κ ^ m) / q ^ m :=
                div_le_div_of_nonneg_right hcov_m (pow_nonneg hq0.le _)
            _ ≤ ((Real.exp 1 * (a.card : ℝ) / (m : ℝ)) ^ m * κ ^ m) / q ^ m :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hbin (pow_nonneg hκ.le _)) (pow_nonneg hq0.le _)
            _ = (Real.exp 1 * (a.card : ℝ) / (m : ℝ) * κ / q) ^ m := by
                rw [← mul_pow, ← div_pow]
            _ ≤ (3 * δ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hratio m
        calc ∑ m ∈ idx, (∑ a' ∈ X.powerset.filter (fun a' => (a' ∩ a).card = m), ν a') / q ^ m
            ≤ ∑ m ∈ idx, (3 * δ ^ 2) ^ m := Finset.sum_le_sum hterm
          _ ≤ ∑ j ∈ Finset.range (a.card + 1), (3 * δ ^ 2) * ((1 : ℝ) / 2) ^ j := by
              have hsub : idx ⊆ (Finset.range (a.card + 1)).image (fun j => 1 + j) := by
                intro m hm
                have hgt : δ * (a.card : ℝ) < (m : ℝ) := (Finset.mem_filter.1 hm).2
                have hm_pos : 1 ≤ m := by
                  by_contra h0; push Not at h0
                  have : m = 0 := by omega
                  subst this; simp at hgt
                  linarith [mul_nonneg hδ_pos.le (Nat.cast_nonneg (α := ℝ) a.card)]
                have hm_le := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
                exact Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
              calc ∑ m ∈ idx, (3 * δ ^ 2) ^ m
                  ≤ ∑ m ∈ (Finset.range (a.card + 1)).image (fun j => 1 + j), (3 * δ ^ 2) ^ m :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ = ∑ j ∈ Finset.range (a.card + 1), (3 * δ ^ 2) ^ (1 + j) :=
                    Finset.sum_image (fun _ _ _ _ h => by omega)
                _ ≤ ∑ j ∈ Finset.range (a.card + 1), (3 * δ ^ 2) * ((1 : ℝ) / 2) ^ j := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [pow_add, pow_one]
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by positivity) (by nlinarith) j) (by positivity)
          _ = (3 * δ ^ 2) * ∑ j ∈ Finset.range (a.card + 1), ((1 : ℝ) / 2) ^ j :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (3 * δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two _) (by positivity)
          _ = 6 * δ ^ 2 := by ring
      calc ∑ a ∈ X.powerset, ν a *
              ∑ a' ∈ X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)),
                ν a' / q ^ (a' ∩ a).card
          ≤ ∑ a ∈ X.powerset, ν a * (6 * δ ^ 2) :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hinner a ha) (hν.1 a)
        _ = (∑ a ∈ X.powerset, ν a) * (6 * δ ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = 6 * δ ^ 2 := by rw [hν.2.2, one_mul]
    -- Step 2 (Lemma 2.3): P(Z_Y ≤ 3δ) ≤ 3δ, hence E[Z_Y(A, δ) / Z_Y] ≤ 5δ
    have hprob_bad :
        ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
          ν a * prodWeight X q v *
            (if δ * (a.card : ℝ) <
                0 then 0 else
              if 0 < partitionFunc X ν q (a ∪ v) then
                partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v)
              else 0) ≤ 5 * δ := by
      have hsmallZ :
          ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
            ν a * prodWeight X q v *
              (if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0) ≤ 3 * δ := by
        have hreg : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
              ν a * prodWeight X q v *
                (if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0) =
            ∑ y ∈ X.powerset, (∑ a ∈ X.powerset,
              ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y), ν a * prodWeight X q v) *
                (if partitionFunc X ν q y ≤ 3 * δ then (1 : ℝ) else 0) := by
          have hre : ∀ a ∈ X.powerset, ∑ v ∈ X.powerset,
                ν a * prodWeight X q v *
                  (if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0) =
              ∑ y ∈ X.powerset, ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y),
                ν a * prodWeight X q v *
                  (if partitionFunc X ν q y ≤ 3 * δ then (1 : ℝ) else 0) := by
            intro a haX
            have hp : X.powerset =
                X.powerset.biUnion (fun y => X.powerset.filter (fun v => a ∪ v = y)) := by
              ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨fun hv => ⟨a ∪ v, Finset.union_subset (Finset.mem_powerset.1 haX) hv, hv, rfl⟩,
                fun ⟨_, _, hv, _⟩ => hv⟩
            have hd : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
                (fun y => X.powerset.filter (fun v => a ∪ v = y)) := by
              intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
              exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
            conv_lhs => rw [hp, Finset.sum_biUnion hd]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v hv => by
              rw [(Finset.mem_filter.1 hv).2]
          rw [Finset.sum_congr rfl hre, Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by simp_rw [← Finset.sum_mul]
        rw [hreg]
        calc ∑ y ∈ X.powerset, (∑ a ∈ X.powerset,
                ∑ v ∈ X.powerset.filter (fun v => a ∪ v = y), ν a * prodWeight X q v) *
                  (if partitionFunc X ν q y ≤ 3 * δ then (1 : ℝ) else 0)
            = ∑ y ∈ X.powerset, prodWeight X q y *
                (partitionFunc X ν q y * (if partitionFunc X ν q y ≤ 3 * δ then (1 : ℝ) else 0)) :=
              Finset.sum_congr rfl fun y hy => by
                rw [planted_marginal_Y hν (Finset.mem_powerset.1 hy) hq0]; ring
          _ ≤ ∑ y ∈ X.powerset, prodWeight X q y * (3 * δ) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left
                  (by
                    split_ifs with h
                    · linarith
                    · linarith)
                  (prodWeight_nonneg hq0.le hq1)
          _ = 3 * δ := by rw [← Finset.sum_mul, sum_prodWeight_eq_one, one_mul]
      have hpt : ∀ a ∈ X.powerset, ∀ v ∈ X.powerset,
          (if δ * (a.card : ℝ) < 0 then 0 else
            if 0 < partitionFunc X ν q (a ∪ v) then
              partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v)
            else 0) ≤
          (if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0) +
          partitionFuncTail X ν q δ a (a ∪ v) / (3 * δ) := by
        intro a _ v _
        have hnot : ¬ δ * (a.card : ℝ) < 0 := not_lt.2 (mul_nonneg hδ_pos.le (Nat.cast_nonneg _))
        simp only [hnot, ↓reduceIte]
        have htail_nn : 0 ≤ partitionFuncTail X ν q δ a (a ∪ v) :=
          Finset.sum_nonneg fun a' _ => div_nonneg (hν.1 a') (pow_nonneg hq0.le _)
        have htail_le : partitionFuncTail X ν q δ a (a ∪ v) ≤ partitionFunc X ν q (a ∪ v) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun a' ha' => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha').1, (Finset.mem_filter.1 ha').2.1⟩)
            fun a' _ _ => div_nonneg (hν.1 a') (pow_nonneg hq0.le _)
        split_ifs with hZpos hZle
        · have : partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) ≤ 1 :=
            div_le_one_of_le₀ htail_le hZpos.le
          linarith [div_nonneg htail_nn (by linarith : (0 : ℝ) ≤ 3 * δ)]
        · push Not at hZle
          linarith [div_le_div_of_nonneg_left htail_nn (by linarith : (0 : ℝ) < 3 * δ) hZle.le]
        · linarith [div_nonneg htail_nn (by linarith : (0 : ℝ) ≤ 3 * δ)]
        · linarith [div_nonneg htail_nn (by linarith : (0 : ℝ) ≤ 3 * δ)]
      calc ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
              ν a * prodWeight X q v *
                (if δ * (a.card : ℝ) < 0 then 0 else
                  if 0 < partitionFunc X ν q (a ∪ v) then
                    partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v)
                  else 0)
          ≤ ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
              ν a * prodWeight X q v *
                ((if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0) +
                  partitionFuncTail X ν q δ a (a ∪ v) / (3 * δ)) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (hpt a ha v hv)
                (mul_nonneg (hν.1 a) (prodWeight_nonneg hq0.le hq1))
        _ = (∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
              ν a * prodWeight X q v *
                (if partitionFunc X ν q (a ∪ v) ≤ 3 * δ then (1 : ℝ) else 0)) +
            (∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
              ν a * prodWeight X q v * partitionFuncTail X ν q δ a (a ∪ v)) / (3 * δ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
        _ ≤ 3 * δ + (6 * δ ^ 2) / (3 * δ) :=
            add_le_add hsmallZ (div_le_div_of_nonneg_right hZtail_exp (by linarith))
        _ = 5 * δ := by field_simp [hδ_pos.ne']; ring
    -- Step 3 (Lemma 2.2 + equation (4)): (|a' \ v| / |a|) ≤ δ + 1_{|a' ∩ a| > δ |a|}
    have hpt2 : ∀ a ∈ X.powerset, ∀ v ∈ X.powerset,
        ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' *
            (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0) ≤
          ν a * prodWeight X q v *
            (δ + if 0 < partitionFunc X ν q (a ∪ v) then
              partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) := by
      intro a haX v hvX
      have hterm : ∀ a' ∈ X.powerset,
          plantedJoint X ν q a v a' *
              (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0) ≤
            plantedJoint X ν q a v a' *
              (δ + if δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ) then (1 : ℝ) else 0) := by
        intro a' _
        by_cases hsub : a' ⊆ a ∪ v
        · refine mul_le_mul_of_nonneg_left ?_ (plantedJoint_nonneg hν hq0 hq1)
          by_cases hne : a.Nonempty
          · simp only [hne, ↓reduceIte]
            have hpos_a : (0 : ℝ) < a.card := by exact_mod_cast Finset.card_pos.2 hne
            have hsd : a' \ v ⊆ a' ∩ a := fun x hx =>
              Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hx).1,
                (Finset.mem_union.1 (hsub (Finset.mem_sdiff.1 hx).1)).resolve_right
                  (Finset.mem_sdiff.1 hx).2⟩
            have hle1 : ((a' \ v).card : ℝ) ≤ ((a' ∩ a).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsd
            have hle2 : ((a' \ v).card : ℝ) ≤ (a.card : ℝ) :=
              le_trans hle1 (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
            by_cases hbig : δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)
            · simp only [hbig, ↓reduceIte]; linarith [div_le_one_of_le₀ hle2 hpos_a.le]
            · push Not at hbig; simp only [not_lt.2 hbig, ↓reduceIte, add_zero]
              exact (div_le_iff₀ hpos_a).2 (le_trans hle1 hbig)
          · simp only [hne, ↓reduceIte]; split_ifs <;> linarith
        · simp [plantedJoint, posteriorProb, hsub]
      calc ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' *
              (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0)
          ≤ ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' *
              (δ + if δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm
        _ = (∑ a' ∈ X.powerset, plantedJoint X ν q a v a') * δ +
            ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' *
              (if δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ) then (1 : ℝ) else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ν a * prodWeight X q v *
              (δ + if 0 < partitionFunc X ν q (a ∪ v) then
                partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) := by
            rw [planted_marginal_A_V hν (Finset.mem_powerset.1 haX) (Finset.mem_powerset.1 hvX) hq0]
            have htail_eq : ∑ a' ∈ X.powerset, plantedJoint X ν q a v a' *
                  (if δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ) then (1 : ℝ) else 0) =
                ν a * prodWeight X q v *
                  (if 0 < partitionFunc X ν q (a ∪ v) then
                    partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) := by
              by_cases hZ : 0 < partitionFunc X ν q (a ∪ v)
              · simp only [hZ, ↓reduceIte, plantedJoint, posteriorProb, and_true]
                rw [partitionFuncTail, Finset.sum_div, Finset.mul_sum]
                simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
                rw [show X.powerset.filter (fun a' => a' ⊆ a ∪ v ∧ δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ)) =
                  (X.powerset.filter (fun a' => δ * (a.card : ℝ) < ((a' ∩ a).card : ℝ))).filter (· ⊆ a ∪ v) by
                    ext a'; simp only [Finset.mem_filter, Finset.mem_powerset]; tauto]
                refine Finset.sum_congr rfl fun a' _ => ?_
                congr 1; rw [div_div]
              · simp only [hZ, ↓reduceIte, mul_zero]
                exact Finset.sum_eq_zero fun a' _ => by simp [plantedJoint, posteriorProb, hZ]
            rw [htail_eq]; ring
    calc ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
            plantedJoint X ν q a v a' *
              (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0)
        ≤ ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
            ν a * prodWeight X q v *
              (δ + if 0 < partitionFunc X ν q (a ∪ v) then
                partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun v hv => hpt2 a ha v hv
      _ = (∑ a ∈ X.powerset, ν a) * (∑ v ∈ X.powerset, prodWeight X q v) * δ +
          ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
            ν a * prodWeight X q v *
              (if 0 < partitionFunc X ν q (a ∪ v) then
                partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 1 * 1 * δ + 5 * δ := by
          rw [hν.2.2, sum_prodWeight_eq_one]
          have : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset,
                ν a * prodWeight X q v *
                  (if 0 < partitionFunc X ν q (a ∪ v) then
                    partitionFuncTail X ν q δ a (a ∪ v) / partitionFunc X ν q (a ∪ v) else 0) ≤
              5 * δ := by
            convert hprob_bad using 4 with a _ v _
            simp [not_lt.2 (mul_nonneg hδ_pos.le (Nat.cast_nonneg (α := ℝ) a.card))]
          linarith
      _ = 6 * δ := by ring

/-- Conditional law of `A' \ v` given `V = v` under the MNSZ planted model. -/
noncomputable def nextSpreadDist (X : Finset α) (ν : Finset α → ℝ) (q : ℝ)
    (v t : Finset α) : ℝ :=
  if t ⊆ X then
    ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
      ν a * posteriorProb X ν q (a ∪ v) a'
  else 0

lemma nextSpreadDist_isSpread {X : Finset α} {ν : Finset α → ℝ} {κ q : ℝ}
    (hsp : IsSpread X ν κ) (hq : 0 < q) (v : Finset α) :
    IsSpread X (nextSpreadDist X ν q v) κ := by
  have hν := hsp.1
  have hnn : ∀ t, 0 ≤ nextSpreadDist X ν q v t := by
    intro t; unfold nextSpreadDist; split_ifs
    · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
      refine mul_nonneg (hν.1 a) ?_
      unfold posteriorProb; split_ifs with h
      · exact div_nonneg (hν.1 a') (mul_nonneg (pow_nonneg hq.le _) h.2.le)
      · exact le_rfl
    · exact le_rfl
  have hprob : IsProbDist X (nextSpreadDist X ν q v) := by
    refine ⟨hnn, fun t ht => by simp [nextSpreadDist, ht], ?_⟩
    have heq : ∑ t ∈ X.powerset, nextSpreadDist X ν q v t =
        ∑ a ∈ X.powerset, ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' := by
      have h1 : ∀ a ∈ X.powerset, ∑ t ∈ X.powerset,
            ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
              ν a * posteriorProb X ν q (a ∪ v) a' =
          ∑ a' ∈ X.powerset, ν a * posteriorProb X ν q (a ∪ v) a' := by
        intro a _
        have hpart : X.powerset =
            X.powerset.biUnion (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
          ext a'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ha' => ⟨a' \ v, Finset.sdiff_subset.trans ha', ha', rfl⟩,
            fun ⟨_, _, ha', _⟩ => ha'⟩
        have hdisj : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
            (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
          intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a' h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
      calc ∑ t ∈ X.powerset, nextSpreadDist X ν q v t
          = ∑ t ∈ X.powerset, ∑ a ∈ X.powerset,
              ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                ν a * posteriorProb X ν q (a ∪ v) a' :=
            Finset.sum_congr rfl fun t ht => by simp [nextSpreadDist, Finset.mem_powerset.1 ht]
        _ = ∑ a ∈ X.powerset, ∑ t ∈ X.powerset,
              ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                ν a * posteriorProb X ν q (a ∪ v) a' := Finset.sum_comm
        _ = ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset, ν a * posteriorProb X ν q (a ∪ v) a' :=
            Finset.sum_congr rfl h1
        _ = ∑ a ∈ X.powerset, ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [heq]
    have hones : ∀ a ∈ X.powerset, ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' = ν a := by
      intro a haX
      by_cases ha0 : ν a = 0
      · simp [ha0]
      · have hZ := partitionFunc_pos_of_mem (y := a ∪ v) hν (Finset.mem_powerset.1 haX)
          (lt_of_le_of_ne (hν.1 a) (Ne.symm ha0)) Finset.subset_union_left hq
        rw [sum_posteriorProb_eq_one hq hZ, mul_one]
    rw [Finset.sum_congr rfl hones, hν.2.2]
  refine ⟨hprob, fun S hSX => ?_⟩
  -- Key observation: if a' ⊆ a ∪ v and S ⊆ a' \ v, then S ⊆ a!
  have hle : ∑ t ∈ X.powerset.filter (S ⊆ ·), nextSpreadDist X ν q v t ≤
      ∑ a ∈ X.powerset.filter (S ⊆ ·), ν a := by
    calc ∑ t ∈ X.powerset.filter (S ⊆ ·), nextSpreadDist X ν q v t
        = ∑ a ∈ X.powerset, ν a * ∑ t ∈ X.powerset.filter (S ⊆ ·),
            ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t), posteriorProb X ν q (a ∪ v) a' := by
          have : ∑ t ∈ X.powerset.filter (S ⊆ ·), nextSpreadDist X ν q v t =
              ∑ t ∈ X.powerset.filter (S ⊆ ·), ∑ a ∈ X.powerset,
                ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                  ν a * posteriorProb X ν q (a ∪ v) a' :=
            Finset.sum_congr rfl fun t ht => by
              simp [nextSpreadDist, Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1]
          rw [this, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ X.powerset.filter (S ⊆ ·),
            ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' := by
          have hsub : ∀ a ∈ X.powerset,
              ν a * ∑ t ∈ X.powerset.filter (S ⊆ ·),
                ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t), posteriorProb X ν q (a ∪ v) a' ≤
              if S ⊆ a then ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' else 0 := by
            intro a _
            by_cases hSa : S ⊆ a
            · simp only [hSa, ↓reduceIte]
              refine mul_le_mul_of_nonneg_left ?_ (hν.1 a)
              have hpart : X.powerset =
                  X.powerset.biUnion (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
                ext a'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
                exact ⟨fun ha' => ⟨a' \ v, Finset.sdiff_subset.trans ha', ha', rfl⟩,
                  fun ⟨_, _, ha', _⟩ => ha'⟩
              have hdisj : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
                  (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
                intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a' h1 h2
                exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
              conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                Finset.sum_nonneg fun a' _ => by
                  unfold posteriorProb; split_ifs with h
                  · exact div_nonneg (hν.1 a') (mul_nonneg (pow_nonneg hq.le _) h.2.le)
                  · exact le_rfl
            · simp only [hSa, ↓reduceIte]
              have hz : ∀ t ∈ X.powerset.filter (S ⊆ ·),
                  ∀ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                    posteriorProb X ν q (a ∪ v) a' = 0 := by
                intro t ht a' ha'
                have hSt : S ⊆ t := (Finset.mem_filter.1 ht).2
                have hsd : a' \ v = t := (Finset.mem_filter.1 ha').2
                have hnot : ¬ a' ⊆ a ∪ v := by
                  intro hsub'
                  apply hSa; intro x hxS
                  have hx : x ∈ a' \ v := hsd ▸ hSt hxS
                  exact (Finset.mem_union.1 (hsub' (Finset.mem_sdiff.1 hx).1)).resolve_right
                    (Finset.mem_sdiff.1 hx).2
                simp [posteriorProb, hnot]
              have hsum0 : ∑ t ∈ X.powerset.filter (S ⊆ ·),
                    ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                      posteriorProb X ν q (a ∪ v) a' = 0 :=
                Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun a' ha' => hz t ht a' ha'
              rw [hsum0, mul_zero]
          calc ∑ a ∈ X.powerset, ν a * ∑ t ∈ X.powerset.filter (S ⊆ ·),
                  ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t), posteriorProb X ν q (a ∪ v) a'
              ≤ ∑ a ∈ X.powerset, if S ⊆ a then ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' else 0 :=
                Finset.sum_le_sum hsub
            _ = ∑ a ∈ X.powerset.filter (S ⊆ ·), ν a * ∑ a' ∈ X.powerset, posteriorProb X ν q (a ∪ v) a' :=
                (Finset.sum_filter _ _).symm
      _ = ∑ a ∈ X.powerset.filter (S ⊆ ·), ν a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          by_cases ha0 : ν a = 0
          · simp [ha0]
          · have hZ := partitionFunc_pos_of_mem (y := a ∪ v) hν (Finset.mem_powerset.1 (Finset.mem_filter.1 ha).1)
              (lt_of_le_of_ne (hν.1 a) (Ne.symm ha0)) Finset.subset_union_left hq
            rw [sum_posteriorProb_eq_one hq hZ, mul_one]
  exact le_trans hle (hsp.2 S hSX)

lemma nextSpreadDist_supp_lift {X : Finset α} {ν : Finset α → ℝ} {q : ℝ}
    (hν : IsProbDist X ν) (_hq : 0 < q)
    {v t : Finset α} (hpos : 0 < nextSpreadDist X ν q v t) :
    ∃ a' ∈ supp X ν, a' ⊆ t ∪ v := by
  unfold nextSpreadDist at hpos
  split_ifs at hpos with htX
  · obtain ⟨a, _, ha_pos⟩ := exists_pos_of_sum_pos' hpos
    obtain ⟨a', ha'f, hpos'⟩ := exists_pos_of_sum_pos' ha_pos
    rcases Finset.mem_filter.1 ha'f with ⟨ha'X, hsd⟩
    have hνa' : 0 < ν a' := by
      unfold posteriorProb at hpos'
      split_ifs at hpos' with h
      · by_contra hle; push Not at hle
        have hz : ν a' = 0 := le_antisymm hle (hν.1 a')
        simp [hz] at hpos'
      · simp at hpos'
    refine ⟨a', mem_supp_iff.2 ⟨Finset.mem_powerset.1 ha'X, hνa'⟩, fun x hx => ?_⟩
    by_cases hxv : x ∈ v
    · exact Finset.mem_union_right _ hxv
    · exact Finset.mem_union_left _ (hsd ▸ Finset.mem_sdiff.2 ⟨hx, hxv⟩)
  · simp at hpos

/-- Single-step Hölder contraction in MNSZ §2.4: for `m ≥ 1` and any `κ`-spread `ν`,
`E_{V, T ~ nextSpreadDist}[|T|^{1/(m+1)}] ≤ η^{1/(m+1)} * (E_{A ~ ν}[|A|^{1/m}])^{m/(m+1)}`. -/
private lemma mnsz_one_step_holder {X : Finset α} {ν : Finset α → ℝ} {κ q : ℝ}
    (hsp : IsSpread X ν κ) (hκ : 0 < κ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : (κ / q) ^ ((1 : ℝ) / 3) ≤ 1 / 7) {m : ℕ} (hm : 1 ≤ m) :
    let η := 6 * (κ / q) ^ ((1 : ℝ) / 3)
    prodExpect X q (fun v => ∑ t ∈ X.powerset, nextSpreadDist X ν q v t *
        (t.card : ℝ) ^ ((1 : ℝ) / (m + 1 : ℕ))) ≤
      η ^ ((1 : ℝ) / (m + 1 : ℕ)) *
        (∑ a ∈ X.powerset, ν a * (a.card : ℝ) ^ ((1 : ℝ) / m)) ^ ((m : ℝ) / (m + 1 : ℕ)) := by
  intro η
  have hν := hsp.1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  set α_exp : ℝ := (1 : ℝ) / (m + 1 : ℕ)
  have hα0 : 0 < α_exp := by positivity
  have hα1 : α_exp < 1 := by
    rw [show α_exp = 1 / ((m : ℝ) + 1) by push_cast [α_exp]; rfl, div_lt_one (by positivity)]
    linarith
  have h1sub : 1 - α_exp = (m : ℝ) / (m + 1 : ℕ) := by
    simp only [α_exp]; push_cast; field_simp; ring
  have hreorg : prodExpect X q (fun v => ∑ t ∈ X.powerset, nextSpreadDist X ν q v t *
        (t.card : ℝ) ^ α_exp) =
      ∑ p ∈ X.powerset ×ˢ (X.powerset ×ˢ X.powerset),
        plantedJoint X ν q p.1 p.2.1 p.2.2 * ((p.2.2 \ p.2.1).card : ℝ) ^ α_exp := by
    simp_rw [Finset.sum_product]
    unfold prodExpect
    have h1 : ∀ v ∈ X.powerset,
        prodWeight X q v * ∑ t ∈ X.powerset, nextSpreadDist X ν q v t * (t.card : ℝ) ^ α_exp =
        ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset,
          plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) ^ α_exp := by
      intro v _
      have hpart : X.powerset =
          X.powerset.biUnion (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
        ext a'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ha' => ⟨a' \ v, Finset.sdiff_subset.trans ha', ha', rfl⟩,
          fun ⟨_, _, ha', _⟩ => ha'⟩
      have hdisj : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
          (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
        intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a' h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      calc prodWeight X q v * ∑ t ∈ X.powerset, nextSpreadDist X ν q v t * (t.card : ℝ) ^ α_exp
          = ∑ t ∈ X.powerset, ∑ a ∈ X.powerset,
              ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) ^ α_exp := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
            simp only [nextSpreadDist, Finset.mem_powerset.1 ht, ↓reduceIte,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' => ?_
            rw [(Finset.mem_filter.1 ha').2]; unfold plantedJoint; ring
        _ = ∑ a ∈ X.powerset, ∑ t ∈ X.powerset,
              ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) ^ α_exp := Finset.sum_comm
        _ = ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset,
              plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) ^ α_exp :=
            Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_biUnion hdisj, ← hpart]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hreorg]
  let S := X.powerset ×ˢ (X.powerset ×ˢ X.powerset)
  let f : Finset α × Finset α × Finset α → ℝ := fun p =>
    if p.1.Nonempty then ((p.2.2 \ p.2.1).card : ℝ) / (p.1.card : ℝ) else 0
  let g : Finset α × Finset α × Finset α → ℝ := fun p =>
    (p.1.card : ℝ) ^ ((1 : ℝ) / m)
  have hfg : ∀ p ∈ S,
      plantedJoint X ν q p.1 p.2.1 p.2.2 * ((p.2.2 \ p.2.1).card : ℝ) ^ α_exp =
        plantedJoint X ν q p.1 p.2.1 p.2.2 * (f p ^ α_exp * g p ^ (1 - α_exp)) := by
    intro ⟨a, v, a'⟩ _
    by_cases hpos : 0 < plantedJoint X ν q a v a'
    · by_cases hne : a.Nonempty
      · have hca_pos : (0 : ℝ) < a.card := by exact_mod_cast Finset.card_pos.2 hne
        congr 1
        simp only [f, g, hne, ↓reduceIte, h1sub]
        rw [Real.div_rpow (Nat.cast_nonneg _) hca_pos.le, ← Real.rpow_mul hca_pos.le]
        have hmul : (1 : ℝ) / m * ((m : ℝ) / (m + 1 : ℕ)) = α_exp := by
          simp only [α_exp]; field_simp [hm_pos.ne']
        rw [hmul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hca_pos _).ne']
      · have ha0 : a = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        have hsub : a' ⊆ a ∪ v := by
          unfold plantedJoint posteriorProb at hpos
          split_ifs at hpos with h; exact h.1; simp at hpos
        have hsd0 : a' \ v = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]; simpa [ha0] using hsub
        simp [hsd0, Real.zero_rpow hα0.ne', f, hne]
    · have hz : plantedJoint X ν q a v a' = 0 :=
        le_antisymm (le_of_not_gt hpos) (plantedJoint_nonneg hν hq0 hq1)
      simp [hz]
  rw [Finset.sum_congr rfl hfg]
  have hhold := holder_two_var S (fun p => plantedJoint X ν q p.1 p.2.1 p.2.2) f g hα0 hα1
    (fun _ _ => plantedJoint_nonneg hν hq0 hq1)
    (fun p _ => by unfold f; split_ifs <;> positivity)
    (fun _ _ => by unfold g; positivity)
  have hEf : ∑ p ∈ S, plantedJoint X ν q p.1 p.2.1 p.2.2 * f p ≤ η := by
    simpa [S, Finset.sum_product, f, η] using (mnsz_planted_coupling hsp hκ hq0 hq1 hδ).2.2.2
  have hEg : ∑ p ∈ S, plantedJoint X ν q p.1 p.2.1 p.2.2 * g p =
      ∑ a ∈ X.powerset, ν a * (a.card : ℝ) ^ ((1 : ℝ) / m) := by
    simp_rw [S, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 : ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
          plantedJoint X ν q a v a' * (a.card : ℝ) ^ ((1 : ℝ) / m) =
        (∑ v ∈ X.powerset, ν a * prodWeight X q v) * (a.card : ℝ) ^ ((1 : ℝ) / m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_mul,
        planted_marginal_A_V hν (Finset.mem_powerset.1 ha) (Finset.mem_powerset.1 hv) hq0]
    simp only [g]
    rw [h1, ← Finset.mul_sum, sum_prodWeight_eq_one, mul_one]
  calc ∑ p ∈ S, plantedJoint X ν q p.1 p.2.1 p.2.2 * (f p ^ α_exp * g p ^ (1 - α_exp))
      ≤ (∑ p ∈ S, plantedJoint X ν q p.1 p.2.1 p.2.2 * f p) ^ α_exp *
          (∑ p ∈ S, plantedJoint X ν q p.1 p.2.1 p.2.2 * g p) ^ (1 - α_exp) := hhold
    _ ≤ η ^ α_exp * (∑ a ∈ X.powerset, ν a * (a.card : ℝ) ^ ((1 : ℝ) / m)) ^ ((m : ℝ) / (m + 1 : ℕ)) := by
        rw [hEg, h1sub]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => mul_nonneg (plantedJoint_nonneg hν hq0 hq1)
              (by unfold f; split_ifs <;> positivity))
            hEf hα0.le)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (hν.1 _) (by positivity)) _)

/-- Recursive MNSZ §2.4 iteration: after `m ≥ 1` independent `μ_q` samples `V_1, ..., V_m`,
the probability that `V_1 ∪ ... ∪ V_m ∉ ⟨supp ν⟩` is at most `ℓ^{1/m} * 6 * (κ / q)^{1/3}`. -/
private lemma mnsz_iter_miss_le {X : Finset α} {κ q : ℝ}
    (hκ : 0 < κ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : (κ / q) ^ ((1 : ℝ) / 3) ≤ 1 / 7) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (ν : Finset α → ℝ), IsSpread X ν κ → (∀ a ∈ supp X ν, a.card ≤ ℓ) →
        1 - prodProb X (1 - (1 - q) ^ m) (upSet X (supp X ν)) ≤
          (ℓ : ℝ) ^ ((1 : ℝ) / m) * (6 * (κ / q) ^ ((1 : ℝ) / 3)) := by
  set η : ℝ := 6 * (κ / q) ^ ((1 : ℝ) / 3)
  have hη_nn : 0 ≤ η := mul_nonneg (by norm_num) (Real.rpow_nonneg (div_pos hκ hq0).le _)
  -- Prove the sharper moment bound, guarding support lifting by positive product weight.
  have hmom : ∀ (m : ℕ), 1 ≤ m →
      ∀ (ν : Finset α → ℝ), IsSpread X ν κ → (∀ a ∈ supp X ν, a.card ≤ ℓ) →
        ∃ μ : Finset α → (Finset α → ℝ),
          (∀ w, IsSpread X (μ w) κ) ∧
          (∀ w, w ⊆ X → 0 < prodWeight X (1 - (1 - q) ^ m) w →
            ∀ t, 0 < μ w t → ∃ a ∈ supp X ν, a ⊆ t ∪ w) ∧
          prodExpect X (1 - (1 - q) ^ m)
            (fun w => ∑ t ∈ X.powerset, μ w t * (t.card : ℝ) ^ ((1 : ℝ) / m)) ≤
            (ℓ : ℝ) ^ ((1 : ℝ) / m) * η := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro ν hsp hbd
      cases m with
      | zero =>
        refine ⟨nextSpreadDist X ν q, fun v => nextSpreadDist_isSpread hsp hq0 v,
          fun v _ _ t ht => nextSpreadDist_supp_lift hsp.1 hq0 ht, ?_⟩
        simp only [Nat.zero_add, pow_one, sub_sub_cancel, Nat.cast_one, div_one, Real.rpow_one]
        have hreorg : prodExpect X q (fun v => ∑ t ∈ X.powerset, nextSpreadDist X ν q v t * (t.card : ℝ)) =
            ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
              plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) := by
          unfold prodExpect
          have h1 : ∀ v ∈ X.powerset,
              prodWeight X q v * ∑ t ∈ X.powerset, nextSpreadDist X ν q v t * (t.card : ℝ) =
              ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset,
                plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) := by
            intro v _
            have hpart : X.powerset =
                X.powerset.biUnion (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
              ext a'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨fun ha' => ⟨a' \ v, Finset.sdiff_subset.trans ha', ha', rfl⟩,
                fun ⟨_, _, ha', _⟩ => ha'⟩
            have hdisj : Set.PairwiseDisjoint (X.powerset : Set (Finset α))
                (fun t => X.powerset.filter (fun a' => a' \ v = t)) := by
              intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a' h1 h2
              exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
            calc prodWeight X q v * ∑ t ∈ X.powerset, nextSpreadDist X ν q v t * (t.card : ℝ)
                = ∑ t ∈ X.powerset, ∑ a ∈ X.powerset,
                    ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                      plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
                  simp only [nextSpreadDist, Finset.mem_powerset.1 ht, ↓reduceIte,
                    Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' => ?_
                  rw [(Finset.mem_filter.1 ha').2]; unfold plantedJoint; ring
              _ = ∑ a ∈ X.powerset, ∑ t ∈ X.powerset,
                    ∑ a' ∈ X.powerset.filter (fun a' => a' \ v = t),
                      plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) := Finset.sum_comm
              _ = ∑ a ∈ X.powerset, ∑ a' ∈ X.powerset,
                    plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) :=
                  Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_biUnion hdisj, ← hpart]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        rw [hreorg]
        have hle : ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
              plantedJoint X ν q a v a' * ((a' \ v).card : ℝ) ≤
            (ℓ : ℝ) * ∑ a ∈ X.powerset, ∑ v ∈ X.powerset, ∑ a' ∈ X.powerset,
              plantedJoint X ν q a v a' *
                (if a.Nonempty then ((a' \ v).card : ℝ) / (a.card : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun v _ =>
            Finset.sum_le_sum fun a' _ => ?_
          by_cases hpos : 0 < plantedJoint X ν q a v a'
          · obtain ⟨hsub, _, hνa⟩ := (mnsz_planted_coupling hsp hκ hq0 hq1 hδ).2.2.1 a v a' hpos
            by_cases hne : a.Nonempty
            · simp only [hne, ↓reduceIte]
              have hca_le : (a.card : ℝ) ≤ (ℓ : ℝ) := by
                exact_mod_cast hbd a (mem_supp_iff.2 ⟨Finset.mem_powerset.1 ha, hνa⟩)
              have hca_pos : (0 : ℝ) < a.card := by exact_mod_cast Finset.card_pos.2 hne
              calc plantedJoint X ν q a v a' * ((a' \ v).card : ℝ)
                  = (a.card : ℝ) * (plantedJoint X ν q a v a' *
                      (((a' \ v).card : ℝ) / (a.card : ℝ))) := by field_simp [hca_pos.ne']
                _ ≤ (ℓ : ℝ) * (plantedJoint X ν q a v a' *
                      (((a' \ v).card : ℝ) / (a.card : ℝ))) :=
                    mul_le_mul_of_nonneg_right hca_le (by positivity)
            · have ha0 : a = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
              have hsd0 : a' \ v = ∅ := by
                rw [Finset.sdiff_eq_empty_iff_subset]; simpa [ha0] using hsub
              simp [hsd0, hne]
          · have hz : plantedJoint X ν q a v a' = 0 :=
              le_antisymm (le_of_not_gt hpos) (plantedJoint_nonneg hsp.1 hq0 hq1)
            simp [hz]
        exact le_trans hle (mul_le_mul_of_nonneg_left
          (mnsz_planted_coupling hsp hκ hq0 hq1 hδ).2.2.2 (Nat.cast_nonneg _))
      | succ m' =>
        set k := m' + 1
        have hk : 1 ≤ k := Nat.succ_pos _
        obtain ⟨μ_k, hμ_sp, hμ_lift, hμ_bd⟩ := ih hk ν hsp hbd
        set p_k : ℝ := 1 - (1 - q) ^ k
        have hp_k0 : 0 ≤ p_k := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hq1) (by linarith))
        have hp_k1 : p_k ≤ 1 := by linarith [pow_nonneg (sub_nonneg.2 hq1) k]
        have hp_succ : p_k + q - p_k * q = 1 - (1 - q) ^ (k + 1) := by
          simp only [p_k, pow_succ]; ring
        let Wpair : Finset α → Finset α → Finset α → ℝ := fun z w v =>
          if w ∪ v = z then prodWeight X p_k w * prodWeight X q v else 0
        have hWnn : ∀ z w v, 0 ≤ Wpair z w v := fun z w v => by
          unfold Wpair; split_ifs
          · exact mul_nonneg (prodWeight_nonneg hp_k0 hp_k1) (prodWeight_nonneg hq0.le hq1)
          · exact le_rfl
        have hWsum : ∀ z ∈ X.powerset,
            ∑ w ∈ X.powerset, ∑ v ∈ X.powerset, Wpair z w v = prodWeight X (1 - (1 - q) ^ (k + 1)) z := by
          intro z hz
          have hu := prodExpect_union X p_k q (fun u => if u = z then (1 : ℝ) else 0)
          rw [hp_succ] at hu
          have hrhs : prodExpect X (1 - (1 - q) ^ (k + 1)) (fun u => if u = z then (1 : ℝ) else 0) =
              prodWeight X (1 - (1 - q) ^ (k + 1)) z := by
            unfold prodExpect; simp [hz]
          rw [hrhs] at hu
          rw [← hu]; unfold prodExpect
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Wpair]; split_ifs <;> ring
        let μ_next : Finset α → Finset α → ℝ := fun z t =>
          if hz : z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z then
            (∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
              Wpair z w v * nextSpreadDist X (μ_k w) q v t) /
              prodWeight X (1 - (1 - q) ^ (k + 1)) z
          else ν t
        have hμ_pos : ∀ z, z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z → ∀ t,
            μ_next z t = (∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
              Wpair z w v * nextSpreadDist X (μ_k w) q v t) /
              prodWeight X (1 - (1 - q) ^ (k + 1)) z := fun z hz t => dite_eq_left hz
        have hμ_neg : ∀ z, ¬ (z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z) → ∀ t,
            μ_next z t = ν t := fun z hz t => dite_eq_right hz
        refine ⟨μ_next, ?_, ?_, ?_⟩
        · intro z
          by_cases hz : z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z
          · have hden_pos : 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z := hz.2
            have hW_eq := hWsum z (Finset.mem_powerset.2 hz.1)
            refine ⟨⟨?_, ?_, ?_⟩, fun S hSX => ?_⟩
            · intro t; rw [hμ_pos z hz t]
              refine div_nonneg (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ =>
                mul_nonneg (hWnn z w v) ((nextSpreadDist_isSpread (hμ_sp w) hq0 v).1.1 t)) hden_pos.le
            · intro t ht; rw [hμ_pos z hz t]
              have h0 : ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                  Wpair z w v * nextSpreadDist X (μ_k w) q v t = 0 :=
                Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => by
                  rw [(nextSpreadDist_isSpread (hμ_sp w) hq0 v).1.2.1 t ht, mul_zero]
              rw [h0, zero_div]
            · simp_rw [hμ_pos z hz]; rw [← Finset.sum_div]
              have hsw : ∑ t ∈ X.powerset, ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                    Wpair z w v * nextSpreadDist X (μ_k w) q v t =
                  ∑ w ∈ X.powerset, ∑ v ∈ X.powerset, Wpair z w v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.mul_sum, (nextSpreadDist_isSpread (hμ_sp w) hq0 v).1.2.2, mul_one]
              rw [hsw, hW_eq, div_self hden_pos.ne']
            · simp_rw [hμ_pos z hz]; rw [← Finset.sum_div]
              have hsw : ∑ t ∈ X.powerset.filter (S ⊆ ·), ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                    Wpair z w v * nextSpreadDist X (μ_k w) q v t =
                  ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                    Wpair z w v * ∑ t ∈ X.powerset.filter (S ⊆ ·), nextSpreadDist X (μ_k w) q v t := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
              rw [hsw]
              calc (∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                      Wpair z w v * ∑ t ∈ X.powerset.filter (S ⊆ ·), nextSpreadDist X (μ_k w) q v t) /
                      prodWeight X (1 - (1 - q) ^ (k + 1)) z
                  ≤ (∑ w ∈ X.powerset, ∑ v ∈ X.powerset, Wpair z w v * κ ^ S.card) /
                      prodWeight X (1 - (1 - q) ^ (k + 1)) z :=
                    div_le_div_of_nonneg_right
                      (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ =>
                        mul_le_mul_of_nonneg_left ((nextSpreadDist_isSpread (hμ_sp w) hq0 v).2 S hSX)
                          (hWnn z w v)) hden_pos.le
                _ = ((∑ w ∈ X.powerset, ∑ v ∈ X.powerset, Wpair z w v) * κ ^ S.card) /
                      prodWeight X (1 - (1 - q) ^ (k + 1)) z := by simp_rw [← Finset.sum_mul]
                _ = κ ^ S.card := by rw [hW_eq, mul_div_cancel_left₀ _ hden_pos.ne']
          · have : μ_next z = ν := funext (hμ_neg z hz)
            rw [this]; exact hsp
        · intro z hzX hzw t hpos
          have hz : z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z := ⟨hzX, hzw⟩
          rw [hμ_pos z hz t] at hpos
          have hnum_pos : 0 < ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
              Wpair z w v * nextSpreadDist X (μ_k w) q v t := by
            by_contra hnp; push Not at hnp
            linarith [div_nonpos_of_nonpos_of_nonneg hnp hz.2.le]
          obtain ⟨w, hwX, hw_pos⟩ := exists_pos_of_sum_pos' hnum_pos
          obtain ⟨v, _, hv_pos⟩ := exists_pos_of_sum_pos' hw_pos
          have hWpos : w ∪ v = z := by by_contra hne; simp [Wpair, hne] at hv_pos
          have hwp_pos : 0 < prodWeight X p_k w := by
            by_contra hnp; push Not at hnp
            have h0 : prodWeight X p_k w = 0 := le_antisymm hnp (prodWeight_nonneg hp_k0 hp_k1)
            simp [Wpair, h0] at hv_pos
          have hnext_pos : 0 < nextSpreadDist X (μ_k w) q v t := by
            by_contra hnp; push Not at hnp
            have h0 : nextSpreadDist X (μ_k w) q v t = 0 :=
              le_antisymm hnp ((nextSpreadDist_isSpread (hμ_sp w) hq0 v).1.1 t)
            simp [h0] at hv_pos
          obtain ⟨b, hb_supp, hbtv⟩ := nextSpreadDist_supp_lift (hμ_sp w).1 hq0 hnext_pos
          obtain ⟨a, ha_supp, habw⟩ :=
            hμ_lift w (Finset.mem_powerset.1 hwX) hwp_pos b (mem_supp_iff.1 hb_supp).2
          refine ⟨a, ha_supp, habw.trans fun x hx => ?_⟩
          rcases Finset.mem_union.1 hx with hxb | hxw
          · rcases Finset.mem_union.1 (hbtv hxb) with hxt | hxv
            · exact Finset.mem_union_left _ hxt
            · exact Finset.mem_union_right _ (hWpos ▸ Finset.mem_union_right _ hxv)
          · exact Finset.mem_union_right _ (hWpos ▸ Finset.mem_union_left _ hxw)
        · -- Moment bound via mnsz_one_step_holder + 2-variable Hölder over w ~ μ_{p_k}
          have hreorg : prodExpect X (1 - (1 - q) ^ (k + 1))
                (fun z => ∑ t ∈ X.powerset, μ_next z t * (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))) =
              prodExpect X p_k (fun w =>
                prodExpect X q (fun v =>
                  ∑ t ∈ X.powerset, nextSpreadDist X (μ_k w) q v t *
                    (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)))) := by
            have h1 : ∀ z ∈ X.powerset,
                prodWeight X (1 - (1 - q) ^ (k + 1)) z *
                  ∑ t ∈ X.powerset, μ_next z t * (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) =
                ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                  Wpair z w v *
                    ∑ t ∈ X.powerset, nextSpreadDist X (μ_k w) q v t *
                      (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) := by
              intro z hzX
              by_cases hzp : 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z
              · have hz : z ⊆ X ∧ 0 < prodWeight X (1 - (1 - q) ^ (k + 1)) z :=
                  ⟨Finset.mem_powerset.1 hzX, hzp⟩
                simp_rw [hμ_pos z hz]
                have hcancel : prodWeight X (1 - (1 - q) ^ (k + 1)) z *
                    ∑ t ∈ X.powerset,
                      ((∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                        Wpair z w v * nextSpreadDist X (μ_k w) q v t) /
                        prodWeight X (1 - (1 - q) ^ (k + 1)) z) *
                        (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) =
                    ∑ t ∈ X.powerset, ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                      Wpair z w v * nextSpreadDist X (μ_k w) q v t *
                        (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
                  set tc : ℝ := (t.card : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))
                  set S := ∑ w ∈ X.powerset, ∑ v ∈ X.powerset,
                    Wpair z w v * nextSpreadDist X (μ_k w) q v t
                  have hdiv : prodWeight X (1 - (1 - q) ^ (k + 1)) z *
                      (S / prodWeight X (1 - (1 - q) ^ (k + 1)) z * tc) = S * tc := by
                    field_simp [hzp.ne']
                  rw [hdiv]
                  simp only [S, Finset.sum_mul]
                rw [hcancel, Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun t _ => by ring
              · have hp1 : 1 - (1 - q) ^ (k + 1) ≤ 1 := by
                  linarith [pow_nonneg (sub_nonneg.2 hq1) (k + 1)]
                have hp0 : 0 ≤ 1 - (1 - q) ^ (k + 1) :=
                  sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hq1) (by linarith))
                have h0 : prodWeight X (1 - (1 - q) ^ (k + 1)) z = 0 :=
                  le_antisymm (le_of_not_gt hzp) (prodWeight_nonneg hp0 hp1)
                have hWs0 : ∑ w ∈ X.powerset, ∑ v ∈ X.powerset, Wpair z w v = 0 := by
                  rw [hWsum z hzX, h0]
                have hW0 : ∀ w ∈ X.powerset, ∀ v ∈ X.powerset, Wpair z w v = 0 := fun w hw v hv =>
                  (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => hWnn z w v').1
                    ((Finset.sum_eq_zero_iff_of_nonneg fun w' _ =>
                      Finset.sum_nonneg fun v' _ => hWnn z w' v').1 hWs0 w hw) v hv
                rw [h0, zero_mul]
                exact (Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun v hv => by
                  rw [hW0 w hw v hv, zero_mul]).symm
            unfold prodExpect
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            have huv : w ∪ v ∈ X.powerset := Finset.mem_powerset.2
              (Finset.union_subset (Finset.mem_powerset.1 hw) (Finset.mem_powerset.1 hv))
            have hsum_z : ∑ z ∈ X.powerset, Wpair z w v = prodWeight X p_k w * prodWeight X q v := by
              simp [Wpair, huv]
            rw [← Finset.sum_mul, hsum_z, mul_assoc]
          rw [hreorg]
          set α_exp : ℝ := (1 : ℝ) / (k + 1 : ℕ)
          have hα0 : 0 < α_exp := by positivity
          have hα1 : α_exp < 1 := by
            rw [show α_exp = 1 / ((k : ℝ) + 1) by push_cast [α_exp]; rfl, div_lt_one (by positivity)]
            linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
          have h1sub : 1 - α_exp = (k : ℝ) / (k + 1 : ℕ) := by
            simp only [α_exp]; push_cast; field_simp; ring
          have hstep : prodExpect X p_k (fun w =>
                prodExpect X q (fun v =>
                  ∑ t ∈ X.powerset, nextSpreadDist X (μ_k w) q v t * (t.card : ℝ) ^ α_exp)) ≤
              prodExpect X p_k (fun w =>
                η ^ α_exp * (∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k)) ^ (1 - α_exp)) :=
            prodExpect_mono hp_k0 hp_k1 fun w _ => by
              rw [h1sub]; exact mnsz_one_step_holder (hμ_sp w) hκ hq0 hq1 hδ hk
          have hhold := holder_two_var X.powerset (prodWeight X p_k)
            (fun _ => (1 : ℝ))
            (fun w => ∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k))
            hα0 hα1 (fun _ _ => prodWeight_nonneg hp_k0 hp_k1) (fun _ _ => zero_le_one)
            (fun w _ => Finset.sum_nonneg fun a _ => mul_nonneg ((hμ_sp w).1.1 a) (by positivity))
          have hhold' : prodExpect X p_k (fun w =>
                (∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k)) ^ (1 - α_exp)) ≤
              (prodExpect X p_k (fun w =>
                ∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k))) ^ (1 - α_exp) := by
            unfold prodExpect
            simpa [sum_prodWeight_eq_one, Real.one_rpow] using hhold
          have hpow_comb : (ℓ : ℝ) ^ α_exp * η =
              η ^ α_exp * ((ℓ : ℝ) ^ ((1 : ℝ) / k) * η) ^ (1 - α_exp) := by
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
            rw [Real.mul_rpow (by positivity) hη_nn, ← Real.rpow_mul (Nat.cast_nonneg _),
              show (1 : ℝ) / k * (1 - α_exp) = α_exp by
                rw [h1sub]; simp only [α_exp]; field_simp [hk_pos.ne']]
            symm
            calc η ^ α_exp * ((ℓ : ℝ) ^ α_exp * η ^ (1 - α_exp))
                = (ℓ : ℝ) ^ α_exp * (η ^ α_exp * η ^ (1 - α_exp)) := by ring
              _ = (ℓ : ℝ) ^ α_exp * η := by
                  rw [← Real.rpow_add' hη_nn (by linarith : α_exp + (1 - α_exp) ≠ 0)]
                  simp [add_sub_cancel, Real.rpow_one]
          calc prodExpect X p_k (fun w =>
                  prodExpect X q (fun v =>
                    ∑ t ∈ X.powerset, nextSpreadDist X (μ_k w) q v t * (t.card : ℝ) ^ α_exp))
              ≤ prodExpect X p_k (fun w =>
                  η ^ α_exp * (∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k)) ^ (1 - α_exp)) :=
                hstep
            _ = η ^ α_exp * prodExpect X p_k (fun w =>
                  (∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k)) ^ (1 - α_exp)) :=
                prodExpect_const_mul _ _ _ _
            _ ≤ η ^ α_exp * (prodExpect X p_k (fun w =>
                  ∑ a ∈ X.powerset, μ_k w a * (a.card : ℝ) ^ ((1 : ℝ) / k))) ^ (1 - α_exp) :=
                mul_le_mul_of_nonneg_left hhold' (Real.rpow_nonneg hη_nn _)
            _ ≤ η ^ α_exp * ((ℓ : ℝ) ^ ((1 : ℝ) / k) * η) ^ (1 - α_exp) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow
                    (Finset.sum_nonneg fun w _ => mul_nonneg (prodWeight_nonneg hp_k0 hp_k1)
                      (Finset.sum_nonneg fun a _ => mul_nonneg ((hμ_sp w).1.1 a) (by positivity)))
                    hμ_bd (sub_pos.2 hα1).le)
                  (Real.rpow_nonneg hη_nn _)
            _ = (ℓ : ℝ) ^ α_exp * η := hpow_comb.symm
  intro m hm ν hsp hbd
  obtain ⟨μ, hμ_sp, hμ_lift, hμ_bd⟩ := hmom m hm ν hsp hbd
  set p_m : ℝ := 1 - (1 - q) ^ m
  have hp_m0 : 0 ≤ p_m := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hq1) (by linarith))
  have hp_m1 : p_m ≤ 1 := by linarith [pow_nonneg (sub_nonneg.2 hq1) m]
  have hcomp : 1 - prodProb X p_m (upSet X (supp X ν)) ≤
      prodExpect X p_m (fun w => ∑ t ∈ X.powerset, μ w t * (t.card : ℝ) ^ ((1 : ℝ) / m)) := by
    have h1 : 1 - prodProb X p_m (upSet X (supp X ν)) =
        prodProb X p_m (X.powerset \ upSet X (supp X ν)) :=
      (prodProb_sdiff_eq_one_sub (fun A hA => (mem_upSet.1 hA).1)).symm
    rw [h1, prodProb_eq_prodExpect (fun A hA => Finset.mem_powerset.1 (Finset.mem_sdiff.1 hA).1)]
    unfold prodExpect
    refine Finset.sum_le_sum fun w hwX => ?_
    by_cases hwp : 0 < prodWeight X p_m w
    · refine mul_le_mul_of_nonneg_left ?_ hwp.le
      by_cases hw : w ∈ X.powerset \ upSet X (supp X ν)
      · simp only [hw, ↓reduceIte]
        have hnot : w ∉ upSet X (supp X ν) := (Finset.mem_sdiff.1 hw).2
        calc (1 : ℝ) = ∑ t ∈ X.powerset, μ w t := (hμ_sp w).1.2.2.symm
          _ ≤ ∑ t ∈ X.powerset, μ w t * (t.card : ℝ) ^ ((1 : ℝ) / m) := by
              refine Finset.sum_le_sum fun t _ => ?_
              by_cases htpos : 0 < μ w t
              · have hne : t.Nonempty := by
                  by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
                  obtain ⟨a, ha_s, haw⟩ :=
                    hμ_lift w (Finset.mem_powerset.1 hwX) hwp t htpos
                  exact hnot (mem_upSet.2 ⟨Finset.mem_powerset.1 hwX, a, ha_s, by simpa [he] using haw⟩)
                have hc1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
                have hr1 : (1 : ℝ) ≤ (t.card : ℝ) ^ ((1 : ℝ) / m) :=
                  Real.one_le_rpow hc1 (by positivity)
                nlinarith
              · have hz : μ w t = 0 := le_antisymm (le_of_not_gt htpos) ((hμ_sp w).1.1 t)
                simp [hz]
      · simp only [hw, ↓reduceIte]
        exact Finset.sum_nonneg fun t _ => mul_nonneg ((hμ_sp w).1.1 t) (by positivity)
    · have hz : prodWeight X p_m w = 0 := le_antisymm (le_of_not_gt hwp) (prodWeight_nonneg hp_m0 hp_m1)
      simp [hz]
  exact le_trans hcomp hμ_bd

/-- **MNSZ (2022) Theorem 1.2 (Constant-Probability Spread Lemma):**
There is a universal constant `C = 2 ^ 23` such that for any `κ`-spread probability measure `ν`
on `ℓ`-bounded subsets of `X` (`κ > 0`, `ℓ ≥ 2`), and any `p ∈ [0, 1]` with
`p ≥ C * κ * log ℓ`, we have `μ_p(⟨supp ν⟩) ≥ 9 / 10`. -/
theorem mnsz_spread_lemma_const {X : Finset α} {ν : Finset α → ℝ} {κ p : ℝ} {ℓ : ℕ}
    (hsp : IsSpread X ν κ) (hbd : ∀ a ∈ supp X ν, a.card ≤ ℓ)
    (hκ : 0 < κ) (hℓ : 2 ≤ ℓ) (hp1 : p ≤ 1) (hp : (2 : ℝ) ^ 23 * κ * Real.log (ℓ : ℝ) ≤ p) :
    (9 : ℝ) / 10 ≤ prodProb X p (upSet X (supp X ν)) := by
  have hlog_lb : (1 : ℝ) / 2 < Real.log (ℓ : ℝ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) (by exact_mod_cast hℓ))
  have hlog_pos : 0 < Real.log (ℓ : ℝ) := by linarith
  set q : ℝ := (120 : ℝ) ^ 3 * κ
  set m : ℕ := Nat.ceil (Real.log (ℓ : ℝ) / Real.log 2)
  have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have : Real.log (ℓ : ℝ) / Real.log 2 ≤ 0 := by
      have hle : Real.log (ℓ : ℝ) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
      rw [h0] at hle; simpa using hle
    linarith [div_pos hlog_pos (by linarith [half_lt_log_two] : (0 : ℝ) < Real.log 2)]
  have hm_le : (m : ℝ) ≤ 4 * Real.log (ℓ : ℝ) := by
    have hc : (m : ℝ) ≤ Real.log (ℓ : ℝ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_pos.le (by linarith [half_lt_log_two]))).le
    have hdiv : Real.log (ℓ : ℝ) / Real.log 2 ≤ 2 * Real.log (ℓ : ℝ) := by
      rw [div_le_iff₀ (by linarith [half_lt_log_two])]; nlinarith [half_lt_log_two]
    linarith
  have hmq_le : (m : ℝ) * q ≤ p := by
    calc (m : ℝ) * q ≤ (4 * Real.log (ℓ : ℝ)) * ((120 : ℝ) ^ 3 * κ) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (4 * (120 : ℝ) ^ 3) * κ * Real.log (ℓ : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 23 * κ * Real.log (ℓ : ℝ) := by nlinarith
      _ ≤ p := hp
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    calc q = 1 * q := (one_mul _).symm
      _ ≤ (m : ℝ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge1) hq0.le
      _ ≤ p := hmq_le
      _ ≤ 1 := hp1
  have hδ : (κ / q) ^ ((1 : ℝ) / 3) ≤ 1 / 7 := by
    have heq : (κ / q) ^ ((1 : ℝ) / 3) = 1 / 120 := by
      have : κ / q = ((1 : ℝ) / 120) ^ (3 : ℝ) := by
        simp only [q]; field_simp [hκ.ne']; norm_num
      rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 120)]
      norm_num
    rw [heq]; norm_num
  have hℓpow : (ℓ : ℝ) ^ ((1 : ℝ) / m) ≤ 2 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
    have h1 : Real.log (ℓ : ℝ) ≤ (m : ℝ) * Real.log 2 :=
      (div_le_iff₀ (by linarith [half_lt_log_two])).1 (Nat.le_ceil _)
    rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < ℓ by omega)),
      show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm]
    refine Real.exp_le_exp.2 ?_
    rw [mul_one_div, div_le_iff₀ hm_pos]
    linarith
  have hmiss := mnsz_iter_miss_le hκ hq0 hq1 hδ (show 1 ≤ ℓ by omega) m hm_ge1 ν hsp hbd
  have h6δ : 6 * (κ / q) ^ ((1 : ℝ) / 3) = 1 / 20 := by
    have : κ / q = ((1 : ℝ) / 120) ^ (3 : ℝ) := by
      simp only [q]; field_simp [hκ.ne']; norm_num
    rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 120)]
    norm_num
  rw [h6δ] at hmiss
  have hp0_le_p : 1 - (1 - q) ^ m ≤ p := by
    have hbern : 1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) m
    linarith
  have hp0_nn : 0 ≤ 1 - (1 - q) ^ m := sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hq1) (by linarith))
  have hmono := prodProb_mono_p_of_isUpSet (upSet_isUpSet X (supp X ν)) hp0_nn hp0_le_p hp1
  linarith

end MNSZ

/-! ### Section 5: Rao (2020) Optimal `log(ℓ / δ)` Spread Lemma (via Gibbs's Inequality) -/

section RaoSpread

variable {α : Type*}

/-- Canonical choice of a `b`-subset of `D` (when `b ≤ D.card`). -/
noncomputable def pickSubset (D : Finset α) (b : ℕ) : Finset α :=
  if h : (D.powersetCard b).Nonempty then h.choose else ∅

lemma pickSubset_spec {D : Finset α} {b : ℕ} (hb : b ≤ D.card) :
    pickSubset D b ⊆ D ∧ (pickSubset D b).card = b := by
  have hne : (D.powersetCard b).Nonempty := Finset.powersetCard_nonempty.2 hb
  simp only [pickSubset, hne, ↓reduceDIte]
  exact Finset.mem_powersetCard.1 hne.choose_spec

/-- Probability that a uniformly random `v`-subset of `Y` contains a fixed `t`-subset `T ⊆ Y`
is at most `(v / |Y|)^t`. -/
lemma choose_sdiff_le_mul_div_pow {N v t : ℕ} (hN : 0 < N) (hvN : v ≤ N) (htv : t ≤ v) :
    (Nat.choose (N - t) (v - t) : ℝ) ≤ (Nat.choose N v : ℝ) * ((v : ℝ) / (N : ℝ)) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htv' : t ≤ v := by omega
    have hstep : Nat.choose (N - (t + 1)) (v - (t + 1)) * (N - t) =
        Nat.choose (N - t) (v - t) * (v - t) := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : v - t = (v - (t + 1)) + 1 := by omega
      rw [h1, h2]
      linarith [Nat.add_one_mul_choose_eq (N - (t + 1)) (v - (t + 1))]
    have hrat : ((v - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ) ≤ (v : ℝ) / (N : ℝ) := by
      have hNt_pos : (0 : ℝ) < (N - t : ℕ) := by exact_mod_cast (show 0 < N - t by omega)
      rw [div_le_div_iff₀ hNt_pos (by exact_mod_cast hN)]
      have h1 : ((v - t : ℕ) : ℝ) = (v : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      have h2 : ((N - t : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
      rw [h1, h2]; nlinarith [show (t : ℝ) ≥ 0 by positivity,
        show (v : ℝ) ≤ (N : ℝ) by exact_mod_cast hvN]
    have hNt_pos : (0 : ℝ) < (N - t : ℕ) := by exact_mod_cast (show 0 < N - t by omega)
    have hstep_r : (Nat.choose (N - (t + 1)) (v - (t + 1)) : ℝ) =
        (Nat.choose (N - t) (v - t) : ℝ) * (((v - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ)) := by
      have : (Nat.choose (N - (t + 1)) (v - (t + 1)) : ℝ) * ((N - t : ℕ) : ℝ) =
          (Nat.choose (N - t) (v - t) : ℝ) * ((v - t : ℕ) : ℝ) := by exact_mod_cast hstep
      field_simp [hNt_pos.ne']; linarith
    rw [hstep_r, pow_succ]
    calc (Nat.choose (N - t) (v - t) : ℝ) * (((v - t : ℕ) : ℝ) / ((N - t : ℕ) : ℝ))
        ≤ ((Nat.choose N v : ℝ) * ((v : ℝ) / (N : ℝ)) ^ t) * ((v : ℝ) / (N : ℝ)) :=
          mul_le_mul (ih htv') hrat (by positivity) (by positivity)
      _ = (Nat.choose N v : ℝ) * (((v : ℝ) / (N : ℝ)) ^ t * ((v : ℝ) / (N : ℝ))) := by ring

/-- Upper bound `∑_{i=0}^a C(N, v + i) ≤ 2 · C(N, v) · (n / v)^a` when `v ≤ n / 2` and `N ≤ n`. -/
lemma sum_choose_add_le {N n v a : ℕ} (hN : N ≤ n) (hv_pos : 0 < v) (hvn : 2 * v ≤ n) :
    (Finset.range (a + 1)).sum (fun i => (Nat.choose N (v + i) : ℝ)) ≤
      2 * (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a := by
  have hv_r : (0 : ℝ) < v := by exact_mod_cast hv_pos
  have hn_r : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnv : (2 : ℝ) ≤ (n : ℝ) / (v : ℝ) := by
    rw [le_div_iff₀ hv_r]; exact_mod_cast hvn
  have hterm : ∀ i ∈ Finset.range (a + 1),
      (Nat.choose N (v + i) : ℝ) ≤ (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ i := by
    intro i _
    have hL : (v : ℝ) / (n : ℝ) * (n : ℝ) ≤ (v : ℝ) + 1 := by
      field_simp [hn_r.ne']; linarith
    have hc := choose_add_le_choose_mul_inv_pow (m := i) (L := 1) (p := (v : ℝ) / (n : ℝ))
      (by positivity) hN (by simpa using hL)
    simpa [inv_div] using hc
  calc (Finset.range (a + 1)).sum (fun i => (Nat.choose N (v + i) : ℝ))
      ≤ (Finset.range (a + 1)).sum (fun i => (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ i) :=
        Finset.sum_le_sum hterm
    _ = (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a *
          (Finset.range (a + 1)).sum (fun i => (((n : ℝ) / (v : ℝ))⁻¹) ^ (a - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hne : (n : ℝ) / (v : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (n : ℝ) / (v : ℝ)).ne'
        rw [inv_pow, mul_assoc, ← div_eq_mul_inv]
        congr 1
        rw [eq_div_iff (pow_pos (by linarith) _).ne', ← pow_add, Nat.add_sub_cancel' hia]
    _ ≤ (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a *
          (Finset.range (a + 1)).sum (fun j => ((1 : ℝ) / 2) ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_le_sum fun j hj => ?_
        have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [show a - (a + 1 - 1 - j) = j by omega]
        exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hnv) j
    _ ≤ (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a * 2 :=
        mul_le_mul_of_nonneg_left (geom_sum_half_le_two _) (by positivity)
    _ = 2 * (Nat.choose N v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a := by ring

private lemma rao_case1_weight_sum {H : Finset (Finset α)} {Y : Finset α}
    {n v : ℕ} {ν : Finset α → ℝ} {χ : Finset α → Finset α}
    {φ : ℕ → ℕ → ℝ} {jMin : Finset α → Finset α} {bfn : Finset α → Finset α → ℕ}
    (hn_pos : 0 < n) (hv_pos : 0 < v) (hY_le_n : Y.card ≤ n) (hvn : 2 * v ≤ n) (hv_le : v ≤ Y.card)
    (hνnn : ∀ S, 0 ≤ ν S) (hφ_pos : ∀ a b, 0 < φ a b)
    (hχY : ∀ S ∈ H, χ S ⊆ Y) (ha_ge1 : ∀ S ∈ H, 1 ≤ (χ S).card)
    (hjMin_spec : ∀ M S, S ∈ H → χ S ⊆ M →
      jMin M ∈ H ∧ χ (jMin M) ⊆ M ∧ (χ (jMin M)).card ≤ (χ S).card)
    (hb_le_a : ∀ V S, S ∈ H → bfn V S ≤ (χ S).card)
    (hb_le_D : ∀ V S, S ∈ H → bfn V S ≤ (χ (jMin (V ∪ χ S)) ∩ χ S).card) :
    let τ : Finset α → Finset α → ℕ → Finset (Finset α) := fun A M a =>
      H.filter fun S' => A ⊆ χ S' ∧ χ S' ⊆ M ∧ (χ S').card = a
    let isCase1 : Finset α → Finset α → Prop := fun V S =>
      ∀ A ∈ (χ S).powersetCard (bfn V S), ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S' ≤ φ (χ S).card (bfn V S)
    ∑ q ∈ (Y.powersetCard v ×ˢ H).filter (fun q => isCase1 q.1 q.2),
      ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ (χ q.2).card *
        (2 * (Nat.choose Y.card v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ (χ q.2).card)⁻¹ *
        ((1 : ℝ) / 2) ^ (χ q.2).card * (((χ q.2).card + 1 : ℕ) : ℝ)⁻¹ *
        (ν q.2 / φ (χ q.2).card (bfn q.1 q.2)) * ((1 : ℝ) / 2) ^ (χ q.2).card) ≤ 1 / 2 := by
  intro τ isCase1
  have hcY_pos : (0 : ℝ) < Nat.choose Y.card v := by exact_mod_cast Nat.choose_pos hv_le
  let Ω := Y.powersetCard v ×ˢ H
  let Mset : ℕ → Finset (Finset α) := fun a =>
    (Finset.range (a + 1)).biUnion (fun i => Y.powersetCard (v + i))
  let denom : ℕ → ℝ := fun a => 2 * (Nat.choose Y.card v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a
  let baseC : ℕ → ℝ := fun a => (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (denom a)⁻¹ * ((1 : ℝ) / 2) ^ a
  have hdenom_pos : ∀ a, 0 < denom a := fun a =>
    mul_pos (mul_pos (by norm_num) hcY_pos)
      (pow_pos (div_pos (by exact_mod_cast hn_pos) (by exact_mod_cast hv_pos)) a)
  have hhalf_nn : ∀ a : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ a := fun a => pow_nonneg (by norm_num) a
  have hbaseC_nn : ∀ a, 0 ≤ baseC a := fun a =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hhalf_nn a)) (inv_nonneg.2 (hdenom_pos a).le))
      (hhalf_nn a)
  have h2a_cancel : ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ a = 1 := fun a => by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  let tupleSet := (Finset.Icc 1 n).sigma fun a =>
    ((Mset a).filter fun M => (χ (jMin M)).card ≤ a).sigma fun M =>
      (χ (jMin M)).powerset.sigma fun D =>
        ((Finset.range (a + 1)).filter fun b =>
          ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b).sigma fun b =>
          (τ (pickSubset D b) M a).sigma fun S =>
            (χ S).powerset
  let tWeight : (Σ a : ℕ, Σ M : Finset α, Σ D : Finset α, Σ b : ℕ, Σ S : Finset α, Finset α) → ℝ :=
    fun t => baseC t.1 * ((t.1 + 1 : ℕ) : ℝ)⁻¹ * (ν t.2.2.2.2.1 / φ t.1 t.2.2.2.1) * ((1 : ℝ) / 2) ^ t.1
  let enc : Finset α × Finset α →
      (Σ a : ℕ, Σ M : Finset α, Σ D : Finset α, Σ b : ℕ, Σ S : Finset α, Finset α) :=
    fun q => ⟨(χ q.2).card, q.1 ∪ χ q.2, χ (jMin (q.1 ∪ χ q.2)) ∩ χ q.2,
      bfn q.1 q.2, q.2, q.1 ∩ χ q.2⟩
  have hmaps : ∀ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), enc q ∈ tupleSet := by
    rintro ⟨V, S⟩ hq
    rcases Finset.mem_filter.1 hq with ⟨hΩ, hc1⟩
    rcases Finset.mem_product.1 hΩ with ⟨hV, hSH⟩
    rcases Finset.mem_powersetCard.1 hV with ⟨hVY, hVc⟩
    set a := (χ S).card
    set M := V ∪ χ S
    set b := bfn V S
    set D := χ (jMin M) ∩ χ S
    have hχS_Y : χ S ⊆ Y := hχY S hSH
    have ha_ge : 1 ≤ a := ha_ge1 S hSH
    have ha_le : a ≤ n := le_trans (Finset.card_le_card hχS_Y) hY_le_n
    have hMY : M ⊆ Y := Finset.union_subset hVY hχS_Y
    have hM_lo : v ≤ M.card := by rw [← hVc]; exact Finset.card_le_card Finset.subset_union_left
    have hM_hi : M.card ≤ v + a := by rw [← hVc]; exact Finset.card_union_le V (χ S)
    have hM_mem : M ∈ Mset a :=
      Finset.mem_biUnion.2 ⟨M.card - v, Finset.mem_range.2 (by omega),
        Finset.mem_powersetCard.2 ⟨hMY, by omega⟩⟩
    have hD_mem : D ∈ (χ (jMin M)).powerset := Finset.mem_powerset.2 Finset.inter_subset_left
    have hj := hjMin_spec M S hSH Finset.subset_union_right
    have hA_spec := pickSubset_spec (hb_le_D V S hSH)
    have hA_mem : pickSubset D b ∈ (χ S).powersetCard b :=
      Finset.mem_powersetCard.2 ⟨hA_spec.1.trans Finset.inter_subset_right, hA_spec.2⟩
    have hb_mem : b ∈ (Finset.range (a + 1)).filter fun b =>
        ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hb_le_a V S hSH)), hc1 _ hA_mem⟩
    have hS_mem : S ∈ τ (pickSubset D b) M a :=
      Finset.mem_filter.2 ⟨hSH, hA_spec.1.trans Finset.inter_subset_right, Finset.subset_union_right, rfl⟩
    have hI_mem : V ∩ χ S ∈ (χ S).powerset := Finset.mem_powerset.2 Finset.inter_subset_right
    exact Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨ha_ge, ha_le⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hM_mem, hj.2.2⟩,
        Finset.mem_sigma.2 ⟨hD_mem,
          Finset.mem_sigma.2 ⟨hb_mem, Finset.mem_sigma.2 ⟨hS_mem, hI_mem⟩⟩⟩⟩⟩
  have hinj_enc : Set.InjOn enc (Ω.filter (fun q => isCase1 q.1 q.2) : Set (Finset α × Finset α)) := by
    rintro ⟨V₁, S₁⟩ _ ⟨V₂, S₂⟩ _ hEq
    have hS : S₁ = S₂ := congr_arg (fun t => t.2.2.2.2.1) hEq
    subst hS
    have hM : V₁ ∪ χ S₁ = V₂ ∪ χ S₁ := congr_arg (fun t => t.2.1) hEq
    have hI : V₁ ∩ χ S₁ = V₂ ∩ χ S₁ := congr_arg (fun t => t.2.2.2.2.2) hEq
    have hV : V₁ = V₂ := by
      ext x
      have hxm := Finset.ext_iff.1 hM x
      have hxi := Finset.ext_iff.1 hI x
      simp only [Finset.mem_union, Finset.mem_inter] at hxm hxi
      by_cases hx : x ∈ χ S₁
      · simpa [hx] using hxi
      · simpa [hx] using hxm
    subst hV; rfl
  have hsum_le_tuple :
      ∑ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), tWeight (enc q) ≤ ∑ t ∈ tupleSet, tWeight t := by
    rw [← Finset.sum_image hinj_enc]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => by rcases Finset.mem_image.1 ht with ⟨q, hq, rfl⟩; exact hmaps q hq)
      fun t _ _ => mul_nonneg (mul_nonneg (mul_nonneg (hbaseC_nn t.1)
        (inv_nonneg.2 (Nat.cast_nonneg _))) (div_nonneg (hνnn _) (hφ_pos _ _).le)) (hhalf_nn t.1)
  have hstep_b : ∀ a M D b,
      b ∈ (Finset.range (a + 1)).filter (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b) →
      ∑ S ∈ τ (pickSubset D b) M a, ∑ _I ∈ (χ S).powerset,
        baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) * ((1 : ℝ) / 2) ^ a ≤
      baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ := by
    intro a M D b hb
    have hI : ∀ S ∈ τ (pickSubset D b) M a,
        ∑ _I ∈ (χ S).powerset,
          baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) * ((1 : ℝ) / 2) ^ a =
        baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) := by
      intro S hS
      have hcS : (χ S).card = a := (Finset.mem_filter.1 hS).2.2.2
      rw [Finset.sum_const, Finset.card_powerset, hcS, nsmul_eq_mul]
      set x := baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b)
      calc ((2 ^ a : ℕ) : ℝ) * (x * ((1 : ℝ) / 2) ^ a)
          = x * (((2 ^ a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ a) := by ring
        _ = x := by rw [h2a_cancel a, mul_one]
    rw [Finset.sum_congr rfl hI, ← Finset.mul_sum, ← Finset.sum_div]
    have hle1 : (∑ S ∈ τ (pickSubset D b) M a, ν S) / φ a b ≤ 1 :=
      div_le_one_of_le₀ (Finset.mem_filter.1 hb).2 (hφ_pos a b).le
    have hc_nn : 0 ≤ baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ :=
      mul_nonneg (hbaseC_nn a) (inv_nonneg.2 (Nat.cast_nonneg _))
    calc baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * ((∑ S ∈ τ (pickSubset D b) M a, ν S) / φ a b)
        ≤ baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 hc_nn
      _ = baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ := mul_one _
  have hstep_D : ∀ a M, (χ (jMin M)).card ≤ a →
      ∑ D ∈ (χ (jMin M)).powerset,
        ∑ b ∈ (Finset.range (a + 1)).filter (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b),
          ∑ S ∈ τ (pickSubset D b) M a, ∑ _I ∈ (χ S).powerset,
            baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) * ((1 : ℝ) / 2) ^ a ≤
      (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (denom a)⁻¹ := by
    intro a M hMa
    have hcard_b : ∀ D : Finset α,
        (((Finset.range (a + 1)).filter fun b =>
          ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b).card : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := fun D => by
      have h1 := Finset.card_filter_le (Finset.range (a + 1))
        (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b)
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    have hc_nn : 0 ≤ baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ :=
      mul_nonneg (hbaseC_nn a) (inv_nonneg.2 (Nat.cast_nonneg _))
    have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have h1 : ∑ D ∈ (χ (jMin M)).powerset,
        ∑ b ∈ (Finset.range (a + 1)).filter (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b),
          ∑ S ∈ τ (pickSubset D b) M a, ∑ _I ∈ (χ S).powerset,
            baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) * ((1 : ℝ) / 2) ^ a ≤
        ∑ _D ∈ (χ (jMin M)).powerset, baseC a := by
      refine Finset.sum_le_sum fun D _ => ?_
      calc _ ≤ ∑ _b ∈ (Finset.range (a + 1)).filter (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b),
              baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum fun b hb => hstep_b a M D b hb
        _ = (((Finset.range (a + 1)).filter fun b =>
              ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b).card : ℝ) *
              (baseC a * ((a + 1 : ℕ) : ℝ)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((a + 1 : ℕ) : ℝ) * (baseC a * ((a + 1 : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right (hcard_b D) hc_nn
        _ = baseC a := by rw [mul_comm (baseC a), ← mul_assoc, mul_inv_cancel₀ ha1_ne, one_mul]
    have hcard_le : ((2 ^ (χ (jMin M)).card : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hMa
    let pref := (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (denom a)⁻¹
    have hpref_nn : 0 ≤ pref :=
      mul_nonneg (mul_nonneg (by norm_num) (hhalf_nn a)) (inv_nonneg.2 (hdenom_pos a).le)
    calc _ ≤ ((χ (jMin M)).powerset.card : ℝ) * baseC a := by
            rw [Finset.sum_const, nsmul_eq_mul] at h1; exact h1
      _ = ((2 ^ (χ (jMin M)).card : ℕ) : ℝ) * (pref * ((1 : ℝ) / 2) ^ a) := by
            rw [Finset.card_powerset]
      _ ≤ ((2 ^ a : ℕ) : ℝ) * (pref * ((1 : ℝ) / 2) ^ a) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hpref_nn (hhalf_nn a))
      _ = pref * (((2 ^ a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ a) := by ring
      _ = pref := by rw [h2a_cancel a, mul_one]
  have hstep_a : ∀ a ∈ Finset.Icc 1 n,
      ∑ M ∈ (Mset a).filter (fun M => (χ (jMin M)).card ≤ a),
        ∑ D ∈ (χ (jMin M)).powerset,
          ∑ b ∈ (Finset.range (a + 1)).filter (fun b => ∑ S' ∈ τ (pickSubset D b) M a, ν S' ≤ φ a b),
            ∑ S ∈ τ (pickSubset D b) M a, ∑ _I ∈ (χ S).powerset,
              baseC a * ((a + 1 : ℕ) : ℝ)⁻¹ * (ν S / φ a b) * ((1 : ℝ) / 2) ^ a ≤
      (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a := by
    intro a _
    let pref := (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (denom a)⁻¹
    have hpref_nn : 0 ≤ pref :=
      mul_nonneg (mul_nonneg (by norm_num) (hhalf_nn a)) (inv_nonneg.2 (hdenom_pos a).le)
    have hMcard : ((Mset a).card : ℝ) ≤ denom a := by
      have hle : (Mset a).card ≤ (Finset.range (a + 1)).sum (fun i => Nat.choose Y.card (v + i)) := by
        refine le_trans Finset.card_biUnion_le ?_
        exact Finset.sum_le_sum fun i _ => le_of_eq (Finset.card_powersetCard _ _)
      exact le_trans (by exact_mod_cast hle) (sum_choose_add_le hY_le_n hv_pos hvn)
    calc _ ≤ ∑ _M ∈ (Mset a).filter (fun M => (χ (jMin M)).card ≤ a), pref :=
            Finset.sum_le_sum fun M hM => hstep_D a M (Finset.mem_filter.1 hM).2
      _ ≤ ∑ _M ∈ Mset a, pref :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hpref_nn
      _ = ((Mset a).card : ℝ) * pref := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ denom a * pref := mul_le_mul_of_nonneg_right hMcard hpref_nn
      _ = (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a := by
            dsimp only [pref]
            rw [mul_comm ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a), ← mul_assoc,
              mul_inv_cancel₀ (hdenom_pos a).ne', one_mul]
  have hgeom : ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a ≤ 1 / 2 := by
    have hsub : Finset.Icc 1 n ⊆ (Finset.range n).image (fun j => 1 + j) := by
      intro a ha; rcases Finset.mem_Icc.1 ha with ⟨h1, h2⟩
      exact Finset.mem_image.2 ⟨a - 1, Finset.mem_range.2 (by omega), by omega⟩
    calc ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a
        ≤ ∑ a ∈ (Finset.range n).image (fun j => 1 + j), (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (hhalf_nn _)
      _ = ∑ j ∈ Finset.range n, (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ (1 + j) :=
          Finset.sum_image (fun _ _ _ _ h => by omega)
      _ = (1 : ℝ) / 4 * ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_one]; ring
      _ ≤ (1 : ℝ) / 4 * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two n) (by norm_num)
      _ = 1 / 2 := by norm_num
  have htuple_le : ∑ t ∈ tupleSet, tWeight t ≤ 1 / 2 := by
    simp only [tupleSet, Finset.sum_sigma, tWeight]
    exact le_trans (Finset.sum_le_sum hstep_a) hgeom
  exact le_trans hsum_le_tuple htuple_le

private lemma rao_case2_weight_sum {X Y : Finset α} {H : Finset (Finset α)} {ν : Finset α → ℝ} {κ : ℝ} {n v : ℕ}
    {χ : Finset α → Finset α} {φ : ℕ → ℕ → ℝ}
    (hsp : IsSpread X ν κ) (hκ : 0 < κ) (hn_pos : 0 < n) (hv_pos : 0 < v)
    (hY_ge_half : n ≤ 2 * Y.card) (hv_le : v ≤ Y.card) (hv_lb : (2 : ℝ) ^ 31 * κ * (n : ℝ) ≤ (v : ℝ))
    (hH_sub : ∀ S ∈ H, S ⊆ X) (hχ_sub : ∀ S ∈ H, χ S ⊆ S) (hχY : ∀ S ∈ H, χ S ⊆ Y)
    (hφ_eq : ∀ a b, φ a b = ((2 : ℝ) ^ 14 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)))
    (hφ_pos : ∀ a b, 0 < φ a b)
    (hS1 : ∑ S ∈ H, ν S = 1) :
    let ρ : ℝ := (2 : ℝ) ^ 14
    let τ : Finset α → Finset α → ℕ → Finset (Finset α) := fun A M a =>
      H.filter fun S' => A ⊆ χ S' ∧ χ S' ⊆ M ∧ (χ S').card = a
    let w2 : Finset α × Finset α → ℝ := fun q =>
      (1 : ℝ) / 2 * ν q.2 * ((1 : ℝ) / 2) ^ (χ q.2).card *
        ((Nat.choose Y.card v : ℝ) * ((4 : ℝ) / ρ) ^ (χ q.2).card)⁻¹
    ∑ q ∈ (Y.powersetCard v ×ˢ H).filter (fun q =>
        ∃ A ∈ (χ q.2).powerset, φ (χ q.2).card A.card < ∑ S' ∈ τ A (q.1 ∪ χ q.2) (χ q.2).card, ν S'),
      w2 q ≤ 1 / 2 := by
  intro ρ τ w2
  have hν := hsp.1
  have hcY_pos : (0 : ℝ) < Nat.choose Y.card v := by exact_mod_cast Nat.choose_pos hv_le
  have hY_pos : 0 < Y.card := by omega
  have hv_r : (0 : ℝ) < v := by exact_mod_cast hv_pos
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hhalf_nn : ∀ a : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ a := fun a => pow_nonneg (by norm_num) a
  have h4ρ_pos : ∀ a : ℕ, 0 < ((4 : ℝ) / ρ) ^ a := fun a => pow_pos (div_pos (by norm_num) hρ_pos) a
  have h2vn_nn : 0 ≤ 2 * (v : ℝ) / (n : ℝ) := div_nonneg (mul_nonneg (by norm_num) hv_r.le) hn_r.le
  have hvκn_pos : 0 < (v : ℝ) / (κ * (n : ℝ)) := div_pos hv_r (mul_pos hκ hn_r)
  have hbad_card : ∀ S ∈ H, ∀ A ∈ (χ S).powerset,
      ((Y.powersetCard v).filter (fun V => φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S')).card ≤
        (Nat.choose Y.card v : ℝ) * ((4 : ℝ) / ρ) ^ (χ S).card := by
    intro S hSH A hA
    set a := (χ S).card
    set b := A.card
    have hAsub : A ⊆ χ S := Finset.mem_powerset.1 hA
    have hexp_τ : ∑ V ∈ Y.powersetCard v, ∑ S' ∈ τ A (V ∪ χ S) a, ν S' ≤
        (Nat.choose Y.card v : ℝ) * (((4 : ℝ) / ρ) ^ a * φ a b) := by
      have hpart : ∑ V ∈ Y.powersetCard v, ∑ S' ∈ τ A (V ∪ χ S) a, ν S' =
          ∑ B ∈ (χ S).powerset.filter (A ⊆ ·),
            ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
              ν S' * (((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card : ℝ) := by
        have h1 : ∀ V ∈ Y.powersetCard v,
            ∑ S' ∈ τ A (V ∪ χ S) a, ν S' =
            ∑ B ∈ (χ S).powerset.filter (A ⊆ ·),
              ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
                if χ S' \ B ⊆ V then ν S' else 0 := by
          intro V _
          have hp : τ A (V ∪ χ S) a =
              ((χ S).powerset.filter (A ⊆ ·)).biUnion (fun B =>
                (H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a)).filter (fun S' => χ S' \ B ⊆ V)) := by
            ext S'; simp only [τ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
            constructor
            · rintro ⟨hS', hAS', hsub, hc⟩
              refine ⟨χ S' ∩ χ S, ⟨Finset.inter_subset_right, Finset.subset_inter hAS' hAsub⟩,
                ⟨hS', rfl, hc⟩, fun x hx => ?_⟩
              rcases Finset.mem_sdiff.1 hx with ⟨hx1, hx2⟩
              exact (Finset.mem_union.1 (hsub hx1)).resolve_right (fun h => hx2 (Finset.mem_inter.2 ⟨hx1, h⟩))
            · rintro ⟨B, ⟨_, hAB⟩, ⟨hS', hB, hc⟩, hsd⟩
              refine ⟨hS', hAB.trans (hB ▸ Finset.inter_subset_left), fun x hx => ?_, hc⟩
              by_cases hxB : x ∈ B
              · exact Finset.mem_union_right _ (Finset.inter_subset_right (hB ▸ hxB))
              · exact Finset.mem_union_left _ (hsd (Finset.mem_sdiff.2 ⟨hx, hxB⟩))
          have hd : Set.PairwiseDisjoint (((χ S).powerset.filter (A ⊆ ·)) : Set (Finset α))
              (fun B => (H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a)).filter (fun S' => χ S' \ B ⊆ V)) := by
            intro B₁ _ B₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro S' h1 h2
            exact hne ((Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2.1.symm.trans
              (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2.1)
          rw [hp, Finset.sum_biUnion hd]
          exact Finset.sum_congr rfl fun B _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ => by
          simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hpart]
      have hBbound : ∀ B ∈ (χ S).powerset.filter (A ⊆ ·),
          ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
            ν S' * (((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card : ℝ) ≤
          (Nat.choose Y.card v : ℝ) * ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) := by
        intro B hB
        rcases Finset.mem_filter.1 hB with ⟨hBsub, hAB⟩
        have hBsub' : B ⊆ χ S := Finset.mem_powerset.1 hBsub
        have hBX : B ⊆ X := hBsub'.trans ((hχ_sub S hSH).trans (hH_sub S hSH))
        have hBcard_ge : b ≤ B.card := Finset.card_le_card hAB
        have hBcard_le : B.card ≤ a := Finset.card_le_card hBsub'
        have hch_bd : ∀ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
            (((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card : ℝ) ≤
              (Nat.choose Y.card v : ℝ) * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card) := by
          intro S' hS'
          rcases Finset.mem_filter.1 hS' with ⟨hS'H, hIB, hcS'⟩
          have hT_sub : χ S' \ B ⊆ Y := Finset.sdiff_subset.trans (hχY S' hS'H)
          have hT_card : (χ S' \ B).card = a - B.card := by
            rw [Finset.card_sdiff_of_subset (hIB ▸ Finset.inter_subset_left), hcS']
          by_cases htv : (χ S' \ B).card ≤ v
          · have heq : ((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card =
                Nat.choose (Y.card - (χ S' \ B).card) (v - (χ S' \ B).card) := by
              rw [← Finset.card_sdiff_of_subset hT_sub, ← Finset.card_powersetCard]
              refine Finset.card_bij (fun V _ => V \ (χ S' \ B)) ?_ ?_ ?_
              · intro V hV
                rcases Finset.mem_filter.1 hV with ⟨hVm, hTV⟩
                rcases Finset.mem_powersetCard.1 hVm with ⟨hVY, hVc⟩
                exact Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset_sdiff hVY Subset.rfl,
                  by rw [Finset.card_sdiff_of_subset hTV, hVc]⟩
              · intro V₁ hV₁ V₂ hV₂ hEq
                have h1 := (Finset.mem_filter.1 hV₁).2
                have h2 := (Finset.mem_filter.1 hV₂).2
                have := congr_arg (fun s => s ∪ (χ S' \ B)) hEq
                simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
              · intro W hW
                rcases Finset.mem_powersetCard.1 hW with ⟨hWY, hWc⟩
                have hdisj : Disjoint W (χ S' \ B) := Finset.disjoint_left.2 fun x hx1 hx2 =>
                  (Finset.mem_sdiff.1 (hWY hx1)).2 hx2
                refine ⟨W ∪ (χ S' \ B), Finset.mem_filter.2
                  ⟨Finset.mem_powersetCard.2 ⟨Finset.union_subset (hWY.trans Finset.sdiff_subset) hT_sub,
                    by rw [Finset.card_union_of_disjoint hdisj, hWc]; omega⟩,
                   Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
            rw [heq, hT_card]
            have hc1 := choose_sdiff_le_mul_div_pow hY_pos hv_le (hT_card ▸ htv)
            have hrat : (v : ℝ) / (Y.card : ℝ) ≤ 2 * (v : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by exact_mod_cast hY_pos) hn_r]
              have : (n : ℝ) ≤ 2 * (Y.card : ℝ) := by exact_mod_cast hY_ge_half
              nlinarith [hv_r]
            exact le_trans hc1 (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hv_r.le (Nat.cast_nonneg _)) hrat _) hcY_pos.le)
          · have heq : (Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V) = ∅ := by
              ext V; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hVc⟩, hTV⟩
              exact htv (hVc ▸ Finset.card_le_card hTV)
            rw [heq, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg hcY_pos.le (pow_nonneg h2vn_nn _)
        have hκB : ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a), ν S' ≤ κ ^ B.card := by
          have hsub : H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a) ⊆
              X.powerset.filter (B ⊆ ·) := by
            intro S' hS'
            rcases Finset.mem_filter.1 hS' with ⟨hS'H, hIB, _⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hH_sub S' hS'H),
              (hIB ▸ Finset.inter_subset_left).trans (hχ_sub S' hS'H)⟩
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν.1 _)
            (hsp.2 B hBX)
        have hpow_alg : κ ^ B.card * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card) ≤
            (2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)) := by
          have h1 : κ ^ B.card * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card) =
              (2 * (v : ℝ) / (n : ℝ)) ^ a * ((2 * (v : ℝ) / (κ * (n : ℝ))) ^ B.card)⁻¹ := by
            have hsplit : (2 * (v : ℝ) / (n : ℝ)) ^ a =
                (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card) * (2 * (v : ℝ) / (n : ℝ)) ^ B.card := by
              rw [← pow_add, Nat.sub_add_cancel hBcard_le]
            rw [hsplit]
            field_simp [hκ.ne', hv_r.ne', hn_r.ne']
            rw [← mul_pow]; congr 1; field_simp [hκ.ne', hn_r.ne']
          rw [h1, zpow_neg, zpow_natCast]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hvκn_pos b) ?_) (pow_nonneg h2vn_nn a)
          have hge1 : (1 : ℝ) ≤ (v : ℝ) / (κ * (n : ℝ)) := by
            rw [one_le_div (mul_pos hκ hn_r)]; nlinarith
          calc ((v : ℝ) / (κ * (n : ℝ))) ^ b
              ≤ ((v : ℝ) / (κ * (n : ℝ))) ^ B.card := pow_le_pow_right₀ hge1 hBcard_ge
            _ ≤ (2 * (v : ℝ) / (κ * (n : ℝ))) ^ B.card :=
                pow_le_pow_left₀ hvκn_pos.le
                  (div_le_div_of_nonneg_right (by linarith) (mul_pos hκ hn_r).le) _
        have hfac_nn : 0 ≤ (Nat.choose Y.card v : ℝ) * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card) :=
          mul_nonneg hcY_pos.le (pow_nonneg h2vn_nn _)
        calc ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
                ν S' * (((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card : ℝ)
            ≤ ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
                ν S' * ((Nat.choose Y.card v : ℝ) * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card)) :=
              Finset.sum_le_sum fun S' hS' => mul_le_mul_of_nonneg_left (hch_bd S' hS') (hν.1 S')
          _ = (∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a), ν S') *
                ((Nat.choose Y.card v : ℝ) * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ κ ^ B.card * ((Nat.choose Y.card v : ℝ) * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card)) :=
              mul_le_mul_of_nonneg_right hκB hfac_nn
          _ = (Nat.choose Y.card v : ℝ) * (κ ^ B.card * (2 * (v : ℝ) / (n : ℝ)) ^ (a - B.card)) := by ring
          _ ≤ (Nat.choose Y.card v : ℝ) *
                ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) :=
              mul_le_mul_of_nonneg_left hpow_alg hcY_pos.le
      have hBcard : (((χ S).powerset.filter (A ⊆ ·)).card : ℝ) ≤ (2 : ℝ) ^ a := by
        have h1 := Finset.card_filter_le (χ S).powerset (A ⊆ ·)
        rw [Finset.card_powerset] at h1
        exact_mod_cast h1
      have hrhs_nn : 0 ≤ (Nat.choose Y.card v : ℝ) *
          ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) :=
        mul_nonneg hcY_pos.le (mul_nonneg (pow_nonneg h2vn_nn a) (zpow_pos hvκn_pos _).le)
      calc ∑ B ∈ (χ S).powerset.filter (A ⊆ ·),
              ∑ S' ∈ H.filter (fun S' => χ S' ∩ χ S = B ∧ (χ S').card = a),
                ν S' * (((Y.powersetCard v).filter (fun V => χ S' \ B ⊆ V)).card : ℝ)
          ≤ ∑ _B ∈ (χ S).powerset.filter (A ⊆ ·),
              (Nat.choose Y.card v : ℝ) *
                ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) :=
            Finset.sum_le_sum hBbound
        _ = (((χ S).powerset.filter (A ⊆ ·)).card : ℝ) *
              ((Nat.choose Y.card v : ℝ) *
                ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ a *
              ((Nat.choose Y.card v : ℝ) *
                ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)))) :=
            mul_le_mul_of_nonneg_right hBcard hrhs_nn
        _ = (Nat.choose Y.card v : ℝ) * (((4 : ℝ) / ρ) ^ a * φ a b) := by
            rw [hφ_eq a b]
            have h4 : (2 : ℝ) ^ a * (2 * (v : ℝ) / (n : ℝ)) ^ a =
                ((4 : ℝ) / ρ) ^ a * (ρ * (v : ℝ) / (n : ℝ)) ^ a := by
              rw [← mul_pow, ← mul_pow]; congr 1
              dsimp only [ρ]; field_simp [(by norm_num : (2 : ℝ) ^ 14 ≠ 0)]; ring
            calc (2 : ℝ) ^ a * ((Nat.choose Y.card v : ℝ) *
                    ((2 * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))))
                = (Nat.choose Y.card v : ℝ) *
                    (((2 : ℝ) ^ a * (2 * (v : ℝ) / (n : ℝ)) ^ a) *
                      ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) := by ring
              _ = (Nat.choose Y.card v : ℝ) * (((4 : ℝ) / ρ) ^ a *
                    ((ρ * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)))) := by
                  rw [h4]; ring
    have hmark : (((Y.powersetCard v).filter (fun V => φ a b < ∑ S' ∈ τ A (V ∪ χ S) a, ν S')).card : ℝ) *
          φ a b ≤ ∑ V ∈ Y.powersetCard v, ∑ S' ∈ τ A (V ∪ χ S) a, ν S' := by
      rw [show (((Y.powersetCard v).filter (fun V => φ a b < ∑ S' ∈ τ A (V ∪ χ S) a, ν S')).card : ℝ) * φ a b =
          ∑ _V ∈ (Y.powersetCard v).filter (fun V => φ a b < ∑ S' ∈ τ A (V ∪ χ S) a, ν S'), φ a b by
        rw [Finset.sum_const, nsmul_eq_mul]]
      calc ∑ _V ∈ (Y.powersetCard v).filter (fun V => φ a b < ∑ S' ∈ τ A (V ∪ χ S) a, ν S'), φ a b
          ≤ ∑ V ∈ (Y.powersetCard v).filter (fun V => φ a b < ∑ S' ∈ τ A (V ∪ χ S) a, ν S'),
              ∑ S' ∈ τ A (V ∪ χ S) a, ν S' :=
            Finset.sum_le_sum fun V hV => le_of_lt (Finset.mem_filter.1 hV).2
        _ ≤ ∑ V ∈ Y.powersetCard v, ∑ S' ∈ τ A (V ∪ χ S) a, ν S' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => hν.1 _
    exact le_of_mul_le_mul_right (by linarith [hmark, hexp_τ]) (hφ_pos a b)
  have hw2_nn : ∀ V S, 0 ≤ w2 (V, S) := fun V S =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hν.1 S)) (hhalf_nn _))
      (inv_nonneg.2 (mul_pos hcY_pos (h4ρ_pos _)).le)
  have hcov : ∑ q ∈ (Y.powersetCard v ×ˢ H).filter (fun q =>
        ∃ A ∈ (χ q.2).powerset, φ (χ q.2).card A.card < ∑ S' ∈ τ A (q.1 ∪ χ q.2) (χ q.2).card, ν S'),
        w2 q ≤
      ∑ S ∈ H, ∑ A ∈ (χ S).powerset,
        ∑ _V ∈ (Y.powersetCard v).filter (fun V => φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S'),
          w2 (∅, S) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_le_sum fun S _ => ?_
    have hpt : ∀ V,
        (if ∃ A ∈ (χ S).powerset, φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S'
         then w2 (V, S) else 0) ≤
        ∑ A ∈ (χ S).powerset,
          if φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S' then w2 (V, S) else 0 := by
      intro V; split_ifs with hex
      · obtain ⟨A, hA, hgt⟩ := hex
        have hs := Finset.single_le_sum
          (f := fun A => if φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S' then w2 (V, S) else 0)
          (fun _ _ => by split_ifs; exact hw2_nn V S; exact le_rfl) hA
        simpa [hgt] using hs
      · exact Finset.sum_nonneg fun A _ => by split_ifs; exact hw2_nn V S; exact le_rfl
    have hstep1 : ∑ V ∈ Y.powersetCard v,
        @ite ℝ (∃ A ∈ (χ S).powerset, φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S')
          (Classical.propDecidable _) (w2 (V, S)) 0 ≤
        ∑ V ∈ Y.powersetCard v, ∑ A ∈ (χ S).powerset,
          if φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S' then w2 (V, S) else 0 :=
      Finset.sum_le_sum fun V _ => by convert hpt V
    refine le_trans hstep1 ?_
    rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun A _ => (Finset.sum_filter _ _).symm)
  have hsum_le : ∑ S ∈ H, ∑ A ∈ (χ S).powerset,
        ∑ _V ∈ (Y.powersetCard v).filter (fun V => φ (χ S).card A.card < ∑ S' ∈ τ A (V ∪ χ S) (χ S).card, ν S'),
          w2 (∅, S) ≤ 1 / 2 := by
    have h2a_cancel : ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ a = 1 := fun a => by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    calc _ ≤ ∑ S ∈ H, ∑ _A ∈ (χ S).powerset, (1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card := by
          refine Finset.sum_le_sum fun S hSH => Finset.sum_le_sum fun A hA => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          set den := (Nat.choose Y.card v : ℝ) * ((4 : ℝ) / ρ) ^ (χ S).card
          have hden : 0 < den := mul_pos hcY_pos (h4ρ_pos _)
          have hp_nn : 0 ≤ (1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card :=
            mul_nonneg (mul_nonneg (by norm_num) (hν.1 S)) (hhalf_nn _)
          calc (((Y.powersetCard v).filter _).card : ℝ) *
                  ((1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card * den⁻¹)
              ≤ den * ((1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card * den⁻¹) :=
                mul_le_mul_of_nonneg_right (hbad_card S hSH A hA) (mul_nonneg hp_nn (inv_nonneg.2 hden.le))
            _ = (1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card := by
                rw [mul_comm ((1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card),
                  ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
      _ = ∑ S ∈ H, (1 : ℝ) / 2 * ν S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          calc ((2 ^ (χ S).card : ℕ) : ℝ) * ((1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ (χ S).card)
              = ((1 : ℝ) / 2 * ν S) * (((2 ^ (χ S).card : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (χ S).card) := by ring
            _ = (1 : ℝ) / 2 * ν S := by rw [h2a_cancel _, mul_one]
      _ = 1 / 2 := by rw [← Finset.mul_sum, hS1, mul_one]
  exact le_trans hcov hsum_le

private lemma rao_pointwise_ratio_bound {C : ℝ} {n v a b : ℕ} {κ νS : ℝ} {c : Prop}
    (hC : 0 < C) (hn_pos : 0 < n) (hv_pos : 0 < v) (hκ : 0 < κ) (hνS : 0 < νS)
    (ha1 : 1 ≤ a) (hba : b ≤ a) (hv_lb : (2 : ℝ) ^ 31 * κ * (n : ℝ) ≤ (v : ℝ)) :
    let ρ : ℝ := (2 : ℝ) ^ 14
    let φab : ℝ := (ρ * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))
    let p : ℝ := νS / C
    let w : ℝ := if c then
        (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (2 * C * ((n : ℝ) / (v : ℝ)) ^ a)⁻¹ *
          ((1 : ℝ) / 2) ^ a * ((a + 1 : ℕ) : ℝ)⁻¹ * (νS / φab) * ((1 : ℝ) / 2) ^ a
      else (1 : ℝ) / 2 * νS * ((1 : ℝ) / 2) ^ a * (C * ((4 : ℝ) / ρ) ^ a)⁻¹
    Real.log (p / w) ≤ (20 * (a : ℝ) - 30 * (b : ℝ)) * Real.log 2 := by
  intro ρ φab p w
  have hv_r : (0 : ℝ) < v := by exact_mod_cast hv_pos
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hφ_pos : 0 < φab :=
    mul_pos (pow_pos (div_pos (mul_pos hρ_pos hv_r) hn_r) a)
      (zpow_pos (div_pos hv_r (mul_pos hκ hn_r)) _)
  have hp_pos : 0 < p := div_pos hνS hC
  have hhalf_pos : 0 < ((1 : ℝ) / 2) ^ a := pow_pos (by norm_num) a
  have hκn_pos : 0 < κ * (n : ℝ) := mul_pos hκ hn_r
  have hpw_le : p / w ≤ Real.exp ((20 * (a : ℝ) - 30 * (b : ℝ)) * Real.log 2) := by
    rw [show Real.exp ((20 * (a : ℝ) - 30 * (b : ℝ)) * Real.log 2) =
        (2 : ℝ) ^ (20 * (a : ℝ) - 30 * (b : ℝ)) by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
    by_cases hc1 : c
    · have hw_eq : w = (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a * (2 * C * ((n : ℝ) / (v : ℝ)) ^ a)⁻¹ *
          ((1 : ℝ) / 2) ^ a * ((a + 1 : ℕ) : ℝ)⁻¹ * (νS / φab) * ((1 : ℝ) / 2) ^ a := ite_eq_left hc1
      have hw1_pos : 0 < w := by
        rw [hw_eq]
        have hd : 0 < 2 * C * ((n : ℝ) / (v : ℝ)) ^ a :=
          mul_pos (mul_pos (by norm_num) hC) (pow_pos (div_pos hn_r hv_r) a)
        have ha1p : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hhalf_pos)
          (inv_pos.2 hd)) hhalf_pos) (inv_pos.2 ha1p)) (div_pos hνS hφ_pos)) hhalf_pos
      have heq : p / w = 4 * (2 : ℝ) ^ (3 * a) * ((a + 1 : ℕ) : ℝ) * ρ ^ a *
          ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)) := by
        have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
        have hinv_nv : (((n : ℝ) / (v : ℝ)) ^ a)⁻¹ = ((v : ℝ) / (n : ℝ)) ^ a := by
          rw [← inv_pow, inv_div]
        have h23 : (2 : ℝ) ^ a * (2 : ℝ) ^ a * (2 : ℝ) ^ a = (2 : ℝ) ^ (3 * a) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h12 : (2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
        have hcancel2 : (2 : ℝ) ^ (3 * a) * (((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a) = 1 := by
          calc (2 : ℝ) ^ (3 * a) * (((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a)
              = ((2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a) * ((2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a) *
                  ((2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a) := by rw [← h23]; ring
            _ = 1 := by rw [h12]; norm_num
        have hcancel_nv : ρ ^ a * (((n : ℝ) / (v : ℝ)) ^ a)⁻¹ *
            (((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)) / φab) = 1 := by
          rw [hinv_nv]; dsimp only [φab]
          rw [show (ρ * (v : ℝ) / (n : ℝ)) ^ a = ρ ^ a * ((v : ℝ) / (n : ℝ)) ^ a by
            rw [← mul_pow]; congr 1; ring]
          field_simp [hv_r.ne', hn_r.ne', hρ_pos.ne', (zpow_pos (div_pos hv_r hκn_pos) (-(b : ℤ))).ne']
        rw [div_eq_iff hw1_pos.ne', mul_comm, hw_eq]
        dsimp only [p]
        have hw1_rew : ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a *
              (2 * C * ((n : ℝ) / (v : ℝ)) ^ a)⁻¹ *
              ((1 : ℝ) / 2) ^ a * ((a + 1 : ℕ) : ℝ)⁻¹ *
              (νS / φab) * ((1 : ℝ) / 2) ^ a) *
            (4 * (2 : ℝ) ^ (3 * a) * ((a + 1 : ℕ) : ℝ) * ρ ^ a *
              ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))) =
            (νS / C) *
              (((4 : ℝ) / 4) * (((2 : ℝ) ^ (3 * a)) * (((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a * ((1 : ℝ) / 2) ^ a)) *
                (((a + 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ)⁻¹) *
                (ρ ^ a * (((n : ℝ) / (v : ℝ)) ^ a)⁻¹) *
                (((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)) / φab)) := by ring
        rw [hw1_rew, hcancel2, mul_one, mul_inv_cancel₀ ha1_ne, mul_one,
          show (4 : ℝ) / 4 = 1 by norm_num, one_mul, hcancel_nv, mul_one]
      rw [heq]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * a) := pow_le_pow_right₀ (by norm_num) (by omega)
      have ha_pow : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast nat_succ_le_two_pow a
      have hv_pow : ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(30 * (b : ℝ))) := by
        rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show (30 * (b : ℝ)) = ((30 * b : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        refine inv_anti₀ (pow_pos (by norm_num) _) ?_
        rw [pow_mul]
        refine pow_le_pow_left₀ (by norm_num) ?_ b
        rw [le_div_iff₀ hκn_pos]
        have : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 31 := by norm_num
        nlinarith [hκn_pos]
      have h2_nn : ∀ m : ℕ, 0 ≤ (2 : ℝ) ^ m := fun m => pow_nonneg (by norm_num) m
      have hp1 : 4 * (2 : ℝ) ^ (3 * a) ≤ (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (3 * a) :=
        mul_le_mul_of_nonneg_right h4 (h2_nn _)
      have hp2 : 4 * (2 : ℝ) ^ (3 * a) * ((a + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (3 * a) * (2 : ℝ) ^ a :=
        mul_le_mul hp1 ha_pow (Nat.cast_nonneg _) (mul_nonneg (h2_nn _) (h2_nn _))
      have hp3 : 4 * (2 : ℝ) ^ (3 * a) * ((a + 1 : ℕ) : ℝ) * ρ ^ a ≤
          (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (3 * a) * (2 : ℝ) ^ a * ((2 : ℝ) ^ 14) ^ a :=
        mul_le_mul_of_nonneg_right hp2 (pow_nonneg hρ_pos.le a)
      calc 4 * (2 : ℝ) ^ (3 * a) * ((a + 1 : ℕ) : ℝ) * ρ ^ a *
              ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))
          ≤ (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (3 * a) * (2 : ℝ) ^ a * ((2 : ℝ) ^ 14) ^ a *
              (2 : ℝ) ^ (-(30 * (b : ℝ))) :=
            mul_le_mul hp3 hv_pow (zpow_pos (div_pos hv_r hκn_pos) _).le
              (mul_nonneg (mul_nonneg (mul_nonneg (h2_nn _) (h2_nn _)) (h2_nn _)) (pow_nonneg (by norm_num) _))
        _ = (2 : ℝ) ^ (20 * (a : ℝ) - 30 * (b : ℝ)) := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
              show 2 * a + 3 * a + a + 14 * a = 20 * a by omega,
              ← Real.rpow_natCast (2 : ℝ) (20 * a), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
    · have hw_eq : w = (1 : ℝ) / 2 * νS * ((1 : ℝ) / 2) ^ a * (C * ((4 : ℝ) / ρ) ^ a)⁻¹ := ite_eq_right hc1
      have h4ρ_pos : 0 < ((4 : ℝ) / ρ) ^ a := pow_pos (div_pos (by norm_num) hρ_pos) a
      have hw2_pos : 0 < w := by
        rw [hw_eq]
        exact mul_pos (mul_pos (mul_pos (by norm_num) hνS) hhalf_pos) (inv_pos.2 (mul_pos hC h4ρ_pos))
      have heq : p / w = 2 * (2 : ℝ) ^ a * ((4 : ℝ) / ρ) ^ a := by
        rw [div_eq_iff hw2_pos.ne', mul_comm, hw_eq]; dsimp only [p]
        have h2 : (2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
        have h4 : ((4 : ℝ) / ρ) ^ a * (((4 : ℝ) / ρ) ^ a)⁻¹ = 1 := mul_inv_cancel₀ h4ρ_pos.ne'
        symm
        calc ((1 : ℝ) / 2 * νS * ((1 : ℝ) / 2) ^ a * (C * ((4 : ℝ) / ρ) ^ a)⁻¹) *
              (2 * (2 : ℝ) ^ a * ((4 : ℝ) / ρ) ^ a)
            = (νS / C) * (((2 : ℝ) ^ a * ((1 : ℝ) / 2) ^ a) *
                (((4 : ℝ) / ρ) ^ a * (((4 : ℝ) / ρ) ^ a)⁻¹)) := by rw [mul_inv]; ring
          _ = νS / C := by rw [h2, h4, mul_one, mul_one]
      rw [heq]
      have h2a : 2 * (2 : ℝ) ^ a * ((4 : ℝ) / ρ) ^ a ≤ (2 : ℝ) ^ (-(10 * (a : ℝ))) := by
        have : (2 : ℝ) ^ a * ((4 : ℝ) / ρ) ^ a = (2 : ℝ) ^ (-(11 * (a : ℝ))) := by
          rw [← mul_pow, show (2 : ℝ) * (4 / ρ) = ((2 : ℝ) ^ (11 : ℕ))⁻¹ by norm_num [ρ],
            inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        rw [mul_assoc, this]
        calc 2 * (2 : ℝ) ^ (-(11 * (a : ℝ)))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(11 * (a : ℝ))) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 - 11 * (a : ℝ)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
          _ ≤ (2 : ℝ) ^ (-(10 * (a : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (1 : ℝ) ≤ a by exact_mod_cast ha1])
      exact le_trans h2a (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show (b : ℝ) ≤ a by exact_mod_cast hba]))
  have hw_pos : 0 < w := by
    by_cases hc1 : c
    · rw [show w = _ from ite_eq_left hc1]
      have hd : 0 < 2 * C * ((n : ℝ) / (v : ℝ)) ^ a :=
        mul_pos (mul_pos (by norm_num) hC) (pow_pos (div_pos hn_r hv_r) a)
      have ha1p : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hhalf_pos)
        (inv_pos.2 hd)) hhalf_pos) (inv_pos.2 ha1p)) (div_pos hνS hφ_pos)) hhalf_pos
    · rw [show w = _ from ite_eq_right hc1]
      exact mul_pos (mul_pos (mul_pos (by norm_num) hνS) hhalf_pos)
        (inv_pos.2 (mul_pos hC (pow_pos (div_pos (by norm_num) hρ_pos) a)))
  calc Real.log (p / w)
      ≤ Real.log (Real.exp ((20 * (a : ℝ) - 30 * (b : ℝ)) * Real.log 2)) :=
        Real.log_le_log (div_pos hp_pos hw_pos) hpw_le
    _ = (20 * (a : ℝ) - 30 * (b : ℝ)) * Real.log 2 := Real.log_exp _

/-- **Rao (2020) Lemma 4 One-Step Minimum-Fragment Contraction (via Gibbs's inequality):**
For any `κ`-spread distribution `ν` on `X` (`κ > 0`, `n = |X| ≥ 1`), fixed `U ⊆ X` with
`2 |U| ≤ n`, and `v` satisfying `2^31 * κ * n ≤ v` and `2 v ≤ n` and `v ≤ |X \ U|`,
we have
`E_{V ~ Unif(X \ U, v), S ~ ν}[|minFrag (supp ν) S (U ∪ V)|] ≤ (2/3) · E_{S ~ ν}[|minFrag (supp ν) S U|]`. -/
theorem rao_spread_fragment_step {X U : Finset α} {ν : Finset α → ℝ} {κ : ℝ} {v : ℕ}
    (hsp : IsSpread X ν κ) (hκ : 0 < κ) (hUX : U ⊆ X)
    (hU2 : 2 * U.card ≤ X.card) (hvn : 2 * v ≤ X.card) (hv_le : v ≤ (X \ U).card)
    (hv_lb : (2 : ℝ) ^ 31 * κ * (X.card : ℝ) ≤ (v : ℝ)) :
    unifExpect (X \ U) v (fun V => ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S (U ∪ V)).card : ℝ)) ≤
      (2 : ℝ) / 3 * ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S U).card : ℝ) := by
  set H := supp X ν
  set n := X.card
  set Y := X \ U
  set ρ : ℝ := (2 : ℝ) ^ 14
  have hν := hsp.1
  by_cases hn0 : n = 0
  · have hXe : X = ∅ := Finset.card_eq_zero.1 hn0
    have hlhs0 : ∀ V, ∑ S ∈ H, ν S * ((minFrag H S (U ∪ V)).card : ℝ) = 0 := fun V =>
      Finset.sum_eq_zero fun S hSH => by
        have hSe : S = ∅ := Finset.subset_empty.1 (hXe ▸ (mem_supp_iff.1 hSH).1)
        have hme : minFrag H S (U ∪ V) = ∅ := Finset.subset_empty.1 (hSe ▸ minFrag_subset hSH)
        simp [hme]
    have hrhs0 : ∑ S ∈ H, ν S * ((minFrag H S U).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun S hSH => by
        have hSe : S = ∅ := Finset.subset_empty.1 (hXe ▸ (mem_supp_iff.1 hSH).1)
        have hme : minFrag H S U = ∅ := Finset.subset_empty.1 (hSe ▸ minFrag_subset hSH)
        simp [hme]
    simp [unifExpect, hlhs0, hrhs0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hv_pos : 0 < v := by
    have : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le (by positivity) hv_lb
    exact_mod_cast this
  have hY_card : Y.card = n - U.card := Finset.card_sdiff_of_subset hUX
  have hY_ge_half : n ≤ 2 * Y.card := by omega
  have hcY_pos : (0 : ℝ) < Nat.choose Y.card v := by exact_mod_cast Nat.choose_pos hv_le
  have hsupp_ne : H.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have h0 : ∑ S ∈ X.powerset, ν S = 0 := by
      have := sum_supp_eq_sum_powerset hν (fun _ => (1 : ℝ))
      simpa [H, he] using this.symm
    linarith [hν.2.2]
  -- Trivial case: some S ∈ H has minFrag H S U = ∅, so ALL S ∈ H have minFrag = ∅
  by_cases hhit : ∃ S ∈ H, minFrag H S U = ∅
  · obtain ⟨S₀, hS₀H, hmf0⟩ := hhit
    obtain ⟨S', hS'H, hS'U⟩ := (minFrag_eq_empty_iff hS₀H).1 hmf0
    have hlhs0 : ∀ V, ∑ S ∈ H, ν S * ((minFrag H S (U ∪ V)).card : ℝ) = 0 := fun V =>
      Finset.sum_eq_zero fun S hSH => by
        rw [(minFrag_eq_empty_iff hSH).2 ⟨S', hS'H, hS'U.trans Finset.subset_union_left⟩]
        simp
    have hrhs0 : ∑ S ∈ H, ν S * ((minFrag H S U).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun S hSH => by
        rw [(minFrag_eq_empty_iff hSH).2 ⟨S', hS'H, hS'U⟩]; simp
    simp [unifExpect, hlhs0, hrhs0]
  push Not at hhit
  -- Every S ∈ H satisfies 1 ≤ |minFrag H S U|
  have ha_ge1 : ∀ S ∈ H, 1 ≤ (minFrag H S U).card :=
    fun S hS => Finset.one_le_card.2 (hhit S hS)
  -- Define χ(S) := minFrag H S U, τ(A, M, a), and φ(a, b)
  let χ : Finset α → Finset α := fun S => minFrag H S U
  let φ : ℕ → ℕ → ℝ := fun a b =>
    (ρ * (v : ℝ) / (n : ℝ)) ^ a * ((v : ℝ) / (κ * (n : ℝ))) ^ (-(b : ℤ))
  have hφ_pos : ∀ a b, 0 < φ a b := fun a b =>
    mul_pos (pow_pos (by positivity) a) (zpow_pos (by positivity) _)
  let τ : Finset α → Finset α → ℕ → Finset (Finset α) := fun A M a =>
    H.filter fun S' => A ⊆ χ S' ∧ χ S' ⊆ M ∧ (χ S').card = a
  let jMin : Finset α → Finset α := fun M =>
    if h : (H.filter fun j => χ j ⊆ M).Nonempty then
      ((H.filter fun j => χ j ⊆ M).exists_min_image (fun j => (χ j).card) h).choose
    else ∅
  have hjMin_spec : ∀ M S, S ∈ H → χ S ⊆ M →
      jMin M ∈ H ∧ χ (jMin M) ⊆ M ∧ (χ (jMin M)).card ≤ (χ S).card := by
    intro M S hSH hsub
    have hne : (H.filter fun j => χ j ⊆ M).Nonempty := ⟨S, Finset.mem_filter.2 ⟨hSH, hsub⟩⟩
    have hspec := ((H.filter fun j => χ j ⊆ M).exists_min_image (fun j => (χ j).card) hne).choose_spec
    have heq : jMin M = ((H.filter fun j => χ j ⊆ M).exists_min_image (fun j => (χ j).card) hne).choose := by
      simp [jMin, hne]
    rw [heq]; rcases Finset.mem_filter.1 hspec.1 with ⟨h1, h2⟩
    exact ⟨h1, h2, hspec.2 S (Finset.mem_filter.2 ⟨hSH, hsub⟩)⟩
  -- Define Case 1 predicate on (V, S)
  let isCase1 : Finset α → Finset α → Prop := fun V S =>
    let a := (χ S).card
    let M := V ∪ χ S
    let b := (minFrag H S (U ∪ V)).card
    ∀ A ∈ (χ S).powersetCard b, ∑ S' ∈ τ A M a, ν S' ≤ φ a b
  -- Joint sample space Ω = (Y.powersetCard v) ×ˢ H with law p(V, S) = ν(S) / C(|Y|, v)
  let Ω := Y.powersetCard v ×ˢ H
  let pLaw : Finset α × Finset α → ℝ := fun q => ν q.2 / (Nat.choose Y.card v : ℝ)
  have hp_pos : ∀ q ∈ Ω, 0 < pLaw q := fun q hq =>
    div_pos (mem_supp_iff.1 (Finset.mem_product.1 hq).2).2 hcY_pos
  have hp_sum : ∑ q ∈ Ω, pLaw q = 1 := by
    rw [Finset.sum_product]
    have hS1 : ∑ S ∈ H, ν S = 1 := by
      have := sum_supp_eq_sum_powerset hν (fun _ => (1 : ℝ))
      simpa [H, hν.2.2] using this
    simp_rw [pLaw, ← Finset.sum_div, hS1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    field_simp [hcY_pos.ne']
  -- Case 1 weight function w₁(V, S)
  let w1 : Finset α × Finset α → ℝ := fun q =>
    let V := q.1; let S := q.2
    let a := (χ S).card; let b := (minFrag H S (U ∪ V)).card
    (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ a *
      (2 * (Nat.choose Y.card v : ℝ) * ((n : ℝ) / (v : ℝ)) ^ a)⁻¹ *
      ((1 : ℝ) / 2) ^ a * ((a + 1 : ℕ) : ℝ)⁻¹ *
      (ν S / φ a b) * ((1 : ℝ) / 2) ^ a
  -- Case 2 weight function w₂(V, S)
  let w2 : Finset α × Finset α → ℝ := fun q =>
    let S := q.2; let a := (χ S).card
    (1 : ℝ) / 2 * ν S * ((1 : ℝ) / 2) ^ a *
      ((Nat.choose Y.card v : ℝ) * ((4 : ℝ) / ρ) ^ a)⁻¹
  let wLaw : Finset α × Finset α → ℝ := fun q =>
    if isCase1 q.1 q.2 then w1 q else w2 q
  have hw_pos : ∀ q ∈ Ω, 0 < wLaw q := by
    intro q hq
    have hνS : 0 < ν q.2 := (mem_supp_iff.1 (Finset.mem_product.1 hq).2).2
    have hρ : 0 < ρ := by positivity
    unfold wLaw; split_ifs
    · unfold w1
      have := hφ_pos (χ q.2).card (minFrag H q.2 (U ∪ q.1)).card
      positivity
    · unfold w2; positivity
  -- Bound ∑_{q ∈ Ω, Case 1} w₁(q) ≤ 1 / 2
  have hw1_sum : ∑ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), w1 q ≤ 1 / 2 := by
    refine rao_case1_weight_sum (H := H) (Y := Y) (n := n) (v := v) (ν := ν)
      (χ := χ) (φ := φ) (jMin := jMin) (bfn := fun V S => (minFrag H S (U ∪ V)).card)
      hn_pos hv_pos (by omega) hvn hv_le hν.1 hφ_pos
      (fun S hSH => Finset.subset_sdiff.2
        ⟨(minFrag_subset hSH).trans (mem_supp_iff.1 hSH).1, minFrag_disjoint.symm⟩)
      ha_ge1 hjMin_spec ?_ ?_
    · intro V S hSH
      have hcomp : minWitness H S U ⊆ (U ∪ V) ∪ S :=
        (minWitness_spec (W := U) hSH).2.1.trans
          (Finset.union_subset_union_left Finset.subset_union_left)
      calc (minFrag H S (U ∪ V)).card ≤ (minWitness H S U \ (U ∪ V)).card :=
            (minWitness_spec (W := U ∪ V) hSH).2.2 _ (minWitness_spec (W := U) hSH).1 hcomp
        _ ≤ (minWitness H S U \ U).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left)
    · intro V S hSH
      set M := V ∪ χ S
      set D := χ (jMin M) ∩ χ S
      have hj := hjMin_spec M S hSH Finset.subset_union_right
      set Sh := minWitness H (jMin M) U
      have hSh_sub : Sh ⊆ (U ∪ V) ∪ S := by
        calc Sh ⊆ U ∪ χ (jMin M) := fun x hx =>
              if h : x ∈ U then Finset.mem_union_left _ h
              else Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
          _ ⊆ U ∪ M := Finset.union_subset_union_right hj.2.1
          _ = (U ∪ V) ∪ χ S := by simp [M, Finset.union_assoc]
          _ ⊆ (U ∪ V) ∪ S := Finset.union_subset_union_right (minFrag_subset hSH)
      have hsd_sub : Sh \ (U ∪ V) ⊆ D := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxSh, hxUV⟩
        have hxU : x ∉ U := fun h => hxUV (Finset.mem_union_left _ h)
        have hxV : x ∉ V := fun h => hxUV (Finset.mem_union_right _ h)
        have hxχj : x ∈ χ (jMin M) := Finset.mem_sdiff.2 ⟨hxSh, hxU⟩
        exact Finset.mem_inter.2 ⟨hxχj, (Finset.mem_union.1 (hj.2.1 hxχj)).resolve_left hxV⟩
      calc (minFrag H S (U ∪ V)).card ≤ (Sh \ (U ∪ V)).card :=
            (minWitness_spec (W := U ∪ V) hSH).2.2 Sh (minWitness_spec (W := U) hj.1).1 hSh_sub
        _ ≤ D.card := Finset.card_le_card hsd_sub
  -- Bound ∑_{q ∈ Ω, Case 2} w₂(q) ≤ 1 / 2
  have hw2_sum : ∑ q ∈ Ω.filter (fun q => ¬ isCase1 q.1 q.2), w2 q ≤ 1 / 2 := by
    have hS1 : ∑ S ∈ H, ν S = 1 := by
      have := sum_supp_eq_sum_powerset hν (fun _ => (1 : ℝ))
      simpa [H, hν.2.2] using this
    have hsub : Ω.filter (fun q => ¬ isCase1 q.1 q.2) ⊆
        Ω.filter (fun q => ∃ A ∈ (χ q.2).powerset,
          φ (χ q.2).card A.card < ∑ S' ∈ τ A (q.1 ∪ χ q.2) (χ q.2).card, ν S') := by
      intro ⟨V, S⟩ hq
      rcases Finset.mem_filter.1 hq with ⟨hΩ, hnc1⟩
      refine Finset.mem_filter.2 ⟨hΩ, ?_⟩
      dsimp only [isCase1] at hnc1; push Not at hnc1
      obtain ⟨A, hA, hgt⟩ := hnc1
      exact ⟨A, Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hA).1,
        by rwa [(Finset.mem_powersetCard.1 hA).2]⟩
    have hw2_nn : ∀ q, 0 ≤ w2 q := fun q => by
      dsimp only [w2]
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hν.1 q.2)) (pow_nonneg (by norm_num) _))
        (inv_nonneg.2 (mul_pos hcY_pos (pow_pos (div_pos (by norm_num) hρ_pos) _)).le)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw2_nn q) ?_
    have hw2_bound := rao_case2_weight_sum (X := X) (H := H) (Y := Y) (ν := ν) (κ := κ) (n := n) (v := v)
      (χ := χ) (φ := φ) hsp hκ hn_pos hv_pos hY_ge_half hv_le hv_lb
      (fun S hSH => (mem_supp_iff.1 hSH).1) (fun S hSH => minFrag_subset hSH)
      (fun S hSH => Finset.subset_sdiff.2
        ⟨(minFrag_subset hSH).trans (mem_supp_iff.1 hSH).1, minFrag_disjoint.symm⟩)
      (fun _ _ => rfl) hφ_pos hS1
    dsimp only at hw2_bound
    refine le_trans (le_of_eq (Finset.sum_congr (by ext q; simp [Ω, τ]) fun _ _ => rfl)) hw2_bound
  -- Total weight ≤ 1
  have hw_sum : ∑ q ∈ Ω, wLaw q ≤ 1 := by
    have hsplit : ∑ q ∈ Ω, wLaw q =
        ∑ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), w1 q +
        ∑ q ∈ Ω.filter (fun q => ¬ isCase1 q.1 q.2), w2 q := by
      have h1 : ∑ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), wLaw q =
          ∑ q ∈ Ω.filter (fun q => isCase1 q.1 q.2), w1 q :=
        Finset.sum_congr rfl fun q hq => by
          dsimp only [wLaw]; exact ite_eq_left (Finset.mem_filter.1 hq).2
      have h2 : ∑ q ∈ Ω.filter (fun q => ¬ isCase1 q.1 q.2), wLaw q =
          ∑ q ∈ Ω.filter (fun q => ¬ isCase1 q.1 q.2), w2 q :=
        Finset.sum_congr rfl fun q hq => by
          dsimp only [wLaw]; exact ite_eq_right (Finset.mem_filter.1 hq).2
      rw [← Finset.sum_filter_add_sum_filter_not Ω (fun q => isCase1 q.1 q.2) wLaw]
      exact congr_arg₂ (· + ·)
        ((Finset.sum_congr (by ext q; simp only [Finset.mem_filter]) fun _ _ => rfl).trans h1)
        ((Finset.sum_congr (by ext q; simp only [Finset.mem_filter]) fun _ _ => rfl).trans h2)
    linarith [hw1_sum, hw2_sum]
  -- Apply Gibbs's inequality: 0 ≤ ∑ pLaw(q) * log(pLaw(q) / wLaw(q))
  have hgibbs := gibbs_nonneg Ω pLaw wLaw hp_pos hw_pos hp_sum hw_sum
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  -- Pointwise ratio bound: pLaw(q) / wLaw(q) ≤ 2 ^ (20 a - 30 b)
  have hrat : ∀ q ∈ Ω,
      Real.log (pLaw q / wLaw q) ≤
        ((20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) * Real.log 2) := by
    intro ⟨V, S⟩ hq
    rcases Finset.mem_product.1 hq with ⟨_, hSH⟩
    set a := (χ S).card
    set b := (minFrag H S (U ∪ V)).card
    have ha1 : 1 ≤ a := ha_ge1 S hSH
    have hba : b ≤ a := by
      have hcomp : minWitness H S U ⊆ (U ∪ V) ∪ S :=
        (minWitness_spec (W := U) hSH).2.1.trans
          (Finset.union_subset_union_left Finset.subset_union_left)
      calc b ≤ (minWitness H S U \ (U ∪ V)).card :=
            (minWitness_spec (W := U ∪ V) hSH).2.2 _ (minWitness_spec (W := U) hSH).1 hcomp
        _ ≤ (minWitness H S U \ U).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left)
    have hνS : 0 < ν S := (mem_supp_iff.1 hSH).2
    have hbd := rao_pointwise_ratio_bound (C := (Nat.choose Y.card v : ℝ)) (n := n) (v := v)
      (a := a) (b := b) (κ := κ) (νS := ν S) (c := isCase1 V S)
      hcY_pos hn_pos hv_pos hκ hνS ha1 hba hv_lb
    dsimp only at hbd
    by_cases hc1 : isCase1 V S
    · have hw : wLaw (V, S) = w1 (V, S) := by dsimp only [wLaw]; exact ite_eq_left hc1
      rw [hw]; rw [ite_eq_left hc1] at hbd; exact hbd
    · have hw : wLaw (V, S) = w2 (V, S) := by dsimp only [wLaw]; exact ite_eq_right hc1
      rw [hw]; rw [ite_eq_right hc1] at hbd; exact hbd
  have hineq : 0 ≤ ∑ q ∈ Ω, pLaw q *
      ((20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) * Real.log 2) :=
    le_trans hgibbs (Finset.sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_left (hrat q hq) (hp_pos q hq).le)
  have hineq' : 0 ≤ ∑ q ∈ Ω, pLaw q *
      (20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) := by
    have : ∑ q ∈ Ω, pLaw q *
        ((20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) * Real.log 2) =
      (∑ q ∈ Ω, pLaw q *
        (20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ))) * Real.log 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this] at hineq
    exact nonneg_of_mul_nonneg_left hineq hlog2_pos
  have hE1 : ∑ q ∈ Ω, pLaw q * ((χ q.2).card : ℝ) =
      ∑ S ∈ H, ν S * ((χ S).card : ℝ) := by
    rw [Finset.sum_product_right]
    simp_rw [pLaw, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul]
    field_simp [hcY_pos.ne']
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hE2 : ∑ q ∈ Ω, pLaw q * ((minFrag H q.2 (U ∪ q.1)).card : ℝ) =
      unifExpect Y v (fun V => ∑ S ∈ H, ν S * ((minFrag H S (U ∪ V)).card : ℝ)) := by
    rw [Finset.sum_product]; unfold unifExpect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ => by simp only [pLaw]; ring
  have hrew : ∑ q ∈ Ω, pLaw q * (20 * ((χ q.2).card : ℝ) - 30 * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) =
      20 * (∑ q ∈ Ω, pLaw q * ((χ q.2).card : ℝ)) -
      30 * (∑ q ∈ Ω, pLaw q * ((minFrag H q.2 (U ∪ q.1)).card : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  linarith [hineq', hrew, hE1, hE2]

/-- **Rao (2020) Lemma 4 (Uniform Subset Spread Lemma):**
For `m` steps of size `v ≥ 2^31 κ n` with `2 m v ≤ n`, a uniformly random `(m v)`-subset
satisfies `E[|minFrag (supp ν) S W|] ≤ ℓ · (2/3)^m`. -/
theorem rao_uniform_spread_lemma {X : Finset α} {ν : Finset α → ℝ} {κ : ℝ} {ℓ v : ℕ}
    (hsp : IsSpread X ν κ) (hbd : ∀ S ∈ supp X ν, S.card ≤ ℓ) (hκ : 0 < κ)
    (hv_lb : (2 : ℝ) ^ 31 * κ * (X.card : ℝ) ≤ (v : ℝ)) :
    ∀ m : ℕ, 2 * (m * v) ≤ X.card →
      unifExpect X (m * v) (fun W => ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S W).card : ℝ)) ≤
        (ℓ : ℝ) * ((2 : ℝ) / 3) ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [zero_mul, pow_zero, mul_one, unifExpect, Finset.powersetCard_zero,
      Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, div_one]
    have hS1 : ∑ S ∈ supp X ν, ν S = 1 := by
      have := sum_supp_eq_sum_powerset hsp.1 (fun _ => (1 : ℝ))
      simpa [hsp.1.2.2] using this
    calc ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S ∅).card : ℝ)
        ≤ ∑ S ∈ supp X ν, ν S * (ℓ : ℝ) :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
            (by exact_mod_cast le_trans (minFrag_card_le hS) (hbd S hS)) (hsp.1.1 S)
      _ = (ℓ : ℝ) := by rw [← Finset.sum_mul, hS1, one_mul]
  | succ m ih =>
    intro hm
    have hm' : 2 * (m * v) ≤ X.card := by nlinarith
    have hrew : (m + 1) * v = m * v + v := by ring
    rw [hrew, ← unifExpect_two_step (by omega)]
    calc unifExpect X (m * v) (fun U => unifExpect (X \ U) v (fun V =>
            ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S (U ∪ V)).card : ℝ)))
        ≤ unifExpect X (m * v) (fun U =>
            (2 : ℝ) / 3 * ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S U).card : ℝ)) := by
          unfold unifExpect
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun U hU => ?_) (Nat.cast_nonneg _)
          rcases Finset.mem_powersetCard.1 hU with ⟨hUX, hUc⟩
          exact rao_spread_fragment_step hsp hκ hUX (by omega) (by omega)
            (by rw [Finset.card_sdiff_of_subset hUX, hUc]; omega) hv_lb
      _ = (2 : ℝ) / 3 * unifExpect X (m * v)
            (fun U => ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S U).card : ℝ)) := by
          unfold unifExpect; rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ (2 : ℝ) / 3 * ((ℓ : ℝ) * ((2 : ℝ) / 3) ^ m) :=
          mul_le_mul_of_nonneg_left (ih hm') (by norm_num)
      _ = (ℓ : ℝ) * ((2 : ℝ) / 3) ^ (m + 1) := by rw [pow_succ]; ring

/-- **Spread Lemma with Optimal `log(ℓ / δ)` Tail (`mnsz_spread_lemma`):**
There is an explicit universal constant `C = 2 ^ 38` such that for any `κ`-spread probability
distribution `ν` on `ℓ`-bounded subsets of `X` (`κ > 0`, `ℓ ≥ 2`), any `δ ∈ (0, 1]`, and any
`p ∈ [0, 1]` with `p ≥ C * κ * log(ℓ / δ)`, the `p`-biased random subset `W ~ μ_p` contains a
member of `supp ν` with probability at least `1 - δ`.

*(Note: proved cleanly via `rao_uniform_spread_lemma` + elementary Chernoff tail to achieve the
optimal `log(ℓ / δ)` dependence; the exact Bayesian-planting / truncated second-moment proof of
MNSZ 2022 Theorem 2.1 and Theorem 1.2 is formalized above in `mnsz_planted_coupling` and
`mnsz_spread_lemma_const`.)* -/
theorem mnsz_spread_lemma {X : Finset α} {ν : Finset α → ℝ} {κ p δ : ℝ} {ℓ : ℕ}
    (hsp : IsSpread X ν κ) (hbd : ∀ S ∈ supp X ν, S.card ≤ ℓ)
    (hκ : 0 < κ) (hℓ : 2 ≤ ℓ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp1 : p ≤ 1) (hp : (2 : ℝ) ^ 38 * κ * Real.log ((ℓ : ℝ) / δ) ≤ p) :
    1 - δ ≤ prodProb X p (upSet X (supp X ν)) := by
  -- Trivial case: ∅ ∈ supp ν
  by_cases h0 : ∅ ∈ supp X ν
  · have hall : upSet X (supp X ν) = X.powerset := by
      ext T; simp only [mem_upSet, Finset.mem_powerset]
      exact ⟨fun h => h.1, fun hT => ⟨hT, ∅, h0, empty_subset T⟩⟩
    rw [hall, prodProb_powerset]; linarith
  -- Otherwise every S ∈ supp ν is nonempty, so 1 ≤ |X| * κ!
  have hnκ_ge1 : 1 ≤ (X.card : ℝ) * κ := by
    have hS1 : ∑ S ∈ supp X ν, ν S = 1 := by
      have := sum_supp_eq_sum_powerset hsp.1 (fun _ => (1 : ℝ))
      simpa [hsp.1.2.2] using this
    calc (1 : ℝ) = ∑ S ∈ supp X ν, ν S := hS1.symm
      _ ≤ ∑ S ∈ supp X ν, ∑ x ∈ X, if x ∈ S then ν S else 0 := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.2 (fun he => h0 (he ▸ hS))
          have hxX : x ∈ X := (mem_supp_iff.1 hS).1 hxS
          have hs := Finset.single_le_sum (f := fun y => if y ∈ S then ν S else 0)
            (fun y _ => by split_ifs; exact hsp.1.1 S; exact le_rfl) hxX
          simpa [hxS] using hs
      _ = ∑ x ∈ X, ∑ S ∈ supp X ν, if x ∈ S then ν S else 0 := Finset.sum_comm
      _ ≤ ∑ x ∈ X, ∑ S ∈ X.powerset.filter ({x} ⊆ ·), ν S := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hsp.1.1 _)
          intro S hS; rcases Finset.mem_filter.1 hS with ⟨hSs, hxS⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (mem_supp_iff.1 hSs).1,
            Finset.singleton_subset_iff.2 hxS⟩
      _ ≤ ∑ _x ∈ X, κ :=
          Finset.sum_le_sum fun x hx => by
            simpa using hsp.2 {x} (Finset.singleton_subset_iff.2 hx)
      _ = (X.card : ℝ) * κ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hℓδ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hlog_lb : (1 : ℝ) / 2 < Real.log ((ℓ : ℝ) / δ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hℓδ_ge2)
  have hlog_pos : 0 < Real.log ((ℓ : ℝ) / δ) := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  set v : ℕ := Nat.ceil ((2 : ℝ) ^ 31 * κ * (X.card : ℝ))
  set m : ℕ := Nat.ceil (Real.log (2 * (ℓ : ℝ) / δ) / Real.log ((3 : ℝ) / 2))
  have hv_lb : (2 : ℝ) ^ 31 * κ * (X.card : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
  have hv_ub : (v : ℝ) ≤ (2 : ℝ) ^ 32 * κ * (X.card : ℝ) := by
    have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 31 * κ * (X.card : ℝ))).le
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 31 * κ * (X.card : ℝ) := by nlinarith
    linarith
  have hm_ub : (m : ℝ) ≤ 8 * Real.log ((ℓ : ℝ) / δ) := by
    have hlog32 := half_lt_log_three_halves_mul_three
    have hnum : Real.log (2 * (ℓ : ℝ) / δ) ≤ 2 * Real.log ((ℓ : ℝ) / δ) := by
      rw [show 2 * (ℓ : ℝ) / δ = 2 * ((ℓ : ℝ) / δ) by ring,
        Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) hℓδ_ge2]
    have hdiv : Real.log (2 * (ℓ : ℝ) / δ) / Real.log ((3 : ℝ) / 2) ≤ 6 * Real.log ((ℓ : ℝ) / δ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2ℓδ_ge1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / δ := by
      have : 2 * (ℓ : ℝ) / δ = 2 * ((ℓ : ℝ) / δ) := by ring
      linarith
    have hlog32_pos : (0 : ℝ) < Real.log ((3 : ℝ) / 2) := by linarith
    have hc := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h2ℓδ_ge1) hlog32_pos.le)).le
    linarith
  have hmv_le_half : ((m * v : ℕ) : ℝ) ≤ p * (X.card : ℝ) / 2 := by
    calc ((m * v : ℕ) : ℝ) = (m : ℝ) * (v : ℝ) := by push_cast; rfl
      _ ≤ (8 * Real.log ((ℓ : ℝ) / δ)) * ((2 : ℝ) ^ 32 * κ * (X.card : ℝ)) :=
          mul_le_mul hm_ub hv_ub (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ 35 * κ * Real.log ((ℓ : ℝ) / δ) * (X.card : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 37 * κ * Real.log ((ℓ : ℝ) / δ) * (X.card : ℝ) := by nlinarith
      _ ≤ p * (X.card : ℝ) / 2 := by nlinarith
  have h2mv_le : 2 * (m * v) ≤ X.card := by
    have : ((2 * (m * v) : ℕ) : ℝ) ≤ (X.card : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ X.card by positivity]
    exact_mod_cast this
  have hmv_le_card : m * v ≤ X.card := by omega
  -- Uniform bound from rao_uniform_spread_lemma
  have hrao := rao_uniform_spread_lemma hsp hbd hκ hv_lb m h2mv_le
  have hpow_le : (ℓ : ℝ) * ((2 : ℝ) / 3) ^ m ≤ δ / 2 := by
    have hlog32_pos : 0 < Real.log ((3 : ℝ) / 2) := by linarith [half_lt_log_three_halves_mul_three]
    have h1 : Real.log (2 * (ℓ : ℝ) / δ) ≤ (m : ℝ) * Real.log ((3 : ℝ) / 2) :=
      (div_le_iff₀ hlog32_pos).1 (Nat.le_ceil _)
    have hexp : 2 * (ℓ : ℝ) / δ ≤ ((3 : ℝ) / 2) ^ m := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ) / δ),
        ← Real.exp_log (by positivity : (0 : ℝ) < ((3 : ℝ) / 2) ^ m), Real.log_pow]
      exact Real.exp_le_exp.2 h1
    have hinv : ((2 : ℝ) / 3) ^ m ≤ δ / (2 * (ℓ : ℝ)) := by
      have : ((2 : ℝ) / 3) ^ m = (((3 : ℝ) / 2) ^ m)⁻¹ := by
        rw [← inv_pow]; congr 1; norm_num
      rw [this]
      calc (((3 : ℝ) / 2) ^ m)⁻¹ ≤ (2 * (ℓ : ℝ) / δ)⁻¹ := inv_anti₀ (by positivity) hexp
        _ = δ / (2 * (ℓ : ℝ)) := by rw [inv_div]
    calc (ℓ : ℝ) * ((2 : ℝ) / 3) ^ m
        ≤ (ℓ : ℝ) * (δ / (2 * (ℓ : ℝ))) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ = δ / 2 := by field_simp [(show (0 : ℝ) < ℓ by exact_mod_cast (show 0 < ℓ by omega)).ne']
  have hunif_ge : 1 - δ / 2 ≤ unifProb X (m * v) (upSet X (supp X ν)) := by
    have hcpos : (0 : ℝ) < Nat.choose X.card (m * v) := by exact_mod_cast Nat.choose_pos hmv_le_card
    have hcomp : 1 - unifProb X (m * v) (upSet X (supp X ν)) ≤
        unifExpect X (m * v) (fun W => ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S W).card : ℝ)) := by
      have h1 : 1 - unifProb X (m * v) (upSet X (supp X ν)) =
          ((X.powersetCard (m * v) \ upSet X (supp X ν)).card : ℝ) / (Nat.choose X.card (m * v) : ℝ) := by
        unfold unifProb
        have hcard : (X.powersetCard (m * v) \ upSet X (supp X ν)).card +
            (X.powersetCard (m * v) ∩ upSet X (supp X ν)).card = (X.powersetCard (m * v)).card := by
          have hdisj : Disjoint (X.powersetCard (m * v) \ upSet X (supp X ν))
              (X.powersetCard (m * v) ∩ upSet X (supp X ν)) :=
            Finset.disjoint_left.2 fun _ h1 h2 =>
              (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
          rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
        have hcard' : ((X.powersetCard (m * v) \ upSet X (supp X ν)).card : ℝ) +
            ((X.powersetCard (m * v) ∩ upSet X (supp X ν)).card : ℝ) = (Nat.choose X.card (m * v) : ℝ) := by
          rw [← Nat.cast_add, hcard, Finset.card_powersetCard]
        field_simp [hcpos.ne']; linarith
      rw [h1, unifExpect]
      refine div_le_div_of_nonneg_right ?_ hcpos.le
      have hS1 : ∑ S ∈ supp X ν, ν S = 1 := by
        have := sum_supp_eq_sum_powerset hsp.1 (fun _ => (1 : ℝ))
        simpa [hsp.1.2.2] using this
      calc ((X.powersetCard (m * v) \ upSet X (supp X ν)).card : ℝ)
          = ∑ _W ∈ X.powersetCard (m * v) \ upSet X (supp X ν), (1 : ℝ) := by simp
        _ ≤ ∑ W ∈ X.powersetCard (m * v) \ upSet X (supp X ν),
              ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S W).card : ℝ) := by
            refine Finset.sum_le_sum fun W hW => ?_
            rcases Finset.mem_sdiff.1 hW with ⟨hWm, hWnot⟩
            have hWX := (Finset.mem_powersetCard.1 hWm).1
            calc (1 : ℝ) = ∑ S ∈ supp X ν, ν S := hS1.symm
              _ ≤ ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S W).card : ℝ) := by
                  refine Finset.sum_le_sum fun S hS => ?_
                  have hne : minFrag (supp X ν) S W ≠ ∅ := by
                    intro he
                    obtain ⟨S', hS's, hS'W⟩ := (minFrag_eq_empty_iff hS).1 he
                    exact hWnot (mem_upSet.2 ⟨hWX, S', hS's, hS'W⟩)
                  have h1_le : (1 : ℝ) ≤ (minFrag (supp X ν) S W).card := by
                    exact_mod_cast Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hne)
                  nlinarith [hsp.1.1 S]
        _ ≤ ∑ W ∈ X.powersetCard (m * v),
              ∑ S ∈ supp X ν, ν S * ((minFrag (supp X ν) S W).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
              Finset.sum_nonneg fun S _ => mul_nonneg (hsp.1.1 S) (Nat.cast_nonneg _)
    linarith [hcomp, hrao, hpow_le]
  -- Chernoff tail bound: P(|X_p| < m * v) ≤ exp(-p * |X| / 8) ≤ δ / 2
  have hcher := prodProb_card_le_half_mean_le_chernoff (X := X) hp0 hp1
  have hexp_le : Real.exp (-p * (X.card : ℝ) / 8) ≤ δ / 2 := by
    rw [show δ / 2 = Real.exp (Real.log (δ / 2)) from (Real.exp_log (by positivity)).symm]
    refine Real.exp_le_exp.2 ?_
    have hlog_neg : Real.log (2 / δ) ≤ Real.log ((ℓ : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hℓ) hδ0.le)
    have hlog_eq : -Real.log (δ / 2) = Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
    have hpn : Real.log ((ℓ : ℝ) / δ) ≤ p * (X.card : ℝ) / 8 := by
      have : (2 : ℝ) ^ 38 * ((X.card : ℝ) * κ) * Real.log ((ℓ : ℝ) / δ) ≤ p * (X.card : ℝ) := by
        nlinarith
      nlinarith
    linarith
  have htail_ge : 1 - δ / 2 ≤ prodProb X p (X.powerset.filter fun A => m * v ≤ A.card) := by
    have hsub : X.powerset \ (X.powerset.filter fun A => m * v ≤ A.card) ⊆
        X.powerset.filter fun A => (A.card : ℝ) ≤ p * (X.card : ℝ) / 2 := by
      intro A hA
      rcases Finset.mem_sdiff.1 hA with ⟨hAX, hnotm⟩
      refine Finset.mem_filter.2 ⟨hAX, ?_⟩
      have hlt : A.card < m * v := by
        by_contra hge; push Not at hge; exact hnotm (Finset.mem_filter.2 ⟨hAX, hge⟩)
      exact le_trans (by exact_mod_cast hlt.le) hmv_le_half
    have hbad := le_trans (prodProb_mono_set hp0 hp1 hsub) (le_trans hcher hexp_le)
    have hsdiff := prodProb_sdiff_eq_one_sub (X := X) (p := p)
      (F := X.powerset.filter fun A => m * v ≤ A.card)
      (fun A hA => Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)
    linarith
  have hcond := prodProb_ge_unifProb_mul_tail (upSet_isUpSet X (supp X ν)) hp0 hp1 hmv_le_card
  nlinarith

end RaoSpread

/-! ### Section 6: Bell–Chueluecha–Warnke (2021) Improved Sunflower Lemma -/

section Sunflower

variable {α : Type*}

/-- A family `F` contains a `p`-sunflower if there is a `p`-element subfamily `P ⊆ F` and a core
`C` such that every two distinct sets in `P` intersect in `C`. -/
def IsSunflower (F : Finset (Finset α)) (p : ℕ) : Prop :=
  ∃ (P : Finset (Finset α)) (C : Finset α),
    P ⊆ F ∧ P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = C

/-- A `k`-uniform family `F` is `r`-spread (BCW / ALWZ convention) if every nonempty set `T` is
contained in at most `r ^ (k - |T|)` members of `F`. -/
def IsRSpreadFamily (F : Finset (Finset α)) (r : ℝ) (k : ℕ) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
  ∀ T : Finset α, T.Nonempty → ((F.filter (fun A => T ⊆ A)).card : ℝ) ≤ r ^ (k - T.card)

/-- Marginal distribution of each color class in a uniform random `m`-coloring of `X` equals
the product measure `μ_{1/m}`! -/
lemma coloring_marginal_eq_prodProb {X : Finset α} {F : Finset (Finset α)}
    (hFX : ∀ A ∈ F, A ⊆ X) {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
        (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ F)).card : ℝ) /
      ((m : ℝ) ^ X.card) = prodProb X (1 / (m : ℝ)) F := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfiber : ∀ A ∈ F,
      ((Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
          (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ = A)).card : ℝ) /
        ((m : ℝ) ^ X.card) = prodWeight X (1 / (m : ℝ)) A := by
    intro A hAF
    have hAX : A ⊆ X := hFX A hAF
    have hcard : (Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
        (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ = A)).card =
        (m - 1) ^ (X.card - A.card) := by
      let rest := {x : {x : α // x ∈ X} // x.1 ∉ A}
      let other := {j : Fin m // j ≠ i}
      have hcard_rest : Fintype.card rest = X.card - A.card := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun x : {x : α // x ∈ X} => x.1 ∉ A).map
            ⟨Subtype.val, Subtype.val_injective⟩ = X \ A := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨y, hy⟩, hny, hyx⟩ => hyx ▸ ⟨hy, hny⟩,
            fun ⟨hxX, hxA⟩ => ⟨⟨x, hxX⟩, hxA, rfl⟩⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, heq, Finset.card_sdiff_of_subset hAX]
      have hcard_other : Fintype.card other = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have heq_card : (Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
          (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ = A)).card =
          Fintype.card (rest → other) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun f r => ⟨f.1 r.1, fun hi => by
              have hmem : r.1.1 ∈ A := by
                have heq := (Finset.mem_filter.1 f.2).2
                exact (Finset.ext_iff.1 heq r.1.1).1
                  (Finset.mem_map.2 ⟨r.1, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hi⟩, rfl⟩)
              exact r.2 hmem⟩
            invFun := fun g => ⟨fun x => if h : x.1 ∈ A then i else (g ⟨x, h⟩).1, by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
                by_contra hyA; simp only [hyA, ↓reduceDIte] at hfy
                exact (g ⟨⟨y, hy⟩, hyA⟩).2 hfy
              · intro hxA; exact ⟨⟨x, hAX hxA⟩, by simp [hxA], rfl⟩⟩
            left_inv := fun f => by
              ext x; dsimp only
              split_ifs with hx
              · have hmem : x.1 ∈ (X.attach.filter (fun y => f.1 y = i)).map
                    ⟨Subtype.val, Subtype.val_injective⟩ := (Finset.mem_filter.1 f.2).2.symm ▸ hx
                rcases Finset.mem_map.1 hmem with ⟨y, hy, hyx⟩
                have : y = x := Subtype.ext hyx
                subst this; exact congr_arg Fin.val (Finset.mem_filter.1 hy).2.symm
              · rfl
            right_inv := fun g => by
              ext r; dsimp only; simp [r.2] }
      rw [heq_card, Fintype.card_fun, hcard_other, hcard_rest]
    rw [hcard]; unfold prodWeight
    have hle : A.card ≤ X.card := Finset.card_le_card hAX
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]; norm_num
    rw [Nat.cast_pow, hm1,
      show (1 : ℝ) - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by field_simp [hm_pos.ne'],
      div_pow, div_pow, one_pow]
    have hsplit : (m : ℝ) ^ X.card = (m : ℝ) ^ A.card * (m : ℝ) ^ (X.card - A.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit]
    field_simp [(pow_pos hm_pos A.card).ne', (pow_pos hm_pos (X.card - A.card)).ne']
  have hpart : Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
        (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ F) =
      F.biUnion (fun A => Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
        (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ = A)) := by
    ext f; simp
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset α)) (fun A =>
      Finset.univ.filter (fun f : {x : α // x ∈ X} → Fin m =>
        (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩ = A)) := by
    intro A₁ _ A₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl hfiber

/-- **Bell–Chueluecha–Warnke (2021) Lemma 2:**
With `C = 2 ^ 24`, for all `p, k ≥ 2`, if a `k`-uniform family `F` satisfies `|F| ≥ r ^ k`
with `r = C * p * log (k + 1)` and is `r`-spread, then `F` contains `p` pairwise disjoint sets. -/
theorem bcw_spread_disjoint_sets {F : Finset (Finset α)} {p k : ℕ}
    (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hsp : IsRSpreadFamily F ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) k)
    (hcard : ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) ^ k ≤ (F.card : ℝ)) :
    ∃ P : Finset (Finset α), P ⊆ F ∧ P.card = p ∧
      ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
  set r : ℝ := (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)
  have hlog_lb : (1 : ℝ) / 2 < Real.log ((k : ℝ) + 1) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]))
  have hr_pos : 0 < r := by positivity
  have hr_ge1 : 1 ≤ r := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [show (1 : ℝ) < (2 : ℝ) ^ 24 by norm_num]
  have hFne : F.Nonempty := by
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (pow_pos hr_pos k) hcard
    exact Finset.card_pos.1 (by exact_mod_cast this)
  let X : Finset α := F.biUnion id
  have hFX : ∀ A ∈ F, A ⊆ X := fun A hA => Finset.subset_biUnion_of_mem id hA
  let ν : Finset α → ℝ := fun A => if A ∈ F then (F.card : ℝ)⁻¹ else 0
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  have hν_sp : IsSpread X ν (1 / r) := by
    refine ⟨⟨fun A => by unfold ν; split_ifs <;> positivity,
      fun A hAX => by unfold ν; split_ifs with h; exact absurd (hFX A h) hAX; rfl, ?_⟩, ?_⟩
    · have hsub : F ⊆ X.powerset := fun A hA => Finset.mem_powerset.2 (hFX A hA)
      rw [(Finset.sum_subset hsub fun A _ hAF => by simp [ν, hAF]).symm]
      have : ∑ A ∈ F, ν A = (F.card : ℝ) * (F.card : ℝ)⁻¹ := by
        simp [ν, Finset.sum_const, nsmul_eq_mul]
      rw [this, mul_inv_cancel₀ hFpos.ne']
    · intro S hSX
      by_cases hSe : S = ∅
      · subst hSe
        have hsub : F ⊆ X.powerset := fun A hA => Finset.mem_powerset.2 (hFX A hA)
        simp only [Finset.empty_subset, Finset.card_empty, pow_zero]
        rw [Finset.filter_true, (Finset.sum_subset hsub fun A _ hAF => by simp [ν, hAF]).symm]
        simp [ν, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hFpos.ne']
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hSe
        by_cases hSk : S.card ≤ k
        · have hsum_eq : ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A =
              ((F.filter (S ⊆ ·)).card : ℝ) / (F.card : ℝ) := by
            have heq : ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A =
                ∑ A ∈ F.filter (S ⊆ ·), (F.card : ℝ)⁻¹ := by
              have hsub : F.filter (S ⊆ ·) ⊆ X.powerset.filter (S ⊆ ·) := fun A hA =>
                Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hFX A (Finset.mem_filter.1 hA).1),
                  (Finset.mem_filter.1 hA).2⟩
              rw [(Finset.sum_subset hsub fun A hA hnot => by
                have : A ∉ F := fun h => hnot (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hA).2⟩)
                simp [ν, this]).symm]
              exact Finset.sum_congr rfl fun A hA => by simp [ν, (Finset.mem_filter.1 hA).1]
            rw [heq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          rw [hsum_eq]
          calc ((F.filter (S ⊆ ·)).card : ℝ) / (F.card : ℝ)
              ≤ r ^ (k - S.card) / r ^ k :=
                div_le_div₀ (pow_nonneg hr_pos.le _) (hsp.2 S hSne) (pow_pos hr_pos k) hcard
            _ = (1 / r) ^ S.card := by
                have hsplit : r ^ k = r ^ (k - S.card) * r ^ S.card := by
                  rw [← pow_add, Nat.sub_add_cancel hSk]
                rw [hsplit, one_div, inv_pow]
                field_simp [(pow_pos hr_pos (k - S.card)).ne', (pow_pos hr_pos S.card).ne']
        · have hemp : F.filter (S ⊆ ·) = ∅ := by
            ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hAF, hSA⟩
            exact hSk (hsp.1 A hAF ▸ Finset.card_le_card hSA)
          have h0 : ∑ A ∈ X.powerset.filter (S ⊆ ·), ν A = 0 :=
            Finset.sum_eq_zero fun A hA => by
              have hnotF : A ∉ F := fun h => by
                have : A ∈ F.filter (S ⊆ ·) := Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hA).2⟩
                simp [hemp] at this
              simp [ν, hnotF]
          rw [h0]; positivity
  have hsupp_eq : supp X ν = F := by
    ext A; simp only [mem_supp_iff, ν]
    constructor
    · rintro ⟨_, hpos⟩; by_contra hAF; simp [hAF] at hpos
    · intro hAF; exact ⟨hFX A hAF, by simp [hAF, hFpos]⟩
  have hbd : ∀ A ∈ supp X ν, A.card ≤ k := fun A hA => le_of_eq (hsp.1 A (hsupp_eq ▸ hA))
  have hmnsz : (9 : ℝ) / 10 ≤ prodProb X (1 / (2 * (p : ℝ))) (upSet X F) := by
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by linarith)
    have hcalc : (2 : ℝ) ^ 23 * (1 / r) * Real.log (k : ℝ) ≤ 1 / (2 * (p : ℝ)) := by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ hr_pos (by positivity)]
      simp only [r]; nlinarith
    have h := mnsz_spread_lemma_const (p := 1 / (2 * (p : ℝ))) hν_sp hbd (by positivity) hk
      (div_le_one_of_le₀ (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]) (by positivity))
      hcalc
    rwa [hsupp_eq] at h
  -- Random (2p)-coloring: E[#{i : Fin (2p) | color class i ∈ upSet X F}] ≥ (2p) * (9/10) > p
  let m : ℕ := 2 * p
  let cls : ({x : α // x ∈ X} → Fin m) → Fin m → Finset α :=
    fun f i => (X.attach.filter (fun x => f x = i)).map ⟨Subtype.val, Subtype.val_injective⟩
  have htot : (p : ℝ) <
      (∑ f : {x : α // x ∈ X} → Fin m,
        ((Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card : ℝ)) /
      ((m : ℝ) ^ X.card) := by
    have hswap : ∑ f : {x : α // x ∈ X} → Fin m,
          ((Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter fun f : {x : α // x ∈ X} → Fin m =>
          cls f i ∈ upSet X F).card : ℝ) := by
      have : ∀ f, ((Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card : ℝ) =
          ∑ i : Fin m, if cls f i ∈ upSet X F then (1 : ℝ) else 0 := fun f => by simp
      simp_rw [this]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [hswap, Finset.sum_div]
    calc (p : ℝ) < (m : ℝ) * ((9 : ℝ) / 10) := by
          push_cast [m]; linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
      _ = ∑ _i : Fin m, (9 : ℝ) / 10 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, prodProb X (1 / (m : ℝ)) (upSet X F) :=
          Finset.sum_le_sum fun _ _ => by simpa [m] using hmnsz
      _ = ∑ i : Fin m, ((Finset.univ.filter fun f : {x : α // x ∈ X} → Fin m =>
            cls f i ∈ upSet X F).card : ℝ) / ((m : ℝ) ^ X.card) :=
          Finset.sum_congr rfl fun i _ =>
            (coloring_marginal_eq_prodProb (fun A hA => (mem_upSet.1 hA).1) (by omega) i).symm
  -- Extract a coloring f with at least p good color classes
  have hex : ∃ f : {x : α // x ∈ X} → Fin m,
      p ≤ (Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card := by
    by_contra hall; push Not at hall
    have hle : ∑ f : {x : α // x ∈ X} → Fin m,
          ((Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card : ℝ) ≤
        (Fintype.card ({x : α // x ∈ X} → Fin m) : ℝ) * (p : ℝ) := by
      calc _ ≤ ∑ _f : {x : α // x ∈ X} → Fin m, (p : ℝ) :=
            Finset.sum_le_sum fun f _ => by exact_mod_cast (hall f).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_fn : (Fintype.card ({x : α // x ∈ X} → Fin m) : ℝ) = (m : ℝ) ^ X.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; rfl
    rw [hcard_fn] at hle
    have hdiv_le : (∑ f : {x : α // x ∈ X} → Fin m,
        ((Finset.univ.filter fun i : Fin m => cls f i ∈ upSet X F).card : ℝ)) / ((m : ℝ) ^ X.card) ≤ (p : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ X.card)]; linarith
    linarith
  obtain ⟨f, hf⟩ := hex
  obtain ⟨I, hIsub, hIc⟩ := Finset.exists_subset_card_eq hf
  let pick : Fin m → Finset α := fun i =>
    if h : ∃ A ∈ F, A ⊆ cls f i then h.choose else ∅
  have hpick_spec : ∀ i ∈ I, pick i ∈ F ∧ pick i ⊆ cls f i := by
    intro i hi
    have hmem : cls f i ∈ upSet X F := (Finset.mem_filter.1 (hIsub hi)).2
    have hex' : ∃ A ∈ F, A ⊆ cls f i := (mem_upSet.1 hmem).2
    simp only [pick, hex', ↓reduceDIte]; exact hex'.choose_spec
  have hdisj_cls : ∀ i j : Fin m, i ≠ j → Disjoint (cls f i) (cls f j) := by
    intro i j hne; rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.1 h1 with ⟨⟨y₁, hy₁⟩, hf₁, rfl⟩
    rcases Finset.mem_map.1 h2 with ⟨⟨y₂, hy₂⟩, hf₂, hy⟩
    have hval : y₁ = y₂ := hy.symm
    subst hval
    exact hne ((Finset.mem_filter.1 hf₁).2.symm.trans (Finset.mem_filter.1 hf₂).2)
  have hinj : Set.InjOn pick (I : Set (Fin m)) := by
    intro i hi j hj hEq
    by_contra hne
    have hpi := hpick_spec i hi
    have hpj := hpick_spec j hj
    have hd : Disjoint (pick i) (pick j) :=
      (hdisj_cls i j hne).mono hpi.2 hpj.2
    rw [hEq, disjoint_self] at hd
    have hc := hsp.1 (pick j) hpj.1
    have hc0 : (pick j).card = 0 := by rw [hd]; rfl
    omega
  refine ⟨I.image pick, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.1 hA with ⟨i, hi, rfl⟩
    exact (hpick_spec i hi).1
  · rw [Finset.card_image_of_injOn hinj, hIc]
  · intro A hA B hB hne
    rcases Finset.mem_image.1 hA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.1 hB with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact (hdisj_cls i j hij).mono (hpick_spec i hi).2 (hpick_spec j hj).2

/-- **Bell–Chueluecha–Warnke (2021) Improved Sunflower Lemma (Theorem 1):**
With explicit universal constant `C = 2 ^ 24`, for ALL `p k : ℕ`, every `k`-uniform family `F`
with `|F| > (C * p * log (k + 1)) ^ k` contains a `p`-sunflower. -/
theorem improved_sunflower_lemma {F : Finset (Finset α)} {p k : ℕ}
    (hunif : ∀ A ∈ F, A.card = k)
    (hsize : ((2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) ^ k < (F.card : ℝ)) :
    IsSunflower F p := by
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨∅, ∅, empty_subset F, rfl, by simp⟩
  by_cases hp1 : p = 1
  · subst hp1
    have hFpos : 0 < F.card := by
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hnn : 0 ≤ ((2 : ℝ) ^ 24 * (1 : ℝ) * Real.log ((k : ℝ) + 1)) ^ k :=
        pow_nonneg (mul_nonneg (by positivity) hlog_nn) k
      have hsize' : ((2 : ℝ) ^ 24 * (1 : ℝ) * Real.log ((k : ℝ) + 1)) ^ k < (F.card : ℝ) := by
        simpa using hsize
      exact_mod_cast lt_of_le_of_lt hnn hsize'
    obtain ⟨A, hA⟩ := Finset.card_pos.1 hFpos
    exact ⟨{A}, ∅, Finset.singleton_subset_iff.2 hA, rfl, by simp⟩
  have hp2 : 2 ≤ p := by omega
  -- Strong induction on k using r(k) = if k ≤ 1 then p else 2^24 * p * log(k + 1)
  have hmain : ∀ k : ℕ, ∀ F : Finset (Finset α),
      (∀ A ∈ F, A.card = k) →
      (if k ≤ 1 then (p : ℝ) else (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)) ^ k < (F.card : ℝ) →
      IsSunflower F p := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F hunif hsize
      by_cases hk0 : k = 0
      · subst hk0
        have hF1 : F.card ≤ 1 := by
          calc F.card ≤ ({∅} : Finset (Finset α)).card :=
                Finset.card_le_card fun A hA =>
                  Finset.mem_singleton.2 (Finset.card_eq_zero.1 (hunif A hA))
            _ = 1 := rfl
        have : (1 : ℝ) < (F.card : ℝ) := by simpa using hsize
        linarith [show (F.card : ℝ) ≤ 1 by exact_mod_cast hF1]
      by_cases hk1 : k = 1
      · subst hk1
        have hp_lt : p < F.card := by
          have : (p : ℝ) < (F.card : ℝ) := by simpa using hsize
          exact_mod_cast this
        obtain ⟨P, hPF, hPc⟩ := Finset.exists_subset_card_eq hp_lt.le
        refine ⟨P, ∅, hPF, hPc, fun A hA B hB hne => ?_⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (hunif A (hPF hA))
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (hunif B (hPF hB))
        have hab : a ≠ b := fun h => hne (by rw [h])
        exact Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hab)
      have hk2 : 2 ≤ k := by omega
      set r : ℝ := (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1)
      have hr_eq : (if k ≤ 1 then (p : ℝ) else r) = r := by simp [show ¬ k ≤ 1 by omega]
      rw [hr_eq] at hsize
      by_cases hsp : IsRSpreadFamily F r k
      · obtain ⟨P, hPF, hPc, hdisj⟩ := bcw_spread_disjoint_sets hp2 hk2 hsp hsize.le
        exact ⟨P, ∅, hPF, hPc, fun A hA B hB hne =>
          Finset.disjoint_iff_inter_eq_empty.1 (hdisj A hA B hB hne)⟩
      · unfold IsRSpreadFamily at hsp
        push Not at hsp
        obtain ⟨T, hTne, hTgt⟩ := hsp hunif
        have hTpos : 1 ≤ T.card := Finset.one_le_card.2 hTne
        have hlog_lb : (1 : ℝ) / 2 < Real.log ((k : ℝ) + 1) :=
          lt_of_lt_of_le half_lt_log_two
            (Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]))
        have hr_ge_p : (p : ℝ) ≤ r := by
          simp only [r]; nlinarith [show (2 : ℝ) ≤ p by exact_mod_cast hp2,
            show (1 : ℝ) < (2 : ℝ) ^ 24 by norm_num]
        have hr_ge1 : 1 ≤ r := le_trans (by exact_mod_cast (show 1 ≤ p by omega)) hr_ge_p
        have hfilt_ne : (F.filter (T ⊆ ·)).Nonempty := by
          have : (0 : ℝ) < (F.filter (T ⊆ ·)).card :=
            lt_of_lt_of_le (pow_pos (by linarith) _) hTgt.le
          exact Finset.card_pos.1 (by exact_mod_cast this)
        have hT_le_k : T.card ≤ k := by
          obtain ⟨A, hA⟩ := hfilt_ne
          exact hunif A (Finset.mem_filter.1 hA).1 ▸ Finset.card_le_card (Finset.mem_filter.1 hA).2
        have hT_lt_k : T.card < k := by
          by_contra heq; push Not at heq
          have hTk : T.card = k := le_antisymm hT_le_k heq
          have hsub1 : F.filter (T ⊆ ·) ⊆ {T} := fun A hA => by
            rcases Finset.mem_filter.1 hA with ⟨hAF, hTA⟩
            exact Finset.mem_singleton.2
              (Finset.eq_of_subset_of_card_le hTA (by rw [hunif A hAF, hTk])).symm
          have hc1 : ((F.filter (T ⊆ ·)).card : ℝ) ≤ 1 := by
            exact_mod_cast le_trans (Finset.card_le_card hsub1) (by simp)
          rw [hTk, Nat.sub_self, pow_zero] at hTgt
          linarith
        set k' : ℕ := k - T.card
        have hk'_lt : k' < k := by omega
        let FT : Finset (Finset α) := (F.filter (T ⊆ ·)).image (fun A => A \ T)
        have hFT_unif : ∀ B ∈ FT, B.card = k' := by
          intro B hB
          rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
          rcases Finset.mem_filter.1 hA with ⟨hAF, hTA⟩
          rw [Finset.card_sdiff_of_subset hTA, hunif A hAF]
        have hinj : Set.InjOn (fun A : Finset α => A \ T) (F.filter (T ⊆ ·) : Set (Finset α)) := by
          intro A₁ h₁ A₂ h₂ hEq
          have h1 := (Finset.mem_filter.1 h₁).2
          have h2 := (Finset.mem_filter.1 h₂).2
          have := congr_arg (fun s => s ∪ T) hEq
          simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
        have hFT_card : FT.card = (F.filter (T ⊆ ·)).card := Finset.card_image_of_injOn hinj
        have hr_mono : (if k' ≤ 1 then (p : ℝ) else (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k' : ℝ) + 1)) ≤ r := by
          split_ifs
          · exact hr_ge_p
          · simp only [r]
            refine mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by exact_mod_cast (show k' + 1 ≤ k + 1 by omega)))
              (by positivity)
        have hFT_size :
            (if k' ≤ 1 then (p : ℝ) else (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k' : ℝ) + 1)) ^ k' <
              (FT.card : ℝ) := by
          rw [hFT_card]
          exact lt_of_le_of_lt
            (pow_le_pow_left₀ (by
              split_ifs
              · positivity
              · exact mul_nonneg (by positivity)
                  (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k']))) hr_mono k') hTgt
        obtain ⟨P', C', hP'sub, hP'c, hP'int⟩ := ih k' hk'_lt FT hFT_unif hFT_size
        have hdisj_T : ∀ B ∈ P', Disjoint B T := by
          intro B hB
          rcases Finset.mem_image.1 (hP'sub hB) with ⟨A, _, rfl⟩
          exact Finset.sdiff_disjoint
        have hinj_u : Set.InjOn (fun B : Finset α => B ∪ T) (P' : Set (Finset α)) := by
          intro B₁ h₁ B₂ h₂ hEq
          have := congr_arg (fun s => s \ T) hEq
          simpa [Finset.union_sdiff_cancel_right (hdisj_T B₁ h₁),
            Finset.union_sdiff_cancel_right (hdisj_T B₂ h₂)] using this
        refine ⟨P'.image (fun B => B ∪ T), C' ∪ T, ?_, ?_, ?_⟩
        · intro A hA
          rcases Finset.mem_image.1 hA with ⟨B, hB, rfl⟩
          rcases Finset.mem_image.1 (hP'sub hB) with ⟨A', hA', rfl⟩
          rcases Finset.mem_filter.1 hA' with ⟨hA'F, hTA'⟩
          rwa [Finset.sdiff_union_of_subset hTA']
        · rw [Finset.card_image_of_injOn hinj_u, hP'c]
        · intro A₁ h₁ A₂ h₂ hne
          rcases Finset.mem_image.1 h₁ with ⟨B₁, hB₁, rfl⟩
          rcases Finset.mem_image.1 h₂ with ⟨B₂, hB₂, rfl⟩
          have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
          rw [← Finset.inter_union_distrib_right, hP'int B₁ hB₁ B₂ hB₂ hBne]
  by_cases hk1 : k ≤ 1
  · have hlog_lb : (1 : ℝ) / 2 < Real.log ((k : ℝ) + 1) := by
      interval_cases k
      · exfalso
        have hF1 : F.card ≤ 1 := by
          calc F.card ≤ ({∅} : Finset (Finset α)).card :=
                Finset.card_le_card fun A hA =>
                  Finset.mem_singleton.2 (Finset.card_eq_zero.1 (hunif A hA))
            _ = 1 := rfl
        have : (1 : ℝ) < (F.card : ℝ) := by simpa using hsize
        linarith [show (F.card : ℝ) ≤ 1 by exact_mod_cast hF1]
      · norm_num; exact half_lt_log_two
    have hp_le_r : (p : ℝ) ≤ (2 : ℝ) ^ 24 * (p : ℝ) * Real.log ((k : ℝ) + 1) := by
      nlinarith [show (2 : ℝ) ≤ p by exact_mod_cast hp2, show (1 : ℝ) < (2 : ℝ) ^ 24 by norm_num]
    refine hmain k F hunif ?_
    simp only [hk1, ↓reduceIte]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_r k) hsize
  · exact hmain k F hunif (by simpa [hk1] using hsize)

end Sunflower

end DATG.Core.SpreadThresholds
