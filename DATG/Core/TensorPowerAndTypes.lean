/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.EntropicLLL
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# DATG.Core.TensorPowerAndTypes — Tensor-Power Amplification, Method of Types, Fibre Resampling & Real Cardinality

Pure, maximum-generality analytic-combinatorial and finite information-theoretic engine for
Directed Arithmetic Tensor Geometry (DATG) — zero problem-specific specializations:

1. **Tensor-Power Amplification (`Section 1`):**
   - `le_of_forall_nat_mul_le_add`: `(∀ n : ℕ, n * a ≤ n * b + c) → a ≤ b`.
   - `le_of_frequently_nat_mul_le_add_log`: sublinear logarithmic slack elimination along any
     unbounded sequence `∃ᶠ n in atTop`.
   - `le_of_forall_pow_le_pow_mul_exp`, `le_of_frequently_pow_le_pow_mul_exp`,
     `le_of_forall_pow_le_mul_pow`, and `le_of_forall_pow_le_pow_mul_exp_sqrt`: multiplicative
     tensor-power elimination of polynomial, constant, and subexponential prefactors.
   - `le_of_eventually_mul_sq_le`, `mul_log_eq_mul_log_of_pow_le_pow`, and `le_of_forall_lt_exp`.

2. **Method of Types & Permutation-Orbit Counting (`Section 2`):**
   - Letter-frequency counts `letterCount w a`, permutation invariance `letterCount_comp_perm`,
     exact permutation-orbit equivalence `exists_perm_of_letterCount_eq`, and the universal type
     count bound `card_image_le_of_comp_perm` (`≤ (n + 1) ^ |α|`).
   - Finite rearrangement classes `Rearrangement w₀` with `Fintype` instance, exact multinomial
     orbit-stabilizer identity `card_rearrangement_mul_prod_factorial`, empirical distribution
     `empiricalDist` bridged directly to `DATG.Core.EntropicLLL.shannonEntropy`, and sharp
     two-sided Method-of-Types exponential cardinality bounds
     (`card_rearrangement_le_exp_entropy` and `exp_entropy_div_le_card_rearrangement`).

3. **Uniform Fibre Resampling & Entropy Subadditivity (`Section 3`):**
   - Fibre-preserving tables `FibreTable κ` (`{f : Γ → Γ // ∀ t, κ (f t) = κ t}`), canonical
     identity table `FibreTable.diagonal`, same-fibre pairs `FibrePair κ`, exact resampling
     involution `FibreTable.lookUp` with `bijective_lookUp`, uniform fibre-resampling pushforward
     law, exact entropy identity for uniform fibre resampling, conditional pair subadditivity,
     and the fibrewise entropy decomposition bound bridged to `DATG.Core.EntropicLLL`.

4. **Real-Valued Finite Cardinality API (`Section 4`):**
   - `Set.CardLE s x := s.Finite ∧ (s.ncard : ℝ) ≤ x`, `cardLE_natCast_iff`, `CardLE.mono`,
     `CardLE.union`, `CardLE.biUnion`, `CardLE.image`, `CardLE.of_injOn`,
     `CardLE.biUnion_of_cardLE`, `CardLE.of_fibers`, and `CardLE.prod`.
-/

namespace DATG.Core.TensorPowerAndTypes

open Finset Filter
open scoped BigOperators Classical

/-! ## Section 1: Tensor-Power Amplification -/

section TensorPower

/-- Linear tensor-power elimination: if `n * a ≤ n * b + c` for all `n : ℕ`, then `a ≤ b`. -/
theorem le_of_forall_nat_mul_le_add {a b c : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) * a ≤ (n : ℝ) * b + c) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < a - b := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have hmul : c < (n : ℝ) * (a - b) := by
    have := (div_lt_iff₀ hdiff).mp hn
    linarith
  have hspec := h n
  linarith

/-- Frequent logarithmic-slack tensor-power elimination: if `n * a ≤ n * b + c * log n + d`
holds for arbitrarily large `n : ℕ`, then `a ≤ b`. -/
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, (n : ℝ) * a ≤ (n : ℝ) * b + c * Real.log (n : ℝ) + d) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < a - b := sub_pos.mpr hlt
  -- Obtain a linear envelope `c * log n ≤ ((a - b) / 2) * n + K` valid for all `n ≥ 1`.
  have hlog_env : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      c * Real.log (n : ℝ) ≤ ((a - b) / 2) * (n : ℝ) + K := by
    by_cases hc : 0 < c
    · set k : ℝ := (a - b) / (2 * c)
      have hk_pos : 0 < k := div_pos hε (by linarith)
      refine ⟨-(c * Real.log k) - c, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hkn_pos : 0 < k * (n : ℝ) := mul_pos hk_pos hn_pos
      have h1 : Real.log (k * (n : ℝ)) ≤ k * (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hkn_pos
      rw [Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hn_pos)] at h1
      have h2 : c * Real.log (n : ℝ) ≤ c * (k * (n : ℝ) - 1 - Real.log k) := by
        have hsub : Real.log (n : ℝ) ≤ k * (n : ℝ) - 1 - Real.log k := by linarith
        exact mul_le_mul_of_nonneg_left hsub (le_of_lt hc)
      have hck : c * k = (a - b) / 2 := by
        dsimp only [k]
        field_simp [ne_of_gt hc]
      have hmul_eq : c * (k * (n : ℝ) - 1 - Real.log k) =
          (c * k) * (n : ℝ) + (-(c * Real.log k) - c) := by ring
      rw [hmul_eq, hck] at h2
      exact h2
    · refine ⟨0, fun n hn => ?_⟩
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      have hcn : c * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hlog_nn
      have hlin_nn : 0 ≤ ((a - b) / 2) * (n : ℝ) := by positivity
      linarith
  obtain ⟨K, hK⟩ := hlog_env
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K + d) / ((a - b) / 2))
  set N : ℕ := max 1 N₀
  obtain ⟨n, hnN, hspec⟩ := Filter.frequently_atTop.mp h N
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hnN
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right 1 N₀) hnN
  have hhalf : 0 < (a - b) / 2 := half_pos hε
  have hgt : K + d < ((a - b) / 2) * (n : ℝ) := by
    have hlt' : (K + d) / ((a - b) / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN₀)
    have := (div_lt_iff₀ hhalf).mp hlt'
    linarith
  have hlog := hK n hn1
  linarith

/-- Frequent multiplicative tensor-power trick with polynomial / logarithmic-exponential slack:
if `0 ≤ x`, `0 ≤ y`, and `x ^ n ≤ c * y ^ n * exp (d * log n)` for arbitrarily large `n ≥ 1`,
then `x ≤ y`. -/
theorem le_of_frequently_pow_le_pow_mul_exp {x y c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∃ᶠ n : ℕ in atTop, x ^ n ≤ c * y ^ n * Real.exp (d * Real.log (n : ℝ))) :
    x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact hy
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hy0 : y = 0
  · obtain ⟨n, hn1, hspec⟩ := Filter.frequently_atTop.mp h 1
    have hpow_zero : y ^ n = 0 := by rw [hy0]; exact zero_pow (by omega)
    rw [hpow_zero, mul_zero, zero_mul] at hspec
    have hxpow : 0 < x ^ n := pow_pos hx_pos n
    linarith
  have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  -- `c` must be positive since `0 < x ^ n ≤ c * y ^ n * exp (...)` for some `n ≥ 1`.
  have hc_pos : 0 < c := by
    obtain ⟨n, _, hspec⟩ := Filter.frequently_atTop.mp h 1
    have hpos_lhs : 0 < x ^ n := pow_pos hx_pos n
    have hpos_rhs : 0 < y ^ n * Real.exp (d * Real.log (n : ℝ)) :=
      mul_pos (pow_pos hy_pos n) (Real.exp_pos _)
    by_contra hle
    have hnp : c * (y ^ n * Real.exp (d * Real.log (n : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hpos_rhs)
    linarith
  have hfreq_log : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.log x ≤ (n : ℝ) * Real.log y + d * Real.log (n : ℝ) + Real.log c := by
    rw [Filter.frequently_atTop] at h ⊢
    intro N
    obtain ⟨n, hn, hspec⟩ := h (max 1 N)
    refine ⟨n, le_trans (le_max_right 1 N) hn, ?_⟩
    have hpos_l : 0 < x ^ n := pow_pos hx_pos n
    have hlog := Real.log_le_log hpos_l hspec
    have hne_c : c ≠ 0 := ne_of_gt hc_pos
    have hne_y : y ^ n ≠ 0 := ne_of_gt (pow_pos hy_pos n)
    have hne_e : Real.exp (d * Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [Real.log_pow, Real.log_mul (mul_ne_zero hne_c hne_y) hne_e,
      Real.log_mul hne_c hne_y, Real.log_pow, Real.log_exp] at hlog
    linarith
  have hlog_le : Real.log x ≤ Real.log y := le_of_frequently_nat_mul_le_add_log hfreq_log
  exact (Real.log_le_log_iff hx_pos hy_pos).mp hlog_le

/-- Universal multiplicative tensor-power trick with polynomial-in-`n` slack:
if `0 ≤ x`, `0 ≤ y`, and `∀ n ≥ 1, x ^ n ≤ c * y ^ n * exp (d * log n)`, then `x ≤ y`. -/
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ c * y ^ n * Real.exp (d * Real.log (n : ℝ))) :
    x ≤ y :=
  le_of_frequently_pow_le_pow_mul_exp hx hy <|
    Filter.frequently_atTop.mpr fun N => ⟨max 1 N, le_max_right 1 N, h (max 1 N) (le_max_left 1 N)⟩

/-- Constant-prefactor tensor-power trick: if `0 ≤ x`, `0 ≤ y`, and `∀ n ≥ 1, x ^ n ≤ c * y ^ n`,
then `x ≤ y`. -/
theorem le_of_forall_pow_le_mul_pow {x y c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ c * y ^ n) :
    x ≤ y :=
  le_of_forall_pow_le_pow_mul_exp (d := 0) hx hy fun n hn => by
    simpa using h n hn

/-- Subexponential `exp (d * √n)` tensor-power trick: if `0 ≤ x`, `0 ≤ y`, and
`∀ n ≥ 1, x ^ n ≤ c * y ^ n * exp (d * √n)`, then `x ≤ y`. -/
theorem le_of_forall_pow_le_pow_mul_exp_sqrt {x y c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ c * y ^ n * Real.exp (d * Real.sqrt (n : ℝ))) :
    x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact hy
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hy0 : y = 0
  · have h1 := h 1 le_rfl
    rw [hy0] at h1
    simp only [pow_one, mul_zero, zero_mul] at h1
    linarith
  have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hc_pos : 0 < c := by
    have h1 := h 1 le_rfl
    have hpos_r : 0 < y * Real.exp (d * Real.sqrt 1) := mul_pos hy_pos (Real.exp_pos _)
    by_contra hle
    have hnp : c * (y * Real.exp (d * Real.sqrt 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hpos_r)
    have h1' : x ≤ c * (y * Real.exp (d * Real.sqrt 1)) := by simpa [mul_assoc] using h1
    linarith
  by_contra hlt
  push Not at hlt
  have hε : 0 < Real.log x - Real.log y := sub_pos.mpr ((Real.log_lt_log_iff hy_pos hx_pos).mpr hlt)
  set D : ℝ := max d 0
  have hD_nn : 0 ≤ D := le_max_right d 0
  have hD_ge : d ≤ D := le_max_left d 0
  -- For any `n ≥ 1`, `d * √n ≤ D * √n ≤ (ε / 2) * n + D^2 / (2 * ε)` by AM–GM.
  have hlin : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (Real.log x - Real.log y) ≤
        ((Real.log x - Real.log y) / 2) * (n : ℝ) + D ^ 2 / (2 * (Real.log x - Real.log y)) +
          Real.log c := by
    intro n hn
    have hspec := h n hn
    have hlog := Real.log_le_log (pow_pos hx_pos n) hspec
    have hne_c : c ≠ 0 := ne_of_gt hc_pos
    have hne_y : y ^ n ≠ 0 := ne_of_gt (pow_pos hy_pos n)
    have hne_e : Real.exp (d * Real.sqrt (n : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [Real.log_pow, Real.log_mul (mul_ne_zero hne_c hne_y) hne_e,
      Real.log_mul hne_c hne_y, Real.log_pow, Real.log_exp] at hlog
    have hsq : 0 ≤ (Real.sqrt ((Real.log x - Real.log y) / 2) * Real.sqrt (n : ℝ) -
        D / (2 * Real.sqrt ((Real.log x - Real.log y) / 2))) ^ 2 := sq_nonneg _
    have hhalf_pos : 0 < (Real.log x - Real.log y) / 2 := half_pos hε
    have hsq_half : (Real.sqrt ((Real.log x - Real.log y) / 2)) ^ 2 = (Real.log x - Real.log y) / 2 :=
      Real.sq_sqrt (le_of_lt hhalf_pos)
    have hsq_n : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hrt_ne : Real.sqrt ((Real.log x - Real.log y) / 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hhalf_pos)
    have hsqrt_bound : D * Real.sqrt (n : ℝ) ≤
        ((Real.log x - Real.log y) / 2) * (n : ℝ) + D ^ 2 / (2 * (Real.log x - Real.log y)) := by
      have hexp : (Real.sqrt ((Real.log x - Real.log y) / 2) * Real.sqrt (n : ℝ) -
          D / (2 * Real.sqrt ((Real.log x - Real.log y) / 2))) ^ 2 =
          ((Real.log x - Real.log y) / 2) * (n : ℝ) - D * Real.sqrt (n : ℝ) +
            D ^ 2 / (2 * (Real.log x - Real.log y)) := by
        have h1 : (Real.sqrt ((Real.log x - Real.log y) / 2) * Real.sqrt (n : ℝ) -
            D / (2 * Real.sqrt ((Real.log x - Real.log y) / 2))) ^ 2 =
            (Real.sqrt ((Real.log x - Real.log y) / 2)) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 -
            2 * (Real.sqrt ((Real.log x - Real.log y) / 2) * Real.sqrt (n : ℝ)) *
              (D / (2 * Real.sqrt ((Real.log x - Real.log y) / 2))) +
            D ^ 2 / (4 * (Real.sqrt ((Real.log x - Real.log y) / 2)) ^ 2) := by
          field_simp [hrt_ne]
          ring
        rw [h1, hsq_half, hsq_n]
        field_simp [hrt_ne, ne_of_gt hε]
        ring
      linarith
    have hd_le : d * Real.sqrt (n : ℝ) ≤ D * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hD_ge (Real.sqrt_nonneg _)
    linarith
  have hbound : ∀ n : ℕ, (n : ℝ) * ((Real.log x - Real.log y) / 2) ≤
      (n : ℝ) * 0 + (max (D ^ 2 / (2 * (Real.log x - Real.log y)) + Real.log c) 0) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have := hlin n (Nat.pos_of_ne_zero hn0)
      have hm := le_max_left (D ^ 2 / (2 * (Real.log x - Real.log y)) + Real.log c) 0
      linarith
  have hle0 := le_of_forall_nat_mul_le_add hbound
  linarith

/-- Quadratic tensor-power elimination: if eventually `n^2 * a ≤ n^2 * b + n * c + d`, then `a ≤ b`. -/
theorem le_of_eventually_mul_sq_le {a b c d : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * a ≤ (n : ℝ) ^ 2 * b + (n : ℝ) * c + d) :
    a ≤ b := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine le_of_forall_nat_mul_le_add (c := max (c + |d|) ((N : ℝ) * |a - b|)) fun n => ?_
  by_cases hn : N ≤ n
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact le_trans (by positivity) (le_max_right _ _)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      have hspec := hN n hn
      have hd_le : d ≤ (n : ℝ) * |d| := by
        calc d ≤ |d| := le_abs_self d
          _ = 1 * |d| := (one_mul _).symm
          _ ≤ (n : ℝ) * |d| := mul_le_mul_of_nonneg_right hn1 (abs_nonneg d)
      have hmul : (n : ℝ) * ((n : ℝ) * a) ≤ (n : ℝ) * ((n : ℝ) * b + (c + |d|)) := by
        nlinarith
      have hdiv : (n : ℝ) * a ≤ (n : ℝ) * b + (c + |d|) := le_of_mul_le_mul_left hmul hn_pos
      have hm := le_max_left (c + |d|) ((N : ℝ) * |a - b|)
      linarith
  · have hlt : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_not_ge hn)
    have hab : (n : ℝ) * (a - b) ≤ (N : ℝ) * |a - b| := by
      calc (n : ℝ) * (a - b) ≤ (n : ℝ) * |a - b| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)
        _ ≤ (N : ℝ) * |a - b| := mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
    have hm := le_max_right (c + |d|) ((N : ℝ) * |a - b|)
    linarith

/-- Two-sided tensor-power logarithmic scaling identity: if `0 < x`, `0 < y`, `0 < c₁`, `0 < c₂`,
and `c₁ * x ^ (k * n) ≤ y ^ (m * n) ≤ c₂ * x ^ (k * n)` for all `n ≥ 1`, then
`k * log x = m * log y`. -/
theorem mul_log_eq_mul_log_of_pow_le_pow {x y c₁ c₂ : ℝ} {k m : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * x ^ (k * n) ≤ y ^ (m * n))
    (hhi : ∀ n : ℕ, 1 ≤ n → y ^ (m * n) ≤ c₂ * x ^ (k * n)) :
    (k : ℝ) * Real.log x = (m : ℝ) * Real.log y := by
  have hle1 : (k : ℝ) * Real.log x ≤ (m : ℝ) * Real.log y := by
    refine le_of_forall_nat_mul_le_add (c := max (-Real.log c₁) 0) fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hspec := hlo n (Nat.pos_of_ne_zero hn0)
      have hlog := Real.log_le_log (mul_pos hc₁ (pow_pos hx _)) hspec
      rw [Real.log_mul (ne_of_gt hc₁) (ne_of_gt (pow_pos hx _)), Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      have hm := le_max_left (-Real.log c₁) 0
      linarith
  have hle2 : (m : ℝ) * Real.log y ≤ (k : ℝ) * Real.log x := by
    refine le_of_forall_nat_mul_le_add (c := max (Real.log c₂) 0) fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hspec := hhi n (Nat.pos_of_ne_zero hn0)
      have hlog := Real.log_le_log (pow_pos hy _) hspec
      rw [Real.log_mul (ne_of_gt hc₂) (ne_of_gt (pow_pos hx _)), Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      have hm := le_max_left (Real.log c₂) 0
      linarith
  exact le_antisymm hle1 hle2

/-- Multiplicative `ε`-slack elimination: if `x ≤ y * exp ε` for every `ε > 0`, then `x ≤ y`. -/
theorem le_of_forall_lt_exp {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ y * Real.exp ε) : x ≤ y := by
  by_cases hy : 0 < y
  · by_contra hlt
    push Not at hlt
    have hgt1 : 1 < x / y := (one_lt_div hy).mpr hlt
    have hlog_pos : 0 < Real.log (x / y) := Real.log_pos hgt1
    set ε : ℝ := Real.log (x / y) / 2
    have hε_pos : 0 < ε := half_pos hlog_pos
    have hexp_lt : Real.exp ε < x / y := by
      calc Real.exp ε < Real.exp (Real.log (x / y)) := Real.exp_lt_exp.mpr (half_lt_self hlog_pos)
        _ = x / y := Real.exp_log (lt_trans zero_lt_one hgt1)
    have hmul_lt : y * Real.exp ε < x := by
      have := (lt_div_iff₀ hy).mp hexp_lt
      linarith
    linarith [h ε hε_pos]
  · have hy_le : y ≤ 0 := not_lt.mp hy
    have hexp_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h1 := h 1 zero_lt_one
    nlinarith

end TensorPower

/-! ## Section 2: Method of Types & Permutation-Orbit Counting -/

section MethodOfTypes

variable {α β : Type*}

/-- Number of occurrences of letter `a` in a word `w : Fin n → α`. -/
def letterCount [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => w i = a).card

lemma letterCount_eq_card_subtype [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) :
    letterCount w a = Fintype.card {i : Fin n // w i = a} := by
  unfold letterCount
  exact (Fintype.card_subtype fun i : Fin n => w i = a).symm

lemma sum_letterCount [Fintype α] [DecidableEq α] {n : ℕ} (w : Fin n → α) :
    ∑ a : α, letterCount w a = n := by
  unfold letterCount
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset α)) (f := w) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma letterCount_le [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) :
    letterCount w a ≤ n := by
  unfold letterCount
  calc (Finset.univ.filter fun i : Fin n => w i = a).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Letter counts are invariant under arbitrary coordinate permutations. -/
theorem letterCount_comp_perm [DecidableEq α] {n : ℕ} (w : Fin n → α)
    (σ : Equiv.Perm (Fin n)) (a : α) :
    letterCount (w ∘ σ) a = letterCount w a := by
  unfold letterCount
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simp [hj], by simp⟩

/-- Two finite words have identical letter counts iff one is a coordinate permutation of the other. -/
theorem exists_perm_of_letterCount_eq [DecidableEq α] {n : ℕ} {w₁ w₂ : Fin n → α}
    (h : ∀ a : α, letterCount w₁ a = letterCount w₂ a) :
    ∃ σ : Equiv.Perm (Fin n), w₁ ∘ σ = w₂ := by
  classical
  have hfib : ∀ a : α, Nonempty ({i : Fin n // w₂ i = a} ≃ {i : Fin n // w₁ i = a}) := fun a =>
    ⟨Fintype.equivOfCardEq (by rw [← letterCount_eq_card_subtype, ← letterCount_eq_card_subtype, h a])⟩
  let eFib : ∀ a : α, {i : Fin n // w₂ i = a} ≃ {i : Fin n // w₁ i = a} :=
    fun a => Classical.choice (hfib a)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv w₂).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv w₁))
  refine ⟨σ, ?_⟩
  funext i
  change w₁ (eFib (w₂ i) ⟨i, rfl⟩).1 = w₂ i
  exact (eFib (w₂ i) ⟨i, rfl⟩).2

theorem letterCount_eq_iff_exists_perm [DecidableEq α] {n : ℕ} {w₁ w₂ : Fin n → α} :
    (∀ a : α, letterCount w₁ a = letterCount w₂ a) ↔ ∃ σ : Equiv.Perm (Fin n), w₁ ∘ σ = w₂ :=
  ⟨exists_perm_of_letterCount_eq, fun ⟨σ, hσ⟩ a => by rw [← hσ, letterCount_comp_perm]⟩

/-- **Type-Counting Bound for Permutation-Invariant Maps:**
any permutation-invariant map `f : (Fin n → α) → β` takes at most `(n + 1) ^ |α|` distinct values. -/
theorem card_image_le_of_comp_perm [Fintype α] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (f : (Fin n → α) → β)
    (hinv : ∀ (w : Fin n → α) (σ : Equiv.Perm (Fin n)), f (w ∘ σ) = f w) :
    (Finset.univ.image f).card ≤ (n + 1) ^ Fintype.card α := by
  classical
  let typeVec : (Fin n → α) → (α → Fin (n + 1)) :=
    fun w a => ⟨letterCount w a, Nat.lt_succ_of_le (letterCount_le w a)⟩
  let g : {t : α → Fin (n + 1) // t ∈ Finset.univ.image typeVec} → β :=
    fun t => f (Classical.choose (Finset.mem_image.mp t.2))
  have hsub : Finset.univ.image f ⊆ Finset.univ.image g := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    let t : {t : α → Fin (n + 1) // t ∈ Finset.univ.image typeVec} :=
      ⟨typeVec w, Finset.mem_image_of_mem typeVec (Finset.mem_univ w)⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
    have hspec := (Classical.choose_spec (Finset.mem_image.mp t.2)).2
    have hcnt : ∀ a : α, letterCount (Classical.choose (Finset.mem_image.mp t.2)) a =
        letterCount w a := fun a => by
      have ha := congrFun hspec a
      exact congrArg Fin.val ha
    obtain ⟨σ, hσ⟩ := exists_perm_of_letterCount_eq hcnt
    change f (Classical.choose (Finset.mem_image.mp t.2)) = f w
    rw [← hσ, hinv]
  calc (Finset.univ.image f).card
      ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {t : α → Fin (n + 1) // t ∈ Finset.univ.image typeVec}).card :=
          Finset.card_image_le
    _ = (Finset.univ.image typeVec).card := by simp
    _ ≤ Fintype.card (α → Fin (n + 1)) := Finset.card_le_univ _
    _ = (n + 1) ^ Fintype.card α := by rw [Fintype.card_fun, Fintype.card_fin]

/-- Number of distinct empirical types of length `n` over alphabet `α` is at most `(n + 1) ^ |α|`. -/
theorem card_types_le [Fintype α] [DecidableEq α] (n : ℕ) :
    (Finset.univ.image (fun w : Fin n → α => letterCount w)).card ≤ (n + 1) ^ Fintype.card α :=
  card_image_le_of_comp_perm (fun w : Fin n → α => letterCount w) fun w σ => by
    funext a; exact letterCount_comp_perm w σ a

/-- The type class (permutation orbit) of all words having the exact same letter counts as `w₀`. -/
def Rearrangement [DecidableEq α] {n : ℕ} (w₀ : Fin n → α) : Type _ :=
  {w : Fin n → α // ∀ a : α, letterCount w a = letterCount w₀ a}

instance rearrangementFintype [Fintype α] [DecidableEq α] {n : ℕ} (w₀ : Fin n → α) :
    Fintype (Rearrangement w₀) := by
  unfold Rearrangement
  infer_instance

instance rearrangementDecidableEq [DecidableEq α] {n : ℕ} (w₀ : Fin n → α) :
    DecidableEq (Rearrangement w₀) := by
  unfold Rearrangement
  infer_instance

instance rearrangementNonempty [DecidableEq α] {n : ℕ} (w₀ : Fin n → α) :
    Nonempty (Rearrangement w₀) :=
  ⟨⟨w₀, fun _ => rfl⟩⟩

lemma mem_rearrangement_iff_exists_perm [DecidableEq α] {n : ℕ} {w₀ w : Fin n → α} :
    (∀ a : α, letterCount w a = letterCount w₀ a) ↔ ∃ σ : Equiv.Perm (Fin n), w₀ ∘ σ = w := by
  constructor
  · intro h
    exact exists_perm_of_letterCount_eq (fun a => (h a).symm)
  · rintro ⟨σ, rfl⟩ a
    exact letterCount_comp_perm w₀ σ a

/-- Exact multinomial orbit-stabilizer identity:
`|Rearrangement w₀| * ∏ a, (letterCount w₀ a)! = n!`. -/
theorem card_rearrangement_mul_prod_factorial [Fintype α] [DecidableEq α] {n : ℕ}
    (w₀ : Fin n → α) :
    Fintype.card (Rearrangement w₀) * ∏ a : α, (letterCount w₀ a).factorial = n.factorial := by
  classical
  -- Choose a canonical permutation `rep w` with `w₀ ∘ rep w = w.1` for each rearrangement `w`.
  have hrep_ex : ∀ w : Rearrangement w₀, ∃ σ : Equiv.Perm (Fin n), w₀ ∘ σ = w.1 :=
    fun w => exists_perm_of_letterCount_eq (fun a => (w.2 a).symm)
  choose rep hrep using hrep_ex
  let Stab := (a : α) → Equiv.Perm {i : Fin n // w₀ i = a}
  -- Embed `Stab` as the fibrewise stabilizer subgroup of `Equiv.Perm (Fin n)`.
  let toStabPerm : Stab → Equiv.Perm (Fin n) := fun τ =>
    (Equiv.sigmaFiberEquiv w₀).symm.trans
      ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv w₀))
  have htoStab_eq : ∀ (τ : Stab) (i : Fin n), w₀ (toStabPerm τ i) = w₀ i := fun τ i =>
    (τ (w₀ i) ⟨i, rfl⟩).2
  have htoStab_comp : ∀ τ : Stab, w₀ ∘ toStabPerm τ = w₀ := fun τ => funext (htoStab_eq τ)
  let fromStabPerm : (σ : Equiv.Perm (Fin n)) → (w₀ ∘ σ = w₀) → Stab := fun σ hσ a =>
    { toFun := fun x => ⟨σ x.1, (congrFun hσ x.1).trans x.2⟩
      invFun := fun x => ⟨σ.symm x.1, by
        have h1 : w₀ (σ (σ.symm x.1)) = w₀ (σ.symm x.1) := congrFun hσ (σ.symm x.1)
        simpa [x.2] using h1.symm⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
  have hleft_stab : ∀ (τ : Stab), fromStabPerm (toStabPerm τ) (htoStab_comp τ) = τ := by
    intro τ
    funext a
    ext ⟨i, hi⟩
    subst hi
    rfl
  have hright_stab : ∀ (σ : Equiv.Perm (Fin n)) (hσ : w₀ ∘ σ = w₀),
      toStabPerm (fromStabPerm σ hσ) = σ := by
    intro σ hσ
    ext i
    rfl
  -- Bijection `Rearrangement w₀ × Stab ≃ Equiv.Perm (Fin n)` via `(w, τ) ↦ toStabPerm τ * rep w`.
  have hρ_comp : ∀ σ : Equiv.Perm (Fin n),
      let w : Rearrangement w₀ := ⟨w₀ ∘ σ, fun a => letterCount_comp_perm w₀ σ a⟩
      w₀ ∘ ⇑(σ * (rep w)⁻¹) = w₀ := by
    intro σ w
    funext i
    have h1 : w₀ (rep w ((rep w)⁻¹ i)) = w₀ i := by simp
    have h2 : w₀ (σ ((rep w)⁻¹ i)) = w.1 ((rep w)⁻¹ i) := rfl
    rw [← hrep w] at h2
    simpa [Function.comp_apply, Equiv.Perm.mul_apply] using h2.trans h1
  let e : Rearrangement w₀ × Stab ≃ Equiv.Perm (Fin n) :=
    { toFun := fun p => (toStabPerm p.2) * (rep p.1)
      invFun := fun σ =>
        let w : Rearrangement w₀ := ⟨w₀ ∘ σ, fun a => letterCount_comp_perm w₀ σ a⟩
        (w, fromStabPerm (σ * (rep w)⁻¹) (hρ_comp σ))
      left_inv := fun ⟨w, τ⟩ => by
        have hw : (⟨w₀ ∘ ⇑(toStabPerm τ * rep w),
            fun a => letterCount_comp_perm w₀ (toStabPerm τ * rep w) a⟩ :
            Rearrangement w₀) = w := by
          apply Subtype.ext
          funext i
          change w₀ (toStabPerm τ (rep w i)) = w.1 i
          rw [htoStab_eq τ (rep w i)]
          exact congrFun (hrep w) i
        refine Prod.ext hw ?_
        funext a
        refine Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_
        have hrep_eq : rep ⟨w₀ ∘ ⇑(toStabPerm τ * rep w),
            fun b => letterCount_comp_perm w₀ (toStabPerm τ * rep w) b⟩ = rep w :=
          congrArg rep hw
        change ((toStabPerm τ * rep w) *
            (rep ⟨w₀ ∘ ⇑(toStabPerm τ * rep w),
              fun b => letterCount_comp_perm w₀ (toStabPerm τ * rep w) b⟩)⁻¹) i = (τ a ⟨i, hi⟩).1
        rw [hrep_eq, mul_inv_cancel_right]
        subst hi
        rfl
      right_inv := fun σ => by
        dsimp only
        rw [hright_stab _ (hρ_comp σ)]
        exact inv_mul_cancel_right σ _ }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hcard
  have hcard_stab : Fintype.card Stab = ∏ a : α, (letterCount w₀ a).factorial := by
    dsimp only [Stab]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.card_perm, ← letterCount_eq_card_subtype]
  rw [hcard_stab] at hcard
  exact hcard

/-- Empirical probability distribution of a nonempty word `w₀ : Fin n → α` (`0 < n`), as a
`DATG.Core.EntropicLLL.ProbSpace α`. -/
noncomputable def empiricalDist [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (w₀ : Fin n → α) : DATG.Core.EntropicLLL.ProbSpace α where
  toFun a := (letterCount w₀ a : ℝ) / (n : ℝ)
  nonneg a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_letterCount]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

@[simp]
lemma empiricalDist_apply [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (w₀ : Fin n → α) (a : α) :
    empiricalDist hn w₀ a = (letterCount w₀ a : ℝ) / (n : ℝ) := rfl

/-- Product-sum identity for i.i.d. weights over `Fin n → α`:
`∑ w : Fin n → α, ∏ i, P (w i) = (∑ a : α, P a) ^ n`. -/
private lemma sum_prod_fin_eq_pow [Fintype α] (P : α → ℝ) :
    ∀ n : ℕ, ∑ w : Fin n → α, ∏ i : Fin n, P (w i) = (∑ a : α, P a) ^ n
  | 0 => by simp
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, w⟩ => by apply Prod.ext <;> simp }
    calc ∑ w : Fin (n + 1) → α, ∏ i : Fin (n + 1), P (w i)
        = ∑ p : α × (Fin n → α), ∏ i : Fin (n + 1), P (e.symm p i) :=
            Fintype.sum_equiv e _ _ fun w =>
              Finset.prod_congr rfl fun i _ => by
                refine Fin.cases ?_ ?_ i <;> simp [e]
      _ = ∑ a : α, ∑ w : Fin n → α, P a * ∏ i : Fin n, P (w i) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
            rw [Fin.prod_univ_succ]
            simp [e]
      _ = (∑ a : α, P a) * (∑ w : Fin n → α, ∏ i : Fin n, P (w i)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ a : α, P a) ^ (n + 1) := by
            rw [sum_prod_fin_eq_pow P n, pow_succ']

/-- Fibrewise product factorization of `∏ i : Fin n, P (w i)` by `letterCount`. -/
private lemma prod_word_eq_prod_pow_letterCount [Fintype α] [DecidableEq α] {n : ℕ}
    (P : α → ℝ) (w : Fin n → α) :
    ∏ i : Fin n, P (w i) = ∏ a : α, P a ^ letterCount w a := by
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset α))
    (g := w) (fun _ _ => Finset.mem_univ _) (fun i => P (w i))
  rw [← hfib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), P (w i) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin n => w i = a), P a :=
    Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const]
  rfl

/-- Exact exponential identity for the i.i.d. empirical likelihood of any word in `Rearrangement w₀`:
`∏ i, P (w i) = exp (- n * H(P))`. -/
theorem prod_empiricalDist_eq_exp_neg_entropy [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (w₀ : Fin n → α) (w : Rearrangement w₀) :
    ∏ i : Fin n, empiricalDist hn w₀ (w.1 i) =
      Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy (empiricalDist hn w₀))) := by
  rw [prod_word_eq_prod_pow_letterCount]
  unfold DATG.Core.EntropicLLL.shannonEntropy
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [w.2 a]
  by_cases h0 : letterCount w₀ a = 0
  · simp [h0, empiricalDist]
  · have hc_pos : (0 : ℝ) < (letterCount w₀ a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : 0 < empiricalDist hn w₀ a := div_pos hc_pos hn_pos
    rw [← Real.exp_log (pow_pos hp_pos _), Real.log_pow]
    congr 1
    simp only [Real.negMulLog, empiricalDist_apply]
    field_simp [ne_of_gt hn_pos]

/-- **Method of Types Upper Bound (Bridged to `DATG.Core.EntropicLLL.shannonEntropy`):**
for every nonempty word `w₀ : Fin n → α`,
`|Rearrangement w₀| ≤ exp (n * H(empiricalDist w₀))`. -/
theorem card_rearrangement_le_exp_entropy [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (w₀ : Fin n → α) :
    (Fintype.card (Rearrangement w₀) : ℝ) ≤
      Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy (empiricalDist hn w₀)) := by
  let P := empiricalDist hn w₀
  let T : Finset (Fin n → α) := Finset.univ.filter fun w => ∀ a : α, letterCount w a = letterCount w₀ a
  have hT_card : T.card = Fintype.card (Rearrangement w₀) := (Fintype.card_subtype _).symm
  have hsum_tot : ∑ w : Fin n → α, ∏ i : Fin n, P (w i) = 1 := by
    rw [sum_prod_fin_eq_pow, P.sum_eq_one, one_pow]
  have hsum_le : ∑ w ∈ T, ∏ i : Fin n, P (w i) ≤ 1 := by
    rw [← hsum_tot]
    exact Finset.sum_le_univ_sum_of_nonneg fun w =>
      Finset.prod_nonneg fun i _ => P.nonneg (w i)
  have hsum_T : ∑ w ∈ T, ∏ i : Fin n, P (w i) =
      (Fintype.card (Rearrangement w₀) : ℝ) *
        Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := by
    have hconst : ∀ w ∈ T, ∏ i : Fin n, P (w i) =
        Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := fun w hw =>
      prod_empiricalDist_eq_exp_neg_entropy hn w₀ ⟨w, (Finset.mem_filter.mp hw).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hT_card]
  rw [hsum_T] at hsum_le
  have hexp_pos : 0 < Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hexp_pos)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Refined helper for `c ≤ c₀`: `c₀! * c₀^c ≤ c! * c₀^{c₀}`. -/
private lemma factorial_mul_pow_le_of_le {c c₀ : ℕ} (h : c ≤ c₀) :
    c₀.factorial * c₀ ^ c ≤ c.factorial * c₀ ^ c₀ := by
  have hstep : ∀ d : ℕ, c + d ≤ c₀ →
      (c + d).factorial * c₀ ^ c ≤ c.factorial * c₀ ^ (c + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      calc (c + d + 1) * (c + d).factorial * c₀ ^ c
          = (c + d + 1) * ((c + d).factorial * c₀ ^ c) := by ring
        _ ≤ (c + d + 1) * (c.factorial * c₀ ^ (c + d)) :=
              Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ c₀ * (c.factorial * c₀ ^ (c + d)) :=
              Nat.mul_le_mul_right _ (by omega)
        _ = c.factorial * (c₀ ^ (c + d) * c₀) := by ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hstep d le_rfl

private lemma factorial_mul_pow_le_all (c₀ c : ℕ) :
    c₀.factorial * c₀ ^ c ≤ c.factorial * c₀ ^ c₀ := by
  by_cases h : c ≤ c₀
  · exact factorial_mul_pow_le_of_le h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [hk]
    clear h hk c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      calc c₀.factorial * (c₀ ^ (c₀ + k) * c₀)
          = (c₀.factorial * c₀ ^ (c₀ + k)) * c₀ := by ring
        _ ≤ ((c₀ + k).factorial * c₀ ^ c₀) * c₀ := Nat.mul_le_mul_right c₀ ih
        _ ≤ ((c₀ + k).factorial * c₀ ^ c₀) * (c₀ + k + 1) :=
              Nat.mul_le_mul_left _ (by omega)
        _ = (c₀ + k + 1) * (c₀ + k).factorial * c₀ ^ c₀ := by ring

/-- **Method of Types Lower Bound (Bridged to `DATG.Core.EntropicLLL.shannonEntropy`):**
for every nonempty word `w₀ : Fin n → α`,
`exp (n * H(empiricalDist w₀)) / (n + 1) ^ |α| ≤ |Rearrangement w₀|`. -/
theorem exp_entropy_div_le_card_rearrangement [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (w₀ : Fin n → α) :
    Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy (empiricalDist hn w₀)) /
        ((n + 1 : ℝ) ^ Fintype.card α) ≤
      (Fintype.card (Rearrangement w₀) : ℝ) := by
  classical
  let P := empiricalDist hn w₀
  let typeClass : (Fin n → α) → Finset (Fin n → α) :=
    fun w => Finset.univ.filter fun u => ∀ a : α, letterCount u a = letterCount w a
  -- Every type class `typeClass w` has `P`-mass at most `P`-mass of `typeClass w₀`.
  have hmass_le : ∀ w : Fin n → α,
      (∑ u ∈ typeClass w, ∏ i : Fin n, P (u i)) ≤
        (Fintype.card (Rearrangement w₀) : ℝ) *
          Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := by
    intro w
    have hcard_w : (typeClass w).card = Fintype.card (Rearrangement w) :=
      (Fintype.card_subtype _).symm
    have hsum_w : ∑ u ∈ typeClass w, ∏ i : Fin n, P (u i) =
        (Fintype.card (Rearrangement w) : ℝ) * ∏ a : α, P a ^ letterCount w a := by
      have hconst : ∀ u ∈ typeClass w, ∏ i : Fin n, P (u i) = ∏ a : α, P a ^ letterCount w a :=
        fun u hu => by
          rw [prod_word_eq_prod_pow_letterCount]
          exact Finset.prod_congr rfl fun a _ => by rw [(Finset.mem_filter.mp hu).2 a]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_w]
    have hsum_w0 : (Fintype.card (Rearrangement w₀) : ℝ) *
        Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) =
        (Fintype.card (Rearrangement w₀) : ℝ) * ∏ a : α, P a ^ letterCount w₀ a := by
      congr 1
      have h := prod_empiricalDist_eq_exp_neg_entropy hn w₀ ⟨w₀, fun _ => rfl⟩
      rw [prod_word_eq_prod_pow_letterCount] at h
      exact h.symm
    rw [hsum_w, hsum_w0]
    have hmul_nat : (∏ a : α, (letterCount w₀ a).factorial) *
          (∏ a : α, (letterCount w₀ a) ^ (letterCount w a)) ≤
        (∏ a : α, (letterCount w a).factorial) *
          (∏ a : α, (letterCount w₀ a) ^ (letterCount w₀ a)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun a _ =>
        factorial_mul_pow_le_all (letterCount w₀ a) (letterCount w a)
    have hfact_w := card_rearrangement_mul_prod_factorial w
    have hfact_w0 := card_rearrangement_mul_prod_factorial w₀
    have hprod_fact_pos : 0 < (∏ a : α, (letterCount w a).factorial : ℕ) :=
      Finset.prod_pos fun a _ => Nat.factorial_pos _
    have hprod_fact0_pos : 0 < (∏ a : α, (letterCount w₀ a).factorial : ℕ) :=
      Finset.prod_pos fun a _ => Nat.factorial_pos _
    have hnat_main : Fintype.card (Rearrangement w) *
          (∏ a : α, (letterCount w₀ a) ^ (letterCount w a)) ≤
        Fintype.card (Rearrangement w₀) *
          (∏ a : α, (letterCount w₀ a) ^ (letterCount w₀ a)) := by
      have h1 : (Fintype.card (Rearrangement w) * ∏ a : α, (letterCount w a).factorial) *
            ((∏ a : α, (letterCount w₀ a).factorial) *
              ∏ a : α, (letterCount w₀ a) ^ (letterCount w a)) ≤
          (Fintype.card (Rearrangement w₀) * ∏ a : α, (letterCount w₀ a).factorial) *
            ((∏ a : α, (letterCount w a).factorial) *
              ∏ a : α, (letterCount w₀ a) ^ (letterCount w₀ a)) := by
        rw [hfact_w, hfact_w0]
        exact Nat.mul_le_mul_left n.factorial hmul_nat
      have hpos_prod : 0 < (∏ a : α, (letterCount w a).factorial) *
          (∏ a : α, (letterCount w₀ a).factorial) := Nat.mul_pos hprod_fact_pos hprod_fact0_pos
      refine Nat.le_of_mul_le_mul_right ?_ hpos_prod
      calc Fintype.card (Rearrangement w) * (∏ a : α, letterCount w₀ a ^ letterCount w a) *
              ((∏ a : α, (letterCount w a).factorial) * ∏ a : α, (letterCount w₀ a).factorial)
          = (Fintype.card (Rearrangement w) * ∏ a : α, (letterCount w a).factorial) *
              ((∏ a : α, (letterCount w₀ a).factorial) *
                ∏ a : α, letterCount w₀ a ^ letterCount w a) := by ring
        _ ≤ (Fintype.card (Rearrangement w₀) * ∏ a : α, (letterCount w₀ a).factorial) *
              ((∏ a : α, (letterCount w a).factorial) *
                ∏ a : α, letterCount w₀ a ^ letterCount w₀ a) := h1
        _ = Fintype.card (Rearrangement w₀) * (∏ a : α, letterCount w₀ a ^ letterCount w₀ a) *
              ((∏ a : α, (letterCount w a).factorial) * ∏ a : α, (letterCount w₀ a).factorial) := by ring
    have hreal_main : (Fintype.card (Rearrangement w) : ℝ) *
          (∏ a : α, (letterCount w₀ a : ℝ) ^ (letterCount w a)) ≤
        (Fintype.card (Rearrangement w₀) : ℝ) *
          (∏ a : α, (letterCount w₀ a : ℝ) ^ (letterCount w₀ a)) := by
      exact_mod_cast hnat_main
    have hdiv_pow : ∀ u : Fin n → α,
        ∏ a : α, P a ^ letterCount u a =
          (∏ a : α, (letterCount w₀ a : ℝ) ^ letterCount u a) / (n : ℝ) ^ n := by
      intro u
      simp only [P, empiricalDist_apply, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
        sum_letterCount]
    rw [hdiv_pow w, hdiv_pow w₀, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hreal_main (by positivity)
  -- Partition `Fin n → α` by empirical type `letterCount`.
  let types : Finset (α → ℕ) := Finset.univ.image (fun w : Fin n → α => letterCount w)
  have hpart : (1 : ℝ) = ∑ t ∈ types,
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → α => letterCount u = t), ∏ i : Fin n, P (u i) := by
    have hsum1 : ∑ u : Fin n → α, ∏ i : Fin n, P (u i) = 1 := by
      rw [sum_prod_fin_eq_pow, P.sum_eq_one, one_pow]
    rw [← hsum1]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := types)
      (g := fun u : Fin n → α => letterCount u)
      (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u)) _).symm
  have h1_le : (1 : ℝ) ≤ (types.card : ℝ) *
      ((Fintype.card (Rearrangement w₀) : ℝ) *
        Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P))) := by
    rw [hpart]
    calc ∑ t ∈ types,
          ∑ u ∈ Finset.univ.filter (fun u : Fin n → α => letterCount u = t), ∏ i : Fin n, P (u i)
        ≤ ∑ _t ∈ types,
            (Fintype.card (Rearrangement w₀) : ℝ) *
              Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
            have hfilt : Finset.univ.filter (fun u : Fin n → α => letterCount u = letterCount w) =
                typeClass w := by
              ext u
              simp [typeClass, funext_iff]
            rw [hfilt]
            exact hmass_le w
      _ = (types.card : ℝ) *
            ((Fintype.card (Rearrangement w₀) : ℝ) *
              Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have htypes_le : (types.card : ℝ) ≤ ((n + 1 : ℝ) ^ Fintype.card α) := by
    exact_mod_cast card_types_le (α := α) n
  have hnn : 0 ≤ (Fintype.card (Rearrangement w₀) : ℝ) *
      Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := by positivity
  have h1_le' : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ Fintype.card α) *
      ((Fintype.card (Rearrangement w₀) : ℝ) *
        Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P))) :=
    le_trans h1_le (mul_le_mul_of_nonneg_right htypes_le hnn)
  have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card α := by positivity
  rw [div_le_iff₀ hden_pos]
  have hexp_pos : 0 < Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h1_le' (le_of_lt hexp_pos)
  rw [one_mul] at hmul
  have hrhs_eq : ((n + 1 : ℝ) ^ Fintype.card α) *
        ((Fintype.card (Rearrangement w₀) : ℝ) *
          Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P))) *
        Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P) =
      (Fintype.card (Rearrangement w₀) : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) := by
    have hcancel : Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) *
        Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ((n + 1 : ℝ) ^ Fintype.card α) *
            ((Fintype.card (Rearrangement w₀) : ℝ) *
              Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P))) *
            Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)
        = (Fintype.card (Rearrangement w₀) : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) *
            (Real.exp (-((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) *
              Real.exp ((n : ℝ) * DATG.Core.EntropicLLL.shannonEntropy P)) := by ring
      _ = (Fintype.card (Rearrangement w₀) : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) := by
            rw [hcancel, mul_one]
  linarith

end MethodOfTypes

/-! ## Section 3: Uniform Fibre Resampling & Entropy Subadditivity -/

section FibreResampling

open DATG.Core.EntropicLLL

/-- Fibre-preserving resampling tables for a map `κ : Γ → α`: functions `f : Γ → Γ` mapping every
`t : Γ` into its own `κ`-fibre. -/
abbrev FibreTable {Γ α : Type*} (κ : Γ → α) : Type _ :=
  {f : Γ → Γ // ∀ t : Γ, κ (f t) = κ t}

/-- Pairs `(x, y)` lying in the same `κ`-fibre (`κ x = κ y`). -/
abbrev FibrePair {Γ α : Type*} (κ : Γ → α) : Type _ :=
  {p : Γ × Γ // κ p.1 = κ p.2}

instance fibreTableNonempty {Γ α : Type*} (κ : Γ → α) : Nonempty (FibreTable κ) :=
  ⟨⟨id, fun _ => rfl⟩⟩

/-- The canonical diagonal (identity) fibre table `t ↦ t`. -/
def FibreTable.diagonal {Γ α : Type*} (κ : Γ → α) : FibreTable κ :=
  ⟨id, fun _ => rfl⟩

/-- Exact fibre-resampling lookup involution on `FibrePair κ × FibreTable κ`:
swaps the second coordinate `y` of a same-fibre pair `(x, y)` with the table entry `f x`. -/
def FibreTable.lookUp {Γ α : Type*} [DecidableEq Γ] {κ : Γ → α}
    (z : FibrePair κ × FibreTable κ) : FibrePair κ × FibreTable κ :=
  let x := z.1.1.1
  let y := z.1.1.2
  let f := z.2
  (⟨(x, f.1 x), (f.2 x).symm⟩,
   ⟨Function.update f.1 x y, fun t => by
     by_cases h : t = x
     · subst h; simpa using z.1.2.symm
     · simpa [Function.update_of_ne h] using f.2 t⟩)

theorem FibreTable.lookUp_involutive {Γ α : Type*} [DecidableEq Γ] {κ : Γ → α} :
    Function.Involutive (FibreTable.lookUp (κ := κ)) := by
  rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨f, hf⟩⟩
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp [FibreTable.lookUp]
  · apply Subtype.ext
    funext t
    simp only [FibreTable.lookUp]
    by_cases h : t = x
    · subst h; simp
    · simp [Function.update_of_ne h]

/-- `FibreTable.lookUp` is bijective (an exact involution on `FibrePair κ × FibreTable κ`). -/
theorem bijective_lookUp {Γ α : Type*} [DecidableEq Γ] {κ : Γ → α} :
    Function.Bijective (FibreTable.lookUp (κ := κ)) :=
  FibreTable.lookUp_involutive.bijective

/-- Cardinality of the `κ`-fibre over `a : α`. -/
noncomputable def fibreCard {Γ α : Type*} [Fintype Γ] (κ : Γ → α) (a : α) : ℕ :=
  (Finset.univ.filter fun t : Γ => κ t = a).card

lemma fibreCard_pos_of_apply {Γ α : Type*} [Fintype Γ] (κ : Γ → α) (x : Γ) :
    0 < fibreCard κ (κ x) :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

/-- Exact cardinality of `FibreTable κ` as the product of fibre sizes. -/
theorem card_fibreTable {Γ α : Type*} [Fintype Γ] [DecidableEq α] (κ : Γ → α) :
    Fintype.card (FibreTable κ) = ∏ t : Γ, fibreCard κ (κ t) := by
  let e : FibreTable κ ≃ ((t : Γ) → {y : Γ // κ y = κ t}) :=
    { toFun := fun f t => ⟨f.1 t, f.2 t⟩
      invFun := fun g => ⟨fun t => (g t).1, fun t => (g t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold fibreCard
  convert Fintype.card_subtype (fun y : Γ => κ y = κ t)

/-- Exact count of fibre tables mapping `x` to `y` (when `κ y = κ x`): equals `|FibreTable κ| / |κ⁻¹(κ x)|`. -/
theorem card_fibreTable_apply_eq {Γ α : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq α]
    (κ : Γ → α) {x y : Γ} (hxy : κ y = κ x) :
    (Finset.univ.filter fun f : FibreTable κ => f.1 x = y).card * fibreCard κ (κ x) =
      Fintype.card (FibreTable κ) := by
  -- Use `lookUp`-style swapping at `x` to show all `z` in the same fibre have identical counts.
  have hsame : ∀ z : Γ, κ z = κ x →
      (Finset.univ.filter fun f : FibreTable κ => f.1 x = z).card =
        (Finset.univ.filter fun f : FibreTable κ => f.1 x = y).card := by
    intro z hzx
    refine Finset.card_bij
      (fun f _ => (⟨Function.update f.1 x y, fun t => by
        by_cases h : t = x
        · subst h; simpa using hxy
        · simpa [Function.update_of_ne h] using f.2 t⟩ : FibreTable κ))
      ?_ ?_ ?_
    · intro f _; simp
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 : f₁.1 x = z := (Finset.mem_filter.mp hf₁).2
      have h2 : f₂.1 x = z := (Finset.mem_filter.mp hf₂).2
      apply Subtype.ext
      funext t
      by_cases h : t = x
      · subst h; exact h1.trans h2.symm
      · have ht := congrFun (congrArg Subtype.val heq) t
        simpa [Function.update_of_ne h] using ht
    · intro g hg
      have hgx : g.1 x = y := (Finset.mem_filter.mp hg).2
      refine ⟨⟨Function.update g.1 x z, fun t => by
          by_cases h : t = x
          · subst h; simpa using hzx
          · simpa [Function.update_of_ne h] using g.2 t⟩,
        by simp, ?_⟩
      apply Subtype.ext
      funext t
      by_cases h : t = x
      · subst h; simpa using hgx.symm
      · simp [Function.update_of_ne h]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (FibreTable κ)))
    (t := Finset.univ.filter fun z : Γ => κ z = κ x)
    (f := fun f : FibreTable κ => f.1 x)
    (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2 x⟩)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  have hcongr : ∑ z ∈ Finset.univ.filter (fun z : Γ => κ z = κ x),
        (Finset.univ.filter fun f : FibreTable κ => f.1 x = z).card =
      ∑ _z ∈ Finset.univ.filter (fun z : Γ => κ z = κ x),
        (Finset.univ.filter fun f : FibreTable κ => f.1 x = y).card :=
    Finset.sum_congr rfl fun z hz => hsame z (Finset.mem_filter.mp hz).2
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold fibreCard
  congr 1
  congr 1
  ext t
  simp

/-- **Uniform Fibre Resampling Law:**
sampling `X ~ μ` and independently `f ~ Uniform(FibreTable κ)` produces `(X, f X)` with exact
joint law `P(X = x, f X = y) = μ x / |κ⁻¹(κ x)|` when `κ y = κ x`, and `0` otherwise. -/
theorem pushforward_uniform_fibre_resampling {Γ α : Type*} [Fintype Γ] [DecidableEq Γ]
    [DecidableEq α] (κ : Γ → α) (μ : ProbSpace Γ) (x y : Γ) :
    pushforward (prodProb μ (DATG.Core.DPCG.Simplex.uniform (α := FibreTable κ)))
        (fun z : Γ × FibreTable κ => (z.1, z.2.1 z.1)) (x, y) =
      if κ y = κ x then μ x / (fibreCard κ (κ x) : ℝ) else 0 := by
  classical
  unfold pushforward
  by_cases hxy : κ y = κ x
  · simp only [hxy, ↓reduceIte]
    let S : Finset (FibreTable κ) := Finset.univ.filter fun f : FibreTable κ => f.1 x = y
    have hfilt : (Finset.univ.filter fun z : Γ × FibreTable κ => (z.1, z.2.1 z.1) = (x, y)) =
        S.image (fun f => (x, f)) := by
      ext ⟨x', f⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hfx⟩
        exact ⟨f, hfx, rfl, rfl⟩
      · rintro ⟨f', hf', rfl, rfl⟩
        exact ⟨rfl, hf'⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [prodProb_apply, DATG.Core.DPCG.Simplex.uniform_apply, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (S.card : ℝ) * (fibreCard κ (κ x) : ℝ) = (Fintype.card (FibreTable κ) : ℝ) := by
      exact_mod_cast card_fibreTable_apply_eq κ hxy
    have hfib_pos : (0 : ℝ) < (fibreCard κ (κ x) : ℝ) :=
      Nat.cast_pos.mpr (fibreCard_pos_of_apply κ x)
    have htab_pos : (0 : ℝ) < (Fintype.card (FibreTable κ) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    field_simp [ne_of_gt hfib_pos, ne_of_gt htab_pos]
    calc (S.card : ℝ) * μ x * (fibreCard κ (κ x) : ℝ)
        = μ x * ((S.card : ℝ) * (fibreCard κ (κ x) : ℝ)) := by ring
      _ = μ x * (Fintype.card (FibreTable κ) : ℝ) := by rw [hcnt]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z hz => ?_
    exfalso
    have heq := (Finset.mem_filter.mp hz).2
    have hx : z.1 = x := (Prod.mk.inj heq).1
    have hy : z.2.1 z.1 = y := (Prod.mk.inj heq).2
    exact hxy (by rw [← hy, z.2.2, hx])

/-- **Exact Entropy of Uniform Fibre Resampling (Bridged to `DATG.Core.EntropicLLL`):**
for `X ~ μ` and independent `f ~ Uniform(FibreTable κ)`,
`H(X, f X) = H(X) + ∑ x, μ x * log |κ⁻¹(κ x)|`. -/
theorem rvEntropy_uniform_fibre_resampling {Γ α : Type*} [Fintype Γ] [DecidableEq Γ]
    [DecidableEq α] (κ : Γ → α) (μ : ProbSpace Γ) :
    rvEntropy (prodProb μ (DATG.Core.DPCG.Simplex.uniform (α := FibreTable κ)))
        (fun z : Γ × FibreTable κ => (z.1, z.2.1 z.1)) =
      shannonEntropy μ + ∑ x : Γ, μ x * Real.log (fibreCard κ (κ x) : ℝ) := by
  unfold rvEntropy shannonEntropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [pushforward_uniform_fibre_resampling κ μ x]
  have hsum_filt : ∑ y : Γ, Real.negMulLog (if κ y = κ x then μ x / (fibreCard κ (κ x) : ℝ) else 0) =
      ∑ _y ∈ Finset.univ.filter (fun y : Γ => κ y = κ x),
        Real.negMulLog (μ x / (fibreCard κ (κ x) : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [hsum_filt, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter fun y : Γ => κ y = κ x).card = fibreCard κ (κ x) := by
    unfold fibreCard
    congr 1
    ext t
    simp
  rw [hcard_eq]
  have hfib_pos : (0 : ℝ) < (fibreCard κ (κ x) : ℝ) :=
    Nat.cast_pos.mpr (fibreCard_pos_of_apply κ x)
  by_cases hμ0 : μ x = 0
  · simp [hμ0]
  · simp only [Real.negMulLog]
    rw [Real.log_div hμ0 (ne_of_gt hfib_pos)]
    field_simp [ne_of_gt hfib_pos]
    ring

/-- **Pair Entropy Subadditivity (Bridged to `DATG.Core.EntropicLLL`):**
`H(X, Y) ≤ H(X) + H(Y)`. -/
theorem entropy_pair_subadd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    rvEntropy μ (pairRV X Y) ≤ rvEntropy μ X + rvEntropy μ Y :=
  entropy_subadditive μ X Y

/-- **Conditional Pair Entropy Subadditivity (Bridged to `DATG.Core.EntropicLLL`):**
`H(X, Y | Z) ≤ H(X | Z) + H(Y | Z)`. -/
theorem condEntropy_pair_subadd {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ (pairRV X Y) Z ≤ condEntropy μ X Z + condEntropy μ Y Z := by
  have hassoc : rvEntropy μ (pairRV (pairRV X Y) Z) = rvEntropy μ (pairRV X (pairRV Y Z)) := by
    have hcomp : pairRV X (pairRV Y Z) = Equiv.prodAssoc α β γ ∘ pairRV (pairRV X Y) Z := rfl
    rw [hcomp, rvEntropy_equiv_eq]
  have hstrong := condEntropy_pair_le μ X Z Y
  have hcomm : rvEntropy μ (pairRV Z Y) = rvEntropy μ (pairRV Y Z) := rvEntropy_pair_comm μ Z Y
  have hcomm3 : rvEntropy μ (pairRV X (pairRV Z Y)) = rvEntropy μ (pairRV X (pairRV Y Z)) := by
    let e : α × (γ × β) ≃ α × (β × γ) := Equiv.prodCongr (Equiv.refl α) (Equiv.prodComm γ β)
    have hcomp : pairRV X (pairRV Y Z) = e ∘ pairRV X (pairRV Z Y) := rfl
    rw [hcomp, rvEntropy_equiv_eq]
  unfold condEntropy at hstrong ⊢
  rw [hassoc, ← hcomm, ← hcomm3]
  linarith

/-- **Fibrewise Entropy Bound (Bridged to `DATG.Core.EntropicLLL`):**
for any map `κ : Γ → α` and distribution `μ : ProbSpace Γ`,
`H(μ) ≤ H(κ_* μ) + ∑ a, P(κ = a) * log |κ⁻¹(a)|`. -/
theorem shannonEntropy_le_pushforward_add_fibre_log {Γ α : Type*} [Fintype Γ] [Fintype α]
    (κ : Γ → α) (μ : ProbSpace Γ) :
    shannonEntropy μ ≤
      rvEntropy μ κ + ∑ a : α, pushforward μ κ a * Real.log (fibreCard κ a : ℝ) := by
  classical
  have hpair_eq : rvEntropy μ (pairRV id κ) = shannonEntropy μ := by
    have hcomp : pairRV id κ = (fun x : Γ => (x, κ x)) ∘ id := rfl
    rw [hcomp, rvEntropy_comp_injective μ id (fun _ _ h => (Prod.mk.inj h).1), rvEntropy_id]
  have hchain := entropy_chain_rule μ id κ
  rw [hpair_eq, condEntropy_eq_sum] at hchain
  rw [hchain]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
  set pA : ℝ := pushforward μ κ a
  have hpA_nn : 0 ≤ pA := pushforward_nonneg μ.nonneg κ a
  by_cases hpA0 : pA = 0
  · simp [hpA0]
  · have hpA_pos : 0 < pA := lt_of_le_of_ne hpA_nn (Ne.symm hpA0)
    let condP : ProbSpace Γ :=
      { toFun := fun x => pushforward μ (pairRV id κ) (x, a) / pA
        nonneg := fun x => div_nonneg (pushforward_nonneg μ.nonneg _ _) hpA_nn
        sum_eq_one := by
          rw [← Finset.sum_div, pushforward_pairRV_snd, div_self hpA0] }
    let F : Finset Γ := Finset.univ.filter fun x : Γ => κ x = a
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : pA = 0 := by
        dsimp only [pA]
        unfold pushforward
        have hF_eq : Finset.univ.filter (fun ω : Γ => κ ω = a) = F := by
          ext ω; simp [F]
        rw [hF_eq, hempty, Finset.sum_empty]
      exact hpA0 h0
    have hsupp : ∀ x : Γ, x ∉ F → condP x = 0 := by
      intro x hx
      have hne : κ x ≠ a := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      have hnum : pushforward μ (pairRV id κ) (x, a) = 0 := by
        unfold pushforward
        refine Finset.sum_eq_zero fun y hy => ?_
        exfalso
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairRV, id_eq, Prod.mk.injEq] at hy
        exact hne (hy.1 ▸ hy.2)
      simp [condP, hnum]
    have hle := shannonEntropy_le_log_support_card condP hF_ne hsupp
    exact mul_le_mul_of_nonneg_left hle hpA_nn

end FibreResampling

/-! ## Section 4: Real-Valued Finite Cardinality API (`Set.CardLE`) -/

section RealCardinality

variable {α β ι : Type*}

/-- Real-valued finite cardinality upper bound: `s` is finite and `(s.ncard : ℝ) ≤ x`. -/
def _root_.Set.CardLE (s : Set α) (x : ℝ) : Prop :=
  s.Finite ∧ (s.ncard : ℝ) ≤ x

theorem cardLE_natCast_iff {s : Set α} {n : ℕ} :
    Set.CardLE s (n : ℝ) ↔ s.Finite ∧ s.ncard ≤ n := by
  simp [Set.CardLE]

namespace CardLE

theorem finite {s : Set α} {x : ℝ} (h : Set.CardLE s x) : s.Finite := h.1

theorem ncard_le {s : Set α} {x : ℝ} (h : Set.CardLE s x) : (s.ncard : ℝ) ≤ x := h.2

theorem nonneg {s : Set α} {x : ℝ} (h : Set.CardLE s x) : 0 ≤ x :=
  le_trans (Nat.cast_nonneg _) h.2

theorem le_of_le {s : Set α} {x y : ℝ} (h : Set.CardLE s x) (hxy : x ≤ y) :
    Set.CardLE s y :=
  ⟨h.1, le_trans h.2 hxy⟩

theorem empty {x : ℝ} (hx : 0 ≤ x) : Set.CardLE (∅ : Set α) x :=
  ⟨Set.finite_empty, by simpa using hx⟩

theorem singleton (a : α) {x : ℝ} (hx : 1 ≤ x) : Set.CardLE ({a} : Set α) x :=
  ⟨Set.finite_singleton a, by simpa using hx⟩

theorem of_finset (s : Finset α) : Set.CardLE (s : Set α) (s.card : ℝ) :=
  ⟨s.finite_toSet, by rw [Set.ncard_coe_finset]⟩

theorem mono {s t : Set α} {x : ℝ} (hst : s ⊆ t) (ht : Set.CardLE t x) :
    Set.CardLE s x :=
  ⟨ht.1.subset hst, le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard hst ht.1)) ht.2⟩

theorem union {s t : Set α} {x y : ℝ} (hs : Set.CardLE s x) (ht : Set.CardLE t y) :
    Set.CardLE (s ∪ t) (x + y) :=
  ⟨hs.1.union ht.1, by
    calc ((s ∪ t).ncard : ℝ) ≤ ((s.ncard + t.ncard : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_union_le s t)
      _ = (s.ncard : ℝ) + (t.ncard : ℝ) := by push_cast; rfl
      _ ≤ x + y := add_le_add hs.2 ht.2⟩

theorem biUnion {s : Finset ι} {f : ι → Set α} {g : ι → ℝ}
    (h : ∀ i ∈ s, Set.CardLE (f i) (g i)) :
    Set.CardLE (⋃ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using empty (α := α) le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hEq]
    exact union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem image {s : Set α} {x : ℝ} (f : α → β) (hs : Set.CardLE s x) :
    Set.CardLE (f '' s) x :=
  ⟨hs.1.image f, le_trans (Nat.cast_le.mpr (Set.ncard_image_le hs.1)) hs.2⟩

theorem of_injOn {s : Set α} {x : ℝ} {f : α → β} (hinj : Set.InjOn f s)
    (himg : Set.CardLE (f '' s) x) :
    Set.CardLE s x := by
  have hfin : s.Finite := himg.1.of_finite_image hinj
  refine ⟨hfin, ?_⟩
  have hcard : s.ncard = (f '' s).ncard := by
    rw [Set.ncard_eq_toFinset_card s hfin, Set.ncard_eq_toFinset_card (f '' s) himg.1]
    have himg_eq : himg.1.toFinset = hfin.toFinset.image f := by
      ext b; simp
    rw [himg_eq, Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ h =>
      hinj (hfin.mem_toFinset.mp ha₁) (hfin.mem_toFinset.mp ha₂) h]
  rw [hcard]
  exact himg.2

theorem biUnion_of_cardLE {s : Set ι} {f : ι → Set α} {x y : ℝ}
    (hs : Set.CardLE s x) (hy : 0 ≤ y) (hf : ∀ i ∈ s, Set.CardLE (f i) y) :
    Set.CardLE (⋃ i ∈ s, f i) (x * y) := by
  have hEq : (⋃ i ∈ s, f i) = ⋃ i ∈ hs.1.toFinset, f i := by
    ext a; simp
  rw [hEq]
  have hbu := biUnion (s := hs.1.toFinset) (f := f) (g := fun _ => y) fun i hi =>
    hf i (hs.1.mem_toFinset.mp hi)
  refine le_of_le hbu ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card s hs.1]
  exact mul_le_mul_of_nonneg_right hs.2 hy

theorem of_fibers {f : α → β} {s : Set α} {t : Set β} {x y : ℝ}
    (hmaps : Set.MapsTo f s t) (ht : Set.CardLE t x) (hy : 0 ≤ y)
    (hfib : ∀ b ∈ t, Set.CardLE (s ∩ f ⁻¹' {b}) y) :
    Set.CardLE s (x * y) := by
  refine mono (t := ⋃ b ∈ t, s ∩ f ⁻¹' {b}) ?_ (biUnion_of_cardLE ht hy hfib)
  intro a ha
  exact Set.mem_biUnion (hmaps ha) ⟨ha, rfl⟩

theorem prod {s : Set α} {t : Set β} {x y : ℝ}
    (hs : Set.CardLE s x) (ht : Set.CardLE t y) :
    Set.CardLE (s ×ˢ t) (x * y) := by
  refine ⟨hs.1.prod ht.1, ?_⟩
  have hfin_s : s.Finite := hs.1
  have hfin_t : t.Finite := ht.1
  have hcard : (s ×ˢ t).ncard = s.ncard * t.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (hfin_s.prod hfin_t), Set.ncard_eq_toFinset_card _ hfin_s,
      Set.ncard_eq_toFinset_card _ hfin_t]
    have heq : (hfin_s.prod hfin_t).toFinset = hfin_s.toFinset ×ˢ hfin_t.toFinset := by
      ext ⟨a, b⟩; simp
    rw [heq, Finset.card_product]
  rw [hcard, Nat.cast_mul]
  exact mul_le_mul hs.2 ht.2 (Nat.cast_nonneg _) (nonneg hs)

end CardLE

end RealCardinality

end DATG.Core.TensorPowerAndTypes
