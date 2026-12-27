/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Targets.ES

/-!
# DATG.Targets.ES.TotalBipartite — `TB_{2k+1}` Hereditary-KP Chain, Universal `1 - 4/(d + 7)` Bound, & Semicomplete Multipartite `γ_cov^(1/2) ≥ 1/2`

Machine-checked formalization of all four Erdős–Székely crown jewels from `Neon #19 §2`
(digons allowed and out-degree `Δ⁺` completely unbounded throughout!):

1. **Exact Alternating Recurrence & `TB_{2k+1}` Coverage Floor (`Neon #19 Thm 2.1(1)–(2)`):**
   - `tbAlt_recurrence`: exact alternating binomial recurrence
     `2 * tbAlt k (d + 1) = Nat.choose (2 * k + 1) (d + 1) - tbAlt k d`.
   - `kappa_TB_pointwise`: paired induction proving
     `1 / (d_v + 1) + 1 / (4 * k + 3 - d_v) ≤ kappaTB k d_v` for all `k ≥ 1`, `1 ≤ d_v ≤ k`.
   - `kappa_TB_uniform`: `4 / (3 * d) ≤ kappaTB (d - 1) (d - 1)` for all `d ≥ 2`.
   - Constructive `2k`-degenerate proper `(2k + 1)`-coloring of `U(H)`, Total-Bipartite
     Zero-Entering Chain `tbSet`, hereditary kernel-perfection (`tbSet_isKernelPerfect`, even
     with arbitrary digons!), and exact permutation coverage probability (`tbSet_coverage_prob`).
2. **Weighted `v_QK` & Low-Indegree `q₂` Corollaries (`Neon #19 Thm 2.1(3)`):**
   - `weighted_es_qk_tb_bound`: `v_QK(D) ≤ 1 - 4 / (3 * d)` for every sink-free digraph with
     `Δ⁻(D) ≤ d` (`d ≥ 3`, and `v_QK(D) ≤ max (1/2) (1 - 4/(3*d))` for all `d ≥ 2`, tight on
     `K₂` / `C₄` at `d = 2`).
   - `deltaIn_le_four_vQK_le_23_35`: `Δ⁻(D) ≤ 4 ⇒ v_QK(D) ≤ 23 / 35 < 2 / 3` (digons allowed!).
   - `deltaIn_le_five_q2_le_58_105`: `Δ⁻(D) ≤ 5 ⇒ 105 * q₂(D) ≤ 58 * n` (digons allowed!).
3. **Non-Asymptotic Universal Single-Cutoff Bound (`Neon #19 Thm 2.2`):**
   - `shifted_quartic_disc_pos`: exact shifted-quartic positivity `4 * A * C - B² > 0` across
     `s ∈ {0, 1, 2, 3}`.
   - `universal_nonasymptotic_es_qk_tb`: for EVERY finite sink-free digraph `D` (digons allowed,
     unbounded `Δ⁺`) with `Δ⁻(D) ≤ d` (`d ≥ 5`),
     `(d + 7) * q₂(D) ≤ (d + 3) * n` (equivalently `q₂(D) ≤ (1 - 4 / (d + 7)) * n`).
4. **Universal Semicomplete Multipartite `γ_cov^(1/2) ≥ 1/2` & Hereditary `TB` Lift (`Neon #19 Thm 2.3`):**
   - `semicomplete_multipartite_hasHalfCovGe_half`: EVERY finite semicomplete `r`-partite digraph
     `D` (arbitrary `r`, arbitrary unequal part sizes, digons & sinks allowed!) satisfies
     `D.HasHalfCovGe (1 / 2)`.
   - `deltaIn_le_hasHalfCovGe_tb`: EVERY finite digraph with `Δ⁻(D) ≤ k` (`k ≥ 1`, digons & sinks
     allowed) satisfies `D.HasHalfCovGe (4 / (3 * k + 7))`.
-/

namespace DATG.Targets.ES.TotalBipartite

open DATG.Core
open DATG.Core.Bridges
open scoped BigOperators Classical

/-! ## Section 1: Exact Alternating Binomial Recurrence & `kappaTB` Lower Bounds (`Neon #19 Thm 2.1(1)–(2)`) -/

section AlternatingRecurrence

/-- Even binomial sum `E(k, d) = ∑_{m=0}^k C(2m, d)`. -/
def tbEvenSum (k d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (k + 1), Nat.choose (2 * m) d

/-- Odd binomial sum `O(k, d) = ∑_{m=0}^{k-1} C(2m + 1, d)`. -/
def tbOddSum (k d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range k, Nat.choose (2 * m + 1) d

/-- Alternating binomial sum `A(k, d) = E(k, d) - O(k, d) = ∑_{j=0}^{2k} (-1)^j C(j, d)` in `ℕ`. -/
def tbAlt (k d : ℕ) : ℕ :=
  tbEvenSum k d - tbOddSum k d

lemma tbOddSum_le_tbEvenSum (k d : ℕ) : tbOddSum k d ≤ tbEvenSum k d := by
  unfold tbEvenSum tbOddSum
  rw [Finset.sum_range_succ']
  have hle : ∑ m ∈ Finset.range k, Nat.choose (2 * m + 1) d ≤
      ∑ m ∈ Finset.range k, Nat.choose (2 * (m + 1)) d :=
    Finset.sum_le_sum fun m _ => Nat.choose_le_choose d (by omega)
  omega

lemma tbEvenSum_zero (k : ℕ) : tbEvenSum k 0 = k + 1 := by
  simp [tbEvenSum]

lemma tbOddSum_zero (k : ℕ) : tbOddSum k 0 = k := by
  simp [tbOddSum]

lemma tbAlt_zero (k : ℕ) : tbAlt k 0 = 1 := by
  simp [tbAlt, tbEvenSum_zero, tbOddSum_zero]

/-- Exact Pascal telescoping identity: `tbAlt k (d + 1) = tbOddSum k d`. -/
lemma tbAlt_succ (k d : ℕ) : tbAlt k (d + 1) = tbOddSum k d := by
  have heven : tbEvenSum k (d + 1) = tbOddSum k d + tbOddSum k (d + 1) := by
    unfold tbEvenSum tbOddSum
    rw [Finset.sum_range_succ', mul_zero, Nat.choose_zero_succ, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
  unfold tbAlt
  omega

lemma tbAlt_one (k : ℕ) : tbAlt k 1 = k := by
  rw [tbAlt_succ, tbOddSum_zero]

/-- Hockey-stick identity: `E(k, d) + O(k, d) = C(2k + 1, d + 1)`. -/
lemma tbEvenSum_add_tbOddSum (k d : ℕ) :
    tbEvenSum k d + tbOddSum k d = Nat.choose (2 * k + 1) (d + 1) := by
  induction k with
  | zero =>
    cases d with
    | zero => simp [tbEvenSum, tbOddSum]
    | succ d' =>
      simp only [tbEvenSum, tbOddSum, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, zero_add, add_zero, Nat.choose_zero_succ]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ k ih =>
    have he : tbEvenSum (k + 1) d = tbEvenSum k d + Nat.choose (2 * k + 2) d := by
      unfold tbEvenSum
      rw [Finset.sum_range_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
    have ho : tbOddSum (k + 1) d = tbOddSum k d + Nat.choose (2 * k + 1) d := by
      unfold tbOddSum
      rw [Finset.sum_range_succ]
    rw [he, ho]
    have hstep1 : Nat.choose (2 * k + 1) (d + 1) + Nat.choose (2 * k + 1) d =
        Nat.choose (2 * k + 2) (d + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ (2 * k + 1) d, add_comm]
    have hstep2 : Nat.choose (2 * k + 2) (d + 1) + Nat.choose (2 * k + 2) d =
        Nat.choose (2 * (k + 1) + 1) (d + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.choose_succ_succ (2 * k + 2) d,
        add_comm]
    omega

/-- **Exact Alternating Binomial Recurrence (`Neon #19 Thm 2.1(1)`):**
    `2 * A(k, d + 1) + A(k, d) = C(2k + 1, d + 1)`. -/
theorem tbAlt_recurrence (k d : ℕ) :
    2 * tbAlt k (d + 1) + tbAlt k d = Nat.choose (2 * k + 1) (d + 1) := by
  have hle := tbOddSum_le_tbEvenSum k d
  have hsum := tbEvenSum_add_tbOddSum k d
  rw [tbAlt_succ]
  unfold tbAlt
  omega

/-- Subtraction form of the exact alternating binomial recurrence for `d ≥ 1`:
    `2 * A(k, d) = C(2k + 1, d) - A(k, d - 1)`. -/
theorem tbAlt_recurrence_sub (k d : ℕ) (hd : 1 ≤ d) :
    2 * tbAlt k d = Nat.choose (2 * k + 1) d - tbAlt k (d - 1) := by
  cases d with
  | zero => omega
  | succ d' =>
    have h := tbAlt_recurrence k d'
    simp only [Nat.add_sub_cancel]
    omega

lemma two_mul_tbEvenSum (k d : ℕ) :
    2 * tbEvenSum k d = Nat.choose (2 * k + 1) (d + 1) + tbAlt k d := by
  have hle := tbOddSum_le_tbEvenSum k d
  have hsum := tbEvenSum_add_tbOddSum k d
  unfold tbAlt
  omega

/-- Binomial subset-swap identity `C(n - a, b) * C(n, a) = C(n - b, a) * C(n, b)`. -/
lemma choose_sub_mul_choose (n a b : ℕ) :
    Nat.choose (n - a) b * Nat.choose n a = Nat.choose (n - b) a * Nat.choose n b := by
  by_cases hab : a + b ≤ n
  · have hpos : 0 < a.factorial * b.factorial * (n - a - b).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hL1 : Nat.choose (n - a) b * b.factorial * (n - a - b).factorial = (n - a).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hL2 : Nat.choose n a * a.factorial * (n - a).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hR1 : Nat.choose (n - b) a * a.factorial * (n - b - a).factorial = (n - b).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hR2 : Nat.choose n b * b.factorial * (n - b).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hsub : n - a - b = n - b - a := by omega
    calc
      Nat.choose (n - a) b * Nat.choose n a * (a.factorial * b.factorial * (n - a - b).factorial)
          = Nat.choose n a * a.factorial *
              (Nat.choose (n - a) b * b.factorial * (n - a - b).factorial) := by ring
      _ = Nat.choose n a * a.factorial * (n - a).factorial := by rw [hL1]
      _ = n.factorial := hL2
      _ = Nat.choose n b * b.factorial * (n - b).factorial := hR2.symm
      _ = Nat.choose n b * b.factorial *
            (Nat.choose (n - b) a * a.factorial * (n - b - a).factorial) := by rw [← hR1]
      _ = Nat.choose (n - b) a * Nat.choose n b *
            (a.factorial * b.factorial * (n - a - b).factorial) := by rw [← hsub]; ring
  · by_cases ha : n < a
    · rw [Nat.choose_eq_zero_of_lt ha, mul_zero,
        Nat.choose_eq_zero_of_lt (by omega : n - b < a), zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - a < b), zero_mul]
      by_cases hb : n < b
      · rw [Nat.choose_eq_zero_of_lt hb, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - b < a), zero_mul]

/-- Absorption identity `(d + 1) * C(n + 1, d + 1) = (n + 1) * C(n, d)`. -/
lemma succ_mul_choose_succ (n d : ℕ) :
    (d + 1) * Nat.choose (n + 1) (d + 1) = (n + 1) * Nat.choose n d := by
  have h := Nat.add_one_mul_choose_eq n d
  linarith

/-- Absorption identity `(n + 1 - d) * C(n + 1, d) = (n + 1) * C(n, d)`. -/
lemma sub_mul_choose_succ (n d : ℕ) :
    (n + 1 - d) * Nat.choose (n + 1) d = (n + 1) * Nat.choose n d := by
  have h1 := Nat.choose_succ_right_eq (n + 1) d
  have h2 := succ_mul_choose_succ n d
  linarith [h1, h2]

/-- Exact `TB_{2k+1}` coverage probability function `κ_TB(k; d_v)` (`Neon #19 (2.2)`). -/
noncomputable def kappaTB (k d : ℕ) : ℝ :=
  (2 / (2 * (k : ℝ) + 1)) *
    (∑ r ∈ Finset.range k,
      (Nat.choose (2 * k - d) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ))
  + (if d = 0 then (1 : ℝ) / (2 * (k : ℝ) + 1) else 0)

lemma kappaTB_zero (k : ℕ) : kappaTB k 0 = 1 := by
  unfold kappaTB
  simp only [Nat.sub_zero, ↓reduceIte]
  have hterm : ∀ r ∈ Finset.range k,
      (Nat.choose (2 * k) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) = 1 := by
    intro r hr
    have hlt : 2 * r ≤ 2 * k := by have := Finset.mem_range.mp hr; omega
    have hpos : (0 : ℝ) < (Nat.choose (2 * k) (2 * r) : ℝ) := by
      exact_mod_cast Nat.choose_pos hlt
    exact div_self (ne_of_gt hpos)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

lemma kappaTB_antitone {k d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : kappaTB k d₂ ≤ kappaTB k d₁ := by
  unfold kappaTB
  have h1 : ∑ r ∈ Finset.range k,
      (Nat.choose (2 * k - d₂) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) ≤
      ∑ r ∈ Finset.range k,
      (Nat.choose (2 * k - d₁) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) := by
    refine Finset.sum_le_sum fun r _ => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.choose_le_choose (2 * r) (by omega)
  have h2 : (if d₂ = 0 then (1 : ℝ) / (2 * (k : ℝ) + 1) else 0) ≤
      (if d₁ = 0 then (1 : ℝ) / (2 * (k : ℝ) + 1) else 0) := by
    split_ifs with h20 h10
    · exact le_rfl
    · omega
    · positivity
    · exact le_rfl
  have hcoef : (0 : ℝ) ≤ 2 / (2 * (k : ℝ) + 1) := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hcoef]

/-- Exact closed-form identity (`Neon #19 (2.2)`): for all `k ≥ 1` and `1 ≤ d ≤ 2k`,
    `κ_TB(k; d) = 1 / (d + 1) + A(k, d) / ((2k + 1) * C(2k, d))`. -/
theorem kappaTB_eq_alt {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ 2 * k) :
    kappaTB k d =
      1 / ((d : ℝ) + 1) +
        (tbAlt k d : ℝ) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := by
  have hd0 : d ≠ 0 := by omega
  unfold kappaTB
  simp only [hd0, ↓reduceIte, add_zero]
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * k) d : ℝ) := by
    exact_mod_cast Nat.choose_pos hdk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Extend range `k` to `k + 1` (the `r = k` term vanishes since `2k - d < 2k`).
  have hrange : ∑ r ∈ Finset.range k,
      (Nat.choose (2 * k - d) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) =
      ∑ r ∈ Finset.range (k + 1),
      (Nat.choose (2 * k - d) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : 2 * k - d < 2 * k)]
    simp
  rw [hrange]
  -- Swap binomials: `C(2k - d, 2r) / C(2k, 2r) = C(2k - 2r, d) / C(2k, d)`.
  have hswap : ∀ r ∈ Finset.range (k + 1),
      (Nat.choose (2 * k - d) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ) =
      (Nat.choose (2 * k - 2 * r) d : ℝ) / (Nat.choose (2 * k) d : ℝ) := by
    intro r hr
    have hrk : 2 * r ≤ 2 * k := by have := Finset.mem_range.mp hr; omega
    have hcr_pos : (0 : ℝ) < (Nat.choose (2 * k) (2 * r) : ℝ) := by
      exact_mod_cast Nat.choose_pos hrk
    rw [div_eq_div_iff (ne_of_gt hcr_pos) (ne_of_gt hchoose_pos)]
    exact_mod_cast choose_sub_mul_choose (2 * k) d (2 * r)
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_div]
  -- Re-index `m = k - r` to obtain `tbEvenSum k d`.
  have hrev : ∑ r ∈ Finset.range (k + 1), (Nat.choose (2 * k - 2 * r) d : ℝ) =
      (tbEvenSum k d : ℝ) := by
    unfold tbEvenSum
    rw [Nat.cast_sum]
    refine Finset.sum_nbij' (fun r => k - r) (fun m => k - m)
      (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      (fun r hr => by have := Finset.mem_range.mp hr; omega)
      (fun m hm => by have := Finset.mem_range.mp hm; omega)
      (fun r hr => by
        have := Finset.mem_range.mp hr
        congr 2; omega)
  rw [hrev]
  have h2E : (2 : ℝ) * (tbEvenSum k d : ℝ) =
      (Nat.choose (2 * k + 1) (d + 1) : ℝ) + (tbAlt k d : ℝ) := by
    exact_mod_cast two_mul_tbEvenSum k d
  have habs : ((d : ℝ) + 1) * (Nat.choose (2 * k + 1) (d + 1) : ℝ) =
      (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ) := by
    exact_mod_cast succ_mul_choose_succ (2 * k) d
  have hfrac : (Nat.choose (2 * k + 1) (d + 1) : ℝ) /
      ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) = 1 / ((d : ℝ) + 1) := by
    rw [div_eq_div_iff (ne_of_gt (mul_pos h2k1_pos hchoose_pos)) (ne_of_gt hd1_pos)]
    linarith
  calc
    2 / (2 * (k : ℝ) + 1) * ((tbEvenSum k d : ℝ) / (Nat.choose (2 * k) d : ℝ))
        = (2 * (tbEvenSum k d : ℝ)) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := by
            rw [div_mul_div_comm]
    _ = ((Nat.choose (2 * k + 1) (d + 1) : ℝ) + (tbAlt k d : ℝ)) /
          ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := by rw [h2E]
    _ = (Nat.choose (2 * k + 1) (d + 1) : ℝ) /
          ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ))
        + (tbAlt k d : ℝ) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := add_div _ _ _
    _ = 1 / ((d : ℝ) + 1) +
          (tbAlt k d : ℝ) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := by rw [hfrac]

/-- **Paired Induction Bounds on `A(k, d)` (`Neon #19 Thm 2.1(2)`):**
    For every `k ≥ 1` and `1 ≤ d ≤ k`,
    `((2k + 1 - d) / (4k + 3 - d)) * C(2k + 1, d) ≤ A(k, d) ≤ ((2k + 2 - d) / (4k + 4 - d)) * C(2k + 1, d)`. -/
theorem tbAlt_paired_bounds {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    ((2 * (k : ℝ) + 1 - (d : ℝ)) / (4 * (k : ℝ) + 3 - (d : ℝ))) * (Nat.choose (2 * k + 1) d : ℝ) ≤
      (tbAlt k d : ℝ) ∧
    (tbAlt k d : ℝ) ≤
      ((2 * (k : ℝ) + 2 - (d : ℝ)) / (4 * (k : ℝ) + 4 - (d : ℝ))) * (Nat.choose (2 * k + 1) d : ℝ) := by
  induction d with
  | zero => omega
  | succ d' ih =>
    by_cases hd0 : d' = 0
    · subst hd0
      simp only [Nat.zero_add, Nat.cast_one, tbAlt_one, Nat.choose_one_right, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden1 : (0 : ℝ) < 4 * (k : ℝ) + 3 - 1 := by linarith
      have hden2 : (0 : ℝ) < 4 * (k : ℝ) + 4 - 1 := by linarith
      constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ hden1]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ hden2]; nlinarith
    · have hd1' : 1 ≤ d' := by omega
      have hdk' : d' ≤ k := by omega
      obtain ⟨hlo_prev, hhi_prev⟩ := ih hd1' hdk'
      have hrec : (2 : ℝ) * (tbAlt k (d' + 1) : ℝ) + (tbAlt k d' : ℝ) =
          (Nat.choose (2 * k + 1) (d' + 1) : ℝ) := by
        exact_mod_cast tbAlt_recurrence k d'
      have habs : ((d' : ℝ) + 1) * (Nat.choose (2 * k + 1) (d' + 1) : ℝ) =
          (2 * (k : ℝ) + 1 - (d' : ℝ)) * (Nat.choose (2 * k + 1) d' : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (2 * k + 1) d'
        have hcast : ((Nat.choose (2 * k + 1) (d' + 1) * (d' + 1) : ℕ) : ℝ) =
            ((Nat.choose (2 * k + 1) d' * (2 * k + 1 - d') : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsub : ((2 * k + 1 - d' : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (d' : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        push_cast [hsub] at hcast
        linarith
      have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd'r : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd1'
      have hle_r : (d' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hdk
      have hC_pos : (0 : ℝ) < (Nat.choose (2 * k + 1) (d' + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d' + 1 ≤ 2 * k + 1)
      have h2k1d_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 - (d' : ℝ) := by linarith
      have hCprev_eq : (Nat.choose (2 * k + 1) d' : ℝ) =
          (((d' : ℝ) + 1) / (2 * (k : ℝ) + 1 - (d' : ℝ))) *
            (Nat.choose (2 * k + 1) (d' + 1) : ℝ) := by
        field_simp [ne_of_gt h2k1d_pos]
        linarith
      rw [hCprev_eq] at hlo_prev hhi_prev
      set C := (Nat.choose (2 * k + 1) (d' + 1) : ℝ)
      have hd_cast : ((d' + 1 : ℕ) : ℝ) = (d' : ℝ) + 1 := by push_cast; rfl
      rw [hd_cast]
      constructor
      · -- Lower bound for `d' + 1`:
        have hdenA : (0 : ℝ) < 4 * (k : ℝ) + 4 - (d' : ℝ) := by linarith
        have hdenB : (0 : ℝ) < 4 * (k : ℝ) + 3 - ((d' : ℝ) + 1) := by linarith
        have hAD_pos : (0 : ℝ) < (4 * (k : ℝ) + 4 - (d' : ℝ)) * (2 * (k : ℝ) + 1 - (d' : ℝ)) :=
          mul_pos hdenA h2k1d_pos
        have hcoef_ge :
            (2 * (k : ℝ) + 1 - ((d' : ℝ) + 1)) / (4 * (k : ℝ) + 3 - ((d' : ℝ) + 1)) ≤
            (1 - ((2 * (k : ℝ) + 2 - (d' : ℝ)) / (4 * (k : ℝ) + 4 - (d' : ℝ))) *
              (((d' : ℝ) + 1) / (2 * (k : ℝ) + 1 - (d' : ℝ)))) / 2 := by
          rw [div_mul_div_comm, one_sub_div (ne_of_gt hAD_pos), div_div,
            div_le_div_iff₀ hdenB (mul_pos hAD_pos (by norm_num : (0 : ℝ) < 2))]
          have hgap : (0 : ℝ) ≤ 4 * (k : ℝ) + 2 - 3 * (d' : ℝ) := by linarith
          have hid :
              ((4 * (k : ℝ) + 4 - (d' : ℝ)) * (2 * (k : ℝ) + 1 - (d' : ℝ)) -
                (2 * (k : ℝ) + 2 - (d' : ℝ)) * ((d' : ℝ) + 1)) *
                (4 * (k : ℝ) + 3 - ((d' : ℝ) + 1)) -
              (2 * (k : ℝ) + 1 - ((d' : ℝ) + 1)) *
                ((4 * (k : ℝ) + 4 - (d' : ℝ)) * (2 * (k : ℝ) + 1 - (d' : ℝ)) * 2) =
              2 * ((k : ℝ) + 1) * (4 * (k : ℝ) + 2 - 3 * (d' : ℝ)) := by ring
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcoef_ge (le_of_lt hC_pos)
        linarith
      · -- Upper bound for `d' + 1` (exact algebraic identity!):
        have hden1 : (0 : ℝ) < 4 * (k : ℝ) + 3 - (d' : ℝ) := by linarith
        have hden2 : (0 : ℝ) < 4 * (k : ℝ) + 4 - ((d' : ℝ) + 1) := by linarith
        have h1D_pos : (0 : ℝ) < (4 * (k : ℝ) + 3 - (d' : ℝ)) * (2 * (k : ℝ) + 1 - (d' : ℝ)) :=
          mul_pos hden1 h2k1d_pos
        have hcoef_eq :
            (1 - ((2 * (k : ℝ) + 1 - (d' : ℝ)) / (4 * (k : ℝ) + 3 - (d' : ℝ))) *
              (((d' : ℝ) + 1) / (2 * (k : ℝ) + 1 - (d' : ℝ)))) / 2 =
            (2 * (k : ℝ) + 2 - ((d' : ℝ) + 1)) / (4 * (k : ℝ) + 4 - ((d' : ℝ) + 1)) := by
          rw [div_mul_div_comm, one_sub_div (ne_of_gt h1D_pos), div_div,
            div_eq_div_iff (ne_of_gt (mul_pos h1D_pos (by norm_num : (0 : ℝ) < 2)))
              (ne_of_gt hden2)]
          ring
        have hstep : (tbAlt k (d' + 1) : ℝ) ≤
            ((1 - ((2 * (k : ℝ) + 1 - (d' : ℝ)) / (4 * (k : ℝ) + 3 - (d' : ℝ))) *
              (((d' : ℝ) + 1) / (2 * (k : ℝ) + 1 - (d' : ℝ)))) / 2) * C := by
          linarith
        rwa [hcoef_eq] at hstep

/-- **Headline Pointwise `TB_{2k+1}` Coverage Floor (`Neon #19 Thm 2.1(2)` eq. (2.3)):**
    For EVERY `k ≥ 1` and `1 ≤ d_v ≤ k`,
    `1 / (d_v + 1) + 1 / (4k + 3 - d_v) ≤ κ_TB(k; d_v)`. -/
theorem kappa_TB_pointwise {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    1 / ((d : ℝ) + 1) + 1 / (4 * (k : ℝ) + 3 - (d : ℝ)) ≤ kappaTB k d := by
  rw [kappaTB_eq_alt hk hd1 (by omega)]
  have hlo := (tbAlt_paired_bounds hk hd1 hdk).1
  have habs : (2 * (k : ℝ) + 1 - (d : ℝ)) * (Nat.choose (2 * k + 1) d : ℝ) =
      (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ) := by
    have hnat := sub_mul_choose_succ (2 * k) d
    have hcast : (((2 * k + 1 - d) * Nat.choose (2 * k + 1) d : ℕ) : ℝ) =
        (((2 * k + 1) * Nat.choose (2 * k) d : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((2 * k + 1 - d : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (d : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    push_cast [hsub] at hcast
    exact hcast
  have hden_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : d ≤ 2 * k))
  have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) + 3 - (d : ℝ) := by
    have : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hterm : 1 / (4 * (k : ℝ) + 3 - (d : ℝ)) ≤
      (tbAlt k d : ℝ) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) d : ℝ)) := by
    rw [le_div_iff₀ hden_pos, ← habs]
    have hmul : 1 / (4 * (k : ℝ) + 3 - (d : ℝ)) *
        ((2 * (k : ℝ) + 1 - (d : ℝ)) * (Nat.choose (2 * k + 1) d : ℝ)) =
        ((2 * (k : ℝ) + 1 - (d : ℝ)) / (4 * (k : ℝ) + 3 - (d : ℝ))) *
          (Nat.choose (2 * k + 1) d : ℝ) := by ring
    linarith
  linarith

/-- **Headline Uniform `TB` Coverage Floor (`Neon #19 Thm 2.1(2)` eq. (2.4)):**
    For ALL `d ≥ 2`, `4 / (3 * d) ≤ κ_TB(d - 1; d - 1)`. -/
theorem kappa_TB_uniform {d : ℕ} (hd : 2 ≤ d) :
    4 / (3 * (d : ℝ)) ≤ kappaTB (d - 1) (d - 1) := by
  have hk : 1 ≤ d - 1 := by omega
  have hpt := kappa_TB_pointwise (k := d - 1) (d := d - 1) hk hk le_rfl
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast] at hpt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have heq : 1 / ((d : ℝ) - 1 + 1) + 1 / (4 * ((d : ℝ) - 1) + 3 - ((d : ℝ) - 1)) =
      4 / (3 * (d : ℝ)) := by
    rw [show (d : ℝ) - 1 + 1 = (d : ℝ) by ring,
      show 4 * ((d : ℝ) - 1) + 3 - ((d : ℝ) - 1) = 3 * (d : ℝ) by ring,
      div_add_div _ _ (ne_of_gt hd_pos) (ne_of_gt (by linarith : (0 : ℝ) < 3 * (d : ℝ))),
      div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
    ring
  linarith

/-- Upper bound `κ_TB(k; k) ≤ 1/2` for all `k ≥ 2` (so `1 - κ_TB(k; k) ≥ 1/2` for ISP!). -/
lemma kappaTB_diag_le_half {k : ℕ} (hk : 2 ≤ k) : kappaTB k k ≤ 1 / 2 := by
  rw [kappaTB_eq_alt (by omega) (by omega) (by omega)]
  have hhi := (tbAlt_paired_bounds (k := k) (d := k) (by omega) (by omega) le_rfl).2
  have habs : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
      (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    have hnat := sub_mul_choose_succ (2 * k) k
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) :=
    mul_pos (by linarith) (by exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k))
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) + 4 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hterm : (tbAlt k k : ℝ) / ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) ≤
      ((k : ℝ) + 2) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 4)) := by
    rw [div_le_iff₀ hden_pos, ← habs]
    have halg : ((k : ℝ) + 2) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 4)) *
        (((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ)) =
        ((2 * (k : ℝ) + 2 - (k : ℝ)) / (4 * (k : ℝ) + 4 - (k : ℝ))) *
          (Nat.choose (2 * k + 1) k : ℝ) := by
      rw [show 2 * (k : ℝ) + 2 - (k : ℝ) = (k : ℝ) + 2 by ring,
        show 4 * (k : ℝ) + 4 - (k : ℝ) = 3 * (k : ℝ) + 4 by ring,
        div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (ne_of_gt (mul_pos hk1 h3k4)) (ne_of_gt h3k4)]
      ring
    linarith
  have hbound : 1 / ((k : ℝ) + 1) + ((k : ℝ) + 2) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 4)) ≤ 1 / 2 := by
    rw [div_add_div _ _ (ne_of_gt hk1) (ne_of_gt (mul_pos hk1 h3k4)),
      div_le_div_iff₀ (mul_pos hk1 (mul_pos hk1 h3k4)) (by norm_num : (0 : ℝ) < 2)]
    have hid :
        1 * (((k : ℝ) + 1) * (((k : ℝ) + 1) * (3 * (k : ℝ) + 4))) -
        (1 * (((k : ℝ) + 1) * (3 * (k : ℝ) + 4)) + ((k : ℝ) + 1) * ((k : ℝ) + 2)) * 2 =
        ((k : ℝ) + 1) * (3 * (k : ℝ) ^ 2 - (k : ℝ) - 8) := by ring
    have hpoly : 0 ≤ ((k : ℝ) + 1) * (3 * (k : ℝ) ^ 2 - (k : ℝ) - 8) :=
      mul_nonneg (le_of_lt hk1) (by nlinarith)
    linarith
  linarith

/-- Exact rational evaluations of `κ_TB(3; d)` for `d ∈ {0, 1, 2, 3}` (`TB_7`, used for `Δ⁻ ≤ 4, 5`). -/
lemma kappaTB_three_three : kappaTB 3 3 = 12 / 35 := by
  unfold kappaTB
  norm_num [Finset.sum_range_succ, Nat.choose]

lemma kappaTB_three_two : kappaTB 3 2 = 44 / 105 := by
  unfold kappaTB
  norm_num [Finset.sum_range_succ, Nat.choose]

lemma kappaTB_three_one : kappaTB 3 1 = 4 / 7 := by
  unfold kappaTB
  norm_num [Finset.sum_range_succ, Nat.choose]

lemma kappaTB_three_zero : kappaTB 3 0 = 1 :=
  kappaTB_zero 3

end AlternatingRecurrence

/-! ## Section 2: `TB_{2k+1}` Constructive Hereditary-KP Chain & Exact Permutation Probability (Digons Allowed!) -/

section TBChain

variable {V : Type*}

/-- Transport of Richardson's bipartite kernel-perfection (digons allowed!) from `Coverage`
    to `HoleRotation.Digraph`. -/
theorem isKernelPerfect_of_bipartite [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) {A B : Finset V}
    (hA : D.IsIndep A) (hB : D.IsIndep B) :
    D.IsKernelPerfect (A ∪ B) := by
  have hKP_cov : (hrToCov D).IsKP (A ∪ B) :=
    (hrToCov D).isKP_of_bipartite
      ((hrToCov_isIndep_iff D A).mpr hA) ((hrToCov_isIndep_iff D B).mpr hB)
  intro U hU
  obtain ⟨K, hKU, hKI, hKC⟩ := hKP_cov U hU
  refine ⟨K, hKU, (hrToCov_isIndep_iff D K).mp hKI, fun u hu => ?_⟩
  have hmem := hKC hu
  rw [Coverage.Digraph.mem_closedIn] at hmem
  exact D.mem_closedInOn.mpr ⟨hu, hmem⟩

/-- **Zero-Entering Hereditary-KP Gluing Lemma (Digons Allowed!):**
    If `P` and `L` are both hereditarily kernel-perfect and there are ZERO arcs from `P` into `L`
    (even when digons exist elsewhere!), then `P ∪ L` is hereditarily kernel-perfect. -/
theorem isKernelPerfect_union_of_no_arcs_into [DecidableEq V]
    (D : HoleRotation.Digraph V) {P L : Finset V}
    (hP : D.IsKernelPerfect P) (hL : D.IsKernelPerfect L)
    (hno : ∀ u ∈ P, ∀ v ∈ L, ¬ D.adj u v) :
    D.IsKernelPerfect (P ∪ L) := by
  intro W hW
  let W₁ : Finset V := W ∩ P
  let W₂ : Finset V := W \ P
  have hW₁_P : W₁ ⊆ P := Finset.inter_subset_right
  have hW₂_L : W₂ ⊆ L := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvNotP⟩
    exact (Finset.mem_union.mp (hW hvW)).resolve_left hvNotP
  obtain ⟨K₁, hK₁_W₁, hK₁_ind, hK₁_abs⟩ := hP W₁ hW₁_P
  let W₂' : Finset V := W₂.filter (fun v => ∀ u ∈ K₁, ¬ D.adj v u)
  obtain ⟨K₂, hK₂_W₂', hK₂_ind, hK₂_abs⟩ := hL W₂' ((Finset.filter_subset _ W₂).trans hW₂_L)
  have hK₁_W : K₁ ⊆ W := hK₁_W₁.trans Finset.inter_subset_left
  have hK₁_P : K₁ ⊆ P := hK₁_W₁.trans hW₁_P
  have hK₂_W₂ : K₂ ⊆ W₂ := hK₂_W₂'.trans (Finset.filter_subset _ W₂)
  have hK₂_W : K₂ ⊆ W := hK₂_W₂.trans Finset.sdiff_subset
  have hK₂_L : K₂ ⊆ L := hK₂_W₂.trans hW₂_L
  refine ⟨K₁ ∪ K₂, Finset.union_subset hK₁_W hK₂_W, ?_, ?_⟩
  · intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hK₁_ind u hu1 v hv1 hadj
    · exact hno u (hK₁_P hu1) v (hK₂_L hv2) hadj
    · exact (Finset.mem_filter.mp (hK₂_W₂' hu2)).2 v hv1 hadj
    · exact hK₂_ind u hu2 v hv2 hadj
  · intro w hw
    by_cases hwP : w ∈ P
    · have hw1 : w ∈ W₁ := Finset.mem_inter.mpr ⟨hw, hwP⟩
      exact D.closedInOn_mono Finset.inter_subset_left Finset.subset_union_left (hK₁_abs hw1)
    · have hw2 : w ∈ W₂ := Finset.mem_sdiff.mpr ⟨hw, hwP⟩
      by_cases hex : ∃ u ∈ K₁, D.adj w u
      · rcases hex with ⟨u, huK₁, hwu⟩
        exact D.mem_closedInOn.mpr ⟨hw, Or.inr ⟨u, Finset.mem_union_left K₂ huK₁, hwu⟩⟩
      · push Not at hex
        have hw2' : w ∈ W₂' := Finset.mem_filter.mpr ⟨hw2, hex⟩
        exact D.closedInOn_mono ((Finset.filter_subset _ W₂).trans Finset.sdiff_subset)
          Finset.subset_union_right (hK₂_abs hw2')

/-- **`2k`-Degenerate Proper `(2k + 1)`-Coloring of the Total Underlying Graph `U(D[T])`
    (Digons Allowed, Unbounded `Δ⁺`!):**
    If every vertex `v ∈ T` has `D.inDegOn T v ≤ k`, then `T` has a proper `(2k + 1)`-coloring
    into true independent sets (forbidding arcs in BOTH directions between same-colored vertices). -/
theorem exists_proper_coloring_of_inDegOn_le [DecidableEq V]
    (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ k) :
    ∃ col : V → Fin (2 * k + 1), ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hT : T.Nonempty
    · -- Average undirected degree is `≤ 2k`, so some `v₀ ∈ T` has `totDegOn T v₀ ≤ 2k`.
      have hsum_le : ∑ v ∈ T, D.totDegOn T v ≤ 2 * k * T.card := by
        have h1 : ∑ v ∈ T, D.totDegOn T v ≤ ∑ v ∈ T, (D.outDegOn T v + D.inDegOn T v) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn
            HoleRotation.Digraph.inDegOn
          rw [D.undirNbrsOn_eq_union T v]
          convert Finset.card_union_le (D.outNbrsOn T v) (D.inNbrsOn T v)
        rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn T] at h1
        have h2 : ∑ v ∈ T, D.inDegOn T v ≤ ∑ _v ∈ T, k := Finset.sum_le_sum fun v hv => hΔ v hv
        rw [Finset.sum_const, smul_eq_mul] at h2
        nlinarith
      have hex_v0 : ∃ v₀ ∈ T, D.totDegOn T v₀ ≤ 2 * k := by
        by_contra hnone
        push Not at hnone
        have hge : ∑ _v ∈ T, (2 * k + 1) ≤ ∑ v ∈ T, D.totDegOn T v :=
          Finset.sum_le_sum fun v hv => hnone v hv
        rw [Finset.sum_const, smul_eq_mul] at hge
        have hpos : 0 < T.card := Finset.card_pos.mpr hT
        nlinarith
      rcases hex_v0 with ⟨v₀, hv₀, hdeg_v0⟩
      let T' : Finset V := T.erase v₀
      have hT'_lt : T'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv₀
      have hΔ' : ∀ v ∈ T', D.inDegOn T' v ≤ k := fun v hv =>
        (D.inDegOn_mono (Finset.erase_subset v₀ T) v).trans (hΔ v (Finset.erase_subset v₀ T hv))
      obtain ⟨col', hcol'⟩ := ih T'.card hT'_lt T' hΔ' rfl
      let used : Finset (Fin (2 * k + 1)) := (D.undirNbrsOn T v₀).image col'
      have hused_lt : used.card < (Finset.univ : Finset (Fin (2 * k + 1))).card := by
        calc
          used.card ≤ (D.undirNbrsOn T v₀).card := Finset.card_image_le
          _ = D.totDegOn T v₀ := rfl
          _ ≤ 2 * k := hdeg_v0
          _ < 2 * k + 1 := by omega
          _ = (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp
      obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let col : V → Fin (2 * k + 1) := Function.update col' v₀ c₀
      refine ⟨col, fun u hu v hv hadj => ?_⟩
      by_cases hu0 : u = v₀
      · subst hu0
        have hv_ne : v ≠ u := fun h => D.loopless u (h ▸ hadj)
        simp only [col, Function.update_self, Function.update_of_ne hv_ne]
        intro heq
        apply hc₀_not
        exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hv, Or.inl hadj⟩, heq.symm⟩
      · by_cases hv0 : v = v₀
        · subst hv0
          simp only [col, Function.update_self, Function.update_of_ne hu0]
          intro heq
          apply hc₀_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨hu, Or.inr hadj⟩, heq⟩
        · simp only [col, Function.update_of_ne hu0, Function.update_of_ne hv0]
          exact hcol' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) hadj
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨fun _ => ⟨0, by omega⟩, fun _ hu => False.elim (Finset.notMem_empty _ hu)⟩

/-- Recursive prefix `⋃_{s < r} L_s(π)` of the Total-Bipartite Zero-Entering Chain `TB_{2k+1}`
    (`Neon #19 (2.1)`). -/
noncomputable def tbUnion [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) : ℕ → Finset V
  | 0 => ∅
  | r + 1 =>
    let prev := tbUnion D T k col π r
    let cur := (T.filter (fun v => (π.symm (col v)).val / 2 = r)).filter
      (fun v => ∀ u ∈ prev, ¬ D.adj u v)
    prev ∪ cur

/-- Full Total-Bipartite Zero-Entering Chain output `Q(π) = ⋃_{r=0}^k L_r(π)`. -/
noncomputable def tbSet [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) : Finset V :=
  tbUnion D T k col π (k + 1)

lemma tbUnion_subset [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) :
    ∀ r : ℕ, tbUnion D T k col π r ⊆ T
  | 0 => Finset.empty_subset T
  | r + 1 => Finset.union_subset (tbUnion_subset D T k col π r)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

lemma tbUnion_mono [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    tbUnion D T k col π r₁ ⊆ tbUnion D T k col π r₂ := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma tbUnion_block_lt [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) :
    ∀ (r : ℕ) {v : V}, v ∈ tbUnion D T k col π r → (π.symm (col v)).val / 2 < r
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | r + 1, v, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (tbUnion_block_lt D T k col π r hprev)
    · have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2
      omega

private lemma tbUnion_succ_decomp [DecidableEq V] (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1))) (r : ℕ) :
    ∃ cur : Finset V,
      tbUnion D T k col π (r + 1) = tbUnion D T k col π r ∪ cur ∧
      cur ⊆ T.filter (fun v => (π.symm (col v)).val / 2 = r) ∧
      (∀ u ∈ tbUnion D T k col π r, ∀ v ∈ cur, ¬ D.adj u v) :=
  ⟨_, rfl, Finset.filter_subset _ _, fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu⟩

/-- **Hereditary Kernel-Perfection of `TB_{2k+1}` (Digons Allowed, `Neon #19 Thm 2.1(1)`):**
    For EVERY permutation `π ∈ S_{2k+1}` and ANY proper `(2k + 1)`-coloring `col` of `T`,
    `tbSet D T k col π` is 100% hereditarily kernel-perfect even with arbitrary digons! -/
theorem tbSet_isKernelPerfect [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    {col : V → Fin (2 * k + 1)}
    (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (π : Equiv.Perm (Fin (2 * k + 1))) :
    D.IsKernelPerfect (tbSet D T k col π) := by
  have hcol_ind : ∀ c : Fin (2 * k + 1), D.IsIndep (T.filter (fun v => col v = c)) := by
    intro c u hu v hv hadj
    exact hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hblock_kp : ∀ r : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = r)) := by
    intro r
    by_cases hr : 2 * r + 1 < 2 * k + 1
    · let c₁ := π ⟨2 * r, by omega⟩
      let c₂ := π ⟨2 * r + 1, hr⟩
      have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = r) ⊆
          T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
        have hcases : (π.symm (col v)).val = 2 * r ∨ (π.symm (col v)).val = 2 * r + 1 := by omega
        rcases hcases with h0 | h1
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
          have : π.symm (col v) = ⟨2 * r, by omega⟩ := Fin.ext h0
          dsimp only [c₁]
          rw [← this, Equiv.apply_symm_apply]
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
          have : π.symm (col v) = ⟨2 * r + 1, hr⟩ := Fin.ext h1
          dsimp only [c₂]
          rw [← this, Equiv.apply_symm_apply]
      have hkp_u := isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂)
      exact fun U hU => hkp_u U (hU.trans hsub)
    · by_cases hr2 : 2 * r < 2 * k + 1
      · let c₁ := π ⟨2 * r, hr2⟩
        have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = r) ⊆
            T.filter (fun v => col v = c₁) ∪ ∅ := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
          have hlt := (π.symm (col v)).isLt
          have h0 : (π.symm (col v)).val = 2 * r := by omega
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
          have : π.symm (col v) = ⟨2 * r, hr2⟩ := Fin.ext h0
          dsimp only [c₁]
          rw [← this, Equiv.apply_symm_apply]
        have hkp_u := isKernelPerfect_of_bipartite D (hcol_ind c₁)
          (fun _ h => False.elim (Finset.notMem_empty _ h))
        exact fun U hU => hkp_u U (hU.trans hsub)
      · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = r) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hdiv; have := (π.symm (col v)).isLt; omega
        rw [hemp]
        intro U hU
        rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
          Finset.empty_subset _⟩
  suffices ∀ r : ℕ, D.IsKernelPerfect (tbUnion D T k col π r) from this (k + 1)
  intro r
  induction r with
  | zero =>
    intro U hU
    simp only [tbUnion] at hU
    rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
      Finset.empty_subset _⟩
  | succ r ih =>
    obtain ⟨cur, heq, hsub, hno⟩ := tbUnion_succ_decomp D T k col π r
    rw [heq]
    exact isKernelPerfect_union_of_no_arcs_into D ih (fun U hU => hblock_kp r U (hU.trans hsub)) hno

/-- Sufficient permutation criterion for `v ∈ tbSet D T k col π`. -/
lemma mem_tbSet_of_inNbrs_after [DecidableEq V]
    (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    (col : V → Fin (2 * k + 1)) (π : Equiv.Perm (Fin (2 * k + 1)))
    {v : V} (hv : v ∈ T)
    (hafter : ∀ c ∈ (D.inNbrsOn T v).image col,
      2 * ((π.symm (col v)).val / 2) ≤ (π.symm c).val) :
    v ∈ tbSet D T k col π := by
  let r := (π.symm (col v)).val / 2
  have hr_le : r + 1 ≤ k + 1 := by
    have := (π.symm (col v)).isLt
    omega
  refine tbUnion_mono D T k col π hr_le ?_
  change v ∈ tbUnion D T k col π r ∪
    (T.filter (fun w => (π.symm (col w)).val / 2 = r)).filter
      (fun w => ∀ u ∈ tbUnion D T k col π r, ¬ D.adj u w)
  apply Finset.mem_union_right
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv, rfl⟩, fun u hu hadj => ?_⟩
  have huT : u ∈ T := tbUnion_subset D T k col π r hu
  have hc_mem : col u ∈ (D.inNbrsOn T v).image col :=
    Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, hadj⟩, rfl⟩
  have hge := hafter (col u) hc_mem
  have hlt := tbUnion_block_lt D T k col π r hu
  omega

/-- Bijection between `{π : Equiv.Perm α // π a = b}` and `Equiv.Perm {x : α // x ≠ a}`. -/
private def permFixEquiv {α : Type*} [DecidableEq α] (a b : α) :
    {π : Equiv.Perm α // π a = b} ≃ Equiv.Perm {x : α // x ≠ a} where
  toFun p :=
    let τ : Equiv.Perm α := Equiv.swap a b * p.1
    have hτa : τ a = a := by simp [τ, p.2]
    { toFun := fun x => ⟨τ x.1, fun h => x.2 (τ.injective (h.trans hτa.symm))⟩
      invFun := fun y => ⟨τ.symm y.1, fun h => y.2 (by
        have := congrArg τ h; simpa [hτa] using this)⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply y.1) }
  invFun σ :=
    let τ : Equiv.Perm α :=
      { toFun := fun x => if hx : x = a then a else (σ ⟨x, hx⟩).1
        invFun := fun y => if hy : y = a then a else (σ.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x = a
          · simp [hx]
          · simp [hx, (σ ⟨x, hx⟩).2]
        right_inv := fun y => by
          by_cases hy : y = a
          · simp [hy]
          · simp [hy, (σ.symm ⟨y, hy⟩).2] }
    ⟨Equiv.swap a b * τ, by simp [τ]⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    by_cases hx : x = a
    · subst hx; simp [p.2]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hx, ↓reduceDIte,
        Equiv.coe_fn_mk, Equiv.swap_apply_self]
  right_inv σ := by
    ext x
    have hx : x.1 ≠ a := x.2
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, hx, ↓reduceDIte]
    rw [Equiv.swap_apply_self]

/-- Exact permutation-counting identity:
    `|{π : Equiv.Perm α | ∀ x ∈ S, π x ∈ T}| = T.card.descFactorial S.card * (|α| - S.card)!`. -/
lemma card_perm_mapsTo {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) :
    (Finset.univ.filter (fun π : Equiv.Perm α => ∀ x ∈ S, π x ∈ T)).card =
      T.card.descFactorial S.card * (Fintype.card α - S.card).factorial := by
  induction hn : S.card generalizing α S T with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS0
    simp [Fintype.card_perm]
  | succ m ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS⟩ := hSne
    let S₀ : Finset α := S.erase a
    have hS₀_card : S₀.card = m := by rw [Finset.card_erase_of_mem haS]; omega
    have hS_eq : insert a S₀ = S := Finset.insert_erase haS
    -- Partition `{π | ∀ x ∈ S, π x ∈ T}` by `b = π a ∈ T`.
    let F : Finset (Equiv.Perm α) := Finset.univ.filter (fun π => ∀ x ∈ S, π x ∈ T)
    let fib (b : α) : Finset (Equiv.Perm α) :=
      Finset.univ.filter (fun π => π a = b ∧ ∀ x ∈ S₀, π x ∈ T)
    have hpart : F = T.biUnion fib := by
      ext π
      simp only [F, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨π a, h a haS, rfl, fun x hx => h x (Finset.erase_subset a S hx)⟩
      · rintro ⟨b, hbT, hπa, hS₀⟩ x hx
        by_cases hxa : x = a
        · rw [hxa, hπa]; exact hbT
        · exact hS₀ x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
    have hdisj : Set.PairwiseDisjoint (↑T : Set α) fib := by
      intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [show (Finset.univ.filter (fun π : Equiv.Perm α => ∀ x ∈ S, π x ∈ T)).card = F.card from rfl,
      hpart, Finset.card_biUnion hdisj]
    -- Each fiber `fib b` (`b ∈ T`) has exact cardinality `(T.card - 1).descFactorial m * (|α| - 1 - m)!`.
    have hfib_card : ∀ b ∈ T,
        (fib b).card = (T.card - 1).descFactorial m * (Fintype.card α - (m + 1)).factorial := by
      intro b hbT
      let α' := {x : α // x ≠ a}
      let S' : Finset α' := Finset.univ.filter (fun x : α' => x.1 ∈ S₀)
      let T' : Finset α' := Finset.univ.filter (fun y : α' => Equiv.swap a b y.1 ∈ T.erase b)
      have hS'_card : S'.card = m := by
        rw [← hS₀_card]
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        exact ⟨⟨x, hxa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      have hT'_card : T'.card = T.card - 1 := by
        rw [← Finset.card_erase_of_mem hbT]
        refine Finset.card_bij (fun y _ => Equiv.swap a b y.1)
          (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun y₁ _ y₂ _ h => Subtype.ext ((Equiv.swap a b).injective h))
          (fun z hz => ?_)
        have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
        have hsw_ne : Equiv.swap a b z ≠ a := by
          intro h
          have := congrArg (Equiv.swap a b) h
          simp at this
          exact hzb this
        exact ⟨⟨Equiv.swap a b z, hsw_ne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩, by simp⟩
      have hα'_card : Fintype.card α' = Fintype.card α - 1 := by
        simp [α']
      -- Biject `fib b` with `{σ : Equiv.Perm α' | ∀ x ∈ S', σ x ∈ T'}` via `permFixEquiv a b`!
      let G' : Finset (Equiv.Perm α') := Finset.univ.filter (fun σ => ∀ x ∈ S', σ x ∈ T')
      have hcard_eq : (fib b).card = G'.card := by
        refine Finset.card_bij
          (fun π hπ => permFixEquiv a b ⟨π, (Finset.mem_filter.mp hπ).2.1⟩)
          (fun π hπ => ?_)
          (fun π₁ hπ₁ π₂ hπ₂ heq => ?_)
          (fun σ hσ => ?_)
        · rcases (Finset.mem_filter.mp hπ).2 with ⟨hπa, hπS⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
          have hxS₀ : x.1 ∈ S₀ := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change Equiv.swap a b (Equiv.swap a b (π x.1)) ∈ T.erase b
          rw [Equiv.swap_apply_self]
          exact Finset.mem_erase.mpr
            ⟨fun h => x.2 (π.injective (h.trans hπa.symm)), hπS x.1 hxS₀⟩
        · have hsub := (permFixEquiv a b).injective heq
          exact congrArg Subtype.val hsub
        · let p := (permFixEquiv a b).symm σ
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, fun x hxS₀ => ?_⟩, ?_⟩
          · have hxa : x ≠ a := (Finset.mem_erase.mp hxS₀).1
            have hx' : (⟨x, hxa⟩ : α') ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS₀⟩
            have hmem := (Finset.mem_filter.mp ((Finset.mem_filter.mp hσ).2 ⟨x, hxa⟩ hx')).2
            have hp_x : p.1 x = Equiv.swap a b (σ ⟨x, hxa⟩).1 := by
              simp [p, permFixEquiv, hxa]
            rw [hp_x]
            exact Finset.erase_subset b T hmem
          · exact (permFixEquiv a b).apply_symm_apply σ
      rw [hcard_eq, ih S' T' hS'_card, hT'_card, hα'_card]
      congr 2
      omega
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, ← mul_assoc]
    congr 1
    cases hTc : T.card with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have hdesc_succ : ∀ t' m' : ℕ, (t' + 1).descFactorial (m' + 1) = (t' + 1) * t'.descFactorial m' := by
        intro t' m'
        induction m' with
        | zero => simp
        | succ m' ihm =>
          rw [Nat.descFactorial_succ (t' + 1) (m' + 1), Nat.descFactorial_succ t' m', ihm,
            show t' + 1 - (m' + 1) = t' - m' by omega]
          ring
      exact (hdesc_succ t m).symm

/-- Exact count of permutations `π` fixing `π p = c₀` and mapping `Bad` into `Good` (`p ∉ Bad`, `c₀ ∉ Good`). -/
lemma card_perm_fix_mapsTo {α : Type*} [Fintype α] [DecidableEq α]
    {p c₀ : α} {Bad Good : Finset α} (hp : p ∉ Bad) (hc₀ : c₀ ∉ Good) :
    (Finset.univ.filter (fun π : Equiv.Perm α => π p = c₀ ∧ ∀ x ∈ Bad, π x ∈ Good)).card =
      Good.card.descFactorial Bad.card * (Fintype.card α - 1 - Bad.card).factorial := by
  let α' := {x : α // x ≠ p}
  let S' : Finset α' := Finset.univ.filter (fun x : α' => x.1 ∈ Bad)
  let T' : Finset α' := Finset.univ.filter (fun y : α' => Equiv.swap p c₀ y.1 ∈ Good)
  have hS'_card : S'.card = Bad.card := by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
    have hxp : x ≠ p := fun h => hp (h ▸ hx)
    exact ⟨⟨x, hxp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hT'_card : T'.card = Good.card := by
    refine Finset.card_bij (fun y _ => Equiv.swap p c₀ y.1)
      (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ h => Subtype.ext ((Equiv.swap p c₀).injective h))
      (fun z hz => ?_)
    have hzc : z ≠ c₀ := fun h => hc₀ (h ▸ hz)
    have hsw_ne : Equiv.swap p c₀ z ≠ p := by
      intro h
      have := congrArg (Equiv.swap p c₀) h
      simp at this
      exact hzc this
    exact ⟨⟨Equiv.swap p c₀ z, hsw_ne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩, by simp⟩
  have hα'_card : Fintype.card α' = Fintype.card α - 1 := by
    simp [α']
  have hcard_eq :
      (Finset.univ.filter (fun π : Equiv.Perm α => π p = c₀ ∧ ∀ x ∈ Bad, π x ∈ Good)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm α' => ∀ x ∈ S', σ x ∈ T')).card := by
    refine Finset.card_bij
      (fun π hπ => permFixEquiv p c₀ ⟨π, (Finset.mem_filter.mp hπ).2.1⟩)
      (fun π hπ => ?_)
      (fun π₁ hπ₁ π₂ hπ₂ heq => congrArg Subtype.val ((permFixEquiv p c₀).injective heq))
      (fun σ hσ => ?_)
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hπB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change Equiv.swap p c₀ (Equiv.swap p c₀ (π x.1)) ∈ Good
      rw [Equiv.swap_apply_self]
      exact hπB x.1 (Finset.mem_filter.mp hx).2
    · let q := (permFixEquiv p c₀).symm σ
      refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, fun x hxB => ?_⟩,
        (permFixEquiv p c₀).apply_symm_apply σ⟩
      have hxp : x ≠ p := fun h => hp (h ▸ hxB)
      have hx' : (⟨x, hxp⟩ : α') ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩
      have hmem := (Finset.mem_filter.mp ((Finset.mem_filter.mp hσ).2 ⟨x, hxp⟩ hx')).2
      have hqx : q.1 x = Equiv.swap p c₀ (σ ⟨x, hxp⟩).1 := by
        simp [q, permFixEquiv, hxp]
      rwa [hqx]
  rw [hcard_eq, card_perm_mapsTo S' T', hT'_card, hS'_card, hα'_card]

/-- **Exact `TB_{2k+1}` Permutation Coverage Probability (`Neon #19 Thm 2.1(1)` eq. (2.2)):**
    Under a uniformly random permutation `π ∈ S_{2k+1}`, every `v ∈ T` enters the hereditarily-KP
    set `tbSet D T k col π` with probability at least `κ_TB(k; d_T⁻(v))`! -/
theorem tbSet_coverage_prob [DecidableEq V]
    (D : HoleRotation.Digraph V) (T : Finset V) (k : ℕ)
    {col : V → Fin (2 * k + 1)}
    (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hv : v ∈ T) :
    kappaTB k (D.inDegOn T v) ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
        v ∈ tbSet D T k col π)).card : ℝ) / ((2 * k + 1).factorial : ℝ) := by
  let c₀ : Fin (2 * k + 1) := col v
  let Cv : Finset (Fin (2 * k + 1)) := (D.inNbrsOn T v).image col
  have hc₀_not_Cv : c₀ ∉ Cv := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
    rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
    exact hproper u huT v hv huv heq
  have hCv_le : Cv.card ≤ D.inDegOn T v := Finset.card_image_le
  let GoodColors : Finset (Fin (2 * k + 1)) := (Finset.univ.erase c₀) \ Cv
  have hGood_card : GoodColors.card = 2 * k - Cv.card := by
    have hCv_sub : Cv ⊆ Finset.univ.erase c₀ := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => hc₀_not_Cv (h ▸ hc), Finset.mem_univ c⟩
    rw [Finset.card_sdiff_of_subset hCv_sub, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hc₀_not_Good : c₀ ∉ GoodColors := fun h =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  -- Define the sufficient event `E`: `∀ c ∈ Cv, 2 * ((π.symm c₀).val / 2) ≤ (π.symm c).val`.
  let E : Finset (Equiv.Perm (Fin (2 * k + 1))) :=
    Finset.univ.filter (fun π => ∀ c ∈ Cv, 2 * ((π.symm c₀).val / 2) ≤ (π.symm c).val)
  have hE_sub : E ⊆ Finset.univ.filter (fun π => v ∈ tbSet D T k col π) := fun π hπ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ π,
      mem_tbSet_of_inNbrs_after D T k col π hv (Finset.mem_filter.mp hπ).2⟩
  -- Partition `E` by `p = π.symm c₀` (equivalently `π p = c₀`).
  let fib (p : Fin (2 * k + 1)) : Finset (Equiv.Perm (Fin (2 * k + 1))) :=
    Finset.univ.filter (fun π =>
      π p = c₀ ∧ ∀ x ∈ Finset.univ.filter (fun z : Fin (2 * k + 1) => z.val < 2 * (p.val / 2)),
        π x ∈ GoodColors)
  have hE_eq : E = Finset.univ.biUnion fib := by
    ext π
    simp only [E, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h
      refine ⟨π.symm c₀, π.apply_symm_apply c₀, fun x hx => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro hπx
        have : x = π.symm c₀ := by rw [← hπx, Equiv.symm_apply_apply]
        rw [this] at hx; omega
      · intro hπx_Cv
        have hge := h (π x) hπx_Cv
        rw [Equiv.symm_apply_apply] at hge
        omega
    · rintro ⟨p, hπp, hGood⟩ c hcCv
      have hp_eq : π.symm c₀ = p := by rw [← hπp, Equiv.symm_apply_apply]
      rw [hp_eq]
      by_contra hlt
      push Not at hlt
      have hmem := hGood (π.symm c) hlt
      rw [Equiv.apply_symm_apply] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 hcCv
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 * k + 1)))) fib := by
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun π h1 h2 =>
      hne (π.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
  have hE_card : E.card = ∑ p : Fin (2 * k + 1), (fib p).card := by
    rw [hE_eq, Finset.card_biUnion hdisj]
  -- Evaluate `(fib p).card / (2k+1)!` for each `p`.
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfib_ratio : ∀ p : Fin (2 * k + 1),
      ((fib p).card : ℝ) / ((2 * k + 1).factorial : ℝ) =
        (1 / (2 * (k : ℝ) + 1)) *
          ((Nat.choose (2 * k - Cv.card) (2 * (p.val / 2)) : ℝ) /
            (Nat.choose (2 * k) (2 * (p.val / 2)) : ℝ)) := by
    intro p
    let m := 2 * (p.val / 2)
    let Bad : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun z => z.val < m)
    have hp_not_Bad : p ∉ Bad := by simp [Bad, m]; omega
    have hBad_card : Bad.card = m := by
      have hm_le : m ≤ 2 * k + 1 := by have := p.isLt; omega
      have hbij : Bad.card = (Finset.range m).card := by
        refine Finset.card_bij (fun z _ => z.val)
          (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hfc := card_perm_fix_mapsTo (p := p) (c₀ := c₀) (Bad := Bad) (Good := GoodColors)
      hp_not_Bad hc₀_not_Good
    rw [Fintype.card_fin, Nat.add_sub_cancel, hGood_card, hBad_card] at hfc
    have hm_le2k : m ≤ 2 * k := by have := p.isLt; omega
    have hdesc : (2 * k - Cv.card).descFactorial m = m.factorial * Nat.choose (2 * k - Cv.card) m :=
      Nat.descFactorial_eq_factorial_mul_choose (2 * k - Cv.card) m
    have h2k_fac : (2 * k).factorial = Nat.choose (2 * k) m * m.factorial * (2 * k - m).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hm_le2k).symm
    have h2k1_fac : (2 * k + 1).factorial = (2 * k + 1) * (2 * k).factorial :=
      Nat.factorial_succ (2 * k)
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * k) m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le2k
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h2kmf_pos : (0 : ℝ) < ((2 * k - m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hfc_r : ((fib p).card : ℝ) =
        (m.factorial : ℝ) * (Nat.choose (2 * k - Cv.card) m : ℝ) * ((2 * k - m).factorial : ℝ) := by
      have : (fib p).card = m.factorial * Nat.choose (2 * k - Cv.card) m * (2 * k - m).factorial := by
        simpa [fib, Bad, m, hdesc] using hfc
      exact_mod_cast this
    have h2k1_r : ((2 * k + 1).factorial : ℝ) =
        (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) m : ℝ) * (m.factorial : ℝ) * ((2 * k - m).factorial : ℝ) := by
      have : (2 * k + 1).factorial = (2 * k + 1) * (Nat.choose (2 * k) m * m.factorial * (2 * k - m).factorial) := by
        rw [h2k1_fac, h2k_fac]
      have hcast : ((2 * k + 1).factorial : ℝ) =
          (((2 * k + 1) * (Nat.choose (2 * k) m * m.factorial * (2 * k - m).factorial) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast
      linarith
    rw [hfc_r, h2k1_r]
    change (m.factorial : ℝ) * (Nat.choose (2 * k - Cv.card) m : ℝ) * ((2 * k - m).factorial : ℝ) /
        ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) m : ℝ) * (m.factorial : ℝ) *
          ((2 * k - m).factorial : ℝ)) =
      1 / (2 * (k : ℝ) + 1) * ((Nat.choose (2 * k - Cv.card) m : ℝ) / (Nat.choose (2 * k) m : ℝ))
    rw [div_mul_div_comm, div_eq_div_iff
      (ne_of_gt (mul_pos (mul_pos (mul_pos h2k1_pos hch_pos) hmf_pos) h2kmf_pos))
      (ne_of_gt (mul_pos h2k1_pos hch_pos))]
    ring
  -- Sum over `p : Fin (2 * k + 1)` to match `kappaTB k Cv.card` identically!
  have hE_prob : (E.card : ℝ) / ((2 * k + 1).factorial : ℝ) = kappaTB k Cv.card := by
    rw [hE_card, Nat.cast_sum, Finset.sum_div]
    simp_rw [hfib_ratio]
    -- Split `Fin (2k + 1)` into `Fin.last (2k)` and `{p | p.val < 2k}` (paired into `2r` and `2r + 1`)!
    have hsum_fin : ∀ f : ℕ → ℝ,
        ∑ p : Fin (2 * k + 1), f (p.val / 2) =
          (2 * ∑ r ∈ Finset.range k, f r) + f k := by
      intro f
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i / 2)) (2 * k + 1), Finset.sum_range_succ]
      have hlast : 2 * k / 2 = k := by omega
      rw [hlast]
      congr 1
      suffices ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), f (i / 2) = 2 * ∑ r ∈ Finset.range n, f r from
        this k
      intro n
      induction n with
      | zero => simp
      | succ n' ih =>
        rw [show 2 * (n' + 1) = (2 * n' + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : (2 * n' + 1) / 2 = n' := by omega
        have h2 : 2 * n' / 2 = n' := by omega
        rw [h1, h2]
        ring
    let f : ℕ → ℝ := fun r =>
      (1 / (2 * (k : ℝ) + 1)) *
        ((Nat.choose (2 * k - Cv.card) (2 * r) : ℝ) / (Nat.choose (2 * k) (2 * r) : ℝ))
    have hrew := hsum_fin f
    change ∑ p : Fin (2 * k + 1), f (p.val / 2) = _
    rw [hrew]
    unfold kappaTB
    simp only [f, ← Finset.mul_sum]
    have htail : (1 / (2 * (k : ℝ) + 1)) *
        ((Nat.choose (2 * k - Cv.card) (2 * k) : ℝ) / (Nat.choose (2 * k) (2 * k) : ℝ)) =
        if Cv.card = 0 then 1 / (2 * (k : ℝ) + 1) else 0 := by
      by_cases h0 : Cv.card = 0
      · simp [h0]
      · have hlt : 2 * k - Cv.card < 2 * k := by
          have : Cv.card ≤ 2 * k := by
            have := Finset.card_le_card (show Cv ⊆ Finset.univ.erase c₀ from fun c hc =>
              Finset.mem_erase.mpr ⟨fun h => hc₀_not_Cv (h ▸ hc), Finset.mem_univ c⟩)
            rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin] at this
            omega
          omega
        simp [h0, Nat.choose_eq_zero_of_lt hlt]
    rw [htail]
    ring
  calc
    kappaTB k (D.inDegOn T v) ≤ kappaTB k Cv.card := kappaTB_antitone hCv_le
    _ = (E.card : ℝ) / ((2 * k + 1).factorial : ℝ) := hE_prob.symm
    _ ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
          v ∈ tbSet D T k col π)).card : ℝ) / ((2 * k + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hE_sub) (le_of_lt hfac_pos)

end TBChain

/-! ## Section 3: Weighted `v_QK`, `Δ⁻ ≤ 4 ⇒ v_QK ≤ 23/35`, `Δ⁻ ≤ 5 ⇒ 105 q₂ ≤ 58 n`, & Non-Asymptotic `1 - 4/(d + 7)` -/

section WeightedAndUnweightedBounds

variable {V : Type*} [Fintype V]

/-- **Weighted `TB_{2k+1}` Membership Distribution (All `d ≥ 2`, Digons Allowed, Unbounded `Δ⁺`):**
    For every sink-free digraph `D` with `Δ⁻(D) ≤ d` (`d ≥ 2`), there exists a probability
    distribution over classical 2-QKs assigning marginal load `≤ max (1/2) (1 - κ_TB(d-1; d-1))`
    to every vertex. -/
theorem weighted_es_qk_tb_dist_all (D : HoleRotation.Digraph V) {d : ℕ} (hd : 2 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) :
    let c : ℝ := max (1 / 2) (1 - kappaTB (d - 1) (d - 1))
    ∃ μ : Finset V → ℝ, HoleRotation.Digraph.IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ c := by
  intro c
  let k : ℕ := d - 1
  have hk1 : 1 ≤ k := by omega
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) (le_max_left _ _) (fun S hS => ?_)
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  -- 1-slot-burning on FULL in-degree (digons allowed!): `D.inDegOn T y ≤ d - 1 = k`.
  have hT_inDeg : ∀ y ∈ T, D.inDegOn T y ≤ k := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with hus | huT
      · rw [hus]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex s⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
    have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy : (D.inNbrs (ex s)).card ≤ d := hΔ (ex s)
    unfold HoleRotation.Digraph.inDegOn
    omega
  obtain ⟨col, hproper⟩ := exists_proper_coloring_of_inDegOn_le D T k hT_inDeg
  have hex_Q : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        Disjoint Q (D.inNbrsSet (tbSet D T k col π) \ tbSet D T k col π) := fun π => by
    obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma (tbSet D T k col π)
      (tbSet_isKernelPerfect D T k hproper π)
    exact ⟨Q, hQ, hdisj⟩
  choose Qof hQof_qk hQof_disj using hex_Q
  let N : ℝ := ((2 * k + 1).factorial : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.factorial_pos (2 * k + 1)
  let ν : Finset V → ℝ := fun Q =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)).card : ℝ) / N
  have hν_prob : HoleRotation.Digraph.IsProbDist (D.qkFinset 2) ν := by
    refine ⟨fun Q _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), fun Q hQ => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQof_qk π))
      simp [ν, hemp]
    · have hpart : (D.qkFinset 2).biUnion
          (fun Q => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)) =
          Finset.univ := by
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨Qof π, D.mem_qkFinset.mpr (hQof_qk π), rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
          (fun Q => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)) := by
        intro Q₁ _ Q₂ _ hne
        exact Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_cards : ∑ Q ∈ D.qkFinset 2,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)).card =
          (2 * k + 1).factorial := by
        rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      calc
        ∑ Q ∈ D.qkFinset 2, ν Q
            = ((∑ Q ∈ D.qkFinset 2,
                (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)).card : ℕ) : ℝ) / N := by
                  simp only [ν, ← Finset.sum_div, Nat.cast_sum]
        _ = N / N := by rw [hsum_cards]
        _ = 1 := div_self (ne_of_gt hN_pos)
  refine ⟨ν, hν_prob, fun s hsS => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => s ∈ Qof π)).card : ℝ) / N := by
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => s ∈ Qof π) := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Q, ⟨_, hsQ⟩, rfl⟩; exact hsQ
      · intro hsQ; exact ⟨Qof π, ⟨D.mem_qkFinset.mpr (hQof_qk π), hsQ⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)))
        (fun Q => Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => Qof π = Q)) := by
      intro Q₁ _ Q₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    rw [← Nat.cast_sum]
    exact_mod_cast hcard
  -- Whenever `ex s ∈ tbSet D T k col π`, we have `s ∉ Qof π`!
  have hdisj_perm : Disjoint
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => s ∈ Qof π))
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => ex s ∈ tbSet D T k col π)) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hsQ : s ∈ Qof π := (Finset.mem_filter.mp h1).2
    have hex_tb : ex s ∈ tbSet D T k col π := (Finset.mem_filter.mp h2).2
    have hs_not_tb : s ∉ tbSet D T k col π := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (tbUnion_subset D T k col π (k + 1) h)
    have hs_in_diff : s ∈ D.inNbrsSet (tbSet D T k col π) \ tbSet D T k col π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hex_tb, hex s⟩⟩,
        hs_not_tb⟩
    exact Finset.disjoint_left.mp (hQof_disj π) hsQ hs_in_diff
  have hcard_sum :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => s ∈ Qof π)).card +
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) => ex s ∈ tbSet D T k col π)).card ≤
      (2 * k + 1).factorial := by
    rw [← Finset.card_union_of_disjoint hdisj_perm]
    calc
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = (2 * k + 1).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hcov_s : kappaTB k k ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
        ex s ∈ tbSet D T k col π)).card : ℝ) / N := by
    have hexT : ex s ∈ T := Finset.mem_image_of_mem ex hsS
    exact (kappaTB_antitone (hT_inDeg (ex s) hexT)).trans
      (tbSet_coverage_prob D T k hproper hexT)
  have hload_le : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
        s ∈ Qof π)).card : ℝ) / N ≤ 1 - kappaTB k k := by
    have hsum_r : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
          s ∈ Qof π)).card : ℝ) / N +
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
          ex s ∈ tbSet D T k col π)).card : ℝ) / N ≤ 1 := by
      rw [← add_div, div_le_one hN_pos]
      dsimp only [N]
      exact_mod_cast hcard_sum
    linarith
  rw [hload_eq]
  exact hload_le.trans (le_max_right _ _)

/-- Helper transferring a `HoleRotation.Digraph.IsProbDist` over `qkFinset 2` into `DPCG.vQK D 2 ≤ c`. -/
private lemma dpcg_vQK_le_of_hr_dist [Nonempty V] (D : DPCG.SimpleDigraph V)
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] {c : ℝ}
    {μ : Finset V → ℝ}
    (hprob : HoleRotation.Digraph.IsProbDist ((dpcgToHR D).qkFinset 2) μ)
    (hload : ∀ v : V,
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ c) :
    DPCG.vQK D 2 ≤ c := by
  have hbij_sum : ∀ f : Finset V → ℝ,
      ∑ Q : DPCG.QKSet D 2, f Q.1 = ∑ Q ∈ (dpcgToHR D).qkFinset 2, f Q := by
    intro f
    have himg : (Finset.univ : Finset (DPCG.QKSet D 2)).image Subtype.val =
        (dpcgToHR D).qkFinset 2 := by
      ext Q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, HoleRotation.Digraph.mem_qkFinset,
        dpcgToHR_isQuasiKernel_iff]
      exact ⟨fun ⟨Q', hQ'⟩ => hQ' ▸ Q'.2, fun hQ => ⟨⟨Q, hQ⟩, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  let y : DPCG.Simplex (DPCG.QKSet D 2) :=
    { toFun := fun Q => μ Q.1
      nonneg := fun Q =>
        hprob.1 Q.1 ((HoleRotation.Digraph.mem_qkFinset).mpr
          ((dpcgToHR_isQuasiKernel_iff D 2 Q.1).mpr Q.2))
      sum_eq_one := by rw [hbij_sum μ]; exact hprob.2.2 }
  refine (DPCG.vDual_le_colMax (DPCG.qkMemMatrix D 2) y).trans ?_
  rw [DPCG.colMax_le_iff]
  intro v
  have hcol : DPCG.matTVec (DPCG.qkMemMatrix D 2) y v =
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) := by
    unfold DPCG.matTVec DPCG.qkMemMatrix
    rw [← hbij_sum (fun Q => if v ∈ Q then μ Q else 0)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if v ∈ Q.1 then (1 : ℝ) else 0) * μ Q.1 = if v ∈ Q.1 then μ Q.1 else 0
    split_ifs <;> ring
  rw [hcol]
  exact hload v

private lemma inDeg_dpcgToHR_eq (D : DPCG.SimpleDigraph V) [DecidableRel D.adj] (v : V) :
    (dpcgToHR D).inDeg v = (D.inN v).card := by
  have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
    ext u
    simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
  dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
  rw [heq]

/-- **Headline Weighted `TB_{2k+1}` Bound (`Neon #19 Thm 2.1(3)`, All `d ≥ 3`, Digons Allowed, Unbounded `Δ⁺`):**
    For EVERY finite nonempty sink-free digraph `D` with `Δ⁻(D) ≤ d` (`d ≥ 3`),
    `v_QK(D) ≤ 1 - κ_TB(d - 1; d - 1) ≤ 1 - 4 / (3 * d)`.
    (Note: at `d = 2`, the digon `K₂` and directed 4-cycle `C₄` have `Δ⁻ = 1 ≤ 2` and `v_QK = 1/2`,
    so `weighted_es_qk_tb_bound_all` gives the sharp bound `v_QK(D) ≤ max (1/2) (1 - 4 / (3 * d))`
    for ALL `d ≥ 2`.) -/
theorem weighted_es_qk_tb_bound_all [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    {d : ℕ} (hd : 2 ≤ d) (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ d) :
    DPCG.vQK D 2 ≤ max (1 / 2) (1 - 4 / (3 * (d : ℝ))) := by
  obtain ⟨μ, hprob, hload⟩ := weighted_es_qk_tb_dist_all (dpcgToHR D) hd
    ((dpcgToHR_isSinkFree_iff D).mpr hsf) (fun v => by rw [inDeg_dpcgToHR_eq]; exact hΔ v)
  have h1 := dpcg_vQK_le_of_hr_dist D hprob hload
  have h2 : 1 - kappaTB (d - 1) (d - 1) ≤ 1 - 4 / (3 * (d : ℝ)) := by
    linarith [kappa_TB_uniform hd]
  exact h1.trans (max_le_max_left (1 / 2) h2)

theorem weighted_es_qk_tb_bound [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    {d : ℕ} (hd : 3 ≤ d) (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ d) :
    DPCG.vQK D 2 ≤ 1 - 4 / (3 * (d : ℝ)) := by
  have hall := weighted_es_qk_tb_bound_all D (by omega) hsf hΔ
  have hdr : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hge : (1 / 2 : ℝ) ≤ 1 - 4 / (3 * (d : ℝ)) := by
    have h4 : 4 / (3 * (d : ℝ)) ≤ 4 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 9)]
      linarith
    linarith
  rwa [max_eq_right hge] at hall

/-- **Headline `Δ⁻ ≤ 4 ⇒ v_QK(D) ≤ 23 / 35 < 2 / 3` (Digons Allowed, Unbounded `Δ⁺`, `Neon #19 Thm 2.1(3)`):**
    First break of `2 / 3` for weighted `ES-QK` at `Δ⁻ ≤ 4` with digons allowed! -/
theorem deltaIn_le_four_vQK_le_23_35 [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 4) :
    DPCG.vQK D 2 ≤ 23 / 35 ∧ (23 / 35 : ℝ) < 2 / 3 := by
  obtain ⟨μ, hprob, hload⟩ := weighted_es_qk_tb_dist_all (dpcgToHR D) (d := 4) (by omega)
    ((dpcgToHR_isSinkFree_iff D).mpr hsf) (fun v => by rw [inDeg_dpcgToHR_eq]; exact hΔ v)
  have h1 := dpcg_vQK_le_of_hr_dist D hprob hload
  have hval : max ((1 : ℝ) / 2) (1 - kappaTB (4 - 1) (4 - 1)) = 23 / 35 := by
    change max ((1 : ℝ) / 2) (1 - kappaTB 3 3) = 23 / 35
    rw [kappaTB_three_three]
    norm_num
  rw [hval] at h1
  exact ⟨h1, by norm_num⟩

/-! ### Master Slot-Layer `TB_{2k+1}` Averaging Engine for Unweighted `q₂` -/

/-- **Master Single-Cutoff `TB_{2k+1}` Slot-Layer Averaging Theorem (`Neon #19 §§2.1–2.2`):**
    For any sink-free digraph `D` (digons allowed, unbounded `Δ⁺`) with `Δ⁻(D) ≤ d`, cutoff `t ≥ 1`,
    degeneracy parameter `k ≥ 1` with `d - 1 - r ≤ k` for all `r ≥ t`, and slack `θ ≥ 0`:
    if every low-demand layer `1 ≤ r < t` satisfies `(1/2) r ≤ θ (2 + r)` and every active layer
    `t ≤ r ≤ d - 1` satisfies `(1/2 - κ_TB(k; d - 1 - r)) r ≤ θ (2 + r)`, then there exists a
    classical 2-QK `P` of `D` with `|P| ≤ (1/2 + θ) n`. -/
theorem slot_layer_tb_q2_bound (D : HoleRotation.Digraph V) {d t k : ℕ}
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d)
    (htk : ∀ r : ℕ, t ≤ r → d - 1 - r ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hlow : ∀ r : ℕ, 1 ≤ r → r < t → (1 / 2 : ℝ) * (r : ℝ) ≤ θ * (2 + (r : ℝ)))
    (hhigh : ∀ r : ℕ, t ≤ r → r ≤ d - 1 →
      (1 / 2 - kappaTB k (d - 1 - r)) * (r : ℝ) ≤ θ * (2 + (r : ℝ))) :
    ∃ P : Finset V, D.IsQuasiKernel 2 P ∧
      (P.card : ℝ) ≤ (1 / 2 + θ) * (Fintype.card V : ℝ) := by
  obtain ⟨S, hS⟩ := D.exists_deficiency_max
  let C := D.undirNbrsSet S
  let H := Finset.univ \ (S ∪ C)
  have hprops := D.deficiency_max_props hS
  obtain ⟨m, hm_inj, hm_adj, hm_two⟩ := D.exists_optimized_matching hS
  let J := S \ C.image m
  have hC_img_sub : C.image m ⊆ S := fun s hs => by
    rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩; exact (hm_adj c hcC).1
  have hS_eq : S.card = C.card + J.card := by
    have h1 : J.card = S.card - (C.image m).card := Finset.card_sdiff_of_subset hC_img_sub
    have h2 : (C.image m).card = C.card := Finset.card_image_of_injOn hm_inj
    have h3 : C.card ≤ S.card := hprops.2.1
    omega
  have hn_eq : Fintype.card V = H.card + 2 * C.card + J.card := by
    have hpart : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
    omega
  choose ex hex using hsf
  let T : Finset V := J.image ex
  have hT_sub_C : T ⊆ C := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hjJ, rfl⟩
    exact (hm_two j hjJ (ex j) (hex j)).1
  let rdeg (c : V) : ℕ := (J.filter (fun j => ex j = c)).card
  have hJ_sum_r : ∑ c ∈ T, rdeg c = J.card := by
    have hpart : T.biUnion (fun c => J.filter (fun j => ex j = c)) = J := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
      exact ⟨fun ⟨_, _, hj, _⟩ => hj, fun hj => ⟨ex j, ⟨j, hj, rfl⟩, hj, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun c => J.filter (fun j => ex j = c)) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun j h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj, hpart]
  -- Exact multi-slot burning on every `c ∈ T` (digons allowed!): `inDegOn T' c + rdeg c + 1 ≤ d`.
  have hr_pos : ∀ c ∈ T, 1 ≤ rdeg c := fun c hc => by
    rcases Finset.mem_image.mp hc with ⟨j, hjJ, rfl⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, rfl⟩⟩
  have hslot_burn : ∀ (T' : Finset V), T' ⊆ T → ∀ c ∈ T,
      D.inDegOn T' c + rdeg c + 1 ≤ d := by
    intro T' hT'T c hcT
    rcases Finset.mem_image.mp hcT with ⟨j₀, hj₀J, rfl⟩
    obtain ⟨hcC, hmcS, _, hmc_c⟩ := hm_two j₀ hj₀J (ex j₀) (hex j₀)
    have hmc_notJ : m (ex j₀) ∉ J := fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem m hcC)
    let Jc : Finset V := J.filter (fun j => ex j = ex j₀)
    have hsub : D.inNbrsOn T' (ex j₀) ∪ insert (m (ex j₀)) Jc ⊆ D.inNbrs (ex j₀) := by
      intro u hu
      rcases Finset.mem_union.mp hu with huT' | huS
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huT').2⟩
      · rcases Finset.mem_insert.mp huS with rfl | huJ
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hmc_c⟩
        · have huJ' := Finset.mem_filter.mp huJ
          exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, huJ'.2 ▸ hex u⟩
    have hdisj : Disjoint (D.inNbrsOn T' (ex j₀)) (insert (m (ex j₀)) Jc) := by
      rw [Finset.disjoint_left]
      intro u huT' huS
      have huC : u ∈ C := hT_sub_C (hT'T (D.mem_inNbrsOn.mp huT').1)
      rcases Finset.mem_insert.mp huS with rfl | huJ
      · exact Finset.disjoint_left.mp hprops.1 hmcS huC
      · have huS' : u ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huJ).1).1
        exact Finset.disjoint_left.mp hprops.1 huS' huC
    have hmc_notJc : m (ex j₀) ∉ Jc := fun h => hmc_notJ (Finset.mem_filter.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hmc_notJc] at hcard
    have hΔc : (D.inNbrs (ex j₀)).card ≤ d := hΔ (ex j₀)
    unfold HoleRotation.Digraph.inDegOn
    dsimp only [rdeg, Jc] at hcard ⊢
    omega
  -- Active high-demand layer `T_hi := {c ∈ T | t ≤ rdeg c}` has `inDegOn T_hi c ≤ k`.
  let T_hi : Finset V := T.filter (fun c => t ≤ rdeg c)
  have hT_hi_sub : T_hi ⊆ T := Finset.filter_subset _ T
  have hT_hi_inDeg : ∀ c ∈ T_hi, D.inDegOn T_hi c ≤ k := by
    intro c hc
    have hburn := hslot_burn T_hi hT_hi_sub c (hT_hi_sub hc)
    have hrt : t ≤ rdeg c := (Finset.mem_filter.mp hc).2
    have hle := htk (rdeg c) hrt
    omega
  obtain ⟨col, hproper⟩ := exists_proper_coloring_of_inDegOn_le D T_hi k hT_hi_inDeg
  -- For each permutation `π`, lift `tbSet D T_hi k col π` via Target Lemma + Localized Trimming!
  have hex_P : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      ∃ P : Finset V, D.IsQuasiKernel 2 P ∧
        (P.card : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) +
          ∑ c ∈ T, ((1 / 2 : ℝ) - if c ∈ tbSet D T_hi k col π then 1 else 0) * (rdeg c : ℝ) := by
    intro π
    let Kπ := tbSet D T_hi k col π
    obtain ⟨Q, hQ, hKcov, _⟩ := D.target_lemma Kπ (tbSet_isKernelPerfect D T_hi k hproper π)
    obtain ⟨P, _, hP_qk, htrim⟩ := D.localized_trimming hS hm_inj hm_adj (t := 2) le_rfl hQ
    have htrim' : P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card ≤ (Q ∩ H).card + S.card := by
      change P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card + _ + _ ≤ (Q ∩ H).card + S.card at htrim
      omega
    have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
      hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
        (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
    have hhit_ge : ∑ c ∈ T, (if c ∈ Kπ then rdeg c else 0) ≤
        (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card := by
      rw [← Finset.sum_filter]
      have hsub : (T.filter (fun c => c ∈ Kπ)).biUnion (fun c => J.filter (fun j => ex j = c)) ⊆
          J ∩ D.inNbrsSet (D.iterClosedIn 1 Q) := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨c, hc, hjc⟩
        refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjc).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨c, ?_, ?_⟩⟩⟩
        · rw [D.iterClosedIn_one]; exact hKcov (Finset.mem_filter.mp hc).2
        · rw [← (Finset.mem_filter.mp hjc).2]; exact hex j
      have hdisj : Set.PairwiseDisjoint (↑(T.filter (fun c => c ∈ Kπ)) : Set V)
          (fun c => J.filter (fun j => ex j = c)) := by
        intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    refine ⟨P, hP_qk, ?_⟩
    have hhit_r : (∑ c ∈ T, (if c ∈ Kπ then (rdeg c : ℝ) else 0)) ≤
        ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by
      have hcast : ((∑ c ∈ T, if c ∈ Kπ then rdeg c else 0 : ℕ) : ℝ) ≤
          ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by exact_mod_cast hhit_ge
      rw [Nat.cast_sum] at hcast
      convert hcast using 2 with c _
      split_ifs <;> simp
    have hsum_split : ∑ c ∈ T, ((1 / 2 : ℝ) - if c ∈ Kπ then 1 else 0) * (rdeg c : ℝ) =
        (1 / 2 : ℝ) * (J.card : ℝ) - ∑ c ∈ T, (if c ∈ Kπ then (rdeg c : ℝ) else 0) := by
      have hterm : ∀ c ∈ T, ((1 / 2 : ℝ) - if c ∈ Kπ then 1 else 0) * (rdeg c : ℝ) =
          (1 / 2 : ℝ) * (rdeg c : ℝ) - (if c ∈ Kπ then (rdeg c : ℝ) else 0) := fun c _ => by
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        show (∑ c ∈ T, (rdeg c : ℝ)) = (J.card : ℝ) by exact_mod_cast hJ_sum_r]
    rw [hsum_split]
    have htrim_r : (P.card : ℝ) + ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) ≤
        ((Q ∩ H).card : ℝ) + (S.card : ℝ) := by exact_mod_cast htrim'
    have hQH_r : 2 * ((Q ∩ H).card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hQH_half
    have hS_r : (S.card : ℝ) = (C.card : ℝ) + (J.card : ℝ) := by exact_mod_cast hS_eq
    have hn_r : (Fintype.card V : ℝ) = (H.card : ℝ) + 2 * (C.card : ℝ) + (J.card : ℝ) := by
      exact_mod_cast hn_eq
    linarith
  choose Pof hPof_qk hPof_card using hex_P
  -- Average over all `(2k + 1)!` permutations!
  let N : ℝ := ((2 * k + 1).factorial : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.factorial_pos (2 * k + 1)
  have havg_le : (∑ π : Equiv.Perm (Fin (2 * k + 1)), (Pof π).card : ℝ) / N ≤
      (1 / 2 + θ) * (Fintype.card V : ℝ) := by
    have hsum1 : (∑ π : Equiv.Perm (Fin (2 * k + 1)), ((Pof π).card : ℝ)) / N ≤
        (1 / 2 : ℝ) * (Fintype.card V : ℝ) +
          ∑ c ∈ T, ((1 / 2 : ℝ) -
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) := by
      have h1 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hPof_card π
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at h1
      have h2 : ∑ c ∈ T, ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            ((1 / 2 : ℝ) - if c ∈ tbSet D T_hi k col π then 1 else 0) * (rdeg c : ℝ) =
          N * ∑ c ∈ T, ((1 / 2 : ℝ) -
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
        dsimp only [N]
        have hN_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.factorial_pos (2 * k + 1))
        rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hN_ne]
      rw [h2] at h1
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos),
        mul_div_cancel_left₀ _ (ne_of_gt hN_pos)] at hdiv
      exact hdiv
    -- Bound every `c ∈ T` pointwise by `θ * (2 + rdeg c)`!
    have hpt : ∀ c ∈ T,
        ((1 / 2 : ℝ) -
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
            c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) ≤
        θ * (2 + (rdeg c : ℝ)) := by
      intro c hcT
      have hr1 : 1 ≤ rdeg c := hr_pos c hcT
      have hburn := hslot_burn T_hi hT_hi_sub c hcT
      have hrd : rdeg c ≤ d - 1 := by omega
      by_cases hrt : rdeg c < t
      · have hnn : 0 ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
            c ∈ tbSet D T_hi k col π)).card : ℝ) / N := by positivity
        have hstep : ((1 / 2 : ℝ) -
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) ≤
            (1 / 2 : ℝ) * (rdeg c : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (rdeg c)]
        exact hstep.trans (hlow (rdeg c) hr1 hrt)
      · push Not at hrt
        have hc_hi : c ∈ T_hi := Finset.mem_filter.mpr ⟨hcT, hrt⟩
        have hprob := tbSet_coverage_prob D T_hi k hproper hc_hi
        have hanti := kappaTB_antitone (k := k) (show D.inDegOn T_hi c ≤ d - 1 - rdeg c by omega)
        have hcov : kappaTB k (d - 1 - rdeg c) ≤
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              c ∈ tbSet D T_hi k col π)).card : ℝ) / N := hanti.trans hprob
        have hstep : ((1 / 2 : ℝ) -
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) ≤
            (1 / 2 - kappaTB k (d - 1 - rdeg c)) * (rdeg c : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        exact hstep.trans (hhigh (rdeg c) hrt hrd)
    have hsum_T : ∑ c ∈ T, (2 + (rdeg c : ℝ)) ≤ (Fintype.card V : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        show (∑ c ∈ T, (rdeg c : ℝ)) = (J.card : ℝ) by exact_mod_cast hJ_sum_r]
      have hTC : (T.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast Finset.card_le_card hT_sub_C
      have hn_r : (Fintype.card V : ℝ) = (H.card : ℝ) + 2 * (C.card : ℝ) + (J.card : ℝ) := by
        exact_mod_cast hn_eq
      have hH0 : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
      linarith
    have hsum_pt := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum_pt
    have hsum_bound : ∑ c ∈ T, ((1 / 2 : ℝ) -
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
            c ∈ tbSet D T_hi k col π)).card : ℝ) / N) * (rdeg c : ℝ) ≤
        θ * (Fintype.card V : ℝ) :=
      hsum_pt.trans (mul_le_mul_of_nonneg_left hsum_T hθ)
    have hcast_lhs : (∑ π : Equiv.Perm (Fin (2 * k + 1)), (Pof π).card : ℝ) =
        ∑ π : Equiv.Perm (Fin (2 * k + 1)), ((Pof π).card : ℝ) := rfl
    linarith
  -- Pick the minimum-cardinality `Pof π₀` by pigeonhole!
  obtain ⟨π₀, -, hmin⟩ := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).exists_min_image
    (fun π => ((Pof π).card : ℝ)) Finset.univ_nonempty
  refine ⟨Pof π₀, hPof_qk π₀, ?_⟩
  have hle_avg : ((Pof π₀).card : ℝ) ≤
      (∑ π : Equiv.Perm (Fin (2 * k + 1)), ((Pof π).card : ℝ)) / N := by
    rw [le_div_iff₀ hN_pos]
    calc
      ((Pof π₀).card : ℝ) * N
          = ∑ _π : Equiv.Perm (Fin (2 * k + 1)), ((Pof π₀).card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π : Equiv.Perm (Fin (2 * k + 1)), ((Pof π).card : ℝ) :=
            Finset.sum_le_sum fun π _ => hmin π (Finset.mem_univ π)
  exact hle_avg.trans havg_le

/-- **Headline `Δ⁻ ≤ 5 ⇒ 105 * q₂(D) ≤ 58 * n` (Digons Allowed, Unbounded `Δ⁺`, `Neon #19 Thm 2.1(3)`):**
    Single `TB_7` distribution on all of `T` certifies `q₂(D) ≤ (58 / 105) n`! -/
theorem deltaIn_le_five_es_qk_58_105 (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 5) :
    ∃ P : Finset V, D.IsQuasiKernel 2 P ∧ 105 * P.card ≤ 58 * Fintype.card V := by
  obtain ⟨P, hP, hle⟩ := slot_layer_tb_q2_bound D (d := 5) (t := 1) (k := 3)
    hsf hΔ (fun r hr => by omega) (θ := 11 / 210) (by norm_num)
    (fun r hr1 hrlt => by omega)
    (fun r hr1 hr4 => by
      have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [Nat.reduceSub, Nat.cast_one]
        rw [kappaTB_three_three]; norm_num
      · simp only [Nat.reduceSub, Nat.cast_ofNat]
        rw [kappaTB_three_two]; norm_num
      · simp only [Nat.reduceSub, Nat.cast_ofNat]
        rw [kappaTB_three_one]; norm_num
      · simp only [Nat.reduceSub, Nat.cast_ofNat]
        rw [kappaTB_three_zero]; norm_num)
  refine ⟨P, hP, ?_⟩
  have hreal : (105 : ℝ) * (P.card : ℝ) ≤ 58 * (Fintype.card V : ℝ) := by linarith
  exact_mod_cast hreal

/-- **`Coverage.q2` form of `Δ⁻ ≤ 5 ⇒ 105 * q₂(D) ≤ 58 * n` (Digons Allowed, Unbounded `Δ⁺`):** -/
theorem deltaIn_le_five_q2_le_58_105 [DecidableEq V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 5) :
    105 * (dpcgToCov D).q2 ≤ 58 * Fintype.card V := by
  obtain ⟨P, hP, hcard⟩ := deltaIn_le_five_es_qk_58_105 (dpcgToHR D)
    ((dpcgToHR_isSinkFree_iff D).mpr hsf) (fun v => by rw [inDeg_dpcgToHR_eq]; exact hΔ v)
  have hq_le : (dpcgToCov D).q2 ≤ P.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) P).mpr hP)
  omega

/-! ### Shifted-Quartic Positivity & Universal Non-Asymptotic `1 - 4 / (d + 7)` Bound (`Neon #19 Thm 2.2`) -/

/-- **Exact Shifted-Quartic Discriminant Positivity (`Neon #19 Thm 2.2`):**
    For every `s ∈ {0, 1, 2, 3}` and every real `t ≥ 2`, setting
    `A = 8t - 2s + 1`, `B = (s + 2)(10t - 3s)`, `C = (t + 1)(4t² + 8st - 3s²)`,
    we have `A > 0` and `4 A C - B² > 0` (every coefficient in `w = t - 2 ≥ 0` is strictly positive!). -/
theorem shifted_quartic_disc_pos {s : ℕ} (hs : s ≤ 3) {t : ℝ} (ht : 2 ≤ t) :
    let sr : ℝ := (s : ℝ)
    let A : ℝ := 8 * t - 2 * sr + 1
    let B : ℝ := (sr + 2) * (10 * t - 3 * sr)
    let C : ℝ := (t + 1) * (4 * t ^ 2 + 8 * sr * t - 3 * sr ^ 2)
    0 < A ∧ 0 < 4 * A * C - B ^ 2 := by
  intro sr A B C
  let w : ℝ := t - 2
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have ht_eq : t = w + 2 := by dsimp only [w]; ring
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨by dsimp only [A, sr]; norm_num; linarith, ?_⟩
    have hid : 4 * A * C - B ^ 2 =
        128 * w ^ 4 + 1168 * w ^ 3 + 3552 * w ^ 2 + 4288 * w + 1664 := by
      dsimp only [A, B, C, sr]; rw [ht_eq]; norm_num; ring
    rw [hid]; positivity
  · refine ⟨by dsimp only [A, sr]; norm_num; linarith, ?_⟩
    have hid : 4 * A * C - B ^ 2 =
        128 * w ^ 4 + 1392 * w ^ 3 + 4492 * w ^ 2 + 5784 * w + 2619 := by
      dsimp only [A, B, C, sr]; rw [ht_eq]; norm_num; ring
    rw [hid]; positivity
  · refine ⟨by dsimp only [A, sr]; norm_num; linarith, ?_⟩
    have hid : 4 * A * C - B ^ 2 =
        128 * w ^ 4 + 1616 * w ^ 3 + 4912 * w ^ 2 + 5840 * w + 2480 := by
      dsimp only [A, B, C, sr]; rw [ht_eq]; norm_num; ring
    rw [hid]; positivity
  · refine ⟨by dsimp only [A, sr]; norm_num; linarith, ?_⟩
    have hid : 4 * A * C - B ^ 2 =
        128 * w ^ 4 + 1840 * w ^ 3 + 4812 * w ^ 2 + 4960 * w + 1859 := by
      dsimp only [A, B, C, sr]; rw [ht_eq]; norm_num; ring
    rw [hid]; positivity

/-- Exact shifted-cubic positivity (`Neon #19 (2.8)`) for all `d ≥ 5`, `t = ⌈d / 4⌉`, `r ≥ t`. -/
lemma shifted_cubic_pos {d r : ℕ} (hd : 5 ≤ d) (hr : (d + 3) / 4 ≤ r) :
    let t : ℝ := (((d + 3) / 4 : ℕ) : ℝ)
    0 < 4 * ((d : ℝ) - t) * (r : ℝ) * (t + 1) -
      ((r : ℝ) - t + 1) * ((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * t + (r : ℝ)) := by
  intro t
  let tn : ℕ := (d + 3) / 4
  have htn2 : 2 ≤ tn := by dsimp only [tn]; omega
  have hs_le : 4 * tn - d ≤ 3 := by dsimp only [tn]; omega
  have hd_le : d ≤ 4 * tn := by dsimp only [tn]; omega
  let s : ℕ := 4 * tn - d
  have hdt_eq : (d : ℝ) = 4 * t - (s : ℝ) := by
    have hnat : d + s = 4 * tn := by dsimp only [s]; omega
    have hcast : (d : ℝ) + (s : ℝ) = 4 * t := by dsimp only [t, tn] at hnat ⊢; exact_mod_cast hnat
    linarith
  let v : ℝ := (r : ℝ) - 2 * t
  have hvt : 0 ≤ v + t := by
    have hrt : t ≤ (r : ℝ) := by dsimp only [t]; exact_mod_cast hr
    dsimp only [v]
    linarith
  obtain ⟨hA_pos, hdisc_pos⟩ := shifted_quartic_disc_pos (s := s) hs_le (t := t)
    (by dsimp only [t, tn] at htn2 ⊢; exact_mod_cast htn2)
  set A : ℝ := 8 * t - 2 * (s : ℝ) + 1
  set B : ℝ := ((s : ℝ) + 2) * (10 * t - 3 * (s : ℝ))
  set C : ℝ := (t + 1) * (4 * t ^ 2 + 8 * (s : ℝ) * t - 3 * (s : ℝ) ^ 2)
  have hP_id :
      4 * ((d : ℝ) - t) * (r : ℝ) * (t + 1) -
        ((r : ℝ) - t + 1) * ((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * t + (r : ℝ)) =
      v ^ 2 * (v + t) + (A * v ^ 2 + B * v + C) := by
    have hr_eq : (r : ℝ) = 2 * t + v := by dsimp only [v]; ring
    rw [hdt_eq, hr_eq]
    dsimp only [A, B, C]
    ring
  have hquad_pos : 0 < A * v ^ 2 + B * v + C := by
    have hcomp : 4 * A * (A * v ^ 2 + B * v + C) = (2 * A * v + B) ^ 2 + (4 * A * C - B ^ 2) := by
      ring
    have hprod_pos : 0 < 4 * A * (A * v ^ 2 + B * v + C) := by
      rw [hcomp]
      nlinarith [sq_nonneg (2 * A * v + B)]
    nlinarith
  rw [hP_id]
  have hv_nn : 0 ≤ v ^ 2 * (v + t) := mul_nonneg (sq_nonneg v) hvt
  linarith

/-- **Headline Non-Asymptotic Universal Single-Cutoff Bound (`Neon #19 Thm 2.2` eq. (2.6)):**
    For EVERY finite sink-free digraph `D` (digons allowed, unbounded `Δ⁺`) with `Δ⁻(D) ≤ d` (`d ≥ 5`),
    running ONE single `TB_{2(d - 1 - ⌈d/4⌉) + 1}` distribution on `T_{≥ ⌈d/4⌉}` yields a classical
    2-QK `P` satisfying BOTH
    `(|P| : ℝ) ≤ (1 - 1 / (⌈d/4⌉ + 1)) * n` AND `(d + 7) * |P| ≤ (d + 3) * n`
    (i.e. `|P| ≤ (1 - 4 / (d + 7)) * n`)! -/
theorem universal_nonasymptotic_es_qk_tb_hr (D : HoleRotation.Digraph V) {d : ℕ} (hd : 5 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) :
    let t : ℕ := (d + 3) / 4
    ∃ P : Finset V, D.IsQuasiKernel 2 P ∧
      (t + 1) * P.card ≤ t * Fintype.card V ∧
      (d + 7) * P.card ≤ (d + 3) * Fintype.card V := by
  intro t
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  let k : ℕ := d - 1 - t
  have hk1 : 1 ≤ k := by dsimp only [k, t]; omega
  let θ : ℝ := ((t : ℝ) - 1) / (2 * ((t : ℝ) + 1))
  have ht_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  obtain ⟨P, hP, hP_le⟩ := slot_layer_tb_q2_bound D (d := d) (t := t) (k := k)
    hsf hΔ (fun r hr => by dsimp only [k]; omega) hθ_nn
    (fun r hr1 hrt => by
      have hr_le : (r : ℝ) ≤ (t : ℝ) - 1 := by
        have : r + 1 ≤ t := by omega
        have : (r : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [θ]
      rw [div_mul_eq_mul_div ((t : ℝ) - 1), le_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((t : ℝ) + 1))]
      nlinarith)
    (fun r hrt hrd => by
      by_cases hr_top : r = d - 1
      · subst hr_top
        rw [Nat.sub_self, kappaTB_zero]
        have h1 : (1 / 2 - (1 : ℝ)) * ((d - 1 : ℕ) : ℝ) ≤ 0 := by
          have : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have h2 : 0 ≤ θ * (2 + ((d - 1 : ℕ) : ℝ)) := mul_nonneg hθ_nn (by positivity)
        linarith
      · have hrd2 : r ≤ d - 2 := by omega
        let dv : ℕ := d - 1 - r
        have hdv1 : 1 ≤ dv := by dsimp only [dv]; omega
        have hdvk : dv ≤ k := by dsimp only [dv, k]; omega
        have hpt := kappa_TB_pointwise hk1 hdv1 hdvk
        have hdv_r : (dv : ℝ) = (d : ℝ) - 1 - (r : ℝ) := by
          dsimp only [dv]; rw [Nat.cast_sub (by omega : r ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d),
            Nat.cast_one]
        have hk_r : (k : ℝ) = (d : ℝ) - 1 - (t : ℝ) := by
          dsimp only [k]; rw [Nat.cast_sub (by omega : t ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d),
            Nat.cast_one]
        have hdr_pos : (0 : ℝ) < (d : ℝ) - (r : ℝ) := by
          have : (r : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ d)
          linarith
        have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ) := by
          have h1 : 4 * (t : ℝ) ≤ (d : ℝ) + 3 := by exact_mod_cast (show 4 * t ≤ d + 3 by dsimp only [t]; omega)
          have h2 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have h3 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
          linarith
        have hsum_frac : 1 / ((dv : ℝ) + 1) + 1 / (4 * (k : ℝ) + 3 - (dv : ℝ)) =
            4 * ((d : ℝ) - (t : ℝ)) / (((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ))) := by
          rw [hdv_r, hk_r]
          have h1 : (d : ℝ) - 1 - (r : ℝ) + 1 = (d : ℝ) - (r : ℝ) := by ring
          have h2 : 4 * ((d : ℝ) - 1 - (t : ℝ)) + 3 - ((d : ℝ) - 1 - (r : ℝ)) =
              3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ) := by ring
          rw [h1, h2, div_add_div _ _ (ne_of_gt hdr_pos) (ne_of_gt h3d_pos)]
          congr 1
          ring
        have hlb : 4 * ((d : ℝ) - (t : ℝ)) /
            (((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ))) ≤ kappaTB k dv := by
          linarith
        have hcub := shifted_cubic_pos hd hrt
        dsimp only at hcub
        have hgoal : (1 / 2 - 4 * ((d : ℝ) - (t : ℝ)) /
            (((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ)))) * (r : ℝ) ≤
            θ * (2 + (r : ℝ)) := by
          dsimp only [θ]
          set D1 : ℝ := ((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ))
          have hD1_pos : 0 < D1 := mul_pos hdr_pos h3d_pos
          rw [div_sub_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hD1_pos),
            div_mul_eq_mul_div, div_mul_eq_mul_div,
            div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hD1_pos)
              (mul_pos (by norm_num : (0 : ℝ) < 2) ht1_pos)]
          have hid :
              ((t : ℝ) - 1) * (2 + (r : ℝ)) * (2 * D1) -
              (1 * D1 - 2 * (4 * ((d : ℝ) - (t : ℝ)))) * (r : ℝ) * (2 * ((t : ℝ) + 1)) =
              4 * (4 * ((d : ℝ) - (t : ℝ)) * (r : ℝ) * ((t : ℝ) + 1) -
                ((r : ℝ) - (t : ℝ) + 1) * ((d : ℝ) - (r : ℝ)) *
                  (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ))) := by
            dsimp only [D1]; ring
          linarith
        have hmono : (1 / 2 - kappaTB k dv) * (r : ℝ) ≤
            (1 / 2 - 4 * ((d : ℝ) - (t : ℝ)) /
              (((d : ℝ) - (r : ℝ)) * (3 * (d : ℝ) - 4 * (t : ℝ) + (r : ℝ)))) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)
        exact hmono.trans hgoal)
  have hfrac : 1 / 2 + θ = (t : ℝ) / ((t : ℝ) + 1) := by
    dsimp only [θ]
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) ht1_pos)),
      div_eq_div_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num : (0 : ℝ) < 2) ht1_pos)))
        (ne_of_gt ht1_pos)]
    ring
  rw [hfrac] at hP_le
  have ht_mul_r : ((t : ℝ) + 1) * (P.card : ℝ) ≤ (t : ℝ) * (Fintype.card V : ℝ) := by
    rw [div_mul_eq_mul_div] at hP_le
    have := (le_div_iff₀ ht1_pos).mp hP_le
    linarith
  have ht_mul_nat : (t + 1) * P.card ≤ t * Fintype.card V := by exact_mod_cast ht_mul_r
  have h4t : 4 * t ≤ d + 3 := by dsimp only [t]; omega
  have hd7_nat : (d + 7) * P.card ≤ (d + 3) * Fintype.card V := by
    have h1 : 4 * (t + 1) * P.card ≤ 4 * t * Fintype.card V := by nlinarith
    have h2 : P.card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ P)
    nlinarith
  exact ⟨P, hP, ht_mul_nat, hd7_nat⟩

/-- **Headline `Coverage.q2` Form of Non-Asymptotic `1 - 4 / (d + 7)` (`Neon #19 Thm 2.2`):**
    For EVERY finite sink-free digraph `D` (digons allowed, unbounded `Δ⁺`) with `Δ⁻(D) ≤ d` (`d ≥ 5`),
    `(d + 7) * q₂(D) ≤ (d + 3) * n` (and `(q₂(D) : ℝ) ≤ (1 - 4 / (d + 7)) * n`)! -/
theorem universal_nonasymptotic_es_qk_tb [DecidableEq V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    {d : ℕ} (hd : 5 ≤ d) (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ d) :
    (d + 7) * (dpcgToCov D).q2 ≤ (d + 3) * Fintype.card V ∧
    ((dpcgToCov D).q2 : ℝ) ≤ (1 - 4 / ((d : ℝ) + 7)) * (Fintype.card V : ℝ) := by
  obtain ⟨P, hP, _, hd7⟩ := universal_nonasymptotic_es_qk_tb_hr (dpcgToHR D) hd
    ((dpcgToHR_isSinkFree_iff D).mpr hsf) (fun v => by rw [inDeg_dpcgToHR_eq]; exact hΔ v)
  have hq_le : (dpcgToCov D).q2 ≤ P.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) P).mpr hP)
  have hnat : (d + 7) * (dpcgToCov D).q2 ≤ (d + 3) * Fintype.card V :=
    (Nat.mul_le_mul_left (d + 7) hq_le).trans hd7
  refine ⟨hnat, ?_⟩
  have hpos : (0 : ℝ) < (d : ℝ) + 7 := by positivity
  have hreal : ((d : ℝ) + 7) * ((dpcgToCov D).q2 : ℝ) ≤ ((d : ℝ) + 3) * (Fintype.card V : ℝ) := by
    exact_mod_cast hnat
  have h1 : 1 - 4 / ((d : ℝ) + 7) = ((d : ℝ) + 3) / ((d : ℝ) + 7) := by
    field_simp [ne_of_gt hpos]; ring
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

end WeightedAndUnweightedBounds

/-! ## Section 4: Universal Semicomplete Multipartite `γ_cov^(1/2) ≥ 1/2` & Hereditary `TB` Lift (`Neon #19 Thm 2.3`) -/

section SemicompleteMultipartiteAndHereditaryLift

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **QK-Part Strict Domination Lemma (`Neon #19 Thm 2.3(1)`):**
    In any semicomplete `r`-partite digraph `D` (digons & sinks allowed), if a color class `part j`
    is NOT a quasi-kernel, then there exists another color class `part k` with strict closed
    in-neighborhood inclusion `B_D(part j) ⊂ B_D(part k)`. -/
lemma semicomplete_multipartite_strict_dom (D : Coverage.Digraph V) {r : ℕ}
    (color : V → Fin r)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u)
    (j : Fin r) (hnot : ¬ D.IsQuasiKernel (Finset.univ.filter fun v => color v = j))
    (hind : D.IsIndep (Finset.univ.filter fun v => color v = j)) :
    ∃ k : Fin r,
      D.closedIn (Finset.univ.filter fun v => color v = j) ⊂
        D.closedIn (Finset.univ.filter fun v => color v = k) := by
  let part (i : Fin r) : Finset V := Finset.univ.filter fun v => color v = i
  have hne_univ : D.closedIn (D.closedIn (part j)) ≠ Finset.univ := fun heq => hnot ⟨hind, heq⟩
  have hex_w : ∃ w : V, w ∉ D.closedIn (D.closedIn (part j)) := by
    by_contra h
    push Not at h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨w, hw_not2⟩ := hex_w
  have hw_not1 : w ∉ D.closedIn (part j) := fun h => hw_not2 (D.subset_closedIn _ h)
  let k : Fin r := color w
  have hwk : w ∈ part k := Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
  have hsub : D.closedIn (part j) ⊆ D.closedIn (part k) := by
    intro u hu
    rcases (D.mem_closedIn).1 hu with hu_j | ⟨x, hx_j, hux⟩
    · have hcol : color u ≠ color w := by
        intro heq
        have hwj : w ∈ part j := Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, heq.symm.trans (Finset.mem_filter.mp hu_j).2⟩
        exact hw_not1 (D.subset_closedIn _ hwj)
      rcases hsemi u w hcol with huw | hwu
      · exact (D.mem_closedIn).2 (Or.inr ⟨w, hwk, huw⟩)
      · exact (hw_not1 ((D.mem_closedIn).2 (Or.inr ⟨u, hu_j, hwu⟩))).elim
    · by_cases hcol : color u = k
      · exact (D.mem_closedIn).2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcol⟩))
      · rcases hsemi u w hcol with huw | hwu
        · exact (D.mem_closedIn).2 (Or.inr ⟨w, hwk, huw⟩)
        · exact (hw_not2 ((D.mem_closedIn).2
            (Or.inr ⟨u, (D.mem_closedIn).2 (Or.inr ⟨x, hx_j, hux⟩), hwu⟩))).elim
  refine ⟨k, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩⟩
  exact hw_not1 (heq ▸ D.subset_closedIn _ hwk)

/-- **Headline Theorem (`Neon #19 Thm 2.3(1)`): Universal Semicomplete Multipartite Renormalization Closure:**
    EVERY finite semicomplete `r`-partite digraph `D` (arbitrary `r`, arbitrary unequal part sizes,
    arbitrary non-homogeneous orientations, digons and sinks allowed!) satisfies
    `D.HasHalfCovGe (1 / 2)` (i.e., `γ_cov^(1/2)(D) ≥ 1 / 2`). -/
theorem semicomplete_multipartite_hasHalfCovGe_half (D : Coverage.Digraph V) {r : ℕ}
    (color : V → Fin r)
    (hproper : ∀ u v : V, D.adj u v → color u ≠ color v)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  let part (i : Fin r) : Finset V := Finset.univ.filter fun v => color v = i
  have hpart_ind : ∀ i : Fin r, D.IsIndep (part i) := fun i u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  -- Construct the iterated QK-part domination map `Φ : Fin r → Fin r` fixing every QK part!
  have hex_phi : ∀ j : Fin r, ∃ i : Fin r,
      D.IsQuasiKernel (part i) ∧ D.closedIn (part j) ⊆ D.closedIn (part i) ∧
      (D.IsQuasiKernel (part j) → i = j) := by
    intro j
    induction hm : Fintype.card V - (D.closedIn (part j)).card using Nat.strong_induction_on
      generalizing j with
    | h m ih =>
      by_cases hqk : D.IsQuasiKernel (part j)
      · exact ⟨j, hqk, Finset.Subset.rfl, fun _ => rfl⟩
      · obtain ⟨k, hssub⟩ := semicomplete_multipartite_strict_dom D color hsemi j hqk (hpart_ind j)
        have hlt_card : (D.closedIn (part j)).card < (D.closedIn (part k)).card :=
          Finset.card_lt_card hssub
        have hle_V : (D.closedIn (part k)).card ≤ Fintype.card V := by
          rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
        obtain ⟨i, hi_qk, hki_sub, _⟩ := ih (Fintype.card V - (D.closedIn (part k)).card)
          (by omega) k rfl
        exact ⟨i, hi_qk, hssub.subset.trans hki_sub, fun h => False.elim (hqk h)⟩
  choose Φ hΦ_qk hΦ_sub hΦ_fix using hex_phi
  -- Pointwise half-credit indicator `hInd Q x = 1[x ∈ I(Q)] + (1/2) * 1[x ∈ Q]`.
  let hInd (Q : Finset V) (x : V) : ℝ :=
    (if x ∈ D.inN Q then 1 else 0) + (1 / 2 : ℝ) * (if x ∈ Q then 1 else 0)
  have hInd_nonneg : ∀ Q x, 0 ≤ hInd Q x := fun Q x => by
    dsimp only [hInd]; split_ifs <;> norm_num
  have hInd_sum : ∀ (f : V → ℝ) (Q : Finset V),
      ∑ x : V, f x * hInd Q x = D.halfWeight f Q := by
    intro f Q
    unfold Coverage.Digraph.halfWeight
    have h1 : ∀ x : V, f x * hInd Q x =
        (if x ∈ D.inN Q then f x else 0) + (1 / 2 : ℝ) * (if x ∈ Q then f x else 0) := fun x => by
      dsimp only [hInd]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Core 10-line pairwise domination inequality: `∀ x y, 1 ≤ hInd (part (Φ (color x))) y + hInd (part (Φ (color y))) x`!
  have hpair : ∀ x y : V,
      (1 : ℝ) ≤ hInd (part (Φ (color x))) y + hInd (part (Φ (color y))) x := by
    intro x y
    let a := color x
    let b := color y
    let i := Φ a
    let k := Φ b
    have hx_cl : x ∈ D.closedIn (part i) :=
      hΦ_sub a (D.subset_closedIn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))
    have hy_cl : y ∈ D.closedIn (part k) :=
      hΦ_sub b (D.subset_closedIn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩))
    by_cases hik : i = k
    · have hhalf : ∀ z : V, z ∈ D.closedIn (part i) → (1 / 2 : ℝ) ≤ hInd (part i) z := by
        intro z hz
        rcases (D.mem_closedIn).1 hz with hzQ | hzI
        · dsimp only [hInd]; simp only [hzQ, ↓reduceIte]; split_ifs <;> norm_num
        · have hzI' : z ∈ D.inN (part i) := (D.mem_inN).2 hzI
          dsimp only [hInd]; simp only [hzI', ↓reduceIte]; split_ifs <;> norm_num
      have hx_half := hhalf x hx_cl
      have hy_half := hhalf y (hik ▸ hy_cl)
      change (1 : ℝ) ≤ hInd (part i) y + hInd (part k) x
      rw [← hik]
      linarith
    · have hab : a ≠ b := fun h => hik (congrArg Φ h)
      rcases hsemi x y hab with hxy | hyx
      · have hx_in_b : x ∈ D.closedIn (part b) :=
          (D.mem_closedIn).2 (Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩, hxy⟩)
        have hx_in_k : x ∈ D.closedIn (part k) := hΦ_sub b hx_in_b
        have hx_not_k : x ∉ part k := by
          intro hxk
          have hak : a = k := (Finset.mem_filter.mp hxk).2
          have hik' : i = k := by
            dsimp only [i]; rw [hak]; exact hΦ_fix k (hΦ_qk b)
          exact hik hik'
        have hx_inN_k : x ∈ D.inN (part k) := by
          rcases (D.mem_closedIn).1 hx_in_k with h1 | h2
          · exact False.elim (hx_not_k h1)
          · exact (D.mem_inN).2 h2
        have h1 : (1 : ℝ) ≤ hInd (part k) x := by
          simp only [hInd, hx_inN_k, hx_not_k, ↓reduceIte]; norm_num
        linarith [hInd_nonneg (part i) y]
      · have hy_in_a : y ∈ D.closedIn (part a) :=
          (D.mem_closedIn).2 (Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, hyx⟩)
        have hy_in_i : y ∈ D.closedIn (part i) := hΦ_sub a hy_in_a
        have hy_not_i : y ∉ part i := by
          intro hyi
          have hbi : b = i := (Finset.mem_filter.mp hyi).2
          have hki : k = i := by
            dsimp only [k]; rw [hbi]; exact hΦ_fix i (hΦ_qk a)
          exact hik hki.symm
        have hy_inN_i : y ∈ D.inN (part i) := by
          rcases (D.mem_closedIn).1 hy_in_i with h1 | h2
          · exact False.elim (hy_not_i h1)
          · exact (D.mem_inN).2 h2
        have h1 : (1 : ℝ) ≤ hInd (part i) y := by
          simp only [hInd, hy_inN_i, hy_not_i, ↓reduceIte]; norm_num
        linarith [hInd_nonneg (part k) x]
  -- Bilinear summation & pigeonhole over `Kset := {i | IsQuasiKernel (part i)}`!
  intro f hf
  set S : ℝ := ∑ v : V, f v
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => hf v
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    refine ⟨Q, hQ, ?_⟩
    rw [← hS0, mul_zero, Coverage.Digraph.halfWeight]
    have h1 : 0 ≤ ∑ v ∈ D.inN Q, f v := Finset.sum_nonneg fun v _ => hf v
    have h2 : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
    linarith
  · have hVne : Nonempty V := by
      by_contra h
      have : IsEmpty V := not_nonempty_iff.mp h
      have : S = 0 := by simp [S]
      linarith
    obtain ⟨v₀⟩ := hVne
    let Kset : Finset (Fin r) := Finset.univ.filter fun i => D.IsQuasiKernel (part i)
    have hKset_ne : Kset.Nonempty :=
      ⟨Φ (color v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_qk (color v₀)⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Kset.exists_max_image (fun i => D.halfWeight f (part i)) hKset_ne
    have hi₀_qk : D.IsQuasiKernel (part i₀) := (Finset.mem_filter.mp hi₀_mem).2
    refine ⟨part i₀, hi₀_qk, ?_⟩
    have hdouble : S * S ≤ 2 * (S * D.halfWeight f (part i₀)) := by
      have h1 : S * S = ∑ x : V, ∑ y : V, f x * f y := by
        dsimp only [S]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      have h2 : ∑ x : V, ∑ y : V, f x * f y ≤
          (∑ x : V, ∑ y : V, f x * (f y * hInd (part (Φ (color x))) y)) +
          (∑ x : V, ∑ y : V, f y * (f x * hInd (part (Φ (color y))) x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have hxy_nn : 0 ≤ f x * f y := mul_nonneg (hf x) (hf y)
        have hmul := mul_le_mul_of_nonneg_left (hpair x y) hxy_nn
        linarith
      have hterm1 : ∑ x : V, ∑ y : V, f x * (f y * hInd (part (Φ (color x))) y) ≤
          S * D.halfWeight f (part i₀) := by
        calc
          ∑ x : V, ∑ y : V, f x * (f y * hInd (part (Φ (color x))) y)
              = ∑ x : V, f x * D.halfWeight f (part (Φ (color x))) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [← Finset.mul_sum, hInd_sum]
          _ ≤ ∑ x : V, f x * D.halfWeight f (part i₀) :=
                Finset.sum_le_sum fun x _ =>
                  mul_le_mul_of_nonneg_left
                    (hi₀_max (Φ (color x))
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_qk (color x)⟩))
                    (hf x)
          _ = S * D.halfWeight f (part i₀) := by rw [← Finset.sum_mul]
      have hterm2 : ∑ x : V, ∑ y : V, f y * (f x * hInd (part (Φ (color y))) x) =
          ∑ x : V, ∑ y : V, f x * (f y * hInd (part (Φ (color x))) y) := Finset.sum_comm
      linarith
    nlinarith

/-- `DPCG.gammaCovHalf` corollary of `semicomplete_multipartite_hasHalfCovGe_half`. -/
theorem semicomplete_multipartite_dpcg_gammaCovHalf [Nonempty V]
    (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    {r : ℕ} (color : V → Fin r)
    (hproper : ∀ u v : V, D.adj u v → color u ≠ color v)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) :
    (1 / 2 : ℝ) ≤ DPCG.gammaCovHalf D :=
  (hasHalfCovGe_iff_le_dpcg_gammaCovHalf D (1 / 2)).mp
    (semicomplete_multipartite_hasHalfCovGe_half (dpcgToCov D) color hproper hsemi)

/-- Sink-free Erdős–Székely `2 * q₂(D) ≤ n` corollary for all semicomplete multipartite digraphs. -/
theorem semicomplete_multipartite_sinkFree_q2_le_half (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {r : ℕ} (color : V → Fin r)
    (hproper : ∀ u v : V, D.adj u v → color u ≠ color v)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) :
    2 * D.q2 ≤ Fintype.card V :=
  D.sinkFree_q2_le_half_of_hasCovGe_half hsf
    (D.hasCovGe_of_hasHalfCovGe (semicomplete_multipartite_hasHalfCovGe_half D color hproper hsemi))

/-- **Hereditary `TB_{2k+1}` Renormalization Lift (`Neon #19 Thm 2.3(2)` eq. (2.10)):**
    Every finite digraph `D` with `Δ⁻(D) ≤ k` (`k ≥ 1`, digons & sinks allowed, unbounded `Δ⁺`)
    satisfies `D.HasHalfCovGe (4 / (3 * k + 7))`! -/
theorem deltaIn_le_hasHalfCovGe_tb (D : Coverage.Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ k) :
    D.HasHalfCovGe (4 / (3 * (k : ℝ) + 7)) := by
  let η : ℝ := 4 / (3 * ((k : ℝ) + 1))
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  have hcov_her : ∀ W : Finset V, W.Nonempty → (D.induce W).HasCovGe η := by
    intro W _
    let H := covToHR (D.induce W)
    have hH_inDeg : ∀ x ∈ (Finset.univ : Finset {v : V // v ∈ W}), H.inDegOn Finset.univ x ≤ k := by
      intro x _
      have hcard : (H.inNbrsOn Finset.univ x).card ≤ (D.inN {x.1}).card := by
        have h1 : ((H.inNbrsOn Finset.univ x).image Subtype.val).card =
            (H.inNbrsOn Finset.univ x).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        rw [← h1]
        refine Finset.card_le_card fun u hu => ?_
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        exact (D.mem_inN).2 ⟨x.1, Finset.mem_singleton_self x.1, (H.mem_inNbrsOn.mp hy).2⟩
      exact hcard.trans (hΔ x.1)
    obtain ⟨col, hproper⟩ := exists_proper_coloring_of_inDegOn_le H Finset.univ k hH_inDeg
    intro f hf
    have hex_Q : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
        ∃ Q : Finset {v : V // v ∈ W}, (D.induce W).IsQuasiKernel Q ∧
          tbSet H Finset.univ k col π ⊆ (D.induce W).closedIn Q := by
      intro π
      obtain ⟨Q, hQ, hcov, _⟩ := H.target_lemma (tbSet H Finset.univ k col π)
        (tbSet_isKernelPerfect H Finset.univ k hproper π)
      have hH_eq : hrToCov H = D.induce W := rfl
      have hQ_cov : (D.induce W).IsQuasiKernel Q := by
        rw [← hH_eq]
        exact (hrToCov_isQuasiKernel_iff H Q).mpr hQ
      have hcl : (D.induce W).closedIn Q = H.closedIn Q := by
        rw [← hH_eq]
        exact hrToCov_closedIn_eq H Q
      exact ⟨Q, hQ_cov, hcl ▸ hcov⟩
    choose Qof hQof_qk hQof_cov using hex_Q
    let N : ℝ := ((2 * k + 1).factorial : ℝ)
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.factorial_pos (2 * k + 1)
    have havg : η * ∑ x : {v : V // v ∈ W}, f x ≤
        (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ (D.induce W).closedIn (Qof π), f x) / N := by
      have hstep1 : η * ∑ x : {v : V // v ∈ W}, f x ≤
          ∑ x : {v : V // v ∈ W}, f x *
            (((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              x ∈ tbSet H Finset.univ k col π)).card : ℝ) / N) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hη_le : η ≤ kappaTB k (H.inDegOn Finset.univ x) := by
          have h1 : η ≤ kappaTB k k := by
            have hu := kappa_TB_uniform (d := k + 1) (by omega)
            simpa [η, Nat.add_sub_cancel] using hu
          exact h1.trans (kappaTB_antitone (hH_inDeg x (Finset.mem_univ x)))
        have hprob := hη_le.trans (tbSet_coverage_prob H Finset.univ k hproper (Finset.mem_univ x))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hprob (hf x)
      have hstep2 : ∑ x : {v : V // v ∈ W}, f x *
            (((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
              x ∈ tbSet H Finset.univ k col π)).card : ℝ) / N) =
          (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ tbSet H Finset.univ k col π, f x) / N := by
        rw [Finset.sum_div]
        have hswap : ∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ tbSet H Finset.univ k col π, f x =
            ∑ x : {v : V // v ∈ W}, f x *
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * k + 1)) =>
                x ∈ tbSet H Finset.univ k col π)).card : ℝ) := by
          have h1 : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
              ∑ x ∈ tbSet H Finset.univ k col π, f x =
              ∑ x : {v : V // v ∈ W}, if x ∈ tbSet H Finset.univ k col π then f x else 0 := fun π => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [← Finset.sum_div, hswap, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hstep3 : (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ tbSet H Finset.univ k col π, f x) / N ≤
          (∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ (D.induce W).closedIn (Qof π), f x) / N :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun π _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (hQof_cov π) fun _ _ _ => hf _)
          (le_of_lt hN_pos)
      linarith
    obtain ⟨π₀, -, hmax⟩ := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).exists_max_image
      (fun π => ∑ x ∈ (D.induce W).closedIn (Qof π), f x) Finset.univ_nonempty
    refine ⟨Qof π₀, hQof_qk π₀, havg.trans ?_⟩
    rw [div_le_iff₀ hN_pos]
    calc
      ∑ π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ (D.induce W).closedIn (Qof π), f x
          ≤ ∑ _π : Equiv.Perm (Fin (2 * k + 1)), ∑ x ∈ (D.induce W).closedIn (Qof π₀), f x :=
            Finset.sum_le_sum fun π _ => hmax π (Finset.mem_univ π)
      _ = (∑ x ∈ (D.induce W).closedIn (Qof π₀), f x) * N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
  have hbridge := D.hereditary_renormalization_bridge hη_nn hcov_her
  have hval : η / (1 + η) = 4 / (3 * (k : ℝ) + 7) := by
    dsimp only [η]
    have h1 : (0 : ℝ) < 3 * ((k : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) < 3 * (k : ℝ) + 7 := by positivity
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  rwa [hval] at hbridge

end SemicompleteMultipartiteAndHereditaryLift

end DATG.Targets.ES.TotalBipartite
