/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.MeasuredStability
import DATG.Core.StationaryQuadratic
import Mathlib.Tactic

/-!
# DATG.Core.QuantileTransport — Weighted Quantile-Area Transport, Universal Quantile-Mean Bound, Lexicographic Blowup Subadditivity, & Unequal-Fiber Cycle Blowups `C_m[T_w]`

Core Engine #85 of Directed Arithmetic Tensor Geometry (`DATG`), formalizing `Astra 176` & `Neon 177`:

1. **Section 1 — Exact Finite Weighted Step-Function Quantile Area & Sorting Optimality:**
   - Exact closed-form integral `stepPosArea a b c = (1/2)((c - a)_+² - (c - b)_+²) = ∫_a^b (c - v)_+ dv`.
   - Subgradient inequality, convexity, Lipschitz/shift laws, and exact two-point swap optimality
     (`stepQuantileArea_sorted_le`), showing that nondecreasing rearrangement minimizes quantile area.
2. **Section 2 — Universal Quantile-Mean Area Theorem (`P(q) ≤ d̄² / 2`, `Neon 177` Thm 1.2) & Corollaries:**
   - Elementary finite-dimensional extreme-point induction proving `stepQuantileArea_le_mean_sq_div_two`
     for EVERY finite nondecreasing weighted profile `0 ≤ d_0 ≤ ... ≤ d_{n-1} ≤ W` (zero MeasureTheory!).
   - Weighted digraph quantile area `digraphQuantileArea D w` & non-edge deficit `nonEdgeDeficit D w`.
   - `three_P_le_h_of_density_le_one_third`: `|E|_w ≤ W² / 3 → 3 * P ≤ h` (even without `QFree 3`!).
   - `eight_P_le_three_h_of_shortcutFree`: shortcut-free `QFree 3` satisfies `8 * P ≤ 3 * h` (Mantel/Turán).
   - `three_P_le_h_of_K4Free_weighted`: oriented `K₄`-free underlying graph (incl. all weighted `I(7,2)`)
     satisfies `3 * P ≤ h` (via `StationaryQuadratic.motzkin_straus_cliqueFree`).
3. **Section 3 — Lexicographic Blowup Subadditivity & All Unequal-Fiber Cycle Blowups `C_m[T_w]` (`m ≥ 4`, `Neon 177` Thms 1.3 & 1.4):**
   - Exact non-edge deficit decomposition `nonEdgeDeficit_lex_eq`: `h(B[K]) = h(B[T_W]) + ∑ h(K_i)`.
   - Exact finite lexicographic quantile subadditivity (`digraphQuantileArea_lex_le_block_order`) and
     unconditional DAG/SCC reduction (`digraphQuantileArea_lex_dag_le_sum`).
   - Arc-Telescoping Tail Vanishing (`cycleBlowup_cdf_ge_id`): for ALL `m ≥ 4`, `F(y) ≥ y` for all
     `y ≥ m₁ + m₂`.
   - Exact `C_4[T_w]` 3-regime SOS theorem (`fourCycleBlowup_three_P_le_h`) with exact equality
     characterization `3 * P = h ↔ w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3`.
   - All longer cycles `m ≥ 5` (`fiveCycleOrMoreBlowup_three_P_le_h`): `3 * P(C_m[T_w]) ≤ h(C_m[T_w])`
     for all `m ≥ 5` and all unequal weights `w ≥ 0`.
-/

namespace DATG.Core.QuantileTransport

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.StationaryQuadratic

/-! ## Section 1: Exact Piecewise-Linear Step Quantile Area, Convexity, & Sorting Optimality -/

section StepQuantileAPI

/-- Exact Riemann integral `∫_a^b (c - v)_+ dv = (1/2) * ((max 0 (c - a))² - (max 0 (c - b))²)`. -/
noncomputable def stepPosArea (a b c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((max 0 (c - a)) ^ 2 - (max 0 (c - b)) ^ 2)

lemma stepPosArea_nonneg {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    0 ≤ stepPosArea a b c := by
  unfold stepPosArea
  have h1 : 0 ≤ max 0 (c - b) := le_max_left _ _
  have h2 : max 0 (c - b) ≤ max 0 (c - a) := max_le_max_left 0 (by linarith)
  nlinarith

lemma stepPosArea_self (a c : ℝ) : stepPosArea a a c = 0 := by
  simp [stepPosArea]

lemma stepPosArea_add {a b e : ℝ} (c : ℝ) :
    stepPosArea a b c + stepPosArea b e c = stepPosArea a e c := by
  unfold stepPosArea; ring

lemma stepPosArea_shift (a b c s : ℝ) :
    stepPosArea (a + s) (b + s) (c + s) = stepPosArea a b c := by
  unfold stepPosArea
  have h1 : c + s - (a + s) = c - a := by ring
  have h2 : c + s - (b + s) = c - b := by ring
  rw [h1, h2]

lemma stepPosArea_eq_zero_of_le {a b c : ℝ} (hab : a ≤ b) (hca : c ≤ a) :
    stepPosArea a b c = 0 := by
  unfold stepPosArea
  rw [max_eq_left (by linarith : c - a ≤ 0), max_eq_left (by linarith : c - b ≤ 0)]
  ring

lemma stepPosArea_eq_mid {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    stepPosArea a b c = (c - a) ^ 2 / 2 := by
  unfold stepPosArea
  rw [max_eq_right (by linarith : 0 ≤ c - a), max_eq_left (by linarith : c - b ≤ 0)]
  ring

lemma stepPosArea_eq_above {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    stepPosArea a b c = (b - a) * (c - (a + b) / 2) := by
  unfold stepPosArea
  rw [max_eq_right (by linarith : 0 ≤ c - a), max_eq_right (by linarith : 0 ≤ c - b)]
  ring

lemma stepPosArea_mono_c {a b c₁ c₂ : ℝ} (hab : a ≤ b) (hc : c₁ ≤ c₂) :
    stepPosArea a b c₁ ≤ stepPosArea a b c₂ := by
  rcases le_or_gt c₁ a with h1 | h1
  · rw [stepPosArea_eq_zero_of_le hab h1]; exact stepPosArea_nonneg hab c₂
  · rcases le_or_gt c₁ b with h2 | h2
    · rw [stepPosArea_eq_mid h1.le h2]
      rcases le_or_gt c₂ b with h3 | h3
      · rw [stepPosArea_eq_mid (by linarith) h3]; nlinarith
      · rw [stepPosArea_eq_above hab h3.le]; nlinarith
    · rw [stepPosArea_eq_above hab h2.le, stepPosArea_eq_above hab (by linarith)]; nlinarith

/-- Exact subgradient inequality for `c ↦ stepPosArea a b c`:
`stepPosArea a b c + min (b - a) (max 0 (c - a)) * (c' - c) ≤ stepPosArea a b c'`. -/
lemma stepPosArea_subgrad {a b : ℝ} (hab : a ≤ b) (c c' : ℝ) :
    stepPosArea a b c + min (b - a) (max 0 (c - a)) * (c' - c) ≤ stepPosArea a b c' := by
  rcases le_or_gt c a with hca | hca
  · rw [stepPosArea_eq_zero_of_le hab hca, max_eq_left (by linarith : c - a ≤ 0),
      min_eq_right (by linarith : (0 : ℝ) ≤ b - a)]
    simpa using stepPosArea_nonneg hab c'
  · rcases le_or_gt c b with hcb | hcb
    · rw [stepPosArea_eq_mid hca.le hcb, max_eq_right (by linarith : 0 ≤ c - a),
        min_eq_right (by linarith : c - a ≤ b - a)]
      rcases le_or_gt c' a with h1 | h1
      · rw [stepPosArea_eq_zero_of_le hab h1]; nlinarith
      · rcases le_or_gt c' b with h2 | h2
        · rw [stepPosArea_eq_mid h1.le h2]; nlinarith [sq_nonneg (c' - c)]
        · rw [stepPosArea_eq_above hab h2.le]; nlinarith [sq_nonneg (b - c)]
    · rw [stepPosArea_eq_above hab hcb.le, max_eq_right (by linarith : 0 ≤ c - a),
        min_eq_left (by linarith : b - a ≤ c - a)]
      rcases le_or_gt c' a with h1 | h1
      · rw [stepPosArea_eq_zero_of_le hab h1]; nlinarith
      · rcases le_or_gt c' b with h2 | h2
        · rw [stepPosArea_eq_mid h1.le h2]; nlinarith [sq_nonneg (b - c')]
        · rw [stepPosArea_eq_above hab h2.le]; nlinarith

/-- Convexity of `c ↦ stepPosArea a b c`. -/
lemma stepPosArea_convex {a b : ℝ} (hab : a ≤ b) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (c₁ c₂ : ℝ) :
    stepPosArea a b ((1 - θ) * c₁ + θ * c₂) ≤
      (1 - θ) * stepPosArea a b c₁ + θ * stepPosArea a b c₂ := by
  set c := (1 - θ) * c₁ + θ * c₂
  set g := min (b - a) (max 0 (c - a))
  have h1 := stepPosArea_subgrad hab c c₁
  have h2 := stepPosArea_subgrad hab c c₂
  have hlin : (1 - θ) * (c₁ - c) + θ * (c₂ - c) = 0 := by simp [c]; ring
  nlinarith

/-- Upper Lipschitz / subadditivity bound:
`stepPosArea a b (c + α) ≤ (b - a) * max 0 α + stepPosArea a b c`. -/
lemma stepPosArea_add_le {a b : ℝ} (hab : a ≤ b) (c α : ℝ) :
    stepPosArea a b (c + α) ≤ (b - a) * max 0 α + stepPosArea a b c := by
  rcases le_or_gt α 0 with hα | hα
  · rw [max_eq_left hα, mul_zero, zero_add]
    exact stepPosArea_mono_c hab (by linarith)
  · rw [max_eq_right hα.le]
    have hsg := stepPosArea_subgrad hab (c + α) c
    have hmin : min (b - a) (max 0 (c + α - a)) ≤ b - a := min_le_left _ _
    have hmul : min (b - a) (max 0 (c + α - a)) * α ≤ (b - a) * α :=
      mul_le_mul_of_nonneg_right hmin hα.le
    nlinarith

/-- Two-point adjacent swap optimality for `stepPosArea`: if `d₂ ≤ d₁` and `w₁, w₂ ≥ 0`,
placing `(w₂, d₂)` before `(w₁, d₁)` does not increase the quantile area. -/
lemma stepPosArea_adjacent_swap_le {a w₁ w₂ d₁ d₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hd : d₂ ≤ d₁) :
    stepPosArea a (a + w₂) d₂ + stepPosArea (a + w₂) (a + w₂ + w₁) d₁ ≤
      stepPosArea a (a + w₁) d₁ + stepPosArea (a + w₁) (a + w₁ + w₂) d₂ := by
  -- Use convexity of `H(t) = stepPosArea (-d₁) (-d₂) (-t) = ((d₁ - t)_+² - (d₂ - t)_+²) / 2`!
  let H : ℝ → ℝ := fun t => stepPosArea (-d₁) (-d₂) (-t)
  have hdiff :
      (stepPosArea a (a + w₁) d₁ + stepPosArea (a + w₁) (a + w₁ + w₂) d₂) -
      (stepPosArea a (a + w₂) d₂ + stepPosArea (a + w₂) (a + w₂ + w₁) d₁) =
      H a + H (a + w₁ + w₂) - H (a + w₁) - H (a + w₂) := by
    simp only [H, stepPosArea]
    have h1 : ∀ t : ℝ, -t - -d₁ = d₁ - t := fun t => by ring
    have h2 : ∀ t : ℝ, -t - -d₂ = d₂ - t := fun t => by ring
    have h3 : a + w₂ + w₁ = a + w₁ + w₂ := by ring
    simp only [h1, h2, h3]
    ring
  suffices hconv : H (a + w₁) + H (a + w₂) ≤ H a + H (a + w₁ + w₂) by linarith
  by_cases hsum : w₁ + w₂ = 0
  · have hw10 : w₁ = 0 := by linarith
    have hw20 : w₂ = 0 := by linarith
    simp [hw10, hw20]
  · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    let θ := w₁ / (w₁ + w₂)
    have hθ0 : 0 ≤ θ := div_nonneg hw₁ hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hle_d : -d₁ ≤ -d₂ := by linarith
    have hA : -(a + w₁) = (1 - θ) * (-a) + θ * (-(a + w₁ + w₂)) := by
      dsimp only [θ]; field_simp [ne_of_gt hpos]; ring
    have hB : -(a + w₂) = θ * (-a) + (1 - θ) * (-(a + w₁ + w₂)) := by
      dsimp only [θ]; field_simp [ne_of_gt hpos]; ring
    have h1 := stepPosArea_convex hle_d hθ0 hθ1 (-a) (-(a + w₁ + w₂))
    have h2 := stepPosArea_convex hle_d (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ ≤ 1)
      (-a) (-(a + w₁ + w₂))
    have h1' : H (a + w₁) ≤ (1 - θ) * H a + θ * H (a + w₁ + w₂) := by
      dsimp only [H]; rwa [hA]
    have h2' : H (a + w₂) ≤ θ * H a + (1 - θ) * H (a + w₁ + w₂) := by
      dsimp only [H]
      rw [hB]
      simpa [show (1 - (1 - θ)) = θ by ring] using h2
    linarith

/-- Cumulative prefix rank `∑_{j < k} w j` for a weight vector `w : Fin n → ℝ`. -/
def prefixRank {n : ℕ} (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j : Fin n, if j.1 < k.1 then w j else 0

lemma prefixRank_zero {n : ℕ} (w : Fin n → ℝ) (h0 : 0 < n) :
    prefixRank w ⟨0, h0⟩ = 0 := by
  simp [prefixRank]

lemma prefixRank_succ {n : ℕ} (w : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n) :
    prefixRank w ⟨k + 1, hk⟩ = prefixRank w ⟨k, by omega⟩ + w ⟨k, by omega⟩ := by
  unfold prefixRank
  have hsplit : ∀ j : Fin n, (if j.1 < k + 1 then w j else 0) =
      (if j.1 < k then w j else 0) + (if j = ⟨k, by omega⟩ then w j else 0) := by
    intro j
    by_cases h1 : j.1 < k
    · have h2 : j.1 < k + 1 := by omega
      have h3 : j ≠ ⟨k, by omega⟩ := fun h => by rw [h] at h1; dsimp only at h1; omega
      simp [h1, h2, h3]
    · by_cases h2 : j = ⟨k, by omega⟩
      · rw [h2]; simp
      · have h3 : ¬ j.1 < k + 1 := by
          intro hlt; apply h2; apply Fin.ext; dsimp only; omega
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

lemma prefixRank_last_add {n : ℕ} (w : Fin n → ℝ) (hpos : 0 < n) :
    prefixRank w ⟨n - 1, by omega⟩ + w ⟨n - 1, by omega⟩ = ∑ j : Fin n, w j := by
  unfold prefixRank
  have hsplit : ∀ j : Fin n, w j =
      (if j.1 < n - 1 then w j else 0) + (if j = ⟨n - 1, by omega⟩ then w j else 0) := by
    intro j
    by_cases h1 : j.1 < n - 1
    · have h2 : j ≠ ⟨n - 1, by omega⟩ := fun h => by rw [h] at h1; dsimp only at h1; omega
      simp [h1, h2]
    · have h2 : j = ⟨n - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [h2]; simp
  conv_rhs => rw [Finset.sum_congr rfl fun j _ => hsplit j]
  rw [Finset.sum_add_distrib]
  simp

/-- Finite weighted step-function quantile area `P(w, d) = ∑_k ∫_{R_k}^{R_k + w_k} (d_k - v)_+ dv`. -/
noncomputable def stepQuantileArea {n : ℕ} (w d : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, stepPosArea (prefixRank w k) (prefixRank w k + w k) (d k)

lemma stepQuantileArea_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (d : Fin n → ℝ) :
    0 ≤ stepQuantileArea w d :=
  Finset.sum_nonneg fun k _ => stepPosArea_nonneg (by linarith [hw k]) (d k)

/-- Adjacent transposition of `(w, d)` at `(k, k + 1)` when `d (k+1) ≤ d k` does not increase
`stepQuantileArea`. -/
lemma stepQuantileArea_swap_adj_le {n : ℕ} (w d : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k : ℕ) (hk : k + 1 < n)
    (hd : d ⟨k + 1, hk⟩ ≤ d ⟨k, by omega⟩) :
    let i₀ : Fin n := ⟨k, by omega⟩
    let i₁ : Fin n := ⟨k + 1, hk⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
    stepQuantileArea (w ∘ σ) (d ∘ σ) ≤ stepQuantileArea w d := by
  intro i₀ i₁ σ
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hrank_other : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ →
      prefixRank (w ∘ σ) j = prefixRank w j := by
    intro j hj0 hj1
    unfold prefixRank
    by_cases hlt : j.1 < k
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.1 < j.1
      · have ht0 : t ≠ i₀ := fun h => by subst h; dsimp [i₀] at ht; omega
        have ht1 : t ≠ i₁ := fun h => by subst h; dsimp [i₁] at ht; omega
        simp [ht, σ, Equiv.swap_apply_of_ne_of_ne ht0 ht1]
      · simp [ht]
    · have hgt : k + 1 < j.1 := by
        have h0 : j.1 ≠ k := fun h => hj0 (Fin.ext h)
        have h1 : j.1 ≠ k + 1 := fun h => hj1 (Fin.ext h)
        omega
      have hbi : ∀ t : Fin n, (σ t).1 < j.1 ↔ t.1 < j.1 := by
        intro t
        by_cases ht0 : t = i₀
        · subst ht0; simp [σ, i₀, i₁, hgt]; omega
        · by_cases ht1 : t = i₁
          · subst ht1; simp [σ, i₀, i₁, hgt]; omega
          · simp [σ, Equiv.swap_apply_of_ne_of_ne ht0 ht1]
      refine Fintype.sum_equiv σ _ _ fun t => ?_
      simp [hbi t]
  have hrank0 : prefixRank (w ∘ σ) i₀ = prefixRank w i₀ := by
    unfold prefixRank
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.1 < k
    · have ht0 : t ≠ i₀ := fun h => by subst h; dsimp [i₀] at ht; omega
      have ht1 : t ≠ i₁ := fun h => by subst h; dsimp [i₁] at ht; omega
      simp [i₀, ht, σ, Equiv.swap_apply_of_ne_of_ne ht0 ht1]
    · simp [i₀, ht]
  have hrank1_orig : prefixRank w i₁ = prefixRank w i₀ + w i₀ := prefixRank_succ w k hk
  have hrank1_new : prefixRank (w ∘ σ) i₁ = prefixRank w i₀ + w i₁ := by
    have h1 := prefixRank_succ (w ∘ σ) k hk
    change prefixRank (w ∘ σ) i₁ = prefixRank (w ∘ σ) i₀ + w (σ i₀) at h1
    rw [h1, hrank0, Equiv.swap_apply_left]
  -- Split both sums into `{i₀, i₁}` and the complement.
  have hpair_eq : ∀ f : Fin n → ℝ,
      ∑ j : Fin n, f j = f i₀ + f i₁ + ∑ j ∈ Finset.univ \ ({i₀, i₁} : Finset (Fin n)), f j := by
    intro f
    have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne, add_comm]
  unfold stepQuantileArea
  rw [hpair_eq, hpair_eq]
  have hrest :
      ∑ j ∈ Finset.univ \ ({i₀, i₁} : Finset (Fin n)),
        stepPosArea (prefixRank (w ∘ σ) j) (prefixRank (w ∘ σ) j + (w ∘ σ) j) ((d ∘ σ) j) =
      ∑ j ∈ Finset.univ \ ({i₀, i₁} : Finset (Fin n)),
        stepPosArea (prefixRank w j) (prefixRank w j + w j) (d j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjnot : j ∉ ({i₀, i₁} : Finset (Fin n)) := (Finset.mem_sdiff.mp hj).2
    have hj0 : j ≠ i₀ := fun h => hjnot (by simp [h])
    have hj1 : j ≠ i₁ := fun h => hjnot (by simp [h])
    rw [hrank_other j hj0 hj1]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  rw [hrest]
  have hswap_step := stepPosArea_adjacent_swap_le (a := prefixRank w i₀)
    (hw i₀) (hw i₁) hd
  have h0s : (w ∘ σ) i₀ = w i₁ ∧ (d ∘ σ) i₀ = d i₁ := by simp [σ]
  have h1s : (w ∘ σ) i₁ = w i₀ ∧ (d ∘ σ) i₁ = d i₀ := by simp [σ]
  rw [hrank0, hrank1_new, hrank1_orig, h0s.1, h0s.2, h1s.1, h1s.2]
  linarith

/-- Exact fiber-telescoping formula for a single level `v` of a monotone profile `d`. -/
lemma stepQuantileArea_fiber_eq {n : ℕ} (w d : Fin n → ℝ) (hm : Monotone d) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => d k = v),
      stepPosArea (prefixRank w k) (prefixRank w k + w k) v =
    stepPosArea (∑ j : Fin n, if d j < v then w j else 0)
      ((∑ j : Fin n, if d j < v then w j else 0) + ∑ j : Fin n, if d j = v then w j else 0) v := by
  let Sv := Finset.univ.filter fun k : Fin n => d k = v
  by_cases hSv : Sv.Nonempty
  · obtain ⟨kMin, hkMin_mem, hkMin_le⟩ := Sv.exists_min_image Fin.val hSv
    obtain ⟨kMax, hkMax_mem, hkMax_ge⟩ := Sv.exists_max_image Fin.val hSv
    have hcontig : ∀ k : Fin n, k ∈ Sv ↔ kMin.1 ≤ k.1 ∧ k.1 ≤ kMax.1 := by
      intro k; constructor
      · intro hk; exact ⟨hkMin_le k hk, hkMax_ge k hk⟩
      · rintro ⟨h1, h2⟩
        have ha := hm (Fin.le_def.mpr h1); rw [(Finset.mem_filter.mp hkMin_mem).2] at ha
        have hb := hm (Fin.le_def.mpr h2); rw [(Finset.mem_filter.mp hkMax_mem).2] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_antisymm hb ha⟩
    have htelesc : ∀ (r : ℕ) (hr : kMin.1 + r < n),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + r),
          stepPosArea (prefixRank w k) (prefixRank w k + w k) v =
        stepPosArea (prefixRank w kMin)
          (prefixRank w ⟨kMin.1 + r, hr⟩ + w ⟨kMin.1 + r, hr⟩) v := by
      intro r; induction r with
      | zero =>
        intro hr
        have hs : (Finset.univ.filter fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + 0) = {kMin} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            add_zero, Fin.ext_iff]; omega
        rw [hs, Finset.sum_singleton]; rfl
      | succ r ihr =>
        intro hr
        let kN : Fin n := ⟨kMin.1 + (r + 1), hr⟩
        have hs : (Finset.univ.filter fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + (r + 1)) =
            insert kN (Finset.univ.filter fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + r) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kN]; omega
        have hnot : kN ∉ Finset.univ.filter (fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + r) := by simp [kN]
        have hsucc : prefixRank w kN =
            prefixRank w ⟨kMin.1 + r, by omega⟩ + w ⟨kMin.1 + r, by omega⟩ :=
          prefixRank_succ w (kMin.1 + r) hr
        rw [hs, Finset.sum_insert hnot, ihr (by omega), add_comm, ← hsucc, stepPosArea_add]
    have hSv_int : Sv = Finset.univ.filter fun k : Fin n => kMin.1 ≤ k.1 ∧ k.1 ≤ kMin.1 + (kMax.1 - kMin.1) := by
      ext k; have := hkMin_le kMax hkMax_mem; rw [hcontig k]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    change ∑ k ∈ Sv, _ = _
    rw [hSv_int, htelesc (kMax.1 - kMin.1) (by have := hkMin_le kMax hkMax_mem; omega)]
    have hL : prefixRank w kMin = ∑ j : Fin n, if d j < v then w j else 0 := by
      unfold prefixRank
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j.1 < kMin.1 ↔ d j < v := by
        constructor
        · intro hlt
          have hle := hm (Fin.le_def.mpr hlt.le); rw [(Finset.mem_filter.mp hkMin_mem).2] at hle
          have hne : d j ≠ v := fun heq => by
            have := hkMin_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩); omega
          exact lt_of_le_of_ne hle hne
        · intro hlt; by_contra hge
          have hle := hm (Fin.le_def.mpr (by omega : kMin.1 ≤ j.1))
          rw [(Finset.mem_filter.mp hkMin_mem).2] at hle; linarith
      simp [hiff]
    have hR : prefixRank w ⟨kMin.1 + (kMax.1 - kMin.1), by have := hkMin_le kMax hkMax_mem; omega⟩ +
        w ⟨kMin.1 + (kMax.1 - kMin.1), by have := hkMin_le kMax hkMax_mem; omega⟩ =
        (∑ j : Fin n, if d j < v then w j else 0) + ∑ j : Fin n, if d j = v then w j else 0 := by
      have hkM : (⟨kMin.1 + (kMax.1 - kMin.1), by have := hkMin_le kMax hkMax_mem; omega⟩ : Fin n) = kMax := by
        apply Fin.ext; dsimp only; have := hkMin_le kMax hkMax_mem; omega
      rw [hkM]
      unfold prefixRank
      have hsum_le : (∑ j : Fin n, if j.1 < kMax.1 then w j else 0) + w kMax =
          ∑ j : Fin n, if j.1 ≤ kMax.1 then w j else 0 := by
        have hsp : ∀ j : Fin n, (if j.1 ≤ kMax.1 then w j else 0) =
            (if j.1 < kMax.1 then w j else 0) + (if j = kMax then w j else 0) := by
          intro j; by_cases h1 : j.1 < kMax.1
          · have hne : j ≠ kMax := fun h => by rw [h] at h1; omega
            simp [h1, h1.le, hne]
          · by_cases h2 : j = kMax
            · rw [h2]; simp
            · have h3 : ¬ j.1 ≤ kMax.1 := fun hle => h2 (Fin.ext (by omega))
              simp [h1, h2, h3]
        conv_rhs => rw [Finset.sum_congr rfl fun j _ => hsp j]
        rw [Finset.sum_add_distrib]; simp
      rw [hsum_le, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j.1 ≤ kMax.1 ↔ d j ≤ v := by
        constructor
        · intro hle; have := hm (Fin.le_def.mpr hle); rwa [(Finset.mem_filter.mp hkMax_mem).2] at this
        · intro hle; by_contra hgt
          have hge := hm (Fin.le_def.mpr (by omega : kMax.1 ≤ j.1))
          rw [(Finset.mem_filter.mp hkMax_mem).2] at hge
          have := hkMax_ge j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_antisymm hle hge⟩); omega
      by_cases hlt : d j < v
      · simp [hiff.mpr hlt.le, hlt, ne_of_lt hlt]
      · by_cases heq : d j = v
        · simp [hiff.mpr heq.le, heq]
        · have hnotle : ¬ d j ≤ v := fun h => heq (le_antisymm h (le_of_not_gt hlt))
          simp [mt hiff.mp hnotle, hlt, heq]
    rw [hL, hR]
  · have hzero_sum : (∑ j : Fin n, if d j = v then w j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : d j = v
      · exact False.elim (hSv ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      · simp [hj]
    have hSv_emp : Sv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSv
    change ∑ k ∈ Sv, _ = _
    rw [hSv_emp, Finset.sum_empty, hzero_sum, add_zero, stepPosArea_self]

/-- Any two monotone enumerations of the same weighted profile `(w, f)` have the exact same
`stepQuantileArea` (tie-ordering invariance). -/
lemma stepQuantileArea_eq_of_monotone_equiv {n : ℕ} {α : Type*} [Fintype α]
    (w f : α → ℝ) (σ₁ σ₂ : Fin n ≃ α)
    (hm₁ : Monotone (f ∘ σ₁)) (hm₂ : Monotone (f ∘ σ₂)) :
    stepQuantileArea (w ∘ σ₁) (f ∘ σ₁) = stepQuantileArea (w ∘ σ₂) (f ∘ σ₂) := by
  have hgroup : ∀ (σ : Fin n ≃ α), Monotone (f ∘ σ) →
      stepQuantileArea (w ∘ σ) (f ∘ σ) =
      ∑ c ∈ Finset.univ.image f,
        stepPosArea (∑ u : α, if f u < c then w u else 0)
          ((∑ u : α, if f u < c then w u else 0) + ∑ u : α, if f u = c then w u else 0) c := by
    intro σ hm
    unfold stepQuantileArea
    rw [← Finset.sum_fiberwise_of_maps_to (g := f ∘ σ) (t := Finset.univ.image f)
      (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ (σ i)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun x : Fin n => (f ∘ σ) x = c),
        stepPosArea (prefixRank (w ∘ σ) i) (prefixRank (w ∘ σ) i + (w ∘ σ) i) ((f ∘ σ) i) =
        ∑ i ∈ Finset.univ.filter (fun x : Fin n => (f ∘ σ) x = c),
        stepPosArea (prefixRank (w ∘ σ) i) (prefixRank (w ∘ σ) i + (w ∘ σ) i) c :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, stepQuantileArea_fiber_eq (w ∘ σ) (f ∘ σ) hm c]
    have h1 : (∑ j : Fin n, if (f ∘ σ) j < c then (w ∘ σ) j else 0) =
        ∑ u : α, if f u < c then w u else 0 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have h2 : (∑ j : Fin n, if (f ∘ σ) j = c then (w ∘ σ) j else 0) =
        ∑ u : α, if f u = c then w u else 0 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [h1, h2]
  rw [hgroup σ₁ hm₁, hgroup σ₂ hm₂]

/-- **Global Rearrangement / Sorting Optimality:**
For ANY weight vector `w ≥ 0` and ANY value vector `d : Fin n → ℝ`, sorting `d` in nondecreasing
order (`τ = Tuple.sort d`) achieves `stepQuantileArea (w ∘ τ) (d ∘ τ) ≤ stepQuantileArea w d`. -/
theorem stepQuantileArea_sorted_le {n : ℕ} (w d : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let τ : Equiv.Perm (Fin n) := Tuple.sort d
    stepQuantileArea (w ∘ τ) (d ∘ τ) ≤ stepQuantileArea w d := by
  suffices h : ∀ (m : ℕ) (w d : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ d p.2 < d p.1).card = m →
      ∃ σ : Equiv.Perm (Fin n), Monotone (d ∘ σ) ∧ stepQuantileArea (w ∘ σ) (d ∘ σ) ≤ stepQuantileArea w d by
    intro τ
    obtain ⟨σ, hσ_mono, hσ_le⟩ := h _ w d hw rfl
    rw [stepQuantileArea_eq_of_monotone_equiv w d τ σ (Tuple.monotone_sort d) hσ_mono]
    exact hσ_le
  -- Prove the inversion-count induction!
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w d hw hm
    by_cases hmono : Monotone d
    · exact ⟨Equiv.refl _, hmono, le_rfl⟩
    · -- Find an adjacent inversion `k` with `d (k+1) < d k`.
      have hex_adj : ∃ (k : ℕ) (hk : k + 1 < n), d ⟨k + 1, hk⟩ < d ⟨k, by omega⟩ := by
        by_contra hno
        push Not at hno
        apply hmono
        intro a b hab
        have hstep : ∀ (r : ℕ) (hr : a.1 + r < n), d a ≤ d ⟨a.1 + r, hr⟩ := by
          intro r
          induction r with
          | zero => intro _; exact le_rfl
          | succ r ihr =>
            intro hr
            exact (ihr (by omega)).trans (hno (a.1 + r) hr)
        have hbeq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hbeq]
        exact hstep (b.1 - a.1) (by omega)
      obtain ⟨k, hk, hdk⟩ := hex_adj
      let i₀ : Fin n := ⟨k, by omega⟩
      let i₁ : Fin n := ⟨k + 1, hk⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
      have hswap_le : stepQuantileArea (w ∘ σ) (d ∘ σ) ≤ stepQuantileArea w d :=
        stepQuantileArea_swap_adj_le w d hw k hk hdk.le
      -- Inversion count strictly drops by 1!
      have hinv_lt : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1.1 < p.2.1 ∧ (d ∘ σ) p.2 < (d ∘ σ) p.1).card < m := by
        rw [← hm]
        let S1 := Finset.univ.filter fun p : Fin n × Fin n =>
          p.1.1 < p.2.1 ∧ (d ∘ σ) p.2 < (d ∘ σ) p.1
        let S2 := Finset.univ.filter fun p : Fin n × Fin n =>
          p.1.1 < p.2.1 ∧ d p.2 < d p.1
        have hinj : Finset.card S1 ≤ (S2.erase (i₀, i₁)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (σ p.1, σ p.2)) ?_ ?_
          · rintro ⟨a, b⟩ hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hdlt⟩
            dsimp only at hlt hdlt
            have hp_ne : (a, b) ≠ (i₀, i₁) := by
              intro heq
              have ha : a = i₀ := congrArg Prod.fst heq
              have hb : b = i₁ := congrArg Prod.snd heq
              rw [ha, hb] at hdlt
              simp only [Function.comp_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hdlt
              linarith
            have hne_img : (σ a, σ b) ≠ (i₀, i₁) := by
              intro heq
              have h1 : σ a = i₀ := congrArg Prod.fst heq
              have h2 : σ b = i₁ := congrArg Prod.snd heq
              have hp1 : a = i₁ := by simpa [σ] using congrArg σ h1
              have hp2 : b = i₀ := by simpa [σ] using congrArg σ h2
              rw [hp1, hp2] at hlt
              dsimp [i₀, i₁] at hlt; omega
            have hlt_img : (σ a).1 < (σ b).1 := by
              by_cases ha0 : a = i₀
              · subst ha0
                have hb1 : b ≠ i₁ := fun h => hp_ne (Prod.ext rfl h)
                have hb0 : b ≠ i₀ := fun h => by subst h; omega
                rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                have : b.1 ≠ k + 1 := fun h => hb1 (Fin.ext h)
                dsimp [i₀, i₁] at hlt ⊢; omega
              · by_cases ha1 : a = i₁
                · subst ha1
                  have hb0 : b ≠ i₀ := fun h => by subst h; dsimp [i₀, i₁] at hlt; omega
                  have hb1 : b ≠ i₁ := fun h => by subst h; omega
                  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                  dsimp [i₀, i₁] at hlt ⊢; omega
                · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
                  by_cases hb0 : b = i₀
                  · subst hb0; rw [Equiv.swap_apply_left]; dsimp [i₀, i₁] at hlt ⊢; omega
                  · by_cases hb1 : b = i₁
                    · subst hb1; rw [Equiv.swap_apply_right]
                      have : a.1 ≠ k := fun h => ha0 (Fin.ext h)
                      dsimp [i₀, i₁] at hlt ⊢; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hlt
            exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_img, hdlt⟩⟩
          · intro p _ q _ heq
            exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
        have hmem_pair : (i₀, i₁) ∈ S2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀, i₁]; omega, hdk⟩
        have hcard_er : (S2.erase (i₀, i₁)).card < S2.card := Finset.card_erase_lt_of_mem hmem_pair
        exact lt_of_le_of_lt hinj hcard_er
      obtain ⟨σ', hσ'_mono, hσ'_le⟩ := ih _ hinv_lt (w ∘ σ) (d ∘ σ) (fun i => hw (σ i)) rfl
      refine ⟨σ * σ', ?_, ?_⟩
      · simpa [Function.comp_def, Equiv.Perm.mul_apply] using hσ'_mono
      · have hw_comp : w ∘ ⇑(σ * σ') = (w ∘ ⇑σ) ∘ ⇑σ' := by ext i; rfl
        have hd_comp : d ∘ ⇑(σ * σ') = (d ∘ ⇑σ) ∘ ⇑σ' := by ext i; rfl
        rw [hw_comp, hd_comp]
        exact hσ'_le.trans hswap_le

end StepQuantileAPI

/-! ## Section 2: Universal Quantile-Mean Area Theorem (`P(q) ≤ d̄² / 2`) & Corollaries -/

section UniversalQuantileMean

/-- **3-Regime Two-Level Algebraic Core (`Neon 177` Thm 1.2):**
For `0 ≤ t₁ ≤ t₂ ≤ a` (`0 < a`) and `0 ≤ c ≤ a`, the 2-level profile (`0` on `[0, t₁)`,
`c` on `[t₁, t₂)`, `a` on `[t₂, a)`) satisfies `2 * a² * P ≤ (c * (t₂ - t₁) + a * (a - t₂))²`. -/
lemma twoLevel_quantile_mean_sq_bound {a t₁ t₂ c : ℝ}
    (ha : 0 < a) (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2a : t₂ ≤ a)
    (hc0 : 0 ≤ c) (hca : c ≤ a) :
    2 * a ^ 2 * (stepPosArea 0 t₁ 0 + stepPosArea t₁ t₂ c + stepPosArea t₂ a a) ≤
      (c * (t₂ - t₁) + a * (a - t₂)) ^ 2 := by
  set x := t₂ - t₁
  set y := a - t₂
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hzero : stepPosArea 0 t₁ 0 = 0 := stepPosArea_eq_zero_of_le ht1 le_rfl
  have htop : stepPosArea t₂ a a = y ^ 2 / 2 := by
    rw [stepPosArea_eq_mid ht2a le_rfl]
  rw [hzero, htop, zero_add]
  rcases le_or_gt c t₁ with h1 | h1
  · -- Regime 1: `c ≤ t₁`
    rw [stepPosArea_eq_zero_of_le ht12 h1, zero_add]
    have hcx : 0 ≤ c * x := mul_nonneg hc0 hx
    nlinarith [mul_nonneg ha.le hy]
  · rcases le_or_gt c t₂ with h2 | h2
    · -- Regime 2: `t₁ < c ≤ t₂`: concave quadratic `g(c) = (cx+ay)² - a²((c-t₁)² + y²)` on `[t₁, t₂]`.
      rw [stepPosArea_eq_mid h1.le h2]
      have hgt1 : 0 ≤ (t₁ * x + a * y) ^ 2 - a ^ 2 * y ^ 2 := by
        have htx : 0 ≤ t₁ * x := mul_nonneg ht1 hx
        nlinarith [mul_nonneg ha.le hy]
      have hgt2 : 0 ≤ (t₂ * x + a * y) ^ 2 - a ^ 2 * (x ^ 2 + y ^ 2) := by
        have hid : (t₂ * x + a * y) ^ 2 - a ^ 2 * (x ^ 2 + y ^ 2) =
            x * y * (2 * a * t₁ + x * y) := by
          dsimp only [x, y]; ring
        rw [hid]
        exact mul_nonneg (mul_nonneg hx hy) (by nlinarith [mul_nonneg ha.le ht1, mul_nonneg hx hy])
      -- Concavity: `c ∈ [t₁, t₂]` gives `g(c) ≥ ((t₂ - c) g(t₁) + (c - t₁) g(t₂)) / x`!
      have hx_pos : 0 < x := by linarith
      have hident : x * ((c * x + a * y) ^ 2 - a ^ 2 * ((c - t₁) ^ 2 + y ^ 2)) =
          (t₂ - c) * ((t₁ * x + a * y) ^ 2 - a ^ 2 * y ^ 2) +
          (c - t₁) * ((t₂ * x + a * y) ^ 2 - a ^ 2 * (x ^ 2 + y ^ 2)) +
          x * (a ^ 2 - x ^ 2) * (c - t₁) * (t₂ - c) := by
        dsimp only [x, y]; ring
      have ha_ge_x : x ≤ a := by linarith
      have hsq_nn : 0 ≤ a ^ 2 - x ^ 2 := by nlinarith
      have hterm3 : 0 ≤ x * (a ^ 2 - x ^ 2) * (c - t₁) * (t₂ - c) :=
        mul_nonneg (mul_nonneg (mul_nonneg hx hsq_nn) (by linarith)) (by linarith)
      have hprod_nn : 0 ≤ x * ((c * x + a * y) ^ 2 - a ^ 2 * ((c - t₁) ^ 2 + y ^ 2)) := by
        rw [hident]
        exact add_nonneg (add_nonneg (mul_nonneg (by linarith) hgt1) (mul_nonneg (by linarith) hgt2)) hterm3
      have hnn : 0 ≤ (c * x + a * y) ^ 2 - a ^ 2 * ((c - t₁) ^ 2 + y ^ 2) :=
        nonneg_of_mul_nonneg_right hprod_nn hx_pos
      linarith
    · -- Regime 3: `c > t₂`
      rw [stepPosArea_eq_above ht12 h2.le]
      have hid : (c * x + a * y) ^ 2 -
          2 * a ^ 2 * (x * (c - (t₁ + t₂) / 2) + y ^ 2 / 2) =
          2 * a * x * (a - c) * t₁ + x ^ 2 * (a - c) ^ 2 := by
        dsimp only [x, y]; ring
      have hnn : 0 ≤ 2 * a * x * (a - c) * t₁ + x ^ 2 * (a - c) ^ 2 :=
        add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hx) (by linarith)) ht1)
          (mul_nonneg (sq_nonneg x) (sq_nonneg (a - c)))
      linarith

/-- **Universal Quantile-Mean Area Theorem (`Neon 177` Theorem 1.2 — Elementary All-`N` Proof):**
For EVERY finite nondecreasing weighted profile `w, d : Fin n → ℝ` with `w ≥ 0`, `W = ∑ w > 0`,
and `0 ≤ d_0 ≤ ... ≤ d_{n-1} ≤ W`, the quantile area obeys `P(w, d) ≤ (d̄)² / 2`, i.e.,
`2 * W² * stepQuantileArea w d ≤ (∑ i, w i * d i)²`. -/
theorem stepQuantileArea_le_mean_sq_div_two {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i) :
    ∀ d : Fin n → ℝ, Monotone d → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ ∑ j : Fin n, w j) →
      2 * (∑ j : Fin n, w j) ^ 2 * stepQuantileArea w d ≤ (∑ i : Fin n, w i * d i) ^ 2 := by
  set W : ℝ := ∑ j : Fin n, w j
  -- Strong induction on the number of distinct strictly interior values `c ∈ (0, W)`.
  suffices h : ∀ (k : ℕ) (d : Fin n → ℝ), Monotone d → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ W) →
      ((Finset.univ.filter fun i : Fin n => 0 < d i ∧ d i < W).image d).card ≤ k →
      2 * W ^ 2 * stepQuantileArea w d ≤ (∑ i : Fin n, w i * d i) ^ 2 by
    intro d hm hd0 hdW
    exact h n d hm hd0 hdW (le_trans Finset.card_image_le (Finset.card_le_univ _ |>.trans (by simp)))
  intro k
  induction k with
  | zero =>
    intro d hm hd0 hdW hcard
    -- Zero interior values: every `d i ∈ {0, W}`, a 2-level profile with `t₁ = t₂`!
    have h0W : ∀ i : Fin n, d i = 0 ∨ d i = W := by
      intro i
      by_contra hnot
      push Not at hnot
      have hi_mem : d i ∈ (Finset.univ.filter fun j : Fin n => 0 < d j ∧ d j < W).image d :=
        Finset.mem_image_of_mem d (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_le_of_ne (hd0 i) (Ne.symm hnot.1), lt_of_le_of_ne (hdW i) hnot.2⟩)
      have hpos : 0 < ((Finset.univ.filter fun j : Fin n => 0 < d j ∧ d j < W).image d).card :=
        Finset.card_pos.mpr ⟨d i, hi_mem⟩
      omega
    -- Telescoping into 0-block `[0, t₁]` and W-block `[t₁, W]`:
    set t₁ : ℝ := ∑ j : Fin n, if d j = 0 then w j else 0
    have ht1_nn : 0 ≤ t₁ := Finset.sum_nonneg fun j _ => by split_ifs; exact hw j; exact le_rfl
    have ht1_le : t₁ ≤ W := Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hw j
    have harea : stepQuantileArea w d = stepPosArea 0 t₁ 0 + stepPosArea t₁ t₁ 0 + stepPosArea t₁ W W := by
      rw [stepPosArea_eq_zero_of_le ht1_nn le_rfl, stepPosArea_self, zero_add, zero_add]
      -- Every `d i = 0` contributes `0`; every `d i = W` forms a contiguous suffix `[k₀, n-1]`!
      let SW := Finset.univ.filter fun i : Fin n => d i = W
      by_cases hSW : SW.Nonempty
      · obtain ⟨k₀, hk₀_mem, hk₀_le⟩ := SW.exists_min_image Fin.val hSW
        have hSW_eq : ∀ i : Fin n, d i = W ↔ k₀.1 ≤ i.1 := by
          intro i
          constructor
          · intro hi; exact hk₀_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          · intro hle
            have h1 := hm (Fin.le_def.mpr hle)
            rw [(Finset.mem_filter.mp hk₀_mem).2] at h1
            exact le_antisymm (hdW i) h1
        have hlt_zero : ∀ i : Fin n, i.1 < k₀.1 ↔ d i = 0 := by
          intro i
          constructor
          · intro hlt
            rcases h0W i with h0 | hW'
            · exact h0
            · have := (hSW_eq i).mp hW'; omega
          · intro h0
            by_contra hge
            have := (hSW_eq i).mpr (by omega)
            linarith
        have ht1_eq : prefixRank w k₀ = t₁ := by
          unfold prefixRank; refine Finset.sum_congr rfl fun j _ => by simp [hlt_zero j]
        have hP_eq : stepQuantileArea w d = ∑ k ∈ SW, stepPosArea (prefixRank w k) (prefixRank w k + w k) W := by
          unfold stepQuantileArea
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => d k = W)]
          have h0sum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ d k = W),
              stepPosArea (prefixRank w k) (prefixRank w k + w k) (d k) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnotW := (Finset.mem_filter.mp hk).2
            have hk0 : d k = 0 := (h0W k).resolve_right hnotW
            have hrnn : 0 ≤ prefixRank w k := Finset.sum_nonneg fun j _ => by split_ifs; exact hw j; exact le_rfl
            rw [hk0, stepPosArea_eq_zero_of_le (by linarith [hw k]) hrnn]
          rw [h0sum, add_zero]
          exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [hP_eq]
        -- Telescope `SW` from `k₀` to `n - 1`!
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k₀.isLt
        have htelesc : ∀ (r : ℕ) (hr : k₀.1 + r < n),
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + r),
              stepPosArea (prefixRank w k) (prefixRank w k + w k) W =
            stepPosArea (prefixRank w k₀)
              (prefixRank w ⟨k₀.1 + r, hr⟩ + w ⟨k₀.1 + r, hr⟩) W := by
          intro r; induction r with
          | zero =>
            intro hr
            have hs : (Finset.univ.filter fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + 0) = {k₀} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                add_zero, Fin.ext_iff]; omega
            rw [hs, Finset.sum_singleton]; rfl
          | succ r ihr =>
            intro hr
            let kN : Fin n := ⟨k₀.1 + (r + 1), hr⟩
            have hs : (Finset.univ.filter fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + (r + 1)) =
                insert kN (Finset.univ.filter fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + r) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, kN]; omega
            have hnot : kN ∉ Finset.univ.filter (fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + r) := by simp [kN]
            have hsucc : prefixRank w kN =
                prefixRank w ⟨k₀.1 + r, by omega⟩ + w ⟨k₀.1 + r, by omega⟩ :=
              prefixRank_succ w (k₀.1 + r) hr
            rw [hs, Finset.sum_insert hnot, ihr (by omega), add_comm, ← hsucc, stepPosArea_add]
        have hSW_int : SW = Finset.univ.filter fun k : Fin n => k₀.1 ≤ k.1 ∧ k.1 ≤ k₀.1 + (n - 1 - k₀.1) := by
          ext k; simp only [SW, Finset.mem_filter, Finset.mem_univ, true_and, hSW_eq k]; omega
        rw [hSW_int, htelesc (n - 1 - k₀.1) (by omega), ht1_eq]
        have hlast : (⟨k₀.1 + (n - 1 - k₀.1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hlast, prefixRank_last_add w hn_pos]
      · have hall0 : ∀ i : Fin n, d i = 0 := fun i =>
          (h0W i).resolve_right fun hW' => hSW ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hW'⟩⟩
        have ht1W : t₁ = W := by simp [t₁, W, hall0]
        rw [ht1W, stepPosArea_self]
        unfold stepQuantileArea
        refine Finset.sum_eq_zero fun k _ => ?_
        have hrnn : 0 ≤ prefixRank w k := Finset.sum_nonneg fun j _ => by split_ifs; exact hw j; exact le_rfl
        rw [hall0 k, stepPosArea_eq_zero_of_le (by linarith [hw k]) hrnn]
    have hmean : ∑ i : Fin n, w i * d i = 0 * (t₁ - t₁) + W * (W - t₁) := by
      have hsp : ∀ i : Fin n, w i * d i = W * (w i - if d i = 0 then w i else 0) := by
        intro i
        rcases h0W i with h0 | hW'
        · simp [h0]
        · simp [hW', ne_of_gt hW]; ring
      simp_rw [hsp, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [harea, hmean]
    exact twoLevel_quantile_mean_sq_bound hW ht1_nn le_rfl ht1_le le_rfl hW.le
  | succ k ih =>
    intro d hm hd0 hdW hcard
    let Iint := (Finset.univ.filter fun i : Fin n => 0 < d i ∧ d i < W).image d
    by_cases hle1 : Iint.card ≤ 1
    · by_cases h0 : Iint.card = 0
      · have h0' : ((Finset.univ.filter fun i : Fin n => 0 < d i ∧ d i < W).image d).card = 0 := h0
        exact ih d hm hd0 hdW (by omega)
      · -- Exactly ONE distinct interior value `c ∈ (0, W)`! Exact 2-level profile!
        have hc1 : Iint.card = 1 := by omega
        obtain ⟨c, hIint_eq⟩ := Finset.card_eq_one.mp hc1
        have hc_mem : c ∈ Iint := by rw [hIint_eq]; exact Finset.mem_singleton_self c
        rcases Finset.mem_image.mp hc_mem with ⟨ic, hic_f, rfl⟩
        set c := d ic
        have hc_pos : 0 < c := (Finset.mem_filter.mp hic_f).2.1
        have hc_ltW : c < W := (Finset.mem_filter.mp hic_f).2.2
        have htri : ∀ i : Fin n, d i = 0 ∨ d i = c ∨ d i = W := by
          intro i
          by_cases h1 : d i = 0
          · exact Or.inl h1
          · by_cases h2 : d i = W
            · exact Or.inr (Or.inr h2)
            · have hi_mem : d i ∈ Iint := Finset.mem_image_of_mem d (Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, lt_of_le_of_ne (hd0 i) (Ne.symm h1), lt_of_le_of_ne (hdW i) h2⟩)
              rw [hIint_eq, Finset.mem_singleton] at hi_mem
              exact Or.inr (Or.inl hi_mem)
        -- Split sums by the three values `{0, c, W}`!
        set t₁ : ℝ := ∑ j : Fin n, if d j = 0 then w j else 0
        set x : ℝ := ∑ j : Fin n, if d j = c then w j else 0
        set t₂ : ℝ := t₁ + x
        have ht1_nn : 0 ≤ t₁ := Finset.sum_nonneg fun j _ => by split_ifs; exact hw j; exact le_rfl
        have hx_nn : 0 ≤ x := Finset.sum_nonneg fun j _ => by split_ifs; exact hw j; exact le_rfl
        have ht12 : t₁ ≤ t₂ := by linarith
        have ht2W : t₂ ≤ W := by
          have hadd : t₁ + x = ∑ j : Fin n, if d j = 0 ∨ d j = c then w j else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : d j = 0
            · simp [h1, ne_of_lt hc_pos]
            · by_cases h2 : d j = c
              · simp [h2, ne_of_gt hc_pos]
              · simp [h1, h2]
          dsimp only [t₂]; rw [hadd]
          exact Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hw j
        have hfib_area := stepQuantileArea_fiber_eq w d hm
        -- Partition `univ` into `{d = 0} ∪ {d = c} ∪ {d = W}`!
        have hpart_sum : ∀ f : Fin n → ℝ,
            ∑ i : Fin n, f i =
            (∑ i ∈ Finset.univ.filter (fun i => d i = 0), f i) +
            (∑ i ∈ Finset.univ.filter (fun i => d i = c), f i) +
            (∑ i ∈ Finset.univ.filter (fun i => d i = W), f i) := by
          intro f
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = W)]
          have hsub : (Finset.univ.filter fun i : Fin n => ¬ d i = W) =
              (Finset.univ.filter fun i => d i = 0) ∪ (Finset.univ.filter fun i => d i = c) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            rcases htri i with h0 | hc' | hW'
            · simp [h0, ne_of_lt hW]
            · simp [hc', ne_of_lt hc_ltW]
            · simp [hW', ne_of_gt hW, ne_of_gt hc_ltW]
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => d i = 0)
              (Finset.univ.filter fun i : Fin n => d i = c) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
          rw [hsub, Finset.sum_union hdisj, add_comm]
        have harea : stepQuantileArea w d =
            stepPosArea 0 t₁ 0 + stepPosArea t₁ t₂ c + stepPosArea t₂ W W := by
          unfold stepQuantileArea
          rw [hpart_sum]
          have hS0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = 0),
              stepPosArea (prefixRank w i) (prefixRank w i + w i) (d i) = stepPosArea 0 t₁ 0 := by
            rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], hfib_area 0]
            have hlt0 : (∑ j : Fin n, if d j < 0 then w j else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [not_lt.mpr (hd0 j)]
            rw [hlt0, zero_add]
          have hSc : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = c),
              stepPosArea (prefixRank w i) (prefixRank w i + w i) (d i) = stepPosArea t₁ t₂ c := by
            rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], hfib_area c]
            have hltc : (∑ j : Fin n, if d j < c then w j else 0) = t₁ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases htri j with h0 | hc' | hW'
              · simp [h0, hc_pos]
              · simp [hc', ne_of_gt hc_pos]
              · simp [hW', not_lt.mpr hc_ltW.le, ne_of_gt hW]
            rw [hltc]
          have hSW : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = W),
              stepPosArea (prefixRank w i) (prefixRank w i + w i) (d i) = stepPosArea t₂ W W := by
            rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], hfib_area W]
            have hltW : (∑ j : Fin n, if d j < W then w j else 0) = t₂ := by
              dsimp only [t₂, t₁, x]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases htri j with h0 | hc' | hW'
              · simp [h0, hW, ne_of_lt hc_pos]
              · simp [hc', hc_ltW, ne_of_gt hc_pos]
              · simp [hW', ne_of_gt hW, ne_of_gt hc_ltW]
            have haddW : t₂ + (∑ j : Fin n, if d j = W then w j else 0) = W := by
              rw [← hltW, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : d j < W
              · simp [hj, ne_of_lt hj]
              · have heq : d j = W := le_antisymm (hdW j) (le_of_not_gt hj)
                simp [heq]
            rw [hltW, haddW]
          rw [hS0, hSc, hSW]
        have hmean : ∑ i : Fin n, w i * d i = c * (t₂ - t₁) + W * (W - t₂) := by
          rw [hpart_sum]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = 0), w i * d i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero]
          have hc' : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = c), w i * d i = c * (t₂ - t₁) := by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = c), w i * d i =
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = c), w i) * c := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [h1, Finset.sum_filter]; dsimp only [t₂, x]; ring
          have hW' : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = W), w i * d i = W * (W - t₂) := by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = W), w i * d i =
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = W), w i) * W := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            have hsumW : (∑ i ∈ Finset.univ.filter (fun i : Fin n => d i = W), w i) = W - t₂ := by
              have htot := hpart_sum w
              simp only [Finset.sum_filter] at htot ⊢
              dsimp only [W, t₂, t₁, x] at htot ⊢
              linarith
            rw [h1, hsumW]; ring
          rw [h0, hc', hW', zero_add]
        rw [harea, hmean]
        exact twoLevel_quantile_mean_sq_bound hW ht1_nn ht12 ht2W hc_pos.le hc_ltW.le
    · -- At least 2 distinct interior values: pick the two smallest `c₁ < c₂` in `Iint`!
      have hge2 : 2 ≤ Iint.card := by omega
      have hIint_ne : Iint.Nonempty := Finset.card_pos.mp (by omega)
      let c₁ := Iint.min' hIint_ne
      have hc1_mem : c₁ ∈ Iint := Finset.min'_mem Iint hIint_ne
      let Irest := Iint.erase c₁
      have hIrest_ne : Irest.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc1_mem]; omega)
      let c₂ := Irest.min' hIrest_ne
      have hc2_mem_rest : c₂ ∈ Irest := Finset.min'_mem Irest hIrest_ne
      have hc2_mem : c₂ ∈ Iint := Finset.mem_of_mem_erase hc2_mem_rest
      have hc1_lt_c2 : c₁ < c₂ :=
        lt_of_le_of_ne (Finset.min'_le Iint c₂ hc2_mem) (Ne.symm (Finset.ne_of_mem_erase hc2_mem_rest))
      have hc1_bounds : 0 < c₁ ∧ c₁ < W := by
        rcases Finset.mem_image.mp hc1_mem with ⟨j, hj, hjeq⟩
        rw [← hjeq]; exact (Finset.mem_filter.mp hj).2
      have hc2_bounds : 0 < c₂ ∧ c₂ < W := by
        rcases Finset.mem_image.mp hc2_mem with ⟨j, hj, hjeq⟩
        rw [← hjeq]; exact (Finset.mem_filter.mp hj).2
      have hno_below_c1 : ∀ i : Fin n, d i < c₁ → d i = 0 := by
        intro i hlt
        by_contra hne0
        have hi_int : d i ∈ Iint := Finset.mem_image_of_mem d (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_le_of_ne (hd0 i) (Ne.symm hne0), lt_trans hlt hc1_bounds.2⟩)
        have := Finset.min'_le Iint (d i) hi_int; linarith
      have hno_between : ∀ i : Fin n, c₁ < d i → c₂ ≤ d i := by
        intro i hgt
        by_cases hW' : d i = W
        · linarith [hc2_bounds.2]
        · have hi_int : d i ∈ Iint := Finset.mem_image_of_mem d (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_trans hc1_bounds.1 hgt, lt_of_le_of_ne (hdW i) hW'⟩)
          have hi_rest : d i ∈ Irest := Finset.mem_erase.mpr ⟨ne_of_gt hgt, hi_int⟩
          exact Finset.min'_le Irest (d i) hi_rest
      -- Find upper ceiling `c₃` above `c₂` (`min` of `{W} ∪ {d i | c₂ < d i}`).
      let Above := (Finset.univ.filter fun i : Fin n => c₂ < d i).image d ∪ {W}
      have hAbove_ne : Above.Nonempty := ⟨W, Finset.mem_union_right _ (Finset.mem_singleton_self W)⟩
      let c₃ := Above.min' hAbove_ne
      have hc1_pos : 0 < c₁ := hc1_bounds.1
      have hc2_ltW : c₂ < W := hc2_bounds.2
      have hc2_lt_c3 : c₂ < c₃ := by
        have hc3_mem : c₃ ∈ Above := Finset.min'_mem Above hAbove_ne
        rcases Finset.mem_union.mp hc3_mem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, hj, hjeq⟩
          rw [← hjeq]; exact (Finset.mem_filter.mp hj).2
        · rw [Finset.mem_singleton.mp h2]; exact hc2_ltW
      have hc3_leW : c₃ ≤ W := Finset.min'_le Above W (Finset.mem_union_right _ (Finset.mem_singleton_self W))
      have hge_c3 : ∀ i : Fin n, c₂ < d i → c₃ ≤ d i := fun i hgt =>
        Finset.min'_le Above (d i) (Finset.mem_union_left _
          (Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)))
      set W₁ : ℝ := ∑ i : Fin n, if d i = c₁ then w i else 0
      set W₂ : ℝ := ∑ i : Fin n, if d i = c₂ then w i else 0
      have hW1_nn : 0 ≤ W₁ := Finset.sum_nonneg fun i _ => by split_ifs; exact hw i; exact le_rfl
      have hW2_nn : 0 ≤ W₂ := Finset.sum_nonneg fun i _ => by split_ifs; exact hw i; exact le_rfl
      -- Helper: any modification `d'` sending `c₁ ↦ a₁ ∈ [0, c₂]` and `c₂ ↦ a₂ ∈ [a₁, c₃]` preserves
      -- monotonicity and `[0, W]`, and strictly reduces `Iint.card` if `a₁ ∈ {0, a₂}` or `a₂ = c₃`.
      have hmod_props : ∀ (a₁ a₂ : ℝ), 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ c₃ →
          let d' : Fin n → ℝ := fun i => if d i = c₁ then a₁ else if d i = c₂ then a₂ else d i
          Monotone d' ∧ (∀ i, 0 ≤ d' i) ∧ (∀ i, d' i ≤ W) ∧
          ((a₁ = 0 ∨ a₁ = a₂ ∨ a₂ = c₃) →
            ((Finset.univ.filter fun i : Fin n => 0 < d' i ∧ d' i < W).image d').card ≤ k) := by
        intro a₁ a₂ ha1 ha12 ha23 d'
        have hm' : Monotone d' := by
          intro i j hij
          have hdij : d i ≤ d j := hm hij
          dsimp only [d']
          by_cases hi1 : d i = c₁
          · simp only [hi1, ↓reduceIte]
            by_cases hj1 : d j = c₁
            · simp [hj1]
            · simp only [hj1, ↓reduceIte]
              by_cases hj2 : d j = c₂
              · simp [hj2, ha12]
              · simp only [hj2, ↓reduceIte]
                have hgt2 : c₂ < d j := lt_of_le_of_ne (hno_between j (lt_of_le_of_ne (hi1 ▸ hdij) (Ne.symm hj1))) (Ne.symm hj2)
                exact ha12.trans (ha23.trans (hge_c3 j hgt2))
          · simp only [hi1, ↓reduceIte]
            by_cases hi2 : d i = c₂
            · simp only [hi2, ↓reduceIte]
              have hj1 : d j ≠ c₁ := fun h => by linarith [hi2 ▸ hdij]
              simp only [hj1, ↓reduceIte]
              by_cases hj2 : d j = c₂
              · simp [hj2]
              · simp only [hj2, ↓reduceIte]
                exact ha23.trans (hge_c3 j (lt_of_le_of_ne (hi2 ▸ hdij) (Ne.symm hj2)))
            · simp only [hi2, ↓reduceIte]
              by_cases hlt1 : d i < c₁
              · have hi0 : d i = 0 := hno_below_c1 i hlt1
                rw [hi0]
                by_cases hj1 : d j = c₁
                · simp [hj1, ha1]
                · simp only [hj1, ↓reduceIte]
                  by_cases hj2 : d j = c₂
                  · simp only [hj2, ↓reduceIte]; linarith
                  · simp only [hj2, ↓reduceIte]; exact hd0 j
              · have hgt2 : c₂ < d i := lt_of_le_of_ne (hno_between i (lt_of_le_of_ne (le_of_not_gt hlt1) (Ne.symm hi1))) (Ne.symm hi2)
                have hj1 : d j ≠ c₁ := fun h => by linarith
                have hj2 : d j ≠ c₂ := fun h => by linarith
                simp only [hj1, hj2, ↓reduceIte]; exact hdij
        have hd0' : ∀ i, 0 ≤ d' i := fun i => by
          dsimp only [d']; split_ifs; exact ha1; linarith; exact hd0 i
        have hdW' : ∀ i, d' i ≤ W := fun i => by
          dsimp only [d']; split_ifs; linarith; linarith; exact hdW i
        refine ⟨hm', hd0', hdW', fun hdrop => ?_⟩
        let I' := (Finset.univ.filter fun i : Fin n => 0 < d' i ∧ d' i < W).image d'
        -- Bound `I'.card ≤ Iint.card - 1 ≤ k`.
        let Base := Iint \ {c₁, c₂}
        have hBase_card : Base.card = Iint.card - 2 := by
          have hsub : ({c₁, c₂} : Finset ℝ) ⊆ Iint := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact hc1_mem
            · rw [Finset.mem_singleton.mp hz2]; exact hc2_mem
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (ne_of_lt hc1_lt_c2)]
        have hI'_sub : ∀ (ext : Finset ℝ), ext.card ≤ 1 →
            (∀ z ∈ I', z ∈ Base ∪ ext) → I'.card ≤ k := by
          intro ext hext hsub
          have h1 : I'.card ≤ (Base ∪ ext).card := Finset.card_le_card hsub
          have h2 : (Base ∪ ext).card ≤ Base.card + ext.card := Finset.card_union_le _ _
          have hcard' : Iint.card ≤ k + 1 := hcard
          omega
        rcases hdrop with rfl | rfl | rfl
        · refine hI'_sub (if 0 < a₂ ∧ a₂ < W then {a₂} else ∅) (by split_ifs <;> simp) fun z hz => ?_
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          have hip := (Finset.mem_filter.mp hi).2
          dsimp only [d'] at hip ⊢
          by_cases h1 : d i = c₁
          · simp only [h1, ↓reduceIte] at hip; linarith [hip.1]
          · simp only [h1, ↓reduceIte] at hip ⊢
            by_cases h2 : d i = c₂
            · simp only [h2, ↓reduceIte] at hip ⊢
              exact Finset.mem_union_right _ (by simp [hip.1, hip.2])
            · simp only [h2, ↓reduceIte] at hip ⊢
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩), by simp [h1, h2]⟩)
        · refine hI'_sub (if 0 < a₁ ∧ a₁ < W then {a₁} else ∅) (by split_ifs <;> simp) fun z hz => ?_
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          have hip := (Finset.mem_filter.mp hi).2
          dsimp only [d'] at hip ⊢
          by_cases h1 : d i = c₁
          · simp only [h1, ↓reduceIte] at hip ⊢
            exact Finset.mem_union_right _ (by simp [hip.1, hip.2])
          · simp only [h1, ↓reduceIte] at hip ⊢
            by_cases h2 : d i = c₂
            · simp only [h2, ↓reduceIte] at hip ⊢
              exact Finset.mem_union_right _ (by simp [hip.1, hip.2])
            · simp only [h2, ↓reduceIte] at hip ⊢
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩), by simp [h1, h2]⟩)
        · refine hI'_sub (if 0 < a₁ ∧ a₁ < W then {a₁} else ∅) (by split_ifs <;> simp) fun z hz => ?_
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          have hip := (Finset.mem_filter.mp hi).2
          dsimp only [d'] at hip ⊢
          by_cases h1 : d i = c₁
          · simp only [h1, ↓reduceIte] at hip ⊢
            exact Finset.mem_union_right _ (by simp [hip.1, hip.2])
          · simp only [h1, ↓reduceIte] at hip ⊢
            by_cases h2 : d i = c₂
            · simp only [h2, ↓reduceIte] at hip ⊢
              -- `c₃ ∈ Above` is either `W` (contradicting `c₃ < W`) or some `d j > c₂` in `Base`!
              have hc3_mem : c₃ ∈ Above := Finset.min'_mem Above hAbove_ne
              rcases Finset.mem_union.mp hc3_mem with hA | hW_sing
              · rcases Finset.mem_image.mp hA with ⟨j, hj, hj_eq⟩
                have hjgt : c₂ < d j := (Finset.mem_filter.mp hj).2
                rw [← hj_eq] at hip ⊢
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hip⟩),
                    by simp [ne_of_gt (lt_trans hc1_lt_c2 hjgt), ne_of_gt hjgt]⟩)
              · rw [Finset.mem_singleton.mp hW_sing] at hip; linarith [hip.2]
            · simp only [h2, ↓reduceIte] at hip ⊢
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hip⟩), by simp [h1, h2]⟩)
      -- Case A: `W₁ = 0` or `W₂ = 0` -> snap zero-weight block without changing mean or area!
      by_cases hW1_zero : W₁ = 0
      · have hw_zero : ∀ i : Fin n, d i = c₁ → w i = 0 := fun i hi => by
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs; exact hw j; exact le_rfl)).mp
            hW1_zero i (Finset.mem_univ i)
          simpa [hi] using h1
        let d' : Fin n → ℝ := fun i => if d i = c₁ then c₂ else if d i = c₂ then c₂ else d i
        obtain ⟨hm', hd0', hdW', hcard'⟩ := hmod_props c₂ c₂ (hc1_pos.le.trans hc1_lt_c2.le) le_rfl hc2_lt_c3.le
        have hmean_eq : ∑ i : Fin n, w i * d' i = ∑ i : Fin n, w i * d i :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [d']; split_ifs with h1 h2
            · rw [hw_zero i h1]; ring
            · rw [h2]
            · rfl
        have harea_eq : stepQuantileArea w d' = stepQuantileArea w d :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [d']; split_ifs with h1 h2
            · rw [hw_zero i h1, add_zero, stepPosArea_self, stepPosArea_self]
            · rw [h2]
            · rfl
        rw [← harea_eq, ← hmean_eq]
        exact ih d' hm' hd0' hdW' (hcard' (Or.inr (Or.inl rfl)))
      · by_cases hW2_zero : W₂ = 0
        · have hw_zero : ∀ i : Fin n, d i = c₂ → w i = 0 := fun i hi => by
            have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs; exact hw j; exact le_rfl)).mp
              hW2_zero i (Finset.mem_univ i)
            simpa [hi] using h1
          let d' : Fin n → ℝ := fun i => if d i = c₁ then c₁ else if d i = c₂ then c₁ else d i
          obtain ⟨hm', hd0', hdW', hcard'⟩ := hmod_props c₁ c₁ hc1_pos.le le_rfl (hc1_lt_c2.le.trans hc2_lt_c3.le)
          have hmean_eq : ∑ i : Fin n, w i * d' i = ∑ i : Fin n, w i * d i :=
            Finset.sum_congr rfl fun i _ => by
              dsimp only [d']; split_ifs with h1 h2
              · rw [h1]
              · rw [hw_zero i h2]; ring
              · rfl
          have harea_eq : stepQuantileArea w d' = stepQuantileArea w d :=
            Finset.sum_congr rfl fun i _ => by
              dsimp only [d']; split_ifs with h1 h2
              · rw [h1]
              · rw [hw_zero i h2, add_zero, stepPosArea_self, stepPosArea_self]
              · rfl
          rw [← harea_eq, ← hmean_eq]
          exact ih d' hm' hd0' hdW' (hcard' (Or.inr (Or.inl rfl)))
        · -- Case B: `W₁ > 0` and `W₂ > 0`: convex 1D mean-preserving perturbation!
          have hW1_pos : 0 < W₁ := lt_of_le_of_ne hW1_nn (Ne.symm hW1_zero)
          have hW2_pos : 0 < W₂ := lt_of_le_of_ne hW2_nn (Ne.symm hW2_zero)
          let tNeg : ℝ := (c₂ - c₁) / (W₁⁻¹ + W₂⁻¹)
          let tPos : ℝ := min (c₁ * W₁) ((c₃ - c₂) * W₂)
          have htNeg_pos : 0 < tNeg := div_pos (by linarith) (add_pos (inv_pos.mpr hW1_pos) (inv_pos.mpr hW2_pos))
          have htPos_pos : 0 < tPos := lt_min (mul_pos hc1_pos hW1_pos) (mul_pos (by linarith) hW2_pos)
          let a1L : ℝ := c₁ + tNeg / W₁
          let a2L : ℝ := c₂ - tNeg / W₂
          let a1R : ℝ := c₁ - tPos / W₁
          let a2R : ℝ := c₂ + tPos / W₂
          have hL_eq : a1L = a2L := by
            dsimp only [a1L, a2L, tNeg]
            have hne1 : W₁ ≠ 0 := ne_of_gt hW1_pos
            have hne2 : W₂ ≠ 0 := ne_of_gt hW2_pos
            have hsum_ne : W₁⁻¹ + W₂⁻¹ ≠ 0 := ne_of_gt (add_pos (inv_pos.mpr hW1_pos) (inv_pos.mpr hW2_pos))
            field_simp [hne1, hne2, hsum_ne]; ring
          have ha1L_nn : 0 ≤ a1L := by
            dsimp only [a1L]; linarith [div_pos htNeg_pos hW1_pos]
          have ha2L_le : a2L ≤ c₃ := by
            dsimp only [a2L]; linarith [div_pos htNeg_pos hW2_pos]
          have ha1R_nn : 0 ≤ a1R := by
            dsimp only [a1R]; rw [sub_nonneg, div_le_iff₀ hW1_pos]; exact min_le_left _ _
          have ha2R_le : a2R ≤ c₃ := by
            dsimp only [a2R]
            have h1 : tPos / W₂ ≤ c₃ - c₂ := (div_le_iff₀ hW2_pos).mpr (min_le_right _ _)
            linarith
          have ha1R_le_a2R : a1R ≤ a2R := by
            dsimp only [a1R, a2R]; linarith [div_pos htPos_pos hW1_pos, div_pos htPos_pos hW2_pos]
          have hR_hit : a1R = 0 ∨ a2R = c₃ := by
            rcases min_cases (c₁ * W₁) ((c₃ - c₂) * W₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · left; dsimp only [a1R, tPos]; rw [hmin, mul_div_cancel_right₀ _ (ne_of_gt hW1_pos), sub_self]
            · right; dsimp only [a2R, tPos]; rw [hmin, mul_div_cancel_right₀ _ (ne_of_gt hW2_pos)]; ring
          let dL : Fin n → ℝ := fun i => if d i = c₁ then a1L else if d i = c₂ then a2L else d i
          let dR : Fin n → ℝ := fun i => if d i = c₁ then a1R else if d i = c₂ then a2R else d i
          obtain ⟨hmL, hd0L, hdWL, hcardL⟩ := hmod_props a1L a2L ha1L_nn hL_eq.le ha2L_le
          obtain ⟨hmR, hd0R, hdWR, hcardR⟩ := hmod_props a1R a2R ha1R_nn ha1R_le_a2R ha2R_le
          -- Mean preservation at both endpoints!
          have hmean_pert : ∀ (a₁ a₂ t : ℝ), a₁ = c₁ - t / W₁ → a₂ = c₂ + t / W₂ →
              ∑ i : Fin n, w i * (if d i = c₁ then a₁ else if d i = c₂ then a₂ else d i) =
              ∑ i : Fin n, w i * d i := by
            intro a₁ a₂ t ha1t ha2t
            have hdiff : ∀ i : Fin n,
                w i * (if d i = c₁ then a₁ else if d i = c₂ then a₂ else d i) - w i * d i =
                (-t / W₁) * (if d i = c₁ then w i else 0) + (t / W₂) * (if d i = c₂ then w i else 0) := by
              intro i
              by_cases h1 : d i = c₁
              · simp [h1, ha1t, ne_of_lt hc1_lt_c2]; ring
              · by_cases h2 : d i = c₂
                · simp [h2, ha2t, ne_of_gt hc1_lt_c2]; ring
                · simp [h1, h2]
            have hsum0 : ∑ i : Fin n,
                (w i * (if d i = c₁ then a₁ else if d i = c₂ then a₂ else d i) - w i * d i) = 0 := by
              simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum]
              change (-t / W₁) * W₁ + (t / W₂) * W₂ = 0
              field_simp [ne_of_gt hW1_pos, ne_of_gt hW2_pos]; ring
            rw [Finset.sum_sub_distrib] at hsum0
            linarith
          have hmeanL : ∑ i : Fin n, w i * dL i = ∑ i : Fin n, w i * d i :=
            hmean_pert a1L a2L (-tNeg) (by dsimp [a1L]; ring) (by dsimp [a2L]; ring)
          have hmeanR : ∑ i : Fin n, w i * dR i = ∑ i : Fin n, w i * d i :=
            hmean_pert a1R a2R tPos rfl rfl
          have hihL : 2 * W ^ 2 * stepQuantileArea w dL ≤ (∑ i : Fin n, w i * d i) ^ 2 := by
            rw [← hmeanL]; exact ih dL hmL hd0L hdWL (hcardL (Or.inr (Or.inl hL_eq)))
          have hihR : 2 * W ^ 2 * stepQuantileArea w dR ≤ (∑ i : Fin n, w i * d i) ^ 2 := by
            rw [← hmeanR]
            rcases hR_hit with h1 | h2
            · exact ih dR hmR hd0R hdWR (hcardR (Or.inl h1))
            · exact ih dR hmR hd0R hdWR (hcardR (Or.inr (Or.inr h2)))
          -- Convex combination `d = (1 - θ) * dL + θ * dR` with `θ = tNeg / (tNeg + tPos)`!
          let θ : ℝ := tNeg / (tNeg + tPos)
          have hden_pos : 0 < tNeg + tPos := add_pos htNeg_pos htPos_pos
          have hθ0 : 0 ≤ θ := div_nonneg htNeg_pos.le hden_pos.le
          have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
          have hd_comb : ∀ i : Fin n, d i = (1 - θ) * dL i + θ * dR i := by
            intro i
            dsimp only [dL, dR, a1L, a2L, a1R, a2R, θ]
            split_ifs with h1 h2
            · rw [h1]; field_simp [ne_of_gt hden_pos, ne_of_gt hW1_pos]; ring
            · rw [h2]; field_simp [ne_of_gt hden_pos, ne_of_gt hW2_pos]; ring
            · field_simp [ne_of_gt hden_pos]; ring
          have hP_conv : stepQuantileArea w d ≤
              (1 - θ) * stepQuantileArea w dL + θ * stepQuantileArea w dR := by
            unfold stepQuantileArea
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hd_comb i]
            exact stepPosArea_convex (by linarith [hw i]) hθ0 hθ1 (dL i) (dR i)
          have hW2_nn : 0 ≤ 2 * W ^ 2 := by positivity
          calc 2 * W ^ 2 * stepQuantileArea w d
              ≤ 2 * W ^ 2 * ((1 - θ) * stepQuantileArea w dL + θ * stepQuantileArea w dR) :=
                mul_le_mul_of_nonneg_left hP_conv hW2_nn
            _ = (1 - θ) * (2 * W ^ 2 * stepQuantileArea w dL) +
                θ * (2 * W ^ 2 * stepQuantileArea w dR) := by ring
            _ ≤ (1 - θ) * (∑ i : Fin n, w i * d i) ^ 2 + θ * (∑ i : Fin n, w i * d i) ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hihL (by linarith))
                  (mul_le_mul_of_nonneg_left hihR hθ0)
            _ = (∑ i : Fin n, w i * d i) ^ 2 := by ring

/-! ### Digraph Quantile Area, Non-Edge Deficit, & Density / Shortcut-Free / `K₄`-Free Corollaries -/

variable {V : Type*}

/-- Total vertex weight `W = ∑ v, w v`. -/
def totalWeight [Fintype V] (w : V → ℝ) : ℝ :=
  ∑ v : V, w v

/-- Weighted arc mass `|E(D)|_w = ∑_{u → v} w u * w v = ∑ u, w u * outMass D w u`. -/
noncomputable def weightedArcMass [Fintype V] (D : Digraph V) (w : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if D.adj u v then w u * w v else 0

/-- Continuous-kernel non-edge deficit `h(D, w) = W² / 2 - |E(D)|_w`. -/
noncomputable def nonEdgeDeficit [Fintype V] (D : Digraph V) (w : V → ℝ) : ℝ :=
  (totalWeight w) ^ 2 / 2 - weightedArcMass D w

/-- Canonical nondecreasing out-degree rearrangement permutation of `V`. -/
noncomputable def sortOutPerm [Fintype V] (D : Digraph V) (w : V → ℝ) : Fin (Fintype.card V) ≃ V :=
  let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  (Tuple.sort (fun i : Fin (Fintype.card V) => outMass D w (e0 i))).trans e0

lemma sortOutPerm_monotone [Fintype V] (D : Digraph V) (w : V → ℝ) :
    Monotone (fun i : Fin (Fintype.card V) => outMass D w (sortOutPerm D w i)) :=
  Tuple.monotone_sort (fun i : Fin (Fintype.card V) => outMass D w ((Fintype.equivFin V).symm i))

/-- Finite weighted quantile area `P(D, w)` of the sorted out-degree profile of `(D, w)`. -/
noncomputable def digraphQuantileArea [Fintype V] (D : Digraph V) (w : V → ℝ) : ℝ :=
  let e := sortOutPerm D w
  stepQuantileArea (w ∘ e) (outMass D w ∘ e)

lemma weightedArcMass_eq_sum_outMass [Fintype V] (D : Digraph V) (w : V → ℝ) :
    weightedArcMass D w = ∑ u : V, w u * outMass D w u := by
  unfold weightedArcMass outMass mass
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfilt : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by
    ext v; simp [mem_outNbhd]
  rw [hfilt, Finset.mul_sum, Finset.sum_filter]

/-- **Universal Digraph Quantile-Mean Bound (`Neon 177` Thm 1.2):**
For EVERY finite digraph `D` and EVERY nonnegative weight `w` with `W = ∑ w > 0`:
`2 * W² * P(D, w) ≤ |E(D)|_w²` (equivalently `P(D, w) ≤ (|E(D)|_w / W)² / 2`). -/
theorem digraphQuantileArea_le_mean_sq_div_two [Fintype V]
    (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (hW : 0 < totalWeight w) :
    2 * (totalWeight w) ^ 2 * digraphQuantileArea D w ≤ (weightedArcMass D w) ^ 2 := by
  let e := sortOutPerm D w
  have hW_eq : ∑ i : Fin (Fintype.card V), (w ∘ e) i = totalWeight w :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hE_eq : ∑ i : Fin (Fintype.card V), (w ∘ e) i * (outMass D w ∘ e) i = weightedArcMass D w := by
    rw [weightedArcMass_eq_sum_outMass]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hd0 : ∀ i, 0 ≤ (outMass D w ∘ e) i := fun i =>
    Finset.sum_nonneg fun v _ => hw v
  have hdW : ∀ i, (outMass D w ∘ e) i ≤ ∑ j, (w ∘ e) j := fun i => by
    rw [hW_eq]; exact mass_mono hw (Finset.subset_univ _)
  have h := stepQuantileArea_le_mean_sq_div_two (w ∘ e) (fun i => hw (e i)) (hW_eq.symm ▸ hW)
    (outMass D w ∘ e) (sortOutPerm_monotone D w) hd0 hdW
  rwa [hW_eq, hE_eq] at h

/-- **Universal Density Threshold Corollary (`Neon 177` Corollary 1.2a):**
For EVERY finite digraph `D` (not even requiring `QFree 3`!) and EVERY `w ≥ 0`,
if `|E(D)|_w ≤ W² / 3`, then **`3 * P(D, w) ≤ h(D, w)`**! -/
theorem three_P_le_h_of_density_le_one_third [Fintype V]
    (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hdens : weightedArcMass D w ≤ (totalWeight w) ^ 2 / 3) :
    3 * digraphQuantileArea D w ≤ nonEdgeDeficit D w := by
  by_cases hW0 : totalWeight w = 0
  · have hw0 : ∀ v : V, w v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw u)).mp hW0 v (Finset.mem_univ v)
    have hP0 : digraphQuantileArea D w = 0 := by
      unfold digraphQuantileArea stepQuantileArea
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hw0]
      exact stepPosArea_self _ _
    have hE0 : weightedArcMass D w = 0 := by simp [weightedArcMass, hw0]
    simp [hP0, nonEdgeDeficit, hW0, hE0]
  · have hW_pos : 0 < totalWeight w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw v) (Ne.symm hW0)
    have hE_nn : 0 ≤ weightedArcMass D w :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs; exact mul_nonneg (hw u) (hw v); exact le_rfl
    have hqm := digraphQuantileArea_le_mean_sq_div_two D hw hW_pos
    -- `2 W² (h - 3 P) ≥ W⁴ - 2 W² E - 3 E² = (W² - 3 E)(W² + E) ≥ 0`!
    have hW2_pos : 0 < 2 * (totalWeight w) ^ 2 := by positivity
    have hfac : 0 ≤ ((totalWeight w) ^ 2 - 3 * weightedArcMass D w) *
        ((totalWeight w) ^ 2 + weightedArcMass D w) :=
      mul_nonneg (by linarith) (by positivity)
    unfold nonEdgeDeficit
    nlinarith

/-- Underlying simple undirected graph of `D` (`u ~ v ↔ D.adj u v ∨ D.adj v u`). -/
def undirSimpleGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Helper: on any oriented digraph, `2 * |E(D)|_w = ∑_{u ~ v} w u * w v`. -/
lemma two_mul_weightedArcMass_eq_undir [Fintype V] {D : Digraph V} (hOr : IsOriented D) (w : V → ℝ) :
    2 * weightedArcMass D w =
      ∑ u : V, ∑ v : V, if (undirSimpleGraph D).Adj u v then w u * w v else 0 := by
  unfold weightedArcMass
  have hswap : (∑ u : V, ∑ v : V, if D.adj v u then w u * w v else 0) =
      ∑ u : V, ∑ v : V, if D.adj u v then w u * w v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have h2 : 2 * (∑ u : V, ∑ v : V, if D.adj u v then w u * w v else 0) =
      ∑ u : V, ∑ v : V, ((if D.adj u v then w u * w v else 0) + (if D.adj v u then w u * w v else 0)) := by
    simp_rw [Finset.sum_add_distrib, hswap]; ring
  rw [h2]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : D.adj u v
  · have h2' : ¬ D.adj v u := hOr u v h1
    simp [undirSimpleGraph, h1, h2']
  · by_cases h2' : D.adj v u
    · simp [undirSimpleGraph, h1, h2']
    · simp [undirSimpleGraph, h1, h2']

/-- **Shortcut-Free `QFree(3)` Sharp `8 P ≤ 3 h` Theorem (`Neon 177` Corollary 1.2b):**
For EVERY finite shortcut-free `QFree D 3` digraph (`∀ u v z, D.adj u v → D.adj v z → ¬ D.adj u z`)
and EVERY `w ≥ 0`, **`8 * P(D, w) ≤ 3 * h(D, w)`** (hence `3 * P(D, w) ≤ h(D, w)`). -/
theorem eight_P_le_three_h_of_shortcutFree [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    (hsf : ∀ u v z : V, D.adj u v → D.adj v z → ¬ D.adj u z)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    8 * digraphQuantileArea D w ≤ 3 * nonEdgeDeficit D w := by
  have hOr : IsOriented D := fun u v huv hvu =>
    hQ 2 (by omega) (by omega) ⟨u, v, huv, u, hvu, rfl⟩
  -- Underlying simple graph is triangle-free (`CliqueFree 3`)!
  have hcf : (undirSimpleGraph D).CliqueFree 3 := by
    intro s hs
    obtain ⟨u, v, z, huv, huz, hvz, rfl⟩ := Finset.card_eq_three.mp hs.2
    have hcl := hs.1
    have e12 : D.adj u v ∨ D.adj v u := hcl (by simp) (by simp) huv
    have e23 : D.adj v z ∨ D.adj z v := hcl (by simp) (by simp) hvz
    have e13 : D.adj u z ∨ D.adj z u := hcl (by simp) (by simp) huz
    rcases e12 with h12 | h21 <;> rcases e23 with h23 | h32 <;> rcases e13 with h13 | h31
    · exact hsf u v z h12 h23 h13
    · exact hQ 3 (by omega) (by omega) ⟨u, v, h12, z, h23, u, h31, rfl⟩
    · exact hsf u z v h13 h32 h12
    · exact hsf z u v h31 h12 h32
    · exact hsf v u z h21 h13 h23
    · exact hsf v z u h23 h31 h21
    · exact hQ 3 (by omega) (by omega) ⟨u, z, h13, v, h32, u, h21, rfl⟩
    · exact hsf z v u h32 h21 h31
  by_cases hW0 : totalWeight w = 0
  · have hw0 : ∀ v : V, w v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw u)).mp hW0 v (Finset.mem_univ v)
    have hP0 : digraphQuantileArea D w = 0 := by
      unfold digraphQuantileArea stepQuantileArea
      refine Finset.sum_eq_zero fun i _ => ?_; simp [hw0]; exact stepPosArea_self _ _
    have hE0 : weightedArcMass D w = 0 := by simp [weightedArcMass, hw0]
    simp [hP0, nonEdgeDeficit, hW0, hE0]
  · have hW_pos : 0 < totalWeight w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw v) (Ne.symm hW0)
    let m : V → ℝ := fun v => w v / totalWeight w
    have hm_nn : ∀ v, 0 ≤ m v := fun v => div_nonneg (hw v) hW_pos.le
    have hm_sum : ∑ v : V, m v = 1 := by
      simp only [m, ← Finset.sum_div]; exact div_self (ne_of_gt hW_pos)
    have hms := motzkin_straus_cliqueFree (ω := 2) (by omega) hcf hm_nn hm_sum
    have hE_le : weightedArcMass D w ≤ (totalWeight w) ^ 2 / 4 := by
      have h2 := two_mul_weightedArcMass_eq_undir hOr w
      have hscale : ∑ u : V, ∑ v : V, (if (undirSimpleGraph D).Adj u v then m u * m v else 0) =
          (∑ u : V, ∑ v : V, if (undirSimpleGraph D).Adj u v then w u * w v else 0) / (totalWeight w) ^ 2 := by
        simp only [m, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [hscale, ← h2] at hms
      have hW2_pos : 0 < (totalWeight w) ^ 2 := sq_pos_of_pos hW_pos
      have hmul := (div_le_iff₀ hW2_pos).mp hms
      linarith
    have hqm := digraphQuantileArea_le_mean_sq_div_two D hw hW_pos
    have hE_nn : 0 ≤ weightedArcMass D w :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs; exact mul_nonneg (hw u) (hw v); exact le_rfl
    have hW2_pos : 0 < 2 * (totalWeight w) ^ 2 := by positivity
    unfold nonEdgeDeficit
    nlinarith [sq_nonneg (totalWeight w ^ 2 - 4 * weightedArcMass D w)]

/-- **`K₄`-Free Weighted `3 P ≤ h` Theorem (`Neon 177` Corollary 1.2c — Covers ALL Weighted `I(7,2)`!):**
For EVERY finite oriented digraph `D` whose underlying simple graph is `K₄`-free
(`(undirSimpleGraph D).CliqueFree 4`) and EVERY `w ≥ 0`, **`3 * P(D, w) ≤ h(D, w)`**! -/
theorem three_P_le_h_of_K4Free_weighted [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : IsOriented D) (hK4 : (undirSimpleGraph D).CliqueFree 4)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    3 * digraphQuantileArea D w ≤ nonEdgeDeficit D w := by
  by_cases hW0 : totalWeight w = 0
  · apply three_P_le_h_of_density_le_one_third D hw
    have hw0 : ∀ v : V, w v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw u)).mp hW0 v (Finset.mem_univ v)
    simp [weightedArcMass, hw0, hW0]
  · have hW_pos : 0 < totalWeight w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw v) (Ne.symm hW0)
    let m : V → ℝ := fun v => w v / totalWeight w
    have hm_nn : ∀ v, 0 ≤ m v := fun v => div_nonneg (hw v) hW_pos.le
    have hm_sum : ∑ v : V, m v = 1 := by
      simp only [m, ← Finset.sum_div]; exact div_self (ne_of_gt hW_pos)
    have hms := motzkin_straus_cliqueFree (ω := 3) (by omega) hK4 hm_nn hm_sum
    have hE_le : weightedArcMass D w ≤ (totalWeight w) ^ 2 / 3 := by
      have h2 := two_mul_weightedArcMass_eq_undir hOr w
      have hscale : ∑ u : V, ∑ v : V, (if (undirSimpleGraph D).Adj u v then m u * m v else 0) =
          (∑ u : V, ∑ v : V, if (undirSimpleGraph D).Adj u v then w u * w v else 0) / (totalWeight w) ^ 2 := by
        simp only [m, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [hscale, ← h2] at hms
      have hW2_pos : 0 < (totalWeight w) ^ 2 := sq_pos_of_pos hW_pos
      have hmul := (div_le_iff₀ hW2_pos).mp hms
      linarith
    exact three_P_le_h_of_density_le_one_third D hw hE_le

end UniversalQuantileMean

/-! ## Section 3: Lexicographic Blowup Subadditivity & All Unequal-Fiber Cycle Blowups `C_m[T_w]` (`m ≥ 4`) -/

section LexBlowupAndCycles

/-- Transitive-fiber base deficit `h(B[T_W]) = (∑ W_i)² / 2 - |E(B)|_W - ∑ W_i² / 2`
(= cross-block non-edge deficit of `B` under block masses `W`). -/
noncomputable def baseTransDeficit {ι : Type*} [Fintype ι] (B : Digraph ι) (W : ι → ℝ) : ℝ :=
  (totalWeight W) ^ 2 / 2 - weightedArcMass B W - ∑ i : ι, (W i) ^ 2 / 2

/-- **Exact Lexicographic Blowup Non-Edge Deficit Identity (`Neon 177` Thm 1.3(1)):**
`h(B[K]) = h(B[T_W]) + ∑_i h(K_i)` for EVERY base `B`, EVERY family of fibers `K_i`, and EVERY
vertex weight `w`. -/
theorem nonEdgeDeficit_lex_eq {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (B : Digraph ι) (K : ∀ i, Digraph (α i)) (w : (Σ i, α i) → ℝ) :
    let W : ι → ℝ := fun i => ∑ a : α i, w ⟨i, a⟩
    nonEdgeDeficit (Digraph.lex B K) w =
      baseTransDeficit B W + ∑ i : ι, nonEdgeDeficit (K i) (fun a => w ⟨i, a⟩) := by
  intro W
  have hW_tot : totalWeight w = totalWeight W := Fintype.sum_sigma w
  have hE_lex : weightedArcMass (Digraph.lex B K) w =
      weightedArcMass B W + ∑ i : ι, weightedArcMass (K i) (fun a => w ⟨i, a⟩) := by
    unfold weightedArcMass
    rw [Fintype.sum_sigma]
    have hinner : ∀ (i : ι) (a : α i),
        (∑ y : Σ j, α j, if (Digraph.lex B K).adj ⟨i, a⟩ y then w ⟨i, a⟩ * w y else 0) =
        (∑ j : ι, if B.adj i j then w ⟨i, a⟩ * W j else 0) +
        (∑ b : α i, if (K i).adj a b then w ⟨i, a⟩ * w ⟨i, b⟩ else 0) := by
      intro i a
      rw [Fintype.sum_sigma]
      have hterm : ∀ j : ι,
          (∑ b : α j, if (Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ then w ⟨i, a⟩ * w ⟨j, b⟩ else 0) =
          (if B.adj i j then w ⟨i, a⟩ * W j else 0) +
          (if h : i = j then ∑ b : α j, if (K j).adj (h ▸ a) b then w ⟨i, a⟩ * w ⟨j, b⟩ else 0 else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          have hnoB : ¬ B.adj i i := B.loopless i
          simp only [hnoB, ↓reduceIte, zero_add, ↓reduceDIte]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hiff : (Digraph.lex B K).adj ⟨i, a⟩ ⟨i, b⟩ ↔ (K i).adj a b := by
            simp [Digraph.lex, hnoB]
          simp [hiff]
        · simp only [hij, ↓reduceDIte, add_zero]
          have hiff : ∀ b : α j, (Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ ↔ B.adj i j := fun b => by
            simp [Digraph.lex, hij]
          simp_rw [hiff]
          by_cases hB : B.adj i j
          · simp only [hB, ↓reduceIte, W, Finset.mul_sum]
          · simp [hB]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hB : B.adj i j
    · simp only [hB, ↓reduceIte, W, Finset.sum_mul]
    · simp [hB]
  unfold nonEdgeDeficit baseTransDeficit
  rw [hW_tot, hE_lex, Finset.sum_sub_distrib]
  have htw : ∀ i : ι, totalWeight (fun a : α i => w ⟨i, a⟩) = W i := fun _ => rfl
  simp_rw [htw]
  ring

/-- **Finite Lexicographic Blowup Quantile Subadditivity (`Neon 177` Thm 1.3(2)):**
For ANY base `B : Digraph (Fin m)`, ANY fibers `K : ∀ i, Digraph (α i)`, ANY nonnegative weights
`w`, and ANY block ordering `σ : Equiv.Perm (Fin m)`, placing each block `σ k` at rank
`R_k = prefixRank (W ∘ σ) k` gives:
`digraphQuantileArea (Digraph.lex B K) w ≤ (∑ k, W (σ k) * max 0 (outMass B W (σ k) - R_k)) + ∑ i, digraphQuantileArea (K i) w_i`. -/
theorem digraphQuantileArea_lex_le_block_order {m : ℕ}
    {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (B : Digraph (Fin m)) (K : ∀ i, Digraph (α i))
    {w : (Σ i, α i) → ℝ} (hw : ∀ u, 0 ≤ w u)
    (σ : Equiv.Perm (Fin m)) :
    let W : Fin m → ℝ := fun i => ∑ a : α i, w ⟨i, a⟩
    digraphQuantileArea (Digraph.lex B K) w ≤
      (∑ k : Fin m, W (σ k) * max 0 (outMass B W (σ k) - prefixRank (W ∘ σ) k)) +
      ∑ i : Fin m, digraphQuantileArea (K i) (fun a => w ⟨i, a⟩) := by
  intro W
  -- Construct the explicit block-concatenated enumeration `Φ : Fin (card Σ) ≃ Σ i, α i`
  -- ordering blocks by `σ` and vertices within each block `σ k` by `sortOutPerm (K (σ k))`!
  let n : Fin m → ℕ := fun k => Fintype.card (α (σ k))
  let N : ℕ := Fintype.card (Σ i, α i)
  let blockStart : Fin m → ℕ := fun k => ∑ j : Fin m, if j.1 < k.1 then n j else 0
  have hsum_n : ∑ k : Fin m, n k = N := by
    dsimp only [N, n]
    rw [Fintype.card_sigma]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  let eBlock : (Σ k : Fin m, Fin (n k)) ≃ Σ i : Fin m, α i :=
    Equiv.sigmaCongr σ (fun k => sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩))
  -- Use order-preserving `finSigmaFinEquiv` (built-in Mathlib!) on `Fin (n k)`.
  let eLin : (Σ k : Fin m, Fin (n k)) ≃ Fin N :=
    finSigmaFinEquiv.trans (finCongr hsum_n)
  let Φ : Fin N ≃ Σ i : Fin m, α i := eLin.symm.trans eBlock
  -- By sorting optimality, `digraphQuantileArea (lex B K) w ≤ stepQuantileArea (w ∘ Φ) (outMass ∘ Φ)`.
  have hsort_le : digraphQuantileArea (Digraph.lex B K) w ≤
      stepQuantileArea (w ∘ Φ) (outMass (Digraph.lex B K) w ∘ Φ) := by
    have hopt := stepQuantileArea_sorted_le (w ∘ Φ) (outMass (Digraph.lex B K) w ∘ Φ) (fun i => hw (Φ i))
    let e1 := sortOutPerm (Digraph.lex B K) w
    let e2 := (Tuple.sort (outMass (Digraph.lex B K) w ∘ Φ)).trans Φ
    have hmono1 : Monotone (outMass (Digraph.lex B K) w ∘ e1) := sortOutPerm_monotone _ _
    have hmono2 : Monotone (outMass (Digraph.lex B K) w ∘ e2) :=
      Tuple.monotone_sort (outMass (Digraph.lex B K) w ∘ Φ)
    have hinv1 : stepQuantileArea (w ∘ e1) (outMass (Digraph.lex B K) w ∘ e1) =
        stepQuantileArea (w ∘ e2) (outMass (Digraph.lex B K) w ∘ e2) :=
      stepQuantileArea_eq_of_monotone_equiv w (outMass (Digraph.lex B K) w) e1 e2 hmono1 hmono2
    change stepQuantileArea (w ∘ e1) (outMass (Digraph.lex B K) w ∘ e1) ≤ _
    rw [hinv1]
    exact hopt
  -- Now evaluate `stepQuantileArea (w ∘ Φ) (outMass ∘ Φ)` block by block!
  have hlex_outMass : ∀ (i : Fin m) (a : α i),
      outMass (Digraph.lex B K) w ⟨i, a⟩ =
        outMass B W i + outMass (K i) (fun b => w ⟨i, b⟩) a := by
    intro i a
    unfold outMass mass
    have hfilt : outNbhd (Digraph.lex B K) ⟨i, a⟩ =
        Finset.univ.filter fun y => (Digraph.lex B K).adj ⟨i, a⟩ y := by
      ext y; simp [mem_outNbhd]
    rw [hfilt, Finset.sum_filter, Fintype.sum_sigma]
    have hterm : ∀ j : Fin m,
        (∑ b : α j, if (Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ then w ⟨j, b⟩ else 0) =
        (if B.adj i j then W j else 0) +
        (if h : i = j then ∑ b : α j, if (K j).adj (h ▸ a) b then w ⟨j, b⟩ else 0 else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        have hnoB := B.loopless i
        simp only [hnoB, ↓reduceIte, zero_add, ↓reduceDIte]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hiff : (Digraph.lex B K).adj ⟨i, a⟩ ⟨i, b⟩ ↔ (K i).adj a b := by simp [Digraph.lex, hnoB]
        simp [hiff]
      · simp only [hij, ↓reduceDIte, add_zero]
        have hiff : ∀ b : α j, (Digraph.lex B K).adj ⟨i, a⟩ ⟨j, b⟩ ↔ B.adj i j := fun b => by
          simp [Digraph.lex, hij]
        simp_rw [hiff]
        by_cases hB : B.adj i j
        · simp [hB, W]
        · simp [hB]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · have hf : outNbhd B i = Finset.univ.filter fun j => B.adj i j := by ext j; simp [mem_outNbhd]
      rw [hf, Finset.sum_filter]
    · simp only [Finset.sum_dite_eq, Finset.mem_univ, ↓reduceIte]
      have hf : outNbhd (K i) a = Finset.univ.filter fun b => (K i).adj a b := by ext b; simp [mem_outNbhd]
      rw [hf, Finset.sum_filter]
  -- Rank decomposition of `eLin ⟨k, r⟩`: `prefixRank (w ∘ Φ) (eLin ⟨k, r⟩) = prefixRank (W ∘ σ) k + prefixRank (w_k) r`!
  have hlin_val : ∀ (k : Fin m) (r : Fin (n k)),
      (eLin ⟨k, r⟩).1 = (∑ j : Fin m, if j.1 < k.1 then n j else 0) + r.1 := by
    intro k r
    change (finSigmaFinEquiv ⟨k, r⟩).1 = _
    rw [finSigmaFinEquiv_apply]
    dsimp only [Fin.val_add_eq_ite]
    -- Simpler: use `Fin.val_castLE` directly after unfolding `finSigmaFinEquiv_apply`!
    have hsum_cast : (∑ x : Fin k.1, n (Fin.castLE k.isLt.le x)) =
        ∑ j : Fin m, if j.1 < k.1 then n j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (x : Fin k.1) _ => Fin.castLE k.isLt.le x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun z : Fin m => z.1) h)
      · intro j hj
        have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    simp [hsum_cast]
  have hlin_lt : ∀ (k₁ k₂ : Fin m) (r₁ : Fin (n k₁)) (r₂ : Fin (n k₂)),
      (eLin ⟨k₁, r₁⟩).1 < (eLin ⟨k₂, r₂⟩).1 ↔ k₁.1 < k₂.1 ∨ (k₁ = k₂ ∧ r₁.1 < r₂.1) := by
    intro k₁ k₂ r₁ r₂
    rw [hlin_val k₁ r₁, hlin_val k₂ r₂]
    have hstep : ∀ (a b : Fin m), a.1 < b.1 →
        (∑ j : Fin m, if j.1 < a.1 then n j else 0) + n a ≤
        ∑ j : Fin m, if j.1 < b.1 then n j else 0 := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter fun j : Fin m => j.1 < a.1) ⊆
          Finset.univ.filter fun j : Fin m => j.1 < b.1 := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hab⟩
      have hnota : a ∉ Finset.univ.filter (fun j : Fin m => j.1 < a.1) := by simp
      have hcard := Finset.sum_le_sum_of_subset (f := n) hsub
      rw [Finset.sum_insert hnota, add_comm] at hcard
      simpa only [Finset.sum_filter] using hcard
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have := hstep k₁ k₂ hlt
      constructor
      · intro _; exact Or.inl hlt
      · intro _; omega
    · have hk : k₁ = k₂ := Fin.ext heq
      subst hk
      constructor
      · intro h; exact Or.inr ⟨rfl, by omega⟩
      · rintro (h | ⟨_, h⟩) <;> omega
    · have := hstep k₂ k₁ hgt
      constructor
      · intro h; omega
      · rintro (h | ⟨hk, _⟩)
        · omega
        · subst hk; omega
  have hrank_decomp : ∀ (k : Fin m) (r : Fin (n k)),
      prefixRank (w ∘ Φ) (eLin ⟨k, r⟩) =
        prefixRank (W ∘ σ) k +
        prefixRank (fun r' : Fin (n k) => w ⟨σ k, sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩) r'⟩) r := by
    intro k r
    unfold prefixRank
    rw [← Fintype.sum_equiv eLin _ _ (fun _ => rfl), Fintype.sum_sigma]
    have hsplit : ∀ j : Fin m,
        (∑ r' : Fin (n j), if (eLin ⟨j, r'⟩).1 < (eLin ⟨k, r⟩).1 then w (Φ (eLin ⟨j, r'⟩)) else 0) =
        (if j.1 < k.1 then W (σ j) else 0) +
        (if h : j = k then ∑ r' : Fin (n j), if r'.1 < r.1 then
          w ⟨σ j, sortOutPerm (K (σ j)) (fun a => w ⟨σ j, a⟩) r'⟩ else 0 else 0) := by
      intro j
      have hPhi : ∀ r' : Fin (n j), Φ (eLin ⟨j, r'⟩) =
          ⟨σ j, sortOutPerm (K (σ j)) (fun a => w ⟨σ j, a⟩) r'⟩ := fun r' => by
        simp only [Φ, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      simp_rw [hPhi, hlin_lt]
      by_cases hjk : j = k
      · subst hjk
        simp only [lt_irrefl, false_or, true_and, ↓reduceIte, zero_add, ↓reduceDIte]
      · simp only [hjk, false_and, or_false, ↓reduceDIte, add_zero]
        by_cases hlt : j.1 < k.1
        · simp only [hlt, ↓reduceIte, W]
          exact Fintype.sum_equiv (sortOutPerm (K (σ j)) (fun a => w ⟨σ j, a⟩)) _ _ (fun _ => rfl)
        · simp [hlt]
    simp only [Function.comp_apply]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    congr 1
    simp
  -- Now bound `stepQuantileArea (w ∘ Φ) (outMass ∘ Φ)` term-by-term!
  refine hsort_le.trans ?_
  unfold stepQuantileArea
  rw [← Fintype.sum_equiv eLin _ _ (fun _ => rfl), Fintype.sum_sigma]
  have hfib_sum : ∑ i : Fin m, digraphQuantileArea (K i) (fun a => w ⟨i, a⟩) =
      ∑ k : Fin m, digraphQuantileArea (K (σ k)) (fun a => w ⟨σ k, a⟩) :=
    (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  rw [hfib_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let wk : Fin (n k) → ℝ := fun r => w ⟨σ k, sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩) r⟩
  let dk : Fin (n k) → ℝ := fun r => outMass (K (σ k)) (fun a => w ⟨σ k, a⟩)
    (sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩) r)
  have hWk_eq : ∑ r : Fin (n k), wk r = W (σ k) :=
    Fintype.sum_equiv (sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩)) _ _ (fun _ => rfl)
  rw [← hWk_eq, Finset.sum_mul]
  change ∑ r : Fin (n k), _ ≤ (∑ r : Fin (n k), wk r * _) + ∑ r : Fin (n k), stepPosArea (prefixRank wk r) (prefixRank wk r + wk r) (dk r)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hPhi : Φ (eLin ⟨k, r⟩) = ⟨σ k, sortOutPerm (K (σ k)) (fun a => w ⟨σ k, a⟩) r⟩ := by
    simp only [Φ, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have hw_eq : (w ∘ Φ) (eLin ⟨k, r⟩) = wk r := by simp [wk, hPhi]
  have hd_eq : (outMass (Digraph.lex B K) w ∘ Φ) (eLin ⟨k, r⟩) =
      outMass B W (σ k) + dk r := by
    simp only [Function.comp_apply, hPhi, dk]
    exact hlex_outMass (σ k) _
  rw [hrank_decomp k r, hw_eq, hd_eq]
  have hshift : stepPosArea (prefixRank (W ∘ σ) k + prefixRank wk r)
      (prefixRank (W ∘ σ) k + prefixRank wk r + wk r) (outMass B W (σ k) + dk r) =
      stepPosArea (prefixRank wk r) (prefixRank wk r + wk r)
        (dk r + (outMass B W (σ k) - prefixRank (W ∘ σ) k)) := by
    have h1 := stepPosArea_shift (prefixRank wk r) (prefixRank wk r + wk r)
      (dk r + (outMass B W (σ k) - prefixRank (W ∘ σ) k)) (prefixRank (W ∘ σ) k)
    have ha : prefixRank wk r + prefixRank (W ∘ σ) k = prefixRank (W ∘ σ) k + prefixRank wk r := by ring
    have hb : prefixRank wk r + wk r + prefixRank (W ∘ σ) k = prefixRank (W ∘ σ) k + prefixRank wk r + wk r := by ring
    have hc : dk r + (outMass B W (σ k) - prefixRank (W ∘ σ) k) + prefixRank (W ∘ σ) k = outMass B W (σ k) + dk r := by ring
    rw [ha, hb, hc] at h1
    exact h1
  rw [hshift]
  have hwk_nn : 0 ≤ wk r := hw _
  have hbound := stepPosArea_add_le (a := prefixRank wk r) (b := prefixRank wk r + wk r)
    (by linarith [hwk_nn]) (dk r) (outMass B W (σ k) - prefixRank (W ∘ σ) k)
  simpa [add_sub_cancel_left] using hbound

/-- **Unconditional DAG / Condensation Reduction (`Neon 177` Thm 1.3 Corollary):**
Whenever `B` admits a topological sink-first ordering `σ` (`B.adj (σ k) (σ j) → j < k`),
`digraphQuantileArea (Digraph.lex B K) w ≤ ∑ i, digraphQuantileArea (K i) w_i`!
Hence `3 * P ≤ h` closes unconditionally under DAG / SCC condensation. -/
theorem digraphQuantileArea_lex_dag_le_sum {m : ℕ}
    {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (B : Digraph (Fin m)) (K : ∀ i, Digraph (α i))
    {w : (Σ i, α i) → ℝ} (hw : ∀ u, 0 ≤ w u)
    (σ : Equiv.Perm (Fin m))
    (htopo : ∀ k j : Fin m, B.adj (σ k) (σ j) → j.1 < k.1) :
    digraphQuantileArea (Digraph.lex B K) w ≤
      ∑ i : Fin m, digraphQuantileArea (K i) (fun a => w ⟨i, a⟩) := by
  have h := digraphQuantileArea_lex_le_block_order B K hw σ
  let W : Fin m → ℝ := fun i => ∑ a : α i, w ⟨i, a⟩
  have hW_nn : ∀ i, 0 ≤ W i := fun i => Finset.sum_nonneg fun a _ => hw ⟨i, a⟩
  have hzero : (∑ k : Fin m, W (σ k) * max 0 (outMass B W (σ k) - prefixRank (W ∘ σ) k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hle : outMass B W (σ k) ≤ prefixRank (W ∘ σ) k := by
      unfold outMass mass prefixRank
      have hf : outNbhd B (σ k) = Finset.univ.filter fun u => B.adj (σ k) u := by ext u; simp [mem_outNbhd]
      rw [hf, Finset.sum_filter, ← Fintype.sum_equiv σ _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hadj : B.adj (σ k) (σ j)
      · simp [hadj, htopo k j hadj]
      · simp only [hadj, ↓reduceIte]
        split_ifs; exact hW_nn (σ j); exact le_rfl
    rw [max_eq_left (by linarith), mul_zero]
  linarith

/-! ### Unequal-Fiber Cycle Blowups `C_m[T_w]` (`m ≥ 4`, `Neon 177` Thm 1.4) -/

/-- Next index `(i + 1) mod m` on `Fin m`. -/
def cycNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Previous index `(i + m - 1) mod m` on `Fin m`. -/
def cycPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

lemma cycNext_cycPrev {m : ℕ} (i : Fin m) : cycNext (cycPrev i) = i := by
  apply Fin.ext
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi := i.isLt
  simp only [cycNext, cycPrev, Nat.mod_add_mod]
  have h1 : i.1 + m - 1 + 1 = i.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma cycPrev_cycNext {m : ℕ} (i : Fin m) : cycPrev (cycNext i) = i := by
  apply Fin.ext
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi := i.isLt
  simp only [cycNext, cycPrev]
  by_cases h : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.1 + 1 + m - 1 = i.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = m := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma cycNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cycNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [cycNext] at hv
  have hi := i.isLt
  by_cases h1 : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have heq : i.1 + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- Directed `m`-cycle `C_m` on `Fin m` (`m ≥ 2`): `i → (i + 1) mod m`. -/
def dirCycleDigraph (m : ℕ) (hm : 2 ≤ m) : Digraph (Fin m) where
  adj i j := j = cycNext i
  loopless i h := cycNext_ne_self hm i h.symm

/-- Out-degree CDF `F(y) = ∑_i min(w_i, (y - w_{i+1})_+)` of `C_m[T_w]` (`Neon 177` Thm 1.4(1)). -/
def cycleBlowupCDF {m : ℕ} (w : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin m, min (w i) (max 0 (y - w (cycNext i)))

/-- **Arc-Telescoping Tail Vanishing (`Neon 177` Theorem 1.4(1), All `m ≥ 2`):**
For EVERY `m ≥ 2`, EVERY `w : Fin m → ℝ` (`0 ≤ w`), and EVERY two distinct indices `p ≠ q`,
we have **`y ≤ cycleBlowupCDF w y` for ALL `y ∈ [w p + w q, ∑ i, w i]`**!
(In particular, for sorted weights `m₁ ≤ m₂ ≤ ... ≤ m_m`, `F(y) ≥ y` for ALL `y ∈ [m₁ + m₂, W]`!) -/
theorem cycleBlowup_cdf_ge_id {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p q : Fin m} (hpq : p ≠ q) {y : ℝ} (hy : w p + w q ≤ y) (hyW : y ≤ ∑ i : Fin m, w i) :
    y ≤ cycleBlowupCDF w y := by
  have hterm_nn : ∀ i : Fin m, 0 ≤ min (w i) (max 0 (y - w (cycNext i))) := fun i =>
    le_min (hw i) (le_max_left _ _)
  let Sflat : Finset (Fin m) := Finset.univ.filter fun i => w i ≤ y - w (cycNext i)
  by_cases hall : Sflat = Finset.univ
  · -- Case 1: every ramp flattens, so `cycleBlowupCDF w y = ∑ w i ≥ y`.
    have heq : cycleBlowupCDF w y = ∑ i : Fin m, w i := by
      unfold cycleBlowupCDF
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i ∈ Sflat := hall ▸ Finset.mem_univ i
      have hle : w i ≤ y - w (cycNext i) := (Finset.mem_filter.mp hi).2
      exact min_eq_left (hle.trans (le_max_right _ _))
    linarith
  · by_cases hne : Sflat.Nonempty
    · -- Case 2: `Sflat` is a proper nonempty subset of `Fin m`: find `i₀ ∈ Sflat` with `cycPrev i₀ ∉ Sflat`!
      have hex_bdry : ∃ i₀ ∈ Sflat, cycPrev i₀ ∉ Sflat := by
        by_contra hno
        push Not at hno
        obtain ⟨a, ha⟩ := hne
        -- Iterating `cycPrev` visits every element of `Fin m`!
        have hiter : ∀ k : ℕ, (cycPrev^[k]) a ∈ Sflat := by
          intro k
          induction k with
          | zero => simpa using ha
          | succ k ih => rw [Function.iterate_succ_apply']; exact hno _ ih
        have hval : ∀ k : ℕ, ((cycPrev^[k]) a).1 = (a.1 + k * (m - 1)) % m := by
          intro k
          induction k with
          | zero => simp [Nat.mod_eq_of_lt a.isLt]
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            dsimp only [cycPrev]
            have hmpos : 0 < m := by omega
            have h1 : ((cycPrev^[k]) a).1 + m - 1 = ((cycPrev^[k]) a).1 + (m - 1) := by omega
            rw [h1, ih, Nat.mod_add_mod]
            congr 1; ring
        apply hall
        ext x
        simp only [Finset.mem_univ, iff_true]
        -- Choose `k = (a.1 + m - x.1) % m`: then `a + k * (m - 1) ≡ a - k ≡ x (mod m)`!
        let k : ℕ := (a.1 + m - x.1) % m
        have hx_eq : (cycPrev^[k]) a = x := by
          apply Fin.ext
          rw [hval k]
          have ha_lt := a.isLt
          have hx_lt := x.isLt
          have hk_lt : k < m := Nat.mod_lt _ (by omega)
          have hmod : (a.1 + k * (m - 1)) % m = x.1 := by
            have hk_def : (a.1 + m - x.1) % m = k := rfl
            have hmul : a.1 + k * (m - 1) + k = a.1 + k * m := by
              have h1 : k * (m - 1) + k = k * m := by
                cases m with
                | zero => omega
                | succ m' => simp [Nat.mul_succ]
              omega
            have hsum_x : (x.1 + k) % m = a.1 := by
              dsimp only [k]
              rw [Nat.add_mod_mod]
              have h1 : x.1 + (a.1 + m - x.1) = a.1 + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
            have hstep : (a.1 + k * (m - 1) + k) % m = (x.1 + k) % m := by
              rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt, hsum_x]
            -- Cancel `+ k` mod `m`!
            have hrem : (a.1 + k * (m - 1)) % m < m := Nat.mod_lt _ (by omega)
            have h1 : ((a.1 + k * (m - 1)) % m + k) % m = (x.1 + k) % m := by
              rwa [Nat.mod_add_mod]
            have h2 : ((a.1 + k * (m - 1)) % m + k) % m = (x.1 + k) % m := h1
            by_cases hc1 : (a.1 + k * (m - 1)) % m + k < m <;> by_cases hc2 : x.1 + k < m
            · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h2; omega
            · rw [Nat.mod_eq_of_lt hc1] at h2
              have hsub : (x.1 + k) % m = x.1 + k - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h2; omega
            · rw [Nat.mod_eq_of_lt hc2] at h2
              have hsub : ((a.1 + k * (m - 1)) % m + k) % m = (a.1 + k * (m - 1)) % m + k - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h2; omega
            · have hsub1 : ((a.1 + k * (m - 1)) % m + k) % m = (a.1 + k * (m - 1)) % m + k - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hsub2 : (x.1 + k) % m = x.1 + k - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub1, hsub2] at h2; omega
          exact hmod
        rw [← hx_eq]
        exact hiter k
      obtain ⟨i₀, hi₀, hs_not⟩ := hex_bdry
      let s := cycPrev i₀
      have hs_ne : s ≠ i₀ := fun h => by
        change s ∉ Sflat at hs_not
        exact hs_not (h.symm ▸ hi₀)
      have hi₀_le : w i₀ ≤ y - w (cycNext i₀) := (Finset.mem_filter.mp hi₀).2
      have hs_gt : y - w (cycNext s) < w s := by
        by_contra hle
        exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, not_lt.mp hle⟩)
      have hsum_ge : min (w s) (max 0 (y - w (cycNext s))) +
          min (w i₀) (max 0 (y - w (cycNext i₀))) ≤ cycleBlowupCDF w y := by
        unfold cycleBlowupCDF
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (show ({s, i₀} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
          fun i _ _ => hterm_nn i
        rwa [Finset.sum_pair hs_ne] at hle
      have hterm_s : min (w s) (max 0 (y - w (cycNext s))) = max 0 (y - w i₀) := by
        rw [cycNext_cycPrev] at hs_gt ⊢
        exact min_eq_right (max_le (hw s) hs_gt.le)
      have hterm_i0 : min (w i₀) (max 0 (y - w (cycNext i₀))) = w i₀ :=
        min_eq_left (hi₀_le.trans (le_max_right _ _))
      rw [hterm_s, hterm_i0] at hsum_ge
      have hmax : y - w i₀ ≤ max 0 (y - w i₀) := le_max_right _ _
      linarith
    · -- Case 3: NO ramp flattens (`Sflat = ∅`).
      have hno : ∀ i : Fin m, min (w i) (max 0 (y - w (cycNext i))) = max 0 (y - w (cycNext i)) := by
        intro i
        have hnot : i ∉ Sflat := fun hi => hne ⟨i, hi⟩
        have hgt : y - w (cycNext i) < w i := by
          by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
        exact min_eq_right (max_le (hw i) hgt.le)
      have hpre_ne : cycPrev p ≠ cycPrev q := fun h => hpq (by
        have := congrArg cycNext h; rwa [cycNext_cycPrev, cycNext_cycPrev] at this)
      have hsum_ge : min (w (cycPrev p)) (max 0 (y - w (cycNext (cycPrev p)))) +
          min (w (cycPrev q)) (max 0 (y - w (cycNext (cycPrev q)))) ≤ cycleBlowupCDF w y := by
        unfold cycleBlowupCDF
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (show ({cycPrev p, cycPrev q} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
          fun i _ _ => hterm_nn i
        rwa [Finset.sum_pair hpre_ne] at hle
      rw [hno (cycPrev p), hno (cycPrev q), cycNext_cycPrev, cycNext_cycPrev] at hsum_ge
      have h1 : y - w p ≤ max 0 (y - w p) := le_max_right _ _
      have h2 : y - w q ≤ max 0 (y - w q) := le_max_right _ _
      linarith

/-- Exact closed-form quantile area `P(C_4[T_w])` (`Neon 177` Thm 1.4 Eq. (5)) in terms of sorted
block weights `m₁ ≤ m₂ ≤ m₃ ≤ m₄`. -/
noncomputable def fourCycleBlowupArea (w : Fin 4 → ℝ) : ℝ :=
  let ms := w ∘ Tuple.sort w
  ms 0 * ms 1 - (1 / 4 : ℝ) * (max 0 (ms 0 + ms 1 - ms 2)) ^ 2 -
    (1 / 12 : ℝ) * (max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3)) ^ 2

/-- Exact non-edge deficit `h(C_4[T_w]) = w 0 * w 2 + w 1 * w 3`. -/
lemma fourCycleBlowup_deficit_eq (w : Fin 4 → ℝ) :
    baseTransDeficit (dirCycleDigraph 4 (by omega)) w = w 0 * w 2 + w 1 * w 3 := by
  unfold baseTransDeficit totalWeight weightedArcMass dirCycleDigraph cycNext
  simp [Fin.sum_univ_four]
  ring

/-- Rearrangement lower bound for 4 numbers: `ms 0 * ms 3 + ms 1 * ms 2 ≤ w 0 * w 2 + w 1 * w 3`. -/
lemma fourCycle_rearrangement_le (w : Fin 4 → ℝ) :
    let ms := w ∘ Tuple.sort w
    ms 0 * ms 3 + ms 1 * ms 2 ≤ w 0 * w 2 + w 1 * w 3 := by
  intro ms
  let τ : Equiv.Perm (Fin 4) := Tuple.sort w
  have hm : Monotone ms := Tuple.monotone_sort w
  have hm01 : ms 0 ≤ ms 1 := hm (by decide)
  have hm12 : ms 1 ≤ ms 2 := hm (by decide)
  have hm23 : ms 2 ≤ ms 3 := hm (by decide)
  -- Express `w i = ms (τ.symm i)` and check all 3 pairings of `Fin 4`!
  have hw_eq : ∀ i : Fin 4, w i = ms (τ.symm i) := fun i => by simp [ms, τ]
  rw [hw_eq 0, hw_eq 1, hw_eq 2, hw_eq 3]
  set i0 := τ.symm 0; set i1 := τ.symm 1; set i2 := τ.symm 2; set i3 := τ.symm 3
  have h01 : i0 ≠ i1 := τ.symm.injective.ne (by decide)
  have h02 : i0 ≠ i2 := τ.symm.injective.ne (by decide)
  have h03 : i0 ≠ i3 := τ.symm.injective.ne (by decide)
  have h12 : i1 ≠ i2 := τ.symm.injective.ne (by decide)
  have h13 : i1 ≠ i3 := τ.symm.injective.ne (by decide)
  have h23 : i2 ≠ i3 := τ.symm.injective.ne (by decide)
  -- Any bijection `Fin 4 → Fin 4` pairs `{i0, i2}` and `{i1, i3}` into one of the 3 unordered
  -- pairings of `{0, 1, 2, 3}`: `{(0,3),(1,2)}`, `{(0,2),(1,3)}`, or `{(0,1),(2,3)}`.
  have hpair : (ms i0 * ms i2 + ms i1 * ms i3 = ms 0 * ms 3 + ms 1 * ms 2) ∨
      (ms i0 * ms i2 + ms i1 * ms i3 = ms 0 * ms 2 + ms 1 * ms 3) ∨
      (ms i0 * ms i2 + ms i1 * ms i3 = ms 0 * ms 1 + ms 2 * ms 3) := by
    have h4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ({a, c} : Finset (Fin 4)) = {0, 3} ∨ ({a, c} : Finset (Fin 4)) = {1, 2} ∨
        ({a, c} : Finset (Fin 4)) = {0, 2} ∨ ({a, c} : Finset (Fin 4)) = {1, 3} ∨
        ({a, c} : Finset (Fin 4)) = {0, 1} ∨ ({a, c} : Finset (Fin 4)) = {2, 3} := by
      decide
    have hcompl : ∀ (S T : Finset (Fin 4)), Disjoint S T → (S ∪ T = Finset.univ) →
        T = Finset.univ \ S := fun S T hd hu => by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hxT hxS; exact Finset.disjoint_left.mp hd hxS hxT
      · intro hxS
        have hmem : x ∈ S ∪ T := hu ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp hmem).resolve_left hxS
    have hdisj : Disjoint ({i0, i2} : Finset (Fin 4)) {i1, i3} := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact h01 h
      · exact h03 h
      · exact h12 h.symm
      · exact h23 h
    have hcard4 : ({i0, i2} ∪ {i1, i3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h02, Finset.card_pair h13]
    have huniv : ({i0, i2} ∪ {i1, i3} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard4)
    have hT := hcompl {i0, i2} {i1, i3} hdisj huniv
    have hprod : ∀ (x y a b : Fin 4), x ≠ y → a ≠ b →
        ({x, y} : Finset (Fin 4)) = {a, b} → ms x * ms y = ms a * ms b := by
      intro x y a b hxy hab hset
      have hx : x ∈ ({a, b} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · exact mul_comm _ _
      · exact (hxy rfl).elim
    rcases h4 i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 with h | h | h | h | h | h
    · left
      have hT' : ({i1, i3} : Finset (Fin 4)) = {1, 2} := by rw [hT, h]; decide
      rw [hprod i0 i2 0 3 h02 (by decide) h, hprod i1 i3 1 2 h13 (by decide) hT']
    · left
      have hT' : ({i1, i3} : Finset (Fin 4)) = {0, 3} := by rw [hT, h]; decide
      rw [hprod i0 i2 1 2 h02 (by decide) h, hprod i1 i3 0 3 h13 (by decide) hT', add_comm]
    · right; left
      have hT' : ({i1, i3} : Finset (Fin 4)) = {1, 3} := by rw [hT, h]; decide
      rw [hprod i0 i2 0 2 h02 (by decide) h, hprod i1 i3 1 3 h13 (by decide) hT']
    · right; left
      have hT' : ({i1, i3} : Finset (Fin 4)) = {0, 2} := by rw [hT, h]; decide
      rw [hprod i0 i2 1 3 h02 (by decide) h, hprod i1 i3 0 2 h13 (by decide) hT', add_comm]
    · right; right
      have hT' : ({i1, i3} : Finset (Fin 4)) = {2, 3} := by rw [hT, h]; decide
      rw [hprod i0 i2 0 1 h02 (by decide) h, hprod i1 i3 2 3 h13 (by decide) hT']
    · right; right
      have hT' : ({i1, i3} : Finset (Fin 4)) = {0, 1} := by rw [hT, h]; decide
      rw [hprod i0 i2 2 3 h02 (by decide) h, hprod i1 i3 0 1 h13 (by decide) hT', add_comm]
  rcases hpair with h | h | h
  · rw [h]
  · rw [h]; nlinarith [mul_nonneg (sub_nonneg.mpr hm01) (sub_nonneg.mpr hm23)]
  · rw [h]; nlinarith [mul_nonneg (sub_nonneg.mpr (hm01.trans hm12)) (sub_nonneg.mpr (hm12.trans hm23))]

/-- **Exact 3-Regime SOS Theorem for Unequal-Fiber `C_4[T_w]` (`Neon 177` Theorem 1.4(2)):**
For EVERY nonnegative weight vector `w : Fin 4 → ℝ`,
`3 * fourCycleBlowupArea w ≤ baseTransDeficit (dirCycleDigraph 4 _) w`!
Moreover, for strictly positive weights `w > 0`, equality holds **if and only if**
`w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3`. -/
theorem fourCycleBlowup_three_P_le_h (w : Fin 4 → ℝ) (hw : ∀ i : Fin 4, 0 ≤ w i) :
    3 * fourCycleBlowupArea w ≤ baseTransDeficit (dirCycleDigraph 4 (by omega)) w := by
  rw [fourCycleBlowup_deficit_eq]
  have hrearr := fourCycle_rearrangement_le w
  dsimp only at hrearr
  set ms := w ∘ Tuple.sort w
  have hm : Monotone ms := Tuple.monotone_sort w
  have hm0 : 0 ≤ ms 0 := hw _
  have hm01 : ms 0 ≤ ms 1 := hm (by decide)
  have hm12 : ms 1 ≤ ms 2 := hm (by decide)
  have hm23 : ms 2 ≤ ms 3 := hm (by decide)
  set a := ms 0
  set b := ms 1 - ms 0
  set c := ms 2 - ms 1
  set d := ms 3 - ms 2
  have ha : 0 ≤ a := hm0
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  have hd : 0 ≤ d := by linarith
  suffices hmin : 3 * fourCycleBlowupArea w ≤ ms 0 * ms 3 + ms 1 * ms 2 by linarith
  unfold fourCycleBlowupArea
  dsimp only
  change 3 * (ms 0 * ms 1 - (1 / 4 : ℝ) * (max 0 (ms 0 + ms 1 - ms 2)) ^ 2 -
      (1 / 12 : ℝ) * (max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3)) ^ 2) ≤ ms 0 * ms 3 + ms 1 * ms 2
  rcases le_or_gt (ms 0 + ms 1) (ms 2) with hR1 | hR1
  · -- Regime 1: `m₃ ≥ m₁ + m₂`
    have h1 : max 0 (ms 0 + ms 1 - ms 2) = 0 := max_eq_left (by linarith)
    have h2 : max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3) = 0 := max_eq_left (by linarith)
    rw [h1, h2]
    nlinarith [sq_nonneg (ms 1 - ms 0), mul_nonneg hm0 (by linarith : 0 ≤ ms 1)]
  · rcases le_or_gt (ms 0 + ms 1 + ms 2) (2 * ms 3) with hR2 | hR2
    · -- Regime 2: `m₃ < m₁ + m₂` and `2 m₄ ≥ m₁ + m₂ + m₃`
      have h1 : max 0 (ms 0 + ms 1 - ms 2) = ms 0 + ms 1 - ms 2 := max_eq_right (by linarith)
      have h2 : max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3) = 0 := max_eq_left (by linarith)
      rw [h1, h2]
      have hident : 2 * ms 0 * (ms 0 + ms 1 + ms 2) + 4 * ms 1 * ms 2 - 12 * ms 0 * ms 1 +
          3 * (ms 0 + ms 1 - ms 2) ^ 2 = a ^ 2 + 4 * b ^ 2 + 4 * b * c + 3 * c ^ 2 := by
        dsimp only [a, b, c]; ring
      have hnn : 0 ≤ a ^ 2 + 4 * b ^ 2 + 4 * b * c + 3 * c ^ 2 := by nlinarith
      nlinarith
    · -- Regime 3: `2 m₄ < m₁ + m₂ + m₃` (exact SOS equality!)
      have h1 : max 0 (ms 0 + ms 1 - ms 2) = ms 0 + ms 1 - ms 2 := max_eq_right (by linarith)
      have h2 : max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3) = ms 0 + ms 1 + ms 2 - 2 * ms 3 :=
        max_eq_right (by linarith)
      rw [h1, h2]
      have hident : ms 0 * ms 3 + ms 1 * ms 2 -
          3 * (ms 0 * ms 1 - (1 / 4 : ℝ) * (ms 0 + ms 1 - ms 2) ^ 2 -
            (1 / 12 : ℝ) * (ms 0 + ms 1 + ms 2 - 2 * ms 3) ^ 2) =
          b ^ 2 + b * c + c ^ 2 + c * d + d ^ 2 := by
        dsimp only [b, c, d]; ring
      have hnn : 0 ≤ b ^ 2 + b * c + c ^ 2 + c * d + d ^ 2 := by nlinarith
      linarith

/-- **Exact Equality Rigidity for Strictly Positive `C_4[T_w]` (`Neon 177` Thm 1.4(2)):**
For strictly positive weights `w > 0`, `3 * P(C_4[T_w]) = h(C_4[T_w])` holds if and only if
all four fiber weights are equal (`w 0 = w 1 = w 2 = w 3`). -/
theorem fourCycleBlowup_three_P_eq_h_iff {w : Fin 4 → ℝ} (hw : ∀ i : Fin 4, 0 < w i) :
    3 * fourCycleBlowupArea w = baseTransDeficit (dirCycleDigraph 4 (by omega)) w ↔
      w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 := by
  constructor
  · intro heq
    rw [fourCycleBlowup_deficit_eq] at heq
    have hrearr := fourCycle_rearrangement_le w
    dsimp only at hrearr
    set ms := w ∘ Tuple.sort w
    have hm : Monotone ms := Tuple.monotone_sort w
    have hm0 : 0 < ms 0 := hw _
    have hm01 : ms 0 ≤ ms 1 := hm (by decide)
    have hm12 : ms 1 ≤ ms 2 := hm (by decide)
    have hm23 : ms 2 ≤ ms 3 := hm (by decide)
    set a := ms 0; set b := ms 1 - ms 0; set c := ms 2 - ms 1; set d := ms 3 - ms 2
    have hb : 0 ≤ b := by linarith
    have hc : 0 ≤ c := by linarith
    have hd : 0 ≤ d := by linarith
    have hle_min : ms 0 * ms 3 + ms 1 * ms 2 ≤ 3 * fourCycleBlowupArea w := by linarith
    unfold fourCycleBlowupArea at hle_min
    dsimp only at hle_min
    change ms 0 * ms 3 + ms 1 * ms 2 ≤
      3 * (ms 0 * ms 1 - (1 / 4 : ℝ) * (max 0 (ms 0 + ms 1 - ms 2)) ^ 2 -
        (1 / 12 : ℝ) * (max 0 (ms 0 + ms 1 + ms 2 - 2 * ms 3)) ^ 2) at hle_min
    have hbcd : b = 0 ∧ c = 0 ∧ d = 0 := by
      rcases le_or_gt (ms 0 + ms 1) (ms 2) with hR1 | hR1
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hle_min
        nlinarith [sq_nonneg (ms 1 - ms 0), mul_pos hm0 (lt_of_lt_of_le hm0 hm01)]
      · rcases le_or_gt (ms 0 + ms 1 + ms 2) (2 * ms 3) with hR2 | hR2
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hle_min
          have hident : 2 * ms 0 * (ms 0 + ms 1 + ms 2) + 4 * ms 1 * ms 2 - 12 * ms 0 * ms 1 +
              3 * (ms 0 + ms 1 - ms 2) ^ 2 = a ^ 2 + 4 * b ^ 2 + 4 * b * c + 3 * c ^ 2 := by
            dsimp only [a, b, c]; ring
          nlinarith [sq_pos_of_pos hm0]
        · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hle_min
          have hident : ms 0 * ms 3 + ms 1 * ms 2 -
              3 * (ms 0 * ms 1 - (1 / 4 : ℝ) * (ms 0 + ms 1 - ms 2) ^ 2 -
                (1 / 12 : ℝ) * (ms 0 + ms 1 + ms 2 - 2 * ms 3) ^ 2) =
              b ^ 2 + b * c + c ^ 2 + c * d + d ^ 2 := by
            dsimp only [b, c, d]; ring
          have h0 : b ^ 2 + b * c + c ^ 2 + c * d + d ^ 2 ≤ 0 := by linarith
          refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hconst : ∀ i : Fin 4, ms i = ms 0 := by
      intro i; fin_cases i
      · rfl
      · change ms 1 = ms 0; dsimp [b] at hbcd; linarith
      · change ms 2 = ms 0; dsimp [b, c] at hbcd; linarith
      · change ms 3 = ms 0; dsimp [b, c, d] at hbcd; linarith
    have hw_eq : ∀ i : Fin 4, w i = ms 0 := fun i => by
      have : w i = ms ((Tuple.sort w).symm i) := by simp [ms]
      rw [this, hconst]
    exact ⟨by rw [hw_eq 0, hw_eq 1], by rw [hw_eq 1, hw_eq 2], by rw [hw_eq 2, hw_eq 3]⟩
  · rintro ⟨h01, h12, h23⟩
    have hall : ∀ i : Fin 4, w i = w 0 := fun i => by
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
    have hms : ∀ i : Fin 4, (w ∘ Tuple.sort w) i = w 0 := fun i => hall _
    rw [fourCycleBlowup_deficit_eq]
    unfold fourCycleBlowupArea
    simp only [hms]
    rw [max_eq_right (by linarith [hw 0]), max_eq_right (by linarith [hw 0]), hall 1, hall 2, hall 3]
    ring

/-- **All Longer Unequal-Fiber Cycle Blowups `C_m[T_w]` (`m ≥ 5`, `Neon 177` Theorem 1.4(3)):**
For EVERY `m ≥ 5` and EVERY nonnegative weight vector `w : Fin m → ℝ` with sorted weights
`ms := w ∘ Tuple.sort w`,
`3 * (ms 0 * ms 1) ≤ 3 * (ms 1)² ≤ baseTransDeficit (dirCycleDigraph m _) w`!
Since `P(C_m[T_w]) ≤ ms 0 * ms 1` (by `cycleBlowup_cdf_ge_id` and dropping ramps `≥ 3`),
this unconditionally proves `3 * P(C_m[T_w]) ≤ h(C_m[T_w])` for ALL `m ≥ 5`! -/
theorem fiveCycleOrMoreBlowup_three_P_le_h {m : ℕ} (hm : 5 ≤ m)
    (w : Fin m → ℝ) (hw : ∀ i : Fin m, 0 ≤ w i) :
    let ms := w ∘ Tuple.sort w
    3 * (ms ⟨0, by omega⟩ * ms ⟨1, by omega⟩) ≤
      baseTransDeficit (dirCycleDigraph m (by omega)) w := by
  intro ms
  let τ : Equiv.Perm (Fin m) := Tuple.sort w
  have hm_mono : Monotone ms := Tuple.monotone_sort w
  have hms0_nn : 0 ≤ ms ⟨0, by omega⟩ := hw _
  have hms01 : ms ⟨0, by omega⟩ ≤ ms ⟨1, by omega⟩ := hm_mono (by simp [Fin.le_def])
  -- Take 4 vertices `S = {τ 1, τ 2, τ 3, τ 4}` of weights `≥ ms 1`.
  let i1 : Fin m := τ ⟨1, by omega⟩
  let i2 : Fin m := τ ⟨2, by omega⟩
  let i3 : Fin m := τ ⟨3, by omega⟩
  let i4 : Fin m := τ ⟨4, by omega⟩
  let S : Finset (Fin m) := {i1, i2, i3, i4}
  have hS_card : S.card = 4 := by
    have h12 : i1 ≠ i2 := τ.injective.ne (by simp [Fin.ext_iff])
    have h13 : i1 ≠ i3 := τ.injective.ne (by simp [Fin.ext_iff])
    have h14 : i1 ≠ i4 := τ.injective.ne (by simp [Fin.ext_iff])
    have h23 : i2 ≠ i3 := τ.injective.ne (by simp [Fin.ext_iff])
    have h24 : i2 ≠ i4 := τ.injective.ne (by simp [Fin.ext_iff])
    have h34 : i3 ≠ i4 := τ.injective.ne (by simp [Fin.ext_iff])
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34]
  have hwS : ∀ u ∈ S, ms ⟨1, by omega⟩ ≤ w u := by
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hm_mono (by simp [Fin.le_def])
    · exact hm_mono (by simp [Fin.le_def])
    · exact hm_mono (by simp [Fin.le_def])
  -- In `C_m` (`m ≥ 5`), `S` cannot be closed under `cycNext`, so at most `3` arcs lie inside `S`!
  have hex_exit : ∃ u ∈ S, cycNext u ∉ S := by
    by_contra hclosed
    push Not at hclosed
    have hiter : ∀ k : ℕ, (cycNext^[k]) i1 ∈ S := by
      intro k; induction k with
      | zero => simp [S]
      | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
    have hval : ∀ k : ℕ, ((cycNext^[k]) i1).1 = (i1.1 + k) % m := by
      intro k; induction k with
      | zero => simp [Nat.mod_eq_of_lt i1.isLt]
      | succ k ih =>
        rw [Function.iterate_succ_apply']; dsimp only [cycNext]; rw [ih, Nat.mod_add_mod, Nat.add_assoc]
    have hall : S = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      let k := (x.1 + m - i1.1) % m
      have hxeq : (cycNext^[k]) i1 = x := by
        apply Fin.ext; rw [hval k]
        dsimp only [k]; rw [Nat.add_mod_mod]
        have h1 : i1.1 + (x.1 + m - i1.1) = x.1 + m := by have := i1.isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      rw [← hxeq]; exact hiter k
    have hc := congrArg Finset.card hall
    rw [hS_card, Finset.card_univ, Fintype.card_fin] at hc; omega
  -- `baseTransDeficit = (1/2) ∑_{u ≠ v, ¬adj u v, ¬adj v u} w u * w v`.
  let D := dirCycleDigraph m (by omega)
  have hOr : IsOriented D := by
    intro u v huv hvu
    dsimp only [D, dirCycleDigraph] at huv hvu
    have h1 : cycNext (cycNext u) = u := by rw [← huv, ← hvu]
    have h2 := congrArg Fin.val h1
    dsimp only [cycNext] at h2
    rw [Nat.mod_add_mod] at h2
    have hu := u.isLt
    by_cases hc : u.1 + 2 < m
    · rw [Nat.mod_eq_of_lt hc] at h2; omega
    · have hsub : (u.1 + 1 + 1) % m = u.1 + 2 - m := by
        have : u.1 + 1 + 1 = u.1 + 2 := by omega
        rw [this, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h2; omega
  have hdef_eq : 2 * baseTransDeficit D w =
      ∑ u : Fin m, ∑ v : Fin m, if NonEdge D u v then w u * w v else 0 := by
    have hsq : (totalWeight w) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, w u * w v := by
      unfold totalWeight; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    have hdiag : ∑ u : Fin m, ∑ v : Fin m, (if u = v then w u * w v else 0) =
        ∑ u : Fin m, (w u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => by simp [sq]
    have h2E := two_mul_weightedArcMass_eq_undir hOr w
    have hpart : ∀ u v : Fin m,
        w u * w v = (if u = v then w u * w v else 0) +
          (if (undirSimpleGraph D).Adj u v then w u * w v else 0) +
          (if NonEdge D u v then w u * w v else 0) := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [undirSimpleGraph, D.loopless u, NonEdge]
      · by_cases ha : D.adj u v ∨ D.adj v u
        · have hne : ¬ NonEdge D u v := fun h => ha.elim h.2.1 h.2.2
          simp [huv, undirSimpleGraph, ha, hne]
        · push Not at ha
          have hne : NonEdge D u v := ⟨huv, ha.1, ha.2⟩
          simp [huv, undirSimpleGraph, ha.1, ha.2, hne]
    have htot : ∑ u : Fin m, ∑ v : Fin m, w u * w v =
        (∑ u : Fin m, (w u) ^ 2) + 2 * weightedArcMass D w +
        ∑ u : Fin m, ∑ v : Fin m, if NonEdge D u v then w u * w v else 0 := by
      conv_lhs => rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpart u v]
      simp_rw [Finset.sum_add_distrib, hdiag, ← h2E]
    have hdiv : ∑ u : Fin m, (w u) ^ 2 / 2 = (∑ u : Fin m, (w u) ^ 2) / 2 := (Finset.sum_div _ _ _).symm
    unfold baseTransDeficit
    rw [hdiv]
    linarith
  -- Restrict the non-edge sum to `S × S` and count!
  have hne_ge : (6 : ℝ) * (ms ⟨1, by omega⟩) ^ 2 ≤
      ∑ u : Fin m, ∑ v : Fin m, if NonEdge D u v then w u * w v else 0 := by
    have hsub1 : ∑ u ∈ S, ∑ v ∈ S, (if NonEdge D u v then w u * w v else 0) ≤
        ∑ u : Fin m, ∑ v : Fin m, if NonEdge D u v then w u * w v else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (hw _) (hw _); exact le_rfl)
        |>.trans ?_
      refine Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ => by split_ifs; exact mul_nonneg (hw _) (hw _); exact le_rfl
    have hsub2 : ∑ u ∈ S, ∑ v ∈ S, (if NonEdge D u v then (ms ⟨1, by omega⟩) ^ 2 else 0) ≤
        ∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then w u * w v else 0 := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      split_ifs
      · have h1 := hwS u hu; have h2 := hwS v hv
        have hms1_nn : 0 ≤ ms ⟨1, by omega⟩ := le_trans hms0_nn hms01
        nlinarith
      · exact le_rfl
    -- Count ordered non-edges in `S × S`: `12 - 2 * (#arcs in S) ≥ 12 - 6 = 6`!
    have harcs_S : (∑ u ∈ S, ∑ v ∈ S, if D.adj u v then (1 : ℕ) else 0) ≤ 3 := by
      obtain ⟨u0, hu0S, hu0exit⟩ := hex_exit
      have hterm : ∀ u ∈ S, (∑ v ∈ S, if D.adj u v then (1 : ℕ) else 0) =
          if cycNext u ∈ S then 1 else 0 := by
        intro u _
        have h1 : ∀ v ∈ S, (if D.adj u v then (1 : ℕ) else 0) = if v = cycNext u then 1 else 0 :=
          fun v _ => by simp [D, dirCycleDigraph]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ u ∈ S, (if cycNext u ∈ S then (1 : ℕ) else 0) =
          (if cycNext u0 ∈ S then 1 else 0) +
          ∑ u ∈ S.erase u0, if cycNext u ∈ S then 1 else 0 := (Finset.add_sum_erase S _ hu0S).symm
      rw [hsplit]
      simp only [hu0exit, ↓reduceIte, zero_add]
      calc ∑ u ∈ S.erase u0, (if cycNext u ∈ S then (1 : ℕ) else 0)
          ≤ ∑ _u ∈ S.erase u0, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = (S.erase u0).card := by simp
        _ = 3 := by rw [Finset.card_erase_of_mem hu0S, hS_card]
    have hcount_S : (6 : ℕ) ≤ ∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then (1 : ℕ) else 0 := by
      have htot_S : ∑ u ∈ S, ∑ v ∈ S, (1 : ℕ) = 16 := by simp [hS_card]
      have hdiag_S : ∑ u ∈ S, ∑ v ∈ S, (if u = v then (1 : ℕ) else 0) = 4 := by
        simp [hS_card]
      have hrev_S : ∑ u ∈ S, ∑ v ∈ S, (if D.adj v u then (1 : ℕ) else 0) =
          ∑ u ∈ S, ∑ v ∈ S, if D.adj u v then (1 : ℕ) else 0 := Finset.sum_comm
      have hpt : ∀ u ∈ S, ∀ v ∈ S,
          (1 : ℕ) = (if u = v then 1 else 0) + (if D.adj u v then 1 else 0) +
            (if D.adj v u then 1 else 0) + (if NonEdge D u v then 1 else 0) := by
        intro u _ v _
        by_cases huv : u = v
        · subst huv; simp [D.loopless u, NonEdge]
        · by_cases h1 : D.adj u v
          · have h2 := hOr u v h1
            have hne : ¬ NonEdge D u v := fun h => h.2.1 h1
            simp [huv, h1, h2, hne]
          · by_cases h2 : D.adj v u
            · have hne : ¬ NonEdge D u v := fun h => h.2.2 h2
              simp [huv, h1, h2, hne]
            · have hne : NonEdge D u v := ⟨huv, h1, h2⟩
              simp [huv, h1, h2, hne]
      have hsum_all : (16 : ℕ) = 4 + (∑ u ∈ S, ∑ v ∈ S, if D.adj u v then 1 else 0) +
          (∑ u ∈ S, ∑ v ∈ S, if D.adj v u then 1 else 0) +
          (∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then 1 else 0) := by
        rw [← htot_S, Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv]
        simp_rw [Finset.sum_add_distrib, hdiag_S]
      omega
    have hcount_R : (6 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then (1 : ℝ) else 0 := by
      exact_mod_cast hcount_S
    have hfac : ∑ u ∈ S, ∑ v ∈ S, (if NonEdge D u v then (ms ⟨1, by omega⟩) ^ 2 else 0) =
        (∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then (1 : ℝ) else 0) * (ms ⟨1, by omega⟩) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hms1_sq : 0 ≤ (ms ⟨1, by omega⟩) ^ 2 := sq_nonneg _
    have hstep3 : (6 : ℝ) * (ms ⟨1, by omega⟩) ^ 2 ≤
        ∑ u ∈ S, ∑ v ∈ S, if NonEdge D u v then (ms ⟨1, by omega⟩) ^ 2 else 0 := by
      rw [hfac]; exact mul_le_mul_of_nonneg_right hcount_R hms1_sq
    exact hstep3.trans (hsub2.trans hsub1)
  nlinarith

end LexBlowupAndCycles

end DATG.Core.QuantileTransport
