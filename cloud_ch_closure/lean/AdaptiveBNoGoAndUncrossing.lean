/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Adaptive-`B` No-Go Theorem, Submodular Uncrossing, Blowup Reduction, and Separations

This self-contained pure-Mathlib module formalizes four structural theorems on the Adaptive-`B`
Max-Weight-Closure (Eq. (12) / Statement `(M)`) and Universal Coupled CFZ hierarchy:

1. **Universal No-Go for Fiberwise Projected Level-Expanded Lifts on `C_4` (Section 1):**
   - `AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4`: for any finite nonempty layer
     type `L`, reflexive fiberwise `A`-projected `At` and `A^2`-projected `Bt` on `ZMod 4 × L`,
     nonnegative layer weights `α`, and strictly interior `z : ZMod 4 → (0, 1)`, no positive
     row-scaling `γ(u) > 0` can make `liftedCFZ At Bt α w u ≥ γ(u) * c4Payoff z w u.1` hold for
     all nonnegative weights `w : ZMod 4 → ℝ`.
   - `AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4_half`: specialization to
     `z ≡ 1/2` (the `M_3` operator `2 w_{i+1} - w_{i+2} - w_{i+3}`).

2. **Submodular Uncrossing & Universal Coupled CFZ Hierarchy (Section 2):**
   - `AdaptiveBNoGoAndUncrossing.isCompat_inter`, `AdaptiveBNoGoAndUncrossing.isCompat_union`:
     closure of compatible relations `IsCompat A B` under pointwise meet and join.
   - `AdaptiveBNoGoAndUncrossing.cfzRow_submodular_uncrossing`: for all nonnegative weights `w`
     and arbitrary relations `B₀, B₁`,
     `cfzRow A B₀ w i + cfzRow A B₁ w i ≤ cfzRow A (B₀ ∩ B₁) w i + cfzRow A (B₀ ∪ B₁) w i`.
   - `AdaptiveBNoGoAndUncrossing.univCFZRow_eq_cfzRow_of_compat`: exact binary agreement of the
     universal coupled fractional payoff `univCFZRow` with `cfzRow` for every compatible `B`.
   - `AdaptiveBNoGoAndUncrossing.sum_cfzRow_le_univCFZRow`: Jensen / mixture dominance showing
     every convex combination of compatible `cfzRow`s is dominated by `univCFZRow` at the mixture
     point `z_μ`.
   - `AdaptiveBNoGoAndUncrossing.universalCoupledCFZ_implies_statementM`: exact restriction
     embedding proving `UniversalCoupledCFZ A.rel w → StatementM A w` for every reflexive
     `C_3`-free relation `A`.

3. **Independent-Set Blowup Reduction: Unweighted ⇒ Positive Rational & Real Weights (Section 3):**
   - `AdaptiveBNoGoAndUncrossing.blowupRel_refl`, `AdaptiveBNoGoAndUncrossing.blowupRel_c3Free`:
     the independent-set blowup `BlowupV V m = Σ v : V, Fin (m v)` preserves reflexivity and
     `C_3`-freeness.
   - `AdaptiveBNoGoAndUncrossing.univCFZRow_blowup_eq`: exact fiber-lift identity
     `univCFZRow (blowupRel A m) (fun _ => 1) (liftZ z) x = univCFZRow A (fun v => (m v : ℝ)) z x.1`
     with automatic cancellation of intra-fiber compatible edges.
   - `AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_ratWeighted`,
     `AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_realWeighted`, and
     `AdaptiveBNoGoAndUncrossing.unweighted_c3Free_universalCoupledCFZ_implies_realWeighted`:
     unweighted Universal Coupled CFZ implies the positive rational-weighted and positive
     real-weighted versions via blowup and `ℚ_{>0}` density.

4. **Support-Coupling Law & Exact Finite Separations on `N_3` and `G_9` (Section 4):**
   - `AdaptiveBNoGoAndUncrossing.indep_supp_decouples_payoff`: if `supp(p)` is an independent set
     in `A`, then combining per-row choices `z_row i` zeroes all Type-2 terms on `supp(p)` and
     decouples `c3Payoff` into `singleRowPayoff`.
   - `AdaptiveBNoGoAndUncrossing.n3_type1_only_fails` and
     `AdaptiveBNoGoAndUncrossing.n3_no_dirac_dual`: exact kernel-checked witness on
     `N_3 = Circ(11; 1, 2, 4)` with `w = ![46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]` proving
     every row has Type-1 margin `≥ 17 > 0`, so every valid dual separator `p ∈ Δ(Fin 11)` must
     contain a directed arc of `N_3` in its support.
   - `AdaptiveBNoGoAndUncrossing.g9_no_universal_p`: exact kernel-checked witness on `G_9`
     (`Fin 9`) with `w₁ = ![1, 0, 1, 0, 0, 1, 0, 0, 0]` and `w₂ = ![0, 4, 0, 0, 4, 0, 0, 0, 3]`
     proving no weight-independent probability distribution `p ∈ Δ(Fin 9)` certifies both `z ≡ 0`
     and `z ≡ 1` across all nonnegative weights.
-/

namespace AdaptiveBNoGoAndUncrossing

open Finset
open scoped BigOperators

/-! ## Section 1: Universal No-Go for Fiberwise Projected Level-Expanded Lifts on `C_4` -/

section C4NoGo

/-- The reflexive 4-cycle relation on `ZMod 4`. -/
def c4Rel (i j : ZMod 4) : Prop :=
  j = i ∨ j = i + 1

/-- Two-step reachability `A^2` on the reflexive 4-cycle `ZMod 4`. -/
def c4Pow2 (i j : ZMod 4) : Prop :=
  j = i ∨ j = i + 1 ∨ j = i + 2

/-- The Eq. (12) fractional payoff on `C_4` for parameters `z` and weights `w`. -/
def c4Payoff (z w : ZMod 4 → ℝ) (i : ZMod 4) : ℝ :=
  w (i + 1) - (1 - z i) * w (i + 2) - max (z i) (z (i + 1)) * w (i + 3)

/-- The symmetric two-sided composition `At Bt ∪ Bt At` of two relations. -/
def Ct {α : Type*} (At Bt : α → α → Prop) (u v : α) : Prop :=
  (∃ x, At u x ∧ Bt x v) ∨ (∃ x, Bt u x ∧ At x v)

/-- Fiberwise lifted vertex weight `α(u) * w(u.1)` on `ZMod 4 × L`. -/
def liftedWeight {L : Type*} (α : ZMod 4 × L → ℝ) (w : ZMod 4 → ℝ) (u : ZMod 4 × L) : ℝ :=
  α u * w u.1

open Classical in
/-- The lifted CFZ row operator on `ZMod 4 × L` with layer weights `α`. -/
noncomputable def liftedCFZ {L : Type*} [Fintype L]
    (At Bt : (ZMod 4 × L) → (ZMod 4 × L) → Prop)
    (α : ZMod 4 × L → ℝ) (w : ZMod 4 → ℝ) (u : ZMod 4 × L) : ℝ :=
  ∑ v ∈ Finset.univ.filter (· ≠ u),
    liftedWeight α w v *
      ((if At u v then (1 : ℝ) else 0) + (if Bt u v then 1 else 0) -
        (if Ct At Bt u v then 1 else 0))

private lemma zmod4_add_one_ne (i : ZMod 4) : i + 1 ≠ i := by
  revert i; decide

private lemma zmod4_add_two_ne (i : ZMod 4) : i + 2 ≠ i := by
  revert i; decide

private lemma zmod4_add_two_ne_add_one (i : ZMod 4) : i + 2 ≠ i + 1 := by
  revert i; decide

private lemma zmod4_add_three_ne (i : ZMod 4) : i + 3 ≠ i := by
  revert i; decide

private lemma zmod4_add_three_ne_add_one (i : ZMod 4) : i + 3 ≠ i + 1 := by
  revert i; decide

private lemma zmod4_add_three_ne_add_two (i : ZMod 4) : i + 3 ≠ i + 2 := by
  revert i; decide

private lemma not_c4Rel_add_two (i : ZMod 4) : ¬ c4Rel i (i + 2) := by
  rintro (h | h)
  · exact zmod4_add_two_ne i h
  · exact zmod4_add_two_ne_add_one i h

private lemma not_c4Rel_add_three (i : ZMod 4) : ¬ c4Rel i (i + 3) := by
  rintro (h | h)
  · exact zmod4_add_three_ne i h
  · exact zmod4_add_three_ne_add_one i h

private lemma not_c4Pow2_add_three (i : ZMod 4) : ¬ c4Pow2 i (i + 3) := by
  rintro (h | h | h)
  · exact zmod4_add_three_ne i h
  · exact zmod4_add_three_ne_add_one i h
  · exact zmod4_add_three_ne_add_two i h

private lemma pi_single_one_nonneg (a j : ZMod 4) :
    0 ≤ Pi.single (M := fun _ : ZMod 4 => ℝ) a (1 : ℝ) j := by
  by_cases h : j = a
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- At `z ≡ 1/2`, the `C_4` Eq. (12) payoff equals `(1/2) * (2 w_{i+1} - w_{i+2} - w_{i+3})`. -/
theorem c4Payoff_half (w : ZMod 4 → ℝ) (i : ZMod 4) :
    c4Payoff (fun _ => (1 / 2 : ℝ)) w i =
      (1 / 2 : ℝ) * (2 * w (i + 1) - w (i + 2) - w (i + 3)) := by
  simp only [c4Payoff, max_self]
  ring

/-- **Theorem 1 (Universal No-Go for Fiberwise Projected Level-Expanded Lifts on `C_4`):**
No reflexive fiberwise `A`-projected `At` and `A^2`-projected `Bt` on `ZMod 4 × L` with nonnegative
layer weights `α` can dominate `γ(u) * c4Payoff z w u.1` (with `γ(u) > 0`) uniformly over all
nonnegative weights `w : ZMod 4 → ℝ` whenever `z` is strictly interior (`0 < z i < 1`). -/
theorem no_fiberwise_projected_cfz_lift_c4
    {L : Type*} [Fintype L] [Nonempty L]
    (At Bt : (ZMod 4 × L) → (ZMod 4 × L) → Prop)
    (α : ZMod 4 × L → ℝ) (z : ZMod 4 → ℝ)
    (hAt_refl : ∀ u, At u u)
    (hBt_refl : ∀ u, Bt u u)
    (hAt_proj : ∀ u v, At u v → c4Rel u.1 v.1)
    (hBt_proj : ∀ u v, Bt u v → c4Pow2 u.1 v.1)
    (hα : ∀ u, 0 ≤ α u)
    (hz : ∀ i : ZMod 4, 0 < z i ∧ z i < 1) :
    ¬ ∀ u : ZMod 4 × L, ∃ γ : ℝ, 0 < γ ∧
      ∀ w : ZMod 4 → ℝ, (∀ j, 0 ≤ w j) →
        γ * c4Payoff z w u.1 ≤ liftedCFZ At Bt α w u := by
  classical
  intro hdom
  choose γ hγ_pos hγ_le using hdom
  let P : ZMod 4 × L → Finset (ZMod 4 × L) := fun u =>
    Finset.univ.filter (fun v => v.1 = u.1 + 1 ∧ At u v ∧ Bt u v)
  let Q₂ : ZMod 4 × L → Finset (ZMod 4 × L) := fun u =>
    Finset.univ.filter (fun v => v.1 = u.1 + 2 ∧ Ct At Bt u v ∧ ¬ Bt u v)
  let Q₃ : ZMod 4 × L → Finset (ZMod 4 × L) := fun u =>
    Finset.univ.filter (fun v => v.1 = u.1 + 3 ∧ Ct At Bt u v)
  let W : Finset (ZMod 4 × L) → ℝ := fun S => ∑ v ∈ S, α v
  have hAt_ct : ∀ u v, At u v → Ct At Bt u v := fun u v h =>
    Or.inl ⟨v, h, hBt_refl v⟩
  have hBt_ct : ∀ u v, Bt u v → Ct At Bt u v := fun u v h =>
    Or.inr ⟨v, h, hAt_refl v⟩
  -- Step 1: Evaluate at `w₁ = e_{u.1 + 1}` to obtain `0 < γ u ≤ W (P u)`.
  have hγ_le_WP : ∀ u : ZMod 4 × L, γ u ≤ W (P u) := by
    intro u
    let w₁ : ZMod 4 → ℝ := Pi.single (u.1 + 1) (1 : ℝ)
    have hpay₁ : c4Payoff z w₁ u.1 = 1 := by
      simp only [c4Payoff, w₁, Pi.single_eq_same,
        Pi.single_eq_of_ne (zmod4_add_two_ne_add_one u.1),
        Pi.single_eq_of_ne (zmod4_add_three_ne_add_one u.1)]
      ring
    have h1 := hγ_le u w₁ (pi_single_one_nonneg (u.1 + 1))
    rw [hpay₁, mul_one] at h1
    have hlhs : liftedCFZ At Bt α w₁ u ≤ W (P u) := by
      simp only [liftedCFZ, liftedWeight, W]
      have hterm :
          ∀ v ∈ Finset.univ.filter (· ≠ u),
            α v * w₁ v.1 *
                ((if At u v then (1 : ℝ) else 0) + (if Bt u v then 1 else 0) -
                  (if Ct At Bt u v then 1 else 0)) ≤
              if v ∈ P u then α v else 0 := by
        intro v _
        by_cases hv1 : v.1 = u.1 + 1
        · have hw1 : w₁ v.1 = 1 := by simp [w₁, hv1]
          rw [hw1, mul_one]
          by_cases hA : At u v <;> by_cases hB : Bt u v
          · have hC : Ct At Bt u v := hAt_ct u v hA
            have hvP : v ∈ P u := by simp [P, hv1, hA, hB]
            simp [hA, hB, hC, hvP]
          · have hC : Ct At Bt u v := hAt_ct u v hA
            have hvP : v ∉ P u := by simp [P, hB]
            simp [hA, hB, hC, hvP]
          · have hC : Ct At Bt u v := hBt_ct u v hB
            have hvP : v ∉ P u := by simp [P, hA]
            simp [hA, hB, hC, hvP]
          · have hvP : v ∉ P u := by simp [P, hA]
            by_cases hC : Ct At Bt u v
            · simp only [hA, hB, hC, hvP, ↓reduceIte, add_zero, zero_sub, mul_neg, mul_one]
              linarith [hα v]
            · simp [hA, hB, hC, hvP]
        · have hw1 : w₁ v.1 = 0 := Pi.single_eq_of_ne hv1 1
          have hvP : v ∉ P u := by simp [P, hv1]
          simp [hw1, hvP]
      calc
        ∑ v ∈ Finset.univ.filter (· ≠ u),
            α v * w₁ v.1 *
              ((if At u v then (1 : ℝ) else 0) + (if Bt u v then 1 else 0) -
                (if Ct At Bt u v then 1 else 0))
            ≤ ∑ v ∈ Finset.univ.filter (· ≠ u), (if v ∈ P u then α v else 0) :=
          Finset.sum_le_sum hterm
        _ = ∑ v ∈ (Finset.univ.filter (· ≠ u)).filter (· ∈ P u), α v := by
          rw [← Finset.sum_filter]
        _ = ∑ v ∈ P u, α v := by
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, and_iff_right_iff_imp]
          rintro ⟨hv1, -, -⟩ rfl
          exact zmod4_add_one_ne v.1 hv1.symm
    exact le_trans h1 hlhs
  -- Step 2: Evaluate at `w₂ = e_{u.1 + 2}` to bound `W (Q₂ u)`.
  have hQ₂_le : ∀ u : ZMod 4 × L, W (Q₂ u) ≤ (1 - z u.1) * W (P u) := by
    intro u
    let w₂ : ZMod 4 → ℝ := Pi.single (u.1 + 2) (1 : ℝ)
    have hpay₂ : c4Payoff z w₂ u.1 = -(1 - z u.1) := by
      simp only [c4Payoff, w₂, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm (zmod4_add_two_ne_add_one u.1)),
        Pi.single_eq_of_ne (zmod4_add_three_ne_add_two u.1)]
      ring
    have h2 := hγ_le u w₂ (pi_single_one_nonneg (u.1 + 2))
    rw [hpay₂] at h2
    have hlhs : liftedCFZ At Bt α w₂ u = -W (Q₂ u) := by
      simp only [liftedCFZ, liftedWeight, W]
      have hterm :
          ∀ v ∈ Finset.univ.filter (· ≠ u),
            α v * w₂ v.1 *
                ((if At u v then (1 : ℝ) else 0) + (if Bt u v then 1 else 0) -
                  (if Ct At Bt u v then 1 else 0)) =
              if v ∈ Q₂ u then -α v else 0 := by
        intro v _
        by_cases hv2 : v.1 = u.1 + 2
        · have hw2 : w₂ v.1 = 1 := by simp [w₂, hv2]
          have hnA : ¬ At u v := fun hA =>
            not_c4Rel_add_two u.1 (hv2 ▸ hAt_proj u v hA)
          rw [hw2, mul_one]
          by_cases hB : Bt u v
          · have hC : Ct At Bt u v := hBt_ct u v hB
            have hvQ : v ∉ Q₂ u := by simp [Q₂, hB]
            simp [hnA, hB, hC, hvQ]
          · by_cases hC : Ct At Bt u v
            · have hvQ : v ∈ Q₂ u := by simp [Q₂, hv2, hC, hB]
              simp [hnA, hB, hC, hvQ]
            · have hvQ : v ∉ Q₂ u := by simp [Q₂, hC]
              simp [hnA, hB, hC, hvQ]
        · have hw2 : w₂ v.1 = 0 := Pi.single_eq_of_ne hv2 1
          have hvQ : v ∉ Q₂ u := by simp [Q₂, hv2]
          simp [hw2, hvQ]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]
      congr 2
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q₂, and_iff_right_iff_imp]
      rintro ⟨hv2, -, -⟩ rfl
      exact zmod4_add_two_ne v.1 hv2.symm
    rw [hlhs] at h2
    have h1z_pos : 0 < 1 - z u.1 := sub_pos.mpr (hz u.1).2
    have hQ₂_γ : W (Q₂ u) ≤ (1 - z u.1) * γ u := by linarith
    exact le_trans hQ₂_γ (mul_le_mul_of_nonneg_left (hγ_le_WP u) h1z_pos.le)
  -- Step 3: Evaluate at `w₃ = e_{u.1 + 3}` to bound `W (Q₃ u)`.
  have hQ₃_le : ∀ u : ZMod 4 × L, W (Q₃ u) ≤ max (z u.1) (z (u.1 + 1)) * W (P u) := by
    intro u
    let w₃ : ZMod 4 → ℝ := Pi.single (u.1 + 3) (1 : ℝ)
    have hpay₃ : c4Payoff z w₃ u.1 = -max (z u.1) (z (u.1 + 1)) := by
      simp only [c4Payoff, w₃, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm (zmod4_add_three_ne_add_one u.1)),
        Pi.single_eq_of_ne (Ne.symm (zmod4_add_three_ne_add_two u.1))]
      ring
    have h3 := hγ_le u w₃ (pi_single_one_nonneg (u.1 + 3))
    rw [hpay₃] at h3
    have hlhs : liftedCFZ At Bt α w₃ u = -W (Q₃ u) := by
      simp only [liftedCFZ, liftedWeight, W]
      have hterm :
          ∀ v ∈ Finset.univ.filter (· ≠ u),
            α v * w₃ v.1 *
                ((if At u v then (1 : ℝ) else 0) + (if Bt u v then 1 else 0) -
                  (if Ct At Bt u v then 1 else 0)) =
              if v ∈ Q₃ u then -α v else 0 := by
        intro v _
        by_cases hv3 : v.1 = u.1 + 3
        · have hw3 : w₃ v.1 = 1 := by simp [w₃, hv3]
          have hnA : ¬ At u v := fun hA =>
            not_c4Rel_add_three u.1 (hv3 ▸ hAt_proj u v hA)
          have hnB : ¬ Bt u v := fun hB =>
            not_c4Pow2_add_three u.1 (hv3 ▸ hBt_proj u v hB)
          rw [hw3, mul_one]
          by_cases hC : Ct At Bt u v
          · have hvQ : v ∈ Q₃ u := by simp [Q₃, hv3, hC]
            simp [hnA, hnB, hC, hvQ]
          · have hvQ : v ∉ Q₃ u := by simp [Q₃, hC]
            simp [hnA, hnB, hC, hvQ]
        · have hw3 : w₃ v.1 = 0 := Pi.single_eq_of_ne hv3 1
          have hvQ : v ∉ Q₃ u := by simp [Q₃, hv3]
          simp [hw3, hvQ]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]
      congr 2
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q₃, and_iff_right_iff_imp]
      rintro ⟨hv3, -⟩ rfl
      exact zmod4_add_three_ne v.1 hv3.symm
    rw [hlhs] at h3
    have hmax_pos : 0 < max (z u.1) (z (u.1 + 1)) := lt_of_lt_of_le (hz u.1).1 (le_max_left _ _)
    have hQ₃_γ : W (Q₃ u) ≤ max (z u.1) (z (u.1 + 1)) * γ u := by linarith
    exact le_trans hQ₃_γ (mul_le_mul_of_nonneg_left (hγ_le_WP u) hmax_pos.le)
  -- Step 4: Minimize `W (P u)` over `ZMod 4 × L`.
  obtain ⟨u₀, _, hu₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun u : ZMod 4 × L => W (P u)) Finset.univ_nonempty
  have hm_pos : 0 < W (P u₀) := lt_of_lt_of_le (hγ_pos u₀) (hγ_le_WP u₀)
  have hP_ne : (P u₀).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [W, hne] at hm_pos
  obtain ⟨x, hxP⟩ := hP_ne
  have hx_mem : x.1 = u₀.1 + 1 ∧ At u₀ x ∧ Bt u₀ x := by simpa [P] using hxP
  -- Step 5: `P x` must meet `Bt u₀` (otherwise `P x ⊆ Q₂ u₀`).
  have hex_y : ∃ y ∈ P x, Bt u₀ y := by
    by_contra hno
    push Not at hno
    have hsub : P x ⊆ Q₂ u₀ := by
      intro y hy
      have hy_mem : y.1 = x.1 + 1 ∧ At x y ∧ Bt x y := by simpa [P] using hy
      have hy1 : y.1 = u₀.1 + 2 := by rw [hy_mem.1, hx_mem.1]; ring
      have hyC : Ct At Bt u₀ y := Or.inl ⟨x, hx_mem.2.1, hy_mem.2.2⟩
      simpa [Q₂] using ⟨hy1, hyC, hno y hy⟩
    have hWx : W (P u₀) ≤ W (P x) := hu₀_min x (Finset.mem_univ x)
    have hWsub : W (P x) ≤ W (Q₂ u₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hα v)
    have h1z_lt : 1 - z u₀.1 < 1 := by linarith [(hz u₀.1).1]
    have hlt : (1 - z u₀.1) * W (P u₀) < W (P u₀) := by nlinarith
    linarith [hQ₂_le u₀]
  -- Step 6: Any `y ∈ P x` with `Bt u₀ y` pushes all of `P y` into `Q₃ u₀`, contradiction.
  obtain ⟨y, hyP, hyBt⟩ := hex_y
  have hy_mem : y.1 = x.1 + 1 ∧ At x y ∧ Bt x y := by simpa [P] using hyP
  have hsub3 : P y ⊆ Q₃ u₀ := by
    intro t ht
    have ht_mem : t.1 = y.1 + 1 ∧ At y t ∧ Bt y t := by simpa [P] using ht
    have ht1 : t.1 = u₀.1 + 3 := by rw [ht_mem.1, hy_mem.1, hx_mem.1]; ring
    have htC : Ct At Bt u₀ t := Or.inr ⟨y, hyBt, ht_mem.2.1⟩
    simpa [Q₃] using ⟨ht1, htC⟩
  have hWy : W (P u₀) ≤ W (P y) := hu₀_min y (Finset.mem_univ y)
  have hWsub3 : W (P y) ≤ W (Q₃ u₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun v _ _ => hα v)
  have hmax_lt : max (z u₀.1) (z (u₀.1 + 1)) < 1 := max_lt (hz u₀.1).2 (hz (u₀.1 + 1)).2
  have hlt3 : max (z u₀.1) (z (u₀.1 + 1)) * W (P u₀) < W (P u₀) := by nlinarith
  linarith [hQ₃_le u₀]

/-- Corollary of Theorem 1 specialized to `z ≡ 1/2` (the `M_3` operator
`2 w_{i+1} - w_{i+2} - w_{i+3}` on `C_4`). -/
theorem no_fiberwise_projected_cfz_lift_c4_half
    {L : Type*} [Fintype L] [Nonempty L]
    (At Bt : (ZMod 4 × L) → (ZMod 4 × L) → Prop)
    (α : ZMod 4 × L → ℝ)
    (hAt_refl : ∀ u, At u u)
    (hBt_refl : ∀ u, Bt u u)
    (hAt_proj : ∀ u v, At u v → c4Rel u.1 v.1)
    (hBt_proj : ∀ u v, Bt u v → c4Pow2 u.1 v.1)
    (hα : ∀ u, 0 ≤ α u) :
    ¬ ∀ u : ZMod 4 × L, ∃ γ : ℝ, 0 < γ ∧
      ∀ w : ZMod 4 → ℝ, (∀ j, 0 ≤ w j) →
        γ * (2 * w (u.1 + 1) - w (u.1 + 2) - w (u.1 + 3)) ≤ liftedCFZ At Bt α w u := by
  intro hdom
  refine no_fiberwise_projected_cfz_lift_c4 At Bt α (fun _ => (1 / 2 : ℝ))
    hAt_refl hBt_refl hAt_proj hBt_proj hα (fun _ => by norm_num) ?_
  intro u
  obtain ⟨γ, hγ_pos, hγ_le⟩ := hdom u
  refine ⟨2 * γ, by positivity, fun w hw => ?_⟩
  rw [c4Payoff_half]
  have hring : (2 * γ) * ((1 / 2 : ℝ) * (2 * w (u.1 + 1) - w (u.1 + 2) - w (u.1 + 3))) =
      γ * (2 * w (u.1 + 1) - w (u.1 + 2) - w (u.1 + 3)) := by ring
  rw [hring]
  exact hγ_le w hw

end C4NoGo

/-! ## Section 2: Submodular Uncrossing & Universal Coupled CFZ Hierarchy -/

section SubmodularAndUniversalCFZ

/-- Compatibility of `B` with `A`: `B` is reflexive and `A ∩ Bᵀ ⊆ Δ`. -/
def IsCompat {V : Type*} (A B : V → V → Prop) : Prop :=
  (∀ v, B v v) ∧ (∀ u v, A u v → B v u → u = v)

/-- Pointwise intersection of compatible relations is compatible. -/
theorem isCompat_inter {V : Type*} {A B₀ B₁ : V → V → Prop}
    (h₀ : IsCompat A B₀) (h₁ : IsCompat A B₁) :
    IsCompat A (fun u v => B₀ u v ∧ B₁ u v) :=
  ⟨fun v => ⟨h₀.1 v, h₁.1 v⟩, fun u v hA hB => h₀.2 u v hA hB.1⟩

/-- Pointwise union of compatible relations is compatible. -/
theorem isCompat_union {V : Type*} {A B₀ B₁ : V → V → Prop}
    (h₀ : IsCompat A B₀) (h₁ : IsCompat A B₁) :
    IsCompat A (fun u v => B₀ u v ∨ B₁ u v) :=
  ⟨fun v => Or.inl (h₀.1 v), fun u v hA hB =>
    hB.elim (h₀.2 u v hA) (h₁.2 u v hA)⟩

open Classical in
/-- Exact CFZ row value `w(A°(i)) + w(B°(i)) - w((A B ∪ B A)°(i))`. -/
noncomputable def cfzRow {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) (w : V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ A i j), w j) +
  (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ B i j), w j) -
  (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A B i k), w k)

/-- **Submodular Uncrossing (`cfzRow_submodular_uncrossing`):**
For any finite vertex type `V`, any relations `A, B₀, B₁`, and any nonnegative weights `w`,
the CFZ row functional is supermodular in `B`:
`cfzRow A B₀ w i + cfzRow A B₁ w i ≤ cfzRow A (B₀ ∩ B₁) w i + cfzRow A (B₀ ∪ B₁) w i`. -/
theorem cfzRow_submodular_uncrossing {V : Type*} [Fintype V] [DecidableEq V]
    (A B₀ B₁ : V → V → Prop) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (i : V) :
    cfzRow A B₀ w i + cfzRow A B₁ w i ≤
      cfzRow A (fun u v => B₀ u v ∧ B₁ u v) w i +
      cfzRow A (fun u v => B₀ u v ∨ B₁ u v) w i := by
  classical
  simp only [cfzRow]
  have hB_eq :
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ B₀ i j), w j) +
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ B₁ i j), w j) =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (B₀ i j ∧ B₁ i j)), w j) +
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ (B₀ i j ∨ B₁ i j)), w j) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ≠ i <;> by_cases h0 : B₀ i j <;> by_cases h1 : B₁ i j <;>
      simp [hj, h0, h1]
  have hC_le :
      (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A (fun u v => B₀ u v ∧ B₁ u v) i k), w k) +
        (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A (fun u v => B₀ u v ∨ B₁ u v) i k), w k) ≤
      (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A B₀ i k), w k) +
        (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A B₁ i k), w k) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have h_inter_imp :
        Ct A (fun u v => B₀ u v ∧ B₁ u v) i k → Ct A B₀ i k ∧ Ct A B₁ i k := by
      rintro (⟨j, hA, h0, h1⟩ | ⟨j, ⟨h0, h1⟩, hA⟩)
      · exact ⟨Or.inl ⟨j, hA, h0⟩, Or.inl ⟨j, hA, h1⟩⟩
      · exact ⟨Or.inr ⟨j, h0, hA⟩, Or.inr ⟨j, h1, hA⟩⟩
    have h_union_imp :
        Ct A (fun u v => B₀ u v ∨ B₁ u v) i k → Ct A B₀ i k ∨ Ct A B₁ i k := by
      rintro (⟨j, hA, h0 | h1⟩ | ⟨j, h0 | h1, hA⟩)
      · exact Or.inl (Or.inl ⟨j, hA, h0⟩)
      · exact Or.inr (Or.inl ⟨j, hA, h1⟩)
      · exact Or.inl (Or.inr ⟨j, h0, hA⟩)
      · exact Or.inr (Or.inr ⟨j, h1, hA⟩)
    by_cases hk : k ≠ i
    · by_cases hI : Ct A (fun u v => B₀ u v ∧ B₁ u v) i k
      · obtain ⟨h0, h1⟩ := h_inter_imp hI
        by_cases hU : Ct A (fun u v => B₀ u v ∨ B₁ u v) i k <;>
          simp [hk, hI, hU, h0, h1, hw k]
      · by_cases hU : Ct A (fun u v => B₀ u v ∨ B₁ u v) i k
        · rcases h_union_imp hU with h0 | h1
          · by_cases h1 : Ct A B₁ i k <;> simp [hk, hI, hU, h0, h1, hw k]
          · by_cases h0 : Ct A B₀ i k <;> simp [hk, hI, hU, h0, h1, hw k]
        · by_cases h0 : Ct A B₀ i k <;> by_cases h1 : Ct A B₁ i k <;>
            simp [hk, hI, hU, h0, h1, hw k, add_nonneg (hw k) (hw k)]
    · simp [hk]
  linarith

open Classical in
/-- Compatible out-neighbors of `i`: `{j | j ≠ i ∧ ¬ A j i}`. -/
noncomputable def compatEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A j i)

open Classical in
/-- Universal two-sided covering edge set `Γ^A_{i, k}` for `k ∉ A(i)`. -/
noncomputable def univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)))

open Classical in
/-- Universal Coupled CFZ fractional row payoff. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

/-- The Universal Coupled CFZ property for `(A, w)`: every fractional `z ∈ [0, 1]^{V×V}` has a
vertex with nonpositive universal CFZ payoff. -/
def UniversalCoupledCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, univCFZRow A w z i ≤ 0

open Classical in
/-- **Exact Binary Agreement (`univCFZRow_eq_cfzRow_of_compat`):**
For any reflexive `A` and any compatible `B`, evaluating `univCFZRow` at the indicator `z_B`
agrees identically with `cfzRow A B w i`. -/
theorem univCFZRow_eq_cfzRow_of_compat {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) (hA : ∀ v, A v v) (hB : IsCompat A B)
    (w : V → ℝ) (i : V) :
    univCFZRow A w (fun e => if B e.1 e.2 then (1 : ℝ) else 0) i = cfzRow A B w i := by
  let zB : V × V → ℝ := fun e => if B e.1 e.2 then 1 else 0
  have hfirst :
      ∑ j ∈ compatEdges A i, w j * zB (i, j) =
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ B i j), w j := by
    have hcongr :
        ∑ j ∈ compatEdges A i, w j * zB (i, j) =
          ∑ j ∈ compatEdges A i, if B i j then w j else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hBij : B i j <;> simp [zB, hBij]
    rw [hcongr, Finset.sum_filter]
    simp only [compatEdges, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hji : j ≠ i
    · by_cases hBij : B i j
      · have hnAji : ¬ A j i := fun hAji => hji (hB.2 j i hAji hBij)
        simp [hji, hBij, hnAji]
      · simp [hji, hBij]
    · simp [hji]
  have hsup_eq :
      ∀ k : V, ¬ A i k →
        (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zB else 0) =
          if Ct A B i k then 1 else 0 := by
    intro k hnAik
    have hiff : (∃ e ∈ univGamma A i k, B e.1 e.2) ↔ Ct A B i k := by
      constructor
      · rintro ⟨e, he, hBe⟩
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
        · exact Or.inl ⟨e.1, hAie, hBe⟩
        · exact Or.inr ⟨e.2, hBe, hAek⟩
      · rintro (⟨j, hAij, hBjk⟩ | ⟨j, hBij, hAjk⟩)
        · have hjk : j ≠ k := by
            rintro rfl
            exact hnAik hAij
          have hnAkj : ¬ A k j := fun hAkj => hjk (hB.2 k j hAkj hBjk).symm
          refine ⟨(j, k), ?_, hBjk⟩
          simp [univGamma, hjk, hnAkj, hAij]
        · have hij : i ≠ j := by
            rintro rfl
            exact hnAik hAjk
          have hnAji : ¬ A j i := fun hAji => hij (hB.2 j i hAji hBij).symm
          refine ⟨(i, j), ?_, hBij⟩
          simp [univGamma, hij, hnAji, hAjk]
    by_cases hC : Ct A B i k
    · obtain ⟨e, he, hBe⟩ := hiff.mpr hC
      have hne : (univGamma A i k).Nonempty := ⟨e, he⟩
      rw [dite_eq_left hne, ite_eq_left hC]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ (fun e' _ => ?_)
        by_cases h' : B e'.1 e'.2 <;> simp [zB, h']
      · have hval : zB e = 1 := by simp [zB, hBe]
        rw [← hval]
        exact Finset.le_sup' zB he
    · rw [ite_eq_right hC]
      by_cases hne : (univGamma A i k).Nonempty
      · rw [dite_eq_left hne]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hne _ (fun e he => ?_)
          have hnBe : ¬ B e.1 e.2 := fun hBe => hC (hiff.mp ⟨e, he, hBe⟩)
          simp [zB, hnBe]
        · obtain ⟨e, he⟩ := hne
          have h0 : 0 ≤ zB e := by by_cases h' : B e.1 e.2 <;> simp [zB, h']
          exact le_trans h0 (Finset.le_sup' zB he)
      · rw [dite_eq_right hne]
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zB else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k ∧ Ct A B i k), w k := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zB else 0)
          = ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
              if Ct A B i k then w k else 0 := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hnAik : ¬ A i k := (Finset.mem_filter.mp hk).2
        rw [hsup_eq k hnAik]
        by_cases hC : Ct A B i k <;> simp [hC]
      _ = ∑ k ∈ (Finset.univ.filter (fun k => ¬ A i k)).filter (fun k => Ct A B i k), w k := by
        rw [← Finset.sum_filter]
      _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k ∧ Ct A B i k), w k := by
        rw [Finset.filter_filter]
  have hsplit :
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ Ct A B i k), w k =
        (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ A i k), w k) +
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k ∧ Ct A B i k), w k := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hAik : A i k
    · have hC : Ct A B i k := Or.inl ⟨k, hAik, hB.1 k⟩
      by_cases hki : k ≠ i <;> simp [hAik, hC, hki]
    · have hki : k ≠ i := fun h => hAik (h ▸ hA i)
      by_cases hC : Ct A B i k <;> simp [hAik, hC, hki]
  simp only [univCFZRow, cfzRow]
  change (∑ j ∈ compatEdges A i, w j * zB (i, j)) -
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
        w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zB else 0) = _
  rw [hfirst, hsecond, hsplit]
  ring

open Classical in
/-- **Jensen / Mixture Dominance (`sum_cfzRow_le_univCFZRow`):**
For any finite family `(B_t)_{t ∈ s}` of relations compatible with reflexive `A` and any convex
weights `μ` on `s` (`0 ≤ μ t`, `∑ t ∈ s, μ t = 1`), the mixture vector
`z_μ(e) = ∑ t ∈ s, μ t * 1_{B_t}(e)` lies in `[0, 1]^{V×V}` and dominates the mixture of CFZ rows
at every vertex `i` for every nonnegative weight vector `w`. -/
theorem sum_cfzRow_le_univCFZRow {V ι : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (hA : ∀ v, A v v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (s : Finset ι) (B : ι → V → V → Prop) (hB : ∀ t ∈ s, IsCompat A (B t))
    (μ : ι → ℝ) (hμ_nonneg : ∀ t ∈ s, 0 ≤ μ t) (hμ_sum : ∑ t ∈ s, μ t = 1)
    (i : V) :
    (∀ e : V × V,
      0 ≤ (∑ t ∈ s, μ t * (if B t e.1 e.2 then (1 : ℝ) else 0)) ∧
        (∑ t ∈ s, μ t * (if B t e.1 e.2 then (1 : ℝ) else 0)) ≤ 1) ∧
    (∑ t ∈ s, μ t * cfzRow A (B t) w i ≤
      univCFZRow A w (fun e => ∑ t ∈ s, μ t * (if B t e.1 e.2 then (1 : ℝ) else 0)) i) := by
  let zB : ι → V × V → ℝ := fun t e => if B t e.1 e.2 then 1 else 0
  let zμ : V × V → ℝ := fun e => ∑ t ∈ s, μ t * zB t e
  constructor
  · intro e
    change 0 ≤ zμ e ∧ zμ e ≤ 1
    constructor
    · refine Finset.sum_nonneg (fun t ht => mul_nonneg (hμ_nonneg t ht) ?_)
      by_cases h : B t e.1 e.2 <;> simp [zB, h]
    · calc
        zμ e ≤ ∑ t ∈ s, μ t := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          by_cases h : B t e.1 e.2
          · simp [zB, h]
          · simp [zB, h, hμ_nonneg t ht]
        _ = 1 := hμ_sum
  · change ∑ t ∈ s, μ t * cfzRow A (B t) w i ≤ univCFZRow A w zμ i
    have hrew :
        ∑ t ∈ s, μ t * cfzRow A (B t) w i = ∑ t ∈ s, μ t * univCFZRow A w (zB t) i := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [univCFZRow_eq_cfzRow_of_compat A (B t) hA (hB t ht) w i]
    rw [hrew]
    simp only [univCFZRow, mul_sub, Finset.sum_sub_distrib]
    have hfirst :
        ∑ t ∈ s, μ t * (∑ j ∈ compatEdges A i, w j * zB t (i, j)) =
          ∑ j ∈ compatEdges A i, w j * zμ (i, j) := by
      calc
        ∑ t ∈ s, μ t * (∑ j ∈ compatEdges A i, w j * zB t (i, j))
            = ∑ t ∈ s, ∑ j ∈ compatEdges A i, μ t * (w j * zB t (i, j)) := by
          refine Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
        _ = ∑ j ∈ compatEdges A i, ∑ t ∈ s, μ t * (w j * zB t (i, j)) :=
          Finset.sum_comm
        _ = ∑ j ∈ compatEdges A i, w j * zμ (i, j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [zμ, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => by ring)
    have hsecond :
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
            w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zμ else 0) ≤
          ∑ t ∈ s, μ t *
            (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
              w k * (if h : (univGamma A i k).Nonempty then
                (univGamma A i k).sup' h (zB t) else 0)) := by
      calc
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
            w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h zμ else 0)
            ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
                w k * (∑ t ∈ s, μ t *
                  (if h : (univGamma A i k).Nonempty then
                    (univGamma A i k).sup' h (zB t) else 0)) := by
          refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k))
          by_cases hne : (univGamma A i k).Nonempty
          · simp only [dite_eq_left hne]
            refine Finset.sup'_le hne _ (fun e he => ?_)
            refine Finset.sum_le_sum (fun t ht => ?_)
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (zB t) he) (hμ_nonneg t ht)
          · simp [dite_eq_right hne]
        _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
              ∑ t ∈ s, μ t * (w k * (if h : (univGamma A i k).Nonempty then
                (univGamma A i k).sup' h (zB t) else 0)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => by ring)
        _ = ∑ t ∈ s, ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
              μ t * (w k * (if h : (univGamma A i k).Nonempty then
                (univGamma A i k).sup' h (zB t) else 0)) := Finset.sum_comm
        _ = ∑ t ∈ s, μ t *
              (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
                w k * (if h : (univGamma A i k).Nonempty then
                  (univGamma A i k).sup' h (zB t) else 0)) := by
          refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    linarith

/-! ### Reflexive `C_3`-Free Relations, Eq. (12) Payoff, and Reduction from Universal CFZ -/

/-- A reflexive `C_3`-free relation on a vertex type `V`. -/
structure ReflexiveC3Free (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v, rel v v
  /-- `C_3`-freeness: every directed closed 3-walk collapses to a single vertex. -/
  c3Free : ∀ u v w, rel u v → rel v w → rel w u → u = v ∧ v = w

private lemma ReflexiveC3Free.antisymm {V : Type*} (A : ReflexiveC3Free V) {u v : V}
    (huv : A.rel u v) (hvu : A.rel v u) : u = v :=
  (A.c3Free u v u huv hvu (A.refl u)).1

open Classical in
/-- Strict distance-1 out-neighborhood `N_i = A°(i)`. -/
noncomputable def N {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ A.rel i j)

open Classical in
/-- Strict distance-2 shell `S_i = (A^2)°(i) \ A°(i)`. -/
noncomputable def S {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j)

open Classical in
/-- Strict distance-3 shell `T_i = (A^3)°(i) \ (A^2)°(i)`. -/
noncomputable def T {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k)

open Classical in
/-- Type-1 (same-row) covering edge set `Γ^{(1)}_{i, k} = {(i, j) | j ∈ S_i, j → k}`. -/
noncomputable def Gamma1 {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (i k : V) : Finset (V × V) :=
  ((S A i).filter (fun j => A.rel j k)).image (fun j => (i, j))

open Classical in
/-- Two-sided covering `S`-edge set `Γ_{i, k}` for `k ∈ T_i`. -/
noncomputable def Gamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (i k : V) : Finset (V × V) :=
  Gamma1 A i k ∪ ((N A i).filter (fun j => k ∈ S A j)).image (fun j => (j, k))

/-- The Eq. (12) concave piecewise-linear row payoff for a reflexive `C_3`-free relation. -/
noncomputable def c3Payoff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)

/-- Statement `(M)`: for every fractional `z ∈ [0, 1]^{V×V}`, some vertex has nonpositive Eq. (12)
payoff. -/
def StatementM {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, c3Payoff A w z i ≤ 0

open Classical in
/-- Restriction of `z : V × V → ℝ` to `1` on `A°`, `z` on `S`, and `0` outside `A^2`. -/
noncomputable def restrictZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (z : V × V → ℝ) (e : V × V) : ℝ :=
  if e.2 ∈ N A e.1 then 1
  else if e.2 ∈ S A e.1 then z e
  else 0

private lemma mem_N_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflexiveC3Free V} {i j : V} :
    j ∈ N A i ↔ j ≠ i ∧ A.rel i j := by
  simp [N]

private lemma mem_S_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflexiveC3Free V} {i j : V} :
    j ∈ S A i ↔ j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j := by
  simp [S]

private lemma mem_T_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflexiveC3Free V} {i k : V} :
    k ∈ T A i ↔ k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k := by
  simp [T]

private lemma gamma1_nonempty_of_mem_T {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) {i k : V} (hk : k ∈ T A i) :
    (Gamma1 A i k).Nonempty := by
  obtain ⟨_, _, _, j, hjS, hjk⟩ := mem_T_iff.mp hk
  refine ⟨(i, j), ?_⟩
  simp [Gamma1, hjS, hjk]

private lemma gamma_nonempty_of_mem_T {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) {i k : V} (hk : k ∈ T A i) :
    (Gamma A i k).Nonempty :=
  (gamma1_nonempty_of_mem_T A hk).mono Finset.subset_union_left

private lemma not_rev_of_mem_N {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) {i j : V} (hj : j ∈ N A i) : ¬ A.rel j i := by
  obtain ⟨hji, hij⟩ := mem_N_iff.mp hj
  intro hrev
  exact hji (A.antisymm hrev hij)

private lemma not_rev_of_mem_S {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) {i j : V} (hj : j ∈ S A i) : ¬ A.rel j i := by
  obtain ⟨_, _, u, huN, huj⟩ := mem_S_iff.mp hj
  obtain ⟨hui, hiu⟩ := mem_N_iff.mp huN
  intro hji
  exact hui (A.c3Free i u j hiu huj hji).1.symm

private lemma restrictZ_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) {z : V × V → ℝ} (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (e : V × V) :
    0 ≤ restrictZ A z e ∧ restrictZ A z e ≤ 1 := by
  classical
  simp only [restrictZ]
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact hz e
  · exact ⟨le_rfl, by norm_num⟩

/-- Exact identity between `univCFZRow` at `restrictZ A z` and Eq. (12) `c3Payoff`. -/
theorem univCFZRow_restrictZ_eq_c3Payoff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) {z : V × V → ℝ}
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (i : V) :
    univCFZRow A.rel w (restrictZ A z) i = c3Payoff A w z i := by
  classical
  -- First sum: `compatEdges` splits cleanly into `N A i` (value `1`) and `S A i` (value `z`).
  have hfirst :
      ∑ j ∈ compatEdges A.rel i, w j * restrictZ A z (i, j) =
        (∑ j ∈ N A i, w j) + ∑ j ∈ S A i, w j * z (i, j) := by
    have hdisj : Disjoint (N A i) (S A i) := by
      rw [Finset.disjoint_left]
      intro j hjN hjS
      exact (mem_S_iff.mp hjS).2.1 (mem_N_iff.mp hjN).2
    have hsub : N A i ∪ S A i ⊆ compatEdges A.rel i := by
      intro j hj
      simp only [compatEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hj with hjN | hjS
      · exact ⟨(mem_N_iff.mp hjN).1, not_rev_of_mem_N A hjN⟩
      · exact ⟨(mem_S_iff.mp hjS).1, not_rev_of_mem_S A hjS⟩
    rw [← Finset.sum_subset hsub, Finset.sum_union hdisj]
    · congr 1
      · refine Finset.sum_congr rfl (fun j hjN => ?_)
        simp [restrictZ, hjN]
      · refine Finset.sum_congr rfl (fun j hjS => ?_)
        have hjN : j ∉ N A i := Finset.disjoint_right.mp hdisj hjS
        simp [restrictZ, hjN, hjS]
    · intro j _ hnot
      have hjN : j ∉ N A i := fun h => hnot (Finset.mem_union_left _ h)
      have hjS : j ∉ S A i := fun h => hnot (Finset.mem_union_right _ h)
      simp [restrictZ, hjN, hjS]
  -- Evaluate the `sup'` term for each `k` with `¬ A.rel i k` by cases `k ∈ S`, `k ∈ T`, or neither.
  have hsup_S :
      ∀ k ∈ S A i,
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (restrictZ A z) else 0) = 1 := by
    intro k hkS
    obtain ⟨_, hnik, u, huN, huk⟩ := mem_S_iff.mp hkS
    have huk_ne : k ≠ u := by
      rintro rfl
      exact hnik (mem_N_iff.mp huN).2
    have hkNu : k ∈ N A u := mem_N_iff.mpr ⟨huk_ne, huk⟩
    have he_mem : (u, k) ∈ univGamma A.rel i k := by
      simp [univGamma, huk_ne.symm, not_rev_of_mem_N A hkNu, (mem_N_iff.mp huN).2]
    have hne : (univGamma A.rel i k).Nonempty := ⟨(u, k), he_mem⟩
    rw [dite_eq_left hne]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hne _ (fun e _ => (restrictZ_mem_Icc A hz e).2)
    · have hval : restrictZ A z (u, k) = 1 := by simp [restrictZ, hkNu]
      rw [← hval]
      exact Finset.le_sup' (restrictZ A z) he_mem
  have hsup_T :
      ∀ k ∈ T A i,
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (restrictZ A z) else 0) =
        (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0) := by
    intro k hkT
    obtain ⟨hki, hkN, hkS, _⟩ := mem_T_iff.mp hkT
    have hnik : ¬ A.rel i k := fun h => hkN (mem_N_iff.mpr ⟨hki, h⟩)
    have hsub : Gamma A i k ⊆ univGamma A.rel i k := by
      intro e he
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp he with he1 | he2
      · simp only [Gamma1, Finset.mem_image, Finset.mem_filter] at he1
        obtain ⟨j, ⟨hjS, hjk⟩, rfl⟩ := he1
        exact ⟨(mem_S_iff.mp hjS).1.symm, not_rev_of_mem_S A hjS, Or.inr ⟨rfl, hjk⟩⟩
      · simp only [Finset.mem_image, Finset.mem_filter] at he2
        obtain ⟨j, ⟨hjN, hkjS⟩, rfl⟩ := he2
        exact ⟨(mem_S_iff.mp hkjS).1.symm, not_rev_of_mem_S A hkjS,
          Or.inl ⟨(mem_N_iff.mp hjN).2, rfl⟩⟩
    have hneG : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A hkT
    have hneU : (univGamma A.rel i k).Nonempty := hneG.mono hsub
    rw [dite_eq_left hneU, dite_eq_left hneG]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hneU _ (fun e he => ?_)
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at he
      -- No edge in `univGamma A.rel i k` can lie in `N A e.1`, else `k ∈ A^2(i)`.
      have hnN : e.2 ∉ N A e.1 := by
        intro heN
        have hrel := (mem_N_iff.mp heN).2
        rcases he.2.2 with ⟨hAie, he2⟩ | ⟨he1, hAek⟩
        · rw [he2] at hrel
          by_cases he1i : e.1 = i
          · rw [he1i] at hrel
            exact hnik hrel
          · exact hkS (mem_S_iff.mpr ⟨hki, hnik, e.1, mem_N_iff.mpr ⟨he1i, hAie⟩, hrel⟩)
        · rw [he1] at heN
          exact hkS (mem_S_iff.mpr ⟨hki, hnik, e.2, heN, hAek⟩)
      by_cases heS : e.2 ∈ S A e.1
      · have heG : e ∈ Gamma A i k := by
          rcases e with ⟨a, b⟩
          dsimp only at he hnN heS
          rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
          · have hai : a ≠ i := by
              rintro rfl
              exact hkS heS
            refine Finset.mem_union_right _ ?_
            simp only [Finset.mem_image, Finset.mem_filter]
            exact ⟨a, ⟨mem_N_iff.mpr ⟨hai, hAie⟩, heS⟩, rfl⟩
          · refine Finset.mem_union_left _ ?_
            simp only [Gamma1, Finset.mem_image, Finset.mem_filter]
            exact ⟨b, ⟨heS, hAek⟩, rfl⟩
        have hval : restrictZ A z e = z e := by simp [restrictZ, hnN, heS]
        rw [hval]
        exact Finset.le_sup' z heG
      · simp only [restrictZ, hnN, heS, ↓reduceIte]
        obtain ⟨e₀, he₀⟩ := hneG
        exact le_trans (hz e₀).1 (Finset.le_sup' z he₀)
    · refine Finset.sup'_le hneG _ (fun e he => ?_)
      have heU : e ∈ univGamma A.rel i k := hsub he
      have he_eq : restrictZ A z e = z e := by
        rcases Finset.mem_union.mp he with he1 | he2
        · simp only [Gamma1, Finset.mem_image, Finset.mem_filter] at he1
          obtain ⟨j, ⟨hjS, _⟩, rfl⟩ := he1
          have hjN : j ∉ N A i := fun h => (mem_S_iff.mp hjS).2.1 (mem_N_iff.mp h).2
          simp [restrictZ, hjN, hjS]
        · simp only [Finset.mem_image, Finset.mem_filter] at he2
          obtain ⟨j, ⟨_, hkjS⟩, rfl⟩ := he2
          have hkjN : k ∉ N A j := fun h => (mem_S_iff.mp hkjS).2.1 (mem_N_iff.mp h).2
          simp [restrictZ, hkjN, hkjS]
      rw [← he_eq]
      exact Finset.le_sup' (restrictZ A z) heU
  have hsup_other :
      ∀ k : V, ¬ A.rel i k → k ∉ S A i → k ∉ T A i →
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (restrictZ A z) else 0) = 0 := by
    intro k hnik hkS hkT
    have hki : k ≠ i := fun h => hnik (h ▸ A.refl i)
    have hkN : k ∉ N A i := fun h => hnik (mem_N_iff.mp h).2
    have hzero : ∀ e ∈ univGamma A.rel i k, restrictZ A z e = 0 := by
      rintro ⟨a, b⟩ he
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at he
      -- Any `b ∈ N A a ∪ S A a` yields a `≤ 3`-step path `i →^3 k`, forcing `k ∈ S ∪ T`.
      have hreach3 :
          ∀ u v : V, A.rel i u → A.rel u v → A.rel v k → False := by
        intro u v hiu huv hvk
        by_cases hiv : A.rel i v
        · by_cases hvi : v = i
          · subst hvi
            exact hnik hvk
          · exact hkS (mem_S_iff.mpr ⟨hki, hnik, v, mem_N_iff.mpr ⟨hvi, hiv⟩, hvk⟩)
        · have hvi : v ≠ i := fun h => hiv (h ▸ A.refl i)
          have hui : u ≠ i := by
            rintro rfl
            exact hiv huv
          have hvS : v ∈ S A i := mem_S_iff.mpr ⟨hvi, hiv, u, mem_N_iff.mpr ⟨hui, hiu⟩, huv⟩
          exact hkT (mem_T_iff.mpr ⟨hki, hkN, hkS, v, hvS, hvk⟩)
      have hnN : b ∉ N A a := by
        intro heN
        have hrel := (mem_N_iff.mp heN).2
        rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
        · exact hreach3 a a hAie (A.refl a) hrel
        · exact hreach3 a b (A.refl a) hrel hAek
      have hnS : b ∉ S A a := by
        intro heS
        obtain ⟨_, _, u, huN, hue2⟩ := mem_S_iff.mp heS
        have hrel1 := (mem_N_iff.mp huN).2
        rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
        · exact hreach3 a u hAie hrel1 hue2
        · exact hreach3 u b hrel1 hue2 hAek
      simp [restrictZ, hnN, hnS]
    by_cases hne : (univGamma A.rel i k).Nonempty
    · rw [dite_eq_left hne]
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ (fun e he => (hzero e he).le)
      · obtain ⟨e, he⟩ := hne
        rw [← hzero e he]
        exact Finset.le_sup' (restrictZ A z) he
    · rw [dite_eq_right hne]
  -- Combine the three pieces of the second sum.
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (restrictZ A z) else 0) =
        (∑ k ∈ S A i, w k) +
          ∑ k ∈ T A i,
            w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0) := by
    have hdisjST : Disjoint (S A i) (T A i) := by
      rw [Finset.disjoint_left]
      intro k hkS hkT
      exact (mem_T_iff.mp hkT).2.2.1 hkS
    have hsubST : S A i ∪ T A i ⊆ Finset.univ.filter (fun k => ¬ A.rel i k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hk with hkS | hkT
      · exact (mem_S_iff.mp hkS).2.1
      · obtain ⟨hki, hkN, _, _⟩ := mem_T_iff.mp hkT
        exact fun h => hkN (mem_N_iff.mpr ⟨hki, h⟩)
    rw [← Finset.sum_subset hsubST, Finset.sum_union hdisjST]
    · congr 1
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hsup_S k hk, mul_one]
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hsup_T k hk]
    · intro k hk hnot
      have hnik : ¬ A.rel i k := (Finset.mem_filter.mp hk).2
      have hkS : k ∉ S A i := fun h => hnot (Finset.mem_union_left _ h)
      have hkT : k ∉ T A i := fun h => hnot (Finset.mem_union_right _ h)
      rw [hsup_other k hnik hkS hkT, mul_zero]
  simp only [univCFZRow, c3Payoff]
  rw [hfirst, hsecond]
  ring

/-- **Reduction (`universalCoupledCFZ_implies_statementM`):**
For every reflexive `C_3`-free relation `A` and weight vector `w`, Universal Coupled CFZ implies
Eq. (12) Statement `(M)`. -/
theorem universalCoupledCFZ_implies_statementM {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) (hU : UniversalCoupledCFZ A.rel w) :
    StatementM A w := by
  intro z hz
  obtain ⟨i, hi⟩ := hU (restrictZ A z) (restrictZ_mem_Icc A hz)
  exact ⟨i, by rwa [univCFZRow_restrictZ_eq_c3Payoff A w hz i] at hi⟩

end SubmodularAndUniversalCFZ

/-! ## Section 3: Independent-Set Blowup Reduction (Unweighted ⇒ Rational & Real Weights) -/

section BlowupReduction

universe u

/-- Vertex type of the independent-set blowup with fiber sizes `m : V → ℕ`. -/
abbrev BlowupV (V : Type u) (m : V → ℕ) : Type u :=
  Σ v : V, Fin (m v)

/-- Independent-set blowup relation: identity within fibers, lifted `A` across distinct fibers. -/
def blowupRel {V : Type u} (A : V → V → Prop) (m : V → ℕ) (x y : BlowupV V m) : Prop :=
  x = y ∨ (x.1 ≠ y.1 ∧ A x.1 y.1)

/-- Fiber-constant lift of a fractional edge vector `z : V × V → ℝ` to `BlowupV V m`. -/
def liftZ {V : Type u} {m : V → ℕ} (z : V × V → ℝ)
    (e : BlowupV V m × BlowupV V m) : ℝ :=
  z (e.1.1, e.2.1)

/-- The independent-set blowup relation is always reflexive. -/
theorem blowupRel_refl {V : Type u} (A : V → V → Prop) (m : V → ℕ) :
    ∀ x : BlowupV V m, blowupRel A m x x :=
  fun _ => Or.inl rfl

/-- The independent-set blowup preserves `C_3`-freeness of reflexive relations. -/
theorem blowupRel_c3Free {V : Type u} {A : V → V → Prop} (m : V → ℕ)
    (hA_refl : ∀ v, A v v)
    (hA_c3 : ∀ u v w, A u v → A v w → A w u → u = v ∧ v = w) :
    ∀ x y z : BlowupV V m,
      blowupRel A m x y → blowupRel A m y z → blowupRel A m z x → x = y ∧ y = z := by
  intro x y z hxy hyz hzx
  have hproj : ∀ p q : BlowupV V m, blowupRel A m p q → A p.1 q.1 := by
    rintro p q (rfl | ⟨_, h⟩)
    · exact hA_refl p.1
    · exact h
  obtain ⟨h1, h2⟩ := hA_c3 x.1 y.1 z.1 (hproj x y hxy) (hproj y z hyz) (hproj z x hzx)
  have hxy_eq : x = y := by
    rcases hxy with rfl | ⟨hne, _⟩
    · rfl
    · exact absurd h1 hne
  have hyz_eq : y = z := by
    rcases hyz with rfl | ⟨hne, _⟩
    · rfl
    · exact absurd h2 hne
  exact ⟨hxy_eq, hyz_eq⟩

open Classical in
private noncomputable def univCFZCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (z : V × V → ℝ) (i j : V) : ℝ :=
  (if j ∈ compatEdges A i then z (i, j) else 0) -
    if ¬ A i j then
      (if h : (univGamma A i j).Nonempty then (univGamma A i j).sup' h z else 0)
    else 0

private lemma univCFZRow_eq_sum_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) :
    univCFZRow A w z i = ∑ j : V, w j * univCFZCoeff A z i j := by
  classical
  simp only [univCFZRow, univCFZCoeff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  congr 1
  · rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  · rw [← Finset.sum_filter]

private lemma abs_univCFZCoeff_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) {z : V × V → ℝ} (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (i j : V) :
    |univCFZCoeff A z i j| ≤ 1 := by
  classical
  have h1 : 0 ≤ (if j ∈ compatEdges A i then z (i, j) else 0) ∧
      (if j ∈ compatEdges A i then z (i, j) else 0) ≤ 1 := by
    by_cases hc : j ∈ compatEdges A i
    · rw [ite_eq_left hc]
      exact hz (i, j)
    · rw [ite_eq_right hc]
      exact ⟨le_rfl, by norm_num⟩
  have h2 : 0 ≤ (if ¬ A i j then
        (if h : (univGamma A i j).Nonempty then (univGamma A i j).sup' h z else 0)
      else 0) ∧
      (if ¬ A i j then
        (if h : (univGamma A i j).Nonempty then (univGamma A i j).sup' h z else 0)
      else 0) ≤ 1 := by
    by_cases hA : ¬ A i j
    · rw [ite_eq_left hA]
      by_cases hne : (univGamma A i j).Nonempty
      · rw [dite_eq_left hne]
        constructor
        · obtain ⟨e, he⟩ := hne
          exact le_trans (hz e).1 (Finset.le_sup' z he)
        · exact Finset.sup'_le hne _ (fun e _ => (hz e).2)
      · rw [dite_eq_right hne]
        exact ⟨le_rfl, by norm_num⟩
    · rw [ite_eq_right hA]
      exact ⟨le_rfl, by norm_num⟩
  rw [univCFZCoeff, abs_le]
  constructor <;> linarith

/-- **Exact Blowup Fiber-Lift Identity (`univCFZRow_blowup_eq`):**
For any reflexive `A`, positive integer fiber sizes `m`, and any `z : V × V → ℝ`, the unweighted
`univCFZRow` on the independent-set blowup at `liftZ z` equals the `m`-weighted `univCFZRow` on
the base graph `A` at `z` (intra-fiber edges cancel identically). -/
theorem univCFZRow_blowup_eq {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (hA : ∀ v, A v v)
    (m : V → ℕ) (hm : ∀ v, 0 < m v)
    (z : V × V → ℝ) (x : BlowupV V m) :
    univCFZRow (blowupRel A m) (fun _ => (1 : ℝ)) (liftZ z) x =
      univCFZRow A (fun v => (m v : ℝ)) z x.1 := by
  classical
  rw [univCFZRow_eq_sum_coeff, univCFZRow_eq_sum_coeff]
  simp only [one_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases hvx : v = x.1
  · subst hvx
    -- On the same fiber `v = x.1`, every blown-up term is `0` and the base term is `0`.
    have hbase : univCFZCoeff A z x.1 x.1 = 0 := by
      have hnot : x.1 ∉ compatEdges A x.1 := by simp [compatEdges]
      simp [univCFZCoeff, hnot, hA x.1]
    rw [hbase, mul_zero]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    let y : BlowupV V m := ⟨x.1, a⟩
    by_cases hax : a = x.2
    · have hyx : y = x := by
        cases x
        simpa [y] using hax
      have hnot : y ∉ compatEdges (blowupRel A m) x := by simp [compatEdges, hyx]
      have hrel : blowupRel A m x y := Or.inl hyx.symm
      simp [univCFZCoeff, y, hnot, hrel]
    · have hyx : y ≠ x := fun h => hax (by
        have h' : (⟨x.1, a⟩ : BlowupV V m) = ⟨x.1, x.2⟩ := h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2)
      have hnxy : ¬ blowupRel A m x y := by
        rintro (h | ⟨hne, _⟩)
        · exact hyx h.symm
        · exact hne rfl
      have hnyx : ¬ blowupRel A m y x := by
        rintro (h | ⟨hne, _⟩)
        · exact hyx h
        · exact hne rfl
      have hcompat : y ∈ compatEdges (blowupRel A m) x := by
        simp [compatEdges, hyx, hnyx]
      -- Intra-fiber `univGamma (blowupRel A m) x y` is the singleton `{(x, y)}`.
      have hgam_eq : univGamma (blowupRel A m) x y = {(x, y)} := by
        ext ⟨p, q⟩
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hne, hnrev, ⟨hxp, rfl⟩ | ⟨rfl, hqy⟩⟩
          · rcases hxp with rfl | ⟨hne1, hAxp⟩
            · exact ⟨rfl, rfl⟩
            · exfalso
              exact hnrev (Or.inr ⟨hne1, hAxp⟩)
          · rcases hqy with rfl | ⟨hne1, hAqy⟩
            · exact ⟨rfl, rfl⟩
            · exfalso
              exact hnrev (Or.inr ⟨hne1, hAqy⟩)
        · rintro ⟨rfl, rfl⟩
          exact ⟨hyx.symm, hnyx, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      simp [univCFZCoeff, y, hcompat, hnxy, hgam_eq, liftZ]
  · -- On distinct fibers `v ≠ x.1`, every element `y = ⟨v, a⟩` has the exact base coefficient.
    have hconst :
        ∀ a : Fin (m v),
          univCFZCoeff (blowupRel A m) (liftZ z) x ⟨v, a⟩ = univCFZCoeff A z x.1 v := by
      intro a
      let y : BlowupV V m := ⟨v, a⟩
      change univCFZCoeff (blowupRel A m) (liftZ z) x y = univCFZCoeff A z x.1 v
      have hyx : y ≠ x := fun h => hvx (congrArg Sigma.fst h)
      have hrel_xy : blowupRel A m x y ↔ A x.1 v := by
        constructor
        · rintro (h | ⟨_, hA⟩)
          · exact absurd h.symm hyx
          · exact hA
        · intro hA
          exact Or.inr ⟨Ne.symm hvx, hA⟩
      have hrel_yx : blowupRel A m y x ↔ A v x.1 := by
        constructor
        · rintro (h | ⟨_, hA⟩)
          · exact absurd h hyx
          · exact hA
        · intro hA
          exact Or.inr ⟨hvx, hA⟩
      have hcompat_iff : y ∈ compatEdges (blowupRel A m) x ↔ v ∈ compatEdges A x.1 := by
        simp [compatEdges, hyx, hvx, hrel_yx]
      have hlift_xy : liftZ z (x, y) = z (x.1, v) := rfl
      simp only [univCFZCoeff, hcompat_iff, hrel_xy, hlift_xy]
      congr 1
      by_cases hAxv : ¬ A x.1 v
      · rw [ite_eq_left hAxv, ite_eq_left hAxv]
        -- Project `univGamma (blowupRel A m) x y` onto `univGamma A x.1 v`.
        let proj : BlowupV V m × BlowupV V m → V × V := fun e => (e.1.1, e.2.1)
        have himg : (univGamma (blowupRel A m) x y).image proj = univGamma A x.1 v := by
          ext e
          simp only [Finset.mem_image, univGamma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨p, q⟩, ⟨hpq, hnqp, hcase⟩, rfl⟩
            dsimp only at hpq hnqp hcase
            have hproj_rel : ∀ a' b' : BlowupV V m, blowupRel A m a' b' → A a'.1 b'.1 := by
              rintro a' b' (rfl | ⟨_, h⟩)
              · exact hA a'.1
              · exact h
            have hpq1 : p.1 ≠ q.1 := by
              intro heq
              rcases hcase with ⟨hxp, hqy⟩ | ⟨hpx, hqy⟩
              · have h1 : A x.1 p.1 := hproj_rel x p hxp
                rw [heq, hqy] at h1
                exact hAxv h1
              · have h1 : A q.1 y.1 := hproj_rel q y hqy
                rw [← heq, hpx] at h1
                exact hAxv h1
            have hnqp1 : ¬ A q.1 p.1 := fun h => hnqp (Or.inr ⟨Ne.symm hpq1, h⟩)
            refine ⟨hpq1, hnqp1, ?_⟩
            rcases hcase with ⟨hxp, hqy⟩ | ⟨hpx, hqy⟩
            · exact Or.inl ⟨hproj_rel x p hxp, congrArg Sigma.fst hqy⟩
            · exact Or.inr ⟨congrArg Sigma.fst hpx, hproj_rel q y hqy⟩
          · rintro ⟨he12, hn21, ⟨hAe1, he2⟩ | ⟨he1, hAe2⟩⟩
            · rcases e with ⟨u, v'⟩
              dsimp only at he12 hn21 hAe1 he2
              subst he2
              by_cases hux : u = x.1
              · subst hux
                refine ⟨(x, y), ⟨hyx.symm, ?_, Or.inl ⟨Or.inl rfl, rfl⟩⟩, rfl⟩
                exact fun h => hn21 (hrel_yx.mp h)
              · let p : BlowupV V m := ⟨u, ⟨0, hm u⟩⟩
                have hpy : p ≠ y := fun h => he12 (congrArg Sigma.fst h)
                have hny : ¬ blowupRel A m y p := by
                  rintro (h | ⟨_, hA'⟩)
                  · exact hpy h.symm
                  · exact hn21 hA'
                refine ⟨(p, y), ⟨hpy, hny, Or.inl ⟨Or.inr ⟨Ne.symm hux, hAe1⟩, rfl⟩⟩, rfl⟩
            · rcases e with ⟨u, v'⟩
              dsimp only at he12 hn21 he1 hAe2
              subst he1
              by_cases hv'v : v' = v
              · subst hv'v
                refine ⟨(x, y), ⟨hyx.symm, ?_, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl⟩
                exact fun h => hn21 (hrel_yx.mp h)
              · let q : BlowupV V m := ⟨v', ⟨0, hm v'⟩⟩
                have hxq : x ≠ q := fun h => he12 (congrArg Sigma.fst h)
                have hnqx : ¬ blowupRel A m q x := by
                  rintro (h | ⟨_, hA'⟩)
                  · exact hxq h.symm
                  · exact hn21 hA'
                refine ⟨(x, q), ⟨hxq, hnqx, Or.inr ⟨rfl, Or.inr ⟨hv'v, hAe2⟩⟩⟩, rfl⟩
        by_cases hne : (univGamma (blowupRel A m) x y).Nonempty
        · have hne' : (univGamma A x.1 v).Nonempty := by
            rw [← himg]
            exact hne.image proj
          rw [dite_eq_left hne, dite_eq_left hne']
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le hne _ (fun e he => ?_)
            have hmem : proj e ∈ univGamma A x.1 v := by
              rw [← himg]
              exact Finset.mem_image_of_mem proj he
            exact Finset.le_sup' z hmem
          · refine Finset.sup'_le hne' _ (fun e he => ?_)
            rw [← himg] at he
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
            exact Finset.le_sup' (liftZ z) he'
        · have hne' : ¬ (univGamma A x.1 v).Nonempty := by
            rw [← himg]
            simpa using hne
          rw [dite_eq_right hne, dite_eq_right hne']
      · rw [ite_eq_right hAxv, ite_eq_right hAxv]
    calc
      ∑ a : Fin (m v), univCFZCoeff (blowupRel A m) (liftZ z) x ⟨v, a⟩
          = ∑ _a : Fin (m v), univCFZCoeff A z x.1 v :=
        Finset.sum_congr rfl (fun a _ => hconst a)
      _ = (m v : ℝ) * univCFZCoeff A z x.1 v := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma univCFZRow_scale_w {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (c : ℝ) (z : V × V → ℝ) (i : V) :
    univCFZRow A (fun v => c * w v) z i = c * univCFZRow A w z i := by
  rw [univCFZRow_eq_sum_coeff, univCFZRow_eq_sum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma nat_blowup_implies_rat {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (hA : ∀ v, A v v)
    (q : V → ℚ) (hq : ∀ v, 0 < q v)
    (hnat : ∀ m : V → ℕ, (∀ v, 0 < m v) →
      UniversalCoupledCFZ (blowupRel A m) (fun _ => (1 : ℝ))) :
    UniversalCoupledCFZ A (fun v => (q v : ℝ)) := by
  let D : ℕ := ∏ v : V, (q v).den
  have hD_pos : 0 < D := Finset.prod_pos (fun v _ => (q v).pos)
  let m : V → ℕ := fun v => (q v).num.toNat * (D / (q v).den)
  have hm_pos : ∀ v, 0 < m v := by
    intro v
    have hnum_pos : 0 < (q v).num := Rat.num_pos.mpr (hq v)
    have htoNat_pos : 0 < (q v).num.toNat := by omega
    have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hdiv_pos : 0 < D / (q v).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (q v).pos
    exact Nat.mul_pos htoNat_pos hdiv_pos
  have hm_eq : ∀ v : V, (m v : ℝ) = (D : ℝ) * (q v : ℝ) := by
    intro v
    have hnum_nonneg : 0 ≤ (q v).num := (Rat.num_pos.mpr (hq v)).le
    have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hden_ne : ((q v).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q v).den_nz
    have hmul_den : ((D / (q v).den : ℕ) : ℝ) * ((q v).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq_cast : (q v : ℝ) = ((q v).num : ℝ) / ((q v).den : ℝ) := by
      rw [Rat.cast_def]
    have htoNat : (((q v).num.toNat : ℕ) : ℝ) = ((q v).num : ℝ) := by
      have h1 : ((q v).num.toNat : ℤ) = (q v).num := Int.toNat_of_nonneg hnum_nonneg
      exact_mod_cast h1
    simp only [m, Nat.cast_mul, htoNat, hq_cast]
    field_simp [hden_ne]
    nlinarith
  intro z hz
  have hlift_Icc : ∀ e : BlowupV V m × BlowupV V m, 0 ≤ liftZ z e ∧ liftZ z e ≤ 1 :=
    fun e => hz (e.1.1, e.2.1)
  obtain ⟨x, hx⟩ := hnat m hm_pos (liftZ z) hlift_Icc
  rw [univCFZRow_blowup_eq A hA m hm_pos z x] at hx
  have hfun : (fun v : V => (m v : ℝ)) = (fun v : V => (D : ℝ) * (q v : ℝ)) := funext hm_eq
  rw [hfun, univCFZRow_scale_w] at hx
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  exact ⟨x.1, nonpos_of_mul_nonpos_right hx hD_real⟩

private lemma rat_implies_real {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop)
    (hrat : ∀ q : V → ℚ, (∀ v, 0 < q v) → UniversalCoupledCFZ A (fun v => (q v : ℝ)))
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    UniversalCoupledCFZ A w := by
  intro z hz
  by_contra hno
  push Not at hno
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : V => univCFZRow A w z i) Finset.univ_nonempty
  set ε : ℝ := univCFZRow A w z i₀ with hε_def
  have hε_pos : 0 < ε := hno i₀
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set δ : ℝ := ε / (2 * (Fintype.card V : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hex_q : ∀ v : V, ∃ r : ℚ, max 0 (w v - δ) < (r : ℝ) ∧ (r : ℝ) < w v := fun v =>
    exists_rat_btwn (max_lt (hw v) (by linarith))
  choose q hq_lo hq_hi using hex_q
  have hq_pos : ∀ v : V, 0 < q v := by
    intro v
    have h0 : (0 : ℝ) < (q v : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hq_lo v)
    exact_mod_cast h0
  obtain ⟨i, hi_le⟩ := hrat q hq_pos z hz
  have hdiff_le :
      |univCFZRow A w z i - univCFZRow A (fun v => (q v : ℝ)) z i| ≤ ε / 2 := by
    rw [univCFZRow_eq_sum_coeff, univCFZRow_eq_sum_coeff, ← Finset.sum_sub_distrib]
    calc
      |∑ j : V, (w j * univCFZCoeff A z i j - (q j : ℝ) * univCFZCoeff A z i j)|
          = |∑ j : V, (w j - (q j : ℝ)) * univCFZCoeff A z i j| := by
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j : V, |(w j - (q j : ℝ)) * univCFZCoeff A z i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : V, δ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        have hwq_nonneg : 0 ≤ w j - (q j : ℝ) := sub_nonneg.mpr (hq_hi j).le
        have hwq_le : w j - (q j : ℝ) ≤ δ := by
          have h1 : w j - δ < (q j : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hq_lo j)
          linarith
        calc
          |w j - (q j : ℝ)| * |univCFZCoeff A z i j|
              = (w j - (q j : ℝ)) * |univCFZCoeff A z i j| := by rw [abs_of_nonneg hwq_nonneg]
          _ ≤ δ * 1 := mul_le_mul hwq_le (abs_univCFZCoeff_le_one A hz i j) (abs_nonneg _) hδ_pos.le
          _ = δ := mul_one δ
      _ = (Fintype.card V : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ε / 2 := by
        simp only [δ]
        field_simp [hcard_pos.ne']
  have hrow_ge : ε ≤ univCFZRow A w z i := hi₀_min i (Finset.mem_univ i)
  have hupper := (abs_le.mp hdiff_le).2
  linarith

/-- **Blowup Reduction (Unweighted ⇒ Positive Rational Weights):**
If unweighted Universal Coupled CFZ holds for every finite nonempty reflexive graph in universe `u`,
then it holds for all positive rational weights `q : V → ℚ`. -/
theorem unweighted_universalCoupledCFZ_implies_ratWeighted
    (hunw : ∀ (V' : Type u) [Fintype V'] [DecidableEq V'] [Nonempty V']
      (A' : V' → V' → Prop), (∀ v, A' v v) → UniversalCoupledCFZ A' (fun _ => (1 : ℝ)))
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) (hA : ∀ v, A v v)
    (q : V → ℚ) (hq : ∀ v, 0 < q v) :
    UniversalCoupledCFZ A (fun v => (q v : ℝ)) := by
  refine nat_blowup_implies_rat A hA q hq (fun m hm => ?_)
  have : Nonempty (BlowupV V m) :=
    let ⟨v₀⟩ := ‹Nonempty V›
    ⟨⟨v₀, ⟨0, hm v₀⟩⟩⟩
  exact hunw (BlowupV V m) (blowupRel A m) (blowupRel_refl A m)

/-- **Blowup Reduction (Unweighted ⇒ Positive Real Weights):**
If unweighted Universal Coupled CFZ holds for every finite nonempty reflexive graph in universe `u`,
then it holds for all strictly positive real weights `w : V → ℝ`. -/
theorem unweighted_universalCoupledCFZ_implies_realWeighted
    (hunw : ∀ (V' : Type u) [Fintype V'] [DecidableEq V'] [Nonempty V']
      (A' : V' → V' → Prop), (∀ v, A' v v) → UniversalCoupledCFZ A' (fun _ => (1 : ℝ)))
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) (hA : ∀ v, A v v)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    UniversalCoupledCFZ A w :=
  rat_implies_real A
    (fun q hq => unweighted_universalCoupledCFZ_implies_ratWeighted hunw A hA q hq) w hw

/-- **`C_3`-Free Blowup Reduction (Unweighted `C_3`-Free ⇒ Positive Real-Weighted `C_3`-Free):**
Using `blowupRel_c3Free`, unweighted Universal Coupled CFZ on reflexive `C_3`-free graphs implies
the positive real-weighted version on reflexive `C_3`-free graphs. -/
theorem unweighted_c3Free_universalCoupledCFZ_implies_realWeighted
    (hunw : ∀ (V' : Type u) [Fintype V'] [DecidableEq V'] [Nonempty V']
      (A' : ReflexiveC3Free V'), UniversalCoupledCFZ A'.rel (fun _ => (1 : ℝ)))
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    UniversalCoupledCFZ A.rel w := by
  refine rat_implies_real A.rel (fun q hq => ?_) w hw
  refine nat_blowup_implies_rat A.rel A.refl q hq (fun m hm => ?_)
  have : Nonempty (BlowupV V m) :=
    let ⟨v₀⟩ := ‹Nonempty V›
    ⟨⟨v₀, ⟨0, hm v₀⟩⟩⟩
  let Ab : ReflexiveC3Free (BlowupV V m) :=
    ⟨blowupRel A.rel m, blowupRel_refl A.rel m, blowupRel_c3Free m A.refl A.c3Free⟩
  exact hunw (BlowupV V m) Ab

end BlowupReduction

/-! ## Section 4: Support-Coupling Law & Exact Finite Separations (`N_3` and `G_9`) -/

section SupportCouplingAndSeparations

/-- Single-row (Type-1-only) Eq. (12) payoff, retaining only same-row edges `Γ^{(1)}_{i, k}`. -/
noncomputable def singleRowPayoff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma1 A i k).Nonempty then (Gamma1 A i k).sup' h z else 0)

open Classical in
/-- Combined fractional edge choice `z*` built from per-row choices supported on `supp(p)`. -/
noncomputable def combinedRowZ {V : Type*} (p : V → ℝ) (zRow : V → V × V → ℝ) (e : V × V) : ℝ :=
  if 0 < p e.1 then zRow e.1 e else 0

/-- **Support-Coupling Law (`indep_supp_decouples_payoff`):**
If `p ∈ Δ(V)` has independent support in `A`, then `combinedRowZ p zRow` stays in `[0, 1]^{V×V}`,
zeroes all Type-2 covering terms on `supp(p)` so that
`c3Payoff A w z* i = singleRowPayoff A w (zRow i) i` for every `i ∈ supp(p)`, and hence any
positive per-row witness `zRow` forces `∑ i, p i * c3Payoff A w z* i > 0`. -/
theorem indep_supp_decouples_payoff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ)
    (p : V → ℝ) (hp_nonneg : ∀ v, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hindep : ∀ u v : V, 0 < p u → 0 < p v → u ≠ v → ¬ A.rel u v)
    (zRow : V → V × V → ℝ) (hz : ∀ i e, 0 ≤ zRow i e ∧ zRow i e ≤ 1) :
    (∀ e : V × V, 0 ≤ combinedRowZ p zRow e ∧ combinedRowZ p zRow e ≤ 1) ∧
    (∀ i : V, 0 < p i →
      c3Payoff A w (combinedRowZ p zRow) i = singleRowPayoff A w (zRow i) i) ∧
    ((∀ i : V, 0 < singleRowPayoff A w (zRow i) i) →
      0 < ∑ i : V, p i * c3Payoff A w (combinedRowZ p zRow) i) := by
  classical
  have hz_mem : ∀ e : V × V, 0 ≤ combinedRowZ p zRow e ∧ combinedRowZ p zRow e ≤ 1 := by
    intro e
    simp only [combinedRowZ]
    split_ifs
    · exact hz e.1 e
    · exact ⟨le_rfl, by norm_num⟩
  have hdecouple :
      ∀ i : V, 0 < p i →
        c3Payoff A w (combinedRowZ p zRow) i = singleRowPayoff A w (zRow i) i := by
    intro i hpi
    simp only [c3Payoff, singleRowPayoff]
    have hS :
        ∑ j ∈ S A i, w j * combinedRowZ p zRow (i, j) = ∑ j ∈ S A i, w j * zRow i (i, j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [combinedRowZ, hpi]
    have hT :
        ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h (combinedRowZ p zRow) else 0) =
          ∑ k ∈ T A i, w k * (if h : (Gamma1 A i k).Nonempty then
            (Gamma1 A i k).sup' h (zRow i) else 0) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      congr 1
      have hne1 : (Gamma1 A i k).Nonempty := gamma1_nonempty_of_mem_T A hk
      have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A hk
      rw [dite_eq_left hne, dite_eq_left hne1]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ (fun e he => ?_)
        rcases Finset.mem_union.mp he with he1 | he2
        · have he1_fst : e.1 = i := by
            simp only [Gamma1, Finset.mem_image, Finset.mem_filter] at he1
            obtain ⟨j, _, rfl⟩ := he1
            rfl
          have hval : combinedRowZ p zRow e = zRow i e := by
            simp [combinedRowZ, he1_fst, hpi]
          rw [hval]
          exact Finset.le_sup' (zRow i) he1
        · simp only [Finset.mem_image, Finset.mem_filter] at he2
          obtain ⟨j, ⟨hjN, _⟩, rfl⟩ := he2
          obtain ⟨hji, hij⟩ := mem_N_iff.mp hjN
          have hnpj : ¬ 0 < p j := fun hpj => hindep i j hpi hpj hji.symm hij
          have hval : combinedRowZ p zRow (j, k) = 0 := by simp [combinedRowZ, hnpj]
          rw [hval]
          obtain ⟨e₀, he₀⟩ := hne1
          exact le_trans (hz i e₀).1 (Finset.le_sup' (zRow i) he₀)
      · refine Finset.sup'_le hne1 _ (fun e he1 => ?_)
        have he1_fst : e.1 = i := by
          simp only [Gamma1, Finset.mem_image, Finset.mem_filter] at he1
          obtain ⟨j, _, rfl⟩ := he1
          rfl
        have hval : combinedRowZ p zRow e = zRow i e := by
          simp [combinedRowZ, he1_fst, hpi]
        rw [← hval]
        exact Finset.le_sup' (combinedRowZ p zRow) (Finset.mem_union_left _ he1)
    rw [hS, hT]
  refine ⟨hz_mem, hdecouple, fun hpos => ?_⟩
  have hex : ∃ i₀ : V, 0 < p i₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ v : V, p v = 0 :=
      Finset.sum_eq_zero (fun v _ => le_antisymm (hno v) (hp_nonneg v))
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hpi : 0 < p i
    · rw [hdecouple i hpi]
      exact mul_nonneg hpi.le (hpos i).le
    · have hp0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp_nonneg i)
      simp [hp0]
  · rw [hdecouple i₀ hi₀]
    exact mul_pos hi₀ (hpos i₀)

/-! ### Computable Decidable Bridges for Exact Finite Witnesses -/

/-- Decidable strict distance-1 out-neighborhood `N_i`. -/
def NDec {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ A.rel i j)

/-- Decidable strict distance-2 shell `S_i`. -/
def SDec {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ NDec A i, A.rel u j)

/-- Decidable strict distance-3 shell `T_i`. -/
def TDec {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) : Finset V :=
  Finset.univ.filter
    (fun k => k ≠ i ∧ k ∉ NDec A i ∧ k ∉ SDec A i ∧ ∃ j ∈ SDec A i, A.rel j k)

private lemma NDec_eq_N {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) :
    NDec A i = N A i := by
  ext j
  simp [NDec, N]

private lemma SDec_eq_S {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) :
    SDec A i = S A i := by
  ext j
  simp [SDec, S, NDec_eq_N]

private lemma TDec_eq_T {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel] (i : V) :
    TDec A i = T A i := by
  ext k
  simp [TDec, T, NDec_eq_N, SDec_eq_S]

/-- Computable integer Type-1 margin `w(N_i) - w(S_i \ U_i) - w(T_i ∩ U_i A)` for binary `U_i`. -/
def singleRowMarginInt {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel]
    (wNat : V → ℕ) (U : V → Finset V) (i : V) : ℤ :=
  (∑ j ∈ NDec A i, (wNat j : ℤ)) -
  (∑ j ∈ SDec A i \ U i, (wNat j : ℤ)) -
  (∑ k ∈ (TDec A i).filter (fun k => ∃ j ∈ U i, A.rel j k), (wNat k : ℤ))

/-- Binary row choice supported on `{i} × U_i`. -/
def binaryRowZ {V : Type*} [DecidableEq V] (i : V) (Ui : Finset V) (e : V × V) : ℝ :=
  if e.1 = i ∧ e.2 ∈ Ui then 1 else 0

private lemma binaryRowZ_mem_Icc {V : Type*} [DecidableEq V] (i : V) (Ui : Finset V) (e : V × V) :
    0 ≤ binaryRowZ i Ui e ∧ binaryRowZ i Ui e ≤ 1 := by
  simp only [binaryRowZ]
  split_ifs <;> norm_num

private lemma singleRowPayoff_binaryRowZ_eq_int {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) [DecidableRel A.rel]
    (wNat : V → ℕ) (U : V → Finset V) (i : V) (hU : U i ⊆ SDec A i) :
    singleRowPayoff A (fun j => (wNat j : ℝ)) (binaryRowZ i (U i)) i =
      (singleRowMarginInt A wNat U i : ℝ) := by
  classical
  have hUS : U i ⊆ S A i := by rwa [← SDec_eq_S A i]
  have hS_part :
      -(∑ j ∈ S A i, (wNat j : ℝ)) +
          (∑ j ∈ S A i, (wNat j : ℝ) * binaryRowZ i (U i) (i, j)) =
        -(∑ j ∈ S A i \ U i, (wNat j : ℝ)) := by
    have hmul :
        ∑ j ∈ S A i, (wNat j : ℝ) * binaryRowZ i (U i) (i, j) =
          ∑ j ∈ U i, (wNat j : ℝ) := by
      calc
        ∑ j ∈ S A i, (wNat j : ℝ) * binaryRowZ i (U i) (i, j)
            = ∑ j ∈ S A i, if j ∈ U i then (wNat j : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j ∈ U i <;> simp [binaryRowZ, hj]
        _ = ∑ j ∈ (S A i).filter (· ∈ U i), (wNat j : ℝ) := by rw [Finset.sum_filter]
        _ = ∑ j ∈ U i, (wNat j : ℝ) := by
          congr 1
          ext j
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => hUS h
    rw [hmul, ← Finset.sum_sdiff hUS]
    ring
  have hT_part :
      ∑ k ∈ T A i, (wNat k : ℝ) *
          (if h : (Gamma1 A i k).Nonempty then
            (Gamma1 A i k).sup' h (binaryRowZ i (U i)) else 0) =
        ∑ k ∈ (T A i).filter (fun k => ∃ j ∈ U i, A.rel j k), (wNat k : ℝ) := by
    calc
      ∑ k ∈ T A i, (wNat k : ℝ) *
          (if h : (Gamma1 A i k).Nonempty then
            (Gamma1 A i k).sup' h (binaryRowZ i (U i)) else 0)
          = ∑ k ∈ T A i, if ∃ j ∈ U i, A.rel j k then (wNat k : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hne1 : (Gamma1 A i k).Nonempty := gamma1_nonempty_of_mem_T A hk
        rw [dite_eq_left hne1]
        by_cases hex : ∃ j ∈ U i, A.rel j k
        · rw [ite_eq_left hex]
          obtain ⟨j, hjU, hjk⟩ := hex
          have he : (i, j) ∈ Gamma1 A i k := by
            simp only [Gamma1, Finset.mem_image, Finset.mem_filter]
            exact ⟨j, ⟨hUS hjU, hjk⟩, rfl⟩
          have hsup1 : (Gamma1 A i k).sup' hne1 (binaryRowZ i (U i)) = 1 := by
            refine le_antisymm ?_ ?_
            · exact Finset.sup'_le hne1 _ (fun e _ => (binaryRowZ_mem_Icc i (U i) e).2)
            · have hval : binaryRowZ i (U i) (i, j) = 1 := by simp [binaryRowZ, hjU]
              rw [← hval]
              exact Finset.le_sup' (binaryRowZ i (U i)) he
          rw [hsup1, mul_one]
        · rw [ite_eq_right hex]
          have hsup0 : (Gamma1 A i k).sup' hne1 (binaryRowZ i (U i)) = 0 := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le hne1 _ (fun e he => ?_)
              simp only [Gamma1, Finset.mem_image, Finset.mem_filter] at he
              obtain ⟨j, ⟨_, hjk⟩, rfl⟩ := he
              have hjU : j ∉ U i := fun h => hex ⟨j, h, hjk⟩
              simp [binaryRowZ, hjU]
            · obtain ⟨e, he⟩ := hne1
              exact le_trans (binaryRowZ_mem_Icc i (U i) e).1
                (Finset.le_sup' (binaryRowZ i (U i)) he)
          rw [hsup0, mul_zero]
      _ = ∑ k ∈ (T A i).filter (fun k => ∃ j ∈ U i, A.rel j k), (wNat k : ℝ) := by
        rw [Finset.sum_filter]
  simp only [singleRowPayoff, singleRowMarginInt, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
    NDec_eq_N, SDec_eq_S, TDec_eq_T]
  rw [hT_part]
  linarith [hS_part]

/-! ### Exact Certified `N_3 = Circ(11; 1, 2, 4)` Type-1-Only Failure -/

/-- Reflexive relation of the circulant digraph `N_3 = Circ(11; 1, 2, 4)` on `Fin 11`. -/
def n3Rel (i j : Fin 11) : Prop :=
  let d := (j.val + 11 - i.val) % 11
  d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4

instance : DecidableRel n3Rel := fun i j => by
  unfold n3Rel
  infer_instance

private lemma n3Rel_refl (v : Fin 11) : n3Rel v v := by
  unfold n3Rel
  left
  omega

private lemma n3Rel_c3Free (u v w : Fin 11)
    (huv : n3Rel u v) (hvw : n3Rel v w) (hwu : n3Rel w u) : u = v ∧ v = w := by
  unfold n3Rel at huv hvw hwu
  have h1 : (v.val + 11 - u.val) % 11 = 0 ∧ (w.val + 11 - v.val) % 11 = 0 := by omega
  constructor <;> apply Fin.ext <;> omega

/-- `N_3 = Circ(11; 1, 2, 4)` bundled as a reflexive `C_3`-free digraph on `Fin 11`. -/
def n3Graph : ReflexiveC3Free (Fin 11) :=
  ⟨n3Rel, n3Rel_refl, n3Rel_c3Free⟩

instance : DecidableRel n3Graph.rel := by
  change DecidableRel n3Rel
  infer_instance

/-- Exact integer weights on `N_3` refuting Type-1-only / independent-support certification. -/
def n3WeightNat : Fin 11 → ℕ :=
  ![46, 50, 42, 1, 191, 106, 1, 403, 1, 78, 85]

/-- Real-valued version of `n3WeightNat`. -/
def n3Weight (i : Fin 11) : ℝ :=
  (n3WeightNat i : ℝ)

/-- Explicit optimal binary subsets `U_i ⊆ S_i` for each vertex `i : Fin 11` of `N_3`. -/
def n3U : Fin 11 → Finset (Fin 11)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {4, 7}
  | ⟨2, _⟩ => {5, 7, 8, 10}
  | ⟨3, _⟩ => ∅
  | ⟨4, _⟩ => {1, 7, 9, 10}
  | ⟨5, _⟩ => {8, 10}
  | ⟨6, _⟩ => {9}
  | ⟨7, _⟩ => {1, 2, 4, 10}
  | ⟨8, _⟩ => ∅
  | ⟨9, _⟩ => {1, 4}
  | ⟨10, _⟩ => {2, 4, 5, 7}

/-- Per-row binary edge choice `z_row i` associated with `n3U i`. -/
def n3RowZ (i : Fin 11) : Fin 11 × Fin 11 → ℝ :=
  binaryRowZ i (n3U i)

private lemma n3U_subset_SDec : ∀ i : Fin 11, n3U i ⊆ SDec n3Graph i := by
  decide

private lemma n3_marginInt_ge_17 :
    ∀ i : Fin 11, (17 : ℤ) ≤ singleRowMarginInt n3Graph n3WeightNat n3U i := by
  decide

/-- Every vertex `i : Fin 11` of `(N_3, n3Weight)` has Type-1 single-row margin `≥ 17 > 0`. -/
theorem n3_singleRow_margins (i : Fin 11) :
    (17 : ℝ) ≤ singleRowPayoff n3Graph n3Weight (n3RowZ i) i := by
  have heq : singleRowPayoff n3Graph n3Weight (n3RowZ i) i =
      (singleRowMarginInt n3Graph n3WeightNat n3U i : ℝ) :=
    singleRowPayoff_binaryRowZ_eq_int n3Graph n3WeightNat n3U i (n3U_subset_SDec i)
  rw [heq]
  exact_mod_cast n3_marginInt_ge_17 i

/-- **Exact Certified `N_3` Type-1-Only Separation (`n3_type1_only_fails`):**
On `(N_3, n3Weight)`, every valid dual separator `p ∈ Δ(Fin 11)` certifying Statement `(M)` must
contain a directed arc `u → v` of `N_3` in its support. -/
theorem n3_type1_only_fails
    (p : Fin 11 → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 11, p i = 1)
    (hcert : ∀ z : Fin 11 × Fin 11 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
      ∑ i : Fin 11, p i * c3Payoff n3Graph n3Weight z i ≤ 0) :
    ∃ u v : Fin 11, 0 < p u ∧ 0 < p v ∧ u ≠ v ∧ n3Graph.rel u v := by
  by_contra hno
  push Not at hno
  have hindep : ∀ u v : Fin 11, 0 < p u → 0 < p v → u ≠ v → ¬ n3Graph.rel u v := hno
  have hdec := indep_supp_decouples_payoff n3Graph n3Weight p hp_nonneg hp_sum hindep n3RowZ
    (fun i e => binaryRowZ_mem_Icc i (n3U i) e)
  have hpos : ∀ i : Fin 11, 0 < singleRowPayoff n3Graph n3Weight (n3RowZ i) i := fun i =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 17) (n3_singleRow_margins i)
  have hgt : 0 < ∑ i : Fin 11, p i * c3Payoff n3Graph n3Weight (combinedRowZ p n3RowZ) i :=
    hdec.2.2 hpos
  have hle := hcert (combinedRowZ p n3RowZ) hdec.1
  linarith

/-- Immediate corollary: no Dirac delta `p = e_i` certifies Statement `(M)` on `(N_3, n3Weight)`. -/
theorem n3_no_dirac_dual (i₀ : Fin 11) :
    ¬ ∀ z : Fin 11 × Fin 11 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
      ∑ i : Fin 11, Pi.single (M := fun _ : Fin 11 => ℝ) i₀ (1 : ℝ) i *
        c3Payoff n3Graph n3Weight z i ≤ 0 := by
  intro hcert
  let p : Fin 11 → ℝ := Pi.single i₀ (1 : ℝ)
  have hp_nonneg : ∀ i : Fin 11, 0 ≤ p i := by
    intro i
    by_cases h : i = i₀
    · subst h; simp [p]
    · simp [p, Pi.single_eq_of_ne h]
  have hp_sum : ∑ i : Fin 11, p i = 1 := by
    simp [p]
  obtain ⟨u, v, hu, hv, huv, _⟩ := n3_type1_only_fails p hp_nonneg hp_sum hcert
  have hui : u = i₀ := by
    by_contra h
    simp [p, Pi.single_eq_of_ne h] at hu
  have hvi : v = i₀ := by
    by_contra h
    simp [p, Pi.single_eq_of_ne h] at hv
  exact huv (hui.trans hvi.symm)

/-! ### Exact Certified `G_9` (`Fin 9`) No-Universal-`p*` Separation -/

/-- Adjacency list of the reflexive 9-vertex digraph `G_9` (including diagonal). -/
def g9Out : Fin 9 → List (Fin 9)
  | ⟨0, _⟩ => [0, 1, 3, 6, 7, 8]
  | ⟨1, _⟩ => [1, 5]
  | ⟨2, _⟩ => [1, 2, 4]
  | ⟨3, _⟩ => [1, 2, 3]
  | ⟨4, _⟩ => [0, 4]
  | ⟨5, _⟩ => [4, 5, 8]
  | ⟨6, _⟩ => [1, 2, 3, 5, 6, 7, 8]
  | ⟨7, _⟩ => [1, 2, 3, 5, 7, 8]
  | ⟨8, _⟩ => [2, 3, 8]

/-- Boolean adjacency matrix of reflexive `G_9`. -/
def g9Adj (i j : Fin 9) : Bool :=
  (g9Out i).contains j

/-- Reflexive binary relation of `G_9` on `Fin 9`. -/
def g9Rel (i j : Fin 9) : Prop :=
  g9Adj i j = true

instance : DecidableRel g9Rel := fun i j => by
  unfold g9Rel
  infer_instance

private lemma g9Rel_refl : ∀ v : Fin 9, g9Rel v v := by
  decide

private lemma g9Rel_c3Free :
    ∀ u v w : Fin 9, g9Rel u v → g9Rel v w → g9Rel w u → u = v ∧ v = w := by
  decide

/-- `G_9` bundled as a reflexive `C_3`-free digraph on `Fin 9`. -/
def g9Graph : ReflexiveC3Free (Fin 9) :=
  ⟨g9Rel, g9Rel_refl, g9Rel_c3Free⟩

instance : DecidableRel g9Graph.rel := by
  change DecidableRel g9Rel
  infer_instance

/-- First integer weight witness `w₁` on `G_9` (tested at `z ≡ 0`). -/
def g9W1Nat : Fin 9 → ℕ :=
  ![1, 0, 1, 0, 0, 1, 0, 0, 0]

/-- Second integer weight witness `w₂` on `G_9` (tested at `z ≡ 1`). -/
def g9W2Nat : Fin 9 → ℕ :=
  ![0, 4, 0, 0, 4, 0, 0, 0, 3]

/-- Real-valued version of `g9W1Nat`. -/
def g9W1 (i : Fin 9) : ℝ :=
  (g9W1Nat i : ℝ)

/-- Real-valued version of `g9W2Nat`. -/
def g9W2 (i : Fin 9) : ℝ :=
  (g9W2Nat i : ℝ)

private lemma c3Payoff_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) (i : V) :
    c3Payoff A w (fun _ => (0 : ℝ)) i = (∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j := by
  have hT0 :
      ∑ k ∈ T A i,
        w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (0 : ℝ)) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A hk
    rw [dite_eq_left hne, Finset.sup'_const, mul_zero]
  simp only [c3Payoff, mul_zero, Finset.sum_const_zero, add_zero, hT0, sub_zero]

private lemma c3Payoff_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflexiveC3Free V) (w : V → ℝ) (i : V) :
    c3Payoff A w (fun _ => (1 : ℝ)) i = (∑ j ∈ N A i, w j) - ∑ k ∈ T A i, w k := by
  have hT1 :
      ∑ k ∈ T A i,
        w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (1 : ℝ)) else 0) = ∑ k ∈ T A i, w k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A hk
    rw [dite_eq_left hne, Finset.sup'_const, mul_one]
  simp only [c3Payoff, mul_one, hT1]
  ring

private lemma g9_int_row_sum_ge_one :
    ∀ i : Fin 9,
      (1 : ℤ) ≤
        ((∑ j ∈ NDec g9Graph i, (g9W1Nat j : ℤ)) - (∑ j ∈ SDec g9Graph i, (g9W1Nat j : ℤ))) +
        ((∑ j ∈ NDec g9Graph i, (g9W2Nat j : ℤ)) - (∑ k ∈ TDec g9Graph i, (g9W2Nat k : ℤ))) := by
  decide

/-- Every vertex `i : Fin 9` of `G_9` satisfies
`c3Payoff g9Graph g9W1 0 i + c3Payoff g9Graph g9W2 1 i ≥ 1`. -/
theorem g9_row_sum_ge_one (i : Fin 9) :
    (1 : ℝ) ≤
      c3Payoff g9Graph g9W1 (fun _ => 0) i + c3Payoff g9Graph g9W2 (fun _ => 1) i := by
  rw [c3Payoff_zero, c3Payoff_one]
  have h := g9_int_row_sum_ge_one i
  have hR :
      (1 : ℝ) ≤
        (((∑ j ∈ NDec g9Graph i, (g9W1Nat j : ℤ)) - (∑ j ∈ SDec g9Graph i, (g9W1Nat j : ℤ))) +
        ((∑ j ∈ NDec g9Graph i, (g9W2Nat j : ℤ)) - (∑ k ∈ TDec g9Graph i, (g9W2Nat k : ℤ))) : ℤ) :=
    by exact_mod_cast h
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
    NDec_eq_N, SDec_eq_S, TDec_eq_T, g9W1, g9W2] using hR

/-- **Exact Certified `G_9` No-Universal-`p*` Separation (`g9_no_universal_p`):**
There is no weight-independent probability distribution `p ∈ Δ(Fin 9)` certifying both `z ≡ 0`
and `z ≡ 1` across all nonnegative weight vectors `w : Fin 9 → ℝ`. -/
theorem g9_no_universal_p :
    ¬ ∃ p : Fin 9 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 9, p i = 1) ∧
      ∀ w : Fin 9 → ℝ, (∀ j, 0 ≤ w j) →
        (∑ i : Fin 9, p i * c3Payoff g9Graph w (fun _ => 0) i ≤ 0) ∧
        (∑ i : Fin 9, p i * c3Payoff g9Graph w (fun _ => 1) i ≤ 0) := by
  rintro ⟨p, hp_nonneg, hp_sum, huniv⟩
  have h1 := (huniv g9W1 (fun j => Nat.cast_nonneg (g9W1Nat j))).1
  have h2 := (huniv g9W2 (fun j => Nat.cast_nonneg (g9W2Nat j))).2
  have hge :
      (1 : ℝ) ≤
        (∑ i : Fin 9, p i * c3Payoff g9Graph g9W1 (fun _ => 0) i) +
        (∑ i : Fin 9, p i * c3Payoff g9Graph g9W2 (fun _ => 1) i) := by
    calc
      (1 : ℝ) = ∑ i : Fin 9, p i * 1 := by simp [hp_sum]
      _ ≤ ∑ i : Fin 9,
            p i * (c3Payoff g9Graph g9W1 (fun _ => 0) i +
              c3Payoff g9Graph g9W2 (fun _ => 1) i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (g9_row_sum_ge_one i) (hp_nonneg i))
      _ = (∑ i : Fin 9, p i * c3Payoff g9Graph g9W1 (fun _ => 0) i) +
          (∑ i : Fin 9, p i * c3Payoff g9Graph g9W2 (fun _ => 1) i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

end SupportCouplingAndSeparations

end AdaptiveBNoGoAndUncrossing

/-! ## Axiom Verification -/

section AxiomChecks

/--
info: 'AdaptiveBNoGoAndUncrossing.c4Payoff_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.c4Payoff_half

/--
info: 'AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4

/--
info: 'AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4_half

/--
info: 'AdaptiveBNoGoAndUncrossing.isCompat_inter' does not depend on any axioms
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.isCompat_inter

/--
info: 'AdaptiveBNoGoAndUncrossing.isCompat_union' does not depend on any axioms
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.isCompat_union

/--
info: 'AdaptiveBNoGoAndUncrossing.cfzRow_submodular_uncrossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.cfzRow_submodular_uncrossing

/--
info: 'AdaptiveBNoGoAndUncrossing.univCFZRow_eq_cfzRow_of_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.univCFZRow_eq_cfzRow_of_compat

/--
info: 'AdaptiveBNoGoAndUncrossing.sum_cfzRow_le_univCFZRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.sum_cfzRow_le_univCFZRow

/--
info: 'AdaptiveBNoGoAndUncrossing.univCFZRow_restrictZ_eq_c3Payoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.univCFZRow_restrictZ_eq_c3Payoff

/--
info: 'AdaptiveBNoGoAndUncrossing.universalCoupledCFZ_implies_statementM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.universalCoupledCFZ_implies_statementM

/--
info: 'AdaptiveBNoGoAndUncrossing.blowupRel_refl' does not depend on any axioms
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.blowupRel_refl

/--
info: 'AdaptiveBNoGoAndUncrossing.blowupRel_c3Free' does not depend on any axioms
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.blowupRel_c3Free

/--
info: 'AdaptiveBNoGoAndUncrossing.univCFZRow_blowup_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.univCFZRow_blowup_eq

/--
info: 'AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_ratWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_ratWeighted

/--
info: 'AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_realWeighted

/--
info: 'AdaptiveBNoGoAndUncrossing.unweighted_c3Free_universalCoupledCFZ_implies_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.unweighted_c3Free_universalCoupledCFZ_implies_realWeighted

/--
info: 'AdaptiveBNoGoAndUncrossing.indep_supp_decouples_payoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.indep_supp_decouples_payoff

/--
info: 'AdaptiveBNoGoAndUncrossing.n3_singleRow_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.n3_singleRow_margins

/--
info: 'AdaptiveBNoGoAndUncrossing.n3_type1_only_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.n3_type1_only_fails

/--
info: 'AdaptiveBNoGoAndUncrossing.n3_no_dirac_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.n3_no_dirac_dual

/--
info: 'AdaptiveBNoGoAndUncrossing.g9_row_sum_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.g9_row_sum_ge_one

/--
info: 'AdaptiveBNoGoAndUncrossing.g9_no_universal_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBNoGoAndUncrossing.g9_no_universal_p

end AxiomChecks
