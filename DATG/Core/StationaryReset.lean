/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.StationaryQuadratic
import DATG.Core.InhomogeneousSchur
import DATG.Core.SchurMonotonicity
import DATG.Core.SpectralPerron
import Mathlib.Tactic

/-!
# DATG.Core.StationaryReset — Arbitrary-Cut Entrance Covariance, Geometric-Reset Variance Damping, & All-`q` Irregular-Fiber Substitution Concentration

Sovereign `DATG.Core` matrix and Markov-chain operator engine extending
`DATG.Core.StationaryQuadratic` and `DATG.Core.InhomogeneousSchur`:

1. **Exact `U_1, U_2` Sign-to-Load-Floor Identities, Arbitrary-Cut Entrance Covariance, &
   Kac–Poisson `1 - C` Reward Leveling:**
   - `stationary_u1_eq_sigma_sub_one_sub_arc_kl` and `u1_nonneg_implies_sigma_ge_one`:
     exact arc-divergence decomposition `U_1 = σ - 1 - ∑_{i → j} m_i x_j (h_j / h_i - 1 - log(h_j / h_i))`,
     forcing `U_1 ≥ 0 → 1 ≤ σ` unconditionally.
   - `stationary_u2_eq_C_mul_sigma_sub_one_sub_arc_sq` and `u2_nonneg_implies_sigma_ge_one`:
     exact quadratic decomposition `U_2 = C (σ - 1) - ∑_{i → j} x_i x_j (h_i - h_j)^2`,
     forcing `U_2 ≥ 0 → 1 ≤ σ` unconditionally.
   - `arbitrary_cut_entrance_covariance_eq`: for any `q > 0` and nonempty proper cut `F`,
     `X * (μ M_{FF} μᵀ) = 1 - τ + ‖μ - p‖_p^2 - τ ⟨r - p, μ - p⟩_p`.
   - `kac_poisson_one_sub_C_reward`: exact Schur-reward Poisson equation
     `b + (I - T) φ = ((1 - C) / m(S)) • 1` with unique pinned solution `φ s₀ = 0`.
2. **Exact Geometric-Reset Variance Identity, Damping Bound, & 8-Vertex Refutation of Squared Damping:**
   - `one_sub_smul_stochastic_isInvNonneg` and `existsUnique_geometric_reset_law`:
     invertibility and entrywise inverse-nonnegativity of `I - α • A` for row-stochastic `A`
     and `0 ≤ α < 1`, yielding a unique reset probability `μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)`.
   - `geometric_reset_variance_identity`:
     `α * χ²(ψ ‖ p) - χ²(μ ‖ p) = α * (1 - α) * (‖w‖_p^2 - α * ‖Aᵀ *ᵥ w‖_p^2)`.
   - `zeroSum_stochastic_pNormSq_le` and `geometric_reset_variance_damping_bound`:
     when `A_{ij} ≤ K * p_j` and `α * k^2 ≤ 1` (`k = √(K / 2)`),
     `α * ((1 - α) * (1 - α * k^2) / (1 + α * k)^2) * χ²(ψ ‖ p) ≤ α * χ²(ψ ‖ p) - χ²(μ ‖ p)`.
   - `squared_reset_damping_refuted_eight`: explicit 8-vertex composition refuting naive
     `α^2 * χ²(ψ ‖ p) ≥ χ²(μ ‖ p)`.
3. **All-`q ≥ 3` Irregular-Fiber Substitution Stationary Concentration:**
   - `fiber_reset_damping_slack`: exact per-fiber identity `λ' = λ + χ²(μ ‖ p) / X` and
     quantitative reset slack `b^2 * (1 - λ') ≥ (4 / 15) * (1 - λ)` (strict when `λ < 1`).
   - `twoCoeff_qStep_stationary_concentration`: two-coefficient `(λ, λ')` base walk concentration
     using a pure algebraic chord inequality for `d_j^2 ≤ d_i^2 / 4 + t`.
   - `irregular_fiber_stationary_concentration`: for every `q ≥ 3`, strongly connected `QFree(q)`
     base `B` (`|B| ≥ 2`), and arbitrary nonempty `QFree(q)` fibers `F_i` (no regularity or density
     threshold) admitting a stationary probability `ψ_i` with `ψ_i M_{F_i} ψ_iᵀ ≤ 1`,
     `(q + 1) * ∑ i, z_i^2 * λ'_i ≤ 1`, with equality iff `B ≃ C_{q+1}` and every `σ_i = 1`.
-/

namespace DATG.Core.StationaryReset

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.SpectralPerron
open DATG.Core.StationaryQuadratic
open DATG.Core.InhomogeneousSchur

/-! ## Section 0: Weighted Inner Product, `p`-Norm, & Chi-Square Primitives -/

section WeightedInnerProduct

variable {ι : Type*} [Fintype ι]

/-- `p`-weighted inner product `⟨u, v⟩_p = ∑ i, u i * v i / p i`. -/
noncomputable def pInner (p u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i / p i

/-- Squared `p`-norm `‖u‖_p^2 = ∑ i, (u i)^2 / p i`. -/
noncomputable def pNormSq (p u : ι → ℝ) : ℝ :=
  ∑ i : ι, (u i) ^ 2 / p i

/-- Chi-square divergence `χ²(v ‖ p) = ‖v - p‖_p^2 = ∑ i, (v i - p i)^2 / p i`. -/
noncomputable def chiSq (v p : ι → ℝ) : ℝ :=
  pNormSq p (v - p)

lemma pInner_self (p u : ι → ℝ) : pInner p u u = pNormSq p u := by
  unfold pInner pNormSq
  refine Finset.sum_congr rfl fun i _ => by ring

lemma pInner_symm (p u v : ι → ℝ) : pInner p u v = pInner p v u := by
  unfold pInner
  refine Finset.sum_congr rfl fun i _ => by ring

lemma pNormSq_nonneg {p : ι → ℝ} (hp : ∀ i, 0 < p i) (u : ι → ℝ) :
    0 ≤ pNormSq p u :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg (u i)) (le_of_lt (hp i))

lemma chiSq_nonneg {p : ι → ℝ} (hp : ∀ i, 0 < p i) (v : ι → ℝ) :
    0 ≤ chiSq v p :=
  pNormSq_nonneg hp (v - p)

lemma pNormSq_eq_zero_iff {p : ι → ℝ} (hp : ∀ i, 0 < p i) (u : ι → ℝ) :
    pNormSq p u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      div_nonneg (sq_nonneg (u j)) (le_of_lt (hp j)))).1 h0 i (Finset.mem_univ i)
    have hsq : (u i) ^ 2 = 0 := (div_eq_zero_iff.1 hi).resolve_right (ne_of_gt (hp i))
    exact sq_eq_zero_iff.1 hsq
  · rintro rfl
    simp [pNormSq]

lemma chiSq_eq_zero_iff {p : ι → ℝ} (hp : ∀ i, 0 < p i) (v : ι → ℝ) :
    chiSq v p = 0 ↔ v = p := by
  rw [chiSq, pNormSq_eq_zero_iff hp, sub_eq_zero]

lemma pNormSq_smul (p : ι → ℝ) (c : ℝ) (u : ι → ℝ) :
    pNormSq p (c • u) = c ^ 2 * pNormSq p u := by
  unfold pNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma chiSq_eq_sum_sq_div_sub_one {p v : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : ι, p i = 1) (hv_sum : ∑ i : ι, v i = 1) :
    chiSq v p = (∑ i : ι, (v i) ^ 2 / p i) - 1 := by
  unfold chiSq pNormSq
  have hrew : ∀ i : ι, ((v - p) i) ^ 2 / p i = (v i) ^ 2 / p i - 2 * v i + p i := fun i => by
    have hpi : p i ≠ 0 := ne_of_gt (hp i)
    simp only [Pi.sub_apply]
    field_simp [hpi]
    ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hp_sum]
  ring

/-- Cauchy–Schwarz for the `p`-weighted inner product: `(⟨u, v⟩_p)^2 ≤ ‖u‖_p^2 * ‖v‖_p^2`. -/
lemma pInner_sq_le_mul {p : ι → ℝ} (hp : ∀ i, 0 < p i) (u v : ι → ℝ) :
    (pInner p u v) ^ 2 ≤ pNormSq p u * pNormSq p v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => u i / Real.sqrt (p i)) (fun i => v i / Real.sqrt (p i))
  have hlhs : ∑ i : ι, (u i / Real.sqrt (p i)) * (v i / Real.sqrt (p i)) = pInner p u v := by
    unfold pInner
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (hp i))]
  have hrhs1 : ∑ i : ι, (u i / Real.sqrt (p i)) ^ 2 = pNormSq p u := by
    unfold pNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (le_of_lt (hp i))]
  have hrhs2 : ∑ i : ι, (v i / Real.sqrt (p i)) ^ 2 = pNormSq p v := by
    unfold pNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (le_of_lt (hp i))]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- Triangle inequality for the `p`-norm: `√(‖u - v‖_p^2) ≤ √(‖u‖_p^2) + √(‖v‖_p^2)`. -/
lemma sqrt_pNormSq_sub_le {p : ι → ℝ} (hp : ∀ i, 0 < p i) (u v : ι → ℝ) :
    Real.sqrt (pNormSq p (u - v)) ≤ Real.sqrt (pNormSq p u) + Real.sqrt (pNormSq p v) := by
  have hu : 0 ≤ pNormSq p u := pNormSq_nonneg hp u
  have hv : 0 ≤ pNormSq p v := pNormSq_nonneg hp v
  have hexp : pNormSq p (u - v) = pNormSq p u - 2 * pInner p u v + pNormSq p v := by
    unfold pNormSq pInner
    have hrew : ∀ i : ι, ((u - v) i) ^ 2 / p i =
        (u i) ^ 2 / p i - 2 * (u i * v i / p i) + (v i) ^ 2 / p i := fun i => by
      simp only [Pi.sub_apply]; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcs : |pInner p u v| ≤ Real.sqrt (pNormSq p u) * Real.sqrt (pNormSq p v) := by
    rw [← Real.sqrt_mul hu]
    exact Real.abs_le_sqrt (pInner_sq_le_mul hp u v)
  have hneg : -pInner p u v ≤ Real.sqrt (pNormSq p u) * Real.sqrt (pNormSq p v) :=
    le_trans (neg_le_abs _) hcs
  have hsq : pNormSq p (u - v) ≤ (Real.sqrt (pNormSq p u) + Real.sqrt (pNormSq p v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

end WeightedInnerProduct

/-! ## Section 1: Exact `U_1, U_2` Sign-to-Load-Floor Identities, Arbitrary-Cut Entrance Covariance, & Kac–Poisson `1 - C` Leveling -/

section SignsCutsAndKacPoisson

variable {V : Type*}

/-- **Exact `U_1` Arc-KL Decomposition (`q = 3`):**
On any strongly connected oriented finite digraph (`|V| ≥ 2`) with `(I + 3 • A) *ᵥ x = 1`, `x > 0`,
and positive stationary probability `π` of `weightBiasedMarkov D x`:
1. `powerScore D x h 1 = σ - 1 - ∑ i, m i * (t i - s i)`;
2. `∑ i, m i * (t i - s i) = ∑ i, ∑ j, if D.adj i j then m i * x j * (h j / h i - 1 - log (h j / h i)) else 0`;
3. `0 ≤ ∑ i, m i * (t i - s i)`. -/
theorem stationary_u1_eq_sigma_sub_one_sub_arc_kl [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let t := inMass D x
    let m := dualProb π s
    let h := normPotential π x s
    let σ := ∑ i : V, x i
    (powerScore D x h 1 = σ - 1 - ∑ i : V, m i * (t i - s i)) ∧
    (∑ i : V, m i * (t i - s i) =
      ∑ i : V, ∑ j : V,
        if D.adj i j then m i * x j * (h j / h i - 1 - Real.log (h j / h i)) else 0) ∧
    (0 ≤ ∑ i : V, m i * (t i - s i)) := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let r := nonMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let σ := ∑ i : V, x i
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hh_pos : ∀ i, 0 < h i := fun i => div_pos (hm_pos i) (hx i)
  have hm_eq : ∀ i, m i = x i * h i := fun i =>
    (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
  obtain ⟨hr_eq, _, _, _, _⟩ :=
    oriented_q3_exact_load_identities hcard hSC hOr hx hload hπ_pos hPπ
  have hu1 : powerScore D x h 1 = σ - 1 - ∑ i : V, m i * (t i - s i) := by
    unfold powerScore
    have hrew : ∀ i : V, x i * (h i) ^ (1 : ℝ) * (r i - s i) =
        m i * (σ - 1) - m i * (t i - s i) := fun i => by
      rw [Real.rpow_one, ← hm_eq i, hr_eq i]; ring
    change ∑ i : V, x i * (h i) ^ (1 : ℝ) * (r i - s i) = _
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum, one_mul]
  -- Arc measure `f i j = [i → j] * m i * x j` has equal marginals `m i * s i`
  let f : V → V → ℝ := fun i j => if D.adj i j then m i * x j else 0
  have hf_row : ∀ i : V, ∑ j : V, f i j = m i * s i := fun i => by
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    dsimp only [f, s, outMass, mass]
    rw [← Finset.sum_filter, ← hout, ← Finset.mul_sum]
  have hf_col : ∀ j : V, ∑ i : V, f i j = m j * s j := fun j => by
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    have hbal := dualProb_balance hπ_pos hs_pos hPπ j
    dsimp only [f]
    calc ∑ i : V, (if D.adj i j then m i * x j else 0)
        = ∑ i ∈ inNbhd D j, m i * x j := by rw [hin, Finset.sum_filter]
      _ = inMass D m j * x j := by unfold inMass mass; rw [← Finset.sum_mul]
      _ = x j * inMass D m j := mul_comm _ _
      _ = m j * s j := hbal.symm
  have hlog_zero : ∑ i : V, ∑ j : V, f i j * Real.log (h j / h i) = 0 := by
    have hsplit : ∀ i j : V, f i j * Real.log (h j / h i) =
        f i j * Real.log (h j) - f i j * Real.log (h i) := fun i j => by
      rw [Real.log_div (ne_of_gt (hh_pos j)) (ne_of_gt (hh_pos i))]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, f i j * Real.log (h j) =
        ∑ j : V, (m j * s j) * Real.log (h j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hf_col j]
    have h2 : ∑ i : V, ∑ j : V, f i j * Real.log (h i) =
        ∑ i : V, (m i * s i) * Real.log (h i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hf_row i]
    rw [h1, h2, sub_self]
  have hratio_eq : ∑ i : V, ∑ j : V, f i j * (h j / h i - 1) = ∑ i : V, m i * (t i - s i) := by
    have hterm : ∀ i j : V, f i j * (h j / h i - 1) =
        (if D.adj i j then x i * m j else 0) - f i j := fun i j => by
      dsimp only [f]
      split_ifs
      · have hhi : h i ≠ 0 := ne_of_gt (hh_pos i)
        have hxi : x i ≠ 0 := ne_of_gt (hx i)
        have hxj : x j ≠ 0 := ne_of_gt (hx j)
        have hmi : m i = x i * h i := hm_eq i
        have hmj : m j = x j * h j := hm_eq j
        rw [hmi, hmj]
        field_simp [hhi]
      · simp
    simp_rw [hterm, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, (if D.adj i j then x i * m j else 0) = ∑ j : V, m j * t j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
        ext i; simp [mem_inNbhd]
      calc ∑ i : V, (if D.adj i j then x i * m j else 0)
          = ∑ i ∈ inNbhd D j, x i * m j := by rw [hin, Finset.sum_filter]
        _ = t j * m j := by dsimp only [t, inMass, mass]; rw [← Finset.sum_mul]
        _ = m j * t j := mul_comm _ _
    have h2 : ∑ i : V, ∑ j : V, f i j = ∑ i : V, m i * s i :=
      Finset.sum_congr rfl fun i _ => hf_row i
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hkl : ∑ i : V, m i * (t i - s i) =
      ∑ i : V, ∑ j : V,
        if D.adj i j then m i * x j * (h j / h i - 1 - Real.log (h j / h i)) else 0 := by
    have hrew : ∀ i j : V,
        (if D.adj i j then m i * x j * (h j / h i - 1 - Real.log (h j / h i)) else 0) =
        f i j * (h j / h i - 1) - f i j * Real.log (h j / h i) := fun i j => by
      dsimp only [f]
      split_ifs <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, hratio_eq, hlog_zero, sub_zero]
  have hnn : 0 ≤ ∑ i : V, m i * (t i - s i) := by
    rw [hkl]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · have hr : 0 < h j / h i := div_pos (hh_pos j) (hh_pos i)
      have hlog := Real.log_le_sub_one_of_pos hr
      exact mul_nonneg (mul_nonneg (le_of_lt (hm_pos i)) (le_of_lt (hx j))) (by linarith)
    · exact le_rfl
  exact ⟨hu1, hkl, hnn⟩

/-- **Unconditional `U_1 ≥ 0 ⇒ σ ≥ 1` Theorem:**
Nonnegativity of the exponent-1 score `U_1` forces total load `σ = ∑ x_i ≥ 1`. -/
theorem u1_nonneg_implies_sigma_ge_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    (hu1 : 0 ≤ powerScore D x (normPotential π x (outMass D x)) 1) :
    1 ≤ ∑ i : V, x i := by
  obtain ⟨heq, _, hnn⟩ :=
    stationary_u1_eq_sigma_sub_one_sub_arc_kl hcard hSC hOr hx hload hπ_pos hPπ
  linarith

/-- **Exact `U_2` Arc-Square Decomposition (`q = 3`):**
On any strongly connected oriented finite digraph (`|V| ≥ 2`) with `(I + 3 • A) *ᵥ x = 1`, `x > 0`,
and positive stationary probability `π` of `weightBiasedMarkov D x`:
`powerScore D x h 2 = C * (σ - 1) - ∑_{i → j} x_i * x_j * (h_i - h_j)^2`. -/
theorem stationary_u2_eq_C_mul_sigma_sub_one_sub_arc_sq [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    let σ := ∑ i : V, x i
    let C := stationaryQuad D 3 m
    powerScore D x h 2 =
      C * (σ - 1) - ∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (h i - h j) ^ 2 else 0 := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let r := nonMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let σ := ∑ i : V, x i
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  obtain ⟨hr_eq, _, _, _, _⟩ :=
    oriented_q3_exact_load_identities hcard hSC hOr hx hload hπ_pos hPπ
  have hC : stationaryQuad D 3 m = ∑ i : V, x i * (h i) ^ 2 :=
    stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ
  have harc := exponent_two_directed_edge_identity hx hO hπ_pos hPπ
  unfold powerScore
  have hrew : ∀ i : V, x i * (h i) ^ (2 : ℝ) * (r i - s i) =
      x i * (h i) ^ (2 : ℕ) * (σ - 1) - x i * (h i) ^ (2 : ℕ) * (t i - s i) := fun i => by
    rw [Real.rpow_two, hr_eq i]; ring
  change ∑ i : V, x i * (h i) ^ (2 : ℝ) * (r i - s i) = _
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← hC, harc]

/-- **Unconditional `U_2 ≥ 0 ⇒ σ ≥ 1` Theorem:**
Nonnegativity of the exponent-2 score `U_2` forces total load `σ = ∑ x_i ≥ 1`. -/
theorem u2_nonneg_implies_sigma_ge_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    (hu2 : 0 ≤ powerScore D x (normPotential π x (outMass D x)) 2) :
    1 ≤ ∑ i : V, x i := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < outMass D x i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < dualProb π (outMass D x) i := fun i => dualProb_pos hπ_pos hs_pos i
  have hh_pos : ∀ i, 0 < normPotential π x (outMass D x) i := fun i => div_pos (hm_pos i) (hx i)
  have hC_pos : 0 < stationaryQuad D 3 (dualProb π (outMass D x)) := by
    rw [stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ]
    exact Finset.sum_pos (fun i _ => mul_pos (hx i) (sq_pos_of_pos (hh_pos i))) Finset.univ_nonempty
  have heq := stationary_u2_eq_C_mul_sigma_sub_one_sub_arc_sq hcard hSC hOr hx hload hπ_pos hPπ
  have harc_nn : 0 ≤ ∑ i : V, ∑ j : V,
      if D.adj i j then x i * x j * (normPotential π x (outMass D x) i -
        normPotential π x (outMass D x) j) ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (le_of_lt (hx i)) (le_of_lt (hx j))) (sq_nonneg _)
      · exact le_rfl
  have hmul : 0 ≤ stationaryQuad D 3 (dualProb π (outMass D x)) * ((∑ i : V, x i) - 1) := by
    linarith
  have hsub : 0 ≤ (∑ i : V, x i) - 1 := nonneg_of_mul_nonneg_right hmul hC_pos
  linarith

/-- **Exact Arbitrary-Cut Entrance Covariance Identity (all `q > 0`):**
For any strongly connected finite digraph `D` (`|V| ≥ 2`), `q > 0`, exact load `loadMatrix D q *ᵥ x = 1`
with `x > 0`, positive stationary distribution `m` of `L = secondMarkov D q x`, and ANY nonempty
proper subset `F : Finset V` (`F.Nonempty`, `Fᶜ.Nonempty`):
setting `X = ∑_{i ∈ F} x_i`, `z = ∑_{i ∈ F} m_i`, `p = x|_F / X`, `μ = m|_F / z`, `Q = L_{FF}`,
`τ = 1 - ∑_{i, j ∈ F} μ_i Q_{ij}`, and entrance law `r_j = (∑_{i ∈ Fᶜ} m_i L_{ij}) / (z τ)`:
1. `0 < τ`, `∀ j, 0 ≤ r j`, `∑ j, r j = 1`, and `μ - Qᵀ *ᵥ μ = τ • r`;
2. `X * (∑ i, ∑ j, μ i * M_{i,j} * μ j) = 1 - τ + ‖μ - p‖_p^2 - τ * ⟨r - p, μ - p⟩_p`. -/
theorem arbitrary_cut_entrance_covariance_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    (_hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℝ} (hq : 0 < q) {x m : V → ℝ}
    (hx : ∀ i, 0 < x i) (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hm_pos : ∀ i, 0 < m i) (hLm : (secondMarkov D q x)ᵀ *ᵥ m = m)
    {F : Finset V} (hFne : F.Nonempty) (hFcne : Fᶜ.Nonempty) :
    let L := secondMarkov D q x
    let X : ℝ := ∑ i ∈ F, x i
    let z : ℝ := ∑ i ∈ F, m i
    let p : {i : V // i ∈ F} → ℝ := fun i => x i.1 / X
    let μ : {i : V // i ∈ F} → ℝ := fun i => m i.1 / z
    let Q := SignedSupport.principalSub L F
    let τ : ℝ := 1 - ∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F}, μ i * Q i j
    let r : {i : V // i ∈ F} → ℝ := fun j => (∑ i ∈ Fᶜ, m i * L i j.1) / (z * τ)
    0 < τ ∧
    (∀ j, 0 ≤ r j) ∧
    (∑ j, r j = 1) ∧
    (∀ j, μ j - (Qᵀ *ᵥ μ) j = τ * r j) ∧
    X * (∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F},
        μ i * loadMatrix D q i.1 j.1 * μ j) =
      1 - τ + pNormSq p (μ - p) - τ * pInner p (r - p) (μ - p) := by
  dsimp only
  let L := secondMarkov D q x
  let X : ℝ := ∑ i ∈ F, x i
  let z : ℝ := ∑ i ∈ F, m i
  let p : {i : V // i ∈ F} → ℝ := fun i => x i.1 / X
  let μ : {i : V // i ∈ F} → ℝ := fun i => m i.1 / z
  let Q := SignedSupport.principalSub L F
  let τ : ℝ := 1 - ∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F}, μ i * Q i j
  let r : {i : V // i ∈ F} → ℝ := fun j => (∑ i ∈ Fᶜ, m i * L i j.1) / (z * τ)
  have hX_pos : 0 < X := Finset.sum_pos (fun i _ => hx i) hFne
  have hz_pos : 0 < z := Finset.sum_pos (fun i _ => hm_pos i) hFne
  have hp_pos : ∀ i, 0 < p i := fun i => div_pos (hx i.1) hX_pos
  have hp_sum : ∑ i : {i : V // i ∈ F}, p i = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach F x]
    exact div_self (ne_of_gt hX_pos)
  have hμ_sum : ∑ i : {i : V // i ∈ F}, μ i = 1 := by
    dsimp only [μ]
    rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach F m]
    exact div_self (ne_of_gt hz_pos)
  have hL_nn : IsNonneg L := (secondMarkov_stochastic hq hx hload).1
  -- Coordinatewise stationarity split on `F` vs `Fᶜ`
  have hstat_split : ∀ j : {i : V // i ∈ F},
      m j.1 - ∑ i : {i : V // i ∈ F}, m i.1 * Q i j = ∑ i ∈ Fᶜ, m i * L i j.1 := fun j => by
    have hrow := congrFun hLm j.1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hrow
    have hcomm : ∑ i : V, L i j.1 * m i = ∑ i : V, m i * L i j.1 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, ← Finset.sum_add_sum_compl F (fun i => m i * L i j.1)] at hrow
    have hFsum : ∑ i : {i : V // i ∈ F}, m i.1 * Q i j = ∑ i ∈ F, m i * L i j.1 := by
      change ∑ i : {i : V // i ∈ F}, m i.1 * L i.1 j.1 = ∑ i ∈ F, m i * L i j.1
      rw [Finset.univ_eq_attach, Finset.sum_attach F (fun i => m i * L i j.1)]
    linarith
  have hztau_eq : z * τ = ∑ j : {i : V // i ∈ F}, ∑ i ∈ Fᶜ, m i * L i j.1 := by
    have hsum_sub : ∑ j : {i : V // i ∈ F}, (m j.1 - ∑ i : {i : V // i ∈ F}, m i.1 * Q i j) =
        z * τ := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ j : {i : V // i ∈ F}, m j.1 = z := by
        rw [Finset.univ_eq_attach, Finset.sum_attach F m]
      have h2 : ∑ j : {i : V // i ∈ F}, ∑ i : {i : V // i ∈ F}, m i.1 * Q i j =
          z * ∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F}, μ i * Q i j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [μ]
        have hz0 : z ≠ 0 := ne_of_gt hz_pos
        field_simp [hz0]
      rw [h1, h2]
      dsimp only [τ]
      ring
    rw [← hsum_sub]
    exact Finset.sum_congr rfl fun j _ => hstat_split j
  -- Strong connectivity gives an arc from `Fᶜ` into `F`, proving `0 < τ`
  have htau_pos : 0 < τ := by
    have hFc_ne_univ : Fᶜ ≠ Finset.univ := by
      intro huniv
      obtain ⟨v, hv⟩ := hFne
      have hv_fc : v ∈ Fᶜ := by rw [huniv]; exact Finset.mem_univ v
      exact (Finset.mem_compl.mp hv_fc) hv
    obtain ⟨u, huFc, v, hvNotFc, huv⟩ :=
      (DirectedConnectivity.isStronglyConnected_iff_cut D).1 hSC Fᶜ hFcne hFc_ne_univ
    have hvF : v ∈ F := by simpa using hvNotFc
    have hLuv_pos : 0 < L u v := by
      dsimp only [L, secondMarkov]
      rw [Matrix.mul_diagonal, loadMatrix_apply]
      have hne : u ≠ v := fun h => (Finset.mem_compl.mp huFc) (h ▸ hvF)
      simp only [hne, ↓reduceIte, zero_add, huv, mul_one]
      exact mul_pos hq (hx v)
    have hztau_pos : 0 < z * τ := by
      have hztau_F : z * τ = ∑ j ∈ F, ∑ i ∈ Fᶜ, m i * L i j := by
        rw [hztau_eq, Finset.univ_eq_attach,
          Finset.sum_attach F (fun j => ∑ i ∈ Fᶜ, m i * L i j)]
      rw [hztau_F]
      have hinner_nn : ∀ j ∈ F, 0 ≤ ∑ i ∈ Fᶜ, m i * L i j := fun j _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hm_pos i)) (hL_nn i j)
      have hterm_pos : 0 < ∑ i ∈ Fᶜ, m i * L i v :=
        lt_of_lt_of_le (mul_pos (hm_pos u) hLuv_pos)
          (Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hm_pos i)) (hL_nn i v)) huFc)
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hinner_nn hvF)
    exact pos_of_mul_pos_right hztau_pos (le_of_lt hz_pos)
  have hr_nn : ∀ j, 0 ≤ r j := fun j =>
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hm_pos i)) (hL_nn i j.1))
      (le_of_lt (mul_pos hz_pos htau_pos))
  have hr_sum : ∑ j, r j = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div, ← hztau_eq]
    exact div_self (ne_of_gt (mul_pos hz_pos htau_pos))
  have hbalance : ∀ j, μ j - (Qᵀ *ᵥ μ) j = τ * r j := fun j => by
    have hs := hstat_split j
    have hz0 : z ≠ 0 := ne_of_gt hz_pos
    have ht0 : τ ≠ 0 := ne_of_gt htau_pos
    have hQmu : (Qᵀ *ᵥ μ) j = (∑ i : {i : V // i ∈ F}, m i.1 * Q i j) / z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, μ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hQmu]
    dsimp only [μ, r]
    field_simp [hz0, ht0]
    linarith
  -- Main identity (C1): `X * (μ M_{FF} μᵀ) = ⟨μ - τ • r, μ⟩_p = 1 - τ + ‖μ - p‖_p^2 - τ ⟨r - p, μ - p⟩_p`
  have hquad_eq : X * (∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F},
      μ i * loadMatrix D q i.1 j.1 * μ j) =
      pInner p (fun j => μ j - τ * r j) μ := by
    have hQ_eq : ∀ i j : {i : V // i ∈ F}, Q i j = X * loadMatrix D q i.1 j.1 * p j := fun i j => by
      dsimp only [Q, SignedSupport.principalSub_apply, L, secondMarkov, p]
      rw [Matrix.mul_diagonal]
      have hX0 : X ≠ 0 := ne_of_gt hX_pos
      field_simp [hX0]
    have hlhs : X * (∑ i : {i : V // i ∈ F}, ∑ j : {i : V // i ∈ F},
        μ i * loadMatrix D q i.1 j.1 * μ j) =
        ∑ j : {i : V // i ∈ F}, (Qᵀ *ᵥ μ) j * μ j / p j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQ_eq i j]
      have hpj : p j ≠ 0 := ne_of_gt (hp_pos j)
      field_simp [hpj]
    rw [hlhs]
    unfold pInner
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb := hbalance j
    have hqeq : (Qᵀ *ᵥ μ) j = μ j - τ * r j := by linarith
    rw [hqeq]
  have hdecomp : pInner p (fun j => μ j - τ * r j) μ =
      1 - τ + pNormSq p (μ - p) - τ * pInner p (r - p) (μ - p) := by
    have h1 : pInner p μ μ = 1 + pNormSq p (μ - p) := by
      have hchi := chiSq_eq_sum_sq_div_sub_one hp_pos hp_sum hμ_sum
      change pNormSq p (μ - p) = pNormSq p μ - 1 at hchi
      rw [pInner_self]
      linarith
    have h2 : pInner p r μ = 1 + pInner p (r - p) (μ - p) := by
      unfold pInner
      have hrew : ∀ j : {i : V // i ∈ F},
          (r - p) j * (μ - p) j / p j = r j * μ j / p j - r j - μ j + p j := fun j => by
        have hpj : p j ≠ 0 := ne_of_gt (hp_pos j)
        simp only [Pi.sub_apply]
        field_simp [hpj]
        ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hr_sum, hμ_sum, hp_sum]
      ring
    have hlin : pInner p (fun j => μ j - τ * r j) μ = pInner p μ μ - τ * pInner p r μ := by
      unfold pInner
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, h1, h2]
    ring
  exact ⟨htau_pos, hr_nn, hr_sum, hbalance, hquad_eq.trans hdecomp⟩

/-- **Exact Kac–Poisson `1 - C` Schur-Reward Leveling Theorem (all `q > 0`):**
For any strongly connected finite digraph `D` (`|V| ≥ 2`), `q > 0`, positive exact load
`loadMatrix D q *ᵥ x = 1`, stationary law `π` of `weightBiasedMarkov D x`, `L = secondMarkov D q x`,
`m = dualProb π (outMass D x)`, `h = normPotential π x (outMass D x)`, `C = stationaryQuad D q m`,
any nonempty retained set `S : Finset V`, and any pin `s₀ : {i : V // i ∈ S}`:
setting `T = schurTraceChain L S` and `b = schurReward L S (fun i => 1 - h i)`:
1. `T` is nonnegative, row-stochastic (`T *ᵥ 1 = 1`), and `Tᵀ *ᵥ (blockVec m S) = blockVec m S`;
2. `dotProduct (blockVec m S) b = 1 - C`;
3. There exists a **unique** `φ : {i : V // i ∈ S} → ℝ` with `φ s₀ = 0` and
   `b + (1 - T) *ᵥ φ = fun _ => (1 - C) / ∑ i ∈ S, m i`. -/
theorem kac_poisson_one_sub_C_reward [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℝ} (hq : 0 < q) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    {S : Finset V} (hSne : S.Nonempty) (s₀ : {i : V // i ∈ S}) :
    let L := secondMarkov D q x
    let m := dualProb π (outMass D x)
    let h := normPotential π x (outMass D x)
    let C := stationaryQuad D q m
    let T := schurTraceChain L S
    let b := schurReward L S (fun i => 1 - h i)
    IsNonneg T ∧
    T *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
    Tᵀ *ᵥ blockVec m S = blockVec m S ∧
    dotProduct (blockVec m S) b = 1 - C ∧
    ∃! φ : {i : V // i ∈ S} → ℝ,
      φ s₀ = 0 ∧
      b + ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) *ᵥ φ =
        fun _ => (1 - C) / ∑ i ∈ S, m i := by
  dsimp only
  let L := secondMarkov D q x
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let C := stationaryQuad D q m
  let T := schurTraceChain L S
  let g : V → ℝ := fun i => 1 - h i
  let b := schurReward L S g
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  obtain ⟨_, hL1⟩ := secondMarkov_stochastic hq hx hload
  have hL_prim := (secondMarkov_isPrimitive hcard hSC hq hx hload).1
  have hL_irr : IsIrreducible L := by
    rcases hL_prim with ⟨hnn, k, hk, hpos⟩
    exact ⟨hnn, fun i j => ⟨k, hk, hpos i j⟩⟩
  have hLm : Lᵀ *ᵥ m = m := secondMarkov_stationary hx hO hload hπ_pos hPπ
  obtain ⟨hInvS, hTnn, hT1, _, _, _, _⟩ :=
    schurTraceChain_stochastic_and_stationary hL_irr hL1 hm_pos hLm hSne
  have hTstat : Tᵀ *ᵥ blockVec m S = blockVec m S :=
    schurTraceChain_transpose_mulVec_blockVec hLm hInvS.1
  have hdot_mg : dotProduct m g = 1 - C := by
    have hC_eq : C = ∑ i : V, x i * (h i) ^ 2 :=
      stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ
    have hmh : ∀ i : V, m i * h i = x i * (h i) ^ 2 := fun i => by
      have hm_eq : m i = x i * h i := (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
      rw [hm_eq]; ring
    simp only [dotProduct, g, mul_sub, mul_one, Finset.sum_sub_distrib, hm_sum, hmh, hC_eq]
  have hcons : dotProduct (blockVec m S) b = 1 - C := by
    rw [← schurReward_stationary_conservation g hLm hInvS.1, hdot_mg]
  obtain ⟨hInvPin, _, _, φ₀, hφ₀_pin, _, hφ₀_eq⟩ :=
    exists_kac_poisson_potential hL_irr hL1 hm_pos hLm g hSne s₀
  rw [hdot_mg] at hφ₀_eq
  refine ⟨hTnn, hT1, hTstat, hcons, φ₀, ⟨hφ₀_pin, hφ₀_eq⟩, ?_⟩
  -- Uniqueness via invertibility of the pinned block `(1 - T)_{{s₀}ᶜ, {s₀}ᶜ}`
  rintro φ ⟨hφ_pin, hφ_eq⟩
  let S' : Finset {i : V // i ∈ S} := ({s₀} : Finset {i : V // i ∈ S})ᶜ
  let d : {i : V // i ∈ S} → ℝ := fun u => φ u - φ₀ u
  have hd_pin : d s₀ = 0 := by simp [d, hφ_pin, hφ₀_pin]
  have hd_hom : ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) *ᵥ d = 0 := by
    have hdiff : ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) *ᵥ φ =
        ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) *ᵥ φ₀ := by
      ext u
      have h1 := congrFun hφ_eq u
      have h2 := congrFun hφ₀_eq u
      simp only [Pi.add_apply] at h1 h2
      linarith
    have hd_sub : d = φ - φ₀ := rfl
    rw [hd_sub, Matrix.mulVec_sub, hdiff, sub_self]
  have hd_sub_zero : SignedSupport.principalSub
      ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) S' *ᵥ blockVec d S' = 0 := by
    ext u
    have hu := congrFun hd_hom u.1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hu ⊢
    rw [← Finset.sum_add_sum_compl ({s₀} : Finset {i : V // i ∈ S}), Finset.sum_singleton,
      hd_pin, mul_zero, zero_add] at hu
    change ∑ x : {i : {v : V // v ∈ S} // i ∈ S'}, ((1 - T) u.1 x.1) * d x.1 = 0
    rw [Finset.univ_eq_attach, Finset.sum_attach S' (fun x => ((1 - T) u.1 x) * d x)]
    exact hu
  have hd_S'_zero : blockVec d S' = 0 := by
    let A' := SignedSupport.principalSub ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T) S'
    calc blockVec d S' = (1 : Matrix _ _ ℝ) *ᵥ blockVec d S' := (Matrix.one_mulVec _).symm
      _ = (A'⁻¹ * A') *ᵥ blockVec d S' := by rw [Matrix.nonsing_inv_mul _ hInvPin.1]
      _ = A'⁻¹ *ᵥ (A' *ᵥ blockVec d S') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A'⁻¹ *ᵥ 0 := by rw [hd_sub_zero]
      _ = 0 := Matrix.mulVec_zero _
  ext u
  by_cases hu : u = s₀
  · rw [hu, hφ_pin, hφ₀_pin]
  · have hu' : u ∈ S' := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hu)
    have hdu := congrFun hd_S'_zero ⟨u, hu'⟩
    simp only [blockVec_apply, Pi.zero_apply, d] at hdu
    linarith

end SignsCutsAndKacPoisson

/-! ## Section 2: Geometric-Reset Variance Identity, Damping Bound, & 8-Vertex Refutation -/

section GeometricReset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Invertibility & Inverse-Nonnegativity of `I - α • A` for Stochastic `A` (`0 ≤ α < 1`):**
Every strictly sub-stochastic resolvent `1 - α • A` is nonsingular with entrywise nonnegative
inverse. -/
theorem one_sub_smul_stochastic_isInvNonneg {A : Matrix ι ι ℝ}
    (hA_nn : IsNonneg A) (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    SchurMonotonicity.IsInvNonneg ((1 : Matrix ι ι ℝ) - α • A) := by
  let M : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α • A
  have hrow1 : ∀ i : ι, ∑ j : ι, A i j = 1 := fun i => by
    have hi := congrFun hA1 i
    simpa [Matrix.mulVec, dotProduct, mul_one] using hi
  -- Monotone positivity principle: `M *ᵥ u ≥ 0 → u ≥ 0`
  have hmono : ∀ u : ι → ℝ, (∀ i, 0 ≤ (M *ᵥ u) i) → ∀ i, 0 ≤ u i := by
    intro u hMu
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i₀, _, hi₀_min⟩ := Finset.univ.exists_min_image u hne
      have hmin_nn : 0 ≤ u i₀ := by
        by_contra hlt
        push Not at hlt
        have hrow := hMu i₀
        have hMu_eq : (M *ᵥ u) i₀ = u i₀ - α * ∑ j : ι, A i₀ j * u j := by
          dsimp only [M]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        have havg : u i₀ ≤ ∑ j : ι, A i₀ j * u j := by
          calc u i₀ = (∑ j : ι, A i₀ j) * u i₀ := by rw [hrow1 i₀, one_mul]
            _ = ∑ j : ι, A i₀ j * u i₀ := Finset.sum_mul _ _ _
            _ ≤ ∑ j : ι, A i₀ j * u j :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hi₀_min j (Finset.mem_univ j)) (hA_nn i₀ j)
        have hle : (M *ᵥ u) i₀ ≤ (1 - α) * u i₀ := by nlinarith
        nlinarith
      exact fun i => le_trans hmin_nn (hi₀_min i (Finset.mem_univ i))
    · intro i
      exact (hne ⟨i, Finset.mem_univ i⟩).elim
  -- Injectivity from `hmono` gives `IsUnit M.det`
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have hdiff : M *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : ∀ i, 0 ≤ (u - v) i := hmono (u - v) (fun i => by rw [hdiff]; simp)
    have h2 : ∀ i, 0 ≤ (v - u) i := hmono (v - u) (fun i => by
      have : M *ᵥ (v - u) = 0 := by
        rw [show v - u = -(u - v) by ext j; simp, Matrix.mulVec_neg, hdiff, neg_zero]
      rw [this]; simp)
    ext i
    have hi1 := h1 i
    have hi2 := h2 i
    simp only [Pi.sub_apply] at hi1 hi2
    linarith
  have hunit : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hinj
  refine ⟨hunit, fun i j => ?_⟩
  have hcol : M *ᵥ (fun k => M⁻¹ k j) = Pi.single j (1 : ℝ) := by
    ext k
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hunit) k) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      using hmul
  have hnn : ∀ k, 0 ≤ (M *ᵥ (fun r => M⁻¹ r j)) k := fun k => by
    rw [hcol]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  exact hmono (fun r => M⁻¹ r j) hnn i

/-- **Existence and Uniqueness of the Geometric-Reset Stationary Law:**
For any row-stochastic `A`, probability `p` (`p ≥ 0, ∑ p = 1`), and `0 ≤ α < 1`, there exists a
unique vector `μ` solving `μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)`. Moreover `μ ≥ 0`, `∑ μ = 1`, and if
`p > 0` and `α < 1` then `μ > 0`. -/
theorem existsUnique_geometric_reset_law {A : Matrix ι ι ℝ}
    (hA_nn : IsNonneg A) (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {p : ι → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! μ : ι → ℝ, μ = (1 - α) • p + α • (Aᵀ *ᵥ μ) ∧
      (∀ i, 0 ≤ μ i) ∧ (∑ i : ι, μ i = 1) := by
  let M : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α • A
  have hInv : SchurMonotonicity.IsInvNonneg M :=
    one_sub_smul_stochastic_isInvNonneg hA_nn hA1 hα0 hα1
  have hMT_unit : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hInv.1
  let μ₀ : ι → ℝ := (1 - α) • ((M⁻¹)ᵀ *ᵥ p)
  have hM_mul_inv : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hInv.1, Matrix.transpose_one]
  have hMT_μ₀ : Mᵀ *ᵥ μ₀ = (1 - α) • p := by
    dsimp only [μ₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
  have hμ₀_eq : μ₀ = (1 - α) • p + α • (Aᵀ *ᵥ μ₀) := by
    ext i
    have hi := congrFun hMT_μ₀ i
    simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith
  have hμ₀_nn : ∀ i, 0 ≤ μ₀ i := fun i => by
    dsimp only [μ₀]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ => mul_nonneg (hInv.2 j i) (hp_nn j))
  have hμ₀_sum : ∑ i : ι, μ₀ i = 1 := by
    have hsumA : ∑ i : ι, (Aᵀ *ᵥ μ₀) i = ∑ i : ι, μ₀ i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hj := congrFun hA1 j
      simp only [Matrix.mulVec, dotProduct, mul_one] at hj
      rw [hj, one_mul]
    have htot : ∑ i : ι, μ₀ i = (1 - α) * (∑ i : ι, p i) + α * (∑ i : ι, (Aᵀ *ᵥ μ₀) i) := by
      conv_lhs => rw [hμ₀_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hp_sum, mul_one, hsumA] at htot
    nlinarith
  refine ⟨μ₀, ⟨hμ₀_eq, hμ₀_nn, hμ₀_sum⟩, ?_⟩
  rintro μ ⟨hμ_eq, _, _⟩
  have hMT_μ : Mᵀ *ᵥ μ = (1 - α) • p := by
    ext i
    have hi := congrFun hμ_eq i
    simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith
  have hinv_mul : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hInv.1, Matrix.transpose_one]
  calc μ = (1 : Matrix ι ι ℝ) *ᵥ μ := (Matrix.one_mulVec μ).symm
    _ = ((M⁻¹)ᵀ * Mᵀ) *ᵥ μ := by rw [hinv_mul]
    _ = (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ μ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (M⁻¹)ᵀ *ᵥ ((1 - α) • p) := by rw [hMT_μ]
    _ = μ₀ := by rw [Matrix.mulVec_smul]

/-- **Exact Geometric-Reset Variance Identity (Eq. `(A1)`):**
Let `p > 0` be a probability, `A` row-stochastic, `Aᵀ *ᵥ ψ = ψ`, `0 < α < 1`,
`μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)`, and `w = ((1 - α • A)⁻¹)ᵀ *ᵥ (ψ - p)`. Then:
1. `ψ - p = w - α • (Aᵀ *ᵥ w)` and `μ - p = α • (w - Aᵀ *ᵥ w)`;
2. `∑ i, w i = 0` (when `∑ ψ = ∑ p = 1`);
3. `α * χ²(ψ ‖ p) - χ²(μ ‖ p) = α * (1 - α) * (‖w‖_p^2 - α * ‖Aᵀ *ᵥ w‖_p^2)`. -/
theorem geometric_reset_variance_identity {A : Matrix ι ι ℝ}
    (hA_nn : IsNonneg A) (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {p ψ μ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : ι, p i = 1)
    (hψ_sum : ∑ i : ι, ψ i = 1) (hAψ : Aᵀ *ᵥ ψ = ψ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)) :
    let w : ι → ℝ := (((1 : Matrix ι ι ℝ) - α • A)⁻¹)ᵀ *ᵥ (ψ - p)
    (ψ - p = w - α • (Aᵀ *ᵥ w)) ∧
    (μ - p = α • (w - Aᵀ *ᵥ w)) ∧
    (∑ i : ι, w i = 0) ∧
    (α * chiSq ψ p - chiSq μ p =
      α * (1 - α) * (pNormSq p w - α * pNormSq p (Aᵀ *ᵥ w))) := by
  dsimp only
  let M : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α • A
  let w : ι → ℝ := (M⁻¹)ᵀ *ᵥ (ψ - p)
  have hInv := one_sub_smul_stochastic_isInvNonneg hA_nn hA1 (le_of_lt hα0) hα1
  have hM_mul_inv : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hInv.1, Matrix.transpose_one]
  have hinv_mul_M : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hInv.1, Matrix.transpose_one]
  have hMT_w : Mᵀ *ᵥ w = ψ - p := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
  have hψp : ψ - p = w - α • (Aᵀ *ᵥ w) := by
    ext i
    have hi := congrFun hMT_w i
    simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    exact hi.symm
  have hμp : μ - p = α • (w - Aᵀ *ᵥ w) := by
    have hcomm : Mᵀ * Aᵀ = Aᵀ * Mᵀ := by
      simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
    have hLHS : Mᵀ *ᵥ (μ - p) = α • (Aᵀ *ᵥ p - p) := by
      ext i
      have hμi := congrFun hμ i
      simp only [M, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hμi ⊢
      linarith
    have hRHS : Mᵀ *ᵥ (α • (w - Aᵀ *ᵥ w)) = α • (Aᵀ *ᵥ p - p) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hMT_w, Matrix.mulVec_mulVec, hcomm,
        ← Matrix.mulVec_mulVec, hMT_w, Matrix.mulVec_sub, hAψ]
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have heq : Mᵀ *ᵥ (μ - p) = Mᵀ *ᵥ (α • (w - Aᵀ *ᵥ w)) := hLHS.trans hRHS.symm
    calc μ - p = (1 : Matrix ι ι ℝ) *ᵥ (μ - p) := (Matrix.one_mulVec _).symm
      _ = ((M⁻¹)ᵀ * Mᵀ) *ᵥ (μ - p) := by rw [hinv_mul_M]
      _ = (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ (μ - p)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ (α • (w - Aᵀ *ᵥ w))) := by rw [heq]
      _ = ((M⁻¹)ᵀ * Mᵀ) *ᵥ (α • (w - Aᵀ *ᵥ w)) := Matrix.mulVec_mulVec _ _ _
      _ = α • (w - Aᵀ *ᵥ w) := by rw [hinv_mul_M, Matrix.one_mulVec]
  have hw_sum : ∑ i : ι, w i = 0 := by
    have hsumA : ∑ i : ι, (Aᵀ *ᵥ w) i = ∑ i : ι, w i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hj := congrFun hA1 j
      simp only [Matrix.mulVec, dotProduct, mul_one] at hj
      rw [hj, one_mul]
    have h0 : ∑ i : ι, (ψ - p) i = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hψ_sum, hp_sum, sub_self]
    rw [hψp] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsumA] at h0
    nlinarith
  -- Coordinatewise polarization identity: `α(x - αy)^2 - (α(x - y))^2 = α(1 - α)(x^2 - αy^2)`
  have hid : α * chiSq ψ p - chiSq μ p =
      α * (1 - α) * (pNormSq p w - α * pNormSq p (Aᵀ *ᵥ w)) := by
    unfold chiSq
    rw [hψp, hμp]
    unfold pNormSq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpj : p j ≠ 0 := ne_of_gt (hp_pos j)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hpj]
    ring
  exact ⟨hψp, hμp, hw_sum, hid⟩

omit [DecidableEq ι] in
/-- **Zero-Sum Contraction under Upper-Dominated Stochastic Transitions:**
If `p > 0` (`∑ p = 1`), `A` is row-stochastic with `∀ i j, A i j ≤ K * p j` (`0 ≤ K`), and
`∑ i, r i = 0`, then `‖Aᵀ *ᵥ r‖_p^2 ≤ (K / 2) * ‖r‖_p^2`. -/
theorem zeroSum_stochastic_pNormSq_le {A : Matrix ι ι ℝ}
    (hA_nn : IsNonneg A) (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : ι, p i = 1)
    {K : ℝ} (hK_nn : 0 ≤ K) (hAK : ∀ i j, A i j ≤ K * p j)
    {r : ι → ℝ} (hr_sum : ∑ i : ι, r i = 0) :
    pNormSq p (Aᵀ *ᵥ r) ≤ (K / 2) * pNormSq p r := by
  let rPos : ι → ℝ := fun i => max (r i) 0
  let rNeg : ι → ℝ := fun i => max (-r i) 0
  have hr_split : ∀ i : ι, r i = rPos i - rNeg i := fun i => by
    dsimp only [rPos, rNeg]
    rcases le_total 0 (r i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hr_abs : ∀ i : ι, |r i| = rPos i + rNeg i := fun i => by
    dsimp only [rPos, rNeg]
    rcases le_total 0 (r i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hrPos_nn : ∀ i, 0 ≤ rPos i := fun i => le_max_right _ _
  have hrNeg_nn : ∀ i, 0 ≤ rNeg i := fun i => le_max_right _ _
  set t : ℝ := ∑ i : ι, rPos i
  have ht_eq_neg : ∑ i : ι, rNeg i = t := by
    have h0 : ∑ i : ι, (rPos i - rNeg i) = 0 := by
      simpa only [← hr_split] using hr_sum
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ => hrPos_nn i
  -- Cauchy–Schwarz: `(2 * t)^2 = (∑ |r_i|)^2 ≤ ‖r‖_p^2`
  have h4t2 : 4 * t ^ 2 ≤ pNormSq p r := by
    have hsum_abs : ∑ i : ι, |r i| = 2 * t := by
      simp_rw [hr_abs, Finset.sum_add_distrib, ht_eq_neg]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => |r i| / Real.sqrt (p i)) (fun i => Real.sqrt (p i))
    have h1 : ∑ i : ι, (|r i| / Real.sqrt (p i)) * Real.sqrt (p i) = 2 * t := by
      rw [← hsum_abs]
      refine Finset.sum_congr rfl fun i _ =>
        div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hp_pos i)))
    have h2 : ∑ i : ι, (|r i| / Real.sqrt (p i)) ^ 2 = pNormSq p r := by
      unfold pNormSq
      refine Finset.sum_congr rfl fun i _ => by
        rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt (hp_pos i))]
    have h3 : ∑ i : ι, (Real.sqrt (p i)) ^ 2 = 1 := by
      rw [← hp_sum]
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hp_pos i))
    rw [h1, h2, h3, mul_one] at hcs
    nlinarith
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · have hr0 : r = 0 := by
      ext i
      have hp0 : rPos i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hrPos_nn j)).1 ht0.symm i (Finset.mem_univ i)
      have hn0 : rNeg i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hrNeg_nn j)).1
          (ht_eq_neg.trans ht0.symm) i (Finset.mem_univ i)
      simp [hr_split i, hp0, hn0]
    rw [hr0, Matrix.mulVec_zero, (pNormSq_eq_zero_iff hp_pos 0).mpr rfl]
    simp
  · let u : ι → ℝ := (1 / t) • (Aᵀ *ᵥ rPos)
    let v : ι → ℝ := (1 / t) • (Aᵀ *ᵥ rNeg)
    have hAr : Aᵀ *ᵥ r = t • (u - v) := by
      have hr_eq : r = rPos - rNeg := by ext i; exact hr_split i
      rw [hr_eq, Matrix.mulVec_sub]
      ext i
      dsimp only [u, v]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have htne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [htne]
    have hbound : ∀ (q : ι → ℝ), (∀ i, 0 ≤ q i) → ∑ i : ι, q i = t →
        let y : ι → ℝ := (1 / t) • (Aᵀ *ᵥ q)
        (∀ j, 0 ≤ y j) ∧ pNormSq p y ≤ K := by
      intro q hq_nn hq_sum y
      have hy_nn : ∀ j, 0 ≤ y j := fun j => by
        dsimp only [y]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hA_nn i j) (hq_nn i))
      have hy_le : ∀ j, y j ≤ K * p j := fun j => by
        dsimp only [y]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc (1 / t) * ∑ i : ι, A i j * q i
            ≤ (1 / t) * ∑ i : ι, (K * p j) * q i :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAK i j) (hq_nn i))
                (by positivity)
          _ = (1 / t) * ((K * p j) * t) := by rw [← Finset.mul_sum, hq_sum]
          _ = K * p j := by field_simp [ne_of_gt ht_pos]
      have hy_sum : ∑ j : ι, y j = 1 := by
        dsimp only [y]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ i : ι, ∑ j : ι, A i j * q i = q i := fun i => by
          rw [← Finset.sum_mul]
          have hi := congrFun hA1 i
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi
          rw [hi, one_mul]
        simp_rw [hcol, hq_sum]
        exact one_div_mul_cancel (ne_of_gt ht_pos)
      refine ⟨hy_nn, ?_⟩
      calc pNormSq p y = ∑ j : ι, (y j) ^ 2 / p j := rfl
        _ ≤ ∑ j : ι, K * y j := Finset.sum_le_sum fun j _ => by
            rw [div_le_iff₀ (hp_pos j)]
            have h1 := hy_le j
            have h2 := hy_nn j
            nlinarith
        _ = K * ∑ j : ι, y j := (Finset.mul_sum _ _ _).symm
        _ = K := by rw [hy_sum, mul_one]
    obtain ⟨hu_nn, hu_le⟩ := hbound rPos hrPos_nn rfl
    obtain ⟨hv_nn, hv_le⟩ := hbound rNeg hrNeg_nn ht_eq_neg
    have hdiff_le : pNormSq p (u - v) ≤ pNormSq p u + pNormSq p v := by
      unfold pNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hp_pos j))
      simp only [Pi.sub_apply]
      nlinarith [hu_nn j, hv_nn j]
    rw [hAr, pNormSq_smul]
    calc t ^ 2 * pNormSq p (u - v)
        ≤ t ^ 2 * (pNormSq p u + pNormSq p v) := mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg t)
      _ ≤ t ^ 2 * (K + K) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
      _ = (K / 2) * (4 * t ^ 2) := by ring
      _ ≤ (K / 2) * pNormSq p r := mul_le_mul_of_nonneg_left h4t2 (by linarith)

/-- **Quantitative Geometric-Reset Variance Damping Bound (Eq. `(A2)`):**
Under the hypotheses of `geometric_reset_variance_identity` together with `A i j ≤ K * p j`
(`0 ≤ K`) and `α * k^2 ≤ 1` where `k = √(K / 2)`:
`α * ((1 - α) * (1 - α * k^2) / (1 + α * k)^2) * χ²(ψ ‖ p) ≤ α * χ²(ψ ‖ p) - χ²(μ ‖ p)`. -/
theorem geometric_reset_variance_damping_bound {A : Matrix ι ι ℝ}
    (hA_nn : IsNonneg A) (hA1 : A *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {p ψ μ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : ι, p i = 1)
    (hψ_sum : ∑ i : ι, ψ i = 1) (hAψ : Aᵀ *ᵥ ψ = ψ)
    {α K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hK_nn : 0 ≤ K)
    (hAK : ∀ i j, A i j ≤ K * p j)
    (hμ : μ = (1 - α) • p + α • (Aᵀ *ᵥ μ))
    (hαk2 : α * (Real.sqrt (K / 2)) ^ 2 ≤ 1) :
    let k := Real.sqrt (K / 2)
    α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * chiSq ψ p ≤
      α * chiSq ψ p - chiSq μ p := by
  dsimp only
  set k : ℝ := Real.sqrt (K / 2)
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hk_sq : k ^ 2 = K / 2 := Real.sq_sqrt (by linarith)
  obtain ⟨hψp, _, hw_sum, hid⟩ :=
    geometric_reset_variance_identity hA_nn hA1 hp_pos hp_sum hψ_sum hAψ hα0 hα1 hμ
  let w : ι → ℝ := (((1 : Matrix ι ι ℝ) - α • A)⁻¹)ᵀ *ᵥ (ψ - p)
  have hcontract : pNormSq p (Aᵀ *ᵥ w) ≤ k ^ 2 * pNormSq p w := by
    rw [hk_sq]
    exact zeroSum_stochastic_pNormSq_le hA_nn hA1 hp_pos hp_sum hK_nn hAK hw_sum
  have hw_nn : 0 ≤ pNormSq p w := pNormSq_nonneg hp_pos w
  have hAw_nn : 0 ≤ pNormSq p (Aᵀ *ᵥ w) := pNormSq_nonneg hp_pos (Aᵀ *ᵥ w)
  -- `‖ψ - p‖_p ≤ (1 + α * k) * ‖w‖_p`
  have hnorm_le : Real.sqrt (chiSq ψ p) ≤ (1 + α * k) * Real.sqrt (pNormSq p w) := by
    calc Real.sqrt (chiSq ψ p) = Real.sqrt (pNormSq p (w - α • (Aᵀ *ᵥ w))) := by
            unfold chiSq; rw [hψp]
      _ ≤ Real.sqrt (pNormSq p w) + Real.sqrt (pNormSq p (α • (Aᵀ *ᵥ w))) :=
            sqrt_pNormSq_sub_le hp_pos w (α • (Aᵀ *ᵥ w))
      _ = Real.sqrt (pNormSq p w) + α * Real.sqrt (pNormSq p (Aᵀ *ᵥ w)) := by
            rw [pNormSq_smul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq (le_of_lt hα0)]
      _ ≤ Real.sqrt (pNormSq p w) + α * (k * Real.sqrt (pNormSq p w)) := by
            gcongr
            calc Real.sqrt (pNormSq p (Aᵀ *ᵥ w))
                ≤ Real.sqrt (k ^ 2 * pNormSq p w) := Real.sqrt_le_sqrt hcontract
              _ = k * Real.sqrt (pNormSq p w) := by
                  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_nn]
      _ = (1 + α * k) * Real.sqrt (pNormSq p w) := by ring
  have hchi_le : chiSq ψ p ≤ (1 + α * k) ^ 2 * pNormSq p w := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le 2
    rw [Real.sq_sqrt (chiSq_nonneg hp_pos ψ), mul_pow, Real.sq_sqrt hw_nn] at hsq
    exact hsq
  have h1ak_pos : 0 < 1 + α * k := by positivity
  have hw_ge : chiSq ψ p / (1 + α * k) ^ 2 ≤ pNormSq p w :=
    (div_le_iff₀' (sq_pos_of_pos h1ak_pos)).2 hchi_le
  have hdiff_ge : (1 - α * k ^ 2) * pNormSq p w ≤ pNormSq p w - α * pNormSq p (Aᵀ *ᵥ w) := by
    nlinarith
  rw [hid]
  have hfac_nn : 0 ≤ α * (1 - α) := mul_nonneg (le_of_lt hα0) (by linarith)
  have h1ak2_nn : 0 ≤ 1 - α * k ^ 2 := by linarith
  calc α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * chiSq ψ p
      = α * (1 - α) * ((1 - α * k ^ 2) * (chiSq ψ p / (1 + α * k) ^ 2)) := by ring
    _ ≤ α * (1 - α) * ((1 - α * k ^ 2) * pNormSq p w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_ge h1ak2_nn) hfac_nn
    _ ≤ α * (1 - α) * (pNormSq p w - α * pNormSq p (Aᵀ *ᵥ w)) :=
        mul_le_mul_of_nonneg_left hdiff_ge hfac_nn

/-! ### Explicit 8-Vertex Refutation of Naive Squared Reset Damping -/

/-- Decidable boolean adjacency for the five-vertex obstruction fiber. -/
private def resetObstructionFiberAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) ||
  (i == 3 && (j == 0 || j == 4)) || (i == 4 && j == 1)

/-- Five-vertex irregular fiber (`{1}, {2}, {3}, {0, 4}, {1}`) witnessing failure of squared
reset damping when substituted into a directed 4-cycle. -/
def resetObstructionFiber : Digraph (Fin 5) where
  adj i j := resetObstructionFiberAdj i j = true
  loopless i := by fin_cases i <;> decide

/-- Decidable boolean adjacency for the eight-vertex obstruction composition. -/
private def resetObstructionGraphAdj (i j : Fin 8) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) ||
  (i == 3 && (j == 0 || j == 4)) || (i == 4 && j == 1) ||
  (decide (i.val < 5) && j == 5) || (i == 5 && j == 6) ||
  (i == 6 && j == 7) || (i == 7 && decide (j.val < 5))

/-- Eight-vertex composition substituting `resetObstructionFiber` at vertex `0` of a directed
4-cycle with three singleton vertices `5, 6, 7`. -/
def resetObstructionGraph : Digraph (Fin 8) where
  adj i j := resetObstructionGraphAdj i j = true
  loopless i := by fin_cases i <;> decide

/-- **Explicit 8-Vertex Refutation of Squared Reset Damping:**
On `resetObstructionGraph` (`8` vertices, strongly connected, `QFree 3`) with `5`-vertex fiber
`resetObstructionFiber` (strongly connected, `QFree 3`, internal `C_F ≤ 1`):
with `α = 644 / 2657`, exact internal load `y`, internal stationary law `ψ`, composition load `x`,
composition stationary law `m`, `p = y / ∑ y`, and conditional law `μ = m|_{Fin 5} / m(Fin 5)`:
1. `loadMatrix F 3 *ᵥ y = 1`, `Aᵀ *ᵥ ψ = ψ`, `stationaryQuad F 3 ψ ≤ 1`;
2. `loadMatrix G 3 *ᵥ x = 1`, `Lᵀ *ᵥ m = m`, `μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)`;
3. `χ²(ψ ‖ p) = 103302645 / 20173373089` and `χ²(μ ‖ p) = 18123284159404736 / 44224744809364175075`;
4. `α^2 * χ²(ψ ‖ p) < χ²(μ ‖ p) < α * χ²(ψ ‖ p)`. -/
theorem squared_reset_damping_refuted_eight :
    let F := resetObstructionFiber
    let G := resetObstructionGraph
    let y : Fin 5 → ℝ := ![20 / 161, 47 / 161, 38 / 161, 41 / 161, 20 / 161]
    let ψ : Fin 5 → ℝ :=
      ![15580 / 142033, 38540 / 142033, 35720 / 142033, 36613 / 142033, 15580 / 142033]
    let x : Fin 8 → ℝ :=
      ![80 / 2657, 188 / 2657, 152 / 2657, 164 / 2657, 80 / 2657,
        671 / 2657, 662 / 2657, 665 / 2657]
    let m : Fin 8 → ℝ :=
      ![2496883071136720 / 86057113554016699,
        6066278125353180 / 86057113554016699,
        5029400119745624 / 86057113554016699,
        5247947601765316 / 86057113554016699,
        2496883071136720 / 86057113554016699,
        148143380 / 589471969,
        147475064 / 589471969,
        147697165 / 589471969]
    let α : ℝ := 644 / 2657
    let p : Fin 5 → ℝ := fun i => y i / ∑ j : Fin 5, y j
    let μ : Fin 5 → ℝ := fun i => m ⟨i.val, by omega⟩ / ∑ j : Fin 5, m ⟨j.val, by omega⟩
    QFree F 3 ∧ QFree G 3 ∧
    loadMatrix F 3 *ᵥ y = (fun _ => 1) ∧
    (secondMarkov F 3 y)ᵀ *ᵥ ψ = ψ ∧
    stationaryQuad F 3 ψ ≤ 1 ∧
    loadMatrix G 3 *ᵥ x = (fun _ => 1) ∧
    (secondMarkov G 3 x)ᵀ *ᵥ m = m ∧
    (∀ i : Fin 5, x ⟨i.val, by omega⟩ = α * y i) ∧
    μ = (1 - α) • p + α • ((secondMarkov F 3 y)ᵀ *ᵥ μ) ∧
    chiSq ψ p = 103302645 / 20173373089 ∧
    chiSq μ p = 18123284159404736 / 44224744809364175075 ∧
    α ^ 2 * chiSq ψ p < chiSq μ p ∧
    chiSq μ p < α * chiSq ψ p := by
  dsimp only
  let F := resetObstructionFiber
  let G := resetObstructionGraph
  let y : Fin 5 → ℝ := ![20 / 161, 47 / 161, 38 / 161, 41 / 161, 20 / 161]
  let ψ : Fin 5 → ℝ :=
    ![15580 / 142033, 38540 / 142033, 35720 / 142033, 36613 / 142033, 15580 / 142033]
  let x : Fin 8 → ℝ :=
    ![80 / 2657, 188 / 2657, 152 / 2657, 164 / 2657, 80 / 2657,
      671 / 2657, 662 / 2657, 665 / 2657]
  let m : Fin 8 → ℝ :=
    ![2496883071136720 / 86057113554016699,
      6066278125353180 / 86057113554016699,
      5029400119745624 / 86057113554016699,
      5247947601765316 / 86057113554016699,
      2496883071136720 / 86057113554016699,
      148143380 / 589471969,
      147475064 / 589471969,
      147697165 / 589471969]
  let α : ℝ := 644 / 2657
  let p : Fin 5 → ℝ := fun i => y i / ∑ j : Fin 5, y j
  let μ : Fin 5 → ℝ := fun i => m ⟨i.val, by omega⟩ / ∑ j : Fin 5, m ⟨j.val, by omega⟩
  have hQF : QFree F 3 := by
    have h2 : ∀ a b : Fin 5, (resetObstructionFiberAdj a b && resetObstructionFiberAdj b a) = false := by
      decide
    have h3 : ∀ a b c : Fin 5,
        (resetObstructionFiberAdj a b && resetObstructionFiberAdj b c &&
          resetObstructionFiberAdj c a) = false := by
      decide
    intro k hk1 hk3 ⟨v, hcyc⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · rcases hcyc with ⟨w, h1, h2'⟩
      exact F.loopless v (h2' ▸ h1)
    · rcases hcyc with ⟨w₁, h1, ⟨w₂, h2', rfl⟩⟩
      have h := h2 w₂ w₁; rw [h1, h2'] at h; simp at h
    · rcases hcyc with ⟨w₁, h1, ⟨w₂, h2', ⟨w₃, h3', rfl⟩⟩⟩
      have h := h3 w₃ w₁ w₂; rw [h1, h2', h3'] at h; simp at h
  have hQG : QFree G 3 := by
    have h2 : ∀ a b : Fin 8, (resetObstructionGraphAdj a b && resetObstructionGraphAdj b a) = false := by
      decide
    have h3 : ∀ a b c : Fin 8,
        (resetObstructionGraphAdj a b && resetObstructionGraphAdj b c &&
          resetObstructionGraphAdj c a) = false := by
      decide
    intro k hk1 hk3 ⟨v, hcyc⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · rcases hcyc with ⟨w, h1, h2'⟩
      exact G.loopless v (h2' ▸ h1)
    · rcases hcyc with ⟨w₁, h1, ⟨w₂, h2', rfl⟩⟩
      have h := h2 w₂ w₁; rw [h1, h2'] at h; simp at h
    · rcases hcyc with ⟨w₁, h1, ⟨w₂, h2', ⟨w₃, h3', rfl⟩⟩⟩
      have h := h3 w₃ w₁ w₂; rw [h1, h2', h3'] at h; simp at h
  have hy_load : loadMatrix F 3 *ᵥ y = fun _ => 1 := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, loadMatrix_apply,
        F, resetObstructionFiber, resetObstructionFiberAdj, y] <;> norm_num
  have hψ_stat : (secondMarkov F 3 y)ᵀ *ᵥ ψ = ψ := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, secondMarkov, Matrix.mul_diagonal,
        Fin.sum_univ_five, loadMatrix_apply, F, resetObstructionFiber, resetObstructionFiberAdj,
        y, ψ] <;> norm_num
  have hCF : stationaryQuad F 3 ψ ≤ 1 := by
    unfold stationaryQuad
    simp [Fin.sum_univ_five, loadMatrix_apply, F, resetObstructionFiber, resetObstructionFiberAdj, ψ]
    norm_num
  have hx_load : loadMatrix G 3 *ᵥ x = fun _ => 1 := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, loadMatrix_apply,
        G, resetObstructionGraph, resetObstructionGraphAdj, x] <;> norm_num
  have hm_stat : (secondMarkov G 3 x)ᵀ *ᵥ m = m := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, secondMarkov, Matrix.mul_diagonal,
        Fin.sum_univ_eight, loadMatrix_apply, G, resetObstructionGraph, resetObstructionGraphAdj,
        x, m] <;> norm_num
  have hxy : ∀ i : Fin 5, x ⟨i.val, by omega⟩ = α * y i := by
    intro i
    fin_cases i <;> simp [x, y, α] <;> norm_num
  have hμ_eq : μ = (1 - α) • p + α • ((secondMarkov F 3 y)ᵀ *ᵥ μ) := by
    ext i
    fin_cases i <;>
      simp [μ, p, α, Matrix.mulVec, dotProduct, Matrix.transpose_apply, secondMarkov,
        Fin.sum_univ_five, loadMatrix_apply, F, resetObstructionFiber, resetObstructionFiberAdj,
        y, m] <;> norm_num
  have hchi_ψ : chiSq ψ p = 103302645 / 20173373089 := by
    unfold chiSq pNormSq
    simp [Fin.sum_univ_five, ψ, p, y]
    norm_num
  have hchi_μ : chiSq μ p = 18123284159404736 / 44224744809364175075 := by
    unfold chiSq pNormSq
    simp [Fin.sum_univ_five, μ, p, y, m]
    norm_num
  refine ⟨hQF, hQG, hy_load, hψ_stat, hCF, hx_load, hm_stat, hxy, hμ_eq, hchi_ψ, hchi_μ, ?_, ?_⟩
  · rw [hchi_ψ, hchi_μ]; norm_num [α]
  · rw [hchi_ψ, hchi_μ]; norm_num [α]

end GeometricReset

/-! ## Section 3: All-`q ≥ 3` Irregular-Fiber Substitution Stationary Concentration -/

section IrregularFiberConcentration

/-- General `QFree(q)` preservation under lexicographic substitution `B.lex F`. -/
theorem lex_qFree_all {ι : Type*} {α : ι → Type*} {B : Digraph ι} {F : ∀ i, Digraph (α i)}
    {q : ℕ} (hB : QFree B q) (hF : ∀ i, QFree (F i) q) :
    QFree (B.lex F) q := by
  have hproj : ∀ (k : ℕ) (u v : Σ i, α i), ReachIn (B.lex F) k u v →
      (∃ h : u.1 = v.1, ReachIn (F v.1) k (h ▸ u.2) v.2) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ ReachIn B r u.1 v.1) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨i, a⟩ ⟨j, b⟩ h0
      cases h0
      exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨⟨l, c⟩, hadj, hrest⟩
      rcases hadj with hBl | ⟨hEq, hFc⟩
      · rcases ih ⟨l, c⟩ ⟨j, b⟩ hrest with ⟨hEq2, _⟩ | ⟨r, hr1, hrk, hBr⟩
        · dsimp only at hEq2; subst hEq2
          exact Or.inr ⟨1, le_refl 1, by omega, ⟨l, hBl, rfl⟩⟩
        · exact Or.inr ⟨r + 1, by omega, by omega, ⟨l, hBl, hBr⟩⟩
      · dsimp only at hEq hFc; subst hEq
        rcases ih ⟨i, c⟩ ⟨j, b⟩ hrest with ⟨hEq2, hFrest⟩ | ⟨r, hr1, hrk, hBr⟩
        · dsimp only at hEq2 hFrest; subst hEq2
          exact Or.inl ⟨rfl, ⟨c, hFc, hFrest⟩⟩
        · exact Or.inr ⟨r, hr1, by omega, hBr⟩
  intro m hm1 hmq ⟨⟨i, a⟩, hcyc⟩
  rcases hproj m ⟨i, a⟩ ⟨i, a⟩ hcyc with ⟨_, hFcyc⟩ | ⟨r, hr1, hrm, hBcyc⟩
  · exact hF i m hm1 hmq ⟨a, hFcyc⟩
  · exact hB r hr1 (hrm.trans hmq) ⟨i, hBcyc⟩

/-- Quantitative scalar denominator bound for fiber reset damping: for `0 < α < 1 / 3` and
`α * k^2 ≤ 1 / 2` (`k ≥ 0`), `(4 / 15) < (1 - α * k^2) / ((1 - α) * (1 + α * k)^2)`. -/
private lemma reset_denom_bound {α k : ℝ} (hα0 : 0 < α) (hα_lt : α < 1 / 3)
    (hk_nn : 0 ≤ k) (hαk2 : α * k ^ 2 ≤ 1 / 2) :
    (4 / 15 : ℝ) < (1 - α * k ^ 2) / ((1 - α) * (1 + α * k) ^ 2) := by
  have hαk_le : α * k ≤ Real.sqrt (α / 2) := by
    have hsq : (α * k) ^ 2 ≤ α / 2 := by
      have hid : (α * k) ^ 2 = α * (α * k ^ 2) := by ring
      rw [hid]; nlinarith
    calc α * k = Real.sqrt ((α * k) ^ 2) := (Real.sqrt_sq (mul_nonneg (le_of_lt hα0) hk_nn)).symm
      _ ≤ Real.sqrt (α / 2) := Real.sqrt_le_sqrt hsq
  have h1 : 2 * (1 - α) * (1 + α * k) ^ 2 ≤ 2 * (1 - α) * (1 + Real.sqrt (α / 2)) ^ 2 := by
    have hsq : (1 + α * k) ^ 2 ≤ (1 + Real.sqrt (α / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2 : 2 * (1 - α) * (1 + Real.sqrt (α / 2)) ^ 2 < 15 / 4 := by
    by_cases hα8 : α ≤ 1 / 8
    · have hs : Real.sqrt (α / 2) ≤ 1 / 4 := by
        rw [Real.sqrt_le_iff]; constructor; · norm_num
        · linarith
      have hsq : (1 + Real.sqrt (α / 2)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul (show 2 * (1 - α) ≤ 2 by linarith) hsq (sq_nonneg _) (by norm_num)
      linarith
    · have hs : Real.sqrt (α / 2) ≤ 5 / 12 := by
        rw [Real.sqrt_le_iff]; constructor; · norm_num
        · linarith
      have hsq : (1 + Real.sqrt (α / 2)) ^ 2 ≤ (17 / 12 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hmul := mul_le_mul (show 2 * (1 - α) ≤ 7 / 4 by linarith) hsq (sq_nonneg _) (by norm_num)
      linarith
  have hden_pos : 0 < (1 - α) * (1 + α * k) ^ 2 := by
    have h1mα : 0 < 1 - α := by linarith
    positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 15) hden_pos]
  linarith

/-- **Per-Fiber Reset Slack Lemma (Eqs. `(A4)` & `(A5)`):**
In a single fiber `F` with parameter `q ≥ 3`, positive internal load `y > 0` (`loadMatrix F q *ᵥ y = 1`),
scaling `0 < α < 1`, `X = α * ∑ y < 1 / q`, `λ = α / X = (∑ y)⁻¹`, `p = y / ∑ y`,
`A = secondMarkov F q y`, reset law `μ = (1 - α) • p + α • (Aᵀ *ᵥ μ)` (`∑ μ = 1`), and
stationary probability `ψ` of `A` (`Aᵀ *ᵥ ψ = ψ, ψ ≥ 0, ∑ ψ = 1`) with `stationaryQuad F q ψ ≤ 1`:
1. `1 ≤ ∑ y`, `0 < λ ≤ 1`, and `χ²(ψ ‖ p) ≤ ∑ y - 1`;
2. `λ' := stationaryQuad F q μ = λ + χ²(μ ‖ p) / X` (Eq. `(A4)`);
3. `λ' ≤ 1` and `(4 / 15) * (1 - λ) ≤ (1 - α)⁻¹ ^ 2 * (1 - λ')`, with **strict** inequality
   whenever `λ < 1` (Eq. `(A5)`). -/
theorem fiber_reset_damping_slack {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {F : Digraph W} {q : ℕ} (hq : 3 ≤ q)
    {y ψ μ : W → ℝ} (hy_pos : ∀ u, 0 < y u)
    (hy_load : loadMatrix F (q : ℝ) *ᵥ y = fun _ => 1)
    (_hψ_nn : ∀ u, 0 ≤ ψ u) (hψ_sum : ∑ u : W, ψ u = 1)
    (hAψ : (secondMarkov F (q : ℝ) y)ᵀ *ᵥ ψ = ψ)
    (hCψ : stationaryQuad F (q : ℝ) ψ ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hX_lt : α * (∑ u : W, y u) < 1 / (q : ℝ))
    (hμ_sum : ∑ u : W, μ u = 1)
    (hμ_reset : μ = (1 - α) • (fun u => y u / ∑ v : W, y v) +
      α • ((secondMarkov F (q : ℝ) y)ᵀ *ᵥ μ)) :
    let σ : ℝ := ∑ u : W, y u
    let X : ℝ := α * σ
    let p : W → ℝ := fun u => y u / σ
    let lam : ℝ := α / X
    let lam' : ℝ := stationaryQuad F (q : ℝ) μ
    1 ≤ σ ∧
    0 < lam ∧ lam ≤ 1 ∧
    chiSq ψ p ≤ σ - 1 ∧
    lam' = lam + chiSq μ p / X ∧
    lam' ≤ 1 ∧
    (4 / 15 : ℝ) * (1 - lam) ≤ (1 - α)⁻¹ ^ 2 * (1 - lam') ∧
    (lam < 1 → (4 / 15 : ℝ) * (1 - lam) < (1 - α)⁻¹ ^ 2 * (1 - lam')) := by
  dsimp only
  set Q : ℝ := (q : ℝ)
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ_pos : 0 < Q := by linarith
  set σ : ℝ := ∑ u : W, y u
  have hσ_pos : 0 < σ := Finset.sum_pos (fun u _ => hy_pos u) Finset.univ_nonempty
  set X : ℝ := α * σ
  have hX_pos : 0 < X := mul_pos hα0 hσ_pos
  let p : W → ℝ := fun u => y u / σ
  have hp_pos : ∀ u, 0 < p u := fun u => div_pos (hy_pos u) hσ_pos
  have hp_sum : ∑ u : W, p u = 1 := by
    dsimp only [p]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hσ_pos)
  let A := secondMarkov F Q y
  obtain ⟨hA_nn, hA1⟩ := secondMarkov_stochastic hQ_pos hy_pos hy_load
  set lam : ℝ := α / X
  have hlam_eq : lam = σ⁻¹ := by
    dsimp only [lam, X]
    field_simp [hα0.ne', hσ_pos.ne']
  -- Compute `χ²(ψ ‖ p) = σ * (ψ M_F ψᵀ) - 1 ≤ σ - 1`
  have hMt_ψ : ∀ u : W, ((loadMatrix F Q)ᵀ *ᵥ ψ) u = ψ u / y u := fun u => by
    have hrow := congrFun hAψ u
    have hfac : (Aᵀ *ᵥ ψ) u = y u * ((loadMatrix F Q)ᵀ *ᵥ ψ) u := by
      dsimp only [A, secondMarkov]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec_diagonal]
    rw [hfac] at hrow
    exact eq_div_of_mul_eq (ne_of_gt (hy_pos u)) (by linarith)
  have hCψ_eq : stationaryQuad F Q ψ = ∑ u : W, (ψ u) ^ 2 / y u := by
    calc stationaryQuad F Q ψ
        = ∑ v : W, ((loadMatrix F Q)ᵀ *ᵥ ψ) v * ψ v := by
            unfold stationaryQuad
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v : W, (ψ v / y v) * ψ v := Finset.sum_congr rfl fun v _ => by rw [hMt_ψ v]
      _ = ∑ v : W, (ψ v) ^ 2 / y v := Finset.sum_congr rfl fun v _ => by ring
  have hchi_ψ : chiSq ψ p = σ * stationaryQuad F Q ψ - 1 := by
    rw [chiSq_eq_sum_sq_div_sub_one hp_pos hp_sum hψ_sum, hCψ_eq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [p]
    have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
    have hy0 : y u ≠ 0 := ne_of_gt (hy_pos u)
    field_simp [hσ0, hy0]
  have hchi_ψ_le : chiSq ψ p ≤ σ - 1 := by
    rw [hchi_ψ]
    nlinarith [hσ_pos, hCψ]
  have hσ_ge1 : 1 ≤ σ := by
    have hnn := chiSq_nonneg hp_pos ψ
    linarith
  have hlam_pos : 0 < lam := div_pos hα0 hX_pos
  have hlam_le1 : lam ≤ 1 := by
    rw [hlam_eq]
    exact inv_le_one_of_one_le₀ hσ_ge1
  -- Exact identity (A4): `lam' = lam + chiSq μ p / X`
  set lam' : ℝ := stationaryQuad F Q μ
  have hMt_μ : ∀ u : W, ((loadMatrix F Q)ᵀ *ᵥ μ) u = μ u / (α * y u) - (1 - α) / X := fun u => by
    have hrow := congrFun hμ_reset u
    have hfac : ((secondMarkov F Q y)ᵀ *ᵥ μ) u = y u * ((loadMatrix F Q)ᵀ *ᵥ μ) u := by
      dsimp only [secondMarkov]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec_diagonal]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfac] at hrow
    have hα0' : α ≠ 0 := ne_of_gt hα0
    have hy0 : y u ≠ 0 := ne_of_gt (hy_pos u)
    have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
    have hrow' : σ * μ u = (1 - α) * y u + α * σ * y u * ((loadMatrix F Q)ᵀ *ᵥ μ) u := by
      have h1 := congrArg (σ * ·) hrow
      field_simp [hσ0] at h1
      linarith
    dsimp only [X]
    field_simp [hα0', hy0, hσ0]
    linarith
  have hlam'_eq : lam' = lam + chiSq μ p / X := by
    have hquad : lam' = ∑ u : W, ((loadMatrix F Q)ᵀ *ᵥ μ) u * μ u := by
      dsimp only [lam']; unfold stationaryQuad
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hquad]
    have hsum1 : ∑ u : W, ((loadMatrix F Q)ᵀ *ᵥ μ) u * μ u =
        (1 / X) * (∑ u : W, (μ u) ^ 2 / p u) - (1 - α) / X := by
      have hrew : ∀ u : W, ((loadMatrix F Q)ᵀ *ᵥ μ) u * μ u =
          (1 / X) * ((μ u) ^ 2 / p u) - ((1 - α) / X) * μ u := fun u => by
        rw [hMt_μ u]
        dsimp only [p, X]
        have hα0' : α ≠ 0 := ne_of_gt hα0
        have hy0 : y u ≠ 0 := ne_of_gt (hy_pos u)
        have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
        field_simp [hα0', hy0, hσ0]
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum, mul_one]
    rw [hsum1, chiSq_eq_sum_sq_div_sub_one hp_pos hp_sum hμ_sum]
    dsimp only [lam]
    have hX0 : X ≠ 0 := ne_of_gt hX_pos
    field_simp [hX0]
    ring
  -- Upper dominance `A u v ≤ (Q * σ) * p v`
  set K : ℝ := Q * σ
  have hK_nn : 0 ≤ K := mul_nonneg (le_of_lt hQ_pos) (le_of_lt hσ_pos)
  have hAK : ∀ u v : W, A u v ≤ K * p v := fun u v => by
    dsimp only [A, secondMarkov, K, p]
    rw [Matrix.mul_diagonal, loadMatrix_apply]
    have hKp : Q * σ * (y v / σ) = Q * y v := by field_simp [ne_of_gt hσ_pos]
    rw [hKp]
    have hM_le : (if u = v then (1 : ℝ) else 0) + Q * (if F.adj u v then 1 else 0) ≤ Q := by
      by_cases huv : u = v
      · subst huv; simp [F.loopless u]; linarith
      · by_cases hadj : F.adj u v
        · simp [huv, hadj]
        · simp [huv, hadj]; linarith
    exact mul_le_mul_of_nonneg_right hM_le (le_of_lt (hy_pos v))
  set k : ℝ := Real.sqrt (K / 2)
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hk_sq : k ^ 2 = Q * σ / 2 := Real.sq_sqrt (by linarith)
  have hαk2_eq : α * k ^ 2 = Q * X / 2 := by
    rw [hk_sq]; dsimp only [X]; ring
  have hαk2_le_half : α * k ^ 2 ≤ 1 / 2 := by
    rw [hαk2_eq]
    have hQX : Q * X < 1 := (lt_div_iff₀' hQ_pos).1 hX_lt
    linarith
  have hαk2_le1 : α * k ^ 2 ≤ 1 := by linarith
  have hdamp :=
    geometric_reset_variance_damping_bound hA_nn hA1 hp_pos hp_sum hψ_sum hAψ hα0 hα1 hK_nn hAK
      hμ_reset hαk2_le1
  -- Deduce `1 - lam' ≥ ((1 - α) * (1 - α * k^2) / (1 + α * k)^2) * (1 - lam)`
  have h1mlam_eq : 1 - lam = α * (σ - 1) / X := by
    dsimp only [lam, X]
    field_simp [hα0.ne', hσ_pos.ne']
  have hstep1 : ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (1 - lam) ≤ 1 - lam' := by
    rw [hlam'_eq, h1mlam_eq]
    have hc_def : ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (α * (σ - 1) / X) =
        α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (σ - 1) / X := by ring
    have hcoeff_nn : 0 ≤ α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) := by
      have h1 : 0 ≤ 1 - α := by linarith
      have h2 : 0 ≤ 1 - α * k ^ 2 := by linarith
      positivity
    have hsub_le : chiSq μ p ≤
        (α - α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2)) * chiSq ψ p := by linarith
    have hrem_nn : 0 ≤ α - α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) := by
      have h1 : (1 - α) * (1 - α * k ^ 2) ≤ (1 + α * k) ^ 2 := by
        have : 0 ≤ α * k := mul_nonneg (le_of_lt hα0) hk_nn
        have : 0 ≤ α * k ^ 2 := mul_nonneg (le_of_lt hα0) (sq_nonneg k)
        nlinarith
      have h2 : (1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).2 h1
      nlinarith
    have hchi_ub : chiSq μ p ≤
        (α - α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2)) * (σ - 1) :=
      le_trans hsub_le (mul_le_mul_of_nonneg_left hchi_ψ_le hrem_nn)
    have hdiv_ub := div_le_div_of_nonneg_right hchi_ub (le_of_lt hX_pos)
    have hrew : 1 - (lam + chiSq μ p / X) = α * (σ - 1) / X - chiSq μ p / X := by
      rw [← h1mlam_eq]; ring
    rw [hrew, hc_def]
    have hdiff : (α - α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2)) * (σ - 1) / X =
        α * (σ - 1) / X - α * ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (σ - 1) / X := by
      ring
    linarith
  have hlam'_le1 : lam' ≤ 1 := by
    have hnn : 0 ≤ ((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (1 - lam) := by
      have h1 : 0 ≤ 1 - α := by linarith
      have h2 : 0 ≤ 1 - α * k ^ 2 := by linarith
      have h3 : 0 ≤ 1 - lam := by linarith
      positivity
    linarith
  -- Quantitative denominator bound: `4 / 15 < (1 - α * k^2) / ((1 - α) * (1 + α * k)^2)`
  have hα_lt_third : α < 1 / 3 := by
    have hX_ge_α : α ≤ X := by dsimp only [X]; nlinarith
    have hQ_inv : 1 / Q ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  have hratio_gt : (4 / 15 : ℝ) < (1 - α * k ^ 2) / ((1 - α) * (1 + α * k) ^ 2) :=
    reset_denom_bound hα0 hα_lt_third hk_nn hαk2_le_half
  have hb2_ge : ((1 - α * k ^ 2) / ((1 - α) * (1 + α * k) ^ 2)) * (1 - lam) ≤
      (1 - α)⁻¹ ^ 2 * (1 - lam') := by
    have h1mα_pos : 0 < 1 - α := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep1 (sq_nonneg (1 - α)⁻¹)
    have hsimp : (1 - α)⁻¹ ^ 2 * (((1 - α) * (1 - α * k ^ 2) / (1 + α * k) ^ 2) * (1 - lam)) =
        ((1 - α * k ^ 2) / ((1 - α) * (1 + α * k) ^ 2)) * (1 - lam) := by
      field_simp [h1mα_pos.ne']
    linarith
  refine ⟨hσ_ge1, hlam_pos, hlam_le1, hchi_ψ_le, hlam'_eq, hlam'_le1, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hratio_gt) (by linarith)) hb2_ge
  · intro hlt
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hratio_gt (by linarith)) hb2_ge

/-- Pure algebraic chord inequality (Eq. `(A8)`): for `q ≥ 3`, `-1 ≤ d ≤ 1 / (q - 1)`, and
`0 ≤ t ≤ 1`, `(((q + 1) * t + d) / (q + t + d))^2 ≤ d^2 / 4 + t`. -/
private lemma chord_contraction_ineq {Q d t : ℝ} (hQ : 3 ≤ Q)
    (hd_lo : -1 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((Q + 1) * t + d) / (Q + t + d)) ^ 2 ≤ d ^ 2 / 4 + t := by
  have hQd_ge2 : 2 ≤ Q + d := by linarith
  have hQtd_pos : 0 < Q + t + d := by linarith
  -- First prove exact convex chord bound `f(t) ≤ (1 - t) * (d / (Q + d))^2 + t`
  have hchord : (((Q + 1) * t + d) / (Q + t + d)) ^ 2 ≤ (1 - t) * (d / (Q + d)) ^ 2 + t := by
    have hA_nn : 0 ≤ (Q + d) * (Q ^ 2 + (Q - 2) * d) := by
      have h1 : 0 ≤ Q ^ 2 + (Q - 2) * d := by nlinarith
      exact mul_nonneg (by linarith) h1
    have hB_nn : 0 ≤ Q * (Q - 1) * (Q + 1) + (2 * Q ^ 2 - 2 * Q - 2) * d + (Q - 2) * d ^ 2 := by
      have h1 : 0 ≤ 2 * Q ^ 2 - 2 * Q - 2 := by nlinarith
      have h2 : -(2 * Q ^ 2 - 2 * Q - 2) ≤ (2 * Q ^ 2 - 2 * Q - 2) * d := by nlinarith
      have h3 : 0 ≤ (Q - 2) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
      have h4 : 0 ≤ Q * (Q - 1) * (Q + 1) - (2 * Q ^ 2 - 2 * Q - 2) := by
        have hid : Q * (Q - 1) * (Q + 1) - (2 * Q ^ 2 - 2 * Q - 2) =
            (Q - 3) * (Q ^ 2 + Q + 4) + 14 := by ring
        nlinarith
      linarith
    have hnum_nn : 0 ≤ ((1 - t) * d ^ 2 + t * (Q + d) ^ 2) * (Q + t + d) ^ 2 -
        ((Q + 1) * t + d) ^ 2 * (Q + d) ^ 2 := by
      have hfac : ((1 - t) * d ^ 2 + t * (Q + d) ^ 2) * (Q + t + d) ^ 2 -
          ((Q + 1) * t + d) ^ 2 * (Q + d) ^ 2 =
          t * (1 - t) * Q *
            ((1 - t) * ((Q + d) * (Q ^ 2 + (Q - 2) * d)) +
              t * (Q * (Q - 1) * (Q + 1) + (2 * Q ^ 2 - 2 * Q - 2) * d + (Q - 2) * d ^ 2)) := by
        ring
      rw [hfac]
      have h1 : 0 ≤ t * (1 - t) * Q := mul_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
      have h2 : 0 ≤ (1 - t) * ((Q + d) * (Q ^ 2 + (Q - 2) * d)) := mul_nonneg (by linarith) hA_nn
      have h3 : 0 ≤ t * (Q * (Q - 1) * (Q + 1) + (2 * Q ^ 2 - 2 * Q - 2) * d + (Q - 2) * d ^ 2) :=
        mul_nonneg ht0 hB_nn
      exact mul_nonneg h1 (add_nonneg h2 h3)
    have hden_pos : 0 < (Q + d) ^ 2 * (Q + t + d) ^ 2 := by positivity
    have hrew : (1 - t) * (d / (Q + d)) ^ 2 + t - (((Q + 1) * t + d) / (Q + t + d)) ^ 2 =
        (((1 - t) * d ^ 2 + t * (Q + d) ^ 2) * (Q + t + d) ^ 2 -
          ((Q + 1) * t + d) ^ 2 * (Q + d) ^ 2) / ((Q + d) ^ 2 * (Q + t + d) ^ 2) := by
      field_simp [ne_of_gt (by linarith : 0 < Q + d), hQtd_pos.ne']
    have hge0 : 0 ≤ (1 - t) * (d / (Q + d)) ^ 2 + t - (((Q + 1) * t + d) / (Q + t + d)) ^ 2 := by
      rw [hrew]; exact div_nonneg hnum_nn (le_of_lt hden_pos)
    linarith
  have hd_bound : (d / (Q + d)) ^ 2 ≤ d ^ 2 / 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h4 : (4 : ℝ) ≤ (Q + d) ^ 2 := by nlinarith
    nlinarith [sq_nonneg d]
  have h1t : (1 - t) * (d / (Q + d)) ^ 2 ≤ (d / (Q + d)) ^ 2 := by
    nlinarith [sq_nonneg (d / (Q + d))]
  linarith

/-- Self-contained stationary walk probability for `(q + 1)`-step escape analysis. -/
private noncomputable def resetWalkProb {W : Type*} [Fintype W] (P : Matrix W W ℝ) (p : W → ℝ)
    (k : ℕ) (w : Fin (k + 1) → W) : ℝ :=
  p (w 0) * ∏ t : Fin k, P (w t.castSucc) (w t.succ)

private lemma resetWalkProb_nonneg {W : Type*} [Fintype W] {P : Matrix W W ℝ} {p : W → ℝ}
    (hP : IsNonneg P) (hp : ∀ i, 0 < p i) (k : ℕ) (w : Fin (k + 1) → W) :
    0 ≤ resetWalkProb P p k w :=
  mul_nonneg (le_of_lt (hp (w 0))) (Finset.prod_nonneg fun _ _ => hP _ _)

private lemma resetWalkProb_sum_eq_one {W : Type*} [Fintype W] {P : Matrix W W ℝ} {p : W → ℝ}
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hp_sum : ∑ i : W, p i = 1) (k : ℕ) :
    ∑ w : Fin (k + 1) → W, resetWalkProb P p k w = 1 := by
  induction k with
  | zero =>
    let e : (Fin 1 → W) ≃ W := Equiv.funUnique (Fin 1) W
    have hsum : ∑ w : Fin 1 → W, resetWalkProb P p 0 w = ∑ v : W, p v := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun v _ => by simp [resetWalkProb, e]
    rw [hsum, hp_sum]
  | succ k ih =>
    let e : (Fin (k + 2) → W) ≃ (Fin (k + 1) → W) × W :=
      { toFun := fun w => (Fin.init w, w (Fin.last (k + 1)))
        invFun := fun uw => Fin.snoc uw.1 uw.2
        left_inv := fun w => Fin.snoc_init_self w
        right_inv := fun ⟨u, v⟩ => by
          ext t
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (u : Fin (k + 1) → W) (v : W),
        resetWalkProb P p (k + 1) (Fin.snoc u v) =
          resetWalkProb P p k u * P (u (Fin.last k)) v := fun u v => by
      unfold resetWalkProb
      rw [Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ => W) u v 0 = u 0 := by simp
      have hlast : Fin.snoc (α := fun _ => W) u v (Fin.last (k + 1)) = v := by simp
      have hcast : Fin.snoc (α := fun _ => W) u v (Fin.last k).castSucc = u (Fin.last k) := by simp
      have hprod : ∏ t : Fin k, P (Fin.snoc (α := fun _ => W) u v t.castSucc.castSucc)
          (Fin.snoc (α := fun _ => W) u v t.castSucc.succ) =
          ∏ t : Fin k, P (u t.castSucc) (u t.succ) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : Fin.snoc (α := fun _ => W) u v t.castSucc.castSucc = u t.castSucc := by simp
        have h2 : Fin.snoc (α := fun _ => W) u v t.castSucc.succ = u t.succ := by
          have : t.castSucc.succ = t.succ.castSucc := by ext; simp
          rw [this]; simp only [Fin.snoc_castSucc]
        rw [h1, h2]
      have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
      rw [h0, hlast_succ, hlast, hcast, hprod, mul_assoc]
    have hrow : ∀ u : Fin (k + 1) → W,
        ∑ v : W, resetWalkProb P p (k + 1) (Fin.snoc u v) = resetWalkProb P p k u := fun u => by
      simp_rw [hsplit u, ← Finset.mul_sum]
      have hi := congrFun hP1 (u (Fin.last k))
      simp only [Matrix.mulVec, dotProduct, mul_one] at hi
      rw [hi, mul_one]
    change ∑ u : Fin (k + 1) → W, ∑ v : W, resetWalkProb P p (k + 1) (Fin.snoc u v) = 1
    simp_rw [hrow]
    exact ih

private lemma resetWalkProb_marginal_at {W : Type*} [Fintype W] {P : Matrix W W ℝ} {p : W → ℝ}
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hPp : Pᵀ *ᵥ p = p) :
    ∀ (k : ℕ) (t : Fin (k + 1)) (g : W → ℝ),
      ∑ w : Fin (k + 1) → W, resetWalkProb P p k w * g (w t) = ∑ v : W, p v * g v := by
  intro k
  induction k with
  | zero =>
    intro t g
    let e : (Fin 1 → W) ≃ W := Equiv.funUnique (Fin 1) W
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have ht : t = 0 := Fin.ext (by omega)
    subst ht
    simp [resetWalkProb, e]
  | succ k ih =>
    intro t g
    let e : (Fin (k + 2) → W) ≃ (Fin (k + 1) → W) × W :=
      { toFun := fun w => (Fin.init w, w (Fin.last (k + 1)))
        invFun := fun uw => Fin.snoc uw.1 uw.2
        left_inv := fun w => Fin.snoc_init_self w
        right_inv := fun ⟨u, v⟩ => by
          ext s
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (u : Fin (k + 1) → W) (v : W),
        resetWalkProb P p (k + 1) (Fin.snoc u v) =
          resetWalkProb P p k u * P (u (Fin.last k)) v := fun u v => by
      unfold resetWalkProb
      rw [Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ => W) u v 0 = u 0 := by simp
      have hlast : Fin.snoc (α := fun _ => W) u v (Fin.last (k + 1)) = v := by simp
      have hcast : Fin.snoc (α := fun _ => W) u v (Fin.last k).castSucc = u (Fin.last k) := by simp
      have hprod : ∏ s : Fin k, P (Fin.snoc (α := fun _ => W) u v s.castSucc.castSucc)
          (Fin.snoc (α := fun _ => W) u v s.castSucc.succ) =
          ∏ s : Fin k, P (u s.castSucc) (u s.succ) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        have h1 : Fin.snoc (α := fun _ => W) u v s.castSucc.castSucc = u s.castSucc := by simp
        have h2 : Fin.snoc (α := fun _ => W) u v s.castSucc.succ = u s.succ := by
          have : s.castSucc.succ = s.succ.castSucc := by ext; simp
          rw [this]; simp only [Fin.snoc_castSucc]
        rw [h1, h2]
      have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
      rw [h0, hlast_succ, hlast, hcast, hprod, mul_assoc]
    change ∑ u : Fin (k + 1) → W, ∑ v : W,
        resetWalkProb P p (k + 1) (Fin.snoc (α := fun _ => W) u v) *
          g (Fin.snoc (α := fun _ => W) u v t) = _
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp only [Fin.snoc_last]
      simp_rw [hsplit]
      have hinner : ∀ u : Fin (k + 1) → W,
          ∑ v : W, resetWalkProb P p k u * P (u (Fin.last k)) v * g v =
          resetWalkProb P p k u * (∑ v : W, P (u (Fin.last k)) v * g v) := fun u => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hinner]
      rw [ih (Fin.last k) (fun z => ∑ v : W, P z v * g v)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv := congrFun hPp v
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hv
      calc ∑ z : W, p z * (P z v * g v)
          = (∑ z : W, P z v * p z) * g v := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
        _ = p v * g v := by rw [hv]
    · simp only [Fin.snoc_castSucc]
      have hinner : ∀ u : Fin (k + 1) → W,
          ∑ v : W, resetWalkProb P p (k + 1) (Fin.snoc u v) * g (u t') =
          resetWalkProb P p k u * g (u t') := fun u => by
        simp_rw [hsplit u, mul_assoc, ← Finset.mul_sum]
        have hi := congrFun hP1 (u (Fin.last k))
        simp only [Matrix.mulVec, dotProduct, mul_one] at hi
        calc resetWalkProb P p k u * ∑ v : W, P (u (Fin.last k)) v * g (u t')
            = resetWalkProb P p k u * ((∑ v : W, P (u (Fin.last k)) v) * g (u t')) := by
                rw [Finset.sum_mul]
          _ = resetWalkProb P p k u * g (u t') := by rw [hi, one_mul]
      simp_rw [hinner]
      exact ih t' g

private lemma walk_reachIn_sub' {W : Type*} {D : Digraph W} {k : ℕ} {w : Fin (k + 1) → W}
    (hw : ∀ t : Fin k, D.adj (w t.castSucc) (w t.succ)) {a b : Fin (k + 1)} (hab : a.val ≤ b.val) :
    ReachIn D (b.val - a.val) (w a) (w b) := by
  have haux : ∀ (d : ℕ) (b : Fin (k + 1)), b.val = a.val + d → ReachIn D d (w a) (w b) := by
    intro d
    induction d with
    | zero =>
      intro b hb
      have heq : a = b := Fin.ext (by omega)
      rw [heq]; rfl
    | succ d ih =>
      intro b hb
      let b' : Fin (k + 1) := ⟨a.val + d, by omega⟩
      have hb'_reach : ReachIn D d (w a) (w b') := ih b' rfl
      let t : Fin k := ⟨a.val + d, by omega⟩
      have ht1 : w t.castSucc = w b' := rfl
      have ht2 : w t.succ = w b := congrArg w (Fin.ext (by simp [t]; omega))
      have hadj : D.adj (w b') (w b) := by rw [← ht1, ← ht2]; exact hw t
      exact reachIn_trans hb'_reach ⟨w b, hadj, rfl⟩
  exact haux (b.val - a.val) b (by omega)

/-- Chordless induced directed `(q + 1)`-cycle criterion inside a `QFree(q)` digraph. -/
private lemma qFree_cycle_adj_iff' {W : Type*} {D : Digraph W} {q : ℕ} (hq : 1 ≤ q) (hQ : QFree D q)
    {u : Fin (q + 1) → W}
    (hu_cyc : ∀ k : Fin (q + 1), D.adj (u k) (u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩))
    (k l : Fin (q + 1)) : D.adj (u k) (u l) ↔ l.val = (k.val + 1) % (q + 1) := by
  have hcyc_reach : ∀ (t : ℕ) (a : Fin (q + 1)),
      ReachIn D t (u a) (u ⟨(a.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    induction t with
    | zero =>
      intro a
      have hfin : (⟨(a.val + 0) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rw [hfin]; rfl
    | succ t ih =>
      intro a
      let b : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(b.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) =
          ⟨(a.val + (t + 1)) % (q + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp only [b]
        rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]
      exact ⟨u b, hu_cyc a, hfin ▸ ih b⟩
  constructor
  · intro hadj
    by_contra hne
    by_cases hlk : l = k
    · subst hlk; exact D.loopless _ hadj
    · let t : ℕ := (k.val + (q + 1) - l.val) % (q + 1)
      have ht_lt : t < q + 1 := Nat.mod_lt _ (by omega)
      have ht_ne0 : t ≠ 0 := by
        intro h0
        have heq_val : l.val = k.val := by
          by_cases hle : l.val ≤ k.val
          · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
            have h2 : t = k.val - l.val := by
              dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2 : t = k.val + (q + 1) - l.val := by
              dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
            omega
        exact hlk (Fin.ext heq_val)
      have ht_neq : t ≠ q := by
        intro hqeq
        have heq_next : l.val = (k.val + 1) % (q + 1) := by
          by_cases hle : l.val ≤ k.val
          · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
            have h2 : t = k.val - l.val := by
              dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hk_eq : k.val = q := by omega
            have hl_eq : l.val = 0 := by omega
            rw [hl_eq, hk_eq, Nat.mod_self]
          · have h2 : t = k.val + (q + 1) - l.val := by
              dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
            have hl_eq : l.val = k.val + 1 := by omega
            rw [hl_eq, Nat.mod_eq_of_lt (by omega)]
        exact hne heq_next
      have hlt_eq : (l.val + t) % (q + 1) = k.val := by
        by_cases hle : l.val ≤ k.val
        · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
          have h2 : t = k.val - l.val := by
            dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2, show l.val + (k.val - l.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        · have h2 : t = k.val + (q + 1) - l.val := by
            dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
          rw [h2, show l.val + (k.val + (q + 1) - l.val) = k.val + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hreach : ReachIn D t (u l) (u k) := by
        have hr := hcyc_reach t l
        have hfin : (⟨(l.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = k :=
          Fin.ext hlt_eq
        rwa [hfin] at hr
      exact hQ (t + 1) (by omega) (by omega) ⟨u k, ⟨u l, hadj, hreach⟩⟩
  · intro heq
    have hfin : l = ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
    rw [hfin]; exact hu_cyc k

/-- Escape bound when the tail mass `δ` outside a `(q + 1)`-vertex set `Top` satisfies
`δ < 1 / (q + 2)`: `Top` spans an induced chordless directed `(q + 1)`-cycle and
`∑ i, ∑ j, p i * P i j * (1 - P i j) ≤ 3 * δ`. -/
private lemma qStep_escape_bound' {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W} {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree D q) {X p : W → ℝ} (hX : ∀ i, 0 < X i)
    (hO : ∀ v, (outNbhd D v).Nonempty)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : W, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p)
    {Top : Finset W} (hTop_card : Top.card = q + 1)
    (hδ_lt : (∑ i ∈ Finset.univ \ Top, p i) < 1 / ((q : ℝ) + 2)) :
    ∃ u : Fin (q + 1) → W, Function.Injective u ∧ Top = Finset.univ.image u ∧
      (∀ k l : Fin (q + 1), D.adj (u k) (u l) ↔ l.val = (k.val + 1) % (q + 1)) ∧
      ∑ i : W, ∑ j : W, p i * weightBiasedMarkov D X i j * (1 - weightBiasedMarkov D X i j) ≤
        3 * ∑ i ∈ Finset.univ \ Top, p i := by
  let P := weightBiasedMarkov D X
  let Rest : Finset W := Finset.univ \ Top
  set δ : ℝ := ∑ i ∈ Rest, p i
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hO
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have hex_walk : ∃ w : Fin (q + 2) → W,
      (∀ t : Fin (q + 1), D.adj (w t.castSucc) (w t.succ)) ∧ ∀ t : Fin (q + 2), w t ∈ Top := by
    by_contra hno
    push Not at hno
    have h1 : (1 : ℝ) ≤ ∑ w : Fin (q + 2) → W, resetWalkProb P p (q + 1) w *
        ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 := by
      conv_lhs => rw [← resetWalkProb_sum_eq_one hP1 hp_sum (q + 1)]
      refine Finset.sum_le_sum fun w _ => ?_
      rcases eq_or_lt_of_le (resetWalkProb_nonneg hPnn hp_pos (q + 1) w) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hw_adj : ∀ t : Fin (q + 1), D.adj (w t.castSucc) (w t.succ) := by
          intro t
          by_contra hna
          have hP0 : P (w t.castSucc) (w t.succ) = 0 := by
            dsimp only [P, weightBiasedMarkov, Matrix.of_apply]; simp [hna]
          have hprod0 : ∏ s : Fin (q + 1), P (w s.castSucc) (w s.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) hP0
          have hw0 : resetWalkProb P p (q + 1) w = 0 := by
            unfold resetWalkProb; rw [hprod0, mul_zero]
          linarith
        obtain ⟨t₀, ht₀⟩ := hno w hw_adj
        have ht₀R : w t₀ ∈ Rest := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ht₀⟩
        have hge1 : (1 : ℝ) ≤ ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun t : Fin (q + 2) => if w t ∈ Rest then (1 : ℝ) else 0)
            (fun t _ => by split_ifs <;> norm_num) (Finset.mem_univ t₀)
          simpa [ht₀R] using this
        calc resetWalkProb P p (q + 1) w = resetWalkProb P p (q + 1) w * 1 := (mul_one _).symm
          _ ≤ resetWalkProb P p (q + 1) w * ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 :=
              mul_le_mul_of_nonneg_left hge1 (le_of_lt hpos)
    have h2 : ∑ w : Fin (q + 2) → W, resetWalkProb P p (q + 1) w *
        ∑ t : Fin (q + 2), (if w t ∈ Rest then (1 : ℝ) else 0) = ((q : ℝ) + 2) * δ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin (q + 2),
          ∑ w : Fin (q + 2) → W, resetWalkProb P p (q + 1) w *
            (if w t ∈ Rest then (1 : ℝ) else 0) = δ := fun t => by
        rw [resetWalkProb_marginal_at hP1 hPp (q + 1) t (fun u => if u ∈ Rest then (1 : ℝ) else 0)]
        dsimp only [δ]
        have hfilt : Finset.univ.filter (fun i : W => i ∈ Rest) = Rest := by ext i; simp
        have hrew : ∀ i : W, p i * (if i ∈ Rest then (1 : ℝ) else 0) =
            if i ∈ Rest then p i else 0 := fun i => by split_ifs <;> ring
        simp_rw [hrew, ← Finset.sum_filter, hfilt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hmul_lt : ((q : ℝ) + 2) * δ < 1 := by
      have := (lt_div_iff₀ hq2_pos).1 hδ_lt; linarith
    linarith
  obtain ⟨w, hw_adj, hw_top⟩ := hex_walk
  have hcard_lt : Fintype.card {x : W // x ∈ Top} < Fintype.card (Fin (q + 2)) := by
    rw [Fintype.card_coe, hTop_card, Fintype.card_fin]; omega
  obtain ⟨a, b, hab_ne, hwab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (q + 2) => (⟨w t, hw_top t⟩ : {x : W // x ∈ Top})) hcard_lt
  have hw_eq : w a = w b := congrArg Subtype.val hwab
  have hw0last : w 0 = w (Fin.last (q + 1)) := by
    have hgap : ∀ x y : Fin (q + 2), x.val < y.val → w x = w y →
        x = 0 ∧ y = Fin.last (q + 1) := fun x y hlt hxy => by
      have hge : q + 1 ≤ y.val - x.val := by
        by_contra hle
        have hr := walk_reachIn_sub' hw_adj (le_of_lt hlt)
        rw [hxy] at hr
        exact hQ (y.val - x.val) (by omega) (by omega) ⟨w y, hr⟩
      have hy_lt : y.val < q + 2 := y.isLt
      exact ⟨Fin.ext (by change x.val = 0; omega), Fin.ext (by change y.val = q + 1; omega)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · obtain ⟨ha0, hblast⟩ := hgap a b hlt hw_eq
      rw [← ha0, ← hblast]; exact hw_eq
    · obtain ⟨hb0, halast⟩ := hgap b a hgt hw_eq.symm
      rw [← hb0, ← halast]; exact hw_eq.symm
  let u : Fin (q + 1) → W := fun k => w k.castSucc
  have hu_inj : Function.Injective u := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hr := walk_reachIn_sub' hw_adj (a := x.castSucc) (b := y.castSucc) (le_of_lt hlt)
      change ReachIn D (y.val - x.val) (u x) (u y) at hr
      rw [hxy] at hr
      exact hQ (y.val - x.val) (by omega) (by omega) ⟨u y, hr⟩
    · have hr := walk_reachIn_sub' hw_adj (a := y.castSucc) (b := x.castSucc) (le_of_lt hgt)
      change ReachIn D (x.val - y.val) (u y) (u x) at hr
      rw [hxy] at hr
      exact hQ (x.val - y.val) (by omega) (by omega) ⟨u y, hr⟩
  have hTop_eq_u : Top = Finset.univ.image u := by
    have hsub : Finset.univ.image u ⊆ Top := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact hw_top k.castSucc
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hTop_card])).symm
  have hu_cyc : ∀ k : Fin (q + 1),
      D.adj (u k) (u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk : k.val < q
    · have hmod : (k.val + 1) % (q + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)).castSucc = k.succ := by
        ext; simp [hmod]
      dsimp only [u]; rw [hfin]; exact hw_adj k
    · have hkq : k.val = q := by omega
      have hmod : (k.val + 1) % (q + 1) = 0 := by rw [hkq, Nat.mod_self]
      have hfin0 : (⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)).castSucc = 0 := by
        ext; simp [hmod]
      have hfinL : k.succ = Fin.last (q + 1) := by ext; simp [Fin.last, hkq]
      dsimp only [u]; rw [hfin0, hw0last, ← hfinL]; exact hw_adj k
  have hu_adj_iff := qFree_cycle_adj_iff' hq hQ hu_cyc
  have hE_oneSubP : ∑ i : W, ∑ j : W, p i * P i j * (1 - P i j) ≤ 3 * δ := by
    have hlhs : ∑ i : W, ∑ j : W, p i * P i j * (1 - P i j) =
        ∑ i : W, p i * (1 - ∑ j : W, (P i j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrew : ∀ j : W, p i * P i j * (1 - P i j) = p i * P i j - p i * (P i j) ^ 2 :=
        fun _ => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hi := congrFun hP1 i
      simp only [Matrix.mulVec, dotProduct, mul_one] at hi
      rw [hi]; ring
    rw [hlhs]
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have hsplit : ∑ i : W, p i * (1 - ∑ j : W, (P i j) ^ 2) =
        (∑ i ∈ Top, p i * (1 - ∑ j : W, (P i j) ^ 2)) +
        ∑ i ∈ Rest, p i * (1 - ∑ j : W, (P i j) ^ 2) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, huniv]
    rw [hsplit]
    have hRest_le' : ∑ i ∈ Rest, p i * (1 - ∑ j : W, (P i j) ^ 2) ≤ δ := by
      calc ∑ i ∈ Rest, p i * (1 - ∑ j : W, (P i j) ^ 2)
          ≤ ∑ i ∈ Rest, p i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (P i j)])
              (le_of_lt (hp_pos i))
        _ = δ := by simp [δ]
    have hTop_le' : ∑ i ∈ Top, p i * (1 - ∑ j : W, (P i j) ^ 2) ≤ 2 * δ := by
      have hpt : ∀ i ∈ Top, 1 - ∑ j : W, (P i j) ^ 2 ≤ 2 * ∑ j ∈ Rest, P i j := by
        intro i hi
        rw [hTop_eq_u] at hi
        rcases Finset.mem_image.1 hi with ⟨k, _, rfl⟩
        let nxt : W := u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
        have hnxt_top : nxt ∈ Top := by
          rw [hTop_eq_u]
          exact Finset.mem_image.2 ⟨⟨(k.val + 1) % (q + 1), _⟩, Finset.mem_univ _, rfl⟩
        have htop_sum_P : ∑ j ∈ Top, P (u k) j = P (u k) nxt := by
          rw [Finset.sum_eq_single nxt]
          · intro j hjTop hjne
            rw [hTop_eq_u] at hjTop
            rcases Finset.mem_image.1 hjTop with ⟨l, _, rfl⟩
            have hnotadj : ¬ D.adj (u k) (u l) := fun hadj =>
              hjne (congrArg u (Fin.ext ((hu_adj_iff k l).1 hadj)))
            dsimp only [P, weightBiasedMarkov, Matrix.of_apply]
            simp only [hnotadj, ↓reduceIte]
          · intro h; exact (h hnxt_top).elim
        have h1_eq : 1 - P (u k) nxt = ∑ j ∈ Rest, P (u k) j := by
          have hi1 := congrFun hP1 (u k)
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
          have hsp : ∑ j : W, P (u k) j = (∑ j ∈ Top, P (u k) j) + ∑ j ∈ Rest, P (u k) j := by
            rw [← huniv, Finset.sum_union disjoint_sdiff_self_right]
          linarith
        have hP_le1 : P (u k) nxt ≤ 1 := by
          have := Finset.single_le_sum (fun j _ => hPnn (u k) j) (Finset.mem_univ nxt)
          have hi1 := congrFun hP1 (u k)
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
          linarith
        have hsq_ge : (P (u k) nxt) ^ 2 ≤ ∑ j : W, (P (u k) j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (P (u k) j)) (Finset.mem_univ nxt)
        nlinarith [hPnn (u k) nxt]
      calc ∑ i ∈ Top, p i * (1 - ∑ j : W, (P i j) ^ 2)
          ≤ ∑ i ∈ Top, p i * (2 * ∑ j ∈ Rest, P i j) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (le_of_lt (hp_pos i))
        _ = 2 * ∑ i ∈ Top, ∑ j ∈ Rest, p i * P i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by
              calc p i * (2 * ∑ j ∈ Rest, P i j) = (2 * p i) * ∑ j ∈ Rest, P i j := by ring
                _ = ∑ j ∈ Rest, (2 * p i) * P i j := Finset.mul_sum _ _ _
                _ = ∑ j ∈ Rest, 2 * (p i * P i j) := Finset.sum_congr rfl fun j _ => by ring
                _ = 2 * ∑ j ∈ Rest, p i * P i j := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ i : W, ∑ j ∈ Rest, p i * P i j := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_univ_sum_of_nonneg fun i =>
              Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hp_pos i)) (hPnn i j)
        _ = 2 * δ := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := congrFun hPp j
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
            have hcomm : ∑ i : W, p i * P i j = ∑ i : W, P i j * p i :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [hcomm, hj]
    linarith
  exact ⟨u, hu_inj, hTop_eq_u, hu_adj_iff, hE_oneSubP⟩

/-- Algebraic one-step update identity for `d_i = Q * b_i - (Q + 1)`. -/
private lemma one_step_d_eq {Q di t αi αj : ℝ}
    (hQ : Q ≠ 0) (hQ1d : Q + 1 + di ≠ 0) (hQtd : Q + t + di ≠ 0)
    (h1 : 1 - αi = Q / (Q + 1 + di))
    (h2 : αj = (1 - t) * (1 - αi) / Q) :
    Q * (1 - αj)⁻¹ - (Q + 1) = -(((Q + 1) * t + di) / (Q + t + di)) := by
  have h1mαj : 1 - αj = (Q + t + di) / (Q + 1 + di) := by
    rw [h2, h1]; field_simp [hQ, hQ1d]; ring
  rw [h1mαj, inv_div]
  field_simp [hQtd]
  ring

/-- Stationary second-moment bound `E_π d^2 ≤ (4 / 3) * (3 * δ + E_π(1 - λ))` for
`d_i = Q * (1 - λ_i X_i)⁻¹ - (Q + 1)` under the chord contraction recurrence Eq. `(A8)`. -/
private lemma twoCoeff_Ed2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} {Q δ : ℝ} (hQ3 : 3 ≤ Q)
    {X lam π : ι → ℝ} (hX : ∀ i, 0 < X i) (hOB : ∀ i, (outNbhd B i).Nonempty)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + Q * outMass B X i = 1)
    (hα_lt : ∀ i, lam i * X i < 1 / Q)
    (hb_ge1 : ∀ i, 1 ≤ (1 - lam i * X i)⁻¹)
    (hπ_pos : ∀ i, 0 < π i)
    (hPπ : (weightBiasedMarkov B X)ᵀ *ᵥ π = π)
    (hE_oneSubP : ∑ i : ι, ∑ j : ι,
        π i * weightBiasedMarkov B X i j * (1 - weightBiasedMarkov B X i j) ≤ 3 * δ) :
    ∑ i : ι, π i * (Q * (1 - lam i * X i)⁻¹ - (Q + 1)) ^ 2 ≤
      (4 / 3 : ℝ) * (3 * δ + ∑ i : ι, π i * (1 - lam i)) := by
  have hQ_pos : 0 < Q := by linarith
  let P := weightBiasedMarkov B X
  let α : ι → ℝ := fun i => lam i * X i
  let b : ι → ℝ := fun i => (1 - α i)⁻¹
  let d : ι → ℝ := fun i => Q * b i - (Q + 1)
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hOB
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  have hs_pos : ∀ i, 0 < outMass B X i := fun i => Finset.sum_pos (fun u _ => hX u) (hOB i)
  have hd_lo : ∀ i : ι, -1 ≤ d i := fun i => by dsimp only [d]; nlinarith [hb_ge1 i]
  have hstep_d : ∀ i j : ι,
      P i j * (d j) ^ 2 ≤ P i j * ((d i) ^ 2 / 4 + (1 - P i j) + (1 - lam j)) := by
    intro i j
    by_cases hadj : B.adj i j
    · have hPij_eq : P i j = X j / outMass B X i := by
        dsimp only [P, weightBiasedMarkov, Matrix.of_apply]; simp only [hadj, ↓reduceIte]
      have hPij_nn : 0 ≤ P i j := hPnn i j
      have hPij_le1 : P i j ≤ 1 := by
        have := Finset.single_le_sum (fun k _ => hPnn i k) (Finset.mem_univ j)
        have hi1 := congrFun hP1 i
        simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
        linarith
      set t : ℝ := 1 - lam j * P i j
      have ht0 : 0 ≤ t := by dsimp only [t]; nlinarith [hlam1 j, hPij_nn, hPij_le1]
      have ht1 : t ≤ 1 := by dsimp only [t]; nlinarith [hlam0 j, hPij_nn]
      have ht_le : t ≤ (1 - P i j) + (1 - lam j) := by dsimp only [t]; nlinarith [hlam1 j, hPij_le1]
      have hαj_eq : α j = lam j * P i j * (1 - α i) / Q := by
        have hs0 : outMass B X i ≠ 0 := ne_of_gt (hs_pos i)
        have h1 : Q * outMass B X i = 1 - α i := by linarith [hload i]
        dsimp only [α] at h1 ⊢
        calc lam j * X j = lam j * (X j / outMass B X i) * (Q * outMass B X i) / Q := by
              field_simp [hs0, hQ_pos.ne']
          _ = lam j * P i j * (1 - lam i * X i) / Q := by rw [← hPij_eq, h1]
      have hbi_eq : b i = (Q + 1 + d i) / Q := by dsimp only [d]; field_simp [hQ_pos.ne']; ring
      have hQtd_pos : 0 < Q + t + d i := by linarith [hd_lo i]
      have hdj_eq : d j = -(((Q + 1) * t + d i) / (Q + t + d i)) := by
        have h1mαi_eq : 1 - α i = Q / (Q + 1 + d i) := by
          have h1 : 1 - α i = (b i)⁻¹ := by dsimp only [b]; rw [inv_inv]
          rw [h1, hbi_eq, inv_div]
        have hαj' : α j = (1 - t) * (1 - α i) / Q := by rw [hαj_eq]; dsimp only [t]; ring
        exact one_step_d_eq hQ_pos.ne' (ne_of_gt (by linarith [hd_lo i])) hQtd_pos.ne' h1mαi_eq hαj'
      have hsq : (d j) ^ 2 ≤ (d i) ^ 2 / 4 + t := by
        rw [hdj_eq, neg_sq]; exact chord_contraction_ineq hQ3 (hd_lo i) ht0 ht1
      exact mul_le_mul_of_nonneg_left (by linarith) hPij_nn
    · have hP0 : P i j = 0 := by
        dsimp only [P, weightBiasedMarkov, Matrix.of_apply]; simp only [hadj, ↓reduceIte]
      rw [hP0, zero_mul, zero_mul]
  set Ed2 : ℝ := ∑ i : ι, π i * (d i) ^ 2
  set Elam : ℝ := ∑ i : ι, π i * (1 - lam i)
  have hsum : ∑ i : ι, ∑ j : ι, π i * (P i j * (d j) ^ 2) ≤
      ∑ i : ι, ∑ j : ι, π i * (P i j * ((d i) ^ 2 / 4 + (1 - P i j) + (1 - lam j))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hstep_d i j) (le_of_lt (hπ_pos i))
  have hlhs : ∑ i : ι, ∑ j : ι, π i * (P i j * (d j) ^ 2) = Ed2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun hPπ j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
    calc ∑ i : ι, π i * (P i j * (d j) ^ 2)
        = (∑ i : ι, P i j * π i) * (d j) ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = π j * (d j) ^ 2 := by rw [hj]
  have hrhs : ∑ i : ι, ∑ j : ι, π i * (P i j * ((d i) ^ 2 / 4 + (1 - P i j) + (1 - lam j))) =
      Ed2 / 4 + (∑ i : ι, ∑ j : ι, π i * P i j * (1 - P i j)) + Elam := by
    have hrew : ∀ i j : ι,
        π i * (P i j * ((d i) ^ 2 / 4 + (1 - P i j) + (1 - lam j))) =
        (π i * (d i) ^ 2 / 4) * P i j + π i * P i j * (1 - P i j) +
        (π i * P i j) * (1 - lam j) := fun _ _ => by ring
    simp_rw [hrew, Finset.sum_add_distrib]
    have hA : ∑ i : ι, ∑ j : ι, (π i * (d i) ^ 2 / 4) * P i j = Ed2 / 4 := by
      have hr : ∀ i : ι, ∑ j : ι, (π i * (d i) ^ 2 / 4) * P i j = π i * (d i) ^ 2 / 4 := fun i => by
        rw [← Finset.mul_sum]
        have hi1 := congrFun hP1 i
        simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
        rw [hi1, mul_one]
      simp_rw [hr, ← Finset.sum_div]; rfl
    have hC : ∑ i : ι, ∑ j : ι, (π i * P i j) * (1 - lam j) = Elam := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrFun hPπ j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      calc ∑ i : ι, (π i * P i j) * (1 - lam j)
          = (∑ i : ι, P i j * π i) * (1 - lam j) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = π j * (1 - lam j) := by rw [hj]
    rw [hA, hC]
  rw [hlhs, hrhs] at hsum
  have _ := hα_lt
  linarith

/-- **Two-Coefficient `(λ, λ')` Base-Walk Stationary Concentration (`q ≥ 3`):**
For any `q ≥ 3`, nontrivial strongly connected `QFree(q)` base `B`, positive fiber masses `X > 0`,
coefficients `0 < λ i ≤ 1` and `λ' i ≤ 1` with `α i = λ i * X i`, `α i + q * outMass B X i = 1`,
`b i = (1 - α i)⁻¹`, quantitative reset slack `(4 / 15) * (1 - λ i) ≤ (b i)^2 * (1 - λ' i)` (strict
whenever `λ i < 1`), stationary probability `π` of `weightBiasedMarkov B X`, and
`z i = π i * b i / ∑ j, π j * b j`:
1. `((q : ℝ) + 1) * ∑ i, (z i)^2 * λ' i ≤ 1`;
2. Equality forces `|ι| = q + 1`, `∀ i, λ i = 1`, `∀ i, λ' i = 1`, `∀ i, X i = 1 / (q + 1)`,
   `∀ i, z i = 1 / (q + 1)`, and `B ≃ C_{q+1}`. -/
theorem twoCoeff_qStep_stationary_concentration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} {q : ℕ} (hq : 3 ≤ q) (hcard : 2 ≤ Fintype.card ι)
    (hSC : B.IsStronglyConnected) (hQ : QFree B q)
    {X lam lam' π : ι → ℝ} (hX : ∀ i, 0 < X i)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hlam'0 : ∀ i, 0 ≤ lam' i) (hlam'1 : ∀ i, lam' i ≤ 1)
    (hload : ∀ i, lam i * X i + (q : ℝ) * outMass B X i = 1)
    (hslack : ∀ i, (4 / 15 : ℝ) * (1 - lam i) ≤ ((1 - lam i * X i)⁻¹) ^ 2 * (1 - lam' i))
    (hslack_strict : ∀ i, lam i < 1 →
      (4 / 15 : ℝ) * (1 - lam i) < ((1 - lam i * X i)⁻¹) ^ 2 * (1 - lam' i))
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : ι, π i = 1)
    (hPπ : (weightBiasedMarkov B X)ᵀ *ᵥ π = π) :
    let b : ι → ℝ := fun i => (1 - lam i * X i)⁻¹
    let z : ι → ℝ := fun i => π i * b i / ∑ j : ι, π j * b j
    (((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i ≤ 1) ∧
    (((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i = 1 →
      Fintype.card ι = q + 1 ∧ (∀ i : ι, lam i = 1) ∧ (∀ i : ι, lam' i = 1) ∧
      (∀ i : ι, X i = 1 / ((q : ℝ) + 1)) ∧ (∀ i : ι, z i = 1 / ((q : ℝ) + 1)) ∧
      ∃ e : Fin (q + 1) ≃ ι, ∀ a b : Fin (q + 1), B.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1)) := by
  dsimp only
  set Q : ℝ := (q : ℝ)
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ_pos : 0 < Q := by linarith
  have hQm1_pos : 0 < Q - 1 := by linarith
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hQ2_pos : 0 < Q + 2 := by linarith
  let P := weightBiasedMarkov B X
  let α : ι → ℝ := fun i => lam i * X i
  let b : ι → ℝ := fun i => (1 - α i)⁻¹
  let Eb : ℝ := ∑ j : ι, π j * b j
  let z : ι → ℝ := fun i => π i * b i / Eb
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hO, hI⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hO
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  have hs_pos : ∀ i, 0 < outMass B X i := fun i => Finset.sum_pos (fun u _ => hX u) (hO i)
  have hX_le : ∀ i, X i < 1 / Q := fun i => by
    obtain ⟨k, hk⟩ := hI i
    have hle : X i ≤ outMass B X k :=
      Finset.single_le_sum (fun u _ => le_of_lt (hX u)) (mem_outNbhd.2 (mem_inNbhd.1 hk))
    have hαk : 0 < α k := mul_pos (hlam0 k) (hX k)
    have hQX : Q * X i < 1 := by nlinarith [hload k]
    exact (lt_div_iff₀' hQ_pos).2 hQX
  have hα_bnds : ∀ i, 0 < α i ∧ α i < 1 / Q := fun i =>
    ⟨mul_pos (hlam0 i) (hX i),
     lt_of_le_of_lt (mul_le_of_le_one_left (le_of_lt (hX i)) (hlam1 i)) (hX_le i)⟩
  have hb_bnds : ∀ i, 1 ≤ b i ∧ b i ≤ Q / (Q - 1) := fun i => by
    have h1 : (Q - 1) / Q ≤ 1 - α i := by
      have hsub : (Q - 1) / Q = 1 - 1 / Q := by field_simp [hQ_pos.ne']
      linarith [(hα_bnds i).2]
    have h2 : 1 - α i ≤ 1 := by linarith [(hα_bnds i).1]
    have hpos : 0 < 1 - α i := lt_of_lt_of_le (div_pos hQm1_pos hQ_pos) h1
    refine ⟨(one_le_inv₀ hpos).mpr h2, ?_⟩
    rw [inv_le_comm₀ hpos (div_pos hQ_pos hQm1_pos), inv_div]
    exact h1
  have hEb_ge1 : 1 ≤ Eb := by
    calc (1 : ℝ) = ∑ i : ι, π i * 1 := by simp [hπ_sum]
      _ ≤ ∑ i : ι, π i * b i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb_bnds i).1 (le_of_lt (hπ_pos i))
  have hEb_pos : 0 < Eb := lt_of_lt_of_le zero_lt_one hEb_ge1
  obtain ⟨hπ_le_inv, hcard_ge⟩ := qStep_stationary_prob_le_inv_succ hQ hPnn hP1
    (fun i j hij => (weightBiasedMarkov_pos_iff hX hO i j).1 hij)
    (fun i => le_of_lt (hπ_pos i)) hπ_sum hPπ
  have hQ1π_le1 : ∀ v : ι, (Q + 1) * π v ≤ 1 := fun v =>
    (le_div_iff₀' hQ1_pos).1 (hπ_le_inv v)
  -- Variance reformulation (Eq. `(A6)`): `Eb^2 * (1 - (Q + 1) * ∑ z_i^2 λ'_i) = D_* - Var_π b`
  let Dstar : ℝ := ∑ i : ι, π i * (b i) ^ 2 * (1 - (Q + 1) * lam' i * π i)
  let Var_b : ℝ := ∑ i : ι, π i * (b i - Eb) ^ 2
  have hVar_eq : Var_b = (∑ i : ι, π i * (b i) ^ 2) - Eb ^ 2 := by
    have hrew : ∀ i : ι, π i * (b i - Eb) ^ 2 = π i * (b i) ^ 2 - 2 * Eb * (π i * b i) + Eb ^ 2 * π i :=
      fun _ => by ring
    dsimp only [Var_b]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum]
    change (∑ i, π i * (b i) ^ 2) - 2 * Eb * Eb + Eb ^ 2 * 1 = _
    ring
  have hkey_id : Eb ^ 2 * (1 - (Q + 1) * ∑ i : ι, (z i) ^ 2 * lam' i) = Dstar - Var_b := by
    have hsum_z : Eb ^ 2 * ∑ i : ι, (z i) ^ 2 * lam' i =
        ∑ i : ι, (π i) ^ 2 * (b i) ^ 2 * lam' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z]
      field_simp [ne_of_gt hEb_pos]
    have hD_eq : Dstar = (∑ i : ι, π i * (b i) ^ 2) -
        (Q + 1) * ∑ i : ι, (π i) ^ 2 * (b i) ^ 2 * lam' i := by
      dsimp only [Dstar]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Eb ^ 2) (Q + 1), mul_assoc, hsum_z, hD_eq, hVar_eq]
    ring
  -- Sort `ι` in descending order of `π` to extract top `q + 1` vertices `Top`
  set n : ℕ := Fintype.card ι
  let e₀ : ι ≃ Fin n := Fintype.equivFin ι
  let rel : ι → ι → Prop := fun u v => π v < π u ∨ (π v = π u ∧ e₀ u ≤ e₀ v)
  have : Std.Total rel := ⟨fun u v => by
    rcases lt_trichotomy (π v) (π u) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (e₀ u) (e₀ v) with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · exact Or.inr (Or.inl hgt)⟩
  have : Std.Antisymm rel := ⟨fun u v huv hvu => by
    rcases huv with hlt | ⟨heq, hle⟩
    · rcases hvu with hgt | ⟨_, _⟩ <;> linarith
    · rcases hvu with hgt | ⟨_, hge⟩
      · linarith
      · exact e₀.injective (le_antisymm hle hge)⟩
  have : IsTrans ι rel := ⟨fun u v w huv hvw => by
    rcases huv with h1 | ⟨e1, l1⟩ <;> rcases hvw with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2.symm ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩⟩
  let l : List ι := Finset.univ.sort rel
  have hl_perm : l.Perm Finset.univ.toList := Finset.sort_perm_toList Finset.univ rel
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hl_len : l.length = n := by
    rw [hl_perm.length_eq, Finset.length_toList, Finset.card_univ]
  have hl_sorted : l.Pairwise rel := Finset.pairwise_sort Finset.univ rel
  let fV : Fin n → ι := fun k => l[k.val]'(by omega)
  have hfV_inj : Function.Injective fV := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).1 hab)
  have hfV_bij : Function.Bijective fV :=
    (Fintype.bijective_iff_injective_and_card fV).2 ⟨hfV_inj, by simp [n]⟩
  let eOrd : Fin n ≃ ι := Equiv.ofBijective fV hfV_bij
  have hπ_desc : ∀ a b : Fin n, a ≤ b → π (eOrd b) ≤ π (eOrd a) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rcases List.pairwise_iff_getElem.1 hl_sorted a.val b.val (by omega) (by omega) hlt with
        hlt' | ⟨heq', _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq'
  let Top : Finset ι :=
    (Finset.univ : Finset (Fin (q + 1))).image (fun k => eOrd ⟨k.val, by omega⟩)
  let Rest : Finset ι := Finset.univ \ Top
  have hTop_card : Top.card = q + 1 := by
    dsimp only [Top]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (eOrd.injective hab))
  set a_min : ℝ := π (eOrd ⟨q, by omega⟩)
  set δ : ℝ := ∑ i ∈ Rest, π i
  set Elam : ℝ := ∑ i : ι, π i * (1 - lam i)
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun i _ => le_of_lt (hπ_pos i)
  have hElam_nn : 0 ≤ Elam :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hπ_pos i)) (by linarith [hlam1 i])
  have hTop_ge : ∀ i ∈ Top, a_min ≤ π i := fun i hi => by
    rcases Finset.mem_image.1 hi with ⟨k, _, rfl⟩
    exact hπ_desc ⟨k.val, by omega⟩ ⟨q, by omega⟩ (show k.val ≤ q by omega)
  have hRest_le : ∀ i ∈ Rest, π i ≤ a_min := fun i hi => by
    have hi_not : i ∉ Top := (Finset.mem_sdiff.1 hi).2
    let idx := eOrd.symm i
    have hge_q1 : q + 1 ≤ idx.val := by
      by_contra hlt
      exact hi_not (Finset.mem_image.2 ⟨⟨idx.val, by omega⟩, Finset.mem_univ _, by
        have : (⟨idx.val, by omega⟩ : Fin n) = idx := Fin.eta idx idx.isLt
        rw [this]; exact eOrd.apply_symm_apply i⟩)
    simpa [idx] using hπ_desc ⟨q, by omega⟩ idx (show q ≤ idx.val by omega)
  have hTop_sum : ∑ i ∈ Top, π i = 1 - δ := by
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have h := Finset.sum_union (f := π) (disjoint_sdiff_self_right : Disjoint Top (Finset.univ \ Top))
    change ∑ i ∈ Top ∪ Rest, π i = (∑ i ∈ Top, π i) + δ at h
    rw [huniv, hπ_sum] at h
    linarith
  -- Eq. `(A7)`: `δ ≤ Dstar` AND `(4 / 15) * Elam ≤ Dstar` (strict if any `lam i < 1`)
  have hD_ge_δ : δ ≤ Dstar := by
    have hstep1 : ∑ i : ι, π i * (1 - (Q + 1) * π i) ≤ Dstar := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : 1 - (Q + 1) * π i ≤ 1 - (Q + 1) * lam' i * π i := by
        have hnn : 0 ≤ (Q + 1) * π i * (1 - lam' i) :=
          mul_nonneg (mul_nonneg (le_of_lt hQ1_pos) (le_of_lt (hπ_pos i))) (by linarith [hlam'1 i])
        linarith
      have h2 : 0 ≤ 1 - (Q + 1) * π i := by linarith [hQ1π_le1 i]
      have h3 : 1 ≤ (b i) ^ 2 := by nlinarith [(hb_bnds i).1]
      calc π i * (1 - (Q + 1) * π i)
          = π i * 1 * (1 - (Q + 1) * π i) := by ring
        _ ≤ π i * (b i) ^ 2 * (1 - (Q + 1) * π i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (le_of_lt (hπ_pos i))) h2
        _ ≤ π i * (b i) ^ 2 * (1 - (Q + 1) * lam' i * π i) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt (hπ_pos i)) (sq_nonneg _))
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have hsplit : ∑ i : ι, π i * (1 - (Q + 1) * π i) =
        (∑ i ∈ Top, π i * (1 - (Q + 1) * π i)) + ∑ i ∈ Rest, π i * (1 - (Q + 1) * π i) := by
      rw [← huniv, Finset.sum_union disjoint_sdiff_self_right]
    have hTop_lb : (Q + 1) * a_min * δ ≤ ∑ i ∈ Top, π i * (1 - (Q + 1) * π i) := by
      calc (Q + 1) * a_min * δ
          = a_min * ((Top.card : ℝ) - (Q + 1) * (1 - δ)) := by
              rw [hTop_card]; push_cast; ring
        _ = a_min * ∑ i ∈ Top, (1 - (Q + 1) * π i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
              hTop_sum]
        _ = ∑ i ∈ Top, a_min * (1 - (Q + 1) * π i) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Top, π i * (1 - (Q + 1) * π i) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (hTop_ge i hi) (by linarith [hQ1π_le1 i])
    have hRest_lb : (1 - (Q + 1) * a_min) * δ ≤ ∑ i ∈ Rest, π i * (1 - (Q + 1) * π i) := by
      calc (1 - (Q + 1) * a_min) * δ = ∑ i ∈ Rest, π i * (1 - (Q + 1) * a_min) := by
            dsimp only [δ]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Rest, π i * (1 - (Q + 1) * π i) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (by nlinarith [hRest_le i hi]) (le_of_lt (hπ_pos i))
    linarith
  have hD_ge_lam' : ∑ i : ι, π i * (b i) ^ 2 * (1 - lam' i) ≤ Dstar := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 1 - lam' i ≤ 1 - (Q + 1) * lam' i * π i := by
      have h1m : 0 ≤ 1 - (Q + 1) * π i := by linarith [hQ1π_le1 i]
      nlinarith [hlam'0 i]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt (hπ_pos i)) (sq_nonneg _))
  have hD_ge_Elam : (4 / 15 : ℝ) * Elam ≤ Dstar := by
    calc (4 / 15 : ℝ) * Elam = ∑ i : ι, π i * ((4 / 15 : ℝ) * (1 - lam i)) := by
            dsimp only [Elam]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : ι, π i * ((b i) ^ 2 * (1 - lam' i)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hslack i) (le_of_lt (hπ_pos i))
      _ = ∑ i : ι, π i * (b i) ^ 2 * (1 - lam' i) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ ≤ Dstar := hD_ge_lam'
  have hD_gt_Elam_of_lt : (∃ i : ι, lam i < 1) → (4 / 15 : ℝ) * Elam < Dstar := by
    rintro ⟨i₀, hi₀⟩
    have hlt : ∑ i : ι, π i * ((4 / 15 : ℝ) * (1 - lam i)) <
        ∑ i : ι, π i * ((b i) ^ 2 * (1 - lam' i)) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hslack i) (le_of_lt (hπ_pos i)))
        ⟨i₀, Finset.mem_univ i₀,
          mul_lt_mul_of_pos_left (hslack_strict i₀ hi₀) (hπ_pos i₀)⟩
    have h1 : (4 / 15 : ℝ) * Elam = ∑ i : ι, π i * ((4 / 15 : ℝ) * (1 - lam i)) := by
      dsimp only [Elam]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : ι, π i * ((b i) ^ 2 * (1 - lam' i)) =
        ∑ i : ι, π i * (b i) ^ 2 * (1 - lam' i) :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Squared-deviation upper bound for variance
  have hVar_le_sq : ∀ a : ℝ, Var_b ≤ ∑ i : ι, π i * (b i - a) ^ 2 := fun a => by
    have hrew : ∑ i : ι, π i * (b i - a) ^ 2 = Var_b + (Eb - a) ^ 2 := by
      have hpt : ∀ i : ι, π i * (b i - a) ^ 2 =
          π i * (b i - Eb) ^ 2 + 2 * (Eb - a) * (π i * (b i - Eb)) + (Eb - a) ^ 2 * π i :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hπ_sum]
      have h0 : ∑ i : ι, π i * (b i - Eb) = 0 := by
        have h1 : ∀ i : ι, π i * (b i - Eb) = π i * b i - Eb * π i := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum]
        change Eb - Eb * 1 = 0; ring
      rw [h0]; ring
    nlinarith [sq_nonneg (Eb - a)]
  -- Case split on `δ ≥ 1 / (Q + 2)` vs `δ < 1 / (Q + 2)`
  by_cases hδ_big : 1 / (Q + 2) ≤ δ
  · have hVar_lt : Var_b < Dstar := by
      let mid : ℝ := (2 * Q - 1) / (2 * (Q - 1))
      have hpop : Var_b ≤ 1 / (4 * (Q - 1) ^ 2) := by
        calc Var_b ≤ ∑ i : ι, π i * (b i - mid) ^ 2 := hVar_le_sq mid
          _ ≤ ∑ i : ι, π i * (1 / (4 * (Q - 1) ^ 2)) := Finset.sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hπ_pos i))
              have hlo : 1 ≤ b i := (hb_bnds i).1
              have hhi : b i ≤ Q / (Q - 1) := (hb_bnds i).2
              have hdiff : 0 ≤ (b i - 1) * (Q / (Q - 1) - b i) :=
                mul_nonneg (by linarith) (by linarith)
              have hid : 1 / (4 * (Q - 1) ^ 2) - (b i - mid) ^ 2 =
                  (b i - 1) * (Q / (Q - 1) - b i) := by
                dsimp only [mid]; field_simp [hQm1_pos.ne']; ring
              linarith
          _ = 1 / (4 * (Q - 1) ^ 2) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
      have hgap : 1 / (4 * (Q - 1) ^ 2) < 1 / (Q + 2) := by
        rw [div_lt_div_iff₀ (by positivity) hQ2_pos]
        have : 4 * (Q - 1) ^ 2 - (Q + 2) = (Q - 3) * (4 * Q + 3) + 11 := by ring
        nlinarith
      linarith
    have hlt : (Q + 1) * ∑ i : ι, (z i) ^ 2 * lam' i < 1 := by
      have hpos : 0 < Eb ^ 2 := sq_pos_of_pos hEb_pos
      nlinarith
    exact ⟨le_of_lt hlt, fun heq => by linarith⟩
  · have hδ_lt : δ < 1 / (Q + 2) := lt_of_not_ge hδ_big
    obtain ⟨u, hu_inj, hTop_eq_u, hu_adj_iff, hE_oneSubP⟩ :=
      qStep_escape_bound' (by omega) hQ hX hO hπ_pos hπ_sum hPπ hTop_card hδ_lt
    -- `d_i = Q * b_i - (Q + 1)` and stationary expectation bound `E_π d^2 ≤ (4 / 3) * (3 * δ + Elam)`
    let d : ι → ℝ := fun i => Q * b i - (Q + 1)
    set Ed2 : ℝ := ∑ i : ι, π i * (d i) ^ 2
    have hEd2_le : Ed2 ≤ (4 / 3 : ℝ) * (3 * δ + Elam) :=
      twoCoeff_Ed2_le hQ3 hX hO hlam0 hlam1 hload (fun i => (hα_bnds i).2)
        (fun i => (hb_bnds i).1) hπ_pos hPπ hE_oneSubP
    have hVar_le_Ed2 : Var_b ≤ Ed2 / Q ^ 2 := by
      have h1 := hVar_le_sq ((Q + 1) / Q)
      have h2 : ∑ i : ι, π i * (b i - (Q + 1) / Q) ^ 2 = Ed2 / Q ^ 2 := by
        dsimp only [Ed2, d]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : b i - (Q + 1) / Q = (Q * b i - (Q + 1)) / Q := by
          rw [sub_div, mul_div_cancel_left₀ _ hQ_pos.ne']
        rw [hsub, div_pow, mul_div_assoc]
      linarith only [h1, h2]
    have hVar_comb : Var_b ≤ (4 / 9 : ℝ) * δ + (5 / 9 : ℝ) * ((4 / 15 : ℝ) * Elam) := by
      have hQ2_ge9 : (9 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ3]
      have hinv_le : 4 / (3 * Q ^ 2) ≤ 4 / 27 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 27)]
        linarith only [hQ2_ge9]
      have hEd2_div : Ed2 / Q ^ 2 ≤ (4 / (3 * Q ^ 2)) * (3 * δ + Elam) := by
        have h := div_le_div_of_nonneg_right hEd2_le (sq_nonneg Q)
        have heq : (4 / 3 : ℝ) * (3 * δ + Elam) / Q ^ 2 = (4 / (3 * Q ^ 2)) * (3 * δ + Elam) := by
          ring
        linarith only [h, heq]
      have hmono : (4 / (3 * Q ^ 2)) * (3 * δ + Elam) ≤ (4 / 27 : ℝ) * (3 * δ + Elam) :=
        mul_le_mul_of_nonneg_right hinv_le (by linarith only [hδ_nn, hElam_nn])
      have hrew : (4 / 27 : ℝ) * (3 * δ + Elam) =
          (4 / 9 : ℝ) * δ + (5 / 9 : ℝ) * ((4 / 15 : ℝ) * Elam) := by ring
      linarith only [hVar_le_Ed2, hEd2_div, hmono, hrew]
    have hVar_le_D : Var_b ≤ Dstar := by linarith only [hVar_comb, hD_ge_δ, hD_ge_Elam]
    have hmain : (Q + 1) * ∑ i : ι, (z i) ^ 2 * lam' i ≤ 1 := by
      have h0 : 0 ≤ Eb ^ 2 * (1 - (Q + 1) * ∑ i : ι, (z i) ^ 2 * lam' i) := by
        linarith only [hkey_id, hVar_le_D]
      have h1 : 0 ≤ 1 - (Q + 1) * ∑ i : ι, (z i) ^ 2 * lam' i :=
        nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos hEb_pos)
      linarith only [h1]
    refine ⟨hmain, fun heq => ?_⟩
    -- Equality forces `Var_b = Dstar`, hence `∀ i, lam i = 1`, `δ = 0`, `B ≃ C_{q+1}`, `X ≡ 1/(q+1)`
    have hVD : Var_b = Dstar := by
      have h0 : Dstar - Var_b = 0 := by rw [← hkey_id, heq, sub_self, mul_zero]
      linarith only [h0]
    have hlam_all1 : ∀ i : ι, lam i = 1 := by
      intro i
      by_contra hne
      have hlt : lam i < 1 := lt_of_le_of_ne (hlam1 i) hne
      have hD_strict : (4 / 15 : ℝ) * Elam < Dstar := hD_gt_Elam_of_lt ⟨i, hlt⟩
      linarith only [hD_ge_δ, hD_strict, hVar_comb, hVD]
    have hElam0 : Elam = 0 := by
      dsimp only [Elam]
      exact Finset.sum_eq_zero fun i _ => by rw [hlam_all1 i, sub_self, mul_zero]
    have hδ0 : δ = 0 := by
      by_contra hne
      have hpos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hne)
      rw [hElam0, mul_zero, mul_zero, add_zero] at hVar_comb
      linarith only [hD_ge_δ, hVar_comb, hVD, hpos]
    have hRest_emp : Rest = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos : 0 < δ := Finset.sum_pos (fun i _ => hπ_pos i) ⟨v, hv⟩
      linarith
    have hTop_univ : Top = Finset.univ := by
      have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
      simpa [hRest_emp] using huniv
    have hcard_eq : Fintype.card ι = q + 1 := by
      rw [← Finset.card_univ, ← hTop_univ, hTop_card]
    have hEd2_0 : Ed2 = 0 := by
      have hEd2_nn : 0 ≤ Ed2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hπ_pos i)) (sq_nonneg _)
      rw [hδ0, hElam0] at hEd2_le
      linarith
    have hd_all0 : ∀ i : ι, d i = 0 := fun i => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hπ_pos j)) (sq_nonneg (d j)))).1 hEd2_0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hterm0).resolve_left (ne_of_gt (hπ_pos i)))
    have hX_all : ∀ i : ι, X i = 1 / (Q + 1) := fun i => by
      have hdi := hd_all0 i
      dsimp only [d, b, α] at hdi
      rw [hlam_all1 i, one_mul] at hdi
      have h1mX_pos : 0 < 1 - X i := by
        have : 1 / Q ≤ 1 / 3 := by rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]; linarith
        linarith [hX_le i]
      have h1mX_eq : 1 - X i = Q / (Q + 1) := by
        have hmul := congrArg ((1 - X i) * ·) hdi
        have h1 : Q = (1 - X i) * (Q + 1) := by
          field_simp [h1mX_pos.ne'] at hmul
          linarith
        field_simp [hQ1_pos.ne']
        linarith
      have hmul2 := congrArg ((Q + 1) * ·) h1mX_eq
      field_simp [hQ1_pos.ne'] at hmul2 ⊢
      linarith
    have hDstar0 : Dstar = 0 := by
      have hVar_nn : 0 ≤ Var_b :=
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hπ_pos i)) (sq_nonneg _)
      rw [hδ0, hElam0] at hVar_comb
      linarith
    have hlam'_all1 : ∀ i : ι, lam' i = 1 := fun i => by
      have hsum0 : ∑ j : ι, π j * (b j) ^ 2 * (1 - lam' j) = 0 := by
        have hnn : 0 ≤ ∑ j : ι, π j * (b j) ^ 2 * (1 - lam' j) :=
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (le_of_lt (hπ_pos j)) (sq_nonneg _)) (by linarith [hlam'1 j])
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hπ_pos j)) (sq_nonneg (b j)))
          (by linarith [hlam'1 j]))).1 hsum0 i (Finset.mem_univ i)
      have hpos_pb : 0 < π i * (b i) ^ 2 :=
        mul_pos (hπ_pos i) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hb_bnds i).1))
      have h1 : 1 - lam' i = 0 := (mul_eq_zero.1 hterm0).resolve_left (ne_of_gt hpos_pb)
      linarith
    have hπ_all : ∀ i : ι, π i = 1 / (Q + 1) := fun i => by
      have hsum1 : ∑ j : ι, (1 / (Q + 1) - π j) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_eq, hπ_sum]
        push_cast
        field_simp [hQ1_pos.ne']
        ring
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        by linarith [hπ_le_inv j])).1 hsum1 i (Finset.mem_univ i)
      linarith
    have hz_all : ∀ i : ι, z i = 1 / (Q + 1) := fun i => by
      have hb_const : ∀ j : ι, b j = (Q + 1) / Q := fun j => by
        have hdj := hd_all0 j; dsimp only [d] at hdj
        field_simp [hQ_pos.ne']; linarith
      have hEb_eq : Eb = (Q + 1) / Q := by
        dsimp only [Eb]
        calc ∑ j : ι, π j * b j = ∑ j : ι, π j * ((Q + 1) / Q) :=
                Finset.sum_congr rfl fun j _ => by rw [hb_const j]
          _ = (∑ j : ι, π j) * ((Q + 1) / Q) := (Finset.sum_mul _ _ _).symm
          _ = (Q + 1) / Q := by rw [hπ_sum, one_mul]
      dsimp only [z]
      rw [hπ_all i, hb_const i, hEb_eq]
      field_simp [hQ_pos.ne', hQ1_pos.ne']
    have hu_bij : Function.Bijective u :=
      (Fintype.bijective_iff_injective_and_card u).2 ⟨hu_inj, by rw [Fintype.card_fin, hcard_eq]⟩
    exact ⟨hcard_eq, hlam_all1, hlam'_all1, hX_all, hz_all, Equiv.ofBijective u hu_bij, hu_adj_iff⟩

/-- **Exact Block Decomposition of `stationaryQuad` on Lexicographic Substitutions:**
For ANY finite digraph `B` on `ι`, nonempty finite fibers `F i` on `α i`, real parameter `q`, and
positive vector `m` on `Σ i, α i`, setting fiber totals `z i = ∑ u, m ⟨i, u⟩` and conditional fiber
laws `μ_i u = m ⟨i, u⟩ / z i`:
`stationaryQuad (B.lex F) q m = ∑ i, (z i)^2 * stationaryQuad (F i) q μ_i + q * ∑_{i → j in B} z i * z j`. -/
theorem lex_stationaryQuad_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (F : ∀ i, Digraph (α i)) (q : ℝ)
    {m : (Σ i, α i) → ℝ} (hm_pos : ∀ v, 0 < m v) :
    let z : ι → ℝ := fun i => ∑ u : α i, m ⟨i, u⟩
    let μ : ∀ i : ι, α i → ℝ := fun i u => m ⟨i, u⟩ / z i
    stationaryQuad (B.lex F) q m =
      (∑ i : ι, (z i) ^ 2 * stationaryQuad (F i) q (μ i)) +
      q * ∑ i : ι, ∑ j : ι, if B.adj i j then z i * z j else 0 := by
  dsimp only
  let D := B.lex F
  let z : ι → ℝ := fun i => ∑ u : α i, m ⟨i, u⟩
  let μ : ∀ i : ι, α i → ℝ := fun i u => m ⟨i, u⟩ / z i
  have hz_pos : ∀ i : ι, 0 < z i := fun i =>
    Finset.sum_pos (fun u _ => hm_pos ⟨i, u⟩) Finset.univ_nonempty
  unfold stationaryQuad
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  have hblock : ∀ i : ι,
      ∑ u : α i, ∑ j : ι, ∑ v : α j, m ⟨i, u⟩ * loadMatrix D q ⟨i, u⟩ ⟨j, v⟩ * m ⟨j, v⟩ =
      (z i) ^ 2 * stationaryQuad (F i) q (μ i) +
      q * ∑ j : ι, if B.adj i j then z i * z j else 0 := by
    intro i
    rw [Finset.sum_comm]
    have hpair : ∀ j : ι,
        ∑ u : α i, ∑ v : α j, m ⟨i, u⟩ * loadMatrix D q ⟨i, u⟩ ⟨j, v⟩ * m ⟨j, v⟩ =
        (if j = i then (z i) ^ 2 * stationaryQuad (F i) q (μ i) else 0) +
        q * (if B.adj i j then z i * z j else 0) := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, B.loopless j, mul_zero, add_zero]
        unfold stationaryQuad
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hM_eq : loadMatrix D q ⟨j, u⟩ ⟨j, v⟩ = loadMatrix (F j) q u v := by
          rw [loadMatrix_apply, loadMatrix_apply]
          have heq : (⟨j, u⟩ : Σ k, α k) = ⟨j, v⟩ ↔ u = v := by simp
          have hadj : D.adj ⟨j, u⟩ ⟨j, v⟩ ↔ (F j).adj u v := by
            change (B.adj j j ∨ ∃ h : j = j, (F j).adj (h ▸ u) v) ↔ (F j).adj u v
            simp [B.loopless j]
          simp only [heq, hadj]
        rw [hM_eq]
        dsimp only [μ]
        have hz0 : z j ≠ 0 := ne_of_gt (hz_pos j)
        field_simp [hz0]
      · simp only [hji, ↓reduceIte, zero_add]
        have hne_sig : ∀ (u : α i) (v : α j), (⟨i, u⟩ : Σ k, α k) ≠ ⟨j, v⟩ := fun u v h =>
          hji (congrArg Sigma.fst h).symm
        have hadj : ∀ (u : α i) (v : α j), D.adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := fun u v => by
          change (B.adj i j ∨ ∃ h : i = j, (F j).adj (h ▸ u) v) ↔ B.adj i j
          simp [Ne.symm hji]
        by_cases hB : B.adj i j
        · simp only [hB, ↓reduceIte]
          have hterm : ∀ (u : α i) (v : α j),
              m ⟨i, u⟩ * loadMatrix D q ⟨i, u⟩ ⟨j, v⟩ * m ⟨j, v⟩ =
              q * (m ⟨i, u⟩ * m ⟨j, v⟩) := fun u v => by
            rw [loadMatrix_apply]
            simp only [hne_sig u v, (hadj u v).mpr hB, ↓reduceIte]
            ring
          calc ∑ u : α i, ∑ v : α j, m ⟨i, u⟩ * loadMatrix D q ⟨i, u⟩ ⟨j, v⟩ * m ⟨j, v⟩
              = ∑ u : α i, ∑ v : α j, q * (m ⟨i, u⟩ * m ⟨j, v⟩) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
            _ = q * (z i * z j) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        · simp only [hB, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          rw [loadMatrix_apply]
          simp only [hne_sig u v, mt (hadj u v).mp hB, ↓reduceIte]
          ring
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.mul_sum]
    simp
  change ∑ i : ι, ∑ u : α i, ∑ j : ι, ∑ v : α j,
      m ⟨i, u⟩ * loadMatrix D q ⟨i, u⟩ ⟨j, v⟩ * m ⟨j, v⟩ = _
  simp_rw [hblock, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- **All-`q ≥ 3` Irregular-Fiber Substitution Stationary Concentration Theorem (Eq. `(A3)`):**
For EVERY integer `q ≥ 3`, EVERY strongly connected `QFree(q)` base `B` (`|ι| ≥ 2`), and ARBITRARY
nonempty finite `QFree(q)` fibers `F_i` (NO regularity, NO density threshold!) such that on the
lexicographic composition `D = B.lex F` with exact load `loadMatrix D q *ᵥ x = 1` (`x > 0`) and
positive stationary distribution `m` of `secondMarkov D q x`, each fiber `F_i` admits a stationary
probability `ψ_i` of its internal load chain `A_i = secondMarkov (F i) q y_i` satisfying
`stationaryQuad (F i) q ψ_i ≤ 1`:
1. `((q : ℝ) + 1) * ∑ i : ι, (z i)^2 * λ'_i ≤ 1`, where `z i = ∑ u, m ⟨i, u⟩` and
   `λ'_i = stationaryQuad (F i) q (fun u => m ⟨i, u⟩ / z i)`;
2. Equality `((q : ℝ) + 1) * ∑ i, (z i)^2 * λ'_i = 1` holds **if and only if** every fiber has
   unit internal total load (`σ_i = 1`) and `B` is isomorphic to the directed `(q + 1)`-cycle `C_{q+1}`
   (which also forces `z i = 1 / (q + 1)` and `λ'_i = 1` for every `i`). -/
theorem irregular_fiber_stationary_concentration
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} {q : ℕ} (hq : 3 ≤ q) (hcardB : 2 ≤ Fintype.card ι)
    (hSCB : B.IsStronglyConnected) (hQB : QFree B q)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {F : ∀ i, Digraph (α i)} (_hQF : ∀ i, QFree (F i) q)
    {x m : (Σ i, α i) → ℝ} (hx : ∀ v, 0 < x v)
    (hload : loadMatrix (B.lex F) (q : ℝ) *ᵥ x = fun _ => 1)
    (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1)
    (hLm : (secondMarkov (B.lex F) (q : ℝ) x)ᵀ *ᵥ m = m)
    (hfib : ∀ i : ι,
      let X : ι → ℝ := fun j => ∑ u : α j, x ⟨j, u⟩
      let α_i : ℝ := 1 - (q : ℝ) * outMass B X i
      let y_i : α i → ℝ := fun u => x ⟨i, u⟩ / α_i
      ∃ ψ : α i → ℝ, (∀ u, 0 ≤ ψ u) ∧ (∑ u, ψ u = 1) ∧
        (secondMarkov (F i) (q : ℝ) y_i)ᵀ *ᵥ ψ = ψ ∧
        stationaryQuad (F i) (q : ℝ) ψ ≤ 1) :
    let X : ι → ℝ := fun j => ∑ u : α j, x ⟨j, u⟩
    let z : ι → ℝ := fun i => ∑ u : α i, m ⟨i, u⟩
    let α_f : ι → ℝ := fun i => 1 - (q : ℝ) * outMass B X i
    let σ_f : ι → ℝ := fun i => X i / α_f i
    let μ_f : ∀ i : ι, α i → ℝ := fun i u => m ⟨i, u⟩ / z i
    let lam' : ι → ℝ := fun i => stationaryQuad (F i) (q : ℝ) (μ_f i)
    (((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i ≤ 1) ∧
    ((((q : ℝ) + 1) * ∑ i : ι, (z i) ^ 2 * lam' i = 1) ↔
      (∀ i : ι, σ_f i = 1) ∧
      ∃ e : Fin (q + 1) ≃ ι, ∀ a b : Fin (q + 1), B.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1)) := by
  dsimp only
  set Q : ℝ := (q : ℝ)
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ_pos : 0 < Q := by linarith
  have hQ1_pos : 0 < Q + 1 := by linarith
  let D := B.lex F
  let X : ι → ℝ := fun j => ∑ u : α j, x ⟨j, u⟩
  let z : ι → ℝ := fun i => ∑ u : α i, m ⟨i, u⟩
  let S : ι → ℝ := fun i => outMass B X i
  let α_f : ι → ℝ := fun i => 1 - Q * S i
  let σ_f : ι → ℝ := fun i => X i / α_f i
  let lam : ι → ℝ := fun i => α_f i / X i
  let μ_f : ∀ i : ι, α i → ℝ := fun i u => m ⟨i, u⟩ / z i
  let lam' : ι → ℝ := fun i => stationaryQuad (F i) Q (μ_f i)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hOB, hIB⟩ := strong_card_ge_two_nbhd_nonempty hcardB hSCB
  have hX_pos : ∀ i : ι, 0 < X i := fun i =>
    Finset.sum_pos (fun u _ => hx ⟨i, u⟩) Finset.univ_nonempty
  have hz_pos : ∀ i : ι, 0 < z i := fun i =>
    Finset.sum_pos (fun u _ => hm_pos ⟨i, u⟩) Finset.univ_nonempty
  have hz_sum : ∑ i : ι, z i = 1 := by
    dsimp only [z]; rw [← Fintype.sum_sigma]; exact hm_sum
  have hS_pos : ∀ i : ι, 0 < S i := fun i =>
    Finset.sum_pos (fun j _ => hX_pos j) (hOB i)
  -- Out-mass splitting on `D = B.lex F`
  have houtD_eq : ∀ (i : ι) (u : α i),
      outMass D x ⟨i, u⟩ = outMass (F i) (fun v => x ⟨i, v⟩) u + S i := by
    intro i u
    unfold outMass mass
    have hfilt : outNbhd D ⟨i, u⟩ = Finset.univ.filter fun w => D.adj ⟨i, u⟩ w := by
      ext w; simp [mem_outNbhd]
    rw [hfilt, Finset.sum_filter, Fintype.sum_sigma]
    have hsplit : ∀ j : ι,
        ∑ v : α j, (if D.adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨j, v⟩ else 0) =
        (if j = i then outMass (F i) (fun w => x ⟨i, w⟩) u else 0) +
        (if B.adj i j then X j else 0) := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, B.loopless j, add_zero]
        have hf : outNbhd (F j) u = Finset.univ.filter fun v => (F j).adj u v := by
          ext v; simp [mem_outNbhd]
        unfold outMass mass
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hadj_iff : D.adj ⟨j, u⟩ ⟨j, v⟩ ↔ (F j).adj u v := by
          change (B.adj j j ∨ ∃ h : j = j, (F j).adj (h ▸ u) v) ↔ (F j).adj u v
          simp [B.loopless j]
        by_cases hh : (F j).adj u v
        · simp only [hadj_iff.mpr hh, hh, ↓reduceIte]
        · simp only [mt hadj_iff.mp hh, hh, ↓reduceIte]
      · simp only [hji, ↓reduceIte, zero_add]
        have hadj_iff : ∀ v : α j, D.adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := fun v => by
          change (B.adj i j ∨ ∃ h : i = j, (F j).adj (h ▸ u) v) ↔ B.adj i j
          simp [Ne.symm hji]
        by_cases hB : B.adj i j
        · simp only [hB, ↓reduceIte]
          exact Finset.sum_congr rfl fun v _ => by simp only [(hadj_iff v).mpr hB, ↓reduceIte]
        · simp only [hB, ↓reduceIte]
          exact Finset.sum_eq_zero fun v _ => by simp only [mt (hadj_iff v).mp hB, ↓reduceIte]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    have hfB : outNbhd B i = Finset.univ.filter fun j => B.adj i j := by
      ext j; simp [mem_outNbhd]
    dsimp only [S, outMass, mass]
    rw [hfB, Finset.sum_filter]
  -- Internal load equations: `0 < α_f i < 1`, `X i < 1 / Q`, and `loadMatrix (F i) Q *ᵥ y_i = 1`
  have hα_pos : ∀ i : ι, 0 < α_f i := fun i => by
    let u₀ : α i := Classical.arbitrary (α i)
    have hrow := congrFun hload ⟨i, u₀⟩
    rw [loadMatrix_mulVec, houtD_eq i u₀] at hrow
    have hout_nn : 0 ≤ outMass (F i) (fun v => x ⟨i, v⟩) u₀ :=
      Finset.sum_nonneg fun v _ => le_of_lt (hx ⟨i, v⟩)
    dsimp only [α_f]
    nlinarith [hx ⟨i, u₀⟩]
  have hα_lt1 : ∀ i : ι, α_f i < 1 := fun i => by
    dsimp only [α_f]; nlinarith [hS_pos i]
  have hX_lt : ∀ i : ι, X i < 1 / Q := fun i => by
    obtain ⟨k, hk⟩ := hIB i
    have hle : X i ≤ S k :=
      Finset.single_le_sum (fun u _ => le_of_lt (hX_pos u)) (mem_outNbhd.2 (mem_inNbhd.1 hk))
    have hQX : Q * X i < 1 := by nlinarith [hα_pos k]
    exact (lt_div_iff₀' hQ_pos).2 hQX
  let y_f : ∀ i : ι, α i → ℝ := fun i u => x ⟨i, u⟩ / α_f i
  have hy_pos : ∀ (i : ι) (u : α i), 0 < y_f i u := fun i u => div_pos (hx ⟨i, u⟩) (hα_pos i)
  have hy_sum : ∀ i : ι, ∑ u : α i, y_f i u = σ_f i := fun i => by
    dsimp only [y_f, σ_f, X]; rw [← Finset.sum_div]
  have hy_load : ∀ i : ι, loadMatrix (F i) Q *ᵥ y_f i = fun _ => 1 := fun i => by
    ext u
    rw [loadMatrix_mulVec]
    have hrow := congrFun hload ⟨i, u⟩
    rw [loadMatrix_mulVec, houtD_eq i u] at hrow
    have hout : outMass (F i) (y_f i) u = outMass (F i) (fun v => x ⟨i, v⟩) u / α_f i := by
      unfold outMass mass y_f; rw [← Finset.sum_div]
    rw [hout]
    dsimp only [y_f, α_f]
    have hα0 : 1 - Q * S i ≠ 0 := ne_of_gt (hα_pos i)
    field_simp [hα0]
    linarith
  -- Stationarity decomposition on `D = B.lex F`: fiber-level balance and reset equation for `μ_f i`
  have hstat_fiber_coord : ∀ (i : ι) (u : α i),
      m ⟨i, u⟩ =
        α_f i * ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ (fun v => m ⟨i, v⟩)) u +
        Q * x ⟨i, u⟩ * inMass B z i := by
    intro i u
    have hrow := congrFun hLm ⟨i, u⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hrow
    rw [Fintype.sum_sigma] at hrow
    have hsplit : ∀ j : ι,
        ∑ v : α j, secondMarkov D Q x ⟨j, v⟩ ⟨i, u⟩ * m ⟨j, v⟩ =
        (if j = i then α_f i * ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ (fun v => m ⟨i, v⟩)) u else 0) +
        (if B.adj j i then Q * x ⟨i, u⟩ * z j else 0) := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, B.loopless j, add_zero]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hM_eq : loadMatrix D Q ⟨j, v⟩ ⟨j, u⟩ = loadMatrix (F j) Q v u := by
          rw [loadMatrix_apply, loadMatrix_apply]
          have heq : (⟨j, v⟩ : Σ k, α k) = ⟨j, u⟩ ↔ v = u := by simp
          have hadj : D.adj ⟨j, v⟩ ⟨j, u⟩ ↔ (F j).adj v u := by
            change (B.adj j j ∨ ∃ h : j = j, (F j).adj (h ▸ v) u) ↔ (F j).adj v u
            simp [B.loopless j]
          simp only [heq, hadj]
        simp only [secondMarkov, Matrix.mul_diagonal, hM_eq, y_f]
        have hα0 : α_f j ≠ 0 := ne_of_gt (hα_pos j)
        field_simp [hα0]
      · simp only [hji, ↓reduceIte, zero_add]
        have hne_sig : ∀ v : α j, (⟨j, v⟩ : Σ k, α k) ≠ ⟨i, u⟩ := fun v h =>
          hji (congrArg Sigma.fst h)
        have hadj : ∀ v : α j, D.adj ⟨j, v⟩ ⟨i, u⟩ ↔ B.adj j i := fun v => by
          change (B.adj j i ∨ ∃ h : j = i, (F i).adj (h ▸ v) u) ↔ B.adj j i
          simp [hji]
        by_cases hB : B.adj j i
        · simp only [hB, ↓reduceIte]
          have hterm : ∀ v : α j,
              secondMarkov D Q x ⟨j, v⟩ ⟨i, u⟩ * m ⟨j, v⟩ = (Q * x ⟨i, u⟩) * m ⟨j, v⟩ := fun v => by
            simp only [secondMarkov, Matrix.mul_diagonal, loadMatrix_apply, hne_sig v,
              (hadj v).mpr hB, ↓reduceIte]
            ring
          simp_rw [hterm, ← Finset.mul_sum]; rfl
        · simp only [hB, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          simp only [secondMarkov, Matrix.mul_diagonal, loadMatrix_apply, hne_sig v,
            mt (hadj v).mp hB, ↓reduceIte]
          ring
    change ∑ j : ι, ∑ v : α j, secondMarkov D Q x ⟨j, v⟩ ⟨i, u⟩ * m ⟨j, v⟩ = m ⟨i, u⟩ at hrow
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at hrow
    simp only [Finset.mem_univ, ↓reduceIte] at hrow
    have hin : ∑ j : ι, (if B.adj j i then Q * x ⟨i, u⟩ * z j else 0) =
        Q * x ⟨i, u⟩ * inMass B z i := by
      have hf : inNbhd B i = Finset.univ.filter fun j => B.adj j i := by
        ext j; simp [mem_inNbhd]
      dsimp only [inMass, mass]
      rw [hf, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hin] at hrow
    exact hrow.symm
  -- Summing over fiber `i` gives `(1 - α_f i) * z i = Q * X i * inMass B z i`
  have hfiber_bal : ∀ i : ι, (1 - α_f i) * z i = Q * X i * inMass B z i := fun i => by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun u _ => hstat_fiber_coord i u)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hA1 := (secondMarkov_stochastic hQ_pos (hy_pos i) (hy_load i)).2
    have hsumA : ∑ u : α i, ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ (fun v => m ⟨i, v⟩)) u = z i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul]
      have hv := congrFun hA1 v
      simp only [Matrix.mulVec, dotProduct, mul_one] at hv
      rw [hv, one_mul]
    have hsum2 : ∑ u : α i, Q * x ⟨i, u⟩ * inMass B z i = Q * X i * inMass B z i := by
      have hrew : ∀ u : α i, Q * x ⟨i, u⟩ * inMass B z i = (Q * inMass B z i) * x ⟨i, u⟩ :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      dsimp only [X]; ring
    change z i = α_f i * _ + _ at hsum
    rw [hsumA, hsum2] at hsum
    linarith
  -- Reset equation inside every fiber `i`
  have hμ_sum : ∀ i : ι, ∑ u : α i, μ_f i u = 1 := fun i => by
    dsimp only [μ_f]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (hz_pos i))
  have hμ_reset : ∀ i : ι, μ_f i =
      (1 - α_f i) • (fun u => y_f i u / ∑ v : α i, y_f i v) +
      α_f i • ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ μ_f i) := fun i => by
    ext u
    have hcoord := hstat_fiber_coord i u
    have hbal := hfiber_bal i
    have hz0 : z i ≠ 0 := ne_of_gt (hz_pos i)
    have hX0 : X i ≠ 0 := ne_of_gt (hX_pos i)
    have hα0 : α_f i ≠ 0 := ne_of_gt (hα_pos i)
    have hpi : y_f i u / ∑ v : α i, y_f i v = x ⟨i, u⟩ / X i := by
      rw [hy_sum i]; dsimp only [y_f, σ_f]; field_simp [hα0, hX0]
    have hAμ : ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ μ_f i) u =
        ((secondMarkov (F i) Q (y_f i))ᵀ *ᵥ (fun v => m ⟨i, v⟩)) u / z i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, μ_f]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpi, hAμ]
    dsimp only [μ_f]
    have h1 : Q * x ⟨i, u⟩ * inMass B z i = (1 - α_f i) * z i * (x ⟨i, u⟩ / X i) := by
      have : Q * X i * inMass B z i * x ⟨i, u⟩ = (1 - α_f i) * z i * x ⟨i, u⟩ := by rw [hbal]
      field_simp [hX0]
      linarith
    rw [h1] at hcoord
    field_simp [hz0, hX0] at hcoord ⊢
    linarith
  -- Apply `fiber_reset_damping_slack` to every fiber `i`
  have hfib_data : ∀ i : ι,
      1 ≤ σ_f i ∧ 0 < lam i ∧ lam i ≤ 1 ∧ 0 ≤ lam' i ∧ lam' i ≤ 1 ∧
      (4 / 15 : ℝ) * (1 - lam i) ≤ ((1 - lam i * X i)⁻¹) ^ 2 * (1 - lam' i) ∧
      (lam i < 1 → (4 / 15 : ℝ) * (1 - lam i) < ((1 - lam i * X i)⁻¹) ^ 2 * (1 - lam' i)) ∧
      (σ_f i = 1 → lam' i = 1) := by
    intro i
    obtain ⟨ψ, hψ_nn, hψ_sum, hAψ, hCψ⟩ := hfib i
    have hα_mul_σ : α_f i * (∑ u : α i, y_f i u) = X i := by
      rw [hy_sum i]; dsimp only [σ_f]; exact mul_div_cancel₀ (X i) (ne_of_gt (hα_pos i))
    have hX_lt' : α_f i * (∑ u : α i, y_f i u) < 1 / Q := by
      rw [hα_mul_σ]; exact hX_lt i
    have hsl := fiber_reset_damping_slack hq (hy_pos i) (hy_load i) hψ_nn hψ_sum hAψ hCψ
      (hα_pos i) (hα_lt1 i) hX_lt' (hμ_sum i) (hμ_reset i)
    dsimp only at hsl
    rw [hy_sum i] at hsl
    rw [show α_f i * σ_f i = X i from mul_div_cancel₀ (X i) (ne_of_gt (hα_pos i))] at hsl
    change 1 ≤ σ_f i ∧ 0 < lam i ∧ lam i ≤ 1 ∧
      chiSq ψ (fun u => y_f i u / σ_f i) ≤ σ_f i - 1 ∧
      lam' i = lam i + chiSq (μ_f i) (fun u => y_f i u / σ_f i) / X i ∧
      lam' i ≤ 1 ∧
      (4 / 15 : ℝ) * (1 - lam i) ≤ ((1 - α_f i)⁻¹) ^ 2 * (1 - lam' i) ∧
      (lam i < 1 → (4 / 15 : ℝ) * (1 - lam i) < ((1 - α_f i)⁻¹) ^ 2 * (1 - lam' i)) at hsl
    obtain ⟨hσ1, hl0, hl1, hchiψ, hlam'_eq, hlam'1, h415, h415_s⟩ := hsl
    have hlamX : lam i * X i = α_f i := div_mul_cancel₀ (α_f i) (ne_of_gt (hX_pos i))
    have hlam'0 : 0 ≤ lam' i := by
      rw [hlam'_eq]
      have hp_pos : ∀ u : α i, 0 < y_f i u / σ_f i := fun u =>
        div_pos (hy_pos i u) (lt_of_lt_of_le zero_lt_one hσ1)
      have hchi_nn : 0 ≤ chiSq (μ_f i) (fun u => y_f i u / σ_f i) := chiSq_nonneg hp_pos _
      exact add_nonneg (le_of_lt hl0) (div_nonneg hchi_nn (le_of_lt (hX_pos i)))
    have hσ1_imp : σ_f i = 1 → lam' i = 1 := by
      intro hσ_eq
      have hlam_eq1 : lam i = 1 := by
        dsimp only [lam, σ_f] at hσ_eq ⊢
        have hXα : X i = α_f i := (div_eq_one_iff_eq (ne_of_gt (hα_pos i))).1 hσ_eq
        rw [hXα, div_self (ne_of_gt (hα_pos i))]
      have h1 : lam i ≤ lam' i := by
        rw [hlam'_eq]
        have hp_pos : ∀ u : α i, 0 < y_f i u / σ_f i := fun u =>
          div_pos (hy_pos i u) (lt_of_lt_of_le zero_lt_one hσ1)
        linarith [div_nonneg (chiSq_nonneg hp_pos (μ_f i)) (le_of_lt (hX_pos i))]
      linarith
    rw [← hlamX] at h415 h415_s
    exact ⟨hσ1, hl0, hl1, hlam'0, hlam'1, h415, h415_s, hσ1_imp⟩
  -- Construct base stationary distribution `π` of `weightBiasedMarkov B X` from `z`
  set Z_base : ℝ := ∑ j : ι, z j * (1 - α_f j)
  have hZ_base_pos : 0 < Z_base :=
    Finset.sum_pos (fun j _ => mul_pos (hz_pos j) (by linarith [hα_lt1 j])) Finset.univ_nonempty
  let π : ι → ℝ := fun i => z i * (1 - α_f i) / Z_base
  have hπ_pos : ∀ i : ι, 0 < π i := fun i =>
    div_pos (mul_pos (hz_pos i) (by linarith [hα_lt1 i])) hZ_base_pos
  have hπ_sum : ∑ i : ι, π i = 1 := by
    dsimp only [π]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_base_pos)
  have hPπ : (weightBiasedMarkov B X)ᵀ *ᵥ π = π := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov, Matrix.of_apply]
    have hterm : ∀ i : ι, (if B.adj i j then X j / S i else 0) * π i =
        if B.adj i j then (Q * X j / Z_base) * z i else 0 := fun i => by
      dsimp only [π, α_f]
      split_ifs
      · have hS0 : S i ≠ 0 := ne_of_gt (hS_pos i)
        have hZ0 : Z_base ≠ 0 := ne_of_gt hZ_base_pos
        field_simp [hS0, hZ0]
        ring
      · simp
    change ∑ i : ι, (if B.adj i j then X j / S i else 0) * π i = π j
    simp_rw [hterm]
    have hf : inNbhd B j = Finset.univ.filter fun i => B.adj i j := by
      ext i; simp [mem_inNbhd]
    rw [← Finset.sum_filter, ← hf, ← Finset.mul_sum]
    change (Q * X j / Z_base) * inMass B z j = z j * (1 - α_f j) / Z_base
    have hbal := hfiber_bal j
    have hZ0 : Z_base ≠ 0 := ne_of_gt hZ_base_pos
    field_simp [hZ0]
    linarith
  have hbase_load : ∀ i : ι, lam i * X i + Q * outMass B X i = 1 := fun i => by
    have hlamX : lam i * X i = α_f i := div_mul_cancel₀ (α_f i) (ne_of_gt (hX_pos i))
    rw [hlamX]; dsimp only [α_f, S]; ring
  have hz_eq_formula : ∀ i : ι,
      π i * (1 - lam i * X i)⁻¹ / (∑ j : ι, π j * (1 - lam j * X j)⁻¹) = z i := fun i => by
    have hterm : ∀ j : ι, π j * (1 - lam j * X j)⁻¹ = z j / Z_base := fun j => by
      have hlamX : lam j * X j = α_f j := div_mul_cancel₀ (α_f j) (ne_of_gt (hX_pos j))
      rw [hlamX]
      dsimp only [π]
      have h1mα : 1 - α_f j ≠ 0 := ne_of_gt (by linarith [hα_lt1 j])
      have hZ0 : Z_base ≠ 0 := ne_of_gt hZ_base_pos
      field_simp [h1mα, hZ0]
    simp_rw [hterm, ← Finset.sum_div, hz_sum]
    have hZ0 : Z_base ≠ 0 := ne_of_gt hZ_base_pos
    field_simp [hZ0]
  obtain ⟨hconc_le, hconc_eq⟩ := twoCoeff_qStep_stationary_concentration hq hcardB hSCB hQB
    hX_pos (fun i => (hfib_data i).2.1) (fun i => (hfib_data i).2.2.1)
    (fun i => (hfib_data i).2.2.2.1) (fun i => (hfib_data i).2.2.2.2.1)
    hbase_load (fun i => (hfib_data i).2.2.2.2.2.1) (fun i => (hfib_data i).2.2.2.2.2.2.1)
    hπ_pos hπ_sum hPπ
  have hsum_rew : ∑ i : ι, (π i * (1 - lam i * X i)⁻¹ /
      ∑ j : ι, π j * (1 - lam j * X j)⁻¹) ^ 2 * lam' i =
      ∑ i : ι, (z i) ^ 2 * lam' i :=
    Finset.sum_congr rfl fun i _ => by rw [hz_eq_formula i]
  dsimp only at hconc_le hconc_eq
  rw [hsum_rew] at hconc_le hconc_eq
  refine ⟨hconc_le, ⟨?_, ?_⟩⟩
  · intro heq
    obtain ⟨_, hlam1_all, _, _, _, e, he_adj⟩ := hconc_eq heq
    refine ⟨fun i => ?_, e, he_adj⟩
    have hli := hlam1_all i
    dsimp only [lam] at hli
    have hαX : α_f i = X i := (div_eq_one_iff_eq (ne_of_gt (hX_pos i))).1 hli
    change X i / α_f i = 1
    rw [hαX, div_self (ne_of_gt (hX_pos i))]
  · rintro ⟨hσ1_all, e, he_adj⟩
    have hlam1_all : ∀ i : ι, lam i = 1 := fun i => by
      have hsi := hσ1_all i
      have hXα : X i = α_f i := (div_eq_one_iff_eq (ne_of_gt (hα_pos i))).1 hsi
      dsimp only [lam]; rw [hXα, div_self (ne_of_gt (hα_pos i))]
    have hlam'1_all : ∀ i : ι, lam' i = 1 := fun i => (hfib_data i).2.2.2.2.2.2.2 (hσ1_all i)
    have hcard_eq : Fintype.card ι = q + 1 := by
      rw [← Fintype.card_fin (q + 1)]; exact (Fintype.card_congr e).symm
    -- Solve `loadMatrix B Q *ᵥ X = 1` uniquely to get `X ≡ 1 / (Q + 1)`
    have hMX : loadMatrix B Q *ᵥ X = fun _ => 1 := by
      ext i
      rw [loadMatrix_mulVec]
      have h1 := hbase_load i
      rw [hlam1_all i, one_mul] at h1
      exact h1
    have hout_card : ∀ i : ι, (outNbhd B i).card = 1 := fun i => by
      let a := e.symm i
      let nxt : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
      have hout_eq : outNbhd B i = {e nxt} := by
        ext v
        rw [mem_outNbhd, Finset.mem_singleton]
        have hi : i = e a := (e.apply_symm_apply i).symm
        have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
        conv_lhs => rw [hi, hv]
        rw [he_adj a (e.symm v)]
        constructor
        · intro hval; have hfin : e.symm v = nxt := Fin.ext hval; rw [hv, hfin]
        · intro hveq; rw [hveq, e.symm_apply_apply]
      rw [hout_eq, Finset.card_singleton]
    have hMc : loadMatrix B Q *ᵥ (fun _ => 1 / (Q + 1)) = fun _ => 1 := by
      ext i
      rw [loadMatrix_mulVec]
      have hout : outMass B (fun _ => 1 / (Q + 1)) i = 1 / (Q + 1) := by
        unfold outMass mass
        rw [Finset.sum_const, nsmul_eq_mul, hout_card i, Nat.cast_one, one_mul]
      rw [hout]
      field_simp [hQ1_pos.ne']
      ring
    have hX_const : X = fun _ => 1 / (Q + 1) :=
      loadMatrix_nat_mulVec_injective B (q := q) (by omega) (hMX.trans hMc.symm)
    -- Apply converse of `qStep_stationary_concentration_iff`
    have hiff := (qStep_stationary_concentration_iff hq hcardB hSCB hQB hX_pos
      (fun i => le_of_lt (hfib_data i).2.1) (fun i => (hfib_data i).2.2.1)
      hbase_load hπ_pos hπ_sum hPπ).2
    have h1 := hiff.mpr ⟨hcard_eq, hlam1_all, fun i => congrFun hX_const i, e, he_adj⟩
    have hrew : ∑ i : ι, (z i) ^ 2 * lam' i =
        ∑ i : ι, lam i * (π i * (1 - lam i * X i)⁻¹ / ∑ j : ι, π j * (1 - lam j * X j)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hz_eq_formula i, hlam1_all i, hlam'1_all i]; ring
    rw [hrew]
    exact h1

end IrregularFiberConcentration

end DATG.Core.StationaryReset
