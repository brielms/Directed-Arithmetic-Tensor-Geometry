/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.EntropicLLL
import DATG.Core.LinearTripleNibble
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# DATG.Core.AbsorbingNibble — Freedman Concentration, Dimension-Free Vector Hypergraph Nibble & Deletion-Resilient Bipartite Absorbers

Pure, maximum-generality sovereign probabilistic and combinatorial engine for Directed Arithmetic
Tensor Geometry (DATG) — zero conjecture-specific specializations, zero `MeasureTheory` overhead,
and zero dimension dependence in vector rounding.

## Scholarly Attribution
- **David Freedman (1975)** (*On tail probabilities for martingales*, Ann. Probab. 3, 100–118) —
  variance-aware exponential martingale concentration and optional stopping; bounded-differences
  exposure corollary matching the finite exposition in Edinah K. Gnang (`arXiv:2202.03178v4`,
  Dec 2026, §3.2).
- **Vojtěch Rödl (1985)** & **Nicholas Pippenger – Joel Spencer (1989)** — hypergraph matching
  nibble, in the dimension-free Euclidean vector-score rounding and random-availability formulation
  of **Akram Younso et al.** (Hexagon preprint `2612.01789v4`, Dec 2026) and **Edinah K. Gnang**
  (`arXiv:2202.03178v4`, Dec 2026, §3.1, Lemma 3.1 & Cor. 3.2).
- **Richard Montgomery (2019)** (*Spanning trees in random graphs*, Adv. Math. 356, 106793) —
  deletion-resilient bounded-degree bipartite absorbers, in the `40 + 40` random-injection
  formulation of **Younso et al.** (Hexagon preprint `2612.01789v4`, App. D.3) and **Gnang**
  (`arXiv:2202.03178v4`, Dec 2026, §3.2, Lemma 3.3).

## Contents
1. **Section 1 — Freedman's Martingale Concentration, Optional Stopping & Bounded Differences:**
   - Finite discrete expectation `expect` on `EntropicLLL.ProbSpace Ω` and finite filtrations
     `FinFiltration Ω m` with exact fiberwise conditional expectation `condExp`.
   - Elementary exponential moment bound `mgf_bound_bounded_centered`.
   - Stopped one-sided and two-sided Freedman inequalities (`freedman_stopped_one_sided`,
     `freedman_stopped_tail`), terminal corollary (`freedman_martingale_tail`), and product-space
     bounded-differences / McDiarmid exposure concentration (`mcdiarmid_bounded_differences`).
2. **Section 2 — Dimension-Free Vector-Valued `r`-Uniform Rödl Nibble & Random Availability:**
   - Exact-marginal dummy-singleton firing round (`one_round_vector_nibble_step`) over any real
     `InnerProductSpace ℝ E`, with exact survival expectation, dimension-free mean-square score
     error, expected load-excess trimming, expected conflict count, and deterministic rounding.
   - Quantitative finite `R`-round score rounding (`vector_score_rodl_nibble`), asymptotic
     corollary (`vector_score_rodl_nibble_asymptotic`), and `Fin D → ℝ` specialization
     (`vector_score_rodl_nibble_finD`).
   - Random availability theorem (`vector_score_rodl_nibble_random_avail` and asymptotic form
     `vector_score_rodl_nibble_random_avail_asymptotic`) under independent finite trials with
     bounded reads, bounded impact, and within-row trial disjointness.
3. **Section 3 — Montgomery's Deletion-Resilient Bounded-Degree Bipartite Absorber:**
   - `40 + 40` random-injection existence theorem (`exists_montgomery_deletion_resilient_absorber`)
     for all `v = |Q| + |R| ≥ 12` with `2 * |Q| ≤ |R|` and `4 * l ≤ |Q|`, achieving max degree
     `≤ 120` on both sides and a perfect matching after any `2 * l` deletions in `Q`.
   - Abstract 2-state switching-gadget completion principle (`abstract_absorber_completion`).
-/

namespace DATG.Core.AbsorbingNibble

open Finset
open scoped BigOperators Classical
open DATG.Core.EntropicLLL
open DATG.Core.RepairSampling
open DATG.Core.LinearTripleNibble

/-! ## Section 1: Freedman's Martingale Concentration, Optional Stopping & Bounded Differences -/

section Freedman

variable {Ω : Type*} [Fintype Ω]

/-- Finite discrete expectation `E_μ[f] = ∑ ω, μ ω * f ω`. -/
def expect (μ : ProbSpace Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ ω * f ω

lemma expect_const (μ : ProbSpace Ω) (c : ℝ) : expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

lemma expect_add (μ : ProbSpace Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω + g ω) = expect μ f + expect μ g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub (μ : ProbSpace Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω - g ω) = expect μ f - expect μ g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (μ : ProbSpace Ω) (c : ℝ) (f : Ω → ℝ) :
    expect μ (fun ω => c * f ω) = c * expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma expect_neg (μ : ProbSpace Ω) (f : Ω → ℝ) :
    expect μ (fun ω => -f ω) = -expect μ f := by
  simpa using expect_const_mul μ (-1) f

lemma expect_sum {κ : Type*} (s : Finset κ) (μ : ProbSpace Ω) (f : κ → Ω → ℝ) :
    expect μ (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, expect μ (f k) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_nonneg (μ : ProbSpace Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

lemma expect_mono (μ : ProbSpace Ω) {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (μ.nonneg ω)

lemma expect_congr_pos (μ : ProbSpace Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, 0 < μ ω → f ω = g ω) :
    expect μ f = expect μ g := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases eq_or_lt_of_le (μ.nonneg ω) with h0 | hpos
  · rw [← h0]; simp
  · rw [hfg ω hpos]

lemma expect_mono_pos (μ : ProbSpace Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, 0 < μ ω → f ω ≤ g ω) :
    expect μ f ≤ expect μ g := by
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases eq_or_lt_of_le (μ.nonneg ω) with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (hfg ω hpos) (le_of_lt hpos)

lemma markov_ineq (μ : ProbSpace Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (_ha : 0 < a) :
    a * prob μ (Finset.univ.filter fun ω => a ≤ f ω) ≤ expect μ f := by
  calc a * prob μ (Finset.univ.filter fun ω => a ≤ f ω)
      = ∑ ω ∈ Finset.univ.filter fun ω => a ≤ f ω, μ ω * a := by
          unfold prob
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => mul_comm a (μ ω)
    _ ≤ ∑ ω ∈ Finset.univ.filter fun ω => a ≤ f ω, μ ω * f ω :=
          Finset.sum_le_sum fun ω hω =>
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (μ.nonneg ω)
    _ ≤ ∑ ω : Ω, μ ω * f ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
            mul_nonneg (μ.nonneg ω) (hf ω)

/-- Cauchy–Schwarz on a finite probability space: `E[f]^2 ≤ E[f^2]`. -/
lemma expect_sq_le_expect_sq (μ : ProbSpace Ω) (f : Ω → ℝ) :
    (expect μ f) ^ 2 ≤ expect μ (fun ω => (f ω) ^ 2) := by
  have h := expect_nonneg μ (f := fun ω => (f ω - expect μ f) ^ 2) fun ω => sq_nonneg _
  have hexp : expect μ (fun ω => (f ω - expect μ f) ^ 2) =
      expect μ (fun ω => (f ω) ^ 2) - (expect μ f) ^ 2 := by
    have hpt : (fun ω => (f ω - expect μ f) ^ 2) =
        fun ω => (f ω) ^ 2 - 2 * expect μ f * f ω + (expect μ f) ^ 2 := by
      ext ω; ring
    rw [hpt, expect_add, expect_sub, expect_const_mul, expect_const]
    ring
  linarith

lemma expect_abs_le_sqrt_sq (μ : ProbSpace Ω) (f : Ω → ℝ) :
    expect μ (fun ω => |f ω|) ≤ Real.sqrt (expect μ (fun ω => (f ω) ^ 2)) := by
  have h1 := expect_sq_le_expect_sq μ (fun ω => |f ω|)
  simp_rw [sq_abs] at h1
  exact Real.le_sqrt_of_sq_le h1

/-- Factorial lower bound `2 * 3^(k - 2) ≤ k!` for all `k ≥ 2`. -/
private lemma two_mul_three_pow_le_factorial : ∀ k : ℕ, 2 ≤ k → 2 * 3 ^ (k - 2) ≤ k.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have ih := two_mul_three_pow_le_factorial (k + 2) (by omega)
    have hstep : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have hsub : k + 3 - 2 = (k + 2 - 2) + 1 := by omega
    rw [hstep, hsub, pow_succ]
    nlinarith

/-- Elementary Bernstein exponential bound: for `|y| ≤ c < 3`,
`exp y ≤ 1 + y + y^2 / (2 * (1 - c / 3))`. -/
theorem exp_le_one_add_add_quad {y c : ℝ} (hy : |y| ≤ c) (hc : c < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - c / 3)) := by
  have hc_nn : 0 ≤ c := (abs_nonneg y).trans hy
  set r : ℝ := c / 3
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hterm : ∀ k : ℕ, 2 ≤ k →
      y ^ k / (k.factorial : ℝ) ≤ (y ^ 2 / 2) * r ^ (k - 2) := by
    intro k hk
    have hfac : (2 * 3 ^ (k - 2) : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial k hk
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hden_pos : (0 : ℝ) < 2 * 3 ^ (k - 2) := by positivity
    have habs : y ^ k ≤ |y| ^ k := by
      calc y ^ k ≤ |y ^ k| := le_abs_self _
        _ = |y| ^ k := abs_pow y k
    have hpow : |y| ^ k ≤ y ^ 2 * c ^ (k - 2) := by
      have hk_eq : k = 2 + (k - 2) := by omega
      conv_lhs => rw [hk_eq, pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy (k - 2)) (sq_nonneg y)
    calc y ^ k / (k.factorial : ℝ)
        ≤ (y ^ 2 * c ^ (k - 2)) / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right (habs.trans hpow) (le_of_lt hfac_pos)
      _ ≤ (y ^ 2 * c ^ (k - 2)) / (2 * 3 ^ (k - 2)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hfac
      _ = (y ^ 2 / 2) * (c / 3) ^ (k - 2) := by
            rw [div_pow]
            field_simp
  have hpart : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.range N, y ^ k / (k.factorial : ℝ) ≤ 1 + y + y ^ 2 / (2 * (1 - r)) := by
    intro N hN2
    have hsplit : ∑ k ∈ Finset.range N, y ^ k / (k.factorial : ℝ) =
        (1 + y) + ∑ k ∈ Finset.range (N - 2), y ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      have hNeq : N = 2 + (N - 2) := by omega
      conv_lhs => rw [hNeq, Finset.sum_range_add]
      simp [Finset.sum_range_succ, add_comm, add_assoc]
    rw [hsplit]
    have htail : ∑ k ∈ Finset.range (N - 2), y ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        (y ^ 2 / 2) * ∑ k ∈ Finset.range (N - 2), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simpa using hterm (k + 2) (by omega)
    have hgeom : ∑ k ∈ Finset.range (N - 2), r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr_lt)]
      have hnum : 1 - r ^ (N - 2) ≤ 1 := sub_le_self 1 (pow_nonneg hr_nn _)
      have heq : (r ^ (N - 2) - 1) / (r - 1) = (1 - r ^ (N - 2)) / (1 - r) := by
        field_simp [ne_of_gt h1r_pos, sub_ne_zero.mpr (ne_of_lt hr_lt)]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hnum (le_of_lt h1r_pos)
    calc (1 + y) + ∑ k ∈ Finset.range (N - 2), y ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ (1 + y) + (y ^ 2 / 2) * ∑ k ∈ Finset.range (N - 2), r ^ k := by linarith
      _ ≤ (1 + y) + (y ^ 2 / 2) * (1 / (1 - r)) := by
          have := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ y ^ 2 / 2)
          linarith
      _ = 1 + y + y ^ 2 / (2 * (1 - r)) := by field_simp [ne_of_gt h1r_pos]
  have hhas : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  exact le_of_tendsto hhas.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨2, hpart⟩)

/-- **Freedman's Exponential Moment Bound (1975):**
For a centered random variable `X` with `|X| ≤ B` and `0 < t`, `t * B < 3`,
`E[exp(t X)] ≤ exp(t^2 * E[X^2] / (2 * (1 - t * B / 3)))`. -/
theorem mgf_bound_bounded_centered (μ : ProbSpace Ω) {X : Ω → ℝ} {B t : ℝ}
    (ht : 0 < t) (htB : t * B < 3) (hB : ∀ ω, |X ω| ≤ B) (hmean : expect μ X = 0) :
    expect μ (fun ω => Real.exp (t * X ω)) ≤
      Real.exp (t ^ 2 * expect μ (fun ω => (X ω) ^ 2) / (2 * (1 - t * B / 3))) := by
  have hpt : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + (t ^ 2 / (2 * (1 - t * B / 3))) * (X ω) ^ 2 := by
    intro ω
    have hy : |t * X ω| ≤ t * B := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hB ω) (le_of_lt ht)
    have h := exp_le_one_add_add_quad hy htB
    have heq : (t * X ω) ^ 2 / (2 * (1 - t * B / 3)) =
        (t ^ 2 / (2 * (1 - t * B / 3))) * (X ω) ^ 2 := by ring
    linarith
  calc expect μ (fun ω => Real.exp (t * X ω))
      ≤ expect μ (fun ω => 1 + t * X ω + (t ^ 2 / (2 * (1 - t * B / 3))) * (X ω) ^ 2) :=
          expect_mono μ hpt
    _ = 1 + t * expect μ X +
          (t ^ 2 / (2 * (1 - t * B / 3))) * expect μ (fun ω => (X ω) ^ 2) := by
          rw [expect_add, expect_add, expect_const, expect_const_mul, expect_const_mul]
    _ = t ^ 2 * expect μ (fun ω => (X ω) ^ 2) / (2 * (1 - t * B / 3)) + 1 := by
          rw [hmean]; ring
    _ ≤ Real.exp (t ^ 2 * expect μ (fun ω => (X ω) ^ 2) / (2 * (1 - t * B / 3))) :=
          Real.add_one_le_exp _

/-- A finite filtration of length `m` on `Ω`, given by refining equivalence relations. -/
structure FinFiltration (Ω : Type*) (m : ℕ) where
  /-- Equivalence relation defining the atoms of `ℱ_k`. -/
  equiv : Fin (m + 1) → Ω → Ω → Prop
  /-- Each level is an equivalence relation. -/
  isEquiv : ∀ k, Equivalence (equiv k)
  /-- Level `k + 1` refines level `k`. -/
  refine : ∀ (k : Fin m) ω ω', equiv k.succ ω ω' → equiv k.castSucc ω ω'

namespace FinFiltration

omit [Fintype Ω] in
/-- Refinement across any ordered pair of filtration indices `j ≤ k`. -/
lemma refine_le {m : ℕ} (F : FinFiltration Ω m) {j k : Fin (m + 1)} (hjk : j ≤ k)
    {ω ω' : Ω} (h : F.equiv k ω ω') : F.equiv j ω ω' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.val_le_of_le hjk)
  induction d generalizing k with
  | zero =>
    have : j = k := Fin.ext (by omega)
    exact this ▸ h
  | succ d ih =>
    have hk_pos : 0 < k.val := by omega
    let k' : Fin m := ⟨k.val - 1, by omega⟩
    have hsucc : k'.succ = k := Fin.ext (by dsimp [k']; omega)
    have h1 : F.equiv k'.castSucc ω ω' := F.refine k' ω ω' (hsucc ▸ h)
    have hj_le : j ≤ k'.castSucc := Fin.le_iff_val_le_val.mpr (by dsimp [k']; omega)
    exact ih hj_le h1 (by dsimp [k']; omega)

/-- The atom of `ℱ_k` containing `ω`. -/
noncomputable def atom {m : ℕ} (F : FinFiltration Ω m) (k : Fin (m + 1)) (ω : Ω) : Finset Ω :=
  Finset.univ.filter fun ω' => F.equiv k ω ω'

lemma mem_atom_self {m : ℕ} (F : FinFiltration Ω m) (k : Fin (m + 1)) (ω : Ω) :
    ω ∈ F.atom k ω := by
  simp [atom, (F.isEquiv k).refl ω]

lemma atom_eq_of_equiv {m : ℕ} (F : FinFiltration Ω m) {k : Fin (m + 1)} {ω ω' : Ω}
    (h : F.equiv k ω ω') : F.atom k ω = F.atom k ω' := by
  ext z
  simp only [atom, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => (F.isEquiv k).trans ((F.isEquiv k).symm h) hz,
    fun hz => (F.isEquiv k).trans h hz⟩

lemma equiv_of_mem_atom {m : ℕ} (F : FinFiltration Ω m) {k : Fin (m + 1)} {ω ω' : Ω}
    (h : ω' ∈ F.atom k ω) : F.equiv k ω ω' :=
  (Finset.mem_filter.mp h).2

lemma equiv_of_atom_eq {m : ℕ} (F : FinFiltration Ω m) {k : Fin (m + 1)} {ω ω' : Ω}
    (h : F.atom k ω = F.atom k ω') : F.equiv k ω ω' :=
  F.equiv_of_mem_atom (h ▸ F.mem_atom_self k ω')

/-- A function `f : Ω → ℝ` is adapted (measurable) at filtration level `k`. -/
def IsAdapted {m : ℕ} (F : FinFiltration Ω m) (k : Fin (m + 1)) (f : Ω → ℝ) : Prop :=
  ∀ ω ω', F.equiv k ω ω' → f ω = f ω'

omit [Fintype Ω] in
lemma IsAdapted.mono {m : ℕ} {F : FinFiltration Ω m} {j k : Fin (m + 1)} {f : Ω → ℝ}
    (hf : F.IsAdapted j f) (hjk : j ≤ k) : F.IsAdapted k f :=
  fun ω ω' h => hf ω ω' (F.refine_le hjk h)

/-- Fiberwise conditional expectation `E_μ[g | ℱ_k]`. -/
noncomputable def condExp (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  let A := F.atom k ω
  if prob μ A = 0 then 0 else (∑ ω' ∈ A, μ ω' * g ω') / prob μ A

lemma condExp_isAdapted (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) (g : Ω → ℝ) : F.IsAdapted k (F.condExp μ k g) := by
  intro ω ω' h
  simp only [condExp, F.atom_eq_of_equiv h]

lemma condExp_nonneg (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) (ω : Ω) :
    0 ≤ F.condExp μ k g ω := by
  dsimp only [condExp]
  split_ifs with hp
  · exact le_rfl
  · have hpos : 0 < prob μ (F.atom k ω) := lt_of_le_of_ne (prob_nonneg μ _) (Ne.symm hp)
    exact div_nonneg (Finset.sum_nonneg fun ω' _ => mul_nonneg (μ.nonneg ω') (hg ω'))
      (le_of_lt hpos)

lemma condExp_const_mul_adapted (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) {h g : Ω → ℝ} (hh : F.IsAdapted k h) (ω : Ω) :
    F.condExp μ k (fun ω' => h ω' * g ω') ω = h ω * F.condExp μ k g ω := by
  dsimp only [condExp]
  split_ifs with hp
  · ring
  · have hsum : ∑ ω' ∈ F.atom k ω, μ ω' * (h ω' * g ω') =
        h ω * ∑ ω' ∈ F.atom k ω, μ ω' * g ω' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' hω' => ?_
      rw [hh ω ω' (F.equiv_of_mem_atom hω')]
      ring
    rw [hsum, mul_div_assoc]

lemma condExp_le_of_le (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) {g : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hgc : ∀ ω, g ω ≤ c) (ω : Ω) :
    F.condExp μ k g ω ≤ c := by
  dsimp only [condExp]
  split_ifs with hp
  · exact hc
  · have hpos : 0 < prob μ (F.atom k ω) := lt_of_le_of_ne (prob_nonneg μ _) (Ne.symm hp)
    rw [div_le_iff₀ hpos]
    calc ∑ ω' ∈ F.atom k ω, μ ω' * g ω'
        ≤ ∑ ω' ∈ F.atom k ω, μ ω' * c :=
          Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hgc ω') (μ.nonneg ω')
      _ = c * prob μ (F.atom k ω) := by
          rw [← Finset.sum_mul]; unfold prob; ring

/-- Key tower inequality: for nonnegative `ℱ_k`-measurable `h` and `ℱ_k`-measurable `c`,
if `E[g | ℱ_k] ≤ c` on every positive-probability atom, then `E[h * g] ≤ E[h * c]`. -/
lemma expect_mul_le_expect_mul_of_condExp_le (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) {h g c : Ω → ℝ}
    (hh_ad : F.IsAdapted k h) (hh_nn : ∀ ω, 0 ≤ h ω) (hc_ad : F.IsAdapted k c)
    (hgc : ∀ ω, 0 < prob μ (F.atom k ω) → F.condExp μ k g ω ≤ c ω) :
    expect μ (fun ω => h ω * g ω) ≤ expect μ (fun ω => h ω * c ω) := by
  let atoms : Finset (Finset Ω) := Finset.univ.image (F.atom k)
  have hfib : ∀ φ : Ω → ℝ, ∑ ω : Ω, φ ω =
      ∑ A ∈ atoms, ∑ ω ∈ Finset.univ.filter (fun ω' => F.atom k ω' = A), φ ω := fun φ =>
    (Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) φ).symm
  unfold expect
  rw [hfib, hfib]
  refine Finset.sum_le_sum fun A hA => ?_
  obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hA
  have hfilt : Finset.univ.filter (fun ω' => F.atom k ω' = F.atom k ω₀) = F.atom k ω₀ := by
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun heq => F.atom_eq_of_equiv (F.equiv_of_atom_eq heq) ▸ F.mem_atom_self k ω',
      fun hmem => (F.atom_eq_of_equiv (F.equiv_of_mem_atom hmem)).symm⟩
  rw [hfilt]
  have hL : ∑ ω ∈ F.atom k ω₀, μ ω * (h ω * g ω) =
      h ω₀ * ∑ ω ∈ F.atom k ω₀, μ ω * g ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hh_ad ω₀ ω (F.equiv_of_mem_atom hω)]
    ring
  have hR : ∑ ω ∈ F.atom k ω₀, μ ω * (h ω * c ω) =
      h ω₀ * (prob μ (F.atom k ω₀) * c ω₀) := by
    calc ∑ ω ∈ F.atom k ω₀, μ ω * (h ω * c ω)
        = ∑ ω ∈ F.atom k ω₀, μ ω * (h ω₀ * c ω₀) := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [hh_ad ω₀ ω (F.equiv_of_mem_atom hω), hc_ad ω₀ ω (F.equiv_of_mem_atom hω)]
      _ = prob μ (F.atom k ω₀) * (h ω₀ * c ω₀) := by rw [← Finset.sum_mul]; rfl
      _ = h ω₀ * (prob μ (F.atom k ω₀) * c ω₀) := by ring
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ (hh_nn ω₀)
  rcases eq_or_lt_of_le (prob_nonneg μ (F.atom k ω₀)) with hp0 | hpos
  · have hzero : ∀ ω ∈ F.atom k ω₀, μ ω = 0 := fun ω hω => by
      have hsum0 : ∑ z ∈ F.atom k ω₀, μ z = 0 := hp0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => μ.nonneg z).mp hsum0 ω hω
    have hs0 : ∑ ω ∈ F.atom k ω₀, μ ω * g ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hzero ω hω, zero_mul]
    rw [hs0, ← hp0, zero_mul]
  · have hcond := hgc ω₀ hpos
    unfold condExp at hcond
    rw [ite_eq_right (ne_of_gt hpos), div_le_iff₀ hpos] at hcond
    linarith

lemma prob_atom_pos_of_pos (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (k : Fin (m + 1)) {ω : Ω} (hω : 0 < μ ω) : 0 < prob μ (F.atom k ω) := by
  have hle : μ ω ≤ prob μ (F.atom k ω) := by
    simpa [prob] using
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr (F.mem_atom_self k ω))
        fun z _ _ => μ.nonneg z
  exact lt_of_lt_of_le hω hle

end FinFiltration

/-- Partial sum `S_j = ∑_{k < j} X_k` of an increment sequence `X : Fin m → Ω → ℝ`. -/
def partialSum {m : ℕ} (X : Fin m → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j), X k ω

/-- Predictable quadratic variation `W_j = ∑_{k < j} E[X_k^2 | ℱ_k]`. -/
noncomputable def predVar (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j),
    F.condExp μ k.castSucc (fun ω' => (X k ω') ^ 2) ω

omit [Fintype Ω] in
lemma partialSum_zero {m : ℕ} (X : Fin m → Ω → ℝ) (ω : Ω) :
    partialSum X 0 ω = 0 := by
  simp [partialSum]

omit [Fintype Ω] in
lemma partialSum_all {m : ℕ} (X : Fin m → Ω → ℝ) (ω : Ω) :
    partialSum X m ω = ∑ k : Fin m, X k ω := by
  unfold partialSum
  congr 1; ext k; simp

omit [Fintype Ω] in
lemma partialSum_succ {m : ℕ} (X : Fin m → Ω → ℝ) {j : ℕ} (hj : j < m) (ω : Ω) :
    partialSum X (j + 1) ω = partialSum X j ω + X ⟨j, hj⟩ ω := by
  unfold partialSum
  have hset : Finset.univ.filter (fun k : Fin m => k.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin m => k.val < j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

lemma predVar_zero (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) (ω : Ω) : predVar μ F X 0 ω = 0 := by
  simp [predVar]

lemma predVar_succ (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) {j : ℕ} (hj : j < m) (ω : Ω) :
    predVar μ F X (j + 1) ω =
      predVar μ F X j ω + F.condExp μ (⟨j, hj⟩ : Fin m).castSucc (fun ω' => (X ⟨j, hj⟩ ω') ^ 2) ω := by
  unfold predVar
  have hset : Finset.univ.filter (fun k : Fin m => k.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin m => k.val < j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

lemma predVar_mono (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (ω : Ω) :
    predVar μ F X j₁ ω ≤ predVar μ F X j₂ ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => F.condExp_nonneg μ _ (fun _ => sq_nonneg _) ω
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

/-- **Freedman's One-Sided Stopped Martingale Inequality (1975):**
For any adapted centered increment sequence `X : Fin m → Ω → ℝ` bounded by `|X_k| ≤ B`,
`P(∃ j ≤ m, u ≤ S_j ∧ W_j ≤ V) ≤ exp(-u^2 / (2 V + 2 B u / 3))`. -/
theorem freedman_stopped_one_sided (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) {B V u : ℝ} (hB_nn : 0 ≤ B) (hV_nn : 0 ≤ V) (hu : 0 < u)
    (hX_ad : ∀ k : Fin m, F.IsAdapted k.succ (X k))
    (hX_zero : ∀ (k : Fin m) ω, 0 < prob μ (F.atom k.castSucc ω) →
      F.condExp μ k.castSucc (X k) ω = 0)
    (hX_bdd : ∀ (k : Fin m) ω, |X k ω| ≤ B) :
    prob μ (Finset.univ.filter fun ω =>
      ∃ j : ℕ, j ≤ m ∧ u ≤ partialSum X j ω ∧ predVar μ F X j ω ≤ V) ≤
      Real.exp (-(u ^ 2 / (2 * V + 2 * B * u / 3))) := by
  let E : Finset Ω := Finset.univ.filter fun ω =>
    ∃ j : ℕ, j ≤ m ∧ u ≤ partialSum X j ω ∧ predVar μ F X j ω ≤ V
  rcases eq_or_lt_of_le hV_nn with rfl | hV_pos
  · have hE0 : prob μ E = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      rcases eq_or_lt_of_le (μ.nonneg ω) with h0 | hpos
      · exact h0.symm
      · exfalso
        obtain ⟨j, _, hS, hW⟩ := (Finset.mem_filter.mp hω).2
        have hW0 : predVar μ F X j ω = 0 :=
          le_antisymm hW (Finset.sum_nonneg fun k _ => F.condExp_nonneg μ _ (fun _ => sq_nonneg _) ω)
        have hXk0 : ∀ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j), X k ω = 0 := by
          intro k hk
          have hv0 : F.condExp μ k.castSucc (fun ω' => (X k ω') ^ 2) ω = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
              F.condExp_nonneg μ _ (fun _ => sq_nonneg _) ω).mp hW0 k hk
          have hp_pos := F.prob_atom_pos_of_pos μ k.castSucc hpos
          unfold FinFiltration.condExp at hv0
          rw [ite_eq_right (ne_of_gt hp_pos), div_eq_zero_iff] at hv0
          have hsum0 := hv0.resolve_right (ne_of_gt hp_pos)
          have hterm0 : μ ω * (X k ω) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ =>
              mul_nonneg (μ.nonneg ω') (sq_nonneg _)).mp hsum0 ω (F.mem_atom_self _ ω)
          have hsq0 : (X k ω) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
          exact sq_eq_zero_iff.mp hsq0
        have hS0 : partialSum X j ω = 0 := Finset.sum_eq_zero hXk0
        linarith
    rw [hE0]
    exact le_of_lt (Real.exp_pos _)
  have hden_pos : 0 < V + B * u / 3 := by positivity
  set t : ℝ := u / (V + B * u / 3)
  have ht_pos : 0 < t := div_pos hu hden_pos
  have htB_lt : t * B < 3 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    nlinarith
  have h1r_pos : 0 < 1 - t * B / 3 := by linarith
  set ψ : ℝ := t ^ 2 / (2 * (1 - t * B / 3))
  have hψ_pos : 0 < ψ := by positivity
  let active : Fin m → Ω → Bool := fun k ω => decide (∀ j : ℕ, j ≤ k.val → partialSum X j ω < u)
  let Y : Fin m → Ω → ℝ := fun k ω => if active k ω then X k ω else 0
  let vY : Fin m → Ω → ℝ := fun k ω => F.condExp μ k.castSucc (fun ω' => (Y k ω') ^ 2) ω
  have hactive_ad : ∀ k : Fin m, F.IsAdapted k.castSucc (fun ω => if active k ω then (1 : ℝ) else 0) := by
    intro k ω ω' heq
    have hS_eq : ∀ j : ℕ, j ≤ k.val → partialSum X j ω = partialSum X j ω' := by
      intro j hj
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i.val < j := (Finset.mem_filter.mp hi).2
      have hle : i.succ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      exact hX_ad i ω ω' (F.refine_le hle heq)
    have hiff : active k ω = active k ω' := by
      simp only [active, decide_eq_decide]
      exact forall₂_congr fun j hj => by rw [hS_eq j hj]
    simp [hiff]
  have hactive_eq : ∀ (k : Fin m) ω ω', F.equiv k.castSucc ω ω' → active k ω = active k ω' := by
    intro k ω ω' heq
    have h := hactive_ad k ω ω' heq
    cases ha : active k ω <;> cases hb : active k ω' <;> simp_all
  have hY_ad : ∀ k : Fin m, F.IsAdapted k.succ (Y k) := by
    intro k ω ω' heq
    have hact := hactive_eq k ω ω' (F.refine k ω ω' heq)
    simp only [Y, hact, hX_ad k ω ω' heq]
  have hY_bdd : ∀ (k : Fin m) ω, |Y k ω| ≤ B := by
    intro k ω; dsimp [Y]; split_ifs
    · exact hX_bdd k ω
    · simp [hB_nn]
  have hY_zero : ∀ (k : Fin m) ω, 0 < prob μ (F.atom k.castSucc ω) →
      F.condExp μ k.castSucc (Y k) ω = 0 := by
    intro k ω hpos
    have hfact : Y k = fun ω' => (if active k ω' then (1 : ℝ) else 0) * X k ω' := by
      ext ω'; dsimp [Y]; split_ifs <;> ring
    rw [hfact, F.condExp_const_mul_adapted μ k.castSucc (hactive_ad k), hX_zero k ω hpos, mul_zero]
  have hvY_eq : ∀ (k : Fin m) ω,
      vY k ω = if active k ω then F.condExp μ k.castSucc (fun ω' => (X k ω') ^ 2) ω else 0 := by
    intro k ω
    have hfact : (fun ω' => (Y k ω') ^ 2) =
        fun ω' => (if active k ω' then (1 : ℝ) else 0) * (X k ω') ^ 2 := by
      ext ω'; dsimp [Y]; split_ifs <;> ring
    change F.condExp μ k.castSucc (fun ω' => (Y k ω') ^ 2) ω = _
    rw [hfact, F.condExp_const_mul_adapted μ k.castSucc (hactive_ad k)]
    split_ifs <;> ring
  let M : ℕ → Ω → ℝ := fun j ω =>
    Real.exp (t * partialSum Y j ω - ψ * predVar μ F Y j ω)
  have hM_ad : ∀ (j : ℕ) (hj : j ≤ m), F.IsAdapted ⟨j, Nat.lt_succ_of_le hj⟩ (M j) := by
    intro j hj ω ω' heq
    have hS_eq : partialSum Y j ω = partialSum Y j ω' := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k.val < j := (Finset.mem_filter.mp hk).2
      have hle : k.succ ≤ ⟨j, Nat.lt_succ_of_le hj⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      exact hY_ad k ω ω' (F.refine_le hle heq)
    have hW_eq : predVar μ F Y j ω = predVar μ F Y j ω' := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k.val < j := (Finset.mem_filter.mp hk).2
      have hle : k.castSucc ≤ ⟨j, Nat.lt_succ_of_le hj⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      exact F.condExp_isAdapted μ k.castSucc _ ω ω' (F.refine_le hle heq)
    simp only [M, hS_eq, hW_eq]
  have hM_le : ∀ j : ℕ, j ≤ m → expect μ (M j) ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : M 0 = fun _ => (1 : ℝ) := by
        ext ω; simp [M, partialSum_zero, predVar_zero]
      rw [h0, expect_const]
    | succ j ih =>
      intro hj
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      let k : Fin m := ⟨j, hj_lt⟩
      let h : Ω → ℝ := fun ω => M j ω * Real.exp (-ψ * vY k ω)
      have hstep : M (j + 1) = fun ω => h ω * Real.exp (t * Y k ω) := by
        ext ω
        dsimp only [M, h, vY, k]
        rw [partialSum_succ Y hj_lt, predVar_succ μ F Y hj_lt, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hh_ad : F.IsAdapted k.castSucc h := by
        intro ω ω' heq
        have hm := hM_ad j (le_of_lt hj_lt) ω ω' heq
        have hv := F.condExp_isAdapted μ k.castSucc (fun z => (Y k z) ^ 2) ω ω' heq
        dsimp [h, vY]; rw [hm, hv]
      have hh_nn : ∀ ω, 0 ≤ h ω := fun ω => mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      have hc_ad : F.IsAdapted k.castSucc (fun ω => Real.exp (ψ * vY k ω)) := by
        intro ω ω' heq
        have hv := F.condExp_isAdapted μ k.castSucc (fun z => (Y k z) ^ 2) ω ω' heq
        simp only [vY, hv]
      have hcond_mgf : ∀ ω, 0 < prob μ (F.atom k.castSucc ω) →
          F.condExp μ k.castSucc (fun ω' => Real.exp (t * Y k ω')) ω ≤ Real.exp (ψ * vY k ω) := by
        intro ω hpos
        have hpt : ∀ ω', Real.exp (t * Y k ω') ≤ 1 + t * Y k ω' + ψ * (Y k ω') ^ 2 := by
          intro ω'
          have hy : |t * Y k ω'| ≤ t * B := by
            rw [abs_mul, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left (hY_bdd k ω') (le_of_lt ht_pos)
          have hq := exp_le_one_add_add_quad hy htB_lt
          have heq : (t * Y k ω') ^ 2 / (2 * (1 - t * B / 3)) = ψ * (Y k ω') ^ 2 := by
            dsimp [ψ]; ring
          linarith
        have hsum_le : ∑ ω' ∈ F.atom k.castSucc ω, μ ω' * Real.exp (t * Y k ω') ≤
            prob μ (F.atom k.castSucc ω) * (1 + ψ * vY k ω) := by
          calc ∑ ω' ∈ F.atom k.castSucc ω, μ ω' * Real.exp (t * Y k ω')
              ≤ ∑ ω' ∈ F.atom k.castSucc ω, μ ω' * (1 + t * Y k ω' + ψ * (Y k ω') ^ 2) :=
                Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hpt ω') (μ.nonneg ω')
            _ = prob μ (F.atom k.castSucc ω) +
                  t * (∑ ω' ∈ F.atom k.castSucc ω, μ ω' * Y k ω') +
                  ψ * (∑ ω' ∈ F.atom k.castSucc ω, μ ω' * (Y k ω') ^ 2) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                · congr 1
                  · simp [prob]
                  · refine Finset.sum_congr rfl fun ω' _ => by ring
                · refine Finset.sum_congr rfl fun ω' _ => by ring
            _ = prob μ (F.atom k.castSucc ω) * (1 + ψ * vY k ω) := by
                have hy0 := hY_zero k ω hpos
                unfold FinFiltration.condExp at hy0
                rw [ite_eq_right (ne_of_gt hpos), div_eq_zero_iff] at hy0
                have hsY0 := hy0.resolve_right (ne_of_gt hpos)
                have hv_def : ∑ ω' ∈ F.atom k.castSucc ω, μ ω' * (Y k ω') ^ 2 =
                    prob μ (F.atom k.castSucc ω) * vY k ω := by
                  dsimp [vY, FinFiltration.condExp]
                  rw [ite_eq_right (ne_of_gt hpos), mul_div_cancel₀ _ (ne_of_gt hpos)]
                rw [hsY0, hv_def]; ring
        unfold FinFiltration.condExp
        rw [ite_eq_right (ne_of_gt hpos), div_le_iff₀ hpos]
        calc ∑ ω' ∈ F.atom k.castSucc ω, μ ω' * Real.exp (t * Y k ω')
            ≤ prob μ (F.atom k.castSucc ω) * (1 + ψ * vY k ω) := hsum_le
          _ ≤ prob μ (F.atom k.castSucc ω) * Real.exp (ψ * vY k ω) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
              linarith [Real.add_one_le_exp (ψ * vY k ω)]
          _ = Real.exp (ψ * vY k ω) * prob μ (F.atom k.castSucc ω) := mul_comm _ _
      rw [hstep]
      calc expect μ (fun ω => h ω * Real.exp (t * Y k ω))
          ≤ expect μ (fun ω => h ω * Real.exp (ψ * vY k ω)) :=
            F.expect_mul_le_expect_mul_of_condExp_le μ k.castSucc hh_ad hh_nn hc_ad hcond_mgf
        _ = expect μ (M j) := by
            congr 1; ext ω; dsimp [h]
            rw [mul_assoc, ← Real.exp_add]
            have : -ψ * vY k ω + ψ * vY k ω = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        _ ≤ 1 := ih (le_of_lt hj_lt)
  have hE_lb : ∀ ω ∈ E, Real.exp (t * u - ψ * V) ≤ M m ω := by
    intro ω hω
    obtain ⟨j, hj, hS, hW⟩ := (Finset.mem_filter.mp hω).2
    have hex : ∃ r : ℕ, u ≤ partialSum X r ω := ⟨j, hS⟩
    let j₀ : ℕ := Nat.find hex
    have hj₀_spec : u ≤ partialSum X j₀ ω := Nat.find_spec hex
    have hj₀_le_j : j₀ ≤ j := Nat.find_min' hex hS
    have hY_eq_before : ∀ k : Fin m, k.val < j₀ → Y k ω = X k ω := by
      intro k hk
      have hact : active k ω = true := by
        simp only [active, decide_eq_true_eq]
        intro r hr
        exact lt_of_not_ge (Nat.find_min hex (lt_of_le_of_lt hr hk))
      simp [Y, hact]
    have hY_zero_after : ∀ k : Fin m, j₀ ≤ k.val → Y k ω = 0 := by
      intro k hk
      have hact : active k ω = false := by
        simp only [active, decide_eq_false_iff_not, not_forall, not_lt]
        exact ⟨j₀, hk, hj₀_spec⟩
      simp [Y, hact]
    have hSY : partialSum Y m ω = partialSum X j₀ ω := by
      unfold partialSum
      have hsub : Finset.univ.filter (fun k : Fin m => k.val < j₀) ⊆
          Finset.univ.filter (fun k : Fin m => k.val < m) := fun k _ => by simp
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => hY_eq_before k (Finset.mem_filter.mp hk).2
      · intro k _ hnot
        have hge : j₀ ≤ k.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact hnot
        exact hY_zero_after k hge
    have hWY : predVar μ F Y m ω ≤ V := by
      have hsub : Finset.univ.filter (fun k : Fin m => k.val < j₀) ⊆
          Finset.univ.filter (fun k : Fin m => k.val < m) := fun k _ => by simp
      have heq_W : predVar μ F Y m ω = predVar μ F X j₀ ω := by
        unfold predVar
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k.val < j₀ := (Finset.mem_filter.mp hk).2
          have hact : active k ω = true := by
            simp only [active, decide_eq_true_eq]
            intro r hr
            exact lt_of_not_ge (Nat.find_min hex (lt_of_le_of_lt hr hk_lt))
          change vY k ω = _
          rw [hvY_eq, ite_eq_left hact]
        · intro k _ hnot
          have hge : j₀ ≤ k.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have hact : active k ω = false := by
            simp only [active, decide_eq_false_iff_not, not_forall, not_lt]
            exact ⟨j₀, hge, hj₀_spec⟩
          change vY k ω = 0
          rw [hvY_eq, ite_eq_right (by simp [hact])]
      rw [heq_W]
      exact (predVar_mono μ F X hj₀_le_j ω).trans hW
    dsimp [M]; rw [hSY]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmark : Real.exp (t * u - ψ * V) * prob μ E ≤ expect μ (M m) := by
    have hsub : E ⊆ Finset.univ.filter fun ω => Real.exp (t * u - ψ * V) ≤ M m ω := fun ω hω =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hE_lb ω hω⟩
    calc Real.exp (t * u - ψ * V) * prob μ E
        ≤ Real.exp (t * u - ψ * V) *
            prob μ (Finset.univ.filter fun ω => Real.exp (t * u - ψ * V) ≤ M m ω) :=
          mul_le_mul_of_nonneg_left (prob_mono μ hsub) (le_of_lt (Real.exp_pos _))
      _ ≤ expect μ (M m) :=
          markov_ineq μ (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos _)
  have hopt : t * u - ψ * V = u ^ 2 / (2 * V + 2 * B * u / 3) := by
    have h1r_eq : 1 - t * B / 3 = V / (V + B * u / 3) := by
      dsimp [t]; field_simp [ne_of_gt hden_pos]; ring
    have h2den : 0 < 2 * V + 2 * B * u / 3 := by linarith
    dsimp [ψ]; rw [h1r_eq]; dsimp [t]
    field_simp [ne_of_gt hden_pos, ne_of_gt hV_pos, ne_of_gt h2den]
    ring
  have hbound : prob μ E ≤ Real.exp (-(t * u - ψ * V)) := by
    have h1 : prob μ E * Real.exp (t * u - ψ * V) ≤ 1 := by linarith [hM_le m le_rfl]
    calc prob μ E = (prob μ E * Real.exp (t * u - ψ * V)) * Real.exp (-(t * u - ψ * V)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (-(t * u - ψ * V)) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(t * u - ψ * V)) := one_mul _
  rwa [hopt] at hbound

/-- **Freedman's Two-Sided Stopped Martingale Inequality (1975):**
`P(∃ j ≤ m, u ≤ |S_j| ∧ W_j ≤ V) ≤ 2 * exp(-u^2 / (2 V + 2 B u / 3))`. -/
theorem freedman_stopped_tail (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) {B V u : ℝ} (hB_nn : 0 ≤ B) (hV_nn : 0 ≤ V) (hu : 0 < u)
    (hX_ad : ∀ k : Fin m, F.IsAdapted k.succ (X k))
    (hX_zero : ∀ (k : Fin m) ω, 0 < prob μ (F.atom k.castSucc ω) →
      F.condExp μ k.castSucc (X k) ω = 0)
    (hX_bdd : ∀ (k : Fin m) ω, |X k ω| ≤ B) :
    prob μ (Finset.univ.filter fun ω =>
      ∃ j : ℕ, j ≤ m ∧ u ≤ |partialSum X j ω| ∧ predVar μ F X j ω ≤ V) ≤
      2 * Real.exp (-(u ^ 2 / (2 * V + 2 * B * u / 3))) := by
  let Ep : Finset Ω := Finset.univ.filter fun ω =>
    ∃ j : ℕ, j ≤ m ∧ u ≤ partialSum X j ω ∧ predVar μ F X j ω ≤ V
  let Em : Finset Ω := Finset.univ.filter fun ω =>
    ∃ j : ℕ, j ≤ m ∧ u ≤ partialSum (fun k ω' => -X k ω') j ω ∧ predVar μ F (fun k ω' => -X k ω') j ω ≤ V
  have hsub : (Finset.univ.filter fun ω =>
      ∃ j : ℕ, j ≤ m ∧ u ≤ |partialSum X j ω| ∧ predVar μ F X j ω ≤ V) ⊆ Ep ∪ Em := by
    intro ω hω
    obtain ⟨j, hj, habs, hW⟩ := (Finset.mem_filter.mp hω).2
    rcases le_abs.mp habs with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, j, hj, hpos, hW⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, j, hj, ?_, ?_⟩)
      · have hneg_sum : partialSum (fun k ω' => -X k ω') j ω = -partialSum X j ω := by
          unfold partialSum; exact Finset.sum_neg_distrib (f := fun k => X k ω)
        linarith
      · have hW_eq : predVar μ F (fun k ω' => -X k ω') j ω = predVar μ F X j ω := by
          unfold predVar; refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; ext ω'; ring
        rwa [hW_eq]
  have h1 := freedman_stopped_one_sided μ F X hB_nn hV_nn hu hX_ad hX_zero hX_bdd
  have h2 := freedman_stopped_one_sided μ F (fun k ω => -X k ω) hB_nn hV_nn hu
    (fun k ω ω' h => congrArg Neg.neg (hX_ad k ω ω' h))
    (fun k ω hpos => by
      have : (fun ω' => -X k ω') = fun ω' => (-1 : ℝ) * X k ω' := by ext ω'; ring
      rw [this, F.condExp_const_mul_adapted μ k.castSucc (fun _ _ _ => rfl), hX_zero k ω hpos, mul_zero])
    (fun k ω => by simpa [abs_neg] using hX_bdd k ω)
  calc prob μ (Finset.univ.filter fun ω =>
        ∃ j : ℕ, j ≤ m ∧ u ≤ |partialSum X j ω| ∧ predVar μ F X j ω ≤ V)
      ≤ prob μ (Ep ∪ Em) := prob_mono μ hsub
    _ ≤ prob μ Ep + prob μ Em := prob_union_le μ Ep Em
    _ ≤ 2 * Real.exp (-(u ^ 2 / (2 * V + 2 * B * u / 3))) := by linarith

/-- **Freedman's Terminal Martingale Concentration Inequality (1975):**
If `W_m ≤ V` everywhere and `|X_k| ≤ B`, then
`P(|∑ X_k| ≥ u) ≤ 2 * exp(-u^2 / (2 V + 2 B u / 3))`. -/
theorem freedman_martingale_tail (μ : ProbSpace Ω) {m : ℕ} (F : FinFiltration Ω m)
    (X : Fin m → Ω → ℝ) {B V u : ℝ} (hB_nn : 0 ≤ B) (hV_nn : 0 ≤ V) (hu : 0 < u)
    (hX_ad : ∀ k : Fin m, F.IsAdapted k.succ (X k))
    (hX_zero : ∀ (k : Fin m) ω, 0 < prob μ (F.atom k.castSucc ω) →
      F.condExp μ k.castSucc (X k) ω = 0)
    (hX_bdd : ∀ (k : Fin m) ω, |X k ω| ≤ B)
    (hV_bdd : ∀ ω, predVar μ F X m ω ≤ V) :
    prob μ (Finset.univ.filter fun ω => u ≤ |∑ k : Fin m, X k ω|) ≤
      2 * Real.exp (-(u ^ 2 / (2 * V + 2 * B * u / 3))) := by
  have hsub : (Finset.univ.filter fun ω => u ≤ |∑ k : Fin m, X k ω|) ⊆
      Finset.univ.filter fun ω =>
        ∃ j : ℕ, j ≤ m ∧ u ≤ |partialSum X j ω| ∧ predVar μ F X j ω ≤ V := by
    intro ω hω
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ω, m, le_rfl, by rw [partialSum_all]; exact (Finset.mem_filter.mp hω).2, hV_bdd ω⟩
  exact (prob_mono μ hsub).trans
    (freedman_stopped_tail μ F X hB_nn hV_nn hu hX_ad hX_zero hX_bdd)

/-- Finite independent product probability space on `∀ j : τ, β j`. -/
def piProb {τ : Type*} [Fintype τ] [DecidableEq τ] {β : τ → Type*} [∀ j, Fintype (β j)]
    (ν : ∀ j, ProbSpace (β j)) : ProbSpace (∀ j, β j) where
  toFun ω := ∏ j : τ, ν j (ω j)
  nonneg ω := Finset.prod_nonneg fun j _ => (ν j).nonneg (ω j)
  sum_eq_one := by
    have h := (Fintype.prod_sum fun (j : τ) (b : β j) => (ν j).toFun b).symm
    simpa [fun j => (ν j).sum_eq_one] using h

/-- Exact independence under `piProb`: functions reading disjoint coordinate sets factor. -/
lemma piProb_expect_mul_of_disjoint {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ j, Fintype (β j)]
    (ν : ∀ j, ProbSpace (β j)) {S₁ S₂ : Finset τ} (hdisj : Disjoint S₁ S₂)
    {f g : (∀ j, β j) → ℝ}
    (hf : ∀ ω ω', (∀ j ∈ S₁, ω j = ω' j) → f ω = f ω')
    (hg : ∀ ω ω', (∀ j ∈ S₂, ω j = ω' j) → g ω = g ω') :
    expect (piProb ν) (fun ω => f ω * g ω) = expect (piProb ν) f * expect (piProb ν) g := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : τ => j ∈ S₁) β
  let p₁ : (∀ j : {j : τ // j ∈ S₁}, β j.1) → ℝ := fun x => ∏ j, ν j.1 (x j)
  let p₂ : (∀ j : {j : τ // j ∉ S₁}, β j.1) → ℝ := fun y => ∏ j, ν j.1 (y j)
  have hsum1 : ∑ x, p₁ x = 1 := by
    have h := (Fintype.prod_sum fun (j : {j : τ // j ∈ S₁}) (b : β j.1) => (ν j.1).toFun b).symm
    simpa [p₁, fun j : {j : τ // j ∈ S₁} => (ν j.1).sum_eq_one] using h
  have hsum2 : ∑ y, p₂ y = 1 := by
    have h := (Fintype.prod_sum fun (j : {j : τ // j ∉ S₁}) (b : β j.1) => (ν j.1).toFun b).symm
    simpa [p₂, fun j : {j : τ // j ∉ S₁} => (ν j.1).sum_eq_one] using h
  have hnonempty : ∀ j : τ, Nonempty (β j) := fun j => by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := (ν j).sum_eq_one
    have hs0 : ∑ b : β j, (ν j).toFun b = 0 := Finset.sum_eq_zero fun b _ => (IsEmpty.false b).elim
    linarith
  let x₀ : ∀ j : {j : τ // j ∈ S₁}, β j.1 := fun j => Classical.choice (hnonempty j.1)
  let y₀ : ∀ j : {j : τ // j ∉ S₁}, β j.1 := fun j => Classical.choice (hnonempty j.1)
  let f₁ : (∀ j : {j : τ // j ∈ S₁}, β j.1) → ℝ := fun x => f (e.symm (x, y₀))
  let g₂ : (∀ j : {j : τ // j ∉ S₁}, β j.1) → ℝ := fun y => g (e.symm (x₀, y))
  have hprob_eq : ∀ x y, (piProb ν).toFun (e.symm (x, y)) = p₁ x * p₂ y := by
    intro x y
    change ∏ j : τ, ν j (e.symm (x, y) j) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : τ => j ∈ S₁)]
    dsimp only [p₁, p₂]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
      change (ν j.1).toFun (e.symm (x, y) j.1) = (ν j.1).toFun (x j)
      congr 1; simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
    · refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
      change (ν j.1).toFun (e.symm (x, y) j.1) = (ν j.1).toFun (y j)
      congr 1; simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have hf_eq : ∀ x y, f (e.symm (x, y)) = f₁ x := fun x y =>
    hf _ _ fun j hj => by simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  have hg_eq : ∀ x y, g (e.symm (x, y)) = g₂ y := fun x y =>
    hg _ _ fun j hj => by
      have hj1 : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hj1]
  have hEf : expect (piProb ν) f = ∑ x, p₁ x * f₁ x := by
    unfold expect
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    calc ∑ x, ∑ y, (piProb ν).toFun (e.symm (x, y)) * f (e.symm (x, y))
        = ∑ x, (p₁ x * f₁ x) * ∑ y, p₂ y := by
            refine Fintype.sum_congr _ _ fun x => ?_
            rw [Finset.mul_sum]
            refine Fintype.sum_congr _ _ fun y => by rw [hprob_eq, hf_eq]; ring
      _ = ∑ x, p₁ x * f₁ x := by simp [hsum2]
  have hEg : expect (piProb ν) g = ∑ y, p₂ y * g₂ y := by
    unfold expect
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    calc ∑ x, ∑ y, (piProb ν).toFun (e.symm (x, y)) * g (e.symm (x, y))
        = ∑ x, p₁ x * ∑ y, p₂ y * g₂ y := by
            refine Fintype.sum_congr _ _ fun x => ?_
            rw [Finset.mul_sum]
            refine Fintype.sum_congr _ _ fun y => by rw [hprob_eq, hg_eq]; ring
      _ = ∑ y, p₂ y * g₂ y := by rw [← Finset.sum_mul, hsum1, one_mul]
  rw [hEf, hEg]
  unfold expect
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  calc ∑ x, ∑ y, (piProb ν).toFun (e.symm (x, y)) * (f (e.symm (x, y)) * g (e.symm (x, y)))
      = ∑ x, (p₁ x * f₁ x) * ∑ y, p₂ y * g₂ y := by
          refine Fintype.sum_congr _ _ fun x => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_congr _ _ fun y => by rw [hprob_eq, hf_eq, hg_eq]; ring
    _ = (∑ x, p₁ x * f₁ x) * (∑ y, p₂ y * g₂ y) := by rw [← Finset.sum_mul]

/-- **Bounded-Differences / McDiarmid Exposure Concentration via Freedman's Inequality:**
For independent finite trials `ν i` on `α i` (`i : Fin m`) and any `f : (∀ i, α i) → ℝ` with
coordinate sensitivity `|f(update ω i a) - f ω| ≤ b i ≤ B`,
`P(|f - E[f]| ≥ u) ≤ 2 * exp(-u^2 / (2 * ∑ (b i)^2 + 2 * B * u / 3))`. -/
theorem mcdiarmid_bounded_differences {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (ν : ∀ i, ProbSpace (α i)) (f : (∀ i, α i) → ℝ) {b : Fin m → ℝ} {B u : ℝ}
    (hB_nn : 0 ≤ B) (hb_le : ∀ i, b i ≤ B) (hu : 0 < u)
    (hdiff : ∀ (ω : ∀ i, α i) (i : Fin m) (a : α i), |f (Function.update ω i a) - f ω| ≤ b i) :
    prob (piProb ν) (Finset.univ.filter fun ω => u ≤ |f ω - expect (piProb ν) f|) ≤
      2 * Real.exp (-(u ^ 2 / (2 * (∑ i : Fin m, (b i) ^ 2) + 2 * B * u / 3))) := by
  let μ := piProb ν
  let F : FinFiltration (∀ i, α i) m :=
    { equiv := fun k ω ω' => ∀ i : Fin m, i.val < k.val → ω i = ω' i
      isEquiv := fun k =>
        ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm, fun h1 h2 i hi => (h1 i hi).trans (h2 i hi)⟩
      refine := fun k _ _ h i hi => h i (by dsimp at hi ⊢; omega) }
  let glue : ℕ → (∀ i, α i) → (∀ i, α i) → (∀ i, α i) :=
    fun k ω ω' i => if i.val < k then ω i else ω' i
  let Mtilde : ℕ → (∀ i, α i) → ℝ := fun k ω => expect μ (fun ω' => f (glue k ω ω'))
  have hM_cond : ∀ (k : Fin (m + 1)) ω, 0 < prob μ (F.atom k ω) →
      F.condExp μ k f ω = Mtilde k.val ω := by
    intro k ω hpos
    let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i.val < k.val) α
    let p_pre : (∀ i : {i : Fin m // i.val < k.val}, α i.1) → ℝ := fun x => ∏ i, ν i.1 (x i)
    let p_suf : (∀ i : {i : Fin m // ¬ i.val < k.val}, α i.1) → ℝ := fun y => ∏ i, ν i.1 (y i)
    have hsum_pre : ∑ x, p_pre x = 1 := by
      have h := (Fintype.prod_sum fun (i : {i : Fin m // i.val < k.val}) (a : α i.1) => (ν i.1).toFun a).symm
      simpa [p_pre, fun i : {i : Fin m // i.val < k.val} => (ν i.1).sum_eq_one] using h
    have hprob_eq : ∀ x y, μ.toFun (e.symm (x, y)) = p_pre x * p_suf y := by
      intro x y
      change ∏ i : Fin m, ν i (e.symm (x, y) i) = _
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m => i.val < k.val)]
      congr 1
      · refine Fintype.prod_congr _ _ fun i => by simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
      · refine Fintype.prod_congr _ _ fun i => by simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
    let xω : ∀ i : {i : Fin m // i.val < k.val}, α i.1 := fun i => ω i.1
    have hglue_eq : ∀ x y, glue k.val ω (e.symm (x, y)) = e.symm (xω, y) := by
      intro x y; ext i
      by_cases hi : i.val < k.val <;> simp [glue, e, xω, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    have hMt : Mtilde k.val ω = ∑ y, p_suf y * f (e.symm (xω, y)) := by
      dsimp [Mtilde, expect]
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      calc ∑ x, ∑ y, μ.toFun (e.symm (x, y)) * f (glue k.val ω (e.symm (x, y)))
          = ∑ x, p_pre x * ∑ y, p_suf y * f (e.symm (xω, y)) := by
              refine Fintype.sum_congr _ _ fun x => ?_
              rw [Finset.mul_sum]
              refine Fintype.sum_congr _ _ fun y => by rw [hprob_eq, hglue_eq]; ring
        _ = ∑ y, p_suf y * f (e.symm (xω, y)) := by rw [← Finset.sum_mul, hsum_pre, one_mul]
    have hsum_atom : ∀ φ : (∀ i, α i) → ℝ,
        ∑ ω' ∈ F.atom k ω, μ.toFun ω' * φ ω' =
          p_pre xω * ∑ y, p_suf y * φ (e.symm (xω, y)) := by
      intro φ
      dsimp only [FinFiltration.atom]
      rw [Finset.sum_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
      have hcond_eq : ∀ x y, (∀ i : Fin m, i.val < k.val → ω i = e.symm (x, y) i) ↔ x = xω := by
        intro x y; constructor
        · intro h; ext ⟨i, hi⟩; simpa [e, xω, Equiv.piEquivPiSubtypeProd_symm_apply, hi] using (h i hi).symm
        · rintro rfl i hi; simp [e, xω, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      have hite : ∀ x y,
          (if F.equiv k ω (e.symm (x, y)) then
            μ.toFun (e.symm (x, y)) * φ (e.symm (x, y)) else 0) =
          (if x = xω then μ.toFun (e.symm (x, y)) * φ (e.symm (x, y)) else 0) := fun x y => by
        by_cases h : x = xω
        · rw [ite_eq_left ((hcond_eq x y).mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hc => h ((hcond_eq x y).mp hc)), ite_eq_right h]
      calc ∑ x, ∑ y, _
          = ∑ x, ∑ y, (if x = xω then μ.toFun (e.symm (x, y)) * φ (e.symm (x, y)) else 0) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                convert hite x y
        _ = ∑ y, μ.toFun (e.symm (xω, y)) * φ (e.symm (xω, y)) := by
              rw [Finset.sum_eq_single xω]
              · simp
              · intro x _ hne; exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
        _ = p_pre xω * ∑ y, p_suf y * φ (e.symm (xω, y)) := by
              rw [Finset.mul_sum]
              refine Fintype.sum_congr _ _ fun y => by rw [hprob_eq]; ring
    have hprob_atom : prob μ (F.atom k ω) = p_pre xω * ∑ y, p_suf y := by
      simpa [prob] using hsum_atom (fun _ => 1)
    have hsum_suf : ∑ y, p_suf y = 1 := by
      have h := (Fintype.prod_sum fun (i : {i : Fin m // ¬ i.val < k.val}) (a : α i.1) => (ν i.1).toFun a).symm
      simpa [p_suf, fun i : {i : Fin m // ¬ i.val < k.val} => (ν i.1).sum_eq_one] using h
    rw [hsum_suf, mul_one] at hprob_atom
    have hp_ne : p_pre xω ≠ 0 := hprob_atom ▸ ne_of_gt hpos
    unfold FinFiltration.condExp
    rw [ite_eq_right (ne_of_gt hpos), hsum_atom f, hprob_atom, mul_div_cancel_left₀ _ hp_ne, hMt]
  let X : Fin m → (∀ i, α i) → ℝ := fun k ω => Mtilde (k.val + 1) ω - Mtilde k.val ω
  have hM_ad : ∀ k : Fin (m + 1), F.IsAdapted k (Mtilde k.val) := by
    intro k ω ω' heq; dsimp [Mtilde]; congr 1; ext z; congr 1; ext i; dsimp [glue]
    split_ifs with hi
    · exact heq i hi
    · rfl
  have hX_ad : ∀ k : Fin m, F.IsAdapted k.succ (X k) := fun k ω ω' heq => by
    dsimp [X]
    have h1 : Mtilde (k.val + 1) ω = Mtilde (k.val + 1) ω' := hM_ad k.succ ω ω' heq
    have h2 : Mtilde k.val ω = Mtilde k.val ω' := hM_ad k.castSucc ω ω' (F.refine k ω ω' heq)
    rw [h1, h2]
  have hX_bdd_k : ∀ (k : Fin m) ω, |X k ω| ≤ b k := by
    intro k ω
    have hsub_eq : X k ω = expect μ (fun ω' => f (glue (k.val + 1) ω ω') - f (glue k.val ω ω')) := by
      dsimp [X, Mtilde]; rw [expect_sub]
    rw [hsub_eq]
    calc |∑ ω', μ.toFun ω' * (f (glue (k.val + 1) ω ω') - f (glue k.val ω ω'))|
        ≤ ∑ ω', |μ.toFun ω' * (f (glue (k.val + 1) ω ω') - f (glue k.val ω ω'))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω', μ.toFun ω' * b k := by
            refine Finset.sum_le_sum fun ω' _ => ?_
            rw [abs_mul, abs_of_nonneg (μ.nonneg ω')]
            refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg ω')
            have hupd : glue (k.val + 1) ω ω' = Function.update (glue k.val ω ω') k (ω k) := by
              ext i
              by_cases hik : i = k
              · subst hik; simp [glue]
              · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
                have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
                simp [glue, hik, hiff]
            rw [hupd]; exact hdiff _ k (ω k)
      _ = b k := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have hX_bdd : ∀ (k : Fin m) ω, |X k ω| ≤ B := fun k ω => (hX_bdd_k k ω).trans (hb_le k)
  have hX_zero : ∀ (k : Fin m) ω, 0 < prob μ (F.atom k.castSucc ω) →
      F.condExp μ k.castSucc (X k) ω = 0 := by
    intro k ω hpos
    have hM1 : F.condExp μ k.castSucc (Mtilde (k.val + 1)) ω = Mtilde k.val ω := by
      have hatom_sub : ∀ ω' ∈ F.atom k.castSucc ω, F.atom k.succ ω' ⊆ F.atom k.castSucc ω := by
        intro ω' hω' z hz
        simp only [FinFiltration.atom, Finset.mem_filter, Finset.mem_univ, true_and] at hω' hz ⊢
        intro i hi
        exact (hω' i hi).trans (hz i (Nat.lt_succ_of_lt hi))
      have hsum_eq : ∑ ω' ∈ F.atom k.castSucc ω, μ.toFun ω' * Mtilde (k.val + 1) ω' =
          ∑ ω' ∈ F.atom k.castSucc ω, μ.toFun ω' * f ω' := by
        let atoms : Finset (Finset (∀ i, α i)) := (F.atom k.castSucc ω).image (F.atom k.succ)
        have hfib : ∀ φ : (∀ i, α i) → ℝ,
            ∑ ω' ∈ F.atom k.castSucc ω, φ ω' =
              ∑ A ∈ atoms, ∑ z ∈ (F.atom k.castSucc ω).filter (fun z => F.atom k.succ z = A), φ z :=
          fun φ => (Finset.sum_fiberwise_of_maps_to
            (fun z hz => Finset.mem_image_of_mem _ hz) φ).symm
        rw [hfib, hfib]
        refine Finset.sum_congr rfl fun A hA => ?_
        obtain ⟨ω₁, hω₁, rfl⟩ := Finset.mem_image.mp hA
        have hfilt : (F.atom k.castSucc ω).filter (fun z => F.atom k.succ z = F.atom k.succ ω₁) =
            F.atom k.succ ω₁ := by
          ext z; simp only [Finset.mem_filter]; constructor
          · rintro ⟨_, heq⟩
            exact F.atom_eq_of_equiv (F.equiv_of_atom_eq heq) ▸ F.mem_atom_self k.succ z
          · intro hz
            exact ⟨hatom_sub ω₁ hω₁ hz, (F.atom_eq_of_equiv (F.equiv_of_mem_atom hz)).symm⟩
        rw [hfilt]
        rcases eq_or_lt_of_le (prob_nonneg μ (F.atom k.succ ω₁)) with hp0 | hp1
        · have hzero : ∀ z ∈ F.atom k.succ ω₁, μ.toFun z = 0 := fun z hz =>
            (Finset.sum_eq_zero_iff_of_nonneg fun w _ => μ.nonneg w).mp hp0.symm z hz
          rw [Finset.sum_eq_zero (fun z hz => by rw [hzero z hz, zero_mul]),
              Finset.sum_eq_zero (fun z hz => by rw [hzero z hz, zero_mul])]
        · have hL : ∑ z ∈ F.atom k.succ ω₁, μ.toFun z * Mtilde (k.val + 1) z =
              prob μ (F.atom k.succ ω₁) * Mtilde (k.val + 1) ω₁ := by
            calc ∑ z ∈ F.atom k.succ ω₁, μ.toFun z * Mtilde (k.val + 1) z
                = ∑ z ∈ F.atom k.succ ω₁, μ.toFun z * Mtilde (k.val + 1) ω₁ :=
                  Finset.sum_congr rfl fun z hz => by
                    have hmz : Mtilde (k.val + 1) ω₁ = Mtilde (k.val + 1) z :=
                      hM_ad k.succ ω₁ z (F.equiv_of_mem_atom hz)
                    rw [← hmz]
              _ = prob μ (F.atom k.succ ω₁) * Mtilde (k.val + 1) ω₁ := by
                  rw [← Finset.sum_mul]; rfl
          rw [hL, show Mtilde (k.val + 1) ω₁ = Mtilde k.succ.val ω₁ from rfl, ← hM_cond k.succ ω₁ hp1]
          dsimp only [FinFiltration.condExp]
          rw [ite_eq_right (ne_of_gt hp1), mul_div_cancel₀ _ (ne_of_gt hp1)]
      dsimp only [FinFiltration.condExp]
      rw [ite_eq_right (ne_of_gt hpos), hsum_eq]
      have hc := hM_cond k.castSucc ω hpos
      dsimp only [FinFiltration.condExp] at hc
      rwa [ite_eq_right (ne_of_gt hpos)] at hc
    have hM0 : F.condExp μ k.castSucc (Mtilde k.val) ω = Mtilde k.val ω := by
      have h := F.condExp_const_mul_adapted μ k.castSucc (hM_ad k.castSucc) (g := fun _ => 1) ω
      have h1 : F.condExp μ k.castSucc (fun _ => (1 : ℝ)) ω = 1 := by
        dsimp only [FinFiltration.condExp]
        rw [ite_eq_right (ne_of_gt hpos)]
        have hp_eq : ∑ x ∈ F.atom k.castSucc ω, μ.toFun x * 1 = prob μ (F.atom k.castSucc ω) := by
          simp [prob]
        rw [hp_eq, div_self (ne_of_gt hpos)]
      simpa [h1] using h
    have hsub : F.condExp μ k.castSucc (X k) ω =
        F.condExp μ k.castSucc (Mtilde (k.val + 1)) ω - F.condExp μ k.castSucc (Mtilde k.val) ω := by
      dsimp only [FinFiltration.condExp]
      rw [ite_eq_right (ne_of_gt hpos), ite_eq_right (ne_of_gt hpos), ite_eq_right (ne_of_gt hpos)]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun ω' _ => by dsimp [X]; ring
    rw [hsub, hM1, hM0, sub_self]
  have hV_bdd : ∀ ω, predVar μ F X m ω ≤ ∑ i : Fin m, (b i) ^ 2 := by
    intro ω; unfold predVar
    have hfilt : Finset.univ.filter (fun k : Fin m => k.val < m) = Finset.univ := by
      ext k; simp
    rw [hfilt]
    refine Finset.sum_le_sum fun k _ => ?_
    refine F.condExp_le_of_le μ k.castSucc (sq_nonneg (b k)) (fun ω' => ?_) ω
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd_k k ω') 2
  have htel : ∀ ω, ∑ k : Fin m, X k ω = f ω - expect μ f := by
    intro ω
    have hsum : ∑ k : Fin m, X k ω = Mtilde m ω - Mtilde 0 ω := by
      rw [← partialSum_all]
      have h : ∀ j : ℕ, j ≤ m → partialSum X j ω = Mtilde j ω - Mtilde 0 ω := by
        intro j; induction j with
        | zero => intro _; simp [partialSum_zero]
        | succ j ih =>
          intro hj
          rw [partialSum_succ X (Nat.lt_of_succ_le hj), ih (le_of_lt (Nat.lt_of_succ_le hj))]
          dsimp [X]; ring
      exact h m le_rfl
    have hm : Mtilde m ω = f ω := by
      dsimp [Mtilde]
      have hg : ∀ ω', glue m ω ω' = ω := fun ω' => by ext i; simp [glue, i.isLt]
      simp_rw [hg, expect_const]
    have h0 : Mtilde 0 ω = expect μ f := by
      dsimp [Mtilde]
      have hg : ∀ ω', glue 0 ω ω' = ω' := fun ω' => by ext i; simp [glue]
      simp_rw [hg]
    rw [hsum, hm, h0]
  have hmain := freedman_martingale_tail μ F X hB_nn
    (Finset.sum_nonneg fun i _ => sq_nonneg (b i)) hu hX_ad hX_zero hX_bdd hV_bdd
  simpa only [htel] using hmain

end Freedman

/-! ## Section 2: Dimension-Free Vector-Valued `r`-Uniform Rödl Nibble & Random Availability -/

section VectorRodlNibble

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- Maximum codegree (pair load) of resources `x, y` under weights `w`. -/
noncomputable def pairLoad (row : ι → Finset α) (w : ι → ℝ) (x y : α) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e ∧ y ∈ row e), w e

/-- Total resource load-excess `∑ x, max 0 (dx x - 1)`. -/
noncomputable def trimExcess (row : ι → Finset α) (w : ι → ℝ) : ℝ :=
  ∑ x : α, max 0 (colLoad row w x - 1)

/-- A collection `I` of rows is a hypergraph matching if distinct rows are resource-disjoint. -/
def IsHypergraphMatching (row : ι → Finset α) (I : Finset ι) : Prop :=
  ∀ e₁ ∈ I, ∀ e₂ ∈ I, e₁ ≠ e₂ → Disjoint (row e₁) (row e₂)

/-- Survival correction factor `corr U = ∏ e, ((1 - t * w e) ^ (|row e ∩ U| - 1))⁻¹`. -/
noncomputable def corrFactor (row : ι → Finset α) (w : ι → ℝ) (t : ℝ) (U : Finset α) : ℝ :=
  ∏ e : ι, ((1 - t * w e) ^ ((row e ∩ U).card - 1))⁻¹

/-- Correction parameter `δ(r, t, λ) = exp(4 * t * r^2 * λ) - 1`. -/
noncomputable def nibbleDelta (r : ℕ) (t lam : ℝ) : ℝ :=
  Real.exp (4 * t * (r : ℝ) ^ 2 * lam) - 1

/-- Conditional load-variance bound `L_var(r, t, λ)`. -/
noncomputable def nibbleLoadVar (r : ℕ) (t lam : ℝ) : ℝ :=
  let p := 1 - t
  let δ := nibbleDelta r t lam
  p * (δ + (r : ℝ) * lam * (p ^ (r - 1))⁻¹ * (1 + δ))

/-- Explicit one-round score-error upper bound for the vector-valued Rödl nibble. -/
noncomputable def nibbleOneRoundErr (r : ℕ) (t lam H : ℝ) : ℝ :=
  let p := 1 - t
  let δ := nibbleDelta r t lam
  let lv := nibbleLoadVar r t lam
  16 * t ^ 2 * H +
    Real.sqrt (4 * t * H) +
    4 * Real.sqrt lv * H +
    Real.sqrt (4 * (((p ^ r)⁻¹ + 2) * (1 + δ) * H + 2 * δ * H ^ 2))

private lemma nibbleDelta_nonneg {r : ℕ} {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    0 ≤ nibbleDelta r t lam := by
  unfold nibbleDelta
  linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * t * (r : ℝ) ^ 2 * lam)]

private lemma nibbleDelta_mono {r : ℕ} {t lam₁ lam₂ : ℝ} (ht : 0 ≤ t) (hle : lam₁ ≤ lam₂) :
    nibbleDelta r t lam₁ ≤ nibbleDelta r t lam₂ := by
  unfold nibbleDelta
  linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * t * (r : ℝ) ^ 2))]

private lemma nibbleLoadVar_nonneg {r : ℕ} {t lam : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hlam : 0 ≤ lam) :
    0 ≤ nibbleLoadVar r t lam := by
  unfold nibbleLoadVar
  have hp : 0 < 1 - t := sub_pos.mpr ht1
  have hd : 0 ≤ nibbleDelta r t lam := nibbleDelta_nonneg ht0 hlam
  positivity

private lemma nibbleLoadVar_mono {r : ℕ} {t lam₁ lam₂ : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlam₁ : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    nibbleLoadVar r t lam₁ ≤ nibbleLoadVar r t lam₂ := by
  unfold nibbleLoadVar
  have hp : 0 < 1 - t := sub_pos.mpr ht1
  have hd1 := nibbleDelta_nonneg (r := r) ht0 hlam₁
  have hd := nibbleDelta_mono (r := r) ht0 hle
  have hlam₂ : 0 ≤ lam₂ := hlam₁.trans hle
  have hp0 : 0 ≤ 1 - t := le_of_lt hp
  have h1 : (r : ℝ) * lam₁ * ((1 - t) ^ (r - 1))⁻¹ * (1 + nibbleDelta r t lam₁) ≤
      (r : ℝ) * lam₂ * ((1 - t) ^ (r - 1))⁻¹ * (1 + nibbleDelta r t lam₂) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r))
        (inv_nonneg.mpr (pow_nonneg hp0 _)))
      (by linarith) (by linarith)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hlam₂) (inv_nonneg.mpr (pow_nonneg hp0 _)))
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp)

private lemma nibbleOneRoundErr_mono_lam {r : ℕ} {t lam₁ lam₂ H : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hlam₁ : 0 ≤ lam₁) (hH : 0 ≤ H) (hle : lam₁ ≤ lam₂) :
    nibbleOneRoundErr r t lam₁ H ≤ nibbleOneRoundErr r t lam₂ H := by
  unfold nibbleOneRoundErr
  have hp : 0 < 1 - t := sub_pos.mpr ht1
  have hd := nibbleDelta_mono (r := r) ht0 hle
  have hlv := nibbleLoadVar_mono (r := r) ht0 ht1 hlam₁ hle
  have hd1 := nibbleDelta_nonneg (r := r) ht0 hlam₁
  have hs1 : Real.sqrt (nibbleLoadVar r t lam₁) ≤ Real.sqrt (nibbleLoadVar r t lam₂) :=
    Real.sqrt_le_sqrt hlv
  have hpr_nn : 0 ≤ (((1 - t) ^ r)⁻¹ + 2) * H := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have hs2 : Real.sqrt (4 * ((((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lam₁) * H +
        2 * nibbleDelta r t lam₁ * H ^ 2)) ≤
      Real.sqrt (4 * ((((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lam₂) * H +
        2 * nibbleDelta r t lam₂ * H ^ 2)) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg H])
  nlinarith

private lemma real_one_le_prod {κ : Type*} (s : Finset κ) (f : κ → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have hale := hle a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (ha0.trans hale)

private lemma real_prod_le_one {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod s f (fun _ => 1) h0 h1

private lemma pow_pred_inv_mul_pow {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    (p ^ (k - 1))⁻¹ * p ^ k = p := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rhs; rw [hk_eq, pow_succ]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hp)), one_mul]

private lemma half_add_div_two_sqrt {a : ℝ} (ha : 0 < a) :
    Real.sqrt a / 2 + a / (2 * Real.sqrt a) = Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  field_simp [ne_of_gt hs]; rw [Real.sq_sqrt (le_of_lt ha)]; ring

private lemma inv_one_sub_le_exp_two_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    (1 - a)⁻¹ ≤ Real.exp (2 * a) := by
  have h1a : 0 < 1 - a := by linarith
  have h3 : 1 ≤ (1 - a) * Real.exp (2 * a) := by nlinarith [Real.add_one_le_exp (2 * a)]
  exact (inv_le_iff_one_le_mul₀ h1a).mpr (by linarith)

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] in
/-- Dimension-free squared-norm expansion for any real inner product space `E`. -/
private lemma norm_sum_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (a : ι → ℝ) (c : ι → E) :
    ‖∑ e ∈ s, a e • c e‖ ^ 2 =
      ∑ e ∈ s, ∑ f ∈ s, a e * a f * inner ℝ (c e) (c f) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

omit [DecidableEq ι] in
/-- Sum of row weights is at most `|α|` whenever loads are `≤ 1` and rows are nonempty. -/
private lemma sum_weights_le_card (row : ι → Finset α) (hpos : ∀ e, 1 ≤ (row e).card)
    (w : ι → ℝ) (hw : ∀ e, 0 ≤ w e) (hload : ∀ x : α, colLoad row w x ≤ 1) :
    ∑ e : ι, w e ≤ (Fintype.card α : ℝ) := by
  calc ∑ e : ι, w e
      ≤ ∑ e : ι, ((row e).card : ℝ) * w e :=
          Finset.sum_le_sum fun e _ => by
            have h1 : (1 : ℝ) ≤ (row e).card := by exact_mod_cast hpos e
            nlinarith [hw e]
    _ = ∑ e : ι, ∑ x ∈ row e, w e := Finset.sum_congr rfl fun e _ => by simp
    _ = ∑ x : α, colLoad row w x := by
          unfold colLoad
          simp_rw [Finset.sum_filter]
          calc ∑ e : ι, ∑ x ∈ row e, w e
              = ∑ e : ι, ∑ x : α, if x ∈ row e then w e else 0 :=
                Finset.sum_congr rfl fun e _ => by
                  rw [← Finset.sum_filter]; congr 1; ext x; simp
            _ = ∑ x : α, ∑ e : ι, if x ∈ row e then w e else 0 := Finset.sum_comm
    _ ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ => hload x
    _ = (Fintype.card α : ℝ) := by simp

omit [Fintype α] [DecidableEq ι] in
private lemma corrFactor_ge_one (row : ι → Finset α) (w : ι → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) (hw_nn : ∀ e, 0 ≤ w e) (hw_le : ∀ e, w e ≤ 1) (U : Finset α) :
    1 ≤ corrFactor row w t U := by
  unfold corrFactor
  refine real_one_le_prod Finset.univ _ fun e _ => ?_
  have h1 : 0 < 1 - t * w e := by nlinarith [hw_nn e, hw_le e]
  have h2 : 1 - t * w e ≤ 1 := by nlinarith [hw_nn e]
  exact (one_le_inv₀ (pow_pos h1 _)).mpr (pow_le_one₀ (le_of_lt h1) h2)

omit [Fintype α] [DecidableEq ι] in
private lemma corrFactor_le_one_add_delta (row : ι → Finset α) {r : ℕ}
    (w : ι → ℝ) {t lam : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hw_nn : ∀ e, 0 ≤ w e) (hw_le : ∀ e, w e ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam)
    {U : Finset α} (hU : U.card ≤ 2 * r) :
    corrFactor row w t U ≤ 1 + nibbleDelta r t lam := by
  unfold corrFactor nibbleDelta
  rw [show 1 + (Real.exp (4 * t * (r : ℝ) ^ 2 * lam) - 1) =
    Real.exp (4 * t * (r : ℝ) ^ 2 * lam) by ring]
  have hstep : ∀ e : ι,
      ((1 - t * w e) ^ ((row e ∩ U).card - 1))⁻¹ ≤
        Real.exp (2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)) := by
    intro e
    have ha0 : 0 ≤ t * w e := mul_nonneg ht0 (hw_nn e)
    have ha1 : t * w e ≤ 1 / 2 := by nlinarith [hw_le e]
    rw [← inv_pow]
    calc ((1 - t * w e)⁻¹) ^ ((row e ∩ U).card - 1)
        ≤ (Real.exp (2 * (t * w e))) ^ ((row e ∩ U).card - 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_one_sub_le_exp_two_mul ha0 ha1) _
      _ = Real.exp (2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : ∏ e : ι, ((1 - t * w e) ^ ((row e ∩ U).card - 1))⁻¹ ≤
      Real.exp (∑ e : ι, 2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)) := by
    calc ∏ e : ι, ((1 - t * w e) ^ ((row e ∩ U).card - 1))⁻¹
        ≤ ∏ e : ι, Real.exp (2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)) :=
          real_prod_le_prod Finset.univ _ _
            (fun e _ => inv_nonneg.mpr (pow_nonneg (by nlinarith [hw_nn e, hw_le e]) _))
            (fun e _ => hstep e)
      _ = Real.exp (∑ e : ι, 2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)) :=
          (Real.exp_sum _ _).symm
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hnat : ∀ k : ℕ, 2 * (k - 1) ≤ k * (k - 1) := fun k => by
    cases k with
    | zero => simp
    | succ k => cases k with
      | zero => simp
      | succ k => nlinarith
  have h2 : 2 * ∑ e : ι, w e * (((row e ∩ U).card - 1 : ℕ) : ℝ) ≤
      ∑ p ∈ U.offDiag, pairLoad row w p.1 p.2 := by
    calc 2 * ∑ e : ι, w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)
        = ∑ e : ι, w e * ((2 * ((row e ∩ U).card - 1) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by push_cast; ring
      _ ≤ ∑ e : ι, w e * (((row e ∩ U).card * ((row e ∩ U).card - 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast hnat (row e ∩ U).card) (hw_nn e)
      _ = ∑ e : ι, w e * ((row e ∩ U).offDiag.card : ℝ) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.offDiag_card]
            congr 1; exact_mod_cast (by
              cases (row e ∩ U).card with
              | zero => simp
              | succ k => rw [Nat.mul_sub_left_distrib, mul_one])
      _ = ∑ e : ι, ∑ p ∈ U.offDiag, if p.1 ∈ row e ∧ p.2 ∈ row e then w e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hset : (row e ∩ U).offDiag = U.offDiag.filter fun p => p.1 ∈ row e ∧ p.2 ∈ row e := by
              ext ⟨x, y⟩; simp only [Finset.mem_offDiag, Finset.mem_inter, Finset.mem_filter]; tauto
            rw [hset]
      _ = ∑ p ∈ U.offDiag, pairLoad row w p.1 p.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by unfold pairLoad; rw [Finset.sum_filter]
  have hoff : ∑ p ∈ U.offDiag, pairLoad row w p.1 p.2 ≤ ((U.card * U.card : ℕ) : ℝ) * lam := by
    calc ∑ p ∈ U.offDiag, pairLoad row w p.1 p.2
        ≤ ∑ _p ∈ U.offDiag, lam := Finset.sum_le_sum fun p hp =>
            hpair p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      _ = (U.offDiag.card : ℝ) * lam := by simp
      _ ≤ ((U.card * U.card : ℕ) : ℝ) * lam := by
            refine mul_le_mul_of_nonneg_right ?_ hlam_nn
            rw [Finset.offDiag_card]
            exact_mod_cast Nat.sub_le (U.card * U.card) U.card
  have hU_sq : ((U.card * U.card : ℕ) : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by
    have hUr : (U.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hU
    push_cast; nlinarith
  calc ∑ e : ι, 2 * t * w e * (((row e ∩ U).card - 1 : ℕ) : ℝ)
      = 2 * t * ∑ e : ι, w e * (((row e ∩ U).card - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 2 * t * (((U.card * U.card : ℕ) : ℝ) / 2 * lam) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = t * ((U.card * U.card : ℕ) : ℝ) * lam := by ring
    _ ≤ t * (4 * (r : ℝ) ^ 2) * lam :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_sq ht0) hlam_nn
    _ = 4 * t * (r : ℝ) ^ 2 * lam := by ring

private lemma nibble_trim_expect_le
    (row : ι → Finset α) {r : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) {t lam H : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hw_le1 : ∀ e, w e ≤ 1)
    (hload : ∀ x : α, colLoad row w x ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam)
    (Y : Finset (ι ⊕ α)) (probF : (ι ⊕ α) → ℝ)
    (hprobF : ∀ z ∈ Y, 0 ≤ probF z ∧ probF z ≤ 1)
    (fSupp : (ι ⊕ α) → Finset α)
    (hEY : ∀ U : Finset α,
      prodExpect Y probF (fun S => if Disjoint S (Finset.univ.filter fun z => ¬ Disjoint (fSupp z) U) then 1 else 0) =
        (1 - t) ^ U.card * corrFactor row w t U) :
    let p := 1 - t
    let lv := nibbleLoadVar r t lam
    let inc : Finset α → Finset (ι ⊕ α) := fun U => Finset.univ.filter fun z => ¬ Disjoint (fSupp z) U
    let survives : Finset (ι ⊕ α) → Finset α → Prop := fun S U => Disjoint S (inc U)
    let Yind : Finset α → Finset (ι ⊕ α) → ℝ := fun U S => if survives S U then 1 else 0
    let wRaw : Finset (ι ⊕ α) → ι → ℝ := fun S e => (p ^ ((row e).card - 1))⁻¹ * w e * Yind (row e) S
    prodExpect Y probF (fun S => trimExcess row (wRaw S)) ≤ Real.sqrt lv * H := by
  intro p lv inc survives Yind wRaw
  set δ : ℝ := nibbleDelta r t lam
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hδ_nn : 0 ≤ δ := nibbleDelta_nonneg (le_of_lt ht0) hlam_nn
  have hlv_nn : 0 ≤ lv := nibbleLoadVar_nonneg (le_of_lt ht0) (by linarith) hlam_nn
  have hEY' : ∀ U : Finset α, prodExpect Y probF (Yind U) = p ^ U.card * corrFactor row w t U := fun U =>
    (prodExpect_congr fun S _ => by by_cases hd : Disjoint S (inc U) <;> simp [Yind, survives, inc, hd]).trans (hEY U)
  have hY_mul : ∀ U V S, Yind U S * Yind V S = Yind (U ∪ V) S := by
    intro U V S
    have hiff : survives S U ∧ survives S V ↔ survives S (U ∪ V) := by
      constructor
      · rintro ⟨h1, h2⟩
        dsimp only [survives] at h1 h2 ⊢
        rw [Finset.disjoint_left] at h1 h2 ⊢
        intro z hz hmem
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_union_right] at hmem
        by_cases hd1 : Disjoint (fSupp z) U
        · exact h2 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd2 => hmem ⟨hd1, hd2⟩⟩)
        · exact h1 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd1⟩)
      · intro h
        dsimp only [survives] at h
        rw [Finset.disjoint_left] at h
        refine ⟨?_, ?_⟩ <;> (dsimp only [survives]; rw [Finset.disjoint_left]; intro z hz hmem)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_left)⟩)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_right)⟩)
    by_cases h1 : survives S U <;> by_cases h2 : survives S V
    · simp [Yind, h1, h2, hiff.mp ⟨h1, h2⟩]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h2 (hiff.mpr h).2]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
  let A₄ : Finset (ι ⊕ α) → ℝ := fun S => trimExcess row (wRaw S)
  have hret : prodExpect Y probF A₄ ≤ Real.sqrt lv * H := by
    have hload_var : ∀ x : α,
        prodExpect Y probF (fun S => Yind {x} S * (colLoad row (wRaw S) x - colLoad row w x) ^ 2) ≤ lv := by
      intro x
      let Ix : Finset ι := Finset.univ.filter fun e : ι => x ∈ row e
      have hexp_pt : ∀ S, Yind {x} S * (colLoad row (wRaw S) x - colLoad row w x) ^ 2 =
          ∑ e ∈ Ix, ∑ f ∈ Ix,
            ((p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f * Yind (row e ∪ row f) S +
              (-(w f * (p ^ ((row e).card - 1))⁻¹ * w e)) * Yind (row e) S +
              (-(w e * (p ^ ((row f).card - 1))⁻¹ * w f)) * Yind (row f) S +
              w e * w f * Yind {x} S) := fun S => by
        change Yind {x} S * (∑ e ∈ Ix, wRaw S e - ∑ e ∈ Ix, w e) ^ 2 = _
        rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        have hYxe : Yind {x} S * Yind (row e) S = Yind (row e) S := by
          rw [hY_mul, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).2)]
        have hYxf : Yind {x} S * Yind (row f) S = Yind (row f) S := by
          rw [hY_mul, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hf).2)]
        have hYxef : Yind {x} S * Yind (row e) S * Yind (row f) S = Yind (row e ∪ row f) S := by
          rw [hYxe, hY_mul]
        dsimp [wRaw]
        calc Yind {x} S * (((p ^ ((row e).card - 1))⁻¹ * w e * Yind (row e) S - w e) *
                ((p ^ ((row f).card - 1))⁻¹ * w f * Yind (row f) S - w f))
            = (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
                (Yind {x} S * Yind (row e) S * Yind (row f) S) +
              (-(w f * (p ^ ((row e).card - 1))⁻¹ * w e)) * (Yind {x} S * Yind (row e) S) +
              (-(w e * (p ^ ((row f).card - 1))⁻¹ * w f)) * (Yind {x} S * Yind (row f) S) +
              w e * w f * Yind {x} S := by ring
          _ = _ := by rw [hYxef, hYxe, hYxf]
      simp_rw [hexp_pt, prodExpect_sum, prodExpect_add, prodExpect_const_mul, hEY']
      have hYx_corr : corrFactor row w t {x} = 1 := by
        unfold corrFactor; refine Finset.prod_eq_one fun e _ => ?_
        have hle1 : (row e ∩ {x}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        rw [show (row e ∩ {x}).card - 1 = 0 by omega, pow_zero, inv_one]
      have hterm : ∀ e ∈ Ix, ∀ f ∈ Ix,
          (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
              (p ^ (row e ∪ row f).card * corrFactor row w t (row e ∪ row f)) +
            (-(w f * (p ^ ((row e).card - 1))⁻¹ * w e)) *
              (p ^ (row e).card * corrFactor row w t (row e)) +
            (-(w e * (p ^ ((row f).card - 1))⁻¹ * w f)) *
              (p ^ (row f).card * corrFactor row w t (row f)) +
            w e * w f * (p ^ ({x} : Finset α).card * corrFactor row w t {x}) ≤
          p * w e * w f *
            (δ + if 2 ≤ (row e ∩ row f).card then (p ^ (r - 1))⁻¹ * (1 + δ) else 0) := by
        intro e he f hf
        have hxi : 1 ≤ (row e ∩ row f).card :=
          Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩⟩
        have hp_e : (p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card = p :=
          pow_pred_inv_mul_pow hp_pos (hsize e).1
        have hp_f : (p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card = p :=
          pow_pred_inv_mul_pow hp_pos (hsize f).1
        have hp_ef : (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ *
            p ^ (row e ∪ row f).card = p * (p ^ ((row e ∩ row f).card - 1))⁻¹ := by
          have hpow : p ^ (row e ∪ row f).card * p ^ (row e ∩ row f).card =
              p ^ (row e).card * p ^ (row f).card := by
            rw [← pow_add, ← pow_add, Finset.card_union_add_card_inter]
          have he_pow : p ^ (row e).card = p * p ^ ((row e).card - 1) := by
            have := pow_pred_inv_mul_pow hp_pos (hsize e).1
            have hne := pow_ne_zero ((row e).card - 1) (ne_of_gt hp_pos)
            calc p ^ (row e).card = p ^ ((row e).card - 1) * ((p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
              _ = p * p ^ ((row e).card - 1) := by rw [this, mul_comm]
          have hf_pow : p ^ (row f).card = p * p ^ ((row f).card - 1) := by
            have := pow_pred_inv_mul_pow hp_pos (hsize f).1
            have hne := pow_ne_zero ((row f).card - 1) (ne_of_gt hp_pos)
            calc p ^ (row f).card = p ^ ((row f).card - 1) * ((p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
              _ = p * p ^ ((row f).card - 1) := by rw [this, mul_comm]
          have hi_pow : p ^ (row e ∩ row f).card = p * p ^ ((row e ∩ row f).card - 1) := by
            have := pow_pred_inv_mul_pow hp_pos hxi
            have hne := pow_ne_zero ((row e ∩ row f).card - 1) (ne_of_gt hp_pos)
            calc p ^ (row e ∩ row f).card = p ^ ((row e ∩ row f).card - 1) * ((p ^ ((row e ∩ row f).card - 1))⁻¹ * p ^ (row e ∩ row f).card) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
              _ = p * p ^ ((row e ∩ row f).card - 1) := by rw [this, mul_comm]
          field_simp [pow_ne_zero _ (ne_of_gt hp_pos)]
          rw [he_pow, hf_pow, hi_pow] at hpow
          have hcancel : p * (p ^ (row e ∪ row f).card * p ^ ((row e ∩ row f).card - 1)) =
              p * (p ^ ((row e).card - 1) * p ^ ((row f).card - 1) * p) := by linarith
          exact mul_left_cancel₀ (ne_of_gt hp_pos) hcancel
        have hlhs_eq :
            (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
                (p ^ (row e ∪ row f).card * corrFactor row w t (row e ∪ row f)) +
              (-(w f * (p ^ ((row e).card - 1))⁻¹ * w e)) *
                (p ^ (row e).card * corrFactor row w t (row e)) +
              (-(w e * (p ^ ((row f).card - 1))⁻¹ * w f)) *
                (p ^ (row f).card * corrFactor row w t (row f)) +
              w e * w f * (p ^ ({x} : Finset α).card * corrFactor row w t {x}) =
            p * w e * w f *
              ((p ^ ((row e ∩ row f).card - 1))⁻¹ * corrFactor row w t (row e ∪ row f) -
                corrFactor row w t (row e) - corrFactor row w t (row f) + 1) := by
          rw [hYx_corr, Finset.card_singleton, pow_one, mul_one]
          have h1 : (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
                (p ^ (row e ∪ row f).card * corrFactor row w t (row e ∪ row f)) =
              p * w e * w f * ((p ^ ((row e ∩ row f).card - 1))⁻¹ * corrFactor row w t (row e ∪ row f)) := by
            calc _ = ((p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * p ^ (row e ∪ row f).card) *
                  w e * w f * corrFactor row w t (row e ∪ row f) := by ring
              _ = _ := by rw [hp_ef]; ring
          have h2 : -(w f * (p ^ ((row e).card - 1))⁻¹ * w e) *
                (p ^ (row e).card * corrFactor row w t (row e)) =
              -(p * w e * w f * corrFactor row w t (row e)) := by
            calc _ = -(((p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card) * w e * w f *
                  corrFactor row w t (row e)) := by ring
              _ = _ := by rw [hp_e]
          have h3 : -(w e * (p ^ ((row f).card - 1))⁻¹ * w f) *
                (p ^ (row f).card * corrFactor row w t (row f)) =
              -(p * w e * w f * corrFactor row w t (row f)) := by
            calc _ = -(((p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card) * w e * w f *
                  corrFactor row w t (row f)) := by ring
              _ = _ := by rw [hp_f]
          linarith
        rw [hlhs_eq]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (le_of_lt hp_pos) (hw_nn e)) (hw_nn f))
        have hce_lo := corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 (row e)
        have hcf_lo := corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 (row f)
        have hcef_hi := corrFactor_le_one_add_delta row w (le_of_lt ht0) ht1 hlam_nn hw_nn hw_le1 hpair
          ((Finset.card_union_le _ _).trans (by have := (hsize e).2; have := (hsize f).2; omega) :
            (row e ∪ row f).card ≤ 2 * r)
        by_cases h2 : 2 ≤ (row e ∩ row f).card
        · rw [ite_eq_left h2]
          have hsub_le : (row e ∩ row f).card - 1 ≤ r - 1 := by
            have := (Finset.card_le_card (Finset.inter_subset_left (s₁ := row e) (s₂ := row f))).trans (hsize e).2
            omega
          have hpinv := inv_anti₀ (pow_pos hp_pos (r - 1))
            (pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) hsub_le)
          have hcef_nn : 0 ≤ corrFactor row w t (row e ∪ row f) :=
            le_trans zero_le_one (corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 _)
          have hmul := mul_le_mul hpinv hcef_hi hcef_nn (by positivity)
          linarith
        · rw [ite_eq_right h2, show (row e ∩ row f).card - 1 = 0 by omega, pow_zero, inv_one, one_mul]
          linarith
      calc ∑ e ∈ Ix, ∑ f ∈ Ix, _
          ≤ ∑ e ∈ Ix, ∑ f ∈ Ix,
              p * w e * w f *
                (δ + if 2 ≤ (row e ∩ row f).card then (p ^ (r - 1))⁻¹ * (1 + δ) else 0) :=
            Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f hf => hterm e he f hf
        _ = p * (δ * (colLoad row w x) ^ 2 +
              (p ^ (r - 1))⁻¹ * (1 + δ) *
                ∑ e ∈ Ix, w e * ∑ f ∈ Ix, if 2 ≤ (row e ∩ row f).card then w f else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
            · rw [sq, colLoad, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => by ring
            · rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
        _ ≤ p * (δ + (r : ℝ) * lam * (p ^ (r - 1))⁻¹ * (1 + δ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
            have hdx_sq : (colLoad row w x) ^ 2 ≤ 1 := by
              have h0 : 0 ≤ colLoad row w x := Finset.sum_nonneg fun e _ => hw_nn e
              nlinarith [hload x]
            have h2nd : ∑ e ∈ Ix, w e * ∑ f ∈ Ix, (if 2 ≤ (row e ∩ row f).card then w f else 0) ≤
                (r : ℝ) * lam := by
              calc ∑ e ∈ Ix, w e * ∑ f ∈ Ix, (if 2 ≤ (row e ∩ row f).card then w f else 0)
                  ≤ ∑ e ∈ Ix, w e * ∑ y ∈ (row e).erase x, pairLoad row w x y := by
                      refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hw_nn e)
                      calc ∑ f ∈ Ix, (if 2 ≤ (row e ∩ row f).card then w f else 0)
                          ≤ ∑ f ∈ Ix, ∑ y ∈ (row e).erase x, if y ∈ row f then w f else 0 := by
                              refine Finset.sum_le_sum fun f hf => ?_
                              by_cases h2 : 2 ≤ (row e ∩ row f).card
                              · rw [ite_eq_left h2]
                                have hne : ((row e ∩ row f).erase x).Nonempty := by
                                  rw [Finset.nonempty_iff_ne_empty]; intro hemp
                                  have hcard := Finset.card_erase_of_mem
                                    (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩)
                                  rw [hemp, Finset.card_empty] at hcard; omega
                                obtain ⟨y, hy⟩ := hne
                                have hy_int := Finset.mem_inter.mp (Finset.mem_erase.mp hy).2
                                calc w f = if y ∈ row f then w f else 0 := by simp [hy_int.2]
                                  _ ≤ _ := Finset.single_le_sum
                                      (f := fun y' => if y' ∈ row f then w f else 0)
                                      (fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl)
                                      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hy_int.1⟩)
                              · rw [ite_eq_right h2]
                                exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl
                        _ = ∑ y ∈ (row e).erase x, ∑ f ∈ Ix, if y ∈ row f then w f else 0 := Finset.sum_comm
                        _ = ∑ y ∈ (row e).erase x, pairLoad row w x y :=
                              Finset.sum_congr rfl fun y _ => by
                                unfold pairLoad; rw [← Finset.sum_filter]; congr 1; ext f; simp [Ix]
                _ ≤ ∑ e ∈ Ix, w e * ((r : ℝ) * lam) :=
                      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
                        (calc ∑ y ∈ (row e).erase x, pairLoad row w x y
                            ≤ ∑ _y ∈ (row e).erase x, lam := Finset.sum_le_sum fun y hy =>
                                hpair x y (Finset.mem_erase.mp hy).1.symm
                          _ = (((row e).erase x).card : ℝ) * lam := by simp
                          _ ≤ (r : ℝ) * lam := mul_le_mul_of_nonneg_right
                                (by exact_mod_cast (Finset.card_erase_le.trans (hsize e).2)) hlam_nn)
                        (hw_nn e)
                _ = colLoad row w x * ((r : ℝ) * lam) := (Finset.sum_mul _ _ _).symm
                _ ≤ 1 * ((r : ℝ) * lam) := mul_le_mul_of_nonneg_right (hload x) (by positivity)
                _ = (r : ℝ) * lam := one_mul _
            nlinarith [mul_le_mul_of_nonneg_left h2nd (by positivity : 0 ≤ (p ^ (r - 1))⁻¹ * (1 + δ))]
        _ = lv := rfl
    have hex_x : ∀ x : α,
        prodExpect Y probF (fun S => max 0 (colLoad row (wRaw S) x - 1)) ≤ Real.sqrt lv := by
      intro x
      have hquad : ∀ a : ℝ, 0 < a →
          prodExpect Y probF (fun S => max 0 (colLoad row (wRaw S) x - 1)) ≤ a / 2 + lv / (2 * a) := by
        intro a ha
        have hpt : ∀ S ⊆ Y, max 0 (colLoad row (wRaw S) x - 1) ≤
            Yind {x} S * (a / 2 + (colLoad row (wRaw S) x - colLoad row w x) ^ 2 / (2 * a)) := by
          intro S _
          by_cases hs : survives S {x}
          · simp only [Yind, hs, ↓reduceIte, one_mul]
            exact (max_le_max_left 0 (by linarith [hload x])).trans (max_zero_le_quad_bound ha)
          · have h0 : colLoad row (wRaw S) x = 0 := by
              unfold colLoad; refine Finset.sum_eq_zero fun e he => ?_
              have hxe : x ∈ row e := (Finset.mem_filter.mp he).2
              have hns : ¬ survives S (row e) := fun h =>
                hs (h.mono_right fun z hz => by
                  simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  exact fun hd => hz (hd.mono_right (Finset.singleton_subset_iff.mpr hxe)))
              simp [wRaw, Yind, hns]
            simp [Yind, hs, h0]
        calc prodExpect Y probF (fun S => max 0 (colLoad row (wRaw S) x - 1))
            ≤ prodExpect Y probF (fun S =>
                (a / 2) * Yind {x} S + (1 / (2 * a)) * (Yind {x} S * (colLoad row (wRaw S) x - colLoad row w x) ^ 2)) :=
              prodExpect_mono hprobF fun S hS =>
                (hpt S hS).trans (le_of_eq (by ring))
          _ = (a / 2) * prodExpect Y probF (Yind {x}) +
                (1 / (2 * a)) * prodExpect Y probF (fun S => Yind {x} S * (colLoad row (wRaw S) x - colLoad row w x) ^ 2) := by
              rw [prodExpect_add, prodExpect_const_mul, prodExpect_const_mul]
          _ ≤ (a / 2) * 1 + (1 / (2 * a)) * lv := by
              have hEx : prodExpect Y probF (Yind {x}) = p := by
                rw [hEY', Finset.card_singleton, pow_one]
                have hc : corrFactor row w t {x} = 1 := by
                  unfold corrFactor; refine Finset.prod_eq_one fun e _ => ?_
                  have hle1 : (row e ∩ {x}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
                  rw [show (row e ∩ {x}).card - 1 = 0 by omega, pow_zero, inv_one]
                rw [hc, mul_one]
              rw [hEx]
              have hap : (a / 2) * p ≤ (a / 2) * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt hp_lt1) (div_nonneg (le_of_lt ha) (by norm_num))
              have hvl : (1 / (2 * a)) * prodExpect Y probF
                    (fun S => Yind {x} S * (colLoad row (wRaw S) x - colLoad row w x) ^ 2) ≤
                  (1 / (2 * a)) * lv :=
                mul_le_mul_of_nonneg_left (hload_var x) (div_nonneg zero_le_one (mul_nonneg (by norm_num) (le_of_lt ha)))
              exact add_le_add hap hvl
          _ = a / 2 + lv / (2 * a) := by ring
      rcases eq_or_lt_of_le hlv_nn with h0 | hpos
      · rw [← h0, Real.sqrt_zero]; by_contra hgt; push Not at hgt
        have h := hquad (prodExpect Y probF (fun S => max 0 (colLoad row (wRaw S) x - 1))) hgt
        rw [← h0, zero_div, add_zero] at h; linarith
      · have hs_pos : 0 < Real.sqrt lv := Real.sqrt_pos.mpr hpos
        have h := hquad (Real.sqrt lv) hs_pos
        linarith [half_add_div_two_sqrt hpos]
    calc prodExpect Y probF A₄
        = ∑ x : α, prodExpect Y probF (fun S => max 0 (colLoad row (wRaw S) x - 1)) := by
            unfold A₄ trimExcess; exact prodExpect_sum _ _ _ _
      _ ≤ ∑ _x : α, Real.sqrt lv := Finset.sum_le_sum fun x _ => hex_x x
      _ = Real.sqrt lv * (Fintype.card α : ℝ) := by simp [mul_comm]
      _ ≤ Real.sqrt lv * H := mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg _)
  exact hret

private lemma nibble_score_mse_expect_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (row : ι → Finset α) {r : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) (c : ι → E) {t lam H : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hw_le1 : ∀ e, w e ≤ 1) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (hload : ∀ x : α, colLoad row w x ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam)
    (Y : Finset (ι ⊕ α)) (probF : (ι ⊕ α) → ℝ)
    (fSupp : (ι ⊕ α) → Finset α)
    (hEY : ∀ U : Finset α,
      prodExpect Y probF (fun S => if Disjoint S (Finset.univ.filter fun z => ¬ Disjoint (fSupp z) U) then 1 else 0) =
        (1 - t) ^ U.card * corrFactor row w t U) :
    let p := 1 - t
    let F : E := ∑ e : ι, w e • c e
    let δ := nibbleDelta r t lam
    let inc : Finset α → Finset (ι ⊕ α) := fun U => Finset.univ.filter fun z => ¬ Disjoint (fSupp z) U
    let survives : Finset (ι ⊕ α) → Finset α → Prop := fun S U => Disjoint S (inc U)
    let Yind : Finset α → Finset (ι ⊕ α) → ℝ := fun U S => if survives S U then 1 else 0
    let wRaw : Finset (ι ⊕ α) → ι → ℝ := fun S e => (p ^ ((row e).card - 1))⁻¹ * w e * Yind (row e) S
    let μ₃ : ℝ := ((p ^ r)⁻¹ + 2) * (1 + δ) * H + 2 * δ * H ^ 2
    prodExpect Y probF (fun S => ‖(∑ e : ι, wRaw S e • c e) - p • F‖ ^ 2) ≤ μ₃ := by
  intro p F δ inc survives Yind wRaw μ₃
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg _).trans hH
  have hδ_nn : 0 ≤ δ := nibbleDelta_nonneg (le_of_lt ht0) hlam_nn
  have hsum_w : ∑ e : ι, w e ≤ H :=
    (sum_weights_le_card row (fun e => (hsize e).1) w hw_nn hload).trans hH
  have hEY' : ∀ U : Finset α, prodExpect Y probF (Yind U) = p ^ U.card * corrFactor row w t U := fun U =>
    (prodExpect_congr fun S _ => by by_cases hd : Disjoint S (inc U) <;> simp [Yind, survives, inc, hd]).trans (hEY U)
  have hY_mul : ∀ U V S, Yind U S * Yind V S = Yind (U ∪ V) S := by
    intro U V S
    have hiff : survives S U ∧ survives S V ↔ survives S (U ∪ V) := by
      constructor
      · rintro ⟨h1, h2⟩
        dsimp only [survives] at h1 h2 ⊢
        rw [Finset.disjoint_left] at h1 h2 ⊢
        intro z hz hmem
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_union_right] at hmem
        by_cases hd1 : Disjoint (fSupp z) U
        · exact h2 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd2 => hmem ⟨hd1, hd2⟩⟩)
        · exact h1 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd1⟩)
      · intro h
        dsimp only [survives] at h
        rw [Finset.disjoint_left] at h
        refine ⟨?_, ?_⟩ <;> (dsimp only [survives]; rw [Finset.disjoint_left]; intro z hz hmem)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_left)⟩)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_right)⟩)
    by_cases h1 : survives S U <;> by_cases h2 : survives S V
    · simp [Yind, h1, h2, hiff.mp ⟨h1, h2⟩]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h2 (hiff.mpr h).2]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
  let A₃ : Finset (ι ⊕ α) → ℝ := fun S => ‖(∑ e : ι, wRaw S e • c e) - p • F‖ ^ 2
  have hret : prodExpect Y probF A₃ ≤ μ₃ := by
    have hrewrite : ∀ S, (∑ e : ι, wRaw S e • c e) - p • F =
        ∑ e : ι, (wRaw S e - p * w e) • c e := fun S => by
      dsimp [F]; rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by rw [smul_smul, sub_smul]
    have hcov : ∀ e f : ι,
        |prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f))| ≤
          w e * w f * (if Disjoint (row e) (row f) then 2 * δ else ((p ^ r)⁻¹ + 2) * (1 + δ)) := by
      intro e f
      have hprod_eq : ∀ S, (wRaw S e - p * w e) * (wRaw S f - p * w f) =
          (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f * Yind (row e ∪ row f) S +
          (-(p * w f * (p ^ ((row e).card - 1))⁻¹ * w e)) * Yind (row e) S +
          (-(p * w e * (p ^ ((row f).card - 1))⁻¹ * w f)) * Yind (row f) S +
          p ^ 2 * w e * w f := fun S => by
        dsimp [wRaw]
        calc _ = (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
                (Yind (row e) S * Yind (row f) S) +
              (-(p * w f * (p ^ ((row e).card - 1))⁻¹ * w e)) * Yind (row e) S +
              (-(p * w e * (p ^ ((row f).card - 1))⁻¹ * w f)) * Yind (row f) S +
              p ^ 2 * w e * w f := by ring
          _ = _ := by rw [hY_mul (row e) (row f) S]
      have hE_eq : prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f)) =
          p ^ 2 * w e * w f *
            ((p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) -
              corrFactor row w t (row e) - corrFactor row w t (row f) + 1) := by
        simp_rw [hprod_eq, prodExpect_add, prodExpect_const_mul, prodExpect_const, hEY']
        have hp_e : (p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card = p :=
          pow_pred_inv_mul_pow hp_pos (hsize e).1
        have hp_f : (p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card = p :=
          pow_pred_inv_mul_pow hp_pos (hsize f).1
        have hp_ef : (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ *
            p ^ (row e ∪ row f).card = p ^ 2 * (p ^ (row e ∩ row f).card)⁻¹ := by
          have hpow : p ^ (row e ∪ row f).card * p ^ (row e ∩ row f).card =
              p ^ (row e).card * p ^ (row f).card := by
            rw [← pow_add, ← pow_add, Finset.card_union_add_card_inter]
          have he_pow : p ^ (row e).card = p * p ^ ((row e).card - 1) := by
            have := pow_pred_inv_mul_pow hp_pos (hsize e).1
            have hne := pow_ne_zero ((row e).card - 1) (ne_of_gt hp_pos)
            calc p ^ (row e).card = p ^ ((row e).card - 1) * ((p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
              _ = p * p ^ ((row e).card - 1) := by rw [this, mul_comm]
          have hf_pow : p ^ (row f).card = p * p ^ ((row f).card - 1) := by
            have := pow_pred_inv_mul_pow hp_pos (hsize f).1
            have hne := pow_ne_zero ((row f).card - 1) (ne_of_gt hp_pos)
            calc p ^ (row f).card = p ^ ((row f).card - 1) * ((p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
              _ = p * p ^ ((row f).card - 1) := by rw [this, mul_comm]
          field_simp [pow_ne_zero _ (ne_of_gt hp_pos)]
          rw [he_pow, hf_pow] at hpow
          linarith
        have h1 : (p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * w e * w f *
              (p ^ (row e ∪ row f).card * corrFactor row w t (row e ∪ row f)) =
            p ^ 2 * w e * w f * ((p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f)) := by
          calc _ = ((p ^ ((row e).card - 1))⁻¹ * (p ^ ((row f).card - 1))⁻¹ * p ^ (row e ∪ row f).card) *
                w e * w f * corrFactor row w t (row e ∪ row f) := by ring
            _ = _ := by rw [hp_ef]; ring
        have h2 : -(p * w f * (p ^ ((row e).card - 1))⁻¹ * w e) *
              (p ^ (row e).card * corrFactor row w t (row e)) =
            -(p ^ 2 * w e * w f * corrFactor row w t (row e)) := by
          calc _ = -(((p ^ ((row e).card - 1))⁻¹ * p ^ (row e).card) * p * w e * w f *
                corrFactor row w t (row e)) := by ring
            _ = _ := by rw [hp_e]; ring
        have h3 : -(p * w e * (p ^ ((row f).card - 1))⁻¹ * w f) *
              (p ^ (row f).card * corrFactor row w t (row f)) =
            -(p ^ 2 * w e * w f * corrFactor row w t (row f)) := by
          calc _ = -(((p ^ ((row f).card - 1))⁻¹ * p ^ (row f).card) * p * w e * w f *
                corrFactor row w t (row f)) := by ring
            _ = _ := by rw [hp_f]; ring
        linarith
      rw [hE_eq, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg p) (hw_nn e)) (hw_nn f))]
      have hce_lo := corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 (row e)
      have hcf_lo := corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 (row f)
      have hcef_lo := corrFactor_ge_one row w (le_of_lt ht0) ht1 hw_nn hw_le1 (row e ∪ row f)
      have hce_hi := corrFactor_le_one_add_delta row w (le_of_lt ht0) ht1 hlam_nn hw_nn hw_le1 hpair
        (by have := (hsize e).2; omega : (row e).card ≤ 2 * r)
      have hcf_hi := corrFactor_le_one_add_delta row w (le_of_lt ht0) ht1 hlam_nn hw_nn hw_le1 hpair
        (by have := (hsize f).2; omega : (row f).card ≤ 2 * r)
      have hcef_hi := corrFactor_le_one_add_delta row w (le_of_lt ht0) ht1 hlam_nn hw_nn hw_le1 hpair
        ((Finset.card_union_le _ _).trans (by have := (hsize e).2; have := (hsize f).2; omega) :
          (row e ∪ row f).card ≤ 2 * r)
      have hp2 : p ^ 2 ≤ 1 := by nlinarith
      have hww : 0 ≤ w e * w f := mul_nonneg (hw_nn e) (hw_nn f)
      by_cases hdisj : Disjoint (row e) (row f)
      · rw [ite_eq_left hdisj]
        have hi0 : (row e ∩ row f).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
        rw [hi0, pow_zero, inv_one, one_mul]
        have habs : |corrFactor row w t (row e ∪ row f) - corrFactor row w t (row e) -
            corrFactor row w t (row f) + 1| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
        calc p ^ 2 * w e * w f * _ ≤ (1 * (w e * w f)) * (2 * δ) :=
              mul_le_mul (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hp2 hww) habs
                (abs_nonneg _) (by positivity)
          _ = w e * w f * (2 * δ) := by ring
      · rw [ite_eq_right hdisj]
        have hi_le : (row e ∩ row f).card ≤ r :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hsize e).2
        have hpinv_le : (p ^ (row e ∩ row f).card)⁻¹ ≤ (p ^ r)⁻¹ :=
          inv_anti₀ (pow_pos hp_pos r) (pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) hi_le)
        have hpinv_nn : 0 ≤ (p ^ (row e ∩ row f).card)⁻¹ := inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _)
        have h1pr : 1 ≤ (p ^ r)⁻¹ := (one_le_inv₀ (pow_pos hp_pos r)).mpr (pow_le_one₀ (le_of_lt hp_pos) (le_of_lt hp_lt1))
        have hhi : (p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) ≤ (p ^ r)⁻¹ * (1 + δ) :=
          mul_le_mul hpinv_le hcef_hi (by linarith) (by positivity)
        have hlo : 1 ≤ (p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) :=
          by simpa using mul_le_mul ((one_le_inv₀ (pow_pos hp_pos _)).mpr (pow_le_one₀ (le_of_lt hp_pos) (le_of_lt hp_lt1)))
              hcef_lo zero_le_one hpinv_nn
        have hbd_pos : (p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) -
            corrFactor row w t (row e) - corrFactor row w t (row f) + 1 ≤ ((p ^ r)⁻¹ + 2) * (1 + δ) := by
          have : 0 ≤ 2 * (1 + δ) := by linarith
          linarith
        have hbd_neg : -(((p ^ r)⁻¹ + 2) * (1 + δ)) ≤
            (p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) -
            corrFactor row w t (row e) - corrFactor row w t (row f) + 1 := by
          have : 0 ≤ (p ^ r)⁻¹ * (1 + δ) := by positivity
          linarith
        have habs : |(p ^ (row e ∩ row f).card)⁻¹ * corrFactor row w t (row e ∪ row f) -
            corrFactor row w t (row e) - corrFactor row w t (row f) + 1| ≤
            ((p ^ r)⁻¹ + 2) * (1 + δ) := abs_le.mpr ⟨hbd_neg, hbd_pos⟩
        calc p ^ 2 * w e * w f * _ ≤ (1 * (w e * w f)) * (((p ^ r)⁻¹ + 2) * (1 + δ)) :=
              mul_le_mul (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hp2 hww) habs
                (abs_nonneg _) (by positivity)
          _ = w e * w f * (((p ^ r)⁻¹ + 2) * (1 + δ)) := by ring
    simp_rw [A₃, hrewrite, norm_sum_smul_sq, prodExpect_sum]
    simp_rw [mul_comm _ (inner ℝ _ _), prodExpect_const_mul, mul_comm (inner ℝ _ _) _]
    calc ∑ e : ι, ∑ f : ι,
            prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f)) *
              inner ℝ (c e) (c f)
        ≤ ∑ e : ι, ∑ f : ι,
            |prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f))| := by
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
            have hi : |inner ℝ (c e) (c f)| ≤ 1 :=
              (abs_real_inner_le_norm _ _).trans
                (by simpa using mul_le_mul (hc_norm e) (hc_norm f) (norm_nonneg _) zero_le_one)
            calc _ ≤ |prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f)) *
                      inner ℝ (c e) (c f)| := le_abs_self _
              _ = |prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f))| *
                      |inner ℝ (c e) (c f)| := abs_mul _ _
              _ ≤ |prodExpect Y probF (fun S => (wRaw S e - p * w e) * (wRaw S f - p * w f))| * 1 :=
                      mul_le_mul_of_nonneg_left hi (abs_nonneg _)
              _ = _ := mul_one _
      _ ≤ ∑ e : ι, ∑ f : ι,
            w e * w f * (if Disjoint (row e) (row f) then 2 * δ else ((p ^ r)⁻¹ + 2) * (1 + δ)) :=
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => hcov e f
      _ ≤ ∑ e : ι, ∑ f : ι,
            (w e * w f * (2 * δ) +
              if ¬ Disjoint (row e) (row f) then w e * w f * (((p ^ r)⁻¹ + 2) * (1 + δ)) else 0) :=
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
              by_cases h : Disjoint (row e) (row f)
              · simp [h]
              · simp only [h, ↓reduceIte, not_false_eq_true]
                linarith [mul_nonneg (mul_nonneg (hw_nn e) (hw_nn f)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ_nn)]
      _ = 2 * δ * (∑ e : ι, w e) ^ 2 +
            ((p ^ r)⁻¹ + 2) * (1 + δ) *
              ∑ e : ι, ∑ f : ι, if ¬ Disjoint (row e) (row f) then w e * w f else 0 := by
            simp_rw [Finset.sum_add_distrib]; congr 1
            · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      _ ≤ 2 * δ * H ^ 2 + ((p ^ r)⁻¹ + 2) * (1 + δ) * H := by
            have hW_sq : (∑ e : ι, w e) ^ 2 ≤ H ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => hw_nn e) hsum_w 2
            have hinter : ∑ e : ι, ∑ f : ι, (if ¬ Disjoint (row e) (row f) then w e * w f else 0) ≤ H := by
              calc ∑ e : ι, ∑ f : ι, (if ¬ Disjoint (row e) (row f) then w e * w f else 0)
                  ≤ ∑ e : ι, ∑ f : ι, ∑ x : α, if x ∈ row e ∧ x ∈ row f then w e * w f else 0 := by
                      refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
                      by_cases h : Disjoint (row e) (row f)
                      · rw [ite_eq_right (not_not.mpr h)]
                        exact Finset.sum_nonneg fun x _ => by
                          split_ifs; exact mul_nonneg (hw_nn e) (hw_nn f); exact le_rfl
                      · rw [ite_eq_left h]
                        obtain ⟨x, hxe, hxf⟩ := Finset.not_disjoint_iff.mp h
                        calc w e * w f = if x ∈ row e ∧ x ∈ row f then w e * w f else 0 := by simp [hxe, hxf]
                          _ ≤ _ := Finset.single_le_sum
                              (f := fun x : α => if x ∈ row e ∧ x ∈ row f then w e * w f else 0)
                              (fun _ _ => by split_ifs; exact mul_nonneg (hw_nn e) (hw_nn f); exact le_rfl)
                              (Finset.mem_univ x)
                _ = ∑ x : α, (colLoad row w x) ^ 2 := by
                      calc ∑ e : ι, ∑ f : ι, ∑ x : α, (if x ∈ row e ∧ x ∈ row f then w e * w f else 0)
                          = ∑ e : ι, ∑ x : α, ∑ f : ι, if x ∈ row e ∧ x ∈ row f then w e * w f else 0 :=
                              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                        _ = ∑ x : α, ∑ e : ι, ∑ f : ι, if x ∈ row e ∧ x ∈ row f then w e * w f else 0 :=
                              Finset.sum_comm
                        _ = ∑ x : α, (colLoad row w x) ^ 2 :=
                              Finset.sum_congr rfl fun x _ => by
                                rw [sq, colLoad, Finset.sum_filter, Finset.sum_mul_sum]
                                refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
                                  by_cases h1 : x ∈ row e <;> by_cases h2 : x ∈ row f <;> simp [h1, h2]
                _ ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                      have hl0 : 0 ≤ colLoad row w x := Finset.sum_nonneg fun e _ => hw_nn e
                      nlinarith [hload x]
                _ = (Fintype.card α : ℝ) := by simp
                _ ≤ H := hH
            have h1 := mul_le_mul_of_nonneg_left hW_sq (by positivity : 0 ≤ 2 * δ)
            have h2 := mul_le_mul_of_nonneg_left hinter (by positivity : 0 ≤ ((p ^ r)⁻¹ + 2) * (1 + δ))
            linarith
      _ = μ₃ := by dsimp [μ₃]; ring
  exact hret

/-- **One-Round Dummy-Singleton Vector-Valued Rödl Nibble Step:**
Given feasible weights `w` (`dx ≤ 1`, `pairLoad ≤ λ`, `1 ≤ |row e| ≤ r`) and arbitrary real inner
product scores `c : ι → E` with `‖c e‖ ≤ 1`, extracts a matching `I ⊆ supp(w)` and feasible
residual weights `w'` supported on rows disjoint from `I` with `pairLoad ≤ p^(1-r) * λ` and
explicit dimension-free error bound `nibbleOneRoundErr r t λ H`. -/
theorem one_round_vector_nibble_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (row : ι → Finset α) {r : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) (c : ι → E)
    {t lam H : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (hload : ∀ x : α, colLoad row w x ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam) :
    let p := 1 - t
    let F : E := ∑ e : ι, w e • c e
    ∃ (I : Finset ι) (w' : ι → ℝ),
      IsHypergraphMatching row I ∧
      (∀ e ∈ I, 0 < w e) ∧
      (∀ e, 0 ≤ w' e) ∧
      (∀ e, w' e ≤ (p ^ (r - 1))⁻¹ * w e) ∧
      (∀ e, 0 < w' e → ∀ f ∈ I, Disjoint (row e) (row f)) ∧
      (∀ x : α, colLoad row w' x ≤ 1) ∧
      (∀ x y : α, x ≠ y → pairLoad row w' x y ≤ (p ^ (r - 1))⁻¹ * lam) ∧
      ‖(∑ e ∈ I, c e) - t • F‖ + ‖(∑ e : ι, w' e • c e) - p • F‖ ≤
        nibbleOneRoundErr r t lam H := by
  intro p F
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg _).trans hH
  have hw_le1 : ∀ e : ι, w e ≤ 1 := fun e => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := (hsize e).1; omega : 0 < (row e).card)
    have hle : w e ≤ colLoad row w x := by
      unfold colLoad
      simpa using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hx⟩))
        fun f _ _ => hw_nn f
    exact hle.trans (hload x)
  have hsum_w : ∑ e : ι, w e ≤ H :=
    (sum_weights_le_card row (fun e => (hsize e).1) w hw_nn hload).trans hH
  let incProd : α → ℝ := fun x => ∏ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e), (1 - t * w e)
  have hinc_bounds : ∀ x : α, p ≤ incProd x ∧ incProd x ≤ 1 := by
    intro x
    have htw : ∀ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e), 0 ≤ t * w e ∧ t * w e ≤ 1 :=
      fun e _ => ⟨mul_nonneg (le_of_lt ht0) (hw_nn e), by nlinarith [hw_le1 e]⟩
    refine ⟨?_, ?_⟩
    · calc p = 1 - t := rfl
        _ ≤ 1 - t * colLoad row w x := by nlinarith [hload x]
        _ = 1 - ∑ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e), t * w e := by
              unfold colLoad; rw [Finset.mul_sum]
        _ ≤ incProd x := one_sub_sum_le_prod_one_sub _ _ htw
    · exact real_prod_le_one _ _ (fun e he => by linarith [(htw e he).2])
        (fun e he => by linarith [(htw e he).1])
  let q : α → ℝ := fun x => 1 - p / incProd x
  have hq_bounds : ∀ x : α, 0 ≤ q x ∧ q x ≤ t := by
    intro x
    obtain ⟨hlo, hhi⟩ := hinc_bounds x
    have hinc_pos : 0 < incProd x := lt_of_lt_of_le hp_pos hlo
    refine ⟨by dsimp [q]; linarith [(div_le_one hinc_pos).mpr hlo], ?_⟩
    dsimp [q]
    have : p ≤ p / incProd x := le_div_self (le_of_lt hp_pos) hinc_pos hhi
    have hp_eq : p = 1 - t := rfl
    linarith
  let Y : Finset (ι ⊕ α) := Finset.univ
  let probF : (ι ⊕ α) → ℝ := Sum.elim (fun e => t * w e) q
  have hprobF : ∀ z ∈ Y, 0 ≤ probF z ∧ probF z ≤ 1 := by
    intro z _; cases z with
    | inl e =>
      have hw0 := hw_nn e
      have hw1 := hw_le1 e
      dsimp [probF]
      exact ⟨mul_nonneg (le_of_lt ht0) hw0, by nlinarith⟩
    | inr x =>
      exact ⟨(hq_bounds x).1, (hq_bounds x).2.trans (by linarith)⟩
  let fSupp : (ι ⊕ α) → Finset α := Sum.elim row (fun x => {x})
  let inc : Finset α → Finset (ι ⊕ α) := fun U => Finset.univ.filter fun z => ¬ Disjoint (fSupp z) U
  let survives : Finset (ι ⊕ α) → Finset α → Prop := fun S U => Disjoint S (inc U)
  let Yind : Finset α → Finset (ι ⊕ α) → ℝ := fun U S => if survives S U then 1 else 0
  have hE_mem : ∀ z : ι ⊕ α,
      prodExpect Y probF (fun S => if z ∈ S then (1 : ℝ) else 0) = probF z := fun z =>
    (prodExpect_congr fun S _ => by by_cases hz : z ∈ S <;> simp [hz]).trans
      (prodExpect_indicator_mem (Finset.mem_univ z) probF)
  have hEY : ∀ U : Finset α, prodExpect Y probF (Yind U) = p ^ U.card * corrFactor row w t U := by
    intro U
    have h := prodExpect_indicator_disjoint (Y := Y) (Finset.subset_univ (inc U)) probF
    have h' : prodExpect Y probF (Yind U) = ∏ y ∈ inc U, (1 - probF y) :=
      (prodExpect_congr fun S _ => by by_cases hd : Disjoint S (inc U) <;> simp [Yind, survives, hd]).trans h
    rw [h']
    have hsplit : ∏ z ∈ inc U, (1 - probF z) =
        (∏ e ∈ Finset.univ.filter (fun e : ι => ¬ Disjoint (row e) U), (1 - t * w e)) *
          (∏ x ∈ U, (1 - q x)) := by
      have hset : inc U =
          (Finset.univ.filter (fun e : ι => ¬ Disjoint (row e) U)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            U.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z; cases z with
        | inl e => simp [inc, fSupp]
        | inr x => simp [inc, fSupp, Finset.disjoint_singleton_left]
      have hdisj : Disjoint
          ((Finset.univ.filter (fun e : ι => ¬ Disjoint (row e) U)).map ⟨Sum.inl, Sum.inl_injective⟩)
          (U.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, hc⟩
        exact Sum.inl_ne_inr hc.symm
      rw [hset, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; simp [probF]
    rw [hsplit]
    have hq_prod : ∏ x ∈ U, (1 - q x) =
        p ^ U.card * ∏ e : ι, ((1 - t * w e) ^ (row e ∩ U).card)⁻¹ := by
      rw [Finset.prod_congr rfl (fun x _ => show 1 - q x = p * (incProd x)⁻¹ by dsimp [q]; ring),
        Finset.prod_mul_distrib, Finset.prod_const]
      congr 1; rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]; congr 1
      calc ∏ x ∈ U, incProd x
          = ∏ x ∈ U, ∏ e : ι, if x ∈ row e then (1 - t * w e) else 1 :=
              Finset.prod_congr rfl fun x _ => by dsimp [incProd]; rw [Finset.prod_filter]
        _ = ∏ e : ι, ∏ x ∈ U, if x ∈ row e then (1 - t * w e) else 1 := Finset.prod_comm
        _ = ∏ e : ι, (1 - t * w e) ^ (row e ∩ U).card :=
              Finset.prod_congr rfl fun e _ => by
                rw [← Finset.prod_filter, Finset.prod_const]; congr 2; ext x; simp [and_comm]
    rw [hq_prod]
    have hnum_eq : ∏ e ∈ Finset.univ.filter (fun e : ι => ¬ Disjoint (row e) U), (1 - t * w e) =
        ∏ e : ι, if 1 ≤ (row e ∩ U).card then (1 - t * w e) else 1 := by
      rw [← Finset.prod_filter]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff_nonempty_inter,
        Finset.one_le_card]
    rw [hnum_eq]
    calc (∏ e : ι, if 1 ≤ (row e ∩ U).card then 1 - t * w e else 1) *
            (p ^ U.card * ∏ e : ι, ((1 - t * w e) ^ (row e ∩ U).card)⁻¹)
        = p ^ U.card * ∏ e : ι,
            (if 1 ≤ (row e ∩ U).card then 1 - t * w e else 1) *
              ((1 - t * w e) ^ (row e ∩ U).card)⁻¹ := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
      _ = p ^ U.card * corrFactor row w t U := by
          congr 1; unfold corrFactor; refine Finset.prod_congr rfl fun e _ => ?_
          have hpos : 1 - t * w e ≠ 0 := by nlinarith [hw_nn e, hw_le1 e]
          cases hk : (row e ∩ U).card with
          | zero => simp
          | succ k =>
            rw [ite_eq_left (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, pow_succ', mul_inv_rev,
              mul_comm ((1 - t * w e) ^ k)⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  let fired : Finset (ι ⊕ α) → Finset ι := fun S => Finset.univ.filter fun e : ι => Sum.inl e ∈ S
  let kept : Finset (ι ⊕ α) → Finset ι := fun S =>
    Finset.univ.filter fun e : ι =>
      Sum.inl e ∈ S ∧ ∀ z ∈ S, z ≠ Sum.inl e → Disjoint (fSupp z) (row e)
  let wRaw : Finset (ι ⊕ α) → ι → ℝ := fun S e =>
    (p ^ ((row e).card - 1))⁻¹ * w e * Yind (row e) S
  set δ : ℝ := nibbleDelta r t lam
  set lv : ℝ := nibbleLoadVar r t lam
  have hδ_nn : 0 ≤ δ := nibbleDelta_nonneg (le_of_lt ht0) hlam_nn
  have hlv_nn : 0 ≤ lv := nibbleLoadVar_nonneg (le_of_lt ht0) (by linarith) hlam_nn
  have hY_mul : ∀ U V S, Yind U S * Yind V S = Yind (U ∪ V) S := by
    intro U V S
    have hiff : survives S U ∧ survives S V ↔ survives S (U ∪ V) := by
      constructor
      · rintro ⟨h1, h2⟩
        dsimp only [survives] at h1 h2 ⊢
        rw [Finset.disjoint_left] at h1 h2 ⊢
        intro z hz hmem
        simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_union_right] at hmem
        by_cases hd1 : Disjoint (fSupp z) U
        · exact h2 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd2 => hmem ⟨hd1, hd2⟩⟩)
        · exact h1 hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd1⟩)
      · intro h
        dsimp only [survives] at h
        rw [Finset.disjoint_left] at h
        refine ⟨?_, ?_⟩ <;> (dsimp only [survives]; rw [Finset.disjoint_left]; intro z hz hmem)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_left)⟩)
        · exact h hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hd =>
            (Finset.mem_filter.mp hmem).2 (hd.mono_right Finset.subset_union_right)⟩)
    by_cases h1 : survives S U <;> by_cases h2 : survives S V
    · simp [Yind, h1, h2, hiff.mp ⟨h1, h2⟩]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h2 (hiff.mpr h).2]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
    · simp [Yind, h1, h2, show ¬ survives S (U ∪ V) from fun h => h1 (hiff.mpr h).1]
  let A₁ : Finset (ι ⊕ α) → ℝ := fun S => ((fired S \ kept S).card : ℝ)
  have hE1 : prodExpect Y probF A₁ ≤ 2 * t ^ 2 * H := by
    have hpt : ∀ S ⊆ Y, A₁ S ≤
        ∑ e : ι, ∑ x ∈ row e,
          ((if Sum.inl e ∈ S then (1 : ℝ) else 0) *
            ((if Sum.inr x ∈ S then (1 : ℝ) else 0) +
              ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
                if Sum.inl f ∈ S then (1 : ℝ) else 0)) := by
      intro S _
      have hcard : A₁ S = ∑ e ∈ fired S \ kept S, (1 : ℝ) := by simp [A₁]
      rw [hcard]
      calc ∑ e ∈ fired S \ kept S, (1 : ℝ)
          ≤ ∑ e ∈ fired S \ kept S, ∑ x ∈ row e,
              ((if Sum.inl e ∈ S then (1 : ℝ) else 0) *
                ((if Sum.inr x ∈ S then (1 : ℝ) else 0) +
                  ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
                    if Sum.inl f ∈ S then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have heF : Sum.inl e ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
              have heNot : ¬ ∀ z ∈ S, z ≠ Sum.inl e → Disjoint (fSupp z) (row e) := fun hall =>
                (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heF, hall⟩)
              push Not at heNot
              obtain ⟨z, hzS, hzne, hnd⟩ := heNot
              obtain ⟨x, hxz, hxe⟩ := Finset.not_disjoint_iff.mp hnd
              have hx_ge : (1 : ℝ) ≤ (if Sum.inl e ∈ S then (1 : ℝ) else 0) *
                  ((if Sum.inr x ∈ S then (1 : ℝ) else 0) +
                    ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
                      if Sum.inl f ∈ S then (1 : ℝ) else 0) := by
                rw [ite_eq_left heF, one_mul]; cases z with
                | inl f =>
                  have hf_mem : f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun h => hzne (congrArg Sum.inl h), hxz⟩
                  have h1 : (1 : ℝ) ≤ ∑ f' ∈ Finset.univ.filter (fun f' : ι => f' ≠ e ∧ x ∈ row f'),
                      if Sum.inl f' ∈ S then (1 : ℝ) else 0 :=
                    calc (1 : ℝ) = (if Sum.inl f ∈ S then (1 : ℝ) else 0) := by simp [hzS]
                      _ ≤ ∑ f' ∈ Finset.univ.filter (fun f' : ι => f' ≠ e ∧ x ∈ row f'),
                            if Sum.inl f' ∈ S then (1 : ℝ) else 0 :=
                          Finset.single_le_sum (f := fun f' : ι => if Sum.inl f' ∈ S then (1 : ℝ) else 0)
                            (fun _ _ => by split_ifs <;> norm_num) hf_mem
                  have h2 : (0 : ℝ) ≤ if Sum.inr x ∈ S then (1 : ℝ) else 0 := by split_ifs <;> norm_num
                  linarith
                | inr y =>
                  have hyx : y = x := (Finset.mem_singleton.mp (by simpa [fSupp] using hxz)).symm; subst hyx
                  have h2 : (0 : ℝ) ≤ ∑ f' ∈ Finset.univ.filter (fun f' : ι => f' ≠ e ∧ y ∈ row f'),
                      if Sum.inl f' ∈ S then (1 : ℝ) else 0 :=
                    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                  simp [hzS]
              exact hx_ge.trans (Finset.single_le_sum (f := fun x =>
                (if Sum.inl e ∈ S then (1 : ℝ) else 0) *
                  ((if Sum.inr x ∈ S then (1 : ℝ) else 0) +
                    ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
                      if Sum.inl f ∈ S then (1 : ℝ) else 0)) (fun _ _ =>
                mul_nonneg (by rw [ite_eq_left heF]; norm_num)
                  (add_nonneg (by split_ifs <;> norm_num)
                    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))) hxe)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun e =>
              Finset.sum_nonneg fun x _ =>
                mul_nonneg (by split_ifs <;> norm_num)
                  (add_nonneg (by split_ifs <;> norm_num)
                    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    calc prodExpect Y probF A₁
        ≤ ∑ e : ι, ∑ x ∈ row e,
            (prodExpect Y probF (fun S => (if Sum.inl e ∈ S then 1 else 0) * (if Sum.inr x ∈ S then 1 else 0)) +
              ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
                prodExpect Y probF (fun S => (if Sum.inl e ∈ S then 1 else 0) * (if Sum.inl f ∈ S then 1 else 0))) := by
            refine (prodExpect_mono hprobF hpt).trans (le_of_eq ?_)
            simp_rw [prodExpect_sum, mul_add, prodExpect_add, Finset.mul_sum, prodExpect_sum]
      _ = ∑ e : ι, ∑ x ∈ row e,
            (t * w e * q x + ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f),
              t * w e * (t * w f)) := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
            congr 1
            · rw [prodExpect_mul_of_depends_disjoint (Y := Y) (Y₁ := {Sum.inl e}) (Y₂ := {Sum.inr x})
                (Finset.subset_univ _) (Finset.subset_univ _)
                (Finset.disjoint_singleton.mpr Sum.inl_ne_inr) probF
                (fun S _ => by simp) (fun S _ => by simp)]
              rw [hE_mem, hE_mem]; rfl
            · refine Finset.sum_congr rfl fun f hf => ?_
              have hne : (Sum.inl e : ι ⊕ α) ≠ Sum.inl f := fun h =>
                (Finset.mem_filter.mp hf).2.1 (Sum.inl_injective h).symm
              rw [prodExpect_mul_of_depends_disjoint (Y := Y) (Y₁ := {Sum.inl e}) (Y₂ := {Sum.inl f})
                (Finset.subset_univ _) (Finset.subset_univ _)
                (Finset.disjoint_singleton.mpr hne) probF
                (fun S _ => by simp) (fun S _ => by simp)]
              rw [hE_mem, hE_mem]; rfl
      _ ≤ ∑ e : ι, ∑ x ∈ row e, t * w e * (2 * t) := by
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x _ => ?_
            have h1 : ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f), t * w e * (t * w f) ≤
                t * w e * (t * colLoad row w x) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_of_lt ht0))
                (mul_nonneg (le_of_lt ht0) (hw_nn e))
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2.2⟩)
                fun f _ _ => hw_nn f
            have h2 : q x + t * colLoad row w x ≤ 2 * t := by
              have hq2 := (hq_bounds x).2
              have hlx := hload x
              nlinarith
            calc t * w e * q x + ∑ f ∈ Finset.univ.filter (fun f : ι => f ≠ e ∧ x ∈ row f), t * w e * (t * w f)
                ≤ t * w e * (q x + t * colLoad row w x) := by linarith
              _ ≤ t * w e * (2 * t) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt ht0) (hw_nn e))
      _ = 2 * t ^ 2 * ∑ x : α, colLoad row w x := by
            calc ∑ e : ι, ∑ x ∈ row e, t * w e * (2 * t)
                = 2 * t ^ 2 * ∑ e : ι, ∑ x : α, if x ∈ row e then w e else 0 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
                    rw [← Finset.sum_filter, Finset.mul_sum]
                    have : Finset.univ.filter (fun x : α => x ∈ row e) = row e := by ext x; simp
                    rw [this]; refine Finset.sum_congr rfl fun x _ => by ring
              _ = 2 * t ^ 2 * ∑ x : α, colLoad row w x := by
                    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun x _ => by
                      unfold colLoad; rw [Finset.sum_filter]
      _ ≤ 2 * t ^ 2 * H := by
            have hsum_dx : ∑ x : α, colLoad row w x ≤ H := by
              calc ∑ x : α, colLoad row w x ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ => hload x
                _ = (Fintype.card α : ℝ) := by simp
                _ ≤ H := hH
            nlinarith
  let A₂ : Finset (ι ⊕ α) → ℝ := fun S => ‖(∑ e ∈ fired S, c e) - t • F‖ ^ 2
  have hE2 : prodExpect Y probF A₂ ≤ t * H := by
    have hrewrite : ∀ S, (∑ e ∈ fired S, c e) - t • F =
        ∑ e : ι, ((if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) • c e := by
      intro S; dsimp [fired, F]; rw [Finset.sum_filter, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by
        rw [smul_smul]; by_cases he : Sum.inl e ∈ S <;> simp [he, sub_smul]
    simp_rw [A₂, hrewrite, norm_sum_smul_sq, prodExpect_sum]
    simp_rw [mul_comm _ (inner ℝ _ _), prodExpect_const_mul, mul_comm (inner ℝ _ _) _]
    calc ∑ e : ι, ∑ f : ι,
            prodExpect Y probF (fun S =>
              ((if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) *
                ((if Sum.inl f ∈ S then (1 : ℝ) else 0) - t * w f)) * inner ℝ (c e) (c f)
        = ∑ e : ι, (t * w e * (1 - t * w e)) * inner ℝ (c e) (c e) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_eq_single e]
            · congr 1
              have hsq : ∀ S : Finset (ι ⊕ α), ((if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) *
                    ((if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) =
                  (1 - 2 * t * w e) * (if Sum.inl e ∈ S then 1 else 0) + (t * w e) ^ 2 := fun S => by
                by_cases he : Sum.inl e ∈ S <;> simp [he] <;> ring
              simp_rw [hsq, prodExpect_add, prodExpect_const_mul, hE_mem, prodExpect_const]
              dsimp [probF]; ring
            · intro f _ hfe
              have hne : (Sum.inl e : ι ⊕ α) ≠ Sum.inl f := fun h => hfe (Sum.inl_injective h).symm
              rw [prodExpect_mul_of_depends_disjoint (Y₁ := {Sum.inl e}) (Y₂ := {Sum.inl f})
                (Finset.subset_univ _) (Finset.subset_univ _)
                (Finset.disjoint_singleton.mpr hne) probF
                (fun S _ => by simp) (fun S _ => by simp)]
              have hz : prodExpect Y probF (fun S => (if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) = 0 := by
                rw [show (fun S => (if Sum.inl e ∈ S then (1 : ℝ) else 0) - t * w e) =
                    fun S => (if Sum.inl e ∈ S then (1 : ℝ) else 0) + (-(t * w e)) by ext S; ring,
                  prodExpect_add, hE_mem, prodExpect_const]
                dsimp [probF]; ring
              rw [hz, zero_mul, zero_mul]
            · intro he; exact (he (Finset.mem_univ e)).elim
      _ ≤ ∑ e : ι, t * w e := Finset.sum_le_sum fun e _ => by
            rw [real_inner_self_eq_norm_sq]
            have hcn : ‖c e‖ ^ 2 ≤ 1 := by nlinarith [hc_norm e, norm_nonneg (c e)]
            have htw0 : 0 ≤ t * w e := mul_nonneg (le_of_lt ht0) (hw_nn e)
            have htw1 : t * w e ≤ 1 := by nlinarith [hw_le1 e]
            have h1 : t * w e * (1 - t * w e) ≤ t * w e := by nlinarith
            exact (mul_le_of_le_one_right (mul_nonneg htw0 (by linarith)) hcn).trans h1
      _ = t * ∑ e : ι, w e := (Finset.mul_sum _ _ _).symm
      _ ≤ t * H := mul_le_mul_of_nonneg_left hsum_w (le_of_lt ht0)
  let μ₃ : ℝ := ((p ^ r)⁻¹ + 2) * (1 + δ) * H + 2 * δ * H ^ 2
  let A₃ : Finset (ι ⊕ α) → ℝ := fun S => ‖(∑ e : ι, wRaw S e • c e) - p • F‖ ^ 2
  have hE3 : prodExpect Y probF A₃ ≤ μ₃ :=
    nibble_score_mse_expect_le row hsize w c ht0 ht1 hlam_nn hH hw_nn hw_le1 hc_norm hload hpair Y probF fSupp
      (fun U => (prodExpect_congr fun S _ => by by_cases hd : Disjoint S (inc U) <;> simp [Yind, survives, inc, hd]).trans (hEY U))
  let A₄ : Finset (ι ⊕ α) → ℝ := fun S => trimExcess row (wRaw S)
  have hE4 : prodExpect Y probF A₄ ≤ Real.sqrt lv * H :=
    nibble_trim_expect_le row hsize w ht0 ht1 hlam_nn hH hw_nn hw_le1 hload hpair Y probF hprobF fSupp
      (fun U => (prodExpect_congr fun S _ => by by_cases hd : Disjoint S (inc U) <;> simp [Yind, survives, inc, hd]).trans (hEY U))
  let μ₁ : ℝ := 16 * t ^ 2 * H
  let μ₂ : ℝ := 4 * t * H
  let μ₃' : ℝ := 4 * μ₃
  let μ₄ : ℝ := 4 * Real.sqrt lv * H
  have hμ₃_nn : 0 ≤ μ₃ := by dsimp [μ₃]; positivity
  let sTerm : ℝ → (Finset (ι ⊕ α) → ℝ) → Finset (ι ⊕ α) → ℝ :=
    fun b A S => if b = 0 then 0 else A S / b
  have hA₁_nn : ∀ S, 0 ≤ A₁ S := fun S => Nat.cast_nonneg _
  have hA₂_nn : ∀ S, 0 ≤ A₂ S := fun S => sq_nonneg _
  have hA₃_nn : ∀ S, 0 ≤ A₃ S := fun S => sq_nonneg _
  have hA₄_nn : ∀ S, 0 ≤ A₄ S := fun S => Finset.sum_nonneg fun x _ => le_max_left _ _
  have hE_sTerm : ∀ (b : ℝ) (A : Finset (ι ⊕ α) → ℝ) (cf : ℝ),
      0 ≤ b → 0 ≤ cf → prodExpect Y probF A ≤ cf * b → prodExpect Y probF (sTerm b A) ≤ cf := by
    intro b A cf hb hc hle; by_cases hb0 : b = 0
    · simp only [sTerm, hb0, ↓reduceIte, prodExpect_const, hc]
    · simp only [sTerm, hb0, ↓reduceIte]
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      rw [show (fun S => A S / b) = fun S => b⁻¹ * A S by ext S; ring, prodExpect_const_mul]
      calc b⁻¹ * prodExpect Y probF A ≤ b⁻¹ * (cf * b) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hb)
        _ = cf := by field_simp [ne_of_gt hb_pos]
  let Φ : Finset (ι ⊕ α) → ℝ := fun S =>
    -(sTerm μ₁ A₁ S + sTerm μ₂ A₂ S + sTerm μ₃' A₃ S + sTerm μ₄ A₄ S)
  have hEΦ : -1 ≤ prodExpect Y probF Φ := by
    have h1 := hE_sTerm μ₁ A₁ (1 / 8) (by dsimp [μ₁]; positivity) (by norm_num) (by dsimp [μ₁]; linarith [hE1])
    have h2 := hE_sTerm μ₂ A₂ (1 / 4) (by dsimp [μ₂]; positivity) (by norm_num) (by dsimp [μ₂]; linarith [hE2])
    have h3 := hE_sTerm μ₃' A₃ (1 / 4) (by dsimp [μ₃']; positivity) (by norm_num) (by dsimp [μ₃']; linarith [hE3])
    have h4 := hE_sTerm μ₄ A₄ (1 / 4) (by dsimp [μ₄]; positivity) (by norm_num) (by dsimp [μ₄]; linarith [hE4])
    have hΦ_eq : prodExpect Y probF Φ =
        -(prodExpect Y probF (sTerm μ₁ A₁) + prodExpect Y probF (sTerm μ₂ A₂) +
          prodExpect Y probF (sTerm μ₃' A₃) + prodExpect Y probF (sTerm μ₄ A₄)) := by
      dsimp [Φ]
      have hneg : ∀ f, prodExpect Y probF (fun S => -f S) = -prodExpect Y probF f := fun f => by
        simpa using prodExpect_const_mul Y probF (-1) f
      rw [hneg, prodExpect_add, prodExpect_add, prodExpect_add]
    rw [hΦ_eq]; linarith
  obtain ⟨S, hSY, hSpos, hSge⟩ := exists_pos_prob_subset_ge_prodExpect hprobF Φ
  have hsum_le1 : sTerm μ₁ A₁ S + sTerm μ₂ A₂ S + sTerm μ₃' A₃ S + sTerm μ₄ A₄ S ≤ 1 := by
    dsimp [Φ] at hSge; linarith
  have hsTerm_nn : ∀ b A, 0 ≤ b → (∀ S, 0 ≤ A S) → 0 ≤ sTerm b A S := fun b A hb hA => by
    dsimp [sTerm]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hA S) hb
  have hextract : ∀ (b : ℝ) (A : Finset (ι ⊕ α) → ℝ),
      0 ≤ b → (∀ T, 0 ≤ A T) → sTerm b A S ≤ 1 → (b = 0 → prodExpect Y probF A ≤ 0) → A S ≤ b := by
    intro b A hb hA hs h0; by_cases hb0 : b = 0
    · rw [hb0]
      have hsum0 : ∑ T ∈ Y.powerset, prodProb Y probF T * A T = 0 :=
        le_antisymm (h0 hb0) (Finset.sum_nonneg fun T hT =>
          mul_nonneg (prodProb_nonneg hprobF (Finset.mem_powerset.mp hT)) (hA T))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun T hT =>
        mul_nonneg (prodProb_nonneg hprobF (Finset.mem_powerset.mp hT)) (hA T)).mp
        hsum0 S (Finset.mem_powerset.mpr hSY)
      exact le_of_eq ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hSpos))
    · dsimp [sTerm] at hs; rw [ite_eq_right hb0] at hs
      exact (div_le_one (lt_of_le_of_ne hb (Ne.symm hb0))).mp hs
  have hA₁_bd : A₁ S ≤ μ₁ := hextract μ₁ A₁ (by dsimp [μ₁]; positivity) hA₁_nn
    (by linarith [hsTerm_nn μ₂ A₂ (by dsimp [μ₂]; positivity) hA₂_nn,
      hsTerm_nn μ₃' A₃ (by dsimp [μ₃']; positivity) hA₃_nn,
      hsTerm_nn μ₄ A₄ (by dsimp [μ₄]; positivity) hA₄_nn])
    (fun h => by
      have hH0 : H = 0 := (mul_eq_zero.mp h).resolve_left (by positivity : 16 * t ^ 2 ≠ 0)
      linarith [hE1, hH0])
  have hA₂_bd : A₂ S ≤ μ₂ := hextract μ₂ A₂ (by dsimp [μ₂]; positivity) hA₂_nn
    (by linarith [hsTerm_nn μ₁ A₁ (by dsimp [μ₁]; positivity) hA₁_nn,
      hsTerm_nn μ₃' A₃ (by dsimp [μ₃']; positivity) hA₃_nn,
      hsTerm_nn μ₄ A₄ (by dsimp [μ₄]; positivity) hA₄_nn])
    (fun h => by
      have hH0 : H = 0 := (mul_eq_zero.mp h).resolve_left (by positivity : 4 * t ≠ 0)
      linarith [hE2, hH0])
  have hA₃_bd : A₃ S ≤ μ₃' := hextract μ₃' A₃ (by dsimp [μ₃']; positivity) hA₃_nn
    (by linarith [hsTerm_nn μ₁ A₁ (by dsimp [μ₁]; positivity) hA₁_nn,
      hsTerm_nn μ₂ A₂ (by dsimp [μ₂]; positivity) hA₂_nn,
      hsTerm_nn μ₄ A₄ (by dsimp [μ₄]; positivity) hA₄_nn])
    (fun h => by dsimp [μ₃'] at h; linarith [hE3])
  have hA₄_bd : A₄ S ≤ μ₄ := hextract μ₄ A₄ (by dsimp [μ₄]; positivity) hA₄_nn
    (by linarith [hsTerm_nn μ₁ A₁ (by dsimp [μ₁]; positivity) hA₁_nn,
      hsTerm_nn μ₂ A₂ (by dsimp [μ₂]; positivity) hA₂_nn,
      hsTerm_nn μ₃' A₃ (by dsimp [μ₃']; positivity) hA₃_nn])
    (fun h => by dsimp [μ₄] at h; linarith [hE4])
  have hwRaw_nn : ∀ e : ι, 0 ≤ wRaw S e := fun e => by
    dsimp [wRaw, Yind]; split_ifs
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _)) (hw_nn e)) zero_le_one
    · simp
  obtain ⟨w', hw'_nn, hw'_le_raw, hw'_load, hw'_sum⟩ := exists_trimmed_weights row (wRaw S) hwRaw_nn
  refine ⟨kept S, w', ?_, ?_, hw'_nn, ?_, ?_, hw'_load, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ hne
    exact ((Finset.mem_filter.mp h₁).2.2 (Sum.inl e₂) (Finset.mem_filter.mp h₂).2.1
      (fun h => hne (Sum.inl_injective h).symm)).symm
  · intro e he
    have heS : Sum.inl e ∈ S := (Finset.mem_filter.mp he).2.1
    by_contra hle; push Not at hle
    have hpS0 : RepairSampling.prodProb Y probF S = 0 := by
      unfold RepairSampling.prodProb; rw [Finset.prod_eq_zero heS (by dsimp [probF]; simp [le_antisymm hle (hw_nn e)]), zero_mul]
    linarith
  · intro e
    refine (hw'_le_raw e).trans ?_
    dsimp [wRaw, Yind]
    have hpinv := inv_anti₀ (pow_pos hp_pos (r - 1))
      (pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) (by have := (hsize e).2; omega : (row e).card - 1 ≤ r - 1))
    split_ifs
    · rw [mul_one]; exact mul_le_mul_of_nonneg_right hpinv (hw_nn e)
    · rw [mul_zero]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _)) (hw_nn e)
  · intro e he_pos f hf
    have hraw_pos : 0 < wRaw S e := lt_of_lt_of_le he_pos (hw'_le_raw e)
    have hsurv : survives S (row e) := by by_contra hns; simp [wRaw, Yind, hns] at hraw_pos
    exact Finset.disjoint_left.mpr fun x hxe hxf =>
      Finset.disjoint_left.mp hsurv (Finset.mem_filter.mp hf).2.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨x, hxf, hxe⟩⟩)
  · intro x y hxy
    calc pairLoad row w' x y
        ≤ ∑ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e ∧ y ∈ row e), (p ^ (r - 1))⁻¹ * w e :=
          Finset.sum_le_sum fun e _ => (hw'_le_raw e).trans (by
            dsimp [wRaw, Yind]
            have hpinv := inv_anti₀ (pow_pos hp_pos (r - 1))
              (pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) (by have := (hsize e).2; omega : (row e).card - 1 ≤ r - 1))
            split_ifs
            · rw [mul_one]; exact mul_le_mul_of_nonneg_right hpinv (hw_nn e)
            · rw [mul_zero]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _)) (hw_nn e))
      _ = (p ^ (r - 1))⁻¹ * pairLoad row w x y := by unfold pairLoad; rw [Finset.mul_sum]
      _ ≤ (p ^ (r - 1))⁻¹ * lam := mul_le_mul_of_nonneg_left (hpair x y hxy) (by positivity)
  · have hsub_kf : kept S ⊆ fired S := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.1⟩
    have hkept_err : ‖(∑ e ∈ kept S, c e) - t • F‖ ≤ 16 * t ^ 2 * H + Real.sqrt (4 * t * H) := by
      have htri : ‖(∑ e ∈ kept S, c e) - t • F‖ ≤
          ‖(∑ e ∈ kept S, c e) - (∑ e ∈ fired S, c e)‖ + ‖(∑ e ∈ fired S, c e) - t • F‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub (∑ e ∈ kept S, c e) (∑ e ∈ fired S, c e) (t • F)
      have hdiff : ‖(∑ e ∈ kept S, c e) - (∑ e ∈ fired S, c e)‖ ≤ A₁ S := by
        rw [norm_sub_rev, ← Finset.sum_sdiff hsub_kf, add_sub_cancel_right]
        calc ‖∑ e ∈ fired S \ kept S, c e‖
            ≤ ∑ e ∈ fired S \ kept S, ‖c e‖ := norm_sum_le _ _
          _ ≤ ∑ _e ∈ fired S \ kept S, (1 : ℝ) := Finset.sum_le_sum fun e _ => hc_norm e
          _ = A₁ S := by simp [A₁]
      linarith [Real.le_sqrt_of_sq_le hA₂_bd]
    have hres_err : ‖(∑ e : ι, w' e • c e) - p • F‖ ≤
        4 * Real.sqrt lv * H + Real.sqrt (4 * μ₃) := by
      have htri : ‖(∑ e : ι, w' e • c e) - p • F‖ ≤
          ‖(∑ e : ι, w' e • c e) - (∑ e : ι, wRaw S e • c e)‖ +
            ‖(∑ e : ι, wRaw S e • c e) - p • F‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub
          (∑ e : ι, w' e • c e) (∑ e : ι, wRaw S e • c e) (p • F)
      have htrim : ‖(∑ e : ι, w' e • c e) - (∑ e : ι, wRaw S e • c e)‖ ≤ A₄ S := by
        rw [norm_sub_rev, ← Finset.sum_sub_distrib]
        calc ‖∑ e : ι, (wRaw S e • c e - w' e • c e)‖
            ≤ ∑ e : ι, ‖(wRaw S e - w' e) • c e‖ := by
              rw [Finset.sum_congr rfl fun e _ => (sub_smul (wRaw S e) (w' e) (c e)).symm]
              exact norm_sum_le _ _
          _ = ∑ e : ι, (wRaw S e - w' e) * ‖c e‖ :=
              Finset.sum_congr rfl fun e _ => by
                rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hw'_le_raw e))]
          _ ≤ ∑ e : ι, (wRaw S e - w' e) :=
              Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (sub_nonneg.mpr (hw'_le_raw e)) (hc_norm e)
          _ = (∑ e : ι, wRaw S e) - (∑ e : ι, w' e) := Finset.sum_sub_distrib _ _
          _ ≤ A₄ S := sub_le_iff_le_add.mpr (by dsimp only [A₄, trimExcess]; linarith [hw'_sum])
      exact htri.trans (add_le_add (htrim.trans hA₄_bd) (Real.le_sqrt_of_sq_le hA₃_bd))
    refine (add_le_add hkept_err hres_err).trans_eq ?_
    unfold nibbleOneRoundErr
    dsimp only [μ₃, p, δ, lv]
    ring

/-- **Quantitative Multi-Round Dimension-Free Vector-Valued Rödl Nibble (Lemma 3.1):**
On at most `H` resources with nonempty rows of size `≤ r`, weights `w ≥ 0`, scores `c : ι → E`
in any real inner product space with `‖c e‖ ≤ 1`, and max pair load `≤ λ`, for any `R : ℕ` and
`0 < t < 1/2`, there exists a matching `I ⊆ supp(w)` satisfying
`‖∑_{e ∈ I} c e - ∑_e w e • c e‖ ≤ p^R * H + R * nibbleOneRoundErr r t lam_R H + trimExcess row w`,
where `p = 1 - t` and `lam_R = ((p^(r-1))⁻¹)^R * λ` (with NO factor-of-2 loss via the exact
telescoping invariant `X_k = (∑_{j<k} I_j) + (1 - p^(R-k)) • F_k - (1 - p^R) • F_0`). -/
theorem vector_score_rodl_nibble {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (row : ι → Finset α) {r : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) (c : ι → E)
    (R : ℕ) {t lam H : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam) :
    let p := 1 - t
    let lamR := ((p ^ (r - 1))⁻¹) ^ R * lam
    ∃ I : Finset ι,
      IsHypergraphMatching row I ∧
      (∀ e ∈ I, 0 < w e) ∧
      ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤
        p ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR H + trimExcess row w := by
  intro p lamR
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg _).trans hH
  obtain ⟨w₀, hw₀_nn, hw₀_le, hw₀_load, hw₀_sum⟩ := exists_trimmed_weights row w hw_nn
  have hpair₀ : ∀ x y : α, x ≠ y → pairLoad row w₀ x y ≤ lam := fun x y hxy =>
    (Finset.sum_le_sum fun e _ => hw₀_le e).trans (hpair x y hxy)
  have hF₀_norm : ‖∑ e : ι, w₀ e • c e‖ ≤ H := by
    calc ‖∑ e : ι, w₀ e • c e‖ ≤ ∑ e : ι, ‖w₀ e • c e‖ := norm_sum_le _ _
      _ = ∑ e : ι, w₀ e * ‖c e‖ := Finset.sum_congr rfl fun e _ => by
          rw [norm_smul, Real.norm_of_nonneg (hw₀_nn e)]
      _ ≤ ∑ e : ι, w₀ e := Finset.sum_le_sum fun e _ => by nlinarith [hc_norm e, hw₀_nn e]
      _ ≤ H := (sum_weights_le_card row (fun e => (hsize e).1) w₀ hw₀_nn hw₀_load).trans hH
  have htrim_err : ‖(∑ e : ι, w₀ e • c e) - (∑ e : ι, w e • c e)‖ ≤ trimExcess row w := by
    rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    calc ‖∑ e : ι, (w e • c e - w₀ e • c e)‖
        ≤ ∑ e : ι, ‖(w e - w₀ e) • c e‖ := by simp_rw [← sub_smul]; exact norm_sum_le _ _
      _ = ∑ e : ι, (w e - w₀ e) * ‖c e‖ :=
          Finset.sum_congr rfl fun e _ => by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hw₀_le e))]
      _ ≤ ∑ e : ι, (w e - w₀ e) :=
          Finset.sum_le_sum fun e _ => by nlinarith [hc_norm e, sub_nonneg.mpr (hw₀_le e)]
      _ = (∑ e : ι, w e) - (∑ e : ι, w₀ e) := Finset.sum_sub_distrib _ _
      _ ≤ trimExcess row w := by unfold trimExcess; linarith [hw₀_sum]
  -- Exact telescoping forward induction: `X_k = (∑_{e ∈ I} c e) + (1 - p^(R-k)) • F_k - (1 - p^R) • F_0`.
  have hfwd : ∀ k : ℕ, k ≤ R →
      ∃ (I : Finset ι) (wk : ι → ℝ),
        IsHypergraphMatching row I ∧
        (∀ e ∈ I, 0 < w₀ e) ∧
        (∀ e, 0 ≤ wk e) ∧
        (∀ e, 0 < wk e → 0 < w₀ e) ∧
        (∀ e, 0 < wk e → ∀ f ∈ I, Disjoint (row e) (row f)) ∧
        (∀ x : α, colLoad row wk x ≤ 1) ∧
        (∀ x y : α, x ≠ y → pairLoad row wk x y ≤ ((p ^ (r - 1))⁻¹) ^ k * lam) ∧
        ‖(∑ e ∈ I, c e) + (1 - p ^ (R - k)) • (∑ e : ι, wk e • c e) -
            (1 - p ^ R) • (∑ e : ι, w₀ e • c e)‖ ≤
          (k : ℝ) * nibbleOneRoundErr r t lamR H := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, w₀, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, hw₀_nn, fun _ h => h,
        fun _ _ _ h => (Finset.notMem_empty _ h).elim, hw₀_load,
        by simpa using hpair₀, by simp⟩
    | succ k ih =>
      intro hkR
      obtain ⟨I, wk, hM, hposI, hnn, hsupp, hdisj, hload, hpairk, hX⟩ := ih (by omega)
      set lamk : ℝ := ((p ^ (r - 1))⁻¹) ^ k * lam
      have hlamk_nn : 0 ≤ lamk := by positivity
      have hlamk_le : lamk ≤ lamR := by
        have hbase : 1 ≤ (p ^ (r - 1))⁻¹ :=
          (one_le_inv₀ (pow_pos hp_pos _)).mpr (pow_le_one₀ (le_of_lt hp_pos) (le_of_lt hp_lt1))
        have hpow : ((p ^ (r - 1))⁻¹) ^ k ≤ ((p ^ (r - 1))⁻¹) ^ R :=
          pow_le_pow_right₀ hbase (by omega)
        exact mul_le_mul_of_nonneg_right hpow hlam_nn
      obtain ⟨J, wk', hMJ, hposJ, hnn', hcap', hdisjJ, hload', hpair', herrJ⟩ :=
        one_round_vector_nibble_step row hsize wk c ht0 ht1 hlamk_nn hH hnn hc_norm hload hpairk
      have hdisjIJ : Disjoint I J := by
        rw [Finset.disjoint_left]; intro e heI heJ
        have hd := hdisj e (hposJ e heJ) e heI
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := (hsize e).1; omega : 0 < (row e).card)
        exact Finset.disjoint_left.mp hd hx hx
      have hM' : IsHypergraphMatching row (I ∪ J) := by
        intro e₁ h₁ e₂ h₂ hne
        rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
        · exact hM e₁ h1 e₂ h2 hne
        · exact (hdisj e₂ (hposJ e₂ h2) e₁ h1).symm
        · exact hdisj e₁ (hposJ e₁ h1) e₂ h2
        · exact hMJ e₁ h1 e₂ h2 hne
      have hpos' : ∀ e ∈ I ∪ J, 0 < w₀ e := fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hposI e h1
        · exact hsupp e (hposJ e h2)
      have hsupp' : ∀ e, 0 < wk' e → 0 < w₀ e := fun e he => by
        have hposk : 0 < wk e := by
          have := lt_of_lt_of_le he (hcap' e)
          by_contra hle; push Not at hle
          rw [le_antisymm hle (hnn e), mul_zero] at this; linarith
        exact hsupp e hposk
      have hdisj' : ∀ e, 0 < wk' e → ∀ f ∈ I ∪ J, Disjoint (row e) (row f) := fun e he f hf => by
        rcases Finset.mem_union.mp hf with h1 | h2
        · have hposk : 0 < wk e := by
            have := lt_of_lt_of_le he (hcap' e)
            by_contra hle; push Not at hle
            rw [le_antisymm hle (hnn e), mul_zero] at this; linarith
          exact hdisj e hposk f h1
        · exact hdisjJ e he f h2
      have hpair_succ : ∀ x y : α, x ≠ y → pairLoad row wk' x y ≤ ((p ^ (r - 1))⁻¹) ^ (k + 1) * lam := by
        intro x y hxy; refine (hpair' x y hxy).trans (le_of_eq ?_)
        dsimp [lamk]; rw [pow_succ]; ring
      refine ⟨I ∪ J, wk', hM', hpos', hnn', hsupp', hdisj', hload', hpair_succ, ?_⟩
      set Fk : E := ∑ e : ι, wk e • c e
      set Fk' : E := ∑ e : ι, wk' e • c e
      set F0 : E := ∑ e : ι, w₀ e • c e
      set Xk : E := (∑ e ∈ I, c e) + (1 - p ^ (R - k)) • Fk - (1 - p ^ R) • F0
      set coef : ℝ := 1 - p ^ (R - (k + 1))
      have hcoef0 : 0 ≤ coef := sub_nonneg.mpr (pow_le_one₀ (le_of_lt hp_pos) (le_of_lt hp_lt1))
      have hcoef1 : coef ≤ 1 := sub_le_self 1 (pow_nonneg (le_of_lt hp_pos) _)
      have hstep_id : (∑ e ∈ I ∪ J, c e) + coef • Fk' - (1 - p ^ R) • F0 =
          Xk + (((∑ e ∈ J, c e) - t • Fk) + coef • (Fk' - p • Fk)) := by
        rw [Finset.sum_union hdisjIJ]
        have hpow_sub : p ^ (R - k) = p * p ^ (R - (k + 1)) := by
          have : R - k = (R - (k + 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        have ht_eq : t = 1 - p := by dsimp [p]; ring
        have hcoeff : (1 - p ^ (R - k)) - t - coef * p = 0 := by
          dsimp [coef]; rw [hpow_sub, ht_eq]; ring
        calc (∑ e ∈ I, c e) + (∑ e ∈ J, c e) + coef • Fk' - (1 - p ^ R) • F0
            = Xk + ((∑ e ∈ J, c e) - t • Fk + coef • (Fk' - p • Fk)) +
                ((1 - p ^ (R - k)) - t - coef * p) • (-Fk) := by
                dsimp [Xk]; module
          _ = Xk + ((∑ e ∈ J, c e) - t • Fk + coef • (Fk' - p • Fk)) := by
                rw [hcoeff, zero_smul, add_zero]
      rw [hstep_id]
      have hstep_err : ‖((∑ e ∈ J, c e) - t • Fk) + coef • (Fk' - p • Fk)‖ ≤
          nibbleOneRoundErr r t lamR H := by
        calc ‖((∑ e ∈ J, c e) - t • Fk) + coef • (Fk' - p • Fk)‖
            ≤ ‖(∑ e ∈ J, c e) - t • Fk‖ + ‖coef • (Fk' - p • Fk)‖ := norm_add_le _ _
          _ = ‖(∑ e ∈ J, c e) - t • Fk‖ + coef * ‖Fk' - p • Fk‖ := by
                rw [norm_smul, Real.norm_of_nonneg hcoef0]
          _ ≤ ‖(∑ e ∈ J, c e) - t • Fk‖ + ‖Fk' - p • Fk‖ := by
                nlinarith [norm_nonneg (Fk' - p • Fk)]
          _ ≤ nibbleOneRoundErr r t lamk H := herrJ
          _ ≤ nibbleOneRoundErr r t lamR H :=
                nibbleOneRoundErr_mono_lam (le_of_lt ht0) (by linarith) hlamk_nn hH_nn hlamk_le
      calc ‖Xk + (((∑ e ∈ J, c e) - t • Fk) + coef • (Fk' - p • Fk))‖
          ≤ ‖Xk‖ + ‖((∑ e ∈ J, c e) - t • Fk) + coef • (Fk' - p • Fk)‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * nibbleOneRoundErr r t lamR H + nibbleOneRoundErr r t lamR H := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * nibbleOneRoundErr r t lamR H := by push_cast; ring
  obtain ⟨I, _, hM, hposI, _, _, _, _, _, hXR⟩ := hfwd R le_rfl
  rw [Nat.sub_self, pow_zero, sub_self, zero_smul, add_zero] at hXR
  refine ⟨I, hM, fun e he => lt_of_lt_of_le (hposI e he) (hw₀_le e), ?_⟩
  have hdiff_F0 : ‖(∑ e ∈ I, c e) - (∑ e : ι, w₀ e • c e)‖ ≤
      p ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR H := by
    have heq : (∑ e ∈ I, c e) - (∑ e : ι, w₀ e • c e) =
        ((∑ e ∈ I, c e) - (1 - p ^ R) • (∑ e : ι, w₀ e • c e)) - p ^ R • (∑ e : ι, w₀ e • c e) := by
      rw [sub_smul, one_smul]; abel
    rw [heq]
    calc ‖((∑ e ∈ I, c e) - (1 - p ^ R) • (∑ e : ι, w₀ e • c e)) - p ^ R • (∑ e : ι, w₀ e • c e)‖
        ≤ ‖(∑ e ∈ I, c e) - (1 - p ^ R) • (∑ e : ι, w₀ e • c e)‖ + ‖p ^ R • (∑ e : ι, w₀ e • c e)‖ :=
          norm_sub_le _ _
      _ = ‖(∑ e ∈ I, c e) - (1 - p ^ R) • (∑ e : ι, w₀ e • c e)‖ + p ^ R * ‖∑ e : ι, w₀ e • c e‖ := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (le_of_lt hp_pos) _)]
      _ ≤ (R : ℝ) * nibbleOneRoundErr r t lamR H + p ^ R * H := by
          nlinarith [pow_nonneg (le_of_lt hp_pos) R]
      _ = p ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR H := add_comm _ _
  have htri := norm_sub_le_norm_sub_add_norm_sub (∑ e ∈ I, c e) (∑ e : ι, w₀ e • c e) (∑ e : ι, w e • c e)
  linarith

/-- Concrete `Fin D → ℝ` specialization of `vector_score_rodl_nibble` using `EuclideanSpace ℝ (Fin D)`. -/
theorem vector_score_rodl_nibble_finD (D : ℕ)
    (row : ι → Finset α) {r : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) (c : ι → Fin D → ℝ)
    (R : ℕ) {t lam H : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hlam_nn : 0 ≤ lam)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hc_norm : ∀ e, ∑ d : Fin D, (c e d) ^ 2 ≤ 1)
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam) :
    let p := 1 - t
    let lamR := ((p ^ (r - 1))⁻¹) ^ R * lam
    ∃ I : Finset ι,
      IsHypergraphMatching row I ∧
      (∀ e ∈ I, 0 < w e) ∧
      Real.sqrt (∑ d : Fin D, ((∑ e ∈ I, c e d) - (∑ e : ι, w e * c e d)) ^ 2) ≤
        p ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR H + trimExcess row w := by
  intro p lamR
  let cE : ι → EuclideanSpace ℝ (Fin D) := fun e => WithLp.toLp 2 (c e)
  have hcE : ∀ e, ‖cE e‖ ≤ 1 := fun e => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simpa [cE, Real.norm_eq_abs, sq_abs] using hc_norm e
  obtain ⟨I, hM, hpos, hbd⟩ := vector_score_rodl_nibble row hsize w cE R ht0 ht1 hlam_nn hH hw_nn hcE hpair
  refine ⟨I, hM, hpos, ?_⟩
  have heq : ‖(∑ e ∈ I, cE e) - (∑ e : ι, w e • cE e)‖ =
      Real.sqrt (∑ d : Fin D, ((∑ e ∈ I, c e d) - (∑ e : ι, w e * c e d)) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun d _ => ?_
    simp [cE, Real.norm_eq_abs, sq_abs]
  rwa [← heq]

/-- Helper: elementary exponential upper bound `exp x - 1 ≤ 2 * x` for `0 ≤ x ≤ 1/2`. -/
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    have := inv_anti₀ hpos h1; rwa [inv_inv] at this
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith)
  linarith

/-- Explicit parameter selection for the multi-round vector-valued Rödl nibble:
for any `r : ℕ` and `ε > 0`, returns `R, t, λ₀, H₀` making the entire rounding error `≤ ε * H`. -/
theorem vector_score_rodl_nibble_params (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (t lam₀ H₀ : ℝ),
      0 < t ∧ t < 1 / 2 ∧ 0 < lam₀ ∧ 0 < H₀ ∧
      ∀ {lam H : ℝ}, 0 ≤ lam → lam ≤ lam₀ → H₀ ≤ H →
        (1 - t) ^ R * H + (R : ℝ) * nibbleOneRoundErr r t ((((1 - t) ^ (r - 1))⁻¹) ^ R * lam) H ≤
          ε * H := by
  set L : ℝ := max 0 (Real.log (4 / ε)) + 2
  have hL_ge2 : 2 ≤ L := by dsimp [L]; linarith [le_max_left 0 (Real.log (4 / ε))]
  set t : ℝ := min (1 / 4) (ε / (256 * L))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 4 := min_le_left _ _
  have ht1 : t < 1 / 2 := by linarith
  have hp_pos : 0 < 1 - t := by linarith
  set R : ℕ := ⌈L / t⌉₊
  have hR_ge : L / t ≤ (R : ℝ) := Nat.le_ceil _
  have hR_pos : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
  have hR_lt : (R : ℝ) ≤ L / t + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hpR_le : (1 - t) ^ R ≤ ε / 4 := by
    calc (1 - t) ^ R ≤ (Real.exp (-t)) ^ R :=
          pow_le_pow_left₀ (le_of_lt hp_pos) (by linarith [Real.add_one_le_exp (-t)]) R
      _ = Real.exp (-(R : ℝ) * t) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ ht0).mp hR_ge])
      _ ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (by
          dsimp [L]; linarith [le_max_right 0 (Real.log (4 / ε))])
      _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 4 / ε)]; field_simp
  have h16Rt2 : 16 * (R : ℝ) * t ^ 2 ≤ ε / 8 := by
    have hRt1 : (R : ℝ) * t ≤ L + t := by
      have hm := mul_le_mul_of_nonneg_right hR_lt (le_of_lt ht0)
      rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt ht0), one_mul] at hm
    have hRt : (R : ℝ) * t ≤ 2 * L := by linarith
    have ht_bd : t ≤ ε / (256 * L) := min_le_right _ _
    calc 16 * (R : ℝ) * t ^ 2 = 16 * ((R : ℝ) * t) * t := by ring
      _ ≤ 16 * (2 * L) * t := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht0)
      _ ≤ 32 * L * (ε / (256 * L)) := by
            have : 16 * (2 * L) = 32 * L := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left ht_bd (by linarith)
      _ = ε / 8 := by field_simp [ne_of_gt (by linarith : 0 < L)]; ring
  set scale : ℝ := (((1 - t) ^ (r - 1))⁻¹) ^ R
  have hscale_pos : 0 < scale := by positivity
  set η : ℝ := min (1 / 2) ((ε / (48 * (R : ℝ))) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  set Cδ : ℝ := 4 * t * (r : ℝ) ^ 2 + 1
  set Cr : ℝ := 2 * (r : ℝ) * ((1 - t) ^ (r - 1))⁻¹ + 1
  set lamR_cap : ℝ := min (η / (2 * Cδ)) (η / Cr)
  set lam₀ : ℝ := lamR_cap / scale
  have hlamR_pos : 0 < lamR_cap := lt_min (by positivity) (by positivity)
  have hδ_le : nibbleDelta r t lamR_cap ≤ η := by
    unfold nibbleDelta
    have ha_le : 4 * t * (r : ℝ) ^ 2 * lamR_cap ≤ η / 2 := by
      have hm := mul_le_mul_of_nonneg_left (min_le_left (η / (2 * Cδ)) (η / Cr)) (by positivity : 0 ≤ Cδ)
      have heq : Cδ * (η / (2 * Cδ)) = η / 2 := by field_simp [ne_of_gt (by positivity : 0 < Cδ)]
      have : 4 * t * (r : ℝ) ^ 2 * lamR_cap ≤ Cδ * lamR_cap := by dsimp [Cδ]; nlinarith
      linarith
    have ha1 : 4 * t * (r : ℝ) ^ 2 * lamR_cap ≤ 1 / 2 :=
      ha_le.trans (by linarith [min_le_left (1 / 2 : ℝ) ((ε / (48 * (R : ℝ))) ^ 2)])
    linarith [exp_sub_one_le_two_mul (by positivity : 0 ≤ 4 * t * (r : ℝ) ^ 2 * lamR_cap) ha1]
  have hlv_le : nibbleLoadVar r t lamR_cap ≤ 2 * η := by
    unfold nibbleLoadVar
    have hrlam : (r : ℝ) * lamR_cap * ((1 - t) ^ (r - 1))⁻¹ ≤ η / 2 := by
      have hm := mul_le_mul_of_nonneg_left (min_le_right (η / (2 * Cδ)) (η / Cr))
        (by positivity : 0 ≤ 2 * (r : ℝ) * ((1 - t) ^ (r - 1))⁻¹)
      have hlt : 2 * (r : ℝ) * ((1 - t) ^ (r - 1))⁻¹ * (η / Cr) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < Cr)]
        have hle_cr : 2 * (r : ℝ) * ((1 - t) ^ (r - 1))⁻¹ ≤ Cr := by dsimp [Cr]; linarith
        rw [mul_comm η Cr]
        exact mul_le_mul_of_nonneg_right hle_cr (le_of_lt hη_pos)
      linarith [hm, hlt]
    have hd1 : 1 + nibbleDelta r t lamR_cap ≤ 2 := by
      linarith [min_le_left (1 / 2 : ℝ) ((ε / (48 * (R : ℝ))) ^ 2)]
    have hdn : 0 ≤ nibbleDelta r t lamR_cap := nibbleDelta_nonneg (le_of_lt ht0) (le_of_lt hlamR_pos)
    have hprod_le : (r : ℝ) * lamR_cap * ((1 - t) ^ (r - 1))⁻¹ * (1 + nibbleDelta r t lamR_cap) ≤ η := by
      calc _ ≤ (η / 2) * 2 := mul_le_mul hrlam hd1 (by linarith) (by linarith)
        _ = η := by ring
    calc (1 - t) * (nibbleDelta r t lamR_cap + (r : ℝ) * lamR_cap * ((1 - t) ^ (r - 1))⁻¹ * (1 + nibbleDelta r t lamR_cap))
        ≤ (1 - t) * (2 * η) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp_pos)
      _ ≤ 1 * (2 * η) := mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith) (show 0 ≤ 2 * η by linarith)
      _ = 2 * η := one_mul _
  set C_H : ℝ := 4 * t + 8 * (((1 - t) ^ r)⁻¹ + 2)
  set H₀ : ℝ := max 1 (C_H / ((ε / (8 * (R : ℝ))) ^ 2))
  refine ⟨R, t, lam₀, H₀, ht0, ht1, div_pos hlamR_pos hscale_pos,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro lam H hlam_nn hlam_le hH₀
  have hH_pos : 0 < H := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hH₀
  have hscale_lam : scale * lam ≤ lamR_cap :=
    (mul_le_mul_of_nonneg_left hlam_le (le_of_lt hscale_pos)).trans
      (le_of_eq (mul_div_cancel₀ _ (ne_of_gt hscale_pos)))
  have hmono := nibbleOneRoundErr_mono_lam (r := r) (le_of_lt ht0) (by linarith)
    (mul_nonneg (le_of_lt hscale_pos) hlam_nn) (le_of_lt hH_pos) hscale_lam
  have hsqrt_eta : Real.sqrt η ≤ ε / (48 * (R : ℝ)) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_lv : 4 * Real.sqrt (nibbleLoadVar r t lamR_cap) ≤ 6 * (ε / (48 * (R : ℝ))) := by
    have h1 : Real.sqrt (nibbleLoadVar r t lamR_cap) ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt hlv_le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    nlinarith [Real.sqrt_nonneg η]
  have hsqrt_2d : Real.sqrt (8 * nibbleDelta r t lamR_cap) ≤ 3 * (ε / (48 * (R : ℝ))) := by
    have h1 : Real.sqrt (8 * nibbleDelta r t lamR_cap) ≤ Real.sqrt (8 * η) := Real.sqrt_le_sqrt (by linarith)
    rw [show (8 : ℝ) * η = 4 * (2 * η) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    nlinarith [Real.sqrt_nonneg η]
  have hsqrt_sub : Real.sqrt (4 * t * H) +
      Real.sqrt (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H) ≤
      ε / (4 * (R : ℝ)) * H := by
    have hC_le : C_H / H ≤ (ε / (8 * (R : ℝ))) ^ 2 := by
      have h1 : C_H / ((ε / (8 * (R : ℝ))) ^ 2) ≤ H := (le_max_right _ _).trans hH₀
      exact (div_le_iff₀ hH_pos).mpr (by
        linarith [(div_le_iff₀ (by positivity : 0 < (ε / (8 * (R : ℝ))) ^ 2)).mp h1])
    have hCH_eq : Real.sqrt (C_H / H) * H = Real.sqrt (C_H * H) := by
      calc Real.sqrt (C_H / H) * H = Real.sqrt (C_H / H) * Real.sqrt (H ^ 2) := by
            rw [Real.sqrt_sq (le_of_lt hH_pos)]
        _ = Real.sqrt (C_H / H * H ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (C_H * H) := by congr 1; field_simp [ne_of_gt hH_pos]
    have hd1 : 1 + nibbleDelta r t lamR_cap ≤ 2 := by
      linarith [min_le_left (1 / 2 : ℝ) ((ε / (48 * (R : ℝ))) ^ 2)]
    have h1 : Real.sqrt (4 * t * H) ≤ Real.sqrt (C_H / H) * H := by
      rw [hCH_eq]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by dsimp [C_H]; linarith [show 0 ≤ ((1 - t) ^ r)⁻¹ by positivity]) (le_of_lt hH_pos))
    have h2 : Real.sqrt (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H) ≤
        Real.sqrt (C_H / H) * H := by
      rw [hCH_eq]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
        have hpr_nn : 0 ≤ ((1 - t) ^ r)⁻¹ + 2 := by positivity
        dsimp [C_H]; nlinarith) (le_of_lt hH_pos))
    have hsq : Real.sqrt (C_H / H) ≤ ε / (8 * (R : ℝ)) :=
      (Real.sqrt_le_sqrt hC_le).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    calc Real.sqrt (4 * t * H) + Real.sqrt (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H)
        ≤ 2 * (Real.sqrt (C_H / H) * H) := by linarith
      _ ≤ 2 * ((ε / (8 * (R : ℝ))) * H) := by nlinarith
      _ = ε / (4 * (R : ℝ)) * H := by ring
  have hd_nn := nibbleDelta_nonneg (r := r) (le_of_lt ht0) (le_of_lt hlamR_pos)
  have hsplit_surv :
      Real.sqrt (4 * ((((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H +
        2 * nibbleDelta r t lamR_cap * H ^ 2)) ≤
      Real.sqrt (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H) +
        Real.sqrt (8 * nibbleDelta r t lamR_cap) * H := by
    have ha : 0 ≤ 4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H := by positivity
    have hb : 0 ≤ 8 * nibbleDelta r t lamR_cap * H ^ 2 := by positivity
    have hrhs_eq : Real.sqrt (8 * nibbleDelta r t lamR_cap) * H =
        Real.sqrt (8 * nibbleDelta r t lamR_cap * H ^ 2) := by
      calc Real.sqrt (8 * nibbleDelta r t lamR_cap) * H
          = Real.sqrt (8 * nibbleDelta r t lamR_cap) * Real.sqrt (H ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hH_pos)]
        _ = Real.sqrt (8 * nibbleDelta r t lamR_cap * H ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    rw [hrhs_eq]
    have hsq : 4 * ((((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H +
          2 * nibbleDelta r t lamR_cap * H ^ 2) ≤
        (Real.sqrt (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H) +
          Real.sqrt (8 * nibbleDelta r t lamR_cap * H ^ 2)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      have hnn := mul_nonneg (Real.sqrt_nonneg (4 * (((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H))
        (Real.sqrt_nonneg (8 * nibbleDelta r t lamR_cap * H ^ 2))
      linarith
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
  have hR_err : (R : ℝ) * nibbleOneRoundErr r t lamR_cap H ≤ (5 / 8) * ε * H := by
    unfold nibbleOneRoundErr
    have hsum_in : 4 * Real.sqrt (nibbleLoadVar r t lamR_cap) * H +
        Real.sqrt (8 * nibbleDelta r t lamR_cap) * H ≤ (9 * (ε / (48 * (R : ℝ)))) * H := by
      calc _ = (4 * Real.sqrt (nibbleLoadVar r t lamR_cap) + Real.sqrt (8 * nibbleDelta r t lamR_cap)) * H := by ring
        _ ≤ (9 * (ε / (48 * (R : ℝ)))) * H := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hH_pos)
    have herr_le : 16 * t ^ 2 * H + Real.sqrt (4 * t * H) + 4 * Real.sqrt (nibbleLoadVar r t lamR_cap) * H +
        Real.sqrt (4 * ((((1 - t) ^ r)⁻¹ + 2) * (1 + nibbleDelta r t lamR_cap) * H +
          2 * nibbleDelta r t lamR_cap * H ^ 2)) ≤
        16 * t ^ 2 * H + (ε / (4 * (R : ℝ))) * H + (9 * (ε / (48 * (R : ℝ)))) * H := by
      linarith
    have h1 : (R : ℝ) * (16 * t ^ 2 * H) ≤ (ε / 8) * H := by
      calc (R : ℝ) * (16 * t ^ 2 * H) = (16 * (R : ℝ) * t ^ 2) * H := by ring
        _ ≤ (ε / 8) * H := mul_le_mul_of_nonneg_right h16Rt2 (le_of_lt hH_pos)
    have h2 : (R : ℝ) * (ε / (4 * (R : ℝ)) * H) = (ε / 4) * H := by
      field_simp [ne_of_gt hR_pos]
    have h3 : (R : ℝ) * (9 * (ε / (48 * (R : ℝ))) * H) = (3 / 16) * ε * H := by
      field_simp [ne_of_gt hR_pos]; ring
    calc (R : ℝ) * _ ≤ (R : ℝ) * (16 * t ^ 2 * H + (ε / (4 * (R : ℝ))) * H + (9 * (ε / (48 * (R : ℝ)))) * H) :=
          mul_le_mul_of_nonneg_left herr_le (le_of_lt hR_pos)
      _ = (R : ℝ) * (16 * t ^ 2 * H) + (R : ℝ) * (ε / (4 * (R : ℝ)) * H) + (R : ℝ) * (9 * (ε / (48 * (R : ℝ))) * H) := by ring
      _ ≤ (ε / 8) * H + (ε / 4) * H + (3 / 16) * ε * H := by linarith
      _ ≤ (5 / 8) * ε * H := by linarith [mul_pos hε hH_pos]
  have hR_le : (R : ℝ) * nibbleOneRoundErr r t (scale * lam) H ≤
      (R : ℝ) * nibbleOneRoundErr r t lamR_cap H :=
    mul_le_mul_of_nonneg_left hmono (le_of_lt hR_pos)
  have hpRH : (1 - t) ^ R * H ≤ (ε / 4) * H := mul_le_mul_of_nonneg_right hpR_le (le_of_lt hH_pos)
  linarith [hpRH, hR_le, hR_err, mul_pos hε hH_pos]

/-- **Asymptotic Form of Lemma 3.1 (Constructive `ε, λ₀, H₀`):**
Uniform in the dimension and type of the real inner product space `E`. -/
theorem vector_score_rodl_nibble_asymptotic (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam₀ H₀ : ℝ), 0 < lam₀ ∧ 0 < H₀ ∧
      ∀ {ι α E : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
        [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (row : ι → Finset α) (w : ι → ℝ) (c : ι → E) (H : ℝ),
        (∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r) →
        (Fintype.card α : ℝ) ≤ H → H₀ ≤ H →
        (∀ e, 0 ≤ w e) → (∀ e, ‖c e‖ ≤ 1) →
        (∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam₀) →
        ∃ I : Finset ι,
          IsHypergraphMatching row I ∧
          (∀ e ∈ I, 0 < w e) ∧
          ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤ ε * H + trimExcess row w := by
  obtain ⟨R, t, lam₀, H₀, ht0, ht1, hlam₀, hH₀, hpar⟩ := vector_score_rodl_nibble_params r hε
  refine ⟨lam₀, H₀, hlam₀, hH₀, ?_⟩
  intro ι α E _ _ _ _ _ _ row w c H hsize hH hH₀_le hw_nn hc_norm hpair
  obtain ⟨I, hM, hpos, hbd⟩ :=
    vector_score_rodl_nibble row hsize w c R ht0 ht1 (le_of_lt hlam₀) hH hw_nn hc_norm hpair
  exact ⟨I, hM, hpos, by linarith [hpar (le_of_lt hlam₀) le_rfl hH₀_le]⟩

omit [Fintype α] in
/-- Helper: expectation of a product of functions reading pairwise disjoint trial sets factors. -/
private lemma piProb_expect_prod_of_pairwise_disjoint {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ j, Fintype (β j)] (ν : ∀ j, ProbSpace (β j))
    (s : Finset α) (deps : α → Finset τ) (g : α → (∀ j, β j) → ℝ)
    (hg_dep : ∀ x ∈ s, ∀ ω ω', (∀ j ∈ deps x, ω j = ω' j) → g x ω = g x ω')
    (hdisj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (deps x) (deps y)) :
    expect (piProb ν) (fun ω => ∏ x ∈ s, g x ω) = ∏ x ∈ s, expect (piProb ν) (g x) := by
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hd : Disjoint (deps a) (s.biUnion deps) := by
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact hdisj a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy))
    have hprod_dep : ∀ ω ω', (∀ j ∈ s.biUnion deps, ω j = ω' j) →
        ∏ x ∈ s, g x ω = ∏ x ∈ s, g x ω' := fun ω ω' heq =>
      Finset.prod_congr rfl fun x hx =>
        hg_dep x (Finset.mem_insert_of_mem hx) ω ω' fun j hj =>
          heq j (Finset.mem_biUnion.mpr ⟨x, hx, hj⟩)
    rw [piProb_expect_mul_of_disjoint ν hd (hg_dep a (Finset.mem_insert_self a s)) hprod_dep,
      ih (fun x hx => hg_dep x (Finset.mem_insert_of_mem hx))
        (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

/-- **Random Availability Score Rounding (Corollary 3.2, explicit finite bound):**
Given independent finite trials `ν j`, availability indicators `avail x` reading at most `K`
trials each, each trial affecting at most `M` resources, disjoint trial sets within every row,
`pmin ≤ P(avail x)`, and `dx x ≤ P(avail x)`, rescaling `w e ↦ w e * ∏_{x ∈ row e} (1_{avail x}/p_x)`
produces with probability `≥ 1 - η` an available matching approximating `∑ w e • c e`. -/
theorem vector_score_rodl_nibble_random_avail
    {τ E : Type*} [Fintype τ] [DecidableEq τ] {β : τ → Type*} [∀ j, Fintype (β j)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ∀ j, ProbSpace (β j))
    (row : ι → Finset α) {r K M : ℕ}
    (hsize : ∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r)
    (w : ι → ℝ) (c : ι → E)
    (deps : α → Finset τ) (avail : α → (∀ j, β j) → Bool)
    {pmin lam H η : ℝ} (hpmin_pos : 0 < pmin) (hlam_nn : 0 ≤ lam) (hη_pos : 0 < η)
    (hH : (Fintype.card α : ℝ) ≤ H)
    (hw_nn : ∀ e, 0 ≤ w e) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (hdep_avail : ∀ x ω ω', (∀ j ∈ deps x, ω j = ω' j) → avail x ω = avail x ω')
    (hdep_card : ∀ x, (deps x).card ≤ K)
    (himp_card : ∀ j : τ, (Finset.univ.filter fun x : α => j ∈ deps x).card ≤ M)
    (hrow_disj : ∀ e x y, x ∈ row e → y ∈ row e → x ≠ y → Disjoint (deps x) (deps y))
    (hp_lb : ∀ x : α, pmin ≤ prob (piProb ν) (Finset.univ.filter fun ω => avail x ω = true))
    (hload_p : ∀ x : α, colLoad row w x ≤ prob (piProb ν) (Finset.univ.filter fun ω => avail x ω = true))
    (hpair : ∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam)
    (R : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let μ := piProb ν
    let lam' := (pmin ^ r)⁻¹ * lam
    let lamR' := (((1 - t) ^ (r - 1))⁻¹) ^ R * lam'
    let varScore := (pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * H
    let exTrim := H * Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam)
    1 - η ≤ prob μ (Finset.univ.filter fun ω =>
      ∃ I : Finset ι,
        IsHypergraphMatching row I ∧
        (∀ e ∈ I, 0 < w e) ∧
        (∀ e ∈ I, ∀ x ∈ row e, avail x ω = true) ∧
        ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤
          (1 - t) ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR' H +
            2 * exTrim / η + Real.sqrt (2 * varScore / η)) := by
  intro μ lam' lamR' varScore exTrim
  let px : α → ℝ := fun x => prob μ (Finset.univ.filter fun ω => avail x ω = true)
  have hpx_pos : ∀ x, 0 < px x := fun x => lt_of_lt_of_le hpmin_pos (hp_lb x)
  have hH_nn : 0 ≤ H := (Nat.cast_nonneg _).trans hH
  by_cases hα_ne : Nonempty α
  swap
  · have hι : IsEmpty ι := ⟨fun e => by
      obtain ⟨x, _⟩ := Finset.card_pos.mp (by have := (hsize e).1; omega : 0 < (row e).card)
      exact hα_ne ⟨x⟩⟩
    have huniv : (Finset.univ.filter fun ω : ∀ j, β j =>
        ∃ I : Finset ι,
          IsHypergraphMatching row I ∧
          (∀ e ∈ I, 0 < w e) ∧
          (∀ e ∈ I, ∀ x ∈ row e, avail x ω = true) ∧
          ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤
            (1 - t) ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR' H +
              2 * exTrim / η + Real.sqrt (2 * varScore / η)) = Finset.univ := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
      simp only [Finset.sum_empty, Fintype.sum_empty, sub_self, norm_zero]
      have hlamR'_nn : 0 ≤ lamR' := by
        dsimp [lamR', lam']
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith : 0 ≤ 1 - t) _)) _)
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hpmin_pos) _)) hlam_nn)
      have hlv_nn : 0 ≤ nibbleLoadVar r t lamR' :=
        nibbleLoadVar_nonneg (le_of_lt ht0) (by linarith) hlamR'_nn
      have hδ_nn : 0 ≤ nibbleDelta r t lamR' :=
        nibbleDelta_nonneg (le_of_lt ht0) hlamR'_nn
      have herr_nn : 0 ≤ nibbleOneRoundErr r t lamR' H := by
        unfold nibbleOneRoundErr; positivity
      have hp_pos : 0 < 1 - t := by linarith
      positivity
    rw [huniv, prob_univ]; linarith
  have hpmin_le1 : pmin ≤ 1 := (hp_lb (Classical.choice hα_ne)).trans (prob_le_one μ _)
  let X : α → (∀ j, β j) → ℝ := fun x ω => if avail x ω then (px x)⁻¹ else 0
  have hX_nn : ∀ x ω, 0 ≤ X x ω := fun x ω => by
    dsimp [X]; split_ifs
    · exact inv_nonneg.mpr (le_of_lt (hpx_pos x))
    · exact le_rfl
  have hX_le : ∀ x ω, X x ω ≤ pmin⁻¹ := fun x ω => by
    dsimp [X]; split_ifs
    · exact inv_anti₀ hpmin_pos (hp_lb x)
    · exact inv_nonneg.mpr (le_of_lt hpmin_pos)
  have hX_dep : ∀ x ω ω', (∀ j ∈ deps x, ω j = ω' j) → X x ω = X x ω' := fun x ω ω' h => by
    simp [X, hdep_avail x ω ω' h]
  have hEX : ∀ x : α, expect μ (X x) = 1 := fun x => by
    unfold expect X
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt (hpx_pos x))
  let W : (∀ j, β j) → ι → ℝ := fun ω e => w e * ∏ x ∈ row e, X x ω
  have hW_nn : ∀ ω e, 0 ≤ W ω e := fun ω e =>
    mul_nonneg (hw_nn e) (Finset.prod_nonneg fun x _ => hX_nn x ω)
  have hW_le : ∀ ω e, W ω e ≤ (pmin ^ r)⁻¹ * w e := fun ω e => by
    have hprod_le : ∏ x ∈ row e, X x ω ≤ (pmin ^ (row e).card)⁻¹ := by
      calc ∏ x ∈ row e, X x ω ≤ ∏ _x ∈ row e, pmin⁻¹ :=
            real_prod_le_prod _ _ _ (fun x _ => hX_nn x ω) (fun x _ => hX_le x ω)
        _ = (pmin ^ (row e).card)⁻¹ := by rw [Finset.prod_const, inv_pow]
    have hpow_le : (pmin ^ (row e).card)⁻¹ ≤ (pmin ^ r)⁻¹ :=
      inv_anti₀ (pow_pos hpmin_pos r) (pow_le_pow_of_le_one (le_of_lt hpmin_pos) hpmin_le1 (hsize e).2)
    have := mul_le_mul_of_nonneg_left (hprod_le.trans hpow_le) (hw_nn e)
    linarith
  have hE_prod_row : ∀ e : ι, expect μ (fun ω => ∏ x ∈ row e, X x ω) = 1 := fun e => by
    rw [piProb_expect_prod_of_pairwise_disjoint ν (row e) deps X (fun x _ => hX_dep x)
      (fun x hx y hy hxy => hrow_disj e x y hx hy hxy)]
    exact Finset.prod_eq_one fun x _ => hEX x
  have hE_prod_erase : ∀ (e : ι) (x : α), expect μ (fun ω => ∏ y ∈ (row e).erase x, X y ω) = 1 := fun e x => by
    rw [piProb_expect_prod_of_pairwise_disjoint ν ((row e).erase x) deps X (fun y _ => hX_dep y)
      (fun y hy z hz hyz => hrow_disj e y z (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz) hyz)]
    exact Finset.prod_eq_one fun y _ => hEX y
  have hsum_w : ∑ e : ι, w e ≤ H :=
    (sum_weights_le_card row (fun e => (hsize e).1) w hw_nn
      (fun x => (hload_p x).trans (prob_le_one μ _))).trans hH
  -- Bound 1: `E[‖∑ (W e - w e) • c e‖^2] ≤ varScore`.
  let A₁ : (∀ j, β j) → ℝ := fun ω => ‖(∑ e : ι, W ω e • c e) - (∑ e : ι, w e • c e)‖ ^ 2
  have hEA₁ : expect μ A₁ ≤ varScore := by
    have hrew : ∀ ω, (∑ e : ι, W ω e • c e) - (∑ e : ι, w e • c e) =
        ∑ e : ι, (w e * ((∏ x ∈ row e, X x ω) - 1)) • c e := fun ω => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by
        rw [← sub_smul]; congr 1; dsimp [W]; ring
    simp_rw [A₁, hrew, norm_sum_smul_sq, expect_sum]
    simp_rw [mul_comm _ (inner ℝ _ _), expect_const_mul, mul_comm (inner ℝ _ _) _]
    calc ∑ e : ι, ∑ f : ι,
            expect μ (fun ω => (w e * ((∏ x ∈ row e, X x ω) - 1)) * (w f * ((∏ y ∈ row f, X y ω) - 1))) *
              inner ℝ (c e) (c f)
        ≤ ∑ e : ι, ∑ f : ι,
            if ¬ Disjoint ((row e).biUnion deps) ((row f).biUnion deps) then
              (pmin ^ r)⁻¹ * w e * w f else 0 := by
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
            have hdep_e : ∀ ω ω', (∀ j ∈ (row e).biUnion deps, ω j = ω' j) →
                (∏ x ∈ row e, X x ω) - 1 = (∏ x ∈ row e, X x ω') - 1 := fun ω ω' h => by
              congr 1; refine Finset.prod_congr rfl fun x hx =>
                hX_dep x ω ω' fun j hj => h j (Finset.mem_biUnion.mpr ⟨x, hx, hj⟩)
            have hdep_f : ∀ ω ω', (∀ j ∈ (row f).biUnion deps, ω j = ω' j) →
                (∏ y ∈ row f, X y ω) - 1 = (∏ y ∈ row f, X y ω') - 1 := fun ω ω' h => by
              congr 1; refine Finset.prod_congr rfl fun y hy =>
                hX_dep y ω ω' fun j hj => h j (Finset.mem_biUnion.mpr ⟨y, hy, hj⟩)
            by_cases hd : Disjoint ((row e).biUnion deps) ((row f).biUnion deps)
            · rw [ite_eq_right (not_not.mpr hd)]
              have heq : (fun ω => (w e * ((∏ x ∈ row e, X x ω) - 1)) * (w f * ((∏ y ∈ row f, X y ω) - 1))) =
                  fun ω => (w e * w f) * (((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1)) := by
                ext ω; ring
              rw [heq, expect_const_mul, piProb_expect_mul_of_disjoint ν hd hdep_e hdep_f,
                expect_sub, hE_prod_row e, expect_const, sub_self, zero_mul, mul_zero, zero_mul]
            · rw [ite_eq_left hd]
              have hcov_ef : expect μ (fun ω => ((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1)) =
                  expect μ (fun ω => (∏ x ∈ row e, X x ω) * (∏ y ∈ row f, X y ω)) - 1 := by
                have hpt : (fun ω => ((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1)) =
                    fun ω => (∏ x ∈ row e, X x ω) * (∏ y ∈ row f, X y ω) -
                      (∏ x ∈ row e, X x ω) - (∏ y ∈ row f, X y ω) + 1 := by ext ω; ring
                rw [hpt, expect_add, expect_sub, expect_sub, hE_prod_row e, hE_prod_row f, expect_const]
                ring
              have hcov_nn : 0 ≤ expect μ (fun ω => (∏ x ∈ row e, X x ω) * (∏ y ∈ row f, X y ω)) :=
                expect_nonneg μ fun ω => mul_nonneg (Finset.prod_nonneg fun x _ => hX_nn x ω)
                  (Finset.prod_nonneg fun y _ => hX_nn y ω)
              have hcov_le : expect μ (fun ω => (∏ x ∈ row e, X x ω) * (∏ y ∈ row f, X y ω)) ≤ (pmin ^ r)⁻¹ := by
                calc expect μ (fun ω => (∏ x ∈ row e, X x ω) * (∏ y ∈ row f, X y ω))
                    ≤ expect μ (fun ω => (pmin ^ r)⁻¹ * (∏ y ∈ row f, X y ω)) :=
                      expect_mono μ fun ω => mul_le_mul_of_nonneg_right
                        ((real_prod_le_prod _ _ _ (fun x _ => hX_nn x ω) (fun x _ => hX_le x ω)).trans (by
                          rw [Finset.prod_const, inv_pow]
                          exact inv_anti₀ (pow_pos hpmin_pos r)
                            (pow_le_pow_of_le_one (le_of_lt hpmin_pos) hpmin_le1 (hsize e).2)))
                        (Finset.prod_nonneg fun y _ => hX_nn y ω)
                  _ = (pmin ^ r)⁻¹ := by rw [expect_const_mul, hE_prod_row f, mul_one]
              have h1pr : 1 ≤ (pmin ^ r)⁻¹ :=
                (one_le_inv₀ (pow_pos hpmin_pos r)).mpr (pow_le_one₀ (le_of_lt hpmin_pos) hpmin_le1)
              have hcov_abs : |expect μ (fun ω => ((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1))| ≤
                  (pmin ^ r)⁻¹ := by
                rw [hcov_ef]; exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hi : |inner ℝ (c e) (c f)| ≤ 1 :=
                (abs_real_inner_le_norm _ _).trans
                  (by simpa using mul_le_mul (hc_norm e) (hc_norm f) (norm_nonneg _) zero_le_one)
              have hheq : (fun ω => (w e * ((∏ x ∈ row e, X x ω) - 1)) * (w f * ((∏ y ∈ row f, X y ω) - 1))) =
                  fun ω => (w e * w f) * (((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1)) := by
                ext ω; ring
              rw [hheq, expect_const_mul]
              calc _ ≤ |(w e * w f) * expect μ (fun ω => ((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1)) *
                        inner ℝ (c e) (c f)| := le_abs_self _
                _ = (w e * w f) *
                      |expect μ (fun ω => ((∏ x ∈ row e, X x ω) - 1) * ((∏ y ∈ row f, X y ω) - 1))| *
                      |inner ℝ (c e) (c f)| := by rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hw_nn e) (hw_nn f))]
                _ ≤ (w e * w f) * (pmin ^ r)⁻¹ * 1 := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hcov_abs (mul_nonneg (hw_nn e) (hw_nn f)))
                        hi (abs_nonneg _)
                        (mul_nonneg (mul_nonneg (hw_nn e) (hw_nn f)) (inv_nonneg.mpr (pow_nonneg (le_of_lt hpmin_pos) r)))
                _ = (pmin ^ r)⁻¹ * w e * w f := by ring
      _ ≤ ∑ e : ι, (pmin ^ r)⁻¹ * w e * ((r : ℝ) * (K : ℝ) * (M : ℝ)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hinner : ∑ f : ι, (if ¬ Disjoint ((row e).biUnion deps) ((row f).biUnion deps) then w f else 0) ≤
                (r : ℝ) * (K : ℝ) * (M : ℝ) := by
              calc ∑ f : ι, (if ¬ Disjoint ((row e).biUnion deps) ((row f).biUnion deps) then w f else 0)
                  ≤ ∑ f : ι, ∑ x ∈ row e, ∑ j ∈ deps x,
                      ∑ y ∈ Finset.univ.filter (fun y : α => j ∈ deps y),
                        if y ∈ row f then w f else 0 := by
                      refine Finset.sum_le_sum fun f _ => ?_
                      by_cases hd : Disjoint ((row e).biUnion deps) ((row f).biUnion deps)
                      · rw [ite_eq_right (not_not.mpr hd)]
                        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                          Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl
                      · rw [ite_eq_left hd]
                        obtain ⟨j, hje, hjf⟩ := Finset.not_disjoint_iff.mp hd
                        obtain ⟨x, hxe, hxj⟩ := Finset.mem_biUnion.mp hje
                        obtain ⟨y, hyf, hyj⟩ := Finset.mem_biUnion.mp hjf
                        have h3 : w f ≤ ∑ y' ∈ Finset.univ.filter (fun y' : α => j ∈ deps y'),
                            if y' ∈ row f then w f else 0 :=
                          calc w f = if y ∈ row f then w f else 0 := by simp [hyf]
                            _ ≤ ∑ y' ∈ Finset.univ.filter (fun y' : α => j ∈ deps y'),
                                  if y' ∈ row f then w f else 0 :=
                                Finset.single_le_sum (f := fun y' : α => if y' ∈ row f then w f else 0)
                                  (fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl)
                                  (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyj⟩)
                        have h2 : (∑ y' ∈ Finset.univ.filter (fun y' : α => j ∈ deps y'),
                              if y' ∈ row f then w f else 0) ≤
                            ∑ j' ∈ deps x, ∑ y' ∈ Finset.univ.filter (fun y' : α => j' ∈ deps y'),
                              if y' ∈ row f then w f else 0 :=
                          Finset.single_le_sum
                            (f := fun j' => ∑ y' ∈ Finset.univ.filter (fun y' : α => j' ∈ deps y'),
                              if y' ∈ row f then w f else 0)
                            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl) hxj
                        exact (h3.trans h2).trans (Finset.single_le_sum
                          (f := fun x' => ∑ j' ∈ deps x', ∑ y' ∈ Finset.univ.filter (fun y' : α => j' ∈ deps y'),
                            if y' ∈ row f then w f else 0)
                          (fun _ _ => Finset.sum_nonneg fun _ _ =>
                            Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl) hxe)
                _ = ∑ x ∈ row e, ∑ j ∈ deps x,
                      ∑ y ∈ Finset.univ.filter (fun y : α => j ∈ deps y), colLoad row w y := by
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
                        unfold colLoad; rw [Finset.sum_filter]
                _ ≤ ∑ x ∈ row e, ∑ j ∈ deps x,
                      ∑ _y ∈ Finset.univ.filter (fun y : α => j ∈ deps y), (1 : ℝ) :=
                      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
                        Finset.sum_le_sum fun y _ => (hload_p y).trans (prob_le_one μ _)
                _ ≤ ∑ _x ∈ row e, (K : ℝ) * (M : ℝ) :=
                      Finset.sum_le_sum fun x _ => by
                        simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                        calc ∑ j ∈ deps x, ((Finset.univ.filter fun y : α => j ∈ deps y).card : ℝ)
                            ≤ ∑ _j ∈ deps x, (M : ℝ) := Finset.sum_le_sum fun j _ =>
                                by exact_mod_cast himp_card j
                          _ = ((deps x).card : ℝ) * (M : ℝ) := by simp
                          _ ≤ (K : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right
                                (by exact_mod_cast hdep_card x) (Nat.cast_nonneg M)
                _ = ((row e).card : ℝ) * ((K : ℝ) * (M : ℝ)) := by simp
                _ ≤ (r : ℝ) * (K : ℝ) * (M : ℝ) := by
                      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
                        (by exact_mod_cast (hsize e).2) (by positivity)
            calc ∑ f : ι, (if ¬ Disjoint ((row e).biUnion deps) ((row f).biUnion deps) then
                    (pmin ^ r)⁻¹ * w e * w f else 0)
                = (pmin ^ r)⁻¹ * w e *
                    ∑ f : ι, (if ¬ Disjoint ((row e).biUnion deps) ((row f).biUnion deps) then w f else 0) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
              _ ≤ (pmin ^ r)⁻¹ * w e * ((r : ℝ) * (K : ℝ) * (M : ℝ)) :=
                    mul_le_mul_of_nonneg_left hinner
                      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hpmin_pos) r)) (hw_nn e))
      _ = (pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * ∑ e : ι, w e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ varScore := by dsimp [varScore]; exact mul_le_mul_of_nonneg_left hsum_w (by positivity)
  -- Bound 2: `E[trimExcess row (W ω)] ≤ exTrim`.
  let A₂ : (∀ j, β j) → ℝ := fun ω => trimExcess row (W ω)
  have hEA₂ : expect μ A₂ ≤ exTrim := by
    have hex_x : ∀ x : α, expect μ (fun ω => max 0 (colLoad row (W ω) x - 1)) ≤
        Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam) := by
      intro x
      let Ix : Finset ι := Finset.univ.filter fun e : ι => x ∈ row e
      let Rx : (∀ j, β j) → ℝ := fun ω => ∑ e ∈ Ix, w e * ∏ y ∈ (row e).erase x, X y ω
      have hRx_dep : ∀ ω ω', (∀ j ∈ Ix.biUnion (fun e => ((row e).erase x).biUnion deps), ω j = ω' j) →
          Rx ω = Rx ω' := fun ω ω' h =>
        Finset.sum_congr rfl fun e he => congrArg (w e * ·) <|
          Finset.prod_congr rfl fun y hy => hX_dep y ω ω' fun j hj =>
            h j (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨y, hy, hj⟩⟩)
      have hdisj_x : Disjoint (deps x) (Ix.biUnion (fun e => ((row e).erase x).biUnion deps)) := by
        rw [Finset.disjoint_biUnion_right]; intro e he
        rw [Finset.disjoint_biUnion_right]; intro y hy
        exact hrow_disj e x y (Finset.mem_filter.mp he).2 (Finset.mem_of_mem_erase hy)
          (Finset.mem_erase.mp hy).1.symm
      have hpt : ∀ ω, max 0 (colLoad row (W ω) x - 1) ≤ X x ω * max 0 (Rx ω - colLoad row w x) := by
        intro ω
        have hfac : colLoad row (W ω) x = X x ω * Rx ω := by
          unfold colLoad; dsimp [W, Rx]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.mul_prod_erase (row e) (fun y => X y ω) (Finset.mem_filter.mp he).2]; ring
        rw [hfac]; by_cases ha : avail x ω = true
        · have hXdx : X x ω * colLoad row w x ≤ 1 := by
            dsimp [X]; rw [ite_eq_left ha]
            calc (px x)⁻¹ * colLoad row w x ≤ (px x)⁻¹ * px x :=
                  mul_le_mul_of_nonneg_left (hload_p x) (inv_nonneg.mpr (le_of_lt (hpx_pos x)))
              _ = 1 := inv_mul_cancel₀ (ne_of_gt (hpx_pos x))
          have h1 : X x ω * Rx ω - 1 ≤ X x ω * (Rx ω - colLoad row w x) := by linarith
          calc max 0 (X x ω * Rx ω - 1)
              ≤ max 0 (X x ω * (Rx ω - colLoad row w x)) := max_le_max_left 0 h1
            _ = X x ω * max 0 (Rx ω - colLoad row w x) := by
                rw [mul_max_of_nonneg _ _ (hX_nn x ω), mul_zero]
        · simp [X, ha]
      have hERx : expect μ Rx = colLoad row w x := by
        dsimp [Rx]; rw [expect_sum]; unfold colLoad
        refine Finset.sum_congr rfl fun e _ => by rw [expect_const_mul, hE_prod_erase e x, mul_one]
      have hvar_Rx : expect μ (fun ω => (Rx ω - colLoad row w x) ^ 2) ≤
          (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam := by
        have hrew : ∀ ω, (Rx ω - colLoad row w x) ^ 2 =
            ∑ e ∈ Ix, ∑ f ∈ Ix,
              (w e * w f) * (((∏ y ∈ (row e).erase x, X y ω) - 1) * ((∏ z ∈ (row f).erase x, X z ω) - 1)) := by
          intro ω; dsimp [Rx]; unfold colLoad
          rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
        simp_rw [hrew, expect_sum, expect_const_mul]
        calc ∑ e ∈ Ix, ∑ f ∈ Ix,
                (w e * w f) * expect μ (fun ω =>
                  ((∏ y ∈ (row e).erase x, X y ω) - 1) * ((∏ z ∈ (row f).erase x, X z ω) - 1))
            ≤ ∑ e ∈ Ix, ∑ f ∈ Ix,
                if ¬ Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps) then
                  (pmin ^ (r - 1))⁻¹ * w e * w f else 0 := by
                refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f _ => ?_
                have hde : ∀ ω ω', (∀ j ∈ ((row e).erase x).biUnion deps, ω j = ω' j) →
                    (∏ y ∈ (row e).erase x, X y ω) - 1 = (∏ y ∈ (row e).erase x, X y ω') - 1 := fun ω ω' h => by
                  congr 1; refine Finset.prod_congr rfl fun y hy =>
                    hX_dep y ω ω' fun j hj => h j (Finset.mem_biUnion.mpr ⟨y, hy, hj⟩)
                have hdf : ∀ ω ω', (∀ j ∈ ((row f).erase x).biUnion deps, ω j = ω' j) →
                    (∏ z ∈ (row f).erase x, X z ω) - 1 = (∏ z ∈ (row f).erase x, X z ω') - 1 := fun ω ω' h => by
                  congr 1; refine Finset.prod_congr rfl fun z hz =>
                    hX_dep z ω ω' fun j hj => h j (Finset.mem_biUnion.mpr ⟨z, hz, hj⟩)
                by_cases hd : Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps)
                · rw [ite_eq_right (not_not.mpr hd), piProb_expect_mul_of_disjoint ν hd hde hdf,
                    expect_sub, hE_prod_erase e x, expect_const, sub_self, zero_mul, mul_zero]
                · rw [ite_eq_left hd]
                  have hcov_eq : expect μ (fun ω =>
                        ((∏ y ∈ (row e).erase x, X y ω) - 1) * ((∏ z ∈ (row f).erase x, X z ω) - 1)) =
                      expect μ (fun ω => (∏ y ∈ (row e).erase x, X y ω) * (∏ z ∈ (row f).erase x, X z ω)) - 1 := by
                    have hpt2 : (fun ω => ((∏ y ∈ (row e).erase x, X y ω) - 1) * ((∏ z ∈ (row f).erase x, X z ω) - 1)) =
                        fun ω => (∏ y ∈ (row e).erase x, X y ω) * (∏ z ∈ (row f).erase x, X z ω) -
                          (∏ y ∈ (row e).erase x, X y ω) - (∏ z ∈ (row f).erase x, X z ω) + 1 := by ext ω; ring
                    rw [hpt2, expect_add, expect_sub, expect_sub, hE_prod_erase e x, hE_prod_erase f x, expect_const]
                    ring
                  have hcov_le : expect μ (fun ω => (∏ y ∈ (row e).erase x, X y ω) * (∏ z ∈ (row f).erase x, X z ω)) ≤
                      (pmin ^ (r - 1))⁻¹ := by
                    calc expect μ (fun ω => (∏ y ∈ (row e).erase x, X y ω) * (∏ z ∈ (row f).erase x, X z ω))
                        ≤ expect μ (fun ω => (pmin ^ (r - 1))⁻¹ * (∏ z ∈ (row f).erase x, X z ω)) :=
                          expect_mono μ fun ω => mul_le_mul_of_nonneg_right
                            ((real_prod_le_prod _ _ _ (fun y _ => hX_nn y ω) (fun y _ => hX_le y ω)).trans (by
                              rw [Finset.prod_const, inv_pow]
                              exact inv_anti₀ (pow_pos hpmin_pos (r - 1))
                                (pow_le_pow_of_le_one (le_of_lt hpmin_pos) hpmin_le1
                                  (by have hcard := Finset.card_erase_of_mem (Finset.mem_filter.mp he).2
                                      have := (hsize e).2; omega))))
                            (Finset.prod_nonneg fun z _ => hX_nn z ω)
                      _ = (pmin ^ (r - 1))⁻¹ := by rw [expect_const_mul, hE_prod_erase f x, mul_one]
                  have := mul_le_mul_of_nonneg_left (show expect μ (fun ω =>
                      ((∏ y ∈ (row e).erase x, X y ω) - 1) * ((∏ z ∈ (row f).erase x, X z ω) - 1)) ≤
                    (pmin ^ (r - 1))⁻¹ by linarith) (mul_nonneg (hw_nn e) (hw_nn f))
                  linarith
          _ ≤ ∑ e ∈ Ix, (pmin ^ (r - 1))⁻¹ * w e * ((r : ℝ) * (K : ℝ) * (M : ℝ) * lam) := by
                refine Finset.sum_le_sum fun e he => ?_
                have hinner : ∑ f ∈ Ix,
                    (if ¬ Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps) then w f else 0) ≤
                    (r : ℝ) * (K : ℝ) * (M : ℝ) * lam := by
                  calc ∑ f ∈ Ix, (if ¬ Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps) then w f else 0)
                      ≤ ∑ f ∈ Ix, ∑ y ∈ (row e).erase x, ∑ j ∈ deps y,
                          ∑ z ∈ (Finset.univ.filter fun z : α => j ∈ deps z).erase x,
                            if z ∈ row f then w f else 0 := by
                          refine Finset.sum_le_sum fun f _ => ?_
                          by_cases hd : Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps)
                          · rw [ite_eq_right (not_not.mpr hd)]
                            refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                              Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl
                          · rw [ite_eq_left hd]
                            obtain ⟨j, hje, hjf⟩ := Finset.not_disjoint_iff.mp hd
                            obtain ⟨y, hye, hyj⟩ := Finset.mem_biUnion.mp hje
                            obtain ⟨z, hzf, hzj⟩ := Finset.mem_biUnion.mp hjf
                            have hzx : z ≠ x := (Finset.mem_erase.mp hzf).1
                            have h3 : w f ≤ ∑ z' ∈ (Finset.univ.filter fun z' : α => j ∈ deps z').erase x,
                                if z' ∈ row f then w f else 0 :=
                              calc w f = (if z ∈ row f then w f else 0) := by simp [(Finset.mem_erase.mp hzf).2]
                                _ ≤ ∑ z' ∈ (Finset.univ.filter fun z' : α => j ∈ deps z').erase x,
                                      if z' ∈ row f then w f else 0 :=
                                    Finset.single_le_sum (f := fun z' : α => if z' ∈ row f then w f else 0)
                                      (fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl)
                                      (Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzj⟩⟩)
                            have h2 : (∑ z' ∈ (Finset.univ.filter fun z' : α => j ∈ deps z').erase x,
                                  if z' ∈ row f then w f else 0) ≤
                                ∑ j' ∈ deps y, ∑ z' ∈ (Finset.univ.filter fun z' : α => j' ∈ deps z').erase x,
                                  if z' ∈ row f then w f else 0 :=
                              Finset.single_le_sum
                                (f := fun j' => ∑ z' ∈ (Finset.univ.filter fun z' : α => j' ∈ deps z').erase x,
                                  if z' ∈ row f then w f else 0)
                                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl) hyj
                            exact (h3.trans h2).trans (Finset.single_le_sum
                              (f := fun y' => ∑ j' ∈ deps y',
                                ∑ z' ∈ (Finset.univ.filter fun z' : α => j' ∈ deps z').erase x,
                                  if z' ∈ row f then w f else 0)
                              (fun _ _ => Finset.sum_nonneg fun _ _ =>
                                Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn f; exact le_rfl) hye)
                    _ = ∑ y ∈ (row e).erase x, ∑ j ∈ deps y,
                          ∑ z ∈ (Finset.univ.filter fun z : α => j ∈ deps z).erase x,
                            pairLoad row w x z := by
                          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
                          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by
                            unfold pairLoad; rw [← Finset.sum_filter]; congr 1; ext f; simp [Ix]
                    _ ≤ ∑ y ∈ (row e).erase x, ∑ j ∈ deps y,
                          ∑ _z ∈ (Finset.univ.filter fun z : α => j ∈ deps z).erase x, lam :=
                          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ =>
                            Finset.sum_le_sum fun z hz => hpair x z (Finset.mem_erase.mp hz).1.symm
                    _ ≤ ∑ _y ∈ (row e).erase x, (K : ℝ) * (M : ℝ) * lam :=
                          Finset.sum_le_sum fun y _ => by
                            simp_rw [Finset.sum_const, nsmul_eq_mul]
                            calc ∑ j ∈ deps y, (((Finset.univ.filter fun z : α => j ∈ deps z).erase x).card : ℝ) * lam
                                ≤ ∑ _j ∈ deps y, (M : ℝ) * lam := Finset.sum_le_sum fun j _ =>
                                    mul_le_mul_of_nonneg_right
                                      (by exact_mod_cast (Finset.card_erase_le.trans (himp_card j))) hlam_nn
                              _ = ((deps y).card : ℝ) * ((M : ℝ) * lam) := by simp
                              _ ≤ (K : ℝ) * (M : ℝ) * lam := by
                                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
                                      (by exact_mod_cast hdep_card y) (by positivity)
                    _ = (((row e).erase x).card : ℝ) * ((K : ℝ) * (M : ℝ) * lam) := by simp
                    _ ≤ (r : ℝ) * (K : ℝ) * (M : ℝ) * lam := by
                          rw [mul_assoc (r : ℝ), mul_assoc (r : ℝ)]
                          exact mul_le_mul_of_nonneg_right
                            (by exact_mod_cast (Finset.card_erase_le.trans (hsize e).2)) (by positivity)
                calc ∑ f ∈ Ix, (if ¬ Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps) then
                        (pmin ^ (r - 1))⁻¹ * w e * w f else 0)
                    = (pmin ^ (r - 1))⁻¹ * w e * ∑ f ∈ Ix,
                        (if ¬ Disjoint (((row e).erase x).biUnion deps) (((row f).erase x).biUnion deps) then w f else 0) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
                  _ ≤ (pmin ^ (r - 1))⁻¹ * w e * ((r : ℝ) * (K : ℝ) * (M : ℝ) * lam) :=
                        mul_le_mul_of_nonneg_left hinner (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hpmin_pos) _)) (hw_nn e))
          _ = (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam * colLoad row w x := by
                unfold colLoad; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          _ ≤ (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam := by
                have hdx1 : colLoad row w x ≤ 1 := (hload_p x).trans (prob_le_one μ _)
                have hc : 0 ≤ (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam := by positivity
                nlinarith
      calc expect μ (fun ω => max 0 (colLoad row (W ω) x - 1))
          ≤ expect μ (fun ω => X x ω * max 0 (Rx ω - colLoad row w x)) := expect_mono μ hpt
        _ = expect μ (X x) * expect μ (fun ω => max 0 (Rx ω - colLoad row w x)) :=
            piProb_expect_mul_of_disjoint ν hdisj_x (hX_dep x) (fun ω ω' h => by rw [hRx_dep ω ω' h])
        _ = expect μ (fun ω => max 0 (Rx ω - colLoad row w x)) := by rw [hEX x, one_mul]
        _ ≤ expect μ (fun ω => |Rx ω - colLoad row w x|) :=
            expect_mono μ fun ω => max_le (abs_nonneg _) (le_abs_self _)
        _ ≤ Real.sqrt (expect μ (fun ω => (Rx ω - colLoad row w x) ^ 2)) :=
            expect_abs_le_sqrt_sq μ _
        _ ≤ Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam) :=
            Real.sqrt_le_sqrt hvar_Rx
    calc expect μ A₂ = ∑ x : α, expect μ (fun ω => max 0 (colLoad row (W ω) x - 1)) := by
            unfold A₂ trimExcess; exact expect_sum _ _ _
      _ ≤ ∑ _x : α, Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam) :=
            Finset.sum_le_sum fun x _ => hex_x x
      _ = (Fintype.card α : ℝ) * Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam) := by simp
      _ ≤ exTrim := mul_le_mul_of_nonneg_right hH (Real.sqrt_nonneg _)
  -- Markov union bound with total failure probability `≤ η / 2 + η / 2 = η`.
  let bad₁ : Finset (∀ j, β j) :=
    if varScore = 0 then Finset.univ.filter fun ω => 0 < μ ω ∧ 0 < A₁ ω
    else Finset.univ.filter fun ω => 2 * varScore / η ≤ A₁ ω
  let bad₂ : Finset (∀ j, β j) :=
    if exTrim = 0 then Finset.univ.filter fun ω => 0 < μ ω ∧ 0 < A₂ ω
    else Finset.univ.filter fun ω => 2 * exTrim / η ≤ A₂ ω
  have hbad_prob : ∀ (A : (∀ j, β j) → ℝ) (v : ℝ), 0 ≤ v → (∀ ω, 0 ≤ A ω) → expect μ A ≤ v →
      prob μ (if v = 0 then Finset.univ.filter fun ω => 0 < μ ω ∧ 0 < A ω
        else Finset.univ.filter fun ω => 2 * v / η ≤ A ω) ≤ η / 2 := by
    intro A v hv hA hEA
    split_ifs with hv0
    · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω => 0 < μ ω ∧ 0 < A ω), False := by
        intro ω hω
        obtain ⟨hμp, hAp⟩ := (Finset.mem_filter.mp hω).2
        have hsum0 : ∑ z, μ z * A z = 0 :=
          le_antisymm (hv0 ▸ hEA) (Finset.sum_nonneg fun z _ => mul_nonneg (μ.nonneg z) (hA z))
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
          mul_nonneg (μ.nonneg z) (hA z)).mp hsum0 ω (Finset.mem_univ ω)
        linarith [mul_pos hμp hAp]
      have hemp : (Finset.univ.filter fun ω => 0 < μ ω ∧ 0 < A ω) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun ω hω => hzero ω hω
      rw [hemp, prob_empty]; positivity
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have ha_pos : 0 < 2 * v / η := by positivity
      have hm := markov_ineq μ hA ha_pos
      calc prob μ (Finset.univ.filter fun ω => 2 * v / η ≤ A ω)
          ≤ expect μ A / (2 * v / η) := (le_div_iff₀' ha_pos).mpr hm
        _ ≤ v / (2 * v / η) := div_le_div_of_nonneg_right hEA (le_of_lt ha_pos)
        _ = η / 2 := by field_simp [ne_of_gt hv_pos, ne_of_gt hη_pos]
  have hp1 := hbad_prob A₁ varScore (by dsimp [varScore]; positivity) (fun ω => sq_nonneg _) hEA₁
  have hp2 := hbad_prob A₂ exTrim (by dsimp [exTrim]; positivity)
    (fun ω => Finset.sum_nonneg fun x _ => le_max_left _ _) hEA₂
  let zeroMass : Finset (∀ j, β j) := Finset.univ.filter fun ω => μ ω = 0
  have hp0 : prob μ zeroMass = 0 :=
    Finset.sum_eq_zero fun ω hω => (Finset.mem_filter.mp hω).2
  let good : Finset (∀ j, β j) := Finset.univ.filter fun ω =>
    ∃ I : Finset ι,
      IsHypergraphMatching row I ∧
      (∀ e ∈ I, 0 < w e) ∧
      (∀ e ∈ I, ∀ x ∈ row e, avail x ω = true) ∧
      ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤
        (1 - t) ^ R * H + (R : ℝ) * nibbleOneRoundErr r t lamR' H +
          2 * exTrim / η + Real.sqrt (2 * varScore / η)
  have hsub : (bad₁ ∪ bad₂ ∪ zeroMass)ᶜ ⊆ good := by
    intro ω hω
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hω
    obtain ⟨⟨hn1, hn2⟩, hnz⟩ := hω
    have hμp : 0 < μ ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm fun h => hnz (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩))
    have hA₁_le : A₁ ω ≤ 2 * varScore / η := by
      dsimp [bad₁] at hn1; split_ifs at hn1 with hv0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hμp, true_and, not_lt] at hn1
        rw [hv0]; simp [le_antisymm hn1 (sq_nonneg _)]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hn1
        exact le_of_lt hn1
    have hA₂_le : A₂ ω ≤ 2 * exTrim / η := by
      dsimp [bad₂] at hn2; split_ifs at hn2 with hv0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hμp, true_and, not_lt] at hn2
        rw [hv0]; simp [le_antisymm hn2 (Finset.sum_nonneg fun x _ => le_max_left _ _)]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hn2
        exact le_of_lt hn2
    have hpairω : ∀ x y : α, x ≠ y → pairLoad row (W ω) x y ≤ lam' := fun x y hxy => by
      calc pairLoad row (W ω) x y
          ≤ ∑ e ∈ Finset.univ.filter (fun e : ι => x ∈ row e ∧ y ∈ row e), (pmin ^ r)⁻¹ * w e :=
            Finset.sum_le_sum fun e _ => hW_le ω e
        _ = (pmin ^ r)⁻¹ * pairLoad row w x y := by unfold pairLoad; rw [Finset.mul_sum]
        _ ≤ lam' := mul_le_mul_of_nonneg_left (hpair x y hxy) (by positivity)
    obtain ⟨I, hMI, hposI, hbdI⟩ :=
      vector_score_rodl_nibble row hsize (W ω) c R ht0 ht1 (by dsimp [lam']; positivity) hH
        (hW_nn ω) hc_norm hpairω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, I, hMI, ?_, ?_, ?_⟩
    · intro e he; have hWp := hposI e he; by_contra hle; push Not at hle
      simp [W, le_antisymm hle (hw_nn e)] at hWp
    · intro e he x hx
      have hWp := hposI e he
      have hprod_pos : 0 < ∏ y ∈ row e, X y ω := by
        by_contra hle; push Not at hle
        have : ∏ y ∈ row e, X y ω = 0 := le_antisymm hle (Finset.prod_nonneg fun y _ => hX_nn y ω)
        simp [W, this] at hWp
      by_contra hna
      have hX0 : X x ω = 0 := by simp [X, hna]
      rw [Finset.prod_eq_zero hx hX0] at hprod_pos
      linarith
    · have htri := norm_sub_le_norm_sub_add_norm_sub
        (∑ e ∈ I, c e) (∑ e : ι, W ω e • c e) (∑ e : ι, w e • c e)
      have hsc : ‖(∑ e : ι, W ω e • c e) - (∑ e : ι, w e • c e)‖ ≤ Real.sqrt (2 * varScore / η) :=
        Real.le_sqrt_of_sq_le hA₁_le
      dsimp [A₂] at hA₂_le
      linarith
  have hbad_le : prob μ (bad₁ ∪ bad₂ ∪ zeroMass) ≤ η := by
    calc prob μ (bad₁ ∪ bad₂ ∪ zeroMass)
        ≤ prob μ (bad₁ ∪ bad₂) + prob μ zeroMass := prob_union_le μ _ _
      _ ≤ (prob μ bad₁ + prob μ bad₂) + 0 := by linarith [prob_union_le μ bad₁ bad₂, hp0]
      _ ≤ η := by linarith
  calc 1 - η ≤ 1 - prob μ (bad₁ ∪ bad₂ ∪ zeroMass) := by linarith
    _ = prob μ (bad₁ ∪ bad₂ ∪ zeroMass)ᶜ := (prob_compl μ _).symm
    _ ≤ prob μ good := prob_mono μ hsub

/-- **Asymptotic Form of Corollary 3.2 (Random Availability):**
For any fixed `r, K, M, pmin > 0, ε > 0, η > 0`, there exist `λ₀ > 0, H₀ > 0` such that
with probability at least `1 - η`, an available matching attains the fractional score within
`ε * H`. -/
theorem vector_score_rodl_nibble_random_avail_asymptotic (r K M : ℕ)
    {pmin ε η : ℝ} (hpmin : 0 < pmin) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (lam₀ H₀ : ℝ), 0 < lam₀ ∧ 0 < H₀ ∧
      ∀ {ι α τ E : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
        [Fintype τ] [DecidableEq τ] {β : τ → Type*} [∀ j, Fintype (β j)]
        [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (ν : ∀ j, ProbSpace (β j)) (row : ι → Finset α) (w : ι → ℝ) (c : ι → E)
        (deps : α → Finset τ) (avail : α → (∀ j, β j) → Bool) (H : ℝ),
        (∀ e, 1 ≤ (row e).card ∧ (row e).card ≤ r) →
        (Fintype.card α : ℝ) ≤ H → H₀ ≤ H →
        (∀ e, 0 ≤ w e) → (∀ e, ‖c e‖ ≤ 1) →
        (∀ x ω ω', (∀ j ∈ deps x, ω j = ω' j) → avail x ω = avail x ω') →
        (∀ x, (deps x).card ≤ K) →
        (∀ j : τ, (Finset.univ.filter fun x : α => j ∈ deps x).card ≤ M) →
        (∀ e x y, x ∈ row e → y ∈ row e → x ≠ y → Disjoint (deps x) (deps y)) →
        (∀ x : α, pmin ≤ prob (piProb ν) (Finset.univ.filter fun ω => avail x ω = true)) →
        (∀ x : α, colLoad row w x ≤ prob (piProb ν) (Finset.univ.filter fun ω => avail x ω = true)) →
        (∀ x y : α, x ≠ y → pairLoad row w x y ≤ lam₀) →
        1 - η ≤ prob (piProb ν) (Finset.univ.filter fun ω =>
          ∃ I : Finset ι,
            IsHypergraphMatching row I ∧
            (∀ e ∈ I, 0 < w e) ∧
            (∀ e ∈ I, ∀ x ∈ row e, avail x ω = true) ∧
            ‖(∑ e ∈ I, c e) - (∑ e : ι, w e • c e)‖ ≤ ε * H) := by
  obtain ⟨R, t, lam₁, H₁, ht0, ht1, hlam₁, hH₁, hpar⟩ := vector_score_rodl_nibble_params r (by positivity : 0 < ε / 3)
  set C₁ : ℝ := (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) + 1
  set C₂ : ℝ := 2 * (pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) / η + 1
  set lam₀ : ℝ := min (lam₁ * pmin ^ r) ((ε * η / 6) ^ 2 / C₁)
  set H₀ : ℝ := max H₁ (C₂ / ((ε / 3) ^ 2))
  refine ⟨lam₀, H₀, lt_min (by positivity) (by positivity), lt_of_lt_of_le hH₁ (le_max_left _ _), ?_⟩
  intro ι α τ E _ _ _ _ _ _ β _ _ _ ν row w c deps avail H
    hsize hH hH₀ hw_nn hc_norm hdep_avail hdep_card himp_card hrow_disj hp_lb hload_p hpair
  have hH_pos : 0 < H := lt_of_lt_of_le (lt_of_lt_of_le hH₁ (le_max_left _ _)) hH₀
  have hlam₀_pos : 0 < lam₀ := lt_min (by positivity) (by positivity)
  have hfin := vector_score_rodl_nibble_random_avail ν row hsize w c deps avail
    hpmin (le_of_lt hlam₀_pos) hη hH hw_nn hc_norm hdep_avail hdep_card himp_card
    hrow_disj hp_lb hload_p hpair R ht0 ht1
  refine hfin.trans (prob_mono (piProb ν) ?_)
  intro ω hω
  obtain ⟨I, hMI, hposI, havI, hbdI⟩ := (Finset.mem_filter.mp hω).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, I, hMI, hposI, havI, hbdI.trans ?_⟩
  have hlam'_le : (pmin ^ r)⁻¹ * lam₀ ≤ lam₁ := by
    have h1 : lam₀ ≤ lam₁ * pmin ^ r := min_le_left _ _
    calc (pmin ^ r)⁻¹ * lam₀ ≤ (pmin ^ r)⁻¹ * (lam₁ * pmin ^ r) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = lam₁ := by field_simp [ne_of_gt (pow_pos hpmin r)]
  have h1 : (1 - t) ^ R * H +
      (R : ℝ) * nibbleOneRoundErr r t ((((1 - t) ^ (r - 1))⁻¹) ^ R * ((pmin ^ r)⁻¹ * lam₀)) H ≤
      (ε / 3) * H :=
    hpar (by positivity) hlam'_le ((le_max_left _ _).trans hH₀)
  have h2 : 2 * (H * Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam₀)) / η ≤
      (ε / 3) * H := by
    have hlam_bd : lam₀ ≤ (ε * η / 6) ^ 2 / C₁ := min_le_right _ _
    have hin : (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam₀ ≤ (ε * η / 6) ^ 2 := by
      calc (pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam₀
          ≤ C₁ * lam₀ := by dsimp [C₁]; nlinarith [le_of_lt hlam₀_pos]
        _ ≤ C₁ * ((ε * η / 6) ^ 2 / C₁) := mul_le_mul_of_nonneg_left hlam_bd (by positivity)
        _ = (ε * η / 6) ^ 2 := by field_simp [ne_of_gt (by positivity : 0 < C₁)]
    have hsq : Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam₀) ≤ ε * η / 6 :=
      (Real.sqrt_le_sqrt hin).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    calc 2 * (H * Real.sqrt ((pmin ^ (r - 1))⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * lam₀)) / η
        ≤ 2 * (H * (ε * η / 6)) / η :=
          div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hη)
      _ = (ε / 3) * H := by field_simp [ne_of_gt hη]; ring
  have h3 : Real.sqrt (2 * ((pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * H) / η) ≤ (ε / 3) * H := by
    have hH_bd : C₂ / ((ε / 3) ^ 2) ≤ H := (le_max_right _ _).trans hH₀
    have hC2_le : C₂ ≤ (ε / 3) ^ 2 * H := by
      linarith [(div_le_iff₀ (by positivity : 0 < (ε / 3) ^ 2)).mp hH_bd]
    have hin : 2 * ((pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * H) / η ≤ ((ε / 3) * H) ^ 2 := by
      have heq : 2 * ((pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) * H) / η =
          (2 * (pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) / η) * H := by ring
      rw [heq, mul_pow]
      nlinarith [show 2 * (pmin ^ r)⁻¹ * (r : ℝ) * (K : ℝ) * (M : ℝ) / η ≤ C₂ by dsimp [C₂]; linarith]
    exact (Real.sqrt_le_sqrt hin).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  linarith

end VectorRodlNibble

/-! ## Section 3: Montgomery's Deletion-Resilient Bounded-Degree Bipartite Absorber -/

section MontgomeryAbsorber

/-- Elementary product-of-ratios bound: for `j ≤ t ≤ b` with `0 < b`,
`t.descFactorial j / b.descFactorial j ≤ (t / b) ^ j`. -/
private lemma descFactorial_div_le_pow {t b : ℕ} (htb : t ≤ b) (hb : 0 < b) :
    ∀ j : ℕ, j ≤ t →
      (t.descFactorial j : ℝ) / (b.descFactorial j : ℝ) ≤ ((t : ℝ) / (b : ℝ)) ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := descFactorial_div_le_pow htb hb j (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast
    have hb_sub : (0 : ℝ) < ((b - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - j)
    have hbd_pos : (0 : ℝ) < (b.descFactorial j : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : j ≤ b)
    have hratio : ((t - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ) ≤ (t : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hb_sub (by exact_mod_cast hb)]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      nlinarith [show (t : ℝ) ≤ (b : ℝ) by exact_mod_cast htb, Nat.cast_nonneg (α := ℝ) j]
    calc (((t - j : ℕ) : ℝ) * (t.descFactorial j : ℝ)) /
            (((b - j : ℕ) : ℝ) * (b.descFactorial j : ℝ))
        = ((t.descFactorial j : ℝ) / (b.descFactorial j : ℝ)) *
            (((t - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ)) := by ring
      _ ≤ ((t : ℝ) / (b : ℝ)) ^ j * ((t : ℝ) / (b : ℝ)) :=
          mul_le_mul ih hratio (by positivity) (by positivity)

/-- Elementary binomial upper bound: `n.choose j ≤ (e * n / j) ^ j` for all `j ≥ 1`. -/
private lemma choose_le_exp_mul_div_pow (n j : ℕ) (hj : 1 ≤ j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hdesc : (n.choose j : ℝ) * (j.factorial : ℝ) ≤ (n : ℝ) ^ j := by
    exact_mod_cast (by
      have heq := Nat.descFactorial_eq_factorial_mul_choose n j
      rw [mul_comm] at heq
      rw [← heq]
      exact Nat.descFactorial_le_pow n j)
  have hexp : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ (Real.exp 1) ^ j := by
    calc (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
          Real.pow_div_factorial_le_exp (j : ℝ) (le_of_lt hj_pos) j
      _ = Real.exp ((j : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ j := Real.exp_nat_mul 1 j
  calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
    _ = ((j : ℝ) ^ j / (j.factorial : ℝ)) * ((n : ℝ) / (j : ℝ)) ^ j := by
          rw [div_pow]; field_simp [ne_of_gt hj_pos, ne_of_gt hfac_pos]
    _ ≤ (Real.exp 1) ^ j * ((n : ℝ) / (j : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by rw [← mul_pow]; congr 1; ring

/-- Exact fiber-counting formula for embeddings sending `J ⊆ A` into `T ⊆ B`:
`card {h : A ↪ B | ∀ a ∈ J, h a ∈ T} = T.card.descFactorial J.card * (|B| - |J|).descFactorial (|A| - |J|)`. -/
private lemma card_embedding_maps_into {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (J : Finset A) (T : Finset B) :
    (Finset.univ.filter fun h : A ↪ B => ∀ a ∈ J, h a ∈ T).card =
      T.card.descFactorial J.card *
        (Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) := by
  let S := {h : A ↪ B // ∀ a ∈ J, h a ∈ T}
  let res : S → ({a : A // a ∈ J} ↪ {b : B // b ∈ T}) := fun h =>
    ⟨fun a => ⟨h.1 a.1, h.2 a.1 a.2⟩, fun a₁ a₂ heq =>
      Subtype.ext (h.1.injective (congrArg Subtype.val heq))⟩
  have hfib : ∀ g : {a : A // a ∈ J} ↪ {b : B // b ∈ T},
      (Finset.univ.filter fun h : S => res h = g).card =
        (Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) := by
    intro g
    let imgG : Finset B := Finset.univ.image fun a : {a : A // a ∈ J} => (g a).1
    have himg_card : imgG.card = J.card := by
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ heq => g.injective (Subtype.ext heq)),
        Finset.card_univ, Fintype.card_coe]
    let e : {h : S // res h = g} ≃ ({a : A // a ∉ J} ↪ {b : B // b ∉ imgG}) :=
      { toFun := fun h =>
          ⟨fun a => ⟨h.1.1 a.1, by
            intro hmem
            obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hmem
            have hres_eq : h.1.1 a'.1 = (g a').1 := by
              have := congrArg (fun k : {a : A // a ∈ J} ↪ {b : B // b ∈ T} => (k a').1) h.2
              exact this
            have heq_a : a'.1 = a.1 := h.1.1.injective (hres_eq.trans ha')
            exact a.2 (heq_a ▸ a'.2)⟩,
          fun a₁ a₂ heq => Subtype.ext (h.1.1.injective (congrArg Subtype.val heq))⟩
        invFun := fun k =>
          let fn : A → B := fun a => if ha : a ∈ J then (g ⟨a, ha⟩).1 else (k ⟨a, ha⟩).1
          ⟨⟨⟨fn, fun a₁ a₂ heq => by
              by_cases h1 : a₁ ∈ J <;> by_cases h2 : a₂ ∈ J
              · simp only [fn, h1, h2, ↓reduceDIte] at heq
                exact congrArg Subtype.val (g.injective (Subtype.ext heq))
              · simp only [fn, h1, h2, ↓reduceDIte] at heq
                have hmem : (k ⟨a₂, h2⟩).1 ∈ imgG :=
                  heq ▸ Finset.mem_image_of_mem (fun a : {a : A // a ∈ J} => (g a).1)
                    (Finset.mem_univ (⟨a₁, h1⟩ : {a : A // a ∈ J}))
                exact ((k ⟨a₂, h2⟩).2 hmem).elim
              · simp only [fn, h1, h2, ↓reduceDIte] at heq
                have hmem : (k ⟨a₁, h1⟩).1 ∈ imgG :=
                  heq.symm ▸ Finset.mem_image_of_mem (fun a : {a : A // a ∈ J} => (g a).1)
                    (Finset.mem_univ (⟨a₂, h2⟩ : {a : A // a ∈ J}))
                exact ((k ⟨a₁, h1⟩).2 hmem).elim
              · simp only [fn, h1, h2, ↓reduceDIte] at heq
                exact congrArg Subtype.val (k.injective (Subtype.ext heq))⟩,
            fun a ha => by change fn a ∈ T; dsimp only [fn]; rw [dite_eq_left ha]; exact (g ⟨a, ha⟩).2⟩,
          by ext ⟨a, ha⟩; change fn a = (g ⟨a, ha⟩).1; dsimp only [fn]; rw [dite_eq_left ha]⟩
        left_inv := fun h => by
          apply Subtype.ext; apply Subtype.ext; ext a
          by_cases ha : a ∈ J
          · change (if ha' : a ∈ J then (g ⟨a, ha'⟩).1 else _) = h.1.1 a
            rw [dite_eq_left ha]
            exact (congrArg (fun k : {a : A // a ∈ J} ↪ {b : B // b ∈ T} => (k ⟨a, ha⟩).1) h.2).symm
          · change (if ha' : a ∈ J then (g ⟨a, ha'⟩).1 else _) = h.1.1 a
            rw [dite_eq_right ha]; rfl
        right_inv := fun k => by
          ext ⟨a, ha⟩
          change (if ha' : a ∈ J then (g ⟨a, ha'⟩).1 else (k ⟨a, ha'⟩).1) = (k ⟨a, ha⟩).1
          rw [dite_eq_right ha] }
    calc (Finset.univ.filter fun h : S => res h = g).card
        = Fintype.card {h : S // res h = g} := (Fintype.card_subtype _).symm
      _ = Fintype.card ({a : A // a ∉ J} ↪ {b : B // b ∉ imgG}) := Fintype.card_congr e
      _ = (Fintype.card {b : B // b ∉ imgG}).descFactorial (Fintype.card {a : A // a ∉ J}) :=
            Fintype.card_embedding_eq
      _ = (Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
              Fintype.card_coe, Fintype.card_coe, himg_card]
  have hS : (Finset.univ.filter fun h : A ↪ B => ∀ a ∈ J, h a ∈ T).card = Fintype.card S :=
    (Fintype.card_subtype _).symm
  rw [hS, ← Finset.card_univ]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := res) (s := (Finset.univ : Finset S))
    (t := (Finset.univ : Finset ({a : A // a ∈ J} ↪ {b : B // b ∈ T})))
    (fun _ _ => Finset.mem_univ _)
  rw [hpart, Finset.sum_congr rfl fun g _ => hfib g, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- Clean embedding probability bound:
`card {h : A ↪ B | ∀ a ∈ J, h a ∈ T} ≤ ((|T| / |B|) ^ |J|) * card (A ↪ B)`. -/
private lemma card_embedding_maps_into_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (J : Finset A) (T : Finset B)
    (hJB : J.card ≤ T.card) (hTB : T.card ≤ Fintype.card B) (hB : 0 < Fintype.card B) :
    ((Finset.univ.filter fun h : A ↪ B => ∀ a ∈ J, h a ∈ T).card : ℝ) ≤
      ((T.card : ℝ) / (Fintype.card B : ℝ)) ^ J.card * (Fintype.card (A ↪ B) : ℝ) := by
  by_cases hAB : Fintype.card A ≤ Fintype.card B
  · rw [card_embedding_maps_into J T, Fintype.card_embedding_eq]
    have hJA : J.card ≤ Fintype.card A := (Finset.card_le_univ J)
    have hsplit : (Fintype.card B).descFactorial (Fintype.card A) =
        (Fintype.card B).descFactorial J.card *
          (Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) := by
      have haux : ∀ m k j : ℕ, j ≤ k →
          m.descFactorial k = m.descFactorial j * (m - j).descFactorial (k - j) := by
        intro m k j hjk
        induction j with
        | zero => simp
        | succ j ih =>
          rw [ih (by omega)]
          have hk : k - j = (k - (j + 1)) + 1 := by omega
          have hpos : ∀ x y : ℕ, x.descFactorial (y + 1) = x * (x - 1).descFactorial y := fun x y => by
            induction y with
            | zero => simp
            | succ y ihy =>
              rw [Nat.descFactorial_succ, ihy, Nat.descFactorial_succ,
                show x - 1 - y = x - (y + 1) by omega]; ring
          rw [hk, hpos, show m - j - 1 = m - (j + 1) by omega, Nat.descFactorial_succ]; ring
      exact haux _ _ _ hJA
    rw [hsplit]; push_cast
    have hrat := descFactorial_div_le_pow hTB hB J.card hJB
    have hden_pos : (0 : ℝ) < ((Fintype.card B).descFactorial J.card : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (hJB.trans hTB)
    have hTle : (T.card.descFactorial J.card : ℝ) ≤
        ((T.card : ℝ) / (Fintype.card B : ℝ)) ^ J.card * ((Fintype.card B).descFactorial J.card : ℝ) :=
      (div_le_iff₀ hden_pos).mp hrat
    calc (T.card.descFactorial J.card : ℝ) *
            ((Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) : ℝ)
        ≤ (((T.card : ℝ) / (Fintype.card B : ℝ)) ^ J.card *
            ((Fintype.card B).descFactorial J.card : ℝ)) *
            ((Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) : ℝ) :=
          mul_le_mul_of_nonneg_right hTle (Nat.cast_nonneg _)
      _ = ((T.card : ℝ) / (Fintype.card B : ℝ)) ^ J.card *
            (((Fintype.card B).descFactorial J.card : ℝ) *
              ((Fintype.card B - J.card).descFactorial (Fintype.card A - J.card) : ℝ)) := by ring
  · have hemp : IsEmpty (A ↪ B) := ⟨fun h => hAB (Fintype.card_le_of_injective h h.injective)⟩
    simp [Finset.eq_empty_of_isEmpty]

/-- Core union-bound estimate for Montgomery's `40 + 40` random-injection absorber:
for all `u ≥ 9` and `2 ≤ j ≤ ⌈u/2⌉`, `((2 * e * u / j)^2 * (3 * j / (2 * u))^40) < 1 / 4`. -/
private lemma montgomery_base_lt_quarter {u j : ℕ} (hu : 9 ≤ u) (hj2 : 2 ≤ j)
    (hjm : j ≤ (u + 1) / 2) :
    (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2 * (3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40 < 1 / 4 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hju : (j : ℝ) / (u : ℝ) ≤ 5 / 9 := by
    rw [div_le_iff₀ hu_pos]
    have hnat : 9 * j ≤ 5 * u := by omega
    have hreal : (9 : ℝ) * (j : ℝ) ≤ 5 * (u : ℝ) := by exact_mod_cast hnat
    linarith
  have hsimp : (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2 * (3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40 =
      9 * (Real.exp 1) ^ 2 * (3 * ((j : ℝ) / (u : ℝ)) / 2) ^ 38 := by
    field_simp [ne_of_gt hu_pos, ne_of_gt hj_pos]; ring
  rw [hsimp]
  have hbase_le : 3 * ((j : ℝ) / (u : ℝ)) / 2 ≤ 5 / 6 := by linarith
  have hpow38 : (3 * ((j : ℝ) / (u : ℝ)) / 2) ^ 38 ≤ (5 / 6 : ℝ) ^ 38 :=
    pow_le_pow_left₀ (by positivity) hbase_le 38
  have h56 : (5 / 6 : ℝ) ^ 38 < 1 / 512 := by
    have h4 : (5 / 6 : ℝ) ^ 4 < 1 / 2 := by norm_num
    have h36 : (5 / 6 : ℝ) ^ 36 < (1 / 2 : ℝ) ^ 9 := by
      have := pow_lt_pow_left₀ h4 (by positivity) (by norm_num : 9 ≠ 0)
      simpa [← pow_mul] using this
    have h38 : (5 / 6 : ℝ) ^ 38 ≤ (5 / 6 : ℝ) ^ 36 := by
      have : (5 / 6 : ℝ) ^ 38 = (5 / 6 : ℝ) ^ 36 * (5 / 6 : ℝ) ^ 2 := by rw [← pow_add]
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) 36]
    calc (5 / 6 : ℝ) ^ 38 ≤ (5 / 6 : ℝ) ^ 36 := h38
      _ < (1 / 2 : ℝ) ^ 9 := h36
      _ = 1 / 512 := by norm_num
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
  have h1 : 9 * (Real.exp 1) ^ 2 * (3 * ((j : ℝ) / (u : ℝ)) / 2) ^ 38 ≤
      9 * (Real.exp 1) ^ 2 * (5 / 6 : ℝ) ^ 38 :=
    mul_le_mul_of_nonneg_left hpow38 (by positivity)
  have h2 : 9 * (Real.exp 1) ^ 2 * (5 / 6 : ℝ) ^ 38 < 81 * (1 / 512 : ℝ) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) 38]
  linarith

/-- Geometric tail bound `∑_{j ∈ Icc 2 m} (1 / 4)^j ≤ 1 / 12`. -/
private lemma sum_Icc_two_quarter_pow_le (m : ℕ) :
    ∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j ≤ 1 / 12 := by
  have haux : ∀ k : ℕ, ∑ j ∈ Finset.Icc 2 (k + 2), (1 / 4 : ℝ) ^ j ≤
      (1 / 12 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
    intro k; induction k with
    | zero => simp [Finset.Icc_self]; norm_num
    | succ k ih =>
      have hset : Finset.Icc 2 (k + 1 + 2) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hpow : (1 / 4 : ℝ) ^ (k + 3) = (1 / 4 : ℝ) ^ (k + 1) * (1 / 16) := by
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; norm_num
      have hpow2 : (1 / 4 : ℝ) ^ (k + 1 + 1) = (1 / 4 : ℝ) ^ (k + 1) * (1 / 4) := by
        rw [pow_succ]
      rw [hpow, hpow2]; linarith
  by_cases hm : m < 2
  · have : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · have := haux (m - 2)
    rw [show m - 2 + 2 = m by omega] at this
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (m - 2 + 1)]

private lemma montgomery_bipartite_deg_le {α : Type*} [DecidableEq α]
    {Q R : Finset α} {u : ℕ}
    (f : Fin 40 → Fin u ↪ ↥R × Fin 2)
    (g : Fin 40 → ↥(Q ∪ R) ↪ Fin u × Fin 2) :
    let B : Fin u → α → Prop := fun i x =>
      (∃ k : Fin 40, (f k i).1.1 = x) ∨ (∃ hx : x ∈ Q ∪ R, ∃ k : Fin 40, (g k ⟨x, hx⟩).1 = i)
    (∀ i : Fin u, ((Q ∪ R).filter fun x => B i x).card ≤ 120) ∧
    (∀ x ∈ Q ∪ R, (Finset.univ.filter fun i : Fin u => B i x).card ≤ 120) := by
  intro B
  refine ⟨?_, ?_⟩
  · intro i
    let outL : Finset α := Finset.univ.image fun k : Fin 40 => (f k i).1.1
    let inL : Finset α := (Finset.univ : Finset (Fin 40 × Fin 2)).biUnion fun p =>
      ((Q ∪ R).filter fun x => ∃ hx : x ∈ Q ∪ R, g p.1 ⟨x, hx⟩ = (i, p.2))
    have hsub : (Q ∪ R).filter (fun x => B i x) ⊆ outL ∪ inL := by
      intro x hx
      obtain ⟨hxQR, hB⟩ := Finset.mem_filter.mp hx
      rcases hB with ⟨k, rfl⟩ | ⟨hx', k, hk⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(k, (g k ⟨x, hx'⟩).2), Finset.mem_univ _, ?_⟩)
        exact Finset.mem_filter.mpr ⟨hxQR, hx', Prod.ext hk rfl⟩
    have hout : outL.card ≤ 40 := Finset.card_image_le.trans (by simp)
    have hin : inL.card ≤ 80 := by
      calc inL.card ≤ ∑ p : Fin 40 × Fin 2,
              ((Q ∪ R).filter fun x => ∃ hx : x ∈ Q ∪ R, g p.1 ⟨x, hx⟩ = (i, p.2)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin 40 × Fin 2, 1 := Finset.sum_le_sum fun p _ =>
            Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => by
              obtain ⟨_, hx1, h1⟩ := Finset.mem_filter.mp hx₁
              obtain ⟨_, hx2, h2⟩ := Finset.mem_filter.mp hx₂
              exact congrArg Subtype.val ((g p.1).injective (h1.trans h2.symm))
        _ = 80 := by simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le outL inL).trans ((add_le_add hout hin).trans_eq (by norm_num)))
  · intro x hxQR
    let outR : Finset (Fin u) := Finset.univ.image fun k : Fin 40 => (g k ⟨x, hxQR⟩).1
    let inR : Finset (Fin u) := (Finset.univ : Finset (Fin 40 × Fin 2)).biUnion fun p =>
      Finset.univ.filter fun i : Fin u => (f p.1 i).1.1 = x ∧ (f p.1 i).2 = p.2
    have hsub : Finset.univ.filter (fun i : Fin u => B i x) ⊆ outR ∪ inR := by
      intro i hi
      simp only [Finset.mem_union, outR, inR, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, B] at hi ⊢
      rcases hi with ⟨k, hk⟩ | ⟨_, k, hk⟩
      · exact Or.inr ⟨(k, (f k i).2), hk, rfl⟩
      · exact Or.inl ⟨k, hk⟩
    have hout : outR.card ≤ 40 := Finset.card_image_le.trans (by simp)
    have hin : inR.card ≤ 80 := by
      calc inR.card ≤ ∑ p : Fin 40 × Fin 2,
              (Finset.univ.filter fun i : Fin u => (f p.1 i).1.1 = x ∧ (f p.1 i).2 = p.2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin 40 × Fin 2, 1 := Finset.sum_le_sum fun p _ =>
            Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => by
              obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hi₁
              obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hi₂
              exact (f p.1).injective (Prod.ext (Subtype.ext (h1a.trans h2a.symm)) (h1b.trans h2b.symm))
        _ = 80 := by simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le outR inR).trans ((add_le_add hout hin).trans_eq (by norm_num)))

/-- **Montgomery's Deletion-Resilient Bounded-Degree Bipartite Absorber (Lemma 3.3):**
For any disjoint finite sets `Q, R` with `2 * |Q| ≤ |R|`, `4 * l ≤ |Q|`, and `v = |Q| + |R| ≥ 12`,
putting `u = v - 2 * l`, there exists a bipartite graph `B : Fin u → α → Prop` supported on
`Q ∪ R` with maximum degree at most `120` on **both** sides such that for **every** subset
`D ⊆ Q` with `|D| = 2 * l`, the induced bipartite graph between `Fin u` and `(Q \ D) ∪ R`
admits a perfect matching (bijection `φ : Fin u → α` onto `(Q \ D) ∪ R` with `B i (φ i)`). -/
theorem exists_montgomery_deletion_resilient_absorber {α : Type*} [DecidableEq α]
    (Q R : Finset α) (l : ℕ)
    (hQR : Disjoint Q R) (hrq : 2 * Q.card ≤ R.card) (hlq : 4 * l ≤ Q.card)
    (hv12 : 12 ≤ Q.card + R.card) :
    let u := Q.card + R.card - 2 * l
    ∃ B : Fin u → α → Prop,
      (∀ i x, B i x → x ∈ Q ∪ R) ∧
      (∀ i : Fin u, ((Q ∪ R).filter fun x => B i x).card ≤ 120) ∧
      (∀ x ∈ Q ∪ R, (Finset.univ.filter fun i : Fin u => B i x).card ≤ 120) ∧
      ∀ D ⊆ Q, D.card = 2 * l →
        ∃ φ : Fin u → α,
          Function.Injective φ ∧
          (∀ i : Fin u, φ i ∈ (Q \ D) ∪ R) ∧
          (∀ x ∈ (Q \ D) ∪ R, ∃ i : Fin u, φ i = x) ∧
          (∀ i : Fin u, B i (φ i)) := by
  intro u
  set v : ℕ := Q.card + R.card
  set rsz : ℕ := R.card
  set m : ℕ := (u + 1) / 2
  have h12l : 12 * l ≤ v := by omega
  have h5v_6u : 5 * v ≤ 6 * u := by omega
  have hu10 : 10 ≤ u := by omega
  have hu9 : 9 ≤ u := by omega
  have h3r_2u : 2 * u ≤ 3 * rsz := by omega
  have hv_2u : v ≤ 2 * u := by omega
  have hr_2u : rsz ≤ 2 * u := by omega
  have hu_2r : u ≤ 2 * rsz := by omega
  have hm_le_r : m ≤ rsz := by omega
  have hm_le_u : m ≤ u := by omega
  have hr_pos : 0 < rsz := by omega
  have hu_pos : 0 < u := by omega
  let S := {x : α // x ∈ Q ∪ R}
  let Rsub := {x : α // x ∈ R}
  have hcard_S : Fintype.card S = v := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hQR]
  have hcard_R : Fintype.card Rsub = rsz := Fintype.card_coe R
  have hcard_L : Fintype.card (Fin u) = u := Fintype.card_fin u
  -- `40 + 40` random uniform injections.
  let Ω₁ := Fin 40 → (Fin u ↪ Rsub × Fin 2)
  let Ω₂ := Fin 40 → (S ↪ Fin u × Fin 2)
  have hne₁ : Nonempty Ω₁ := by
    have hcard_pos : 0 < Fintype.card (Fin u ↪ Rsub × Fin 2) := by
      rw [Fintype.card_embedding_eq, Fintype.card_prod, hcard_R, hcard_L, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr (by omega)
    exact ⟨fun _ => Classical.choice (Fintype.card_pos_iff.mp hcard_pos)⟩
  have hne₂ : Nonempty Ω₂ := by
    have hcard_pos : 0 < Fintype.card (S ↪ Fin u × Fin 2) := by
      rw [Fintype.card_embedding_eq, Fintype.card_prod, hcard_S, hcard_L, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr (by omega)
    exact ⟨fun _ => Classical.choice (Fintype.card_pos_iff.mp hcard_pos)⟩
  have hc1_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne₁
  have hc2_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne₂
  -- Left bad event: some `J ⊆ Fin u` of size `2 ≤ |J| ≤ m` has `< |J|` outgoing neighbors in `R`.
  let bad₁ : Finset Ω₁ := Finset.univ.filter fun f =>
    ∃ J : Finset (Fin u), 2 ≤ J.card ∧ J.card ≤ m ∧
      (Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ J, (f k i).1 = y).card < J.card
  -- Right bad event: some `J ⊆ S` of size `2 ≤ |J| ≤ m` has `< |J|` outgoing neighbors in `Fin u`.
  let bad₂ : Finset Ω₂ := Finset.univ.filter fun g =>
    ∃ J : Finset S, 2 ≤ J.card ∧ J.card ≤ m ∧
      (Finset.univ.filter fun i : Fin u => ∃ k : Fin 40, ∃ x ∈ J, (g k x).1 = i).card < J.card
  have hbad₁_lt : (bad₁.card : ℝ) < (Fintype.card Ω₁ : ℝ) / 2 := by
    have hsub : bad₁ ⊆ (Finset.Icc 2 m).biUnion fun j =>
        (Finset.univ.powersetCard j).biUnion fun J : Finset (Fin u) =>
          (Finset.univ.powersetCard j).biUnion fun T : Finset Rsub =>
            Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T := by
      intro f hf
      obtain ⟨J, hJ2, hJm, hNlt⟩ := (Finset.mem_filter.mp hf).2
      let N : Finset Rsub := Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ J, (f k i).1 = y
      obtain ⟨T, hNT, hTc⟩ := Finset.exists_superset_card_eq (s := N) (n := J.card)
        (le_of_lt hNlt) (by rw [Fintype.card_coe]; exact by omega)
      refine Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_Icc.mpr ⟨hJ2, hJm⟩,
        Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun k i hi =>
          hNT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, i, hi, rfl⟩)⟩⟩⟩⟩
    have hcard_JT : ∀ (j : ℕ) (J : Finset (Fin u)) (T : Finset Rsub),
        j ∈ Finset.Icc 2 m → J.card = j → T.card = j →
        ((Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card : ℝ) ≤
          ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j * (Fintype.card Ω₁ : ℝ) := by
      intro j J T hj hJc hTc
      let T2 : Finset (Rsub × Fin 2) := T ×ˢ Finset.univ
      have hT2_card : T2.card = 2 * j := by simp [T2, hTc, mul_comm]
      let single : Finset (Fin u ↪ Rsub × Fin 2) :=
        Finset.univ.filter fun h => ∀ i ∈ J, h i ∈ T2
      have hprod_eq : (Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card =
          single.card ^ 40 := by
        have hiff : ∀ f : Ω₁, (∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T) ↔ ∀ k : Fin 40, f k ∈ single := by
          intro f; refine forall_congr' fun k => by simp [single, T2]
        simp_rw [hiff]
        calc (Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, f k ∈ single).card
            = Fintype.card {f : Ω₁ // ∀ k : Fin 40, f k ∈ single} := (Fintype.card_subtype _).symm
          _ = Fintype.card (Fin 40 → {h : Fin u ↪ Rsub × Fin 2 // h ∈ single}) :=
                Fintype.card_congr
                  ⟨fun f k => ⟨f.1 k, f.2 k⟩, fun f => ⟨fun k => (f k).1, fun k => (f k).2⟩,
                   fun _ => rfl, fun _ => rfl⟩
          _ = single.card ^ 40 := by simp [Fintype.card_pi, Fintype.card_coe]
      have hsingle_le := card_embedding_maps_into_le J T2
        (by rw [hJc, hT2_card]; omega)
        (by have := (Finset.mem_Icc.mp hj).2; rw [Fintype.card_prod, hcard_R, Fintype.card_fin, hT2_card]; omega)
        (by rw [Fintype.card_prod, hcard_R, Fintype.card_fin]; omega)
      rw [hJc, hT2_card, Fintype.card_prod, hcard_R, Fintype.card_fin] at hsingle_le
      have hratio : ((2 * j : ℕ) : ℝ) / ((rsz * 2 : ℕ) : ℝ) ≤ 3 * (j : ℝ) / (2 * (u : ℝ)) := by
        push_cast
        have h1 : (2 * (j : ℝ)) / ((rsz : ℝ) * 2) = (j : ℝ) / (rsz : ℝ) := by
          field_simp [ne_of_gt (by exact_mod_cast hr_pos : (0 : ℝ) < rsz)]
        rw [h1, div_le_div_iff₀ (by exact_mod_cast hr_pos) (by positivity)]
        have : (2 : ℝ) * (u : ℝ) ≤ 3 * (rsz : ℝ) := by exact_mod_cast h3r_2u
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hsingle_le' : (single.card : ℝ) ≤
          ((2 * j : ℕ) / (rsz * 2 : ℕ) : ℝ) ^ j * (Fintype.card (Fin u ↪ Rsub × Fin 2) : ℝ) := by
        convert hsingle_le using 2
        congr 1; ext h; simp [single]
      have hpow_le : (single.card : ℝ) ≤
          (3 * (j : ℝ) / (2 * (u : ℝ))) ^ j * (Fintype.card (Fin u ↪ Rsub × Fin 2) : ℝ) :=
        hsingle_le'.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hratio j) (Nat.cast_nonneg _))
      have hcard_Ω₁ : Fintype.card Ω₁ = (Fintype.card (Fin u ↪ Rsub × Fin 2)) ^ 40 := by
        simp [Ω₁]
      rw [hprod_eq, hcard_Ω₁]; push_cast
      calc (single.card : ℝ) ^ 40
          ≤ ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ j * (Fintype.card (Fin u ↪ Rsub × Fin 2) : ℝ)) ^ 40 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hpow_le 40
        _ = ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j *
              (Fintype.card (Fin u ↪ Rsub × Fin 2) : ℝ) ^ 40 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 40]
    have hsum_le : (bad₁.card : ℝ) ≤
        (∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j) * (Fintype.card Ω₁ : ℝ) := by
      calc (bad₁.card : ℝ)
          ≤ ∑ j ∈ Finset.Icc 2 m, ∑ J ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
              ∑ T ∈ (Finset.univ : Finset Rsub).powersetCard j,
                ((Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card : ℝ) := by
              have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have h2 : ∑ j ∈ Finset.Icc 2 m,
                  ((Finset.univ.powersetCard j).biUnion fun J : Finset (Fin u) =>
                    (Finset.univ.powersetCard j).biUnion fun T : Finset Rsub =>
                      Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card ≤
                  ∑ j ∈ Finset.Icc 2 m, ∑ J ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                    ∑ T ∈ (Finset.univ : Finset Rsub).powersetCard j,
                      (Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card :=
                Finset.sum_le_sum fun j _ => Finset.card_biUnion_le.trans
                  (Finset.sum_le_sum fun J _ => Finset.card_biUnion_le)
              exact_mod_cast h1.trans h2
        _ ≤ ∑ j ∈ Finset.Icc 2 m,
              ((u.choose j : ℝ) * (rsz.choose j : ℝ) * ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j) *
                (Fintype.card Ω₁ : ℝ) :=
              Finset.sum_le_sum fun j hj => by
                calc ∑ J ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                        ∑ T ∈ (Finset.univ : Finset Rsub).powersetCard j,
                          ((Finset.univ.filter fun f : Ω₁ => ∀ k : Fin 40, ∀ i ∈ J, (f k i).1 ∈ T).card : ℝ)
                    ≤ ∑ _J ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                        ∑ _T ∈ (Finset.univ : Finset Rsub).powersetCard j,
                          ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j * (Fintype.card Ω₁ : ℝ) :=
                      Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun T hT =>
                        hcard_JT j J T hj (Finset.mem_powersetCard.mp hJ).2 (Finset.mem_powersetCard.mp hT).2
                  _ = _ := by
                      simp [Finset.card_powersetCard, Finset.card_univ, hcard_L, hcard_R]; ring
        _ ≤ ∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j * (Fintype.card Ω₁ : ℝ) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (by
                have hj2 := (Finset.mem_Icc.mp hj).1
                have hjm := (Finset.mem_Icc.mp hj).2
                have hr2u : (rsz : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hr_2u
                have hcu2 : (u.choose j : ℝ) ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                  (choose_le_exp_mul_div_pow u j (by omega)).trans
                    (pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right (by
                        have := mul_le_mul_of_nonneg_left
                          (show (u : ℝ) ≤ 2 * (u : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) u])
                          (le_of_lt (Real.exp_pos 1))
                        linarith) (Nat.cast_nonneg j)) j)
                have hcr2 : (rsz.choose j : ℝ) ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                  (choose_le_exp_mul_div_pow rsz j (by omega)).trans
                    (pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right (by
                        have := mul_le_mul_of_nonneg_left hr2u (le_of_lt (Real.exp_pos 1))
                        linarith) (Nat.cast_nonneg j)) j)
                have hch : (u.choose j : ℝ) * (rsz.choose j : ℝ) ≤
                    ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j := by
                  calc (u.choose j : ℝ) * (rsz.choose j : ℝ)
                      ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j *
                          (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                        mul_le_mul hcu2 hcr2 (Nat.cast_nonneg _) (by positivity)
                    _ = ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j := by rw [← mul_pow, ← sq]
                calc (u.choose j : ℝ) * (rsz.choose j : ℝ) * ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j
                    ≤ ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j *
                        ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j :=
                      mul_le_mul_of_nonneg_right hch (by positivity)
                  _ = ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2 *
                        (3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j := (mul_pow _ _ _).symm
                  _ ≤ (1 / 4 : ℝ) ^ j := pow_le_pow_left₀ (by positivity)
                        (le_of_lt (montgomery_base_lt_quarter hu9 hj2 hjm)) j) (le_of_lt hc1_pos)
        _ = (∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j) * (Fintype.card Ω₁ : ℝ) := (Finset.sum_mul _ _ _).symm
    have hgeom := sum_Icc_two_quarter_pow_le m
    nlinarith
  have hbad₂_lt : (bad₂.card : ℝ) < (Fintype.card Ω₂ : ℝ) / 2 := by
    have hsub : bad₂ ⊆ (Finset.Icc 2 m).biUnion fun j =>
        (Finset.univ.powersetCard j).biUnion fun J : Finset S =>
          (Finset.univ.powersetCard j).biUnion fun T : Finset (Fin u) =>
            Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T := by
      intro g hg
      obtain ⟨J, hJ2, hJm, hNlt⟩ := (Finset.mem_filter.mp hg).2
      let N : Finset (Fin u) := Finset.univ.filter fun i : Fin u => ∃ k : Fin 40, ∃ x ∈ J, (g k x).1 = i
      obtain ⟨T, hNT, hTc⟩ := Finset.exists_superset_card_eq (s := N) (n := J.card)
        (le_of_lt hNlt) (by rw [hcard_L]; omega)
      refine Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_Icc.mpr ⟨hJ2, hJm⟩,
        Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun k x hx =>
          hNT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, x, hx, rfl⟩)⟩⟩⟩⟩
    have hcard_JT : ∀ (j : ℕ) (J : Finset S) (T : Finset (Fin u)),
        j ∈ Finset.Icc 2 m → J.card = j → T.card = j →
        ((Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card : ℝ) ≤
          ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j * (Fintype.card Ω₂ : ℝ) := by
      intro j J T hj hJc hTc
      let T2 : Finset (Fin u × Fin 2) := T ×ˢ Finset.univ
      have hT2_card : T2.card = 2 * j := by simp [T2, hTc, mul_comm]
      let single : Finset (S ↪ Fin u × Fin 2) :=
        Finset.univ.filter fun h => ∀ x ∈ J, h x ∈ T2
      have hprod_eq : (Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card =
          single.card ^ 40 := by
        have hiff : ∀ g : Ω₂, (∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T) ↔ ∀ k : Fin 40, g k ∈ single := by
          intro g; refine forall_congr' fun k => by simp [single, T2]
        simp_rw [hiff]
        calc (Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, g k ∈ single).card
            = Fintype.card {g : Ω₂ // ∀ k : Fin 40, g k ∈ single} := (Fintype.card_subtype _).symm
          _ = Fintype.card (Fin 40 → {h : S ↪ Fin u × Fin 2 // h ∈ single}) :=
                Fintype.card_congr
                  ⟨fun g k => ⟨g.1 k, g.2 k⟩, fun g => ⟨fun k => (g k).1, fun k => (g k).2⟩,
                   fun _ => rfl, fun _ => rfl⟩
          _ = single.card ^ 40 := by simp [Fintype.card_pi, Fintype.card_coe]
      have hsingle_le := card_embedding_maps_into_le J T2
        (by rw [hJc, hT2_card]; omega)
        (by have := (Finset.mem_Icc.mp hj).2; rw [Fintype.card_prod, hcard_L, Fintype.card_fin, hT2_card]; omega)
        (by rw [Fintype.card_prod, hcard_L, Fintype.card_fin]; omega)
      rw [hJc, hT2_card, Fintype.card_prod, hcard_L, Fintype.card_fin] at hsingle_le
      have hratio : ((2 * j : ℕ) : ℝ) / ((u * 2 : ℕ) : ℝ) ≤ 3 * (j : ℝ) / (2 * (u : ℝ)) := by
        push_cast; have hu_p : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
        field_simp [ne_of_gt hu_p]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hpow_le : (single.card : ℝ) ≤
          (3 * (j : ℝ) / (2 * (u : ℝ))) ^ j * (Fintype.card (S ↪ Fin u × Fin 2) : ℝ) :=
        hsingle_le.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hratio j) (Nat.cast_nonneg _))
      have hcard_Ω₂ : Fintype.card Ω₂ = (Fintype.card (S ↪ Fin u × Fin 2)) ^ 40 := by
        simp [Ω₂]
      rw [hprod_eq, hcard_Ω₂]; push_cast
      calc (single.card : ℝ) ^ 40
          ≤ ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ j * (Fintype.card (S ↪ Fin u × Fin 2) : ℝ)) ^ 40 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hpow_le 40
        _ = ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j *
              (Fintype.card (S ↪ Fin u × Fin 2) : ℝ) ^ 40 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 40]
    have hsum_le : (bad₂.card : ℝ) ≤
        (∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j) * (Fintype.card Ω₂ : ℝ) := by
      calc (bad₂.card : ℝ)
          ≤ ∑ j ∈ Finset.Icc 2 m, ∑ J ∈ (Finset.univ : Finset S).powersetCard j,
              ∑ T ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                ((Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card : ℝ) := by
              have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have h2 : ∑ j ∈ Finset.Icc 2 m,
                  ((Finset.univ.powersetCard j).biUnion fun J : Finset S =>
                    (Finset.univ.powersetCard j).biUnion fun T : Finset (Fin u) =>
                      Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card ≤
                  ∑ j ∈ Finset.Icc 2 m, ∑ J ∈ (Finset.univ : Finset S).powersetCard j,
                    ∑ T ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                      (Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card :=
                Finset.sum_le_sum fun j _ => Finset.card_biUnion_le.trans
                  (Finset.sum_le_sum fun J _ => Finset.card_biUnion_le)
              exact_mod_cast h1.trans h2
        _ ≤ ∑ j ∈ Finset.Icc 2 m,
              ((v.choose j : ℝ) * (u.choose j : ℝ) * ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j) *
                (Fintype.card Ω₂ : ℝ) :=
              Finset.sum_le_sum fun j hj => by
                calc ∑ J ∈ (Finset.univ : Finset S).powersetCard j,
                        ∑ T ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                          ((Finset.univ.filter fun g : Ω₂ => ∀ k : Fin 40, ∀ x ∈ J, (g k x).1 ∈ T).card : ℝ)
                    ≤ ∑ _J ∈ (Finset.univ : Finset S).powersetCard j,
                        ∑ _T ∈ (Finset.univ : Finset (Fin u)).powersetCard j,
                          ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j * (Fintype.card Ω₂ : ℝ) :=
                      Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun T hT =>
                        hcard_JT j J T hj (Finset.mem_powersetCard.mp hJ).2 (Finset.mem_powersetCard.mp hT).2
                  _ = _ := by
                      simp [Finset.card_powersetCard, Finset.card_univ, hcard_L, hcard_S]; ring
        _ ≤ ∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j * (Fintype.card Ω₂ : ℝ) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (by
                have hj2 := (Finset.mem_Icc.mp hj).1
                have hjm := (Finset.mem_Icc.mp hj).2
                have hv2u : (v : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hv_2u
                have hcv2 : (v.choose j : ℝ) ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                  (choose_le_exp_mul_div_pow v j (by omega)).trans
                    (pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right (by
                        have := mul_le_mul_of_nonneg_left hv2u (le_of_lt (Real.exp_pos 1))
                        linarith) (Nat.cast_nonneg j)) j)
                have hcu2 : (u.choose j : ℝ) ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                  (choose_le_exp_mul_div_pow u j (by omega)).trans
                    (pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right (by
                        have := mul_le_mul_of_nonneg_left
                          (show (u : ℝ) ≤ 2 * (u : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) u])
                          (le_of_lt (Real.exp_pos 1))
                        linarith) (Nat.cast_nonneg j)) j)
                have hch : (v.choose j : ℝ) * (u.choose j : ℝ) ≤
                    ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j := by
                  calc (v.choose j : ℝ) * (u.choose j : ℝ)
                      ≤ (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j *
                          (2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ j :=
                        mul_le_mul hcv2 hcu2 (Nat.cast_nonneg _) (by positivity)
                    _ = ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j := by rw [← mul_pow, ← sq]
                calc (v.choose j : ℝ) * (u.choose j : ℝ) * ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j
                    ≤ ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2) ^ j *
                        ((3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j :=
                      mul_le_mul_of_nonneg_right hch (by positivity)
                  _ = ((2 * Real.exp 1 * (u : ℝ) / (j : ℝ)) ^ 2 *
                        (3 * (j : ℝ) / (2 * (u : ℝ))) ^ 40) ^ j := (mul_pow _ _ _).symm
                  _ ≤ (1 / 4 : ℝ) ^ j := pow_le_pow_left₀ (by positivity)
                        (le_of_lt (montgomery_base_lt_quarter hu9 hj2 hjm)) j) (le_of_lt hc2_pos)
        _ = (∑ j ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ j) * (Fintype.card Ω₂ : ℝ) := (Finset.sum_mul _ _ _).symm
    have hgeom := sum_Icc_two_quarter_pow_le m
    nlinarith
  obtain ⟨f, hf⟩ : ∃ f : Ω₁, f ∉ bad₁ := by
    by_contra hall; push Not at hall
    have heq : bad₁ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hbad₁_lt; linarith
  obtain ⟨g, hg⟩ : ∃ g : Ω₂, g ∉ bad₂ := by
    by_contra hall; push Not at hall
    have heq : bad₂ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hbad₂_lt; linarith
  -- Construct bipartite graph `B` by projecting the `40 + 40` injections.
  let B : Fin u → α → Prop := fun i x =>
    (∃ k : Fin 40, (f k i).1.1 = x) ∨ (∃ hx : x ∈ Q ∪ R, ∃ k : Fin 40, (g k ⟨x, hx⟩).1 = i)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- Support inside `Q ∪ R`.
    intro i x hB
    rcases hB with ⟨k, rfl⟩ | ⟨hx, _⟩
    · exact Finset.mem_union_right Q (f k i).1.2
    · exact hx
  · -- Left degree `≤ 40 + 80 = 120`.
    intro i; convert (montgomery_bipartite_deg_le f g).1 i
  · -- Right degree `≤ 40 + 80 = 120`.
    intro x hxQR; convert (montgomery_bipartite_deg_le f g).2 x hxQR
  · -- Perfect matching after ANY `2 * l` deletions `D ⊆ Q`, via Hall's Marriage Theorem.
    intro D hDQ hDc
    let S' : Finset α := (Q \ D) ∪ R
    have hS'_sub : S' ⊆ Q ∪ R := Finset.union_subset_union Finset.sdiff_subset le_rfl
    have hS'_card : S'.card = u := by
      have hd : Disjoint (Q \ D) R := hQR.mono_left Finset.sdiff_subset
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hDQ, hDc]
      omega
    let nbr : Fin u → Finset α := fun i => S'.filter fun x => B i x
    have hhall : ∀ A : Finset (Fin u), A.card ≤ (A.biUnion nbr).card := by
      intro A
      by_cases hA0 : A.card = 0
      · omega
      · by_cases hA1 : A.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA1
          have hmem : (f 0 i).1.1 ∈ ({i} : Finset (Fin u)).biUnion nbr := by
            rw [Finset.singleton_biUnion]
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (f 0 i).1.2, Or.inl ⟨0, rfl⟩⟩
          exact by simpa using Finset.one_le_card.mpr ⟨_, hmem⟩
        · by_cases hAm : A.card ≤ m
          · have hexp : ¬ (Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ A, (f k i).1 = y).card < A.card := by
              intro hlt
              exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, A, by omega, hAm, hlt⟩)
            push Not at hexp
            have hsub_img : (Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ A, (f k i).1 = y).image Subtype.val ⊆
                A.biUnion nbr := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨k, i, hiA, hki⟩ := (Finset.mem_filter.mp hy).2
              exact Finset.mem_biUnion.mpr ⟨i, hiA,
                Finset.mem_filter.mpr ⟨Finset.mem_union_right _ y.2, Or.inl ⟨k, congrArg Subtype.val hki⟩⟩⟩
            have hcard_eq : ((Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ A, (f k i).1 = y).image Subtype.val).card =
                (Finset.univ.filter fun y : Rsub => ∃ k : Fin 40, ∃ i ∈ A, (f k i).1 = y).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            exact hexp.trans (hcard_eq ▸ Finset.card_le_card hsub_img)
          · -- Large `A`: `|A| > m`, derive a small violating set on the right side!
            by_contra hlt; push Not at hlt
            let C : Finset α := S' \ A.biUnion nbr
            have hsub_N : A.biUnion nbr ⊆ S' := Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _
            have hC_card : C.card = u - (A.biUnion nbr).card := by
              rw [Finset.card_sdiff_of_subset hsub_N, hS'_card]
            have hA_le : A.card ≤ u := (Finset.card_le_univ A).trans (by simp [hcard_L])
            have hC_ge : u - A.card + 1 ≤ C.card := by omega
            have hC_sub_S : C ⊆ Q ∪ R := Finset.sdiff_subset.trans hS'_sub
            let CS : Finset S := Finset.univ.filter fun x : S => x.1 ∈ C
            have hCS_card : CS.card = C.card := by
              have himg : CS.image Subtype.val = C := by
                ext x; simp only [Finset.mem_image, CS, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hC_sub_S hx⟩, hx, rfl⟩⟩
              rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
            -- Every outgoing neighbor of `CS` avoids `A` (lies in `univ \ A`).
            have hN_sub : ∀ J ⊆ CS,
                (Finset.univ.filter fun i : Fin u => ∃ k : Fin 40, ∃ x ∈ J, (g k x).1 = i) ⊆
                  Finset.univ \ A := by
              intro J hJ i hi
              obtain ⟨k, x, hxJ, hki⟩ := (Finset.mem_filter.mp hi).2
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiA => ?_⟩
              have hxC : x.1 ∈ C := (Finset.mem_filter.mp (hJ hxJ)).2
              have hxS' : x.1 ∈ S' := (Finset.mem_sdiff.mp hxC).1
              have hx_in : x.1 ∈ A.biUnion nbr := Finset.mem_biUnion.mpr
                ⟨i, hiA, Finset.mem_filter.mpr ⟨hxS', Or.inr ⟨x.2, k, hki⟩⟩⟩
              exact (Finset.mem_sdiff.mp hxC).2 hx_in
            have hcompl_card : (Finset.univ \ A).card = u - A.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard_L]
            by_cases hCS1 : CS.card = 1
            · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hCS1
              have hmem : (g 0 x).1 ∈ Finset.univ \ A := hN_sub CS le_rfl
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, x, by simp [hx], rfl⟩)
              have hpos : 1 ≤ (Finset.univ \ A).card := Finset.one_le_card.mpr ⟨_, hmem⟩
              omega
            · have hCS_ge2 : 2 ≤ CS.card := by omega
              have hchoose_J : ∃ J ⊆ CS, 2 ≤ J.card ∧ J.card ≤ m ∧ u - A.card + 1 ≤ J.card := by
                by_cases hle : CS.card ≤ m
                · exact ⟨CS, le_rfl, hCS_ge2, hle, by omega⟩
                · obtain ⟨J, hJCS, hJc⟩ := Finset.exists_subset_card_eq (by omega : m ≤ CS.card)
                  exact ⟨J, hJCS, by omega, by omega, by omega⟩
              obtain ⟨J, hJCS, hJ2, hJm, hJge⟩ := hchoose_J
              have hN_le : (Finset.univ.filter fun i : Fin u => ∃ k : Fin 40, ∃ x ∈ J, (g k x).1 = i).card < J.card := by
                have h1 := Finset.card_le_card (hN_sub J hJCS)
                omega
              exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, J, hJ2, hJm, hN_le⟩)
    obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
    refine ⟨φ, hφ_inj, fun i => (Finset.mem_filter.mp (hφ_mem i)).1, ?_,
      fun i => (Finset.mem_filter.mp (hφ_mem i)).2⟩
    -- Surjectivity onto `S'` follows automatically from `|Fin u| = u = |S'|`.
    have himg_eq : Finset.univ.image φ = S' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (hφ_mem i)).1
      · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, hcard_L, hS'_card]
    intro x hx
    have hx' : x ∈ Finset.univ.image φ := himg_eq.symm ▸ hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i, hi⟩

/-- **Abstract 2-State Switching-Gadget Absorber Completion Principle:**
Given a deletion-resilient bipartite graph `B : Fin u → α → Prop` on `Q ∪ R` and a disjoint family
of 2-state auxiliary gadgets indexed by its edges `(i, x)` — each having an `idle` tiling covering
exactly `aux (i, x)` and an `active` tiling covering exactly `aux (i, x) ∪ {embedL i, embedR x}` —
every subset `D ⊆ Q` of size `2 * l` activates a pairwise-disjoint exact tiling covering all left
positions `Fin u`, all surviving right vertices `(Q \ D) ∪ R`, and all auxiliary sets. -/
theorem abstract_absorber_completion {α Obj Tile : Type*} [DecidableEq α] [DecidableEq Obj] [DecidableEq Tile]
    {u l : ℕ} (Q R : Finset α) (B : Fin u → α → Prop)
    (hmatch : ∀ D ⊆ Q, D.card = 2 * l →
      ∃ φ : Fin u → α,
        Function.Injective φ ∧
        (∀ i : Fin u, φ i ∈ (Q \ D) ∪ R) ∧
        (∀ x ∈ (Q \ D) ∪ R, ∃ i : Fin u, φ i = x) ∧
        (∀ i : Fin u, B i (φ i)))
    (embedL : Fin u → Obj) (embedR : α → Obj)
    (aux : Fin u × α → Finset Obj)
    (cover : Tile → Finset Obj)
    (idle active : Fin u × α → Finset Tile)
    (hdisj_aux : ∀ e₁ ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      ∀ e₂ ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      e₁ ≠ e₂ → Disjoint (aux e₁) (aux e₂))
    (hdisj_L : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      Disjoint (aux e) (Finset.univ.image embedL))
    (hdisj_R : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      Disjoint (aux e) ((Q ∪ R).image embedR))
    (hdisj_LR : Disjoint (Finset.univ.image embedL) ((Q ∪ R).image embedR))
    (hinjL : Function.Injective embedL)
    (hinjR : Set.InjOn embedR (Q ∪ R : Set α))
    (hidle_disj : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      ∀ t₁ ∈ idle e, ∀ t₂ ∈ idle e, t₁ ≠ t₂ → Disjoint (cover t₁) (cover t₂))
    (hidle_union : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      (idle e).biUnion cover = aux e)
    (hactive_disj : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      ∀ t₁ ∈ active e, ∀ t₂ ∈ active e, t₁ ≠ t₂ → Disjoint (cover t₁) (cover t₂))
    (hactive_union : ∀ e ∈ (Finset.univ ×ˢ (Q ∪ R)).filter (fun e => B e.1 e.2),
      (active e).biUnion cover = aux e ∪ {embedL e.1, embedR e.2})
    {D : Finset α} (hDQ : D ⊆ Q) (hDc : D.card = 2 * l) :
    let edges := (Finset.univ ×ˢ (Q ∪ R)).filter fun e => B e.1 e.2
    ∃ T : Finset Tile,
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (cover t₁) (cover t₂)) ∧
      T.biUnion cover =
        (Finset.univ.image embedL) ∪ (((Q \ D) ∪ R).image embedR) ∪ (edges.biUnion aux) := by
  intro edges
  obtain ⟨φ, hφ_inj, hφ_mem, hφ_surj, hφ_B⟩ := hmatch D hDQ hDc
  let M : Finset (Fin u × α) := Finset.univ.image fun i : Fin u => (i, φ i)
  have hM_sub : M ⊆ edges := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hQR_mem : φ i ∈ Q ∪ R := Finset.union_subset_union Finset.sdiff_subset le_rfl (hφ_mem i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, hQR_mem⟩, hφ_B i⟩
  let family : Fin u × α → Finset Tile := fun e => if e ∈ M then active e else idle e
  let T : Finset Tile := edges.biUnion family
  have hfam_cover : ∀ e ∈ edges, (family e).biUnion cover =
      if e ∈ M then aux e ∪ {embedL e.1, embedR e.2} else aux e := fun e he => by
    dsimp [family]; split_ifs
    · exact hactive_union e he
    · exact hidle_union e he
  have hfam_disj_edge : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
      Disjoint ((family e₁).biUnion cover) ((family e₂).biUnion cover) := by
    intro e₁ h₁ e₂ h₂ hne
    rw [hfam_cover e₁ h₁, hfam_cover e₂ h₂]
    have hda := hdisj_aux e₁ h₁ e₂ h₂ hne
    have hpair_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
        Disjoint ({embedL e₁.1, embedR e₁.2} : Finset Obj) {embedL e₂.1, embedR e₂.2} := by
      intro a ha b hb hab
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
      have hi_ne : i₁ ≠ i₂ := fun h => hab (by subst h; rfl)
      have hm1 : φ i₁ ∈ Q ∪ R := Finset.union_subset_union Finset.sdiff_subset le_rfl (hφ_mem i₁)
      have hm2 : φ i₂ ∈ Q ∪ R := Finset.union_subset_union Finset.sdiff_subset le_rfl (hφ_mem i₂)
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · exact hi_ne (hinjL heq)
      · exact Finset.disjoint_left.mp hdisj_LR (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by rw [heq]; exact Finset.mem_image_of_mem _ hm2)
      · exact Finset.disjoint_left.mp hdisj_LR
          (by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ hm1)
      · exact hi_ne (hφ_inj (hinjR (by simpa [Finset.coe_union] using hm1)
          (by simpa [Finset.coe_union] using hm2) heq))
    have hLR_aux : ∀ a ∈ edges, ∀ b ∈ edges,
        Disjoint (aux a) ({embedL b.1, embedR b.2} : Finset Obj) := fun a ha b hb => by
      have hbR : b.2 ∈ Q ∪ R := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨Finset.disjoint_left.mp (hdisj_L a ha) |> fun h hm => h hm (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        Finset.disjoint_left.mp (hdisj_R a ha) |> fun h hm => h hm (Finset.mem_image_of_mem _ hbR)⟩
    split_ifs with hm1 hm2 hm2
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hda, hLR_aux e₁ h₁ e₂ h₂⟩,
         Finset.disjoint_union_right.mpr ⟨(hLR_aux e₂ h₂ e₁ h₁).symm, hpair_disj e₁ hm1 e₂ hm2 hne⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hda, (hLR_aux e₂ h₂ e₁ h₁).symm⟩
    · exact Finset.disjoint_union_right.mpr ⟨hda, hLR_aux e₁ h₁ e₂ h₂⟩
    · exact hda
  refine ⟨T, ?_, ?_⟩
  · -- Pairwise disjointness of tile covers across `T`.
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨e₁, he₁, ht1⟩ := Finset.mem_biUnion.mp ht₁
    obtain ⟨e₂, he₂, ht2⟩ := Finset.mem_biUnion.mp ht₂
    by_cases he : e₁ = e₂
    · subst he
      dsimp [family] at ht1 ht2; split_ifs at ht1 ht2
      · exact hactive_disj e₁ he₁ t₁ ht1 t₂ ht2 hne
      · exact hidle_disj e₁ he₁ t₁ ht1 t₂ ht2 hne
    · exact (hfam_disj_edge e₁ he₁ e₂ he₂ he).mono
        (Finset.subset_biUnion_of_mem cover ht1) (Finset.subset_biUnion_of_mem cover ht2)
  · -- Exact union equals `L ∪ ((Q \ D) ∪ R) ∪ aux`.
    ext z
    simp only [T, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨e, he, htf⟩, hzt⟩
      have hz_cov : z ∈ (family e).biUnion cover := Finset.mem_biUnion.mpr ⟨t, htf, hzt⟩
      rw [hfam_cover e he] at hz_cov
      split_ifs at hz_cov with hm
      · rcases Finset.mem_union.mp hz_cov with hza | hzp
        · exact Or.inr ⟨e, he, hza⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
          rcases Finset.mem_insert.mp hzp with rfl | hzr
          · exact Or.inl (Or.inl ⟨i, rfl⟩)
          · rw [Finset.mem_singleton] at hzr
            exact Or.inl (Or.inr ⟨φ i, Finset.mem_union.mp (hφ_mem i), hzr.symm⟩)
      · exact Or.inr ⟨e, he, hz_cov⟩
    · rintro ((⟨i, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨e, he, hza⟩)
      · have heM : (i, φ i) ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have heE : (i, φ i) ∈ edges := hM_sub heM
        have hz_in : embedL i ∈ (family (i, φ i)).biUnion cover := by
          rw [hfam_cover _ heE, ite_eq_left heM]; simp
        obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz_in
        exact ⟨t, ⟨(i, φ i), heE, ht⟩, hzt⟩
      · obtain ⟨i, rfl⟩ := hφ_surj x (Finset.mem_union.mpr hx)
        have heM : (i, φ i) ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have heE : (i, φ i) ∈ edges := hM_sub heM
        have hz_in : embedR (φ i) ∈ (family (i, φ i)).biUnion cover := by
          rw [hfam_cover _ heE, ite_eq_left heM]; simp
        obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz_in
        exact ⟨t, ⟨(i, φ i), heE, ht⟩, hzt⟩
      · have hz_in : z ∈ (family e).biUnion cover := by
          rw [hfam_cover e he]; split_ifs
          · exact Finset.mem_union_left _ hza
          · exact hza
        obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz_in
        exact ⟨t, ⟨e, he, ht⟩, hzt⟩

end MontgomeryAbsorber

end DATG.Core.AbsorbingNibble
