/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.RepairSampling
import DATG.Core.TotalUnimodularity
import DATG.Core.RegularityStability
import DATG.Core.LinearTripleNibble
import DATG.Core.HypergraphNeighborhoodPacking
import DATG.Core.Coverage
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.FractionalAndTournamentGap
import DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.PotentialRoundingFortyTwo — Oriented Tuza Potential Rounding (`25τ ≤ 42τ*`), Cap-3 `23τ ≤ 45ν` & `H₁₀` Non-Orientability

Lean 4.35 certification of Carbon #6 Objective 1 (Theorems 1.1, 1.2, 1.3, 1.4):

1. **Theorem 1.1 (`Section 1` — Affine Signed-Potential Rounding `4τ ≤ 7τ*`):**
   - Finite-alphabet `Fin N` uniform vertex-potential averaging with exact algebraic pair-difference
     counting (`card_finDiffLe`), continuous quadratic upper bound `pAff`, and closed-form simplex
     maximization (`pAff_triple_le_seven_fourths`), proving
     `oriented_sel_tau_le_seven_fourths_tauStar`: `4 * (tauSel D F : ℝ) ≤ 7 * tauStarSel D F`.
2. **Theorem 1.2 (`Section 2` — Pure Finite-Alphabet Hybrid Rounding `25τ ≤ 42τ*` & Global Corollaries):**
   - Exact finite-alphabet certificate `CERT_240_120` (`K = 240`, `M = 120` buckets, `b_peel = 72`,
     weight `61363 / 100000` on `FinAff_240` plus 44 two-bit cut schemes on
     `DATG.Core.RepairSampling.prodExpect`), with all `1,957` continuous-simplex-intersecting
     bucket triples certified by pure-kernel `decide +kernel`.
   - `oriented_sel_tau_le_twoTwentySix_135_tauStar` (`135τ ≤ 226τ*`),
     `oriented_sel_tau_le_fourNineteen_250_tauStar` (`250τ ≤ 419τ*`), and
     `oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar` (`25τ ≤ 42τ*`, breaking CGKK 2019's `9/5`).
   - Immediate global corollaries:
     * `capped_dual_exceptional_decomp_fortyThree_twentyFifths`: upgraded Eq. `(4)`
       (`25 * tauSel D (F \ E) ≤ 43 * nuSel D F`, closing `8 * nuSel D E ≤ nuSel D F` at
       `100 * tauSel D F ≤ 197 * nuSel D F`) and upgraded Eq. `(4a)`
       (`(22 / 25) * X ≤ Y - L_P → (ν - s) + 20 * σ(E) ≤ 20 * σ(F)`).
     * `dense_full_oriented_tuza_fortyThree_twentyFifths`: for every `η > 0`, `∃ N, ∀ |V| ≥ N`,
       `(tauC3 D : ℝ) ≤ (43 / 25 : ℝ) * (nuC3 D : ℝ) + η * (Fintype.card V : ℝ)^2`.
     * `alpha_packing_dense_oriented_tuza_gap`: for every `α > 0`, `∃ ε > 0`, every finite
       oriented graph with `α * |V|^2 ≤ nuC3 D` satisfies `(tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ)`
       across all orders.
     * `oriented_smallFracGap_tuza_below_two`: direct fractional closure for `τ*/ν < 25/21`.
3. **Theorem 1.3 (`Section 3` — Sharpened Cap-Three Bound `23τ ≤ 45ν`):**
   - Instantiates `DATG.Core.HypergraphNeighborhoodPacking.linearTriple_neighborhood_weight_bound`
     with Carbon #6's exact 10-entry rational weight table `W_CAP3_45_23`
     (`packDenom45 = 31923450`) and extended `1_{h ≥ 2}/60` single-arc surplus rebate, combined
     with `CapThreeFortyNineTwentyFifths.capThree_jointMark_cover_upper_bound`, proving:
     * `oriented_multLeThree_sel_tuza_45_23`: `23 * tauSel D F ≤ 45 * nuSel D F`;
     * `oriented_multLeThree_tuza_45_23`: `23 * tauC3 D ≤ 45 * nuC3 D`;
     * `glued_capThree_and_widthThree_tuza_45_23`: arbitrary-multiplicity 1-arc-glued hierarchy
       at `23τ ≤ 45ν` (both unweighted and binary column costs/capacities).
4. **Theorem 1.4 (`Section 4` — Abstract `H₁₀` Non-Orientability Separation):**
   - `abstract_H10_four_thirds_non_orientable`: explicit 10-row, 14-column cap-3 abstract §1
     linear triple system `H₁₀` with `ν = 3`, `τ = 4`, `τ* = ν* = 4` (`τ*/ν = 4/3 > 5/4`),
     kernel-certified non-embeddable into any finite oriented graph across all `2^10` cyclic
     orientations.
-/

namespace DATG.Targets.Tuza.PotentialRoundingFortyTwo

open DATG.Core.RepairSampling
open DATG.Core.TotalUnimodularity
open DATG.Core.LinearTripleNibble
open DATG.Core.HypergraphNeighborhoodPacking
open DATG.Core.HoleRotation
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.MultLeThree
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open DATG.Targets.Tuza.CapThreeCoupledPivot
open DATG.Targets.Tuza.InactiveCenterCompression
open DATG.Targets.Tuza.FractionalAndTournamentGap
open DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths
open scoped BigOperators Classical

/-! ## Section 1: Finite-Alphabet Potential Engine & Theorem 1.1 (`4τ ≤ 7τ*`) -/

section AffineSignedPotentialRounding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-coordinate uniform averaging over `V → Fin K`: for any distinct `u ≠ v` and any
`g : Fin K → Fin K → ℝ`, averaging `g (ξ u) (ξ v)` over all `ξ : V → Fin K` equals the average
of `g a b` over `Fin K × Fin K`. -/
lemma sum_fin_two_coords {K : ℕ} {u v : V} (huv : u ≠ v) (g : Fin K → Fin K → ℝ) :
    ((K : ℝ) ^ 2) * (∑ ξ : V → Fin K, g (ξ u) (ξ v)) =
      (Fintype.card (V → Fin K) : ℝ) * ∑ a : Fin K, ∑ b : Fin K, g a b := by
  let Rest := {w : V // w ≠ u ∧ w ≠ v} → Fin K
  let eqv : (V → Fin K) ≃ Fin K × Fin K × Rest :=
    { toFun := fun ξ => (ξ u, ξ v, fun w => ξ w.1)
      invFun := fun ⟨a, b, r⟩ w =>
        if hu : w = u then a else if hv : w = v then b else r ⟨w, hu, hv⟩
      left_inv := fun ξ => by
        funext w; dsimp only
        split_ifs with hu hv
        · exact hu ▸ rfl
        · exact hv ▸ rfl
        · rfl
      right_inv := fun ⟨a, b, r⟩ => by
        simp only [dite_true, Prod.mk.injEq, true_and]
        refine ⟨by simp [huv.symm], ?_⟩
        funext w; simp [w.2.1, w.2.2] }
  have hsum : ∑ ξ : V → Fin K, g (ξ u) (ξ v) =
      (Fintype.card Rest : ℝ) * ∑ a : Fin K, ∑ b : Fin K, g a b := by
    calc ∑ ξ : V → Fin K, g (ξ u) (ξ v)
        = ∑ p : Fin K × Fin K × Rest, g p.1 p.2.1 :=
          Fintype.sum_equiv eqv _ _ fun _ => rfl
      _ = ∑ a : Fin K, ∑ b : Fin K, ∑ _r : Rest, g a b := by
          rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _]
      _ = ∑ a : Fin K, ∑ b : Fin K, (Fintype.card Rest : ℝ) * g a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card Rest : ℝ) * ∑ a : Fin K, ∑ b : Fin K, g a b := by
          simp_rw [← Finset.mul_sum]
  have hcard : (Fintype.card (V → Fin K) : ℝ) = ((K : ℝ) ^ 2) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card (V → Fin K) = K * (K * Fintype.card Rest) := by
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast; ring
  rw [hsum, hcard]; ring

/-- Subset of `Fin K × Fin K` satisfying `K + b ≤ k + a` (i.e., `K + (b - a) ≤ k`). -/
def finDiffLe (K k : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p => K + p.2.1 ≤ k + p.1.1

/-- Exact cardinality of `finDiffLe K k` when `k ≤ K`: `2 * |finDiffLe K k| = k * (k + 1)`. -/
lemma two_mul_card_finDiffLe_of_le (K : ℕ) :
    ∀ k : ℕ, k ≤ K → 2 * (finDiffLe K k).card = k * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hemp : finDiffLe K 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have ha := p.1.2
      omega
    rw [hemp]; simp
  | succ k ih =>
    intro hk
    let diffSet : Finset (Fin K × Fin K) :=
      Finset.univ.filter fun p => K + p.2.1 = k + 1 + p.1.1
    have hdisj : Disjoint (finDiffLe K k) diffSet := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hunion : finDiffLe K (k + 1) = finDiffLe K k ∪ diffSet := by
      ext p; simp only [finDiffLe, diffSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    have hdiff_card : diffSet.card = k + 1 := by
      rw [← Finset.card_range (k + 1)]
      refine Finset.card_bij (fun p _ => p.2.1)
        (fun p hp => by
          have h := (Finset.mem_filter.mp hp).2
          have ha := p.1.2
          exact Finset.mem_range.mpr (by omega))
        (fun p₁ h1 p₂ h2 heq => by
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq))
        (fun b hb => by
          have hblt := Finset.mem_range.mp hb
          refine ⟨(⟨K - (k + 1) + b, by omega⟩, ⟨b, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiff_card]
    have hih := ih (by omega)
    nlinarith

/-- Exact complementary cardinality of `finDiffLe K k` when `K ≤ k < 2 * K`:
`2 * |finDiffLe K k| + (2 * K - 1 - k) * (2 * K - k) = 2 * K * K`. -/
lemma two_mul_card_finDiffLe_of_ge {K k : ℕ} (hk1 : K ≤ k) (hk2 : k < 2 * K) :
    2 * (finDiffLe K k).card + (2 * K - 1 - k) * (2 * K - k) = 2 * K * K := by
  let m : ℕ := 2 * K - 1 - k
  have hm_le : m ≤ K := by omega
  have hcomp_card : (Finset.univ \ finDiffLe K k).card = (finDiffLe K m).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        have hnot := (Finset.mem_sdiff.mp hp).2
        simp only [finDiffLe, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
        omega)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => by
        have h := (Finset.mem_filter.mp hq).2
        refine ⟨(q.2, q.1), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [finDiffLe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
  have hsum : (finDiffLe K k).card + (Finset.univ \ finDiffLe K k).card = K * K := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have hle : (finDiffLe K k).card ≤ K * K := by
      have h1 := Finset.card_le_univ (finDiffLe K k)
      simpa [Fintype.card_prod, Fintype.card_fin] using h1
    omega
  have hm_eq := two_mul_card_finDiffLe_of_le K m hm_le
  have hm1 : m + 1 = 2 * K - k := by omega
  rw [hm1] at hm_eq
  dsimp only [m] at hm_eq
  rw [hcomp_card] at hsum
  dsimp only [m] at hsum
  have h2K : 2 * K * K = 2 * (K * K) := by ring
  omega

/-- Monotonicity of `(finDiffLe K k).card` in `k`. -/
lemma finDiffLe_card_mono {K k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (finDiffLe K k₁).card ≤ (finDiffLe K k₂).card :=
  Finset.card_le_card fun p hp => by
    simp only [finDiffLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega

/-- Generic heavy-arc peeling reduction: if an optimal fractional cover/packing pair with all
entries `< θ` satisfies `tauSel ≤ α * tauStarSel` where `1 ≤ α * θ`, then the bound holds for
every selected directed-triangle family `F`. -/
private lemma peel_heavy_arc_induction {D : Digraph V} {α θ : ℝ} (hθ : 0 < θ) (hαθ : 1 ≤ α * θ)
    (hlight : ∀ (F : Finset (DirTri D)) (x : Arc D → ℝ) (y : {t : DirTri D // t ∈ F} → ℝ),
      IsFracCover (selectedMatrix D F) (fun _ => 1) x →
      IsFracPacking (selectedMatrix D F) (fun _ => 1) y →
      ∑ e : Arc D, x e = tauStarSel D F →
      ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F →
      tauStarSel D F = nuStarSel D F →
      (∀ e : Arc D, x e < θ) →
      (tauSel D F : ℝ) ≤ α * tauStarSel D F) :
    ∀ F : Finset (DirTri D), (tauSel D F : ℝ) ≤ α * tauStarSel D F := by
  intro F
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    obtain ⟨x, y, hx_cov, hy_pak, hx_eq, hy_eq, hdual⟩ := exists_opt_fracCover_and_packing
      (selectedMatrix D F) (fun t e => c3Matrix_zero_one D t.1 e)
      (fun t => c3Matrix_row_nonempty D t.1) (fun _ => 1) (fun _ => 1)
    have hsum_x : ∑ e : Arc D, x e = tauStarSel D F := by simpa [tauStarSel] using hx_eq
    have hsum_y : ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F := by
      simpa [nuStarSel] using hy_eq
    by_cases hbig : ∃ e₀ : Arc D, θ ≤ x e₀
    · obtain ⟨e₀, he₀⟩ := hbig
      let F' := F.filter fun T => ¬ triHasArc D T e₀
      have hF'_lt : F'.card < F.card := by
        by_contra hge
        have hEqF : F' = F :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (not_lt.mp hge)
        let x' : Arc D → ℝ := Function.update x e₀ 0
        have hx'_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x' := by
          refine ⟨fun e => by by_cases h : e = e₀ <;> simp [x', h, hx_cov.1 e], fun t => ?_⟩
          have htF' : t.1 ∈ F' := by rw [hEqF]; exact t.2
          have hno : ¬ triHasArc D t.1 e₀ := (Finset.mem_filter.mp htF').2
          have hsum_eq : ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * x' e =
              ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * x e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h : e = e₀
            · subst h; simp [selectedMatrix, c3Matrix, hno]
            · simp [x', h]
          rw [hsum_eq]; exact hx_cov.2 t
        have hcost : ∑ e : Arc D, (1 : ℝ) * x' e = (∑ e : Arc D, x e) - x e₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
              ← Finset.add_sum_erase _ x (Finset.mem_univ e₀)]
          have hrest : ∑ e ∈ Finset.univ.erase e₀, (1 : ℝ) * x' e =
              ∑ e ∈ Finset.univ.erase e₀, x e :=
            Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
          rw [hrest]; simp [x']
        have hbdd : BddBelow {v : ℝ | ∃ u : Arc D → ℝ,
            IsFracCover (selectedMatrix D F) (fun _ => 1) u ∧
              ∑ e : Arc D, ((1 : ℕ) : ℝ) * u e = v} :=
          ⟨0, by
            rintro _ ⟨u, hu, rfl⟩
            exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
        have hle : tauStarSel D F ≤ ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e :=
          csInf_le hbdd ⟨x', hx'_cov, rfl⟩
        simp only [Nat.cast_one] at hle
        linarith
      have htau_step : tauSel D F ≤ 1 + tauSel D F' := by
        obtain ⟨C', hC', hC'c⟩ := exists_min_triCover D F'
        have hcov : IsTriCover D F (insert e₀ C') := fun T hTF => by
          by_cases hTe : triHasArc D T e₀
          · exact ⟨e₀, Finset.mem_insert_self _ _, hTe⟩
          · obtain ⟨e, heC, heT⟩ := hC' T (Finset.mem_filter.mpr ⟨hTF, hTe⟩)
            exact ⟨e, Finset.mem_insert_of_mem heC, heT⟩
        calc tauSel D F ≤ (insert e₀ C').card := tauSel_le_card hcov
          _ ≤ C'.card + 1 := Finset.card_insert_le _ _
          _ = 1 + tauSel D F' := by rw [hC'c]; omega
      let x' : Arc D → ℝ := Function.update x e₀ 0
      have hx'_cov : IsFracCover (selectedMatrix D F') (fun _ => 1) x' := by
        refine ⟨fun e => by by_cases h : e = e₀ <;> simp [x', h, hx_cov.1 e], fun t => ?_⟩
        obtain ⟨htF, hno⟩ := Finset.mem_filter.mp t.2
        have hsum_eq : ∑ e : Arc D, (selectedMatrix D F' t e : ℝ) * x' e =
            ∑ e : Arc D, (selectedMatrix D F ⟨t.1, htF⟩ e : ℝ) * x e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : e = e₀
          · subst h; simp [selectedMatrix, c3Matrix, hno]
          · simp [selectedMatrix, x', h]
        rw [hsum_eq]; exact hx_cov.2 ⟨t.1, htF⟩
      have hcost : ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e = tauStarSel D F - x e₀ := by
        rw [← hsum_x, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
            ← Finset.add_sum_erase _ x (Finset.mem_univ e₀)]
        have hrest : ∑ e ∈ Finset.univ.erase e₀, ((1 : ℕ) : ℝ) * x' e =
            ∑ e ∈ Finset.univ.erase e₀, x e :=
          Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
        rw [hrest]; simp [x']
      have hbdd' : BddBelow {v : ℝ | ∃ u : Arc D → ℝ,
          IsFracCover (selectedMatrix D F') (fun _ => 1) u ∧
            ∑ e : Arc D, ((1 : ℕ) : ℝ) * u e = v} :=
        ⟨0, by
          rintro _ ⟨u, hu, rfl⟩
          exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
      have htauStar' : tauStarSel D F' ≤ tauStarSel D F - θ := by
        have h1 : tauStarSel D F' ≤ ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e :=
          csInf_le hbdd' ⟨x', hx'_cov, rfl⟩
        linarith
      have hIH := ih F'.card (by omega) F' rfl
      have htauR : (tauSel D F : ℝ) ≤ 1 + (tauSel D F' : ℝ) := by exact_mod_cast htau_step
      have hα_pos : 0 < α := by nlinarith
      nlinarith
    · push Not at hbig
      exact hlight F x y hx_cov hy_pak hsum_x hsum_y hdual hbig

/-- Complementary-slackness aggregation: if `p 0 = 0`, `∑ e, p (x e)` upper-bounds `tauSel D F`,
and `p a + p b + p c ≤ C` on the `< θ` tight simplex, then `tauSel D F ≤ C * tauStarSel D F`. -/
private lemma tauSel_le_of_complementary_slackness {D : Digraph V} {F : Finset (DirTri D)}
    {x : Arc D → ℝ} {y : {t : DirTri D // t ∈ F} → ℝ}
    (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (hy_pak : IsFracPacking (selectedMatrix D F) (fun _ => 1) y)
    (hsum_x : ∑ e : Arc D, x e = tauStarSel D F)
    (hsum_y : ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F)
    (hdual : tauStarSel D F = nuStarSel D F)
    {θ C : ℝ} (hbig : ∀ e : Arc D, x e < θ)
    (p : ℝ → ℝ) (hp0 : p 0 = 0)
    (havg : (tauSel D F : ℝ) ≤ ∑ e : Arc D, p (x e))
    (hsimplex : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a < θ → b < θ → c < θ →
      a + b + c = 1 → p a + p b + p c ≤ C) :
    (tauSel D F : ℝ) ≤ C * tauStarSel D F := by
  have heq_opt : ∑ e : Arc D, ((1 : ℕ) : ℝ) * x e =
      ∑ t : {t : DirTri D // t ∈ F}, ((1 : ℕ) : ℝ) * y t := by
    simp only [Nat.cast_one, one_mul]; linarith
  have ⟨hcs_row, hcs_col⟩ := frac_complementary_slackness hx_cov hy_pak heq_opt
  have hcol_rew : ∀ e : Arc D, p (x e) =
      p (x e) * ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t := by
    intro e
    by_cases hpos : 0 < x e
    · have h1 := hcs_col e hpos
      simp only [Nat.cast_one] at h1
      rw [h1, mul_one]
    · have hx0 : x e = 0 := le_antisymm (not_lt.mp hpos) (hx_cov.1 e)
      rw [hx0, hp0, zero_mul]
  have hsum_le : ∑ e : Arc D, p (x e) ≤ C * nuStarSel D F := by
    calc ∑ e : Arc D, p (x e)
        = ∑ e : Arc D, p (x e) *
            ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t :=
          Finset.sum_congr rfl fun e _ => hcol_rew e
      _ = ∑ t : {t : DirTri D // t ∈ F}, y t *
            (∑ e : Arc D, (selectedMatrix D F t e : ℝ) * p (x e)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ t : {t : DirTri D // t ∈ F}, y t * C := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases hyt : 0 < y t
          · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hyt)
            let e1 : Arc D := ⟨(t.1.1.1, t.1.1.2.1), t.1.2.1⟩
            let e2 : Arc D := ⟨(t.1.1.2.1, t.1.1.2.2), t.1.2.2.1⟩
            let e3 : Arc D := ⟨(t.1.1.2.2, t.1.1.1), t.1.2.2.2.1⟩
            have h12 : e1 ≠ e2 :=
              fun h => (dirTri_verts_ne t.1).1 (congrArg (fun a : Arc D => a.1.1) h)
            have h23 : e2 ≠ e3 :=
              fun h => (dirTri_verts_ne t.1).2.1 (congrArg (fun a : Arc D => a.1.1) h)
            have h31 : e3 ≠ e1 :=
              fun h => (dirTri_verts_ne t.1).2.2 (congrArg (fun a : Arc D => a.1.1) h)
            have htri : triArcs D t.1 = {e1, e2, e3} := by
              ext e; simp [mem_triArcs, triHasArc, e1, e2, e3, Subtype.ext_iff]
            have hsum_f : ∀ g : Arc D → ℝ,
                ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * g e = g e1 + g e2 + g e3 := by
              intro g
              have hfilt : (Finset.univ.filter fun e : Arc D => triHasArc D t.1 e) =
                  triArcs D t.1 := by ext e; simp [mem_triArcs]
              have h1 : ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * g e =
                  ∑ e ∈ triArcs D t.1, g e := by
                rw [← hfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun e _ => ?_
                simp only [selectedMatrix, c3Matrix]; split_ifs <;> simp
              rw [h1, htri, Finset.sum_insert (by simp [h12, h31.symm]),
                  Finset.sum_insert (by simp [h23]), Finset.sum_singleton]; ring
            have hxsum : x e1 + x e2 + x e3 = 1 := by
              have := hcs_row t hyt
              rw [hsum_f x] at this; simpa using this
            rw [hsum_f (fun e => p (x e))]
            exact hsimplex (x e1) (x e2) (x e3) (hx_cov.1 e1) (hx_cov.1 e2) (hx_cov.1 e3)
              (hbig e1) (hbig e2) (hbig e3) hxsum
          · have hy0 : y t = 0 := le_antisymm (not_lt.mp hyt) (hy_pak.1 t)
            simp [hy0]
      _ = C * nuStarSel D F := by rw [← Finset.sum_mul, hsum_y, mul_comm]
  rw [hdual]
  exact havg.trans hsum_le

/-- Discrete finite-alphabet affine signed-potential cover on `Fin K`:
purchases arc `e = (u → v)` iff `(K : ℝ) + (ξ v : ℝ) - (ξ u : ℝ) ≤ 3 * (K : ℝ) * x e`. -/
noncomputable def discAffCover {D : Digraph V} (K : ℕ) (x : Arc D → ℝ)
    (ξ : V → Fin K) : Finset (Arc D) :=
  Finset.univ.filter fun e =>
    (K : ℝ) + ((ξ e.1.2).1 : ℝ) - ((ξ e.1.1).1 : ℝ) ≤ 3 * (K : ℝ) * x e

/-- Coboundary telescoping: for EVERY `K ≥ 1`, every fractional cover `x` of `F`, and EVERY
potential `ξ : V → Fin K`, `discAffCover K x ξ` hits every directed triangle `T ∈ F`. -/
lemma discAffCover_isTriCover {D : Digraph V} {F : Finset (DirTri D)} {K : ℕ}
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (ξ : V → Fin K) :
    IsTriCover D F (discAffCover K x ξ) := by
  intro T hTF
  let e1 : Arc D := ⟨(T.1.1, T.1.2.1), T.2.1⟩
  let e2 : Arc D := ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩
  let e3 : Arc D := ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩
  have h12 : e1 ≠ e2 := fun h => (dirTri_verts_ne T).1 (congrArg (fun a : Arc D => a.1.1) h)
  have h23 : e2 ≠ e3 := fun h => (dirTri_verts_ne T).2.1 (congrArg (fun a : Arc D => a.1.1) h)
  have h31 : e3 ≠ e1 := fun h => (dirTri_verts_ne T).2.2 (congrArg (fun a : Arc D => a.1.1) h)
  have hsum_T : 1 ≤ x e1 + x e2 + x e3 := by
    have hrow := hx_cov.2 ⟨T, hTF⟩
    have htri : triArcs D T = {e1, e2, e3} := by
      ext e; simp [mem_triArcs, triHasArc, e1, e2, e3, Subtype.ext_iff]
    have hfilt : (Finset.univ.filter fun e : Arc D => triHasArc D T e) = triArcs D T := by
      ext e; simp [mem_triArcs]
    have hf : ∑ e : Arc D, (selectedMatrix D F ⟨T, hTF⟩ e : ℝ) * x e =
        ∑ e ∈ triArcs D T, x e := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [selectedMatrix, c3Matrix]; split_ifs <;> simp
    rw [hf, htri, Finset.sum_insert (by simp [h12, h31.symm]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hrow
    simp only [Nat.cast_one] at hrow
    linarith
  by_contra hno
  push Not at hno
  have hn1 : e1 ∉ discAffCover K x ξ := fun h => hno e1 h (Or.inl rfl)
  have hn2 : e2 ∉ discAffCover K x ξ := fun h => hno e2 h (Or.inr (Or.inl rfl))
  have hn3 : e3 ∉ discAffCover K x ξ := fun h => hno e3 h (Or.inr (Or.inr rfl))
  simp only [discAffCover, Finset.mem_filter, Finset.mem_univ, true_and, not_le, e1, e2, e3]
    at hn1 hn2 hn3
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

/-- Exact expected size of `discAffCover K x ξ` over uniform `ξ : V → Fin K`:
`(tauSel D F : ℝ) ≤ ∑ e, |(finDiffLe K ⌊3 K x e⌋)| / K^2`. -/
lemma tauSel_le_sum_finDiffLe {D : Digraph V} {F : Finset (DirTri D)} {K : ℕ} (hK : 0 < K)
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x) :
    (tauSel D F : ℝ) ≤
      ∑ e : Arc D, ((finDiffLe K (Nat.floor (3 * (K : ℝ) * x e))).card : ℝ) / ((K : ℝ) ^ 2) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Fin K) : ℝ) := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact_mod_cast (Fintype.card_pos (α := V → Fin K))
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  have havg : (Fintype.card (V → Fin K) : ℝ) * (tauSel D F : ℝ) ≤
      ∑ ξ : V → Fin K, ((discAffCover K x ξ).card : ℝ) := by
    calc (Fintype.card (V → Fin K) : ℝ) * (tauSel D F : ℝ)
        = ∑ _ξ : V → Fin K, (tauSel D F : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ ξ : V → Fin K, ((discAffCover K x ξ).card : ℝ) :=
          Finset.sum_le_sum fun ξ _ => by
            exact_mod_cast tauSel_le_card (discAffCover_isTriCover hx_cov ξ)
  have hswap : ∑ ξ : V → Fin K, ((discAffCover K x ξ).card : ℝ) =
      ∑ e : Arc D, ∑ ξ : V → Fin K, if e ∈ discAffCover K x ξ then (1 : ℝ) else 0 := by
    have hrew : ∀ ξ : V → Fin K, ((discAffCover K x ξ).card : ℝ) =
        ∑ e : Arc D, if e ∈ discAffCover K x ξ then (1 : ℝ) else 0 := fun ξ => by simp
    simp_rw [hrew]; exact Finset.sum_comm
  have hper_arc : ∀ e : Arc D,
      ((K : ℝ) ^ 2) * (∑ ξ : V → Fin K, if e ∈ discAffCover K x ξ then (1 : ℝ) else 0) =
        (Fintype.card (V → Fin K) : ℝ) *
          ((finDiffLe K (Nat.floor (3 * (K : ℝ) * x e))).card : ℝ) := by
    intro e
    have huv : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
    have h1 := sum_fin_two_coords (K := K) huv
      (fun a b => if (K : ℝ) + (b.1 : ℝ) - (a.1 : ℝ) ≤ 3 * (K : ℝ) * x e then (1 : ℝ) else 0)
    have hiff : ∀ a b : Fin K,
        ((K : ℝ) + (b.1 : ℝ) - (a.1 : ℝ) ≤ 3 * (K : ℝ) * x e) ↔
          K + b.1 ≤ Nat.floor (3 * (K : ℝ) * x e) + a.1 := by
      intro a b
      have hnn : 0 ≤ 3 * (K : ℝ) * x e := mul_nonneg (by positivity) (hx_cov.1 e)
      have ha_lt : a.1 < K := a.2
      have hcast : ((K + b.1 - a.1 : ℕ) : ℝ) = (K : ℝ) + (b.1 : ℝ) - (a.1 : ℝ) := by
        rw [Nat.cast_sub (by omega : a.1 ≤ K + b.1), Nat.cast_add]
      rw [← hcast, ← Nat.le_floor_iff hnn]
      omega
    have hcard_eq : (∑ a : Fin K, ∑ b : Fin K,
        if (K : ℝ) + (b.1 : ℝ) - (a.1 : ℝ) ≤ 3 * (K : ℝ) * x e then (1 : ℝ) else 0) =
        ((finDiffLe K (Nat.floor (3 * (K : ℝ) * x e))).card : ℝ) := by
      rw [← Fintype.sum_prod_type']
      have hcongr : (∑ p : Fin K × Fin K,
          if (K : ℝ) + (p.2.1 : ℝ) - (p.1.1 : ℝ) ≤ 3 * (K : ℝ) * x e then (1 : ℝ) else 0) =
          ∑ p : Fin K × Fin K,
            if K + p.2.1 ≤ Nat.floor (3 * (K : ℝ) * x e) + p.1.1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun p _ => by simp only [hiff p.1 p.2]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hlhs : (∑ ξ : V → Fin K, if e ∈ discAffCover K x ξ then (1 : ℝ) else 0) =
        ∑ ξ : V → Fin K,
          if (K : ℝ) + ((ξ e.1.2).1 : ℝ) - ((ξ e.1.1).1 : ℝ) ≤ 3 * (K : ℝ) * x e then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun ξ _ => by simp [discAffCover]
    rw [hlhs, h1, hcard_eq]
  have hmul : (Fintype.card (V → Fin K) : ℝ) * ((K : ℝ) ^ 2 * (tauSel D F : ℝ)) ≤
      (Fintype.card (V → Fin K) : ℝ) *
        ∑ e : Arc D, ((finDiffLe K (Nat.floor (3 * (K : ℝ) * x e))).card : ℝ) := by
    have hsum_eq : (K : ℝ) ^ 2 * (∑ ξ : V → Fin K, ((discAffCover K x ξ).card : ℝ)) =
        (Fintype.card (V → Fin K) : ℝ) *
          ∑ e : Arc D, ((finDiffLe K (Nat.floor (3 * (K : ℝ) * x e))).card : ℝ) := by
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => hper_arc e
    have h1 := mul_le_mul_of_nonneg_left havg (le_of_lt hK2_pos)
    linarith
  have hdiv := le_of_mul_le_mul_left hmul hcard_pos
  have hdiv2 := div_le_div_of_nonneg_right hdiv (le_of_lt hK2_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hK2_pos), Finset.sum_div] at hdiv2
  exact hdiv2

/-- Exact continuous purchase probability `p(x)` for affine signed-potential rounding on `[0, 2/3]`. -/
noncomputable def pAff (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 1 / 3 then (9 / 2 : ℝ) * x ^ 2
  else 1 - (1 / 2 : ℝ) * (2 - 3 * x) ^ 2

/-- Upper bound on discrete `Fin K` purchase probability by `pAff x + 1 / (2 * K)` (and `0` at `0`). -/
lemma discAffProb_le_pAff_add {K : ℕ} (hK : 0 < K) {w : ℝ} (hw0 : 0 ≤ w) (hw23 : w < 2 / 3) :
    ((finDiffLe K (Nat.floor (3 * (K : ℝ) * w))).card : ℝ) / ((K : ℝ) ^ 2) ≤
      if w ≤ 0 then 0 else pAff w + 1 / (2 * (K : ℝ)) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  by_cases hwz : w ≤ 0
  · have hweq : w = 0 := le_antisymm hwz hw0
    rw [hweq, ite_eq_left le_rfl]
    have hf0 : Nat.floor (3 * (K : ℝ) * 0) = 0 := by simp
    rw [hf0]
    have hc0 : (finDiffLe K 0).card = 0 := by
      have := two_mul_card_finDiffLe_of_le K 0 (Nat.zero_le K); omega
    simp [hc0]
  · rw [ite_eq_right hwz]
    have hwpos : 0 < w := lt_of_not_ge hwz
    set k : ℕ := Nat.floor (3 * (K : ℝ) * w)
    have hk_leR : (k : ℝ) ≤ 3 * (K : ℝ) * w := Nat.floor_le (by positivity)
    by_cases hw13 : w ≤ 1 / 3
    · have hkK : k ≤ K := by
        refine Nat.floor_le_of_le ?_; nlinarith
      have hcard := two_mul_card_finDiffLe_of_le K k hkK
      have hcardR : 2 * ((finDiffLe K k).card : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast hcard
      have hp : pAff w = (9 / 2 : ℝ) * w ^ 2 := by
        dsimp only [pAff]; rw [ite_eq_right hwz, ite_eq_left hw13]
      rw [hp, div_le_iff₀ hK2]
      have hprod : (k : ℝ) * ((k : ℝ) + 1) ≤ (3 * (K : ℝ) * w) * (3 * (K : ℝ) * w + 1) :=
        mul_le_mul hk_leR (by linarith) (by positivity) (by positivity)
      have hdiv_id : (1 / (2 * (K : ℝ))) * (K : ℝ) ^ 2 = (K : ℝ) / 2 := by
        field_simp [ne_of_gt hKR]
      nlinarith
    · have hwgt : 1 / 3 < w := lt_of_not_ge hw13
      have hK_le_k : K ≤ k := Nat.le_floor (by nlinarith)
      have hk_lt_2K : k < 2 * K := by
        have h1 : 3 * (K : ℝ) * w < ((2 * K : ℕ) : ℝ) := by push_cast; nlinarith
        exact (Nat.floor_lt (by positivity)).mpr h1
      have hcard := two_mul_card_finDiffLe_of_ge hK_le_k hk_lt_2K
      have hcardR : 2 * ((finDiffLe K k).card : ℝ) +
          ((2 * K - 1 - k : ℕ) : ℝ) * ((2 * K - k : ℕ) : ℝ) = 2 * (K : ℝ) ^ 2 := by
        have h1 : 2 * ((finDiffLe K k).card : ℝ) +
            ((2 * K - 1 - k : ℕ) : ℝ) * ((2 * K - k : ℕ) : ℝ) = 2 * (K : ℝ) * (K : ℝ) := by
          exact_mod_cast hcard
        linarith
      set r : ℝ := ((2 * K - k : ℕ) : ℝ)
      have hr_eq : r = 2 * (K : ℝ) - (k : ℝ) := by
        dsimp only [r]; rw [Nat.cast_sub (by omega : k ≤ 2 * K)]; push_cast; ring
      have hr1_eq : ((2 * K - 1 - k : ℕ) : ℝ) = r - 1 := by
        have h1 : (2 * K - 1 - k) + 1 = 2 * K - k := by omega
        have h2 : ((2 * K - 1 - k : ℕ) : ℝ) + 1 = ((2 * K - k : ℕ) : ℝ) := by exact_mod_cast h1
        dsimp only [r]; linarith
      have hr_ge1 : 1 ≤ r := by
        have h1 : 1 ≤ 2 * K - k := by omega
        dsimp only [r]; exact_mod_cast h1
      set u : ℝ := (K : ℝ) * (2 - 3 * w)
      have hu_pos : 0 < u := mul_pos hKR (by linarith)
      have hu_le_r : u ≤ r := by rw [hr_eq]; nlinarith
      have hquad : u * (u - 1) ≤ r * (r - 1) := by
        by_cases hu1 : u ≤ 1
        · have h1 : u * (u - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu_pos) (by linarith)
          have h2 : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
          linarith
        · nlinarith
      have hp : pAff w = 1 - (1 / 2 : ℝ) * (2 - 3 * w) ^ 2 := by
        dsimp only [pAff]; rw [ite_eq_right hwz, ite_eq_right hw13]
      rw [hp, div_le_iff₀ hK2]
      have hdiv_id : (1 / (2 * (K : ℝ))) * (K : ℝ) ^ 2 = (K : ℝ) / 2 := by
        field_simp [ne_of_gt hKR]
      have h23 : 2 - 3 * w ≤ 1 := by linarith
      rw [hr1_eq] at hcardR
      nlinarith

/-- Simplex maximum of `pAff`: for `0 ≤ a, b, c < 4/7` with `a + b + c = 1`,
`pAff a + pAff b + pAff c ≤ 7 / 4`. -/
lemma pAff_triple_le_seven_fourths {a b c : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a < 4 / 7) (hb : b < 4 / 7) (hc : c < 4 / 7)
    (hsum : a + b + c = 1) :
    pAff a + pAff b + pAff c ≤ 7 / 4 := by
  have hord : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x < 4 / 7 → y < 4 / 7 → z < 4 / 7 →
      z ≤ y → y ≤ x → x + y + z = 1 → pAff x + pAff y + pAff z ≤ 7 / 4 := by
    intro x y z hx0 hy0 hz0 hx4 hy4 hz4 hzy hyx hxyz
    have hx_ge : 1 / 3 ≤ x := by linarith
    have hp_le_low : ∀ t, 0 ≤ t → t ≤ 1 / 3 → pAff t = (9 / 2 : ℝ) * t ^ 2 := by
      intro t ht0 ht13
      dsimp only [pAff]
      by_cases h0 : t ≤ 0
      · have hteq : t = 0 := le_antisymm h0 ht0
        rw [hteq]; simp
      · rw [ite_eq_right h0, ite_eq_left ht13]
    have hp_hi : ∀ t, 1 / 3 ≤ t → pAff t = 1 - (1 / 2 : ℝ) * (2 - 3 * t) ^ 2 := by
      intro t ht13
      dsimp only [pAff]
      rw [ite_eq_right (by linarith : ¬ t ≤ 0)]
      by_cases heq : t ≤ 1 / 3
      · have ht : t = 1 / 3 := le_antisymm heq ht13
        rw [ite_eq_left heq, ht]; norm_num
      · rw [ite_eq_right heq]
    by_cases hz13 : 1 / 3 ≤ z
    · have hx_eq : x = 1 / 3 := by linarith
      have hy_eq : y = 1 / 3 := by linarith
      have hz_eq : z = 1 / 3 := by linarith
      rw [hp_hi x hx_ge, hp_hi y (by linarith), hp_hi z hz13, hx_eq, hy_eq, hz_eq]
      norm_num
    · push Not at hz13
      by_cases hy13 : 1 / 3 ≤ y
      · rw [hp_hi x hx_ge, hp_hi y hy13, hp_le_low z hz0 (le_of_lt hz13)]
        have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
        have hfac : 0 ≤ (1 - (x + y)) * (9 * (x + y) - 3) :=
          mul_nonneg (by linarith) (by linarith)
        have hid : (7 / 4 : ℝ) -
            ((1 - (1 / 2 : ℝ) * (2 - 3 * x) ^ 2) + (1 - (1 / 2 : ℝ) * (2 - 3 * y) ^ 2) +
              (9 / 2 : ℝ) * z ^ 2) =
            (9 / 4 : ℝ) * (x - y) ^ 2 + (1 / 4 : ℝ) * ((1 - (x + y)) * (9 * (x + y) - 3)) := by
          have hz_eq : z = 1 - x - y := by linarith
          rw [hz_eq]; ring
        linarith
      · push Not at hy13
        rw [hp_hi x hx_ge, hp_le_low y hy0 (le_of_lt hy13), hp_le_low z hz0 (le_of_lt hz13)]
        have hfac : 0 ≤ (1 / 3 - y) * (1 / 3 - z) :=
          mul_nonneg (by linarith) (by linarith)
        have hid : (7 / 4 : ℝ) -
            ((1 - (1 / 2 : ℝ) * (2 - 3 * x) ^ 2) + (9 / 2 : ℝ) * y ^ 2 + (9 / 2 : ℝ) * z ^ 2) =
            1 / 4 + 9 * ((1 / 3 - y) * (1 / 3 - z)) := by
          have hx_eq : x = 1 - y - z := by linarith
          rw [hx_eq]; ring
        linarith
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · linarith [hord hc0 hb0 ha0 hc hb ha hab hbc (by linarith)]
  · linarith [hord hb0 ha0 hc0 hb ha hc hca hab (by linarith)]
  · linarith [hord hb0 hc0 ha0 hb hc ha hac hcb (by linarith)]
  · linarith [hord hb0 ha0 hc0 hb ha hc hca hab (by linarith)]
  · linarith [hord hc0 ha0 hb0 hc ha hb hba hac (by linarith)]
  · linarith [hord ha0 hc0 hb0 ha hc hb hbc hca (by linarith)]
  · linarith [hord hc0 ha0 hb0 hc ha hb hba hac (by linarith)]
  · linarith [hord ha0 hb0 hc0 ha hb hc hcb hba (by linarith)]

omit [DecidableEq V] in
/-- **Theorem 1.1 (Affine Signed-Potential Rounding `4τ ≤ 7τ*`):**
For EVERY finite digraph `D` and EVERY selected cyclic-triangle family `F`:
`4 * (tauSel D F : ℝ) ≤ 7 * tauStarSel D F`. -/
theorem oriented_sel_tau_le_seven_fourths_tauStar (D : Digraph V) (F : Finset (DirTri D)) :
    4 * (tauSel D F : ℝ) ≤ 7 * tauStarSel D F := by
  classical
  have hmain : (tauSel D F : ℝ) ≤ (7 / 4 : ℝ) * tauStarSel D F := by
    refine peel_heavy_arc_induction (D := D) (α := 7 / 4) (θ := 4 / 7)
      (by norm_num) (by norm_num) ?_ F
    intro F' x y hx_cov hy_pak hsum_x hsum_y hdual hbig
    have hK_bound : ∀ K : ℕ, 0 < K →
        (tauSel D F' : ℝ) ≤ (7 / 4 + 3 / (2 * (K : ℝ))) * tauStarSel D F' := by
      intro K hK
      let pK : ℝ → ℝ := fun w => if w ≤ 0 then 0 else pAff w + 1 / (2 * (K : ℝ))
      have havg : (tauSel D F' : ℝ) ≤ ∑ e : Arc D, pK (x e) := by
        refine (tauSel_le_sum_finDiffLe hK hx_cov).trans (Finset.sum_le_sum fun e _ => ?_)
        exact discAffProb_le_pAff_add hK (hx_cov.1 e) (lt_trans (hbig e) (by norm_num))
      refine tauSel_le_of_complementary_slackness hx_cov hy_pak hsum_x hsum_y hdual hbig
        pK (by simp [pK]) havg ?_
      intro a b c ha0 hb0 hc0 ha4 hb4 hc4 hsum
      have hK_pos : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
      have hle : ∀ t, 0 ≤ t → pK t ≤ pAff t + 1 / (2 * (K : ℝ)) := fun t _ => by
        dsimp only [pK]
        by_cases h0 : t ≤ 0
        · rw [ite_eq_left h0]; simp [pAff, h0]
        · rw [ite_eq_right h0]
      have h3 := pAff_triple_le_seven_fourths ha0 hb0 hc0 ha4 hb4 hc4 hsum
      have h3K : 1 / (2 * (K : ℝ)) + 1 / (2 * (K : ℝ)) + 1 / (2 * (K : ℝ)) = 3 / (2 * (K : ℝ)) := by
        ring
      linarith [hle a ha0, hle b hb0, hle c hc0, h3K]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (tauSel D F' : ℝ) - (7 / 4 : ℝ) * tauStarSel D F'
    have hε_def : ε = (tauSel D F' : ℝ) - (7 / 4 : ℝ) * tauStarSel D F' := rfl
    have hε : 0 < ε := by linarith
    have htau_nn : 0 ≤ tauStarSel D F' := by
      rw [← hsum_x]; exact Finset.sum_nonneg fun e _ => hx_cov.1 e
    let K : ℕ := Nat.ceil (3 * tauStarSel D F' / (2 * ε)) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hK_gt : 3 * tauStarSel D F' / (2 * ε) < (K : ℝ) := by
      have h1 : (Nat.ceil (3 * tauStarSel D F' / (2 * ε)) : ℝ) + 1 = (K : ℝ) := by
        dsimp only [K]; push_cast; ring
      linarith [Nat.le_ceil (3 * tauStarSel D F' / (2 * ε))]
    have hsmall : 3 / (2 * (K : ℝ)) * tauStarSel D F' < ε := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hK_gt
      have h2 : 3 * tauStarSel D F' < ε * (2 * (K : ℝ)) := by linarith
      have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mpr h2
      linarith [show 3 / (2 * (K : ℝ)) * tauStarSel D F' = 3 * tauStarSel D F' / (2 * (K : ℝ)) by ring]
    have hbd := hK_bound K hK_pos
    linarith
  linarith

end AffineSignedPotentialRounding

/-! ## Section 2: Finite-Alphabet Hybrid Rounding (`25τ ≤ 42τ*`) & Global Corollaries -/

section FiniteAlphabetHybridRounding

/-- Common integer denominator `100000 * 19200 = 1920000000` for all 73 exact bucket
probabilities of `CERT_240_120`. -/
def certDenom : ℕ := 1920000000

/-- Exact integer weight of `FinAff_240` inside `CERT_240_120`. -/
def certAffWeight : ℕ := 61363

/-- Exact list of 44 two-bit cut threshold schemes `(a, b, c, w)` in `CERT_240_120` (thresholds
over denominator `M = 120`, integer weights summing to `38637`). -/
def certBit2List : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (60, 58, 1, 289),
    (60, 57, 2, 1264),
    (60, 56, 3, 1227),
    (60, 55, 4, 1043),
    (60, 54, 5, 803),
    (66, 52, 1, 1156),
    (66, 50, 3, 76),
    (66, 46, 7, 1261),
    (66, 45, 8, 1187),
    (66, 44, 9, 1207),
    (66, 43, 10, 1342),
    (66, 42, 11, 1463),
    (66, 41, 12, 1186),
    (66, 40, 13, 1032),
    (66, 17, 36, 202),
    (66, 16, 37, 208),
    (66, 14, 39, 750),
    (68, 49, 2, 36),
    (68, 46, 5, 1162),
    (68, 45, 6, 525),
    (68, 44, 7, 183),
    (68, 43, 8, 836),
    (68, 16, 35, 1190),
    (68, 15, 36, 356),
    (68, 14, 37, 829),
    (68, 13, 38, 640),
    (72, 46, 2, 289),
    (72, 45, 3, 773),
    (72, 44, 4, 1016),
    (72, 42, 6, 1321),
    (72, 29, 19, 31),
    (72, 27, 21, 739),
    (72, 26, 22, 619),
    (72, 23, 25, 1009),
    (72, 20, 28, 1866),
    (72, 19, 29, 1433),
    (72, 18, 30, 1738),
    (72, 17, 31, 1460),
    (72, 16, 32, 1420),
    (72, 15, 33, 1306),
    (72, 14, 34, 887),
    (72, 12, 36, 518),
    (72, 10, 38, 283),
    (72, 9, 39, 476) ]

/-- Exact `FinAff_240` bucket numerator (`hits(j) / 3`, over denominator `19200`) for `j ≤ 72`. -/
def pAffNum (j : ℕ) : ℕ :=
  if j ≤ 40 then j * (6 * j + 1)
  else 19200 - (479 - 6 * j) * (80 - j)

/-- Exact two-bit cut numerator over denominator `19200` at bucket `j`. -/
def bit2Num (a b c j : ℕ) : ℕ :=
  (if a < j then 4800 else 0) + (if b < j then 4800 else 0) + (if c < j then 9600 else 0)

/-- Exact weighted mixture numerator over denominator `certDenom = 1920000000` at bucket `j`. -/
def pMixFormula (j : ℕ) : ℕ :=
  certAffWeight * pAffNum j +
    (certBit2List.map fun t => t.2.2.2 * bit2Num t.1 t.2.1 t.2.2.1 j).sum

/-- Pre-evaluated 73-entry table of `pMixFormula j` (`0 ≤ j ≤ 72`) for rapid kernel verification. -/
def pMixTable (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 429541
  | 2 => 15467438
  | 3 => 32624091
  | 4 => 55192300
  | 5 => 78333665
  | 6 => 101308986
  | 7 => 123878263
  | 8 => 143324696
  | 9 => 169065885
  | 10 => 189994630
  | 11 => 212029331
  | 12 => 234603588
  | 13 => 257741401
  | 14 => 280722770
  | 15 => 303298095
  | 16 => 322750576
  | 17 => 348488213
  | 18 => 369413406
  | 19 => 391439755
  | 20 => 413036060
  | 21 => 437149521
  | 22 => 460136938
  | 23 => 482708711
  | 24 => 504917640
  | 25 => 523019725
  | 26 => 551544566
  | 27 => 574090563
  | 28 => 597948916
  | 29 => 636910025
  | 30 => 672599490
  | 31 => 711804511
  | 32 => 749077088
  | 33 => 786702021
  | 34 => 823968910
  | 35 => 857949755
  | 36 => 895575756
  | 37 => 932843713
  | 38 => 970473626
  | 39 => 1007745495
  | 40 => 1048662520
  | 41 => 1082640819
  | 42 => 1116621962
  | 43 => 1157537149
  | 44 => 1194807180
  | 45 => 1232435255
  | 46 => 1269706174
  | 47 => 1307330337
  | 48 => 1331200544
  | 49 => 1354334395
  | 50 => 1376904690
  | 51 => 1398930629
  | 52 => 1419855412
  | 53 => 1445592639
  | 54 => 1465044710
  | 55 => 1487614825
  | 56 => 1510600584
  | 57 => 1533733187
  | 58 => 1556307034
  | 59 => 1573464525
  | 60 => 1588498460
  | 61 => 1625000839
  | 62 => 1638562062
  | 63 => 1651386929
  | 64 => 1663475440
  | 65 => 1674827595
  | 66 => 1685443394
  | 67 => 1748458837
  | 68 => 1757601924
  | 69 => 1793642255
  | 70 => 1801312630
  | 71 => 1808246649
  | 72 => 1814444312
  | _ => 1920000000

private lemma cert_weights_sum_eq :
    certAffWeight + (certBit2List.map fun t => t.2.2.2).sum = 100000 := by
  decide +kernel

private lemma cert_bit2_valid :
    ∀ t ∈ certBit2List,
      t.1 ≤ 72 ∧ 3 * t.2.2.1 < 120 ∧
        (if t.1 = 72 then t.1 + t.2.1 + t.2.2.1 ≤ 120 else t.1 + t.2.1 + t.2.2.1 < 120) := by
  decide +kernel

private lemma pMixTable_eq_formula :
    ∀ j : Fin 73, pMixTable j.1 = pMixFormula j.1 := by
  decide +kernel

/-- Boolean predicate certifying `135 * (pMixTable j1 + pMixTable j2 + pMixTable j3) ≤ 226 * certDenom`
for a candidate simplex-intersecting triple `(j1, j2, j3)`. -/
def checkSimplexTriple (j1 j2 j3 : ℕ) : Bool :=
  if j2 ≤ j3 ∧ j3 ≤ 72 ∧ 120 ≤ j1 + j2 + j3 ∧ (j1 - 1) + (j2 - 1) + (j3 - 1) < 120 then
    decide (135 * (pMixTable j1 + pMixTable j2 + pMixTable j3) ≤ 226 * certDenom)
  else true

/-- Check the three possible sums `120, 121, 122` for a fixed ordered pair `(j1, j2)`. -/
def checkPair (j1 j2 : ℕ) : Bool :=
  checkSimplexTriple j1 j2 (120 - j1 - j2) &&
  checkSimplexTriple j1 j2 (121 - j1 - j2) &&
  checkSimplexTriple j1 j2 (122 - j1 - j2)

/-- Recursive sweep of `j2` across `[0..m2]` (ignoring `j2 < j1`). -/
def checkJ2Range (j1 : ℕ) : ℕ → Bool
  | 0 => if j1 ≤ 0 then checkPair j1 0 else true
  | m + 1 => (if j1 ≤ m + 1 then checkPair j1 (m + 1) else true) && checkJ2Range j1 m

/-- Recursive sweep of `j1` across `[0..m1]` (covering all `j1 ≤ 40`). -/
def checkJ1Range : ℕ → Bool
  | 0 => checkJ2Range 0 72
  | m + 1 => checkJ2Range (m + 1) 72 && checkJ1Range m

/-- Exact count of continuous-simplex-intersecting bucket triples in `CERT_240_120`. -/
def countSimplexTriples : ℕ :=
  ((List.range 41).map fun j1 =>
    ((List.range 73).map fun j2 =>
      if j1 ≤ j2 then
        ([120, 121, 122].filter fun s =>
          let j3 := s - j1 - j2
          j2 ≤ j3 && j3 ≤ 72 && 120 ≤ j1 + j2 + j3 &&
            (j1 - 1) + (j2 - 1) + (j3 - 1) < 120 && j1 + j2 + j3 == s).length
      else 0).sum).sum

/-- Kernel verification that `CERT_240_120` covers exactly `1,957` simplex-intersecting bucket
triples and satisfies `135 * (P(j1) + P(j2) + P(j3)) ≤ 226` on every single one. -/
theorem cert240_120_kernel_verified :
    countSimplexTriples = 1957 ∧ checkJ1Range 40 = true := by
  constructor <;> decide +kernel

private lemma checkJ2Range_sound {j1 m j2 : ℕ} (h : checkJ2Range j1 m = true)
    (hj1 : j1 ≤ j2) (hj2 : j2 ≤ m) : checkPair j1 j2 = true := by
  induction m with
  | zero =>
    have h0 : j2 = 0 := by omega
    subst h0
    simp only [checkJ2Range, hj1, ↓reduceIte] at h
    exact h
  | succ m ih =>
    simp only [checkJ2Range, Bool.and_eq_true] at h
    by_cases heq : j2 = m + 1
    · subst heq
      simp only [hj1, ↓reduceIte] at h
      exact h.1
    · exact ih h.2 (by omega)

private lemma checkJ1Range_sound {m j1 j2 : ℕ} (h : checkJ1Range m = true)
    (hj1 : j1 ≤ m) (hj12 : j1 ≤ j2) (hj2 : j2 ≤ 72) : checkPair j1 j2 = true := by
  induction m with
  | zero =>
    have h0 : j1 = 0 := by omega
    subst h0
    exact checkJ2Range_sound h hj12 hj2
  | succ m ih =>
    simp only [checkJ1Range, Bool.and_eq_true] at h
    by_cases heq : j1 = m + 1
    · subst heq; exact checkJ2Range_sound h.1 hj12 hj2
    · exact ih h.2 (by omega)

/-- Soundness of the kernel triple sweep on all ordered simplex-intersecting bucket triples. -/
private lemma pMixTable_triple_ordered {j1 j2 j3 : ℕ}
    (h12 : j1 ≤ j2) (h23 : j2 ≤ j3) (h3 : j3 ≤ 72)
    (hsum : 120 ≤ j1 + j2 + j3) (hlow : (j1 - 1) + (j2 - 1) + (j3 - 1) < 120) :
    135 * (pMixTable j1 + pMixTable j2 + pMixTable j3) ≤ 226 * certDenom := by
  have hj1_40 : j1 ≤ 40 := by omega
  have hj2_72 : j2 ≤ 72 := by omega
  have hpair := checkJ1Range_sound cert240_120_kernel_verified.2 hj1_40 h12 hj2_72
  simp only [checkPair, Bool.and_eq_true] at hpair
  have hs_cases : j3 = 120 - j1 - j2 ∨ j3 = 121 - j1 - j2 ∨ j3 = 122 - j1 - j2 := by omega
  have hchk : checkSimplexTriple j1 j2 j3 = true := by
    rcases hs_cases with rfl | rfl | rfl
    · exact hpair.1.1
    · exact hpair.1.2
    · exact hpair.2
  simp only [checkSimplexTriple, h23, h3, hsum, hlow, and_self, ↓reduceIte,
    decide_eq_true_eq] at hchk
  exact hchk

/-- Unordered symmetric version of the kernel bucket-triple bound. -/
private lemma pMixTable_triple_le {j1 j2 j3 : ℕ}
    (h1 : j1 ≤ 72) (h2 : j2 ≤ 72) (h3 : j3 ≤ 72)
    (hsum : 120 ≤ j1 + j2 + j3) (hlow : (j1 - 1) + (j2 - 1) + (j3 - 1) < 120) :
    135 * (pMixTable j1 + pMixTable j2 + pMixTable j3) ≤ 226 * certDenom := by
  rcases le_total j1 j2 with h12 | h21 <;>
    rcases le_total j2 j3 with h23 | h32 <;>
    rcases le_total j1 j3 with h13 | h31
  · exact pMixTable_triple_ordered h12 h23 h3 hsum hlow
  · have := pMixTable_triple_ordered h31 h12 h2 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h13 h32 h2 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h31 h12 h2 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h21 h13 h3 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h23 h31 h1 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h21 h13 h3 (by omega) (by omega); omega
  · have := pMixTable_triple_ordered h32 h21 h1 (by omega) (by omega); omega

/-- Bucket map `bucketOf w ∈ {0..72}` on `[0, 72/120)`: `0` at `w ≤ 0`, `⌈120 w⌉` otherwise. -/
noncomputable def bucketOf (w : ℝ) : ℕ :=
  if w ≤ 0 then 0 else Nat.ceil (120 * w)

private lemma bucketOf_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw72 : w < 3 / 5) :
    bucketOf w ≤ 72 ∧ w ≤ (bucketOf w : ℝ) / 120 ∧
      ((bucketOf w - 1 : ℕ) : ℝ) ≤ 120 * w ∧
      (0 < w → ((bucketOf w - 1 : ℕ) : ℝ) < 120 * w) := by
  by_cases hz : w ≤ 0
  · have hweq : w = 0 := le_antisymm hz hw0
    rw [hweq]; simp [bucketOf]
  · have hpos : 0 < w := lt_of_not_ge hz
    have h120_pos : 0 < 120 * w := by linarith
    have h120_lt : 120 * w < 72 := by linarith
    have hceil_pos : 1 ≤ Nat.ceil (120 * w) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := (Nat.ceil_eq_zero.mp h0)
      linarith)
    have hceil_le : Nat.ceil (120 * w) ≤ 72 := Nat.ceil_le.mpr (by norm_num; linarith)
    have hceil_ge : 120 * w ≤ (Nat.ceil (120 * w) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (120 * w) : ℝ) < 120 * w + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsub : ((Nat.ceil (120 * w) - 1 : ℕ) : ℝ) = (Nat.ceil (120 * w) : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos]; simp
    simp only [bucketOf, hz, ↓reduceIte]
    refine ⟨hceil_le, by linarith, by linarith, fun _ => by linarith⟩

/-- Exact `FinAff_240` hit count at bucket `j ≤ 72`: `|finDiffLe 240 (6 * j)| = 3 * pAffNum j`. -/
private lemma card_finDiffLe_240_eq {j : ℕ} (hj : j ≤ 72) :
    (finDiffLe 240 (6 * j)).card = 3 * pAffNum j := by
  by_cases hj40 : j ≤ 40
  · have h := two_mul_card_finDiffLe_of_le 240 (6 * j) (by omega)
    dsimp only [pAffNum]
    rw [ite_eq_left hj40]
    have hid : 6 * j * (6 * j + 1) = 2 * (3 * (j * (6 * j + 1))) := by ring
    omega
  · have h := two_mul_card_finDiffLe_of_ge (K := 240) (k := 6 * j) (by omega) (by omega)
    dsimp only [pAffNum]
    rw [ite_eq_right hj40]
    have h1 : 2 * 240 - 1 - 6 * j = 479 - 6 * j := by omega
    have h2 : 2 * 240 - 6 * j = 6 * (80 - j) := by omega
    rw [h1, h2] at h
    have hmul : (479 - 6 * j) * (80 - j) ≤ 19200 := by
      have ha : 479 - 6 * j ≤ 233 := by omega
      have hb : 80 - j ≤ 39 := by omega
      nlinarith
    have hid : (479 - 6 * j) * (6 * (80 - j)) = 6 * ((479 - 6 * j) * (80 - j)) := by ring
    rw [hid] at h
    omega

section ProductSpaceBit2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-bit cut arc set on `DATG.Core.RepairSampling` sample `S ⊆ Finset.univ`:
buys `u → v` iff `x > a/120` on `S → Sᶜ`, `x > b/120` on `Sᶜ → S`, or `x > c/120` otherwise. -/
noncomputable def bit2Cover {D : Digraph V} (a b c : ℕ) (x : Arc D → ℝ)
    (S : Finset V) : Finset (Arc D) :=
  Finset.univ.filter fun e =>
    if e.1.1 ∈ S ∧ e.1.2 ∉ S then (a : ℝ) / 120 < x e
    else if e.1.1 ∉ S ∧ e.1.2 ∈ S then (b : ℝ) / 120 < x e
    else (c : ℝ) / 120 < x e

/-- Every valid `BIT2(a, b, c)` scheme covers every triangle of `F` for every `S ⊆ V` when
all arc weights are `< 3 / 5 = 72 / 120`. -/
lemma bit2Cover_isTriCover {D : Digraph V} {F : Finset (DirTri D)}
    {a b c : ℕ} (_ha : a ≤ 72) (hc : 3 * c < 120)
    (habc : if a = 72 then a + b + c ≤ 120 else a + b + c < 120)
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (hlight : ∀ e : Arc D, x e < 3 / 5) (S : Finset V) :
    IsTriCover D F (bit2Cover a b c x S) := by
  intro T hTF
  let e1 : Arc D := ⟨(T.1.1, T.1.2.1), T.2.1⟩
  let e2 : Arc D := ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩
  let e3 : Arc D := ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩
  have h12 : e1 ≠ e2 := fun h => (dirTri_verts_ne T).1 (congrArg (fun q : Arc D => q.1.1) h)
  have h23 : e2 ≠ e3 := fun h => (dirTri_verts_ne T).2.1 (congrArg (fun q : Arc D => q.1.1) h)
  have h31 : e3 ≠ e1 := fun h => (dirTri_verts_ne T).2.2 (congrArg (fun q : Arc D => q.1.1) h)
  have hsum_T : 1 ≤ x e1 + x e2 + x e3 := by
    have hrow := hx_cov.2 ⟨T, hTF⟩
    have htri : triArcs D T = {e1, e2, e3} := by
      ext e; simp [mem_triArcs, triHasArc, e1, e2, e3, Subtype.ext_iff]
    have hfilt : (Finset.univ.filter fun e : Arc D => triHasArc D T e) = triArcs D T := by
      ext e; simp [mem_triArcs]
    have hf : ∑ e : Arc D, (selectedMatrix D F ⟨T, hTF⟩ e : ℝ) * x e =
        ∑ e ∈ triArcs D T, x e := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [selectedMatrix, c3Matrix]; split_ifs <;> simp
    rw [hf, htri, Finset.sum_insert (by simp [h12, h31.symm]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hrow
    simp only [Nat.cast_one] at hrow
    linarith
  have hx1 := hlight e1; have hx2 := hlight e2; have hx3 := hlight e3
  have hcR : 3 * (c : ℝ) < 120 := by exact_mod_cast hc
  have hcross : ∀ xA xB xC : ℝ, xA < 3 / 5 → xA ≤ (a : ℝ) / 120 →
      xB ≤ (b : ℝ) / 120 → xC ≤ (c : ℝ) / 120 → xA + xB + xC < 1 := by
    intro xA xB xC hA72 hAa hBb hCc
    by_cases ha72 : a = 72
    · rw [ite_eq_left ha72] at habc
      have habcR : (a : ℝ) + (b : ℝ) + (c : ℝ) ≤ 120 := by exact_mod_cast habc
      have haR : (a : ℝ) = 72 := by exact_mod_cast ha72
      linarith
    · rw [ite_eq_right ha72] at habc
      have habcR : (a : ℝ) + (b : ℝ) + (c : ℝ) < 120 := by exact_mod_cast habc
      linarith
  by_contra hno
  push Not at hno
  have hn1 : e1 ∉ bit2Cover a b c x S := fun h => hno e1 h (Or.inl rfl)
  have hn2 : e2 ∉ bit2Cover a b c x S := fun h => hno e2 h (Or.inr (Or.inl rfl))
  have hn3 : e3 ∉ bit2Cover a b c x S := fun h => hno e3 h (Or.inr (Or.inr rfl))
  simp only [bit2Cover, Finset.mem_filter, Finset.mem_univ, true_and, e1, e2, e3] at hn1 hn2 hn3
  by_cases h1 : T.1.1 ∈ S <;> by_cases h2 : T.1.2.1 ∈ S <;> by_cases h3 : T.1.2.2 ∈ S
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e2) (x e3) (x e1) hx2 hn2 hn3 hn1]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e1) (x e2) (x e3) hx1 hn1 hn2 hn3]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e1) (x e3) (x e2) hx1 hn1 hn3 hn2]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e3) (x e1) (x e2) hx3 hn3 hn1 hn2]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e2) (x e1) (x e3) hx2 hn2 hn1 hn3]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith [hcross (x e3) (x e2) (x e1) hx3 hn3 hn2 hn1]
  · simp [h1, h2, h3] at hn1 hn2 hn3; linarith

/-- Exact `DATG.Core.RepairSampling.prodExpect` evaluation of a single arc indicator under fair
product sampling `p ≡ 1/2`. -/
lemma prodExpect_bit2_arc {u v : V} (huv : u ≠ v) (pA pB pC : Prop) :
    prodExpect (Finset.univ : Finset V) (fun _ => (1 / 2 : ℝ))
      (fun S => if (if u ∈ S ∧ v ∉ S then pA else if u ∉ S ∧ v ∈ S then pB else pC)
                then (1 : ℝ) else 0) =
      (if pA then (1 / 4 : ℝ) else 0) + (if pB then (1 / 4 : ℝ) else 0) +
        (if pC then (1 / 2 : ℝ) else 0) := by
  let p : V → ℝ := fun _ => (1 / 2 : ℝ)
  let indU (S : Finset V) : ℝ := if u ∈ S then 1 else 0
  let indV (S : Finset V) : ℝ := if v ∈ S then 1 else 0
  have hEU : prodExpect Finset.univ p indU = 1 / 2 :=
    (prodExpect_congr fun S _ => by
      dsimp only [indU]; by_cases h : u ∈ S <;> simp [h]).trans
      (prodExpect_indicator_mem (Finset.mem_univ u) p)
  have hEV : prodExpect Finset.univ p indV = 1 / 2 :=
    (prodExpect_congr fun S _ => by
      dsimp only [indV]; by_cases h : v ∈ S <;> simp [h]).trans
      (prodExpect_indicator_mem (Finset.mem_univ v) p)
  have hEUV : prodExpect Finset.univ p (fun S => indU S * indV S) = 1 / 4 := by
    have hdisj : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.mpr huv
    have hfac := prodExpect_mul_of_depends_disjoint (Y := Finset.univ)
      (Finset.subset_univ {u}) (Finset.subset_univ {v}) hdisj p
      (f := indU) (g := indV)
      (fun S _ => by simp [indU]) (fun S _ => by simp [indV])
    rw [hfac, hEU, hEV]; norm_num
  set cA : ℝ := if pA then 1 else 0
  set cB : ℝ := if pB then 1 else 0
  set cC : ℝ := if pC then 1 else 0
  have hdecomp : ∀ S ⊆ (Finset.univ : Finset V),
      (if (if u ∈ S ∧ v ∉ S then pA else if u ∉ S ∧ v ∈ S then pB else pC)
        then (1 : ℝ) else 0) =
      cC + (cA - cC) * indU S + (cB - cC) * indV S +
        (2 * cC - cA - cB) * (indU S * indV S) := by
    intro S _
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu, hv, indU, indV, cA, cB, cC, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte] <;> ring
  rw [prodExpect_congr hdecomp, prodExpect_add, prodExpect_add, prodExpect_add,
      prodExpect_const, prodExpect_const_mul, prodExpect_const_mul, prodExpect_const_mul,
      hEU, hEV, hEUV]
  dsimp only [cA, cB, cC]
  split_ifs <;> norm_num

/-- `RepairSampling.prodExpect` upper bound on `tauSel D F` for any valid `BIT2(a, b, c)` scheme. -/
lemma tauSel_le_bit2_expect {D : Digraph V} {F : Finset (DirTri D)}
    {a b c : ℕ} (ha : a ≤ 72) (hc : 3 * c < 120)
    (habc : if a = 72 then a + b + c ≤ 120 else a + b + c < 120)
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (hlight : ∀ e : Arc D, x e < 3 / 5) :
    (tauSel D F : ℝ) ≤
      ∑ e : Arc D, ((bit2Num a b c (bucketOf (x e)) : ℝ) / 19200) := by
  let p : V → ℝ := fun _ => (1 / 2 : ℝ)
  have hp : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ p v ∧ p v ≤ 1 := fun _ _ => by
    dsimp only [p]; constructor <;> norm_num
  have h1 : (tauSel D F : ℝ) ≤
      prodExpect Finset.univ p (fun S => ((bit2Cover a b c x S).card : ℝ)) := by
    rw [← prodExpect_const Finset.univ p (tauSel D F : ℝ)]
    refine prodExpect_mono hp fun S _ => ?_
    exact_mod_cast tauSel_le_card (bit2Cover_isTriCover ha hc habc hx_cov hlight S)
  have h2 : prodExpect Finset.univ p (fun S => ((bit2Cover a b c x S).card : ℝ)) =
      ∑ e : Arc D, prodExpect Finset.univ p (fun S => if e ∈ bit2Cover a b c x S then (1 : ℝ) else 0) := by
    have hrew : ∀ S ⊆ (Finset.univ : Finset V),
        ((bit2Cover a b c x S).card : ℝ) =
          ∑ e : Arc D, if e ∈ bit2Cover a b c x S then (1 : ℝ) else 0 := fun S _ => by simp
    rw [prodExpect_congr hrew, prodExpect_sum]
  rw [h2] at h1
  refine h1.trans (Finset.sum_le_sum fun e _ => ?_)
  have huv : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
  have hev := prodExpect_bit2_arc huv
    ((a : ℝ) / 120 < x e) ((b : ℝ) / 120 < x e) ((c : ℝ) / 120 < x e)
  have hmem_eq : prodExpect Finset.univ p (fun S => if e ∈ bit2Cover a b c x S then (1 : ℝ) else 0) =
      (if (a : ℝ) / 120 < x e then (1 / 4 : ℝ) else 0) +
      (if (b : ℝ) / 120 < x e then (1 / 4 : ℝ) else 0) +
      (if (c : ℝ) / 120 < x e then (1 / 2 : ℝ) else 0) := by
    simpa [bit2Cover, p] using hev
  rw [hmem_eq]
  have hbuck := (bucketOf_bounds (hx_cov.1 e) (hlight e)).2.1
  have hstep : ∀ t : ℕ, (if (t : ℝ) / 120 < x e then (1 : ℝ) else 0) ≤
      if t < bucketOf (x e) then (1 : ℝ) else 0 := fun t => by
    by_cases hlt : (t : ℝ) / 120 < x e
    · have htb : t < bucketOf (x e) := by
        have hR : (t : ℝ) < (bucketOf (x e) : ℝ) := by linarith
        exact_mod_cast hR
      simp [hlt, htb]
    · simp only [hlt, ↓reduceIte]; split_ifs <;> norm_num
  have hba := hstep a; have hbb := hstep b; have hbc := hstep c
  dsimp only [bit2Num]
  push_cast
  split_ifs at hba hbb hbc ⊢ <;> linarith

/-- Weighted combination of any valid list of two-bit cut threshold schemes. -/
private lemma bit2_list_weighted_bound {D : Digraph V} {F : Finset (DirTri D)}
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (hlight : ∀ e : Arc D, x e < 3 / 5) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ),
      (∀ t ∈ L, t.1 ≤ 72 ∧ 3 * t.2.2.1 < 120 ∧
        (if t.1 = 72 then t.1 + t.2.1 + t.2.2.1 ≤ 120 else t.1 + t.2.1 + t.2.2.1 < 120)) →
      (((L.map fun t => t.2.2.2).sum : ℕ) : ℝ) * (tauSel D F : ℝ) ≤
        ∑ e : Arc D,
          (((L.map fun t =>
              t.2.2.2 * bit2Num t.1 t.2.1 t.2.2.1 (bucketOf (x e))).sum : ℕ) : ℝ) / 19200 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons t ts ih =>
    intro hvalid
    have ht := hvalid t (List.mem_cons_self ..)
    have hts := ih fun u hu => hvalid u (List.mem_cons_of_mem t hu)
    have hcur := tauSel_le_bit2_expect ht.1 ht.2.1 ht.2.2 hx_cov hlight
    have hmul := mul_le_mul_of_nonneg_left hcur (Nat.cast_nonneg t.2.2.2)
    rw [Finset.mul_sum] at hmul
    have hrhs :
        ∑ e : Arc D,
          (((List.map (fun u => u.2.2.2 * bit2Num u.1 u.2.1 u.2.2.1 (bucketOf (x e)))
            (t :: ts)).sum : ℕ) : ℝ) / 19200 =
        (∑ e : Arc D, (t.2.2.2 : ℝ) * ((bit2Num t.1 t.2.1 t.2.2.1 (bucketOf (x e)) : ℝ) / 19200)) +
        (∑ e : Arc D,
          (((ts.map fun u => u.2.2.2 * bit2Num u.1 u.2.1 u.2.2.1 (bucketOf (x e))).sum : ℕ) : ℝ) /
            19200) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      ring
    rw [hrhs]
    have hlhs :
        ((((t :: ts).map fun u => u.2.2.2).sum : ℕ) : ℝ) * (tauSel D F : ℝ) =
        (t.2.2.2 : ℝ) * (tauSel D F : ℝ) +
          (((ts.map fun u => u.2.2.2).sum : ℕ) : ℝ) * (tauSel D F : ℝ) := by
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring
    rw [hlhs]
    linarith

/-- Finite-alphabet `FinAff_240` bucketed expectation bound. -/
private lemma aff240_bucket_bound {D : Digraph V} {F : Finset (DirTri D)}
    {x : Arc D → ℝ} (hx_cov : IsFracCover (selectedMatrix D F) (fun _ => 1) x)
    (hlight : ∀ e : Arc D, x e < 3 / 5) :
    (tauSel D F : ℝ) ≤ ∑ e : Arc D, ((pAffNum (bucketOf (x e)) : ℝ) / 19200) := by
  refine (tauSel_le_sum_finDiffLe (K := 240) (by omega) hx_cov).trans
    (Finset.sum_le_sum fun e _ => ?_)
  have hbuck := bucketOf_bounds (hx_cov.1 e) (hlight e)
  have hfl_le : Nat.floor (3 * ((240 : ℕ) : ℝ) * x e) ≤ 6 * bucketOf (x e) := by
    refine Nat.floor_le_of_le ?_
    push_cast; linarith [hbuck.2.1]
  have hcard_le : ((finDiffLe 240 (Nat.floor (3 * ((240 : ℕ) : ℝ) * x e))).card : ℝ) ≤
      3 * (pAffNum (bucketOf (x e)) : ℝ) := by
    have hnat : (finDiffLe 240 (Nat.floor (3 * ((240 : ℕ) : ℝ) * x e))).card ≤
        3 * pAffNum (bucketOf (x e)) :=
      (finDiffLe_card_mono hfl_le).trans (le_of_eq (card_finDiffLe_240_eq hbuck.1))
    exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hcard_le (by norm_num : (0 : ℝ) ≤ ((240 : ℕ) : ℝ) ^ 2)
  refine hdiv.trans (le_of_eq ?_)
  norm_num; ring

omit [DecidableEq V] in
/-- **Sharpened Pure Finite-Alphabet Hybrid Rounding (`135τ ≤ 226τ*`):**
For EVERY finite digraph `D` and EVERY selected cyclic-triangle family `F`:
`135 * (tauSel D F : ℝ) ≤ 226 * tauStarSel D F`. -/
theorem oriented_sel_tau_le_twoTwentySix_135_tauStar (D : Digraph V) (F : Finset (DirTri D)) :
    135 * (tauSel D F : ℝ) ≤ 226 * tauStarSel D F := by
  classical
  have hmain : (tauSel D F : ℝ) ≤ (226 / 135 : ℝ) * tauStarSel D F := by
    refine peel_heavy_arc_induction (D := D) (α := 226 / 135) (θ := 3 / 5)
      (by norm_num) (by norm_num) ?_ F
    intro F' x y hx_cov hy_pak hsum_x hsum_y hdual hlight
    have haff := aff240_bucket_bound hx_cov hlight
    have hbit_sum := bit2_list_weighted_bound hx_cov hlight certBit2List cert_bit2_valid
    have hmix_avg : (tauSel D F' : ℝ) ≤
        ∑ e : Arc D, ((pMixTable (bucketOf (x e)) : ℝ) / (certDenom : ℝ)) := by
      have htot : (certAffWeight : ℝ) +
          (((certBit2List.map fun t => t.2.2.2).sum : ℕ) : ℝ) = 100000 := by
        exact_mod_cast cert_weights_sum_eq
      have haff_w := mul_le_mul_of_nonneg_left haff (Nat.cast_nonneg certAffWeight)
      rw [Finset.mul_sum] at haff_w
      have hcomb : (100000 : ℝ) * (tauSel D F' : ℝ) ≤
          ∑ e : Arc D, ((pMixTable (bucketOf (x e)) : ℝ) / 19200) := by
        have hlhs : (100000 : ℝ) * (tauSel D F' : ℝ) =
            (certAffWeight : ℝ) * (tauSel D F' : ℝ) +
              (((certBit2List.map fun t => t.2.2.2).sum : ℕ) : ℝ) * (tauSel D F' : ℝ) := by
          rw [← htot]; ring
        have hsum_eq :
            (∑ e : Arc D, (certAffWeight : ℝ) * ((pAffNum (bucketOf (x e)) : ℝ) / 19200)) +
            (∑ e : Arc D,
              (((certBit2List.map fun t =>
                  t.2.2.2 * bit2Num t.1 t.2.1 t.2.2.1 (bucketOf (x e))).sum : ℕ) : ℝ) / 19200) =
            ∑ e : Arc D, ((pMixTable (bucketOf (x e)) : ℝ) / 19200) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hbuck := (bucketOf_bounds (hx_cov.1 e) (hlight e)).1
          have htab := pMixTable_eq_formula ⟨bucketOf (x e), by omega⟩
          dsimp only [pMixFormula] at htab
          have htabR : (pMixTable (bucketOf (x e)) : ℝ) =
              (certAffWeight : ℝ) * (pAffNum (bucketOf (x e)) : ℝ) +
              (((certBit2List.map fun t =>
                t.2.2.2 * bit2Num t.1 t.2.1 t.2.2.1 (bucketOf (x e))).sum : ℕ) : ℝ) := by
            exact_mod_cast htab
          rw [htabR]; ring
        linarith
      have hdiv := div_le_div_of_nonneg_right hcomb (by norm_num : (0 : ℝ) ≤ 100000)
      rw [mul_div_cancel_left₀ _ (by norm_num : (100000 : ℝ) ≠ 0), Finset.sum_div] at hdiv
      refine hdiv.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      dsimp only [certDenom]; norm_num; ring
    -- 3. Apply complementary slackness + kernel-verified `pMixTable_triple_le`:
    refine tauSel_le_of_complementary_slackness hx_cov hy_pak hsum_x hsum_y hdual hlight
      (fun w => (pMixTable (bucketOf w) : ℝ) / (certDenom : ℝ))
      (by simp [bucketOf, pMixTable]) hmix_avg ?_
    intro a b c ha0 hb0 hc0 ha35 hb35 hc35 hsum
    have hba := bucketOf_bounds ha0 ha35
    have hbb := bucketOf_bounds hb0 hb35
    have hbc := bucketOf_bounds hc0 hc35
    have hsum_j : 120 ≤ bucketOf a + bucketOf b + bucketOf c := by
      have hR : (120 : ℝ) ≤ ((bucketOf a + bucketOf b + bucketOf c : ℕ) : ℝ) := by
        push_cast; linarith [hba.2.1, hbb.2.1, hbc.2.1]
      exact_mod_cast hR
    have hlow_j : (bucketOf a - 1) + (bucketOf b - 1) + (bucketOf c - 1) < 120 := by
      have hstrict : (((bucketOf a - 1) + (bucketOf b - 1) + (bucketOf c - 1) : ℕ) : ℝ) < 120 := by
        push_cast
        by_cases ha_pos : 0 < a
        · linarith [hba.2.2.2 ha_pos, hbb.2.2.1, hbc.2.2.1]
        · by_cases hb_pos : 0 < b
          · linarith [hba.2.2.1, hbb.2.2.2 hb_pos, hbc.2.2.1]
          · have hc_pos : 0 < c := by linarith
            linarith [hba.2.2.1, hbb.2.2.1, hbc.2.2.2 hc_pos]
      exact_mod_cast hstrict
    have hk := pMixTable_triple_le hba.1 hbb.1 hbc.1 hsum_j hlow_j
    have hkR : 135 * ((pMixTable (bucketOf a) : ℝ) + (pMixTable (bucketOf b) : ℝ) +
        (pMixTable (bucketOf c) : ℝ)) ≤ 226 * (certDenom : ℝ) := by exact_mod_cast hk
    have hden_pos : (0 : ℝ) < (certDenom : ℝ) := by norm_num [certDenom]
    have h1 := div_le_div_of_nonneg_right hkR (by positivity : (0 : ℝ) ≤ 135 * (certDenom : ℝ))
    field_simp [ne_of_gt hden_pos] at h1 ⊢
    linarith
  linarith

omit [DecidableEq V] in
/-- **Theorem 1.2 (Sharp Decimal Variant `250τ ≤ 419τ*`):**
For EVERY finite digraph `D` and EVERY selected cyclic-triangle family `F`:
`250 * (tauSel D F : ℝ) ≤ 419 * tauStarSel D F`. -/
theorem oriented_sel_tau_le_fourNineteen_250_tauStar (D : Digraph V) (F : Finset (DirTri D)) :
    250 * (tauSel D F : ℝ) ≤ 419 * tauStarSel D F := by
  have h := oriented_sel_tau_le_twoTwentySix_135_tauStar D F
  have hnn : 0 ≤ tauStarSel D F := by
    have h0 : (0 : ℝ) ≤ (tauSel D F : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

omit [DecidableEq V] in
/-- **Theorem 1.2 (Pure Finite-Alphabet Hybrid Rounding `25τ ≤ 42τ*`, Breaking CGKK 2019's `9/5`):**
For EVERY finite digraph `D` and EVERY selected cyclic-triangle family `F`:
`25 * (tauSel D F : ℝ) ≤ 42 * tauStarSel D F`. -/
theorem oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar (D : Digraph V) (F : Finset (DirTri D)) :
    25 * (tauSel D F : ℝ) ≤ 42 * tauStarSel D F := by
  have h := oriented_sel_tau_le_fourNineteen_250_tauStar D F
  have hnn : 0 ≤ tauStarSel D F := by
    have h0 : (0 : ℝ) ≤ (tauSel D F : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

omit [DecidableEq V] in
/-- **Direct Fractional-Gap Closure (`τ*/ν < 25/21`):**
Any selected family with `tauStarSel D F ≤ (25 / 21 - ε) * nuSel D F` satisfies
`(tauSel D F : ℝ) ≤ (2 - (42 / 25) * ε) * nuSel D F`. -/
theorem oriented_smallFracGap_tuza_below_two (D : Digraph V) (F : Finset (DirTri D))
    {ε : ℝ} (hfrac : tauStarSel D F ≤ (25 / 21 - ε) * (nuSel D F : ℝ)) :
    (tauSel D F : ℝ) ≤ (2 - (42 / 25 : ℝ) * ε) * (nuSel D F : ℝ) := by
  have h := oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar D F
  linarith

/-- **Upgraded Capped-Dual Exceptional Decomposition & Overlap Tests (Carbon #6 Cor. 1.2b):**
Upgrades Astra #128 Eqs. `(4)` & `(4a)` using Theorem 1.2 (`25τ ≤ 42τ*`):
1. `E.card ≤ 2 * 10 ^ 34 * nuSel D F`;
2. `25 * tauSel D (F \ E) ≤ 43 * nuSel D F` and `25 * tauSel D F ≤ 43 * nuSel D F + 50 * nuSel D E`
   (immediately yielding `8 * nuSel D E ≤ nuSel D F → 100 * tauSel D F ≤ 197 * nuSel D F`);
3. Upgraded Eq. `(4a)`: for EVERY maximum packing `P` of `E`,
   - `(22 / 25 : ℝ) * X ≤ Y - L_P → ((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 20 * tuzaDefect D E ≤ 20 * tuzaDefect D F`,
   - `(7 / 8 : ℝ) * X ≤ Y - L_P → ((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 40 * tuzaDefect D E ≤ 40 * tuzaDefect D F`. -/
theorem capped_dual_exceptional_decomp_fortyThree_twentyFifths {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) :
    ∃ (E : Finset (DirTri D)) (x : Arc D → ℝ) (y : {t : DirTri D // t ∈ F} → ℝ),
      E ⊆ F ∧
      (∀ e, 0 ≤ x e) ∧
      (∀ t, 0 ≤ y t ∧ y t ≤ (1 / 10 ^ 32 : ℝ)) ∧
      (∀ e : Arc D, ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t ≤ 1) ∧
      E.card ≤ 2 * 10 ^ 34 * nuSel D F ∧
      25 * tauSel D (F \ E) ≤ 43 * nuSel D F ∧
      25 * tauSel D F ≤ 43 * nuSel D F + 50 * nuSel D E ∧
      (8 * nuSel D E ≤ nuSel D F → 100 * tauSel D F ≤ 197 * nuSel D F) ∧
      (∀ P : Finset (DirTri D), IsTriPacking D E P → P.card = nuSel D E →
        let Y : ℝ := ∑ t : {t : DirTri D // t ∈ F}, y t
        let X : ℝ := ∑ e : Arc D, x e
        let L_P : ℝ := ∑ t ∈ Finset.univ.filter (fun t : {t : DirTri D // t ∈ F} =>
          ∃ Q ∈ P, ¬ Disjoint (triArcs D t.1) (triArcs D Q)), y t
        ((22 / 25 : ℝ) * X ≤ Y - L_P →
          ((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 20 * tuzaDefect D E ≤ 20 * tuzaDefect D F) ∧
        ((7 / 8 : ℝ) * X ≤ Y - L_P →
          ((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 40 * tuzaDefect D E ≤ 40 * tuzaDefect D F)) := by
  let M_cap : ℕ := 10 ^ 32
  have hMcap_pos : (0 : ℝ) < (M_cap : ℝ) := by dsimp only [M_cap]; positivity
  let M_ext : Matrix {t : DirTri D // t ∈ F} (Arc D ⊕ {t : DirTri D // t ∈ F}) ℤ :=
    fun t col => match col with
      | Sum.inl e => selectedMatrix D F t e
      | Sum.inr t' => if t = t' then 1 else 0
  let c_ext : Arc D ⊕ {t : DirTri D // t ∈ F} → ℕ
    | Sum.inl _ => M_cap
    | Sum.inr _ => 1
  have h01 : ∀ t col, M_ext t col = 0 ∨ M_ext t col = 1 := fun t col => by
    cases col with
    | inl e => exact c3Matrix_zero_one D t.1 e
    | inr t' => dsimp only [M_ext]; split_ifs <;> simp
  have hne : ∀ t, ∃ col, M_ext t col = 1 := fun t => ⟨Sum.inr t, by simp [M_ext]⟩
  obtain ⟨xz, Ytilde, hxz_cov, hYt_pak, hxz_eq, hYt_eq, hdual⟩ :=
    exists_opt_fracCover_and_packing M_ext h01 hne c_ext (fun _ => 1)
  let x : Arc D → ℝ := fun e => xz (Sum.inl e)
  let z : {t : DirTri D // t ∈ F} → ℝ := fun t => xz (Sum.inr t)
  let y : {t : DirTri D // t ∈ F} → ℝ := fun t => Ytilde t / (M_cap : ℝ)
  set Y : ℝ := ∑ t : {t : DirTri D // t ∈ F}, y t
  set X : ℝ := ∑ e : Arc D, x e
  have hx_nn : ∀ e, 0 ≤ x e := fun e => hxz_cov.1 (Sum.inl e)
  have hz_nn : ∀ t, 0 ≤ z t := fun t => hxz_cov.1 (Sum.inr t)
  have hy_nn : ∀ t, 0 ≤ y t := fun t => div_nonneg (hYt_pak.1 t) (le_of_lt hMcap_pos)
  have hy_cap : ∀ t, y t ≤ (1 / 10 ^ 32 : ℝ) := fun t => by
    have h1 := hYt_pak.2 (Sum.inr t)
    have hsum : ∑ t' : {t : DirTri D // t ∈ F}, (M_ext t' (Sum.inr t) : ℝ) * Ytilde t' =
        Ytilde t := by
      rw [Finset.sum_eq_single t (fun t' _ hne => by simp [M_ext, hne])
        (fun h => (h (Finset.mem_univ t)).elim)]
      simp [M_ext]
    rw [hsum] at h1
    dsimp only [y, M_cap]
    have h1' : Ytilde t ≤ 1 := by simpa [c_ext] using h1
    have hdiv := div_le_div_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ ((10 ^ 32 : ℕ) : ℝ))
    have hM : ((10 ^ 32 : ℕ) : ℝ) = (10 : ℝ) ^ 32 := by norm_num
    rw [hM] at hdiv ⊢
    exact hdiv
  have hy_load : ∀ e : Arc D,
      ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t ≤ 1 := fun e => by
    have h1 := hYt_pak.2 (Sum.inl e)
    have hsum : ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t =
        (∑ t : {t : DirTri D // t ∈ F}, (M_ext t (Sum.inl e) : ℝ) * Ytilde t) / (M_cap : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ => by dsimp only [y, M_ext]; ring
    rw [hsum, div_le_one hMcap_pos]
    simpa [c_ext] using h1
  have hduality : X + (∑ t : {t : DirTri D // t ∈ F}, z t) / (M_cap : ℝ) = Y := by
    have heq_opt : ∑ col : Arc D ⊕ {t : DirTri D // t ∈ F}, (c_ext col : ℝ) * xz col =
        ∑ t : {t : DirTri D // t ∈ F}, ((1 : ℕ) : ℝ) * Ytilde t := by linarith
    rw [Fintype.sum_sum_type] at heq_opt
    have hL : ∑ e : Arc D, (c_ext (Sum.inl e) : ℝ) * xz (Sum.inl e) = (M_cap : ℝ) * X := by
      dsimp only [c_ext, X]; rw [Finset.mul_sum]
    have hR : ∑ t : {t : DirTri D // t ∈ F}, (c_ext (Sum.inr t) : ℝ) * xz (Sum.inr t) =
        ∑ t : {t : DirTri D // t ∈ F}, z t :=
      Finset.sum_congr rfl fun t _ => by simp [c_ext, z]
    have hY_def : ∑ t : {t : DirTri D // t ∈ F}, ((1 : ℕ) : ℝ) * Ytilde t = (M_cap : ℝ) * Y := by
      dsimp only [Y, y]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Nat.cast_one, one_mul, mul_div_cancel₀ _ (ne_of_gt hMcap_pos)]
    rw [hL, hR, hY_def] at heq_opt
    have hdiv := congrArg (fun v => v / (M_cap : ℝ)) heq_opt
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos),
        mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos)] at hdiv
    exact hdiv
  have hrow_cov : ∀ t : {t : DirTri D // t ∈ F},
      (1 : ℝ) ≤ (∑ e : Arc D, (selectedMatrix D F t e : ℝ) * x e) + z t := fun t => by
    have h1 := hxz_cov.2 t
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ t' : {t : DirTri D // t ∈ F}, (M_ext t (Sum.inr t') : ℝ) * xz (Sum.inr t') =
        z t := by
      rw [Finset.sum_eq_single t (fun t' _ hne => by simp [M_ext, hne.symm])
        (fun h => (h (Finset.mem_univ t)).elim)]
      simp [M_ext, z]
    rw [h2] at h1; simpa [M_ext, x] using h1
  have hcols_3 : ∀ t : {t : DirTri D // t ∈ F}, (triArcs D t.1).card = 3 :=
    fun t => triArcs_card t.1
  have hcols_lin : ∀ t₁ t₂ : {t : DirTri D // t ∈ F}, t₁ ≠ t₂ →
      (triArcs D t₁.1 ∩ triArcs D t₂.1).card ≤ 1 := by
    intro t₁ t₂ hne
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    by_contra hene
    exact hne (Subtype.ext (dirTri_unique_of_two_arcs_general hene
      (mem_triArcs.mp (Finset.mem_inter.mp h1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2).1)
      (mem_triArcs.mp (Finset.mem_inter.mp h1).2) (mem_triArcs.mp (Finset.mem_inter.mp h2).2)))
  have hcolLoad_eq : ∀ (w : {t : DirTri D // t ∈ F} → ℝ) (e : Arc D),
      colLoad (fun t : {t : DirTri D // t ∈ F} => triArcs D t.1) w e =
        ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * w t := by
    intro w e
    unfold colLoad
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mem_triArcs, selectedMatrix, c3Matrix]; split_ifs <;> simp
  obtain ⟨P₀, _, hP₀_disj, hP₀_card⟩ := linearTriple_smallWeight_packing
    (fun t : {t : DirTri D // t ∈ F} => triArcs D t.1) hcols_3 hcols_lin
    y hy_nn (fun e => by rw [hcolLoad_eq]; exact hy_load e) hy_cap
  have hP₀_le_nu : (P₀.card : ℝ) ≤ (nuSel D F : ℝ) := by
    have hpack : IsTriPacking D F (P₀.image Subtype.val) := by
      refine ⟨fun T hT => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT; exact t.2,
        fun T₁ h1 T₂ h2 hne => ?_⟩
      obtain ⟨t₁, ht1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t₂, ht2, rfl⟩ := Finset.mem_image.mp h2
      exact hP₀_disj t₁ ht1 t₂ ht2 fun h => hne (congrArg Subtype.val h)
    have hnat : P₀.card ≤ nuSel D F := by
      rw [← Finset.card_image_of_injective P₀ Subtype.val_injective]
      exact card_le_nuSel hpack
    exact_mod_cast hnat
  have hY_le_nu : Y ≤ (100 / 99 : ℝ) * (nuSel D F : ℝ) := by linarith
  let E : Finset (DirTri D) := F.filter fun T => ∃ hT : T ∈ F, (1 / 100 : ℝ) < z ⟨T, hT⟩
  have hE_sub : E ⊆ F := Finset.filter_subset _ _
  have hE_card : E.card ≤ 2 * 10 ^ 34 * nuSel D F := by
    let Esub : Finset {t : DirTri D // t ∈ F} := Finset.univ.filter fun t => (1 / 100 : ℝ) < z t
    have hEcard_eq : E.card = Esub.card :=
      Finset.card_bij (fun T hT => ⟨T, hE_sub hT⟩)
        (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨_, _, hz⟩ := Finset.mem_filter.mp hT; exact hz⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun t ht => ⟨t.1, Finset.mem_filter.mpr ⟨t.2, t.2, (Finset.mem_filter.mp ht).2⟩, rfl⟩)
    have hE_le_z : (Esub.card : ℝ) / 100 ≤ ∑ t : {t : DirTri D // t ∈ F}, z t := by
      calc (Esub.card : ℝ) / 100
          = ∑ _t ∈ Esub, (1 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ Esub, z t := Finset.sum_le_sum fun t ht => le_of_lt (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t : {t : DirTri D // t ∈ F}, z t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hz_nn t
    have hX_nn : 0 ≤ X := Finset.sum_nonneg fun e _ => hx_nn e
    have hz_le_Y : ∑ t : {t : DirTri D // t ∈ F}, z t ≤ (M_cap : ℝ) * Y := by
      have : (∑ t : {t : DirTri D // t ∈ F}, z t) / (M_cap : ℝ) ≤ Y := by linarith
      have h1 := (div_le_iff₀ hMcap_pos).mp this
      linarith
    have hcast : (E.card : ℝ) ≤ ((2 * 10 ^ 34 * nuSel D F : ℕ) : ℝ) := by
      rw [hEcard_eq]
      have hM_eq : (M_cap : ℝ) = (10 : ℝ) ^ 32 := by dsimp only [M_cap]; norm_num
      push_cast; nlinarith
    exact_mod_cast hcast
  have htauStar_FE : tauStarSel D (F \ E) ≤ (100 / 99 : ℝ) * X := by
    let x' : Arc D → ℝ := fun e => (100 / 99 : ℝ) * x e
    have hx'_cov : IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) x' := by
      refine ⟨fun e => mul_nonneg (by norm_num) (hx_nn e), fun t => ?_⟩
      obtain ⟨htF, htnotE⟩ := Finset.mem_sdiff.mp t.2
      have hzt_le : z ⟨t.1, htF⟩ ≤ 1 / 100 := by
        by_contra hgt; push Not at hgt
        exact htnotE (Finset.mem_filter.mpr ⟨htF, htF, hgt⟩)
      have hrow := hrow_cov ⟨t.1, htF⟩
      have hsum_eq : ∑ e : Arc D, (selectedMatrix D (F \ E) t e : ℝ) * x' e =
          (100 / 99 : ℝ) * ∑ e : Arc D, (selectedMatrix D F ⟨t.1, htF⟩ e : ℝ) * x e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by dsimp only [selectedMatrix, x']; ring
      rw [hsum_eq]; simp only [Nat.cast_one]; linarith
    have hbdd : BddBelow {v : ℝ | ∃ u : Arc D → ℝ,
        IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) u ∧
          ∑ e : Arc D, ((1 : ℕ) : ℝ) * u e = v} :=
      ⟨0, by
        rintro _ ⟨u, hu, rfl⟩
        exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
    have hle := csInf_le hbdd ⟨x', hx'_cov, rfl⟩
    have hcost : ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e = (100 / 99 : ℝ) * X := by
      dsimp only [x', X]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    exact hle.trans (le_of_eq hcost)
  -- Apply Theorem 1.2 (`25τ ≤ 42τ*`): `tauSel (F \ E) ≤ (42/25) * (100/99) * X = (56/33) * X`!
  have htau_FE_X : (tauSel D (F \ E) : ℝ) ≤ (56 / 33 : ℝ) * X := by
    have hround := oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar D (F \ E)
    linarith
  have hX_le_Y : X ≤ Y := by
    have hznn : 0 ≤ (∑ t : {t : DirTri D // t ∈ F}, z t) / (M_cap : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun t _ => hz_nn t) (le_of_lt hMcap_pos)
    linarith
  have htau_FE_nu : 25 * tauSel D (F \ E) ≤ 43 * nuSel D F := by
    have hR : 25 * (tauSel D (F \ E) : ℝ) ≤ 43 * (nuSel D F : ℝ) := by linarith
    exact_mod_cast hR
  have htau_F_split : tauSel D F ≤ tauSel D (F \ E) + tauSel D E := by
    obtain ⟨C₁, hC₁, hc1⟩ := exists_min_triCover D (F \ E)
    obtain ⟨C₂, hC₂, hc2⟩ := exists_min_triCover D E
    have hcov : IsTriCover D F (C₁ ∪ C₂) := fun T hTF => by
      by_cases hTE : T ∈ E
      · obtain ⟨e, he, hT⟩ := hC₂ T hTE; exact ⟨e, Finset.mem_union_right _ he, hT⟩
      · obtain ⟨e, he, hT⟩ := hC₁ T (Finset.mem_sdiff.mpr ⟨hTF, hTE⟩)
        exact ⟨e, Finset.mem_union_left _ he, hT⟩
    calc tauSel D F ≤ (C₁ ∪ C₂).card := tauSel_le_card hcov
      _ ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
      _ = tauSel D (F \ E) + tauSel D E := by rw [hc1, hc2]
  have htauE_le_2nuE : tauSel D E ≤ 2 * nuSel D E := by
    have hdef := local_defect_sum_bound hOr E
    have hnn : (0 : ℚ) ≤ ∑ T ∈ E, defectWeightQ (triLoad D E T) :=
      Finset.sum_nonneg fun T _ => defectWeightQ_nonneg _
    have hZ : (0 : ℤ) ≤ tuzaDefect D E := by exact_mod_cast hnn.trans hdef
    dsimp only [tuzaDefect] at hZ; omega
  have htau_F_bound : 25 * tauSel D F ≤ 43 * nuSel D F + 50 * nuSel D E := by omega
  have hsmall_E : 8 * nuSel D E ≤ nuSel D F → 100 * tauSel D F ≤ 197 * nuSel D F := fun h => by
    omega
  refine ⟨E, x, y, hE_sub, hx_nn, fun t => ⟨hy_nn t, hy_cap t⟩, hy_load,
    hE_card, htau_FE_nu, htau_F_bound, hsmall_E, ?_⟩
  intro P hP hPcard Y' X' L_P
  let ySurv : {t : DirTri D // t ∈ F} → ℝ := fun t =>
    if ∀ Q ∈ P, Disjoint (triArcs D t.1) (triArcs D Q) then y t else 0
  have hyS_nn : ∀ t, 0 ≤ ySurv t := fun t => by
    dsimp only [ySurv]; split_ifs; exact hy_nn t; exact le_rfl
  have hyS_cap : ∀ t, ySurv t ≤ (1 / 10 ^ 32 : ℝ) := fun t => by
    dsimp only [ySurv]; split_ifs; exact hy_cap t; positivity
  have hyS_load : ∀ e : Arc D,
      colLoad (fun t : {t : DirTri D // t ∈ F} => triArcs D t.1) ySurv e ≤ 1 := fun e => by
    rw [hcolLoad_eq]
    refine (Finset.sum_le_sum fun t _ => ?_).trans (hy_load e)
    have hMnn : (0 : ℝ) ≤ (selectedMatrix D F t e : ℝ) := by
      rcases c3Matrix_zero_one D t.1 e with h | h <;> simp [selectedMatrix, h]
    refine mul_le_mul_of_nonneg_left ?_ hMnn
    dsimp only [ySurv]; split_ifs; exact le_rfl; exact hy_nn t
  have hyS_sum : ∑ t : {t : DirTri D // t ∈ F}, ySurv t = Y' - L_P := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset {t : DirTri D // t ∈ F})
      (fun t => ∃ Q ∈ P, ¬ Disjoint (triArcs D t.1) (triArcs D Q)) y
    have hnot : ∑ t ∈ Finset.univ.filter (fun t : {t : DirTri D // t ∈ F} =>
        ¬ ∃ Q ∈ P, ¬ Disjoint (triArcs D t.1) (triArcs D Q)), y t =
        ∑ t : {t : DirTri D // t ∈ F}, ySurv t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [ySurv]; push Not; rfl
    rw [hnot] at hsp
    dsimp only [Y', L_P]; linarith
  obtain ⟨Ps, hPs_pos, hPs_disj, hPs_card⟩ := linearTriple_smallWeight_packing
    (fun t : {t : DirTri D // t ∈ F} => triArcs D t.1) hcols_3 hcols_lin
    ySurv hyS_nn hyS_load hyS_cap
  rw [hyS_sum] at hPs_card
  let PsF : Finset (DirTri D) := Ps.image Subtype.val
  have hPsF_disj_P : ∀ T ∈ PsF, ∀ Q ∈ P, Disjoint (triArcs D T) (triArcs D Q) := by
    intro T hT Q hQ
    obtain ⟨t, htPs, rfl⟩ := Finset.mem_image.mp hT
    have hpos := hPs_pos t htPs
    dsimp only [ySurv] at hpos
    by_contra hnd
    have h0 : (if ∀ Q ∈ P, Disjoint (triArcs D t.1) (triArcs D Q) then y t else 0) = 0 :=
      ite_eq_right fun hall => hnd (hall Q hQ)
    linarith
  have hdisj_sets : Disjoint P PsF := by
    rw [Finset.disjoint_left]
    intro Q hQP hQPs
    obtain ⟨e, he⟩ := triArcs_nonempty Q
    exact Finset.disjoint_left.mp (hPsF_disj_P Q hQPs Q hQP) he he
  have hUnion_pack : IsTriPacking D F (P ∪ PsF) := by
    refine ⟨Finset.union_subset (hP.1.trans hE_sub)
      (fun T hT => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT; exact t.2),
      fun T₁ h1 T₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1P | h1S <;>
      rcases Finset.mem_union.mp h2 with h2P | h2S
    · exact hP.2 T₁ h1P T₂ h2P hne
    · exact (hPsF_disj_P T₂ h2S T₁ h1P).symm
    · exact hPsF_disj_P T₁ h1S T₂ h2P
    · obtain ⟨t₁, ht1, rfl⟩ := Finset.mem_image.mp h1S
      obtain ⟨t₂, ht2, rfl⟩ := Finset.mem_image.mp h2S
      exact hPs_disj t₁ ht1 t₂ ht2 fun h => hne (congrArg Subtype.val h)
  have hnu_ext : (nuSel D E : ℝ) + (Ps.card : ℝ) ≤ (nuSel D F : ℝ) := by
    have hnat : nuSel D E + Ps.card ≤ nuSel D F := by
      rw [← hPcard, ← Finset.card_image_of_injective Ps Subtype.val_injective,
          ← Finset.card_union_of_disjoint hdisj_sets]
      exact card_le_nuSel hUnion_pack
    exact_mod_cast hnat
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun e _ => hx_nn e
  have htauF_R : (tauSel D F : ℝ) ≤ (tauSel D (F \ E) : ℝ) + (tauSel D E : ℝ) := by
    exact_mod_cast htau_F_split
  constructor
  · intro hoverlap
    have h1 : (99 / 100 : ℝ) * ((22 / 25 : ℝ) * X) ≤ (nuSel D F : ℝ) - (nuSel D E : ℝ) := by
      have : X' = X := rfl; linarith
    have htauFE_39 : 20 * (tauSel D (F \ E) : ℝ) ≤ 39 * ((nuSel D F : ℝ) - (nuSel D E : ℝ)) := by
      linarith
    have hfinal_R : (((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 20 * tuzaDefect D E : ℝ) ≤
        (20 * tuzaDefect D F : ℝ) := by
      dsimp only [tuzaDefect]; push_cast; linarith
    exact_mod_cast hfinal_R
  · intro hoverlap
    have h1 : (99 / 100 : ℝ) * ((7 / 8 : ℝ) * X) ≤ (nuSel D F : ℝ) - (nuSel D E : ℝ) := by
      have : X' = X := rfl; linarith
    have htauFE_79 : 40 * (tauSel D (F \ E) : ℝ) ≤ 79 * ((nuSel D F : ℝ) - (nuSel D E : ℝ)) := by
      linarith
    have hfinal_R : (((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 40 * tuzaDefect D E : ℝ) ≤
        (40 * tuzaDefect D F : ℝ) := by
      dsimp only [tuzaDefect]; push_cast; linarith
    exact_mod_cast hfinal_R

end ProductSpaceBit2

/-- **Asymptotic Full Oriented `C₃`-Tuza Below `9/5` (`τ ≤ (43/25)ν + η n²`, Carbon #6 Cor. 1.2a):**
For every `η > 0`, there exists `N` such that EVERY finite oriented graph `D` on `|V| ≥ N`
vertices satisfies `(tauC3 D : ℝ) ≤ (43 / 25 : ℝ) * (nuC3 D : ℝ) + η * (Fintype.card V : ℝ) ^ 2`. -/
theorem dense_full_oriented_tuza_fortyThree_twentyFifths {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Digraph V),
      D.IsOriented → N ≤ Fintype.card V →
      (tauC3 D : ℝ) ≤ (43 / 25 : ℝ) * (nuC3 D : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hrem⟩ :=
    DATG.Core.RegularityStability.directed_cycle_removal_lemma (q := 3) (by omega) hη
  refine ⟨Nat.ceil (12 * (10 : ℝ) ^ 34 / ε₀) + 1, ?_⟩
  intro V _ _ D hOr hN
  obtain ⟨E, _, _, _, _, _, _, hE_card, htau_FE, _, _, _⟩ :=
    capped_dual_exceptional_decomp_fortyThree_twentyFifths hOr (Finset.univ : Finset (DirTri D))
  have hnu_eq : nuSel D Finset.univ = nuC3 D := nuSel_univ_eq_nuC3 D
  have htau_eq : tauSel D Finset.univ = tauC3 D := tauSel_univ_eq_tauC3 D
  have hnu_le_n2 : nuC3 D ≤ (Fintype.card V) ^ 2 := by
    obtain ⟨P, hP, hPc⟩ := exists_max_triPacking D Finset.univ
    rw [← hnu_eq, ← hPc]
    have hdisj : (P : Set (DirTri D)).PairwiseDisjoint (triArcs D) :=
      fun t₁ h1 t₂ h2 hne => hP.2 t₁ h1 t₂ h2 hne
    have h3P : 3 * P.card ≤ Fintype.card (Arc D) := by
      calc 3 * P.card = ∑ _t ∈ P, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ P, (triArcs D t).card := Finset.sum_congr rfl fun t _ => (triArcs_card t).symm
        _ = (P.biUnion (triArcs D)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Arc D)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Arc D) := Finset.card_univ
    have harc_le : Fintype.card (Arc D) ≤ (Fintype.card V) ^ 2 := by
      have h1 : Fintype.card (Arc D) ≤ Fintype.card (V × V) := Fintype.card_subtype_le _
      rw [Fintype.card_prod, ← sq] at h1; exact h1
    omega
  obtain ⟨C₁, hC₁_cov, hC₁_card⟩ := exists_min_triCover D (Finset.univ \ E)
  let G : DATG.Core.Coverage.Digraph V :=
    { adj := fun u v => ∃ h : D.adj u v, (⟨(u, v), h⟩ : Arc D) ∉ C₁
      loopless := fun v ⟨h, _⟩ => D.loopless v h }
  have hcyc_le : DATG.Core.RegularityStability.simpleDirCycleCount G 3 ≤ 3 * E.card := by
    let S_cyc := Finset.univ.filter fun f : Fin 3 ↪ V =>
      DATG.Core.RegularityStability.IsSimpleDirCycle G 3 f
    let mapT (f : Fin 3 ↪ V) (hf : f ∈ S_cyc) : DirTri D :=
      mkTri D (a := f 0) (b := f 1) (c := f 2)
        ((Finset.mem_filter.mp hf).2 0).1 ((Finset.mem_filter.mp hf).2 1).1
        ((Finset.mem_filter.mp hf).2 2).1
    let mapF (f : Fin 3 ↪ V) (hf : f ∈ S_cyc) : DirTri D × Fin 3 :=
      let T := mapT f hf
      (T, if f 0 = T.1.1 then 0 else if f 0 = T.1.2.1 then 1 else 2)
    have hmem_E : ∀ f (hf : f ∈ S_cyc), (mapF f hf).1 ∈ E := by
      intro f hf
      have hcy := (Finset.mem_filter.mp hf).2
      have h01 := hcy 0; have h12 := hcy 1; have h20 := hcy 2
      dsimp only [DATG.Core.RegularityStability.cycNext] at h01 h12 h20
      change mapT f hf ∈ E
      by_contra hnotE
      obtain ⟨e, heC, heT⟩ :=
        hC₁_cov (mapT f hf) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE⟩)
      rcases (triHasArc_mkTri _ _ _ e).mp heT with h | h | h
      · exact h01.2 (by convert heC using 1; exact Subtype.ext h.symm)
      · exact h12.2 (by convert heC using 1; exact Subtype.ext h.symm)
      · exact h20.2 (by convert heC using 1; exact Subtype.ext h.symm)
    have hinj : ∀ f₁ (h1 : f₁ ∈ S_cyc) f₂ (h2 : f₂ ∈ S_cyc), mapF f₁ h1 = mapF f₂ h2 → f₁ = f₂ := by
      intro f₁ h1 f₂ h2 heq
      have hcy1 := (Finset.mem_filter.mp h1).2
      have hcy2 := (Finset.mem_filter.mp h2).2
      have hT_eq : mapT f₁ h1 = mapT f₂ h2 := congrArg Prod.fst heq
      have hi_eq : (if f₁ 0 = (mapT f₁ h1).1.1 then (0 : Fin 3)
            else if f₁ 0 = (mapT f₁ h1).1.2.1 then 1 else 2) =
          (if f₂ 0 = (mapT f₂ h2).1.1 then 0
            else if f₂ 0 = (mapT f₂ h2).1.2.1 then 1 else 2) := congrArg Prod.snd heq
      set T := mapT f₁ h1
      have hfv1 : f₁ 0 ∈ triVerts D T := by
        have h10 : D.adj (f₁ 0) (f₁ 1) := (hcy1 0).1
        have h11 : D.adj (f₁ 1) (f₁ 2) := (hcy1 1).1
        have h12 : D.adj (f₁ 2) (f₁ 0) := (hcy1 2).1
        have hTeq : T = mkTri D h10 h11 h12 := rfl
        rw [hTeq, triVerts_mkTri]; simp
      have hfv2 : f₂ 0 ∈ triVerts D T := by
        have h20 : D.adj (f₂ 0) (f₂ 1) := (hcy2 0).1
        have h21 : D.adj (f₂ 1) (f₂ 2) := (hcy2 1).1
        have h22 : D.adj (f₂ 2) (f₂ 0) := (hcy2 2).1
        have hTeq : T = mkTri D h20 h21 h22 := hT_eq
        rw [hTeq, triVerts_mkTri]; simp
      have h0_eq : f₁ 0 = f₂ 0 := by
        rw [← hT_eq] at hi_eq
        simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hfv1 hfv2
        have hne := dirTri_verts_ne T
        rcases hfv1 with h1v | h1v | h1v <;> rcases hfv2 with h2v | h2v | h2v
        all_goals
          simp [h1v, h2v, hne.1.symm, hne.2.1.symm, hne.2.2] at hi_eq ⊢
      have h1_eq : f₁ 1 = f₂ 1 := by
        have ha1 : triHasArc D T ⟨(f₁ 0, f₁ 1), (hcy1 0).1⟩ :=
          (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
        have ha2 : triHasArc D T ⟨(f₂ 0, f₂ 1), (hcy2 0).1⟩ := by
          rw [hT_eq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
        exact (Prod.mk.inj (congrArg Subtype.val (dirTri_arc_fst_inj ha1 ha2 h0_eq))).2
      have h2_eq : f₁ 2 = f₂ 2 := by
        have ha1 : triHasArc D T ⟨(f₁ 1, f₁ 2), (hcy1 1).1⟩ :=
          (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
        have ha2 : triHasArc D T ⟨(f₂ 1, f₂ 2), (hcy2 1).1⟩ := by
          rw [hT_eq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
        exact (Prod.mk.inj (congrArg Subtype.val (dirTri_arc_fst_inj ha1 ha2 h1_eq))).2
      ext i; fin_cases i
      · exact h0_eq
      · exact h1_eq
      · exact h2_eq
    by_cases hSne : S_cyc.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hSne
      calc DATG.Core.RegularityStability.simpleDirCycleCount G 3
          = S_cyc.card := rfl
        _ ≤ (E ×ˢ (Finset.univ : Finset (Fin 3))).card :=
            Finset.card_le_card_of_injOn (fun f => if hf : f ∈ S_cyc then mapF f hf else mapF f₀ hf₀)
              (fun f hf => by
                simp only [Finset.mem_coe] at hf ⊢
                rw [dite_eq_left hf]
                exact Finset.mem_product.mpr ⟨hmem_E f hf, Finset.mem_univ _⟩)
              (fun f₁ h1 f₂ h2 h => by
                simp only [Finset.mem_coe] at h1 h2; dsimp only at h
                rw [dite_eq_left h1, dite_eq_left h2] at h
                exact hinj f₁ h1 f₂ h2 h)
        _ = 3 * E.card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    · have hemp : S_cyc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      change S_cyc.card ≤ 3 * E.card
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hfew : (DATG.Core.RegularityStability.simpleDirCycleCount G 3 : ℝ) <
      ε₀ * (Fintype.card V : ℝ) ^ 3 := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have h1 : 1 ≤ Fintype.card V := le_trans (by omega) hN
      exact_mod_cast h1
    have hn_gt : 12 * (10 : ℝ) ^ 34 / ε₀ < (Fintype.card V : ℝ) := by
      have h1 : (Nat.ceil (12 * (10 : ℝ) ^ 34 / ε₀) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hN
      linarith [Nat.le_ceil (12 * (10 : ℝ) ^ 34 / ε₀)]
    have hmul : 12 * (10 : ℝ) ^ 34 < ε₀ * (Fintype.card V : ℝ) := by
      have h1 := (div_lt_iff₀ hε₀_pos).mp hn_gt
      linarith
    have hle1 : (DATG.Core.RegularityStability.simpleDirCycleCount G 3 : ℝ) ≤
        6 * (10 : ℝ) ^ 34 * (Fintype.card V : ℝ) ^ 2 := by
      have hnat : DATG.Core.RegularityStability.simpleDirCycleCount G 3 ≤
          6 * 10 ^ 34 * (Fintype.card V) ^ 2 := by
        have h1 : E.card ≤ 2 * 10 ^ 34 * (Fintype.card V) ^ 2 := by
          rw [hnu_eq] at hE_card
          exact hE_card.trans (Nat.mul_le_mul_left _ hnu_le_n2)
        omega
      exact_mod_cast hnat
    have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hstrict : 6 * (10 : ℝ) ^ 34 * (Fintype.card V : ℝ) ^ 2 <
        (ε₀ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hn2_pos
    calc (DATG.Core.RegularityStability.simpleDirCycleCount G 3 : ℝ)
        ≤ 6 * (10 : ℝ) ^ 34 * (Fintype.card V : ℝ) ^ 2 := hle1
      _ < (ε₀ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 := hstrict
      _ = ε₀ * (Fintype.card V : ℝ) ^ 3 := by ring
  obtain ⟨G', _, hdel_le, hG'zero⟩ := hrem G hfew
  let DelPairs := DATG.Core.GaloisResidual.arcSet G \ DATG.Core.GaloisResidual.arcSet G'
  let C₂ : Finset (Arc D) := Finset.univ.filter fun e : Arc D => e.1 ∈ DelPairs
  have hC₂_card : C₂.card ≤ DelPairs.card :=
    Finset.card_le_card_of_injOn (fun e : Arc D => e.1)
      (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have hcov_all : IsTriCover D Finset.univ (C₁ ∪ C₂) := by
    intro T _
    by_contra hno
    push Not at hno
    have hnot1 : ∀ e : Arc D, triHasArc D T e → e ∉ C₁ :=
      fun e he hC => hno e (Finset.mem_union_left _ hC) he
    have hnot2 : ∀ e : Arc D, triHasArc D T e → e ∉ C₂ :=
      fun e he hC => hno e (Finset.mem_union_right _ hC) he
    have hinG' : ∀ e : Arc D, triHasArc D T e → G'.adj e.1.1 e.1.2 := by
      intro e he
      have hGe : G.adj e.1.1 e.1.2 := ⟨e.2, hnot1 e he⟩
      have hnotDel : e.1 ∉ DelPairs :=
        fun hd => hnot2 e he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      by_contra hnotG'
      exact hnotDel (Finset.mem_sdiff.mpr ⟨by simp [DATG.Core.GaloisResidual.arcSet, hGe],
        by simp [DATG.Core.GaloisResidual.arcSet, hnotG']⟩)
    have hneT := dirTri_verts_ne T
    let f : Fin 3 → V := ![T.1.1, T.1.2.1, T.1.2.2]
    have hf_inj : Function.Injective f := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
      all_goals first | exact (hneT.1 hij).elim | exact (hneT.1 hij.symm).elim
                      | exact (hneT.2.1 hij).elim | exact (hneT.2.1 hij.symm).elim
                      | exact (hneT.2.2 hij).elim | exact (hneT.2.2 hij.symm).elim
    have hf_cyc : DATG.Core.RegularityStability.IsSimpleDirCycle G' 3 ⟨f, hf_inj⟩ := by
      intro i; fin_cases i
      · exact hinG' ⟨(T.1.1, T.1.2.1), T.2.1⟩ (Or.inl rfl)
      · exact hinG' ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩ (Or.inr (Or.inl rfl))
      · exact hinG' ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩ (Or.inr (Or.inr rfl))
    have hpos : 0 < DATG.Core.RegularityStability.simpleDirCycleCount G' 3 :=
      Finset.card_pos.mpr ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_cyc⟩⟩
    omega
  have htau_le : (tauC3 D : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) := by
    have hnat : tauC3 D ≤ C₁.card + C₂.card := by
      rw [← htau_eq]
      exact (tauSel_le_card hcov_all).trans (Finset.card_union_le C₁ C₂)
    exact_mod_cast hnat
  have hC1_le : (C₁.card : ℝ) ≤ (43 / 25 : ℝ) * (nuC3 D : ℝ) := by
    rw [hC₁_card]
    have hR : 25 * (tauSel D (Finset.univ \ E) : ℝ) ≤ 43 * (nuC3 D : ℝ) := by
      rw [← hnu_eq]; exact_mod_cast htau_FE
    linarith
  have hC2_le : (C₂.card : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 :=
    (by exact_mod_cast hC₂_card : (C₂.card : ℝ) ≤ (DelPairs.card : ℝ)).trans hdel_le
  linarith

/-- `Coverage.Digraph` wrapper of `dense_full_oriented_tuza_fortyThree_twentyFifths`. -/
theorem dense_full_oriented_tuza_fortyThree_twentyFifths_cov {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented → N ≤ Fintype.card V →
      (tauC3 (toHRDigraph D) : ℝ) ≤
        (43 / 25 : ℝ) * (nuC3 (toHRDigraph D) : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := dense_full_oriented_tuza_fortyThree_twentyFifths hη
  exact ⟨N, fun V _ _ D hOr hcard => hN V (toHRDigraph D) hOr hcard⟩

/-- In any finite digraph `D`, every arc lies in at most `|V|` directed triangles. -/
private lemma trisContaining_card_le_card_vert {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (e : Arc D) :
    (trisContaining D e).card ≤ Fintype.card V := by
  let third (t : DirTri D) : V :=
    if e.1 = (t.1.1, t.1.2.1) then t.1.2.2
    else if e.1 = (t.1.2.1, t.1.2.2) then t.1.1
    else t.1.2.1
  have hinj : Set.InjOn third (trisContaining D e : Set (DirTri D)) := by
    intro t₁ ht1 t₂ ht2 heq
    have h1 := mem_trisContaining.mp (Finset.mem_coe.mp ht1)
    have h2 := mem_trisContaining.mp (Finset.mem_coe.mp ht2)
    have harcs : ∀ (t : DirTri D), triHasArc D t e →
        ∀ a : Arc D, triHasArc D t a ↔
          a.1 = e.1 ∨ a.1 = (e.1.2, third t) ∨ a.1 = (third t, e.1.1) := by
      intro t ht a
      have ⟨hv12, hv23, hv31⟩ := dirTri_verts_ne t
      rcases ht with h | h | h
      · have hth : third t = t.1.2.2 := by simp [third, h]
        rw [hth, h]; simp [triHasArc]
      · have hne : e.1 ≠ (t.1.1, t.1.2.1) := fun heq' =>
          hv12 (congrArg Prod.fst (h.symm.trans heq')).symm
        have hth : third t = t.1.1 := by dsimp only [third]; rw [ite_eq_right hne, ite_eq_left h]
        rw [hth, h]; simp [triHasArc]; tauto
      · have hne1 : e.1 ≠ (t.1.1, t.1.2.1) := fun heq' =>
          hv31 (congrArg Prod.fst (h.symm.trans heq'))
        have hne2 : e.1 ≠ (t.1.2.1, t.1.2.2) := fun heq' =>
          hv23 (congrArg Prod.fst (h.symm.trans heq')).symm
        have hth : third t = t.1.2.1 := by dsimp only [third]; rw [ite_eq_right hne1, ite_eq_right hne2]
        rw [hth, h]; simp [triHasArc]; tauto
    refine dirTri_eq_of_triHasArc_iff fun a => ?_
    rw [harcs t₁ h1 a, harcs t₂ h2 a, heq]
  calc (trisContaining D e).card
      ≤ (Finset.univ : Finset V).card :=
        Finset.card_le_card_of_injOn third (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card V := Finset.card_univ

/-- **Uniform Gap for All `α`-Packing-Dense Oriented Graphs (Carbon #6 Cor. 1.2a):**
For every `α > 0`, there exists `ε > 0` such that EVERY finite oriented graph `D` of arbitrary
order (`|V| ≥ 1`, and trivially `|V| = 0`) satisfying `(nuC3 D : ℝ) ≥ α * (Fintype.card V : ℝ)^2`
obeys `(tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ)`. -/
theorem alpha_packing_dense_oriented_tuza_gap {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsOriented →
        α * (Fintype.card V : ℝ) ^ 2 ≤ (nuC3 D : ℝ) →
        (tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ) := by
  obtain ⟨N, hN⟩ :=
    dense_full_oriented_tuza_fortyThree_twentyFifths (η := α / 10) (by positivity)
  let d : ℕ := max 2 N
  have hd2 : 2 ≤ d := le_max_left 2 N
  let K : ℕ := Nat.choose (3 * d) 2
  let L : ℕ := ((2 * d - 3) * K + 3) / 2
  let Q : ℕ := (K / 3) * Nat.choose (3 * d + L) (3 * d)
  have hQ_pos : 0 < Q := by
    have hK_ge : 15 ≤ K := by
      calc 15 = Nat.choose 6 2 := by decide
        _ ≤ Nat.choose (3 * d) 2 := Nat.choose_le_choose 2 (by omega)
    exact Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  let ε : ℝ := min (9 / 50 : ℝ) (1 / (Q : ℝ))
  refine ⟨ε, lt_min (by norm_num) (by positivity), ?_⟩
  intro V _ _ D hOr hdense
  have hnu_nn : (0 : ℝ) ≤ (nuC3 D : ℝ) := Nat.cast_nonneg _
  by_cases hbig : N ≤ Fintype.card V
  · have h1 := hN V D hOr hbig
    have h2 : (tauC3 D : ℝ) ≤ (2 - 9 / 50 : ℝ) * (nuC3 D : ℝ) := by linarith
    have hε_le : ε ≤ 9 / 50 := min_le_left _ _
    nlinarith
  · have hsmall : Fintype.card V ≤ d := by
      have : Fintype.card V < N := not_le.mp hbig
      have : N ≤ d := le_max_right 2 N
      omega
    have hmult : ∀ e : Arc D, (trisContaining D e).card ≤ d := fun e =>
      (trisContaining_card_le_card_vert D e).trans hsmall
    have hgap := oriented_uniform_mult_cap_tuza_below_two_univ hOr hd2 hmult
    have hgapR : (Q : ℝ) * (tauC3 D : ℝ) ≤ ((2 * Q - 1 : ℕ) : ℝ) * (nuC3 D : ℝ) := by
      exact_mod_cast hgap
    have hsub : ((2 * Q - 1 : ℕ) : ℝ) = 2 * (Q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * Q)]; push_cast; ring
    rw [hsub] at hgapR
    have h2 : (tauC3 D : ℝ) ≤ (2 - 1 / (Q : ℝ)) * (nuC3 D : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hgapR (le_of_lt hQR_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hQR_pos)] at hdiv
      have hid : (2 * (Q : ℝ) - 1) * (nuC3 D : ℝ) / (Q : ℝ) =
          (2 - 1 / (Q : ℝ)) * (nuC3 D : ℝ) := by field_simp [ne_of_gt hQR_pos]
      rwa [hid] at hdiv
    have hε_le : ε ≤ 1 / (Q : ℝ) := min_le_right _ _
    nlinarith

end FiniteAlphabetHybridRounding

/-! ## Section 3: Theorem 1.3 — Sharpened Cap-Three `MultLeThree` Bound (`23τ ≤ 45ν`) -/

section CapThreeFortyFiveTwentyThirds

/-- Common integer denominator `5 * 6384690 = 31923450` for Carbon #6's LP-optimal 10-entry
cap-3 packing weight table `W_CAP3_45_23`. -/
def packDenom45 : ℕ := 31923450

/-- Exact 10-entry rational packing weight table `W_CAP3_45_23` on sorted triples `(a, b, c)`. -/
def packWeight45Sorted (a b c : ℕ) : ℚ :=
  match a, b, c with
  | 1, 1, 1 => 1
  | 1, 1, 2 => 1 / 2
  | 1, 1, 3 => 1 / 3
  | 1, 2, 2 => 2 / 5
  | 1, 2, 3 => 23 / 75
  | 1, 3, 3 => 259 / 975
  | 2, 2, 2 => 17 / 50
  | 2, 2, 3 => 7 / 25
  | 2, 3, 3 => 1528877 / 6384690
  | 3, 3, 3 => 225071 / 1064115
  | _, _, _ => 0

/-- Packing weight `W_CAP3_45_23` evaluated on a sorted multiplicity triple `p : ℕ × ℕ × ℕ`. -/
def packWeight45 (p : ℕ × ℕ × ℕ) : ℚ :=
  packWeight45Sorted p.1 p.2.1 p.2.2

/-- Symmetric packing weight `w*(a, b, c)` on unsorted triples. -/
def packWeight45Sym (a b c : ℕ) : ℚ :=
  packWeight45 (sort3 a b c)

/-- Cleared-integer numerator table `packDenom45 * packWeight45Sorted`. -/
def packWeight45IntSorted (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 1, 1, 1 => 31923450
  | 1, 1, 2 => 15961725
  | 1, 1, 3 => 10641150
  | 1, 2, 2 => 12769380
  | 1, 2, 3 => 9789858
  | 1, 3, 3 => 8480178
  | 2, 2, 2 => 10853973
  | 2, 2, 3 => 8938566
  | 2, 3, 3 => 7644385
  | 3, 3, 3 => 6752130
  | _, _, _ => 0

/-- Symmetric cleared-integer packing weight `W*(a, b, c) = packDenom45 * packWeight45Sym a b c`. -/
def packWeight45Int (a b c : ℕ) : ℕ :=
  let p := sort3 a b c
  packWeight45IntSorted p.1 p.2.1 p.2.2

private lemma sort3_sym12' (a b c : ℕ) : sort3 a b c = sort3 b a c := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

private lemma sort3_sym23' (a b c : ℕ) : sort3 a b c = sort3 a c b := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

lemma packWeight45Sym_sym12 (a b c : ℕ) : packWeight45Sym a b c = packWeight45Sym b a c := by
  dsimp only [packWeight45Sym]; rw [sort3_sym12']

lemma packWeight45Sym_sym23 (a b c : ℕ) : packWeight45Sym a b c = packWeight45Sym a c b := by
  dsimp only [packWeight45Sym]; rw [sort3_sym23']

private lemma packWeight45Sorted_eq_div (a b c : ℕ) :
    packWeight45Sorted a b c = (packWeight45IntSorted a b c : ℚ) / (packDenom45 : ℚ) := by
  rcases a with _ | _ | _ | _ | a <;>
  rcases b with _ | _ | _ | _ | b <;>
  rcases c with _ | _ | _ | _ | c <;>
  norm_num [packWeight45Sorted, packWeight45IntSorted, packDenom45]

lemma packWeight45Sym_eq_div (a b c : ℕ) :
    packWeight45Sym a b c = (packWeight45Int a b c : ℚ) / (packDenom45 : ℚ) :=
  packWeight45Sorted_eq_div _ _ _

/-- Integer single-coordinate gain `W*(a - 1, b, c) - W*(a, b, c)`. -/
def packGain45Int (a b c : ℕ) : ℤ :=
  (packWeight45Int (a - 1) b c : ℤ) - (packWeight45Int a b c : ℤ)

/-- Integer net deletion loss `packDenom45 * L*(a, b, c)`. -/
def packNetLoss45Int (a b c : ℕ) : ℤ :=
  ((1 + (a - 1) + (b - 1) + (c - 1) : ℕ) : ℤ) * (packWeight45Int a b c : ℤ)
    - (((a - 1) * ((b - 1) + (c - 1)) : ℕ) : ℤ) * packGain45Int a b c
    - (((b - 1) * ((a - 1) + (c - 1)) : ℕ) : ℤ) * packGain45Int b a c
    - (((c - 1) * ((a - 1) + (b - 1)) : ℕ) : ℤ) * packGain45Int c a b

private lemma packWeight45_mono_int :
    ∀ k : Fin 2, ∀ b₁ c₁ b₂ c₂ : Fin 3,
      (packGain45Int (k.1 + 2) (b₁.1 + 1) (c₁.1 + 1) -
        packGain45Int (k.1 + 2) (b₂.1 + 1) (c₂.1 + 1)) *
      (((b₂.1 + 1 + (c₂.1 + 1) : ℕ) : ℤ) - ((b₁.1 + 1 + (c₁.1 + 1) : ℕ) : ℤ)) ≥ 0 := by
  decide +kernel

private lemma packWeight45_super_int :
    ∀ a b c : Fin 3, ∀ da db dc : Fin 2,
      da.1 ≤ a.1 → db.1 ≤ b.1 → dc.1 ≤ c.1 →
      (packWeight45Int (a.1 + 1) (b.1 + 1) (c.1 + 1) : ℤ) +
        (if da.1 = 1 then packGain45Int (a.1 + 1) (b.1 + 1) (c.1 + 1) else 0) +
        (if db.1 = 1 then packGain45Int (b.1 + 1) (a.1 + 1) (c.1 + 1) else 0) +
        (if dc.1 = 1 then packGain45Int (c.1 + 1) (a.1 + 1) (b.1 + 1) else 0) ≤
      (packWeight45Int (a.1 + 1 - da.1) (b.1 + 1 - db.1) (c.1 + 1 - dc.1) : ℤ) := by
  decide +kernel

private lemma packWeight45_loss_int :
    ∀ a b c : Fin 3, packNetLoss45Int (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤ (packDenom45 : ℤ) := by
  decide +kernel

private lemma coordGain_packWeight45Sym (a b c : ℕ) :
    coordGain packWeight45Sym a b c = (packGain45Int a b c : ℚ) / (packDenom45 : ℚ) := by
  dsimp only [coordGain, packGain45Int]
  rw [packWeight45Sym_eq_div, packWeight45Sym_eq_div]
  push_cast; ring

private lemma packWeight45Sym_mono :
    ∀ k b₁ c₁ b₂ c₂,
      2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
      1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
      (coordGain packWeight45Sym k b₁ c₁ - coordGain packWeight45Sym k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0 := by
  intro k b₁ c₁ b₂ c₂ hk2 hk3 hb1 hb1' hc1 hc1' hb2 hb2' hc2 hc2'
  have hi := packWeight45_mono_int ⟨k - 2, by omega⟩ ⟨b₁ - 1, by omega⟩ ⟨c₁ - 1, by omega⟩
    ⟨b₂ - 1, by omega⟩ ⟨c₂ - 1, by omega⟩
  have hq : (0 : ℚ) ≤
      ((packGain45Int k b₁ c₁ - packGain45Int k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) := by
    have hi' : (0 : ℤ) ≤ (packGain45Int k b₁ c₁ - packGain45Int k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℤ) - ((b₁ + c₁ : ℕ) : ℤ)) := by
      simpa [show k - 2 + 2 = k by omega, show b₁ - 1 + 1 = b₁ by omega,
        show c₁ - 1 + 1 = c₁ by omega, show b₂ - 1 + 1 = b₂ by omega,
        show c₂ - 1 + 1 = c₂ by omega] using hi
    exact_mod_cast hi'
  rw [coordGain_packWeight45Sym, coordGain_packWeight45Sym]
  have hden : (0 : ℚ) < (packDenom45 : ℚ) := by norm_num [packDenom45]
  have halg :
      ((packGain45Int k b₁ c₁ : ℚ) / (packDenom45 : ℚ) -
        (packGain45Int k b₂ c₂ : ℚ) / (packDenom45 : ℚ)) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) =
      (((packGain45Int k b₁ c₁ - packGain45Int k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ))) / (packDenom45 : ℚ) := by
    push_cast; ring
  rw [ge_iff_le, halg]
  exact div_nonneg hq (le_of_lt hden)

private lemma packWeight45Sym_super :
    ∀ a b c a' b' c',
      1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
      1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
      1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
      packWeight45Sym a b c +
        (if a' < a then coordGain packWeight45Sym a b c else 0) +
        (if b' < b then coordGain packWeight45Sym b a c else 0) +
        (if c' < c then coordGain packWeight45Sym c a b else 0) ≤ packWeight45Sym a' b' c' := by
  intro a b c a' b' c' ha1 haa ha3 had hb1 hbb hb3 hbd hc1 hcc hc3 hcd
  have hi := packWeight45_super_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨a - a', by omega⟩ ⟨b - b', by omega⟩ ⟨c - c', by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hi' :
      (packWeight45Int a b c : ℤ) +
        (if a' < a then packGain45Int a b c else 0) +
        (if b' < b then packGain45Int b a c else 0) +
        (if c' < c then packGain45Int c a b else 0) ≤ (packWeight45Int a' b' c' : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega,
      show a - (a - a') = a' by omega, show b - (b - b') = b' by omega,
      show c - (c - c') = c' by omega,
      show (a - a' = 1) ↔ (a' < a) by omega,
      show (b - b' = 1) ↔ (b' < b) by omega,
      show (c - c' = 1) ↔ (c' < c) by omega] using hi
  have hq :
      ((packWeight45Int a b c : ℤ) : ℚ) +
        (if a' < a then (packGain45Int a b c : ℚ) else 0) +
        (if b' < b then (packGain45Int b a c : ℚ) else 0) +
        (if c' < c then (packGain45Int c a b : ℚ) else 0) ≤ ((packWeight45Int a' b' c' : ℤ) : ℚ) := by
    have hq0 : (((packWeight45Int a b c : ℤ) +
        (if a' < a then packGain45Int a b c else 0) +
        (if b' < b then packGain45Int b a c else 0) +
        (if c' < c then packGain45Int c a b else 0) : ℤ) : ℚ) ≤
        ((packWeight45Int a' b' c' : ℤ) : ℚ) := by exact_mod_cast hi'
    simpa [apply_ite (Int.cast (R := ℚ))] using hq0
  rw [packWeight45Sym_eq_div, packWeight45Sym_eq_div,
    coordGain_packWeight45Sym, coordGain_packWeight45Sym, coordGain_packWeight45Sym]
  have hden : (0 : ℚ) < (packDenom45 : ℚ) := by norm_num [packDenom45]
  have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
  have hrew :
      (((packWeight45Int a b c : ℤ) : ℚ) +
        (if a' < a then (packGain45Int a b c : ℚ) else 0) +
        (if b' < b then (packGain45Int b a c : ℚ) else 0) +
        (if c' < c then (packGain45Int c a b : ℚ) else 0)) / (packDenom45 : ℚ) =
      (packWeight45Int a b c : ℚ) / (packDenom45 : ℚ) +
        (if a' < a then (packGain45Int a b c : ℚ) / (packDenom45 : ℚ) else 0) +
        (if b' < b then (packGain45Int b a c : ℚ) / (packDenom45 : ℚ) else 0) +
        (if c' < c then (packGain45Int c a b : ℚ) / (packDenom45 : ℚ) else 0) := by
    split_ifs <;> push_cast <;> ring
  rw [hrew] at hdiv
  simpa using hdiv

private lemma packWeight45Sym_loss :
    ∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
      netLoss packWeight45Sym a b c ≤ 1 := by
  intro a b c ha1 ha3 hb1 hb3 hc1 hc3
  have hi := packWeight45_loss_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
  have hi' : packNetLoss45Int a b c ≤ (packDenom45 : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega] using hi
  have hq : (packNetLoss45Int a b c : ℚ) ≤ (packDenom45 : ℚ) := by exact_mod_cast hi'
  have hden : (0 : ℚ) < (packDenom45 : ℚ) := by norm_num [packDenom45]
  have hnet : netLoss packWeight45Sym a b c = (packNetLoss45Int a b c : ℚ) / (packDenom45 : ℚ) := by
    dsimp only [netLoss, packNetLoss45Int]
    rw [packWeight45Sym_eq_div, coordGain_packWeight45Sym, coordGain_packWeight45Sym,
      coordGain_packWeight45Sym]
    push_cast; ring
  rw [hnet, div_le_one hden]
  exact hq

/-- **Sharpened Cap-3 Packing Weight Lower Bound (`W_CAP3_45_23`):**
For every finite loopless digraph `D` and every selected family `F` with `MultCap D F 3`:
`∑ T ∈ F, packWeight45 (sortedMult D F T) ≤ (nuSel D F : ℚ)`. -/
theorem capThree_packing_weight_45_23_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    ∑ T ∈ F, packWeight45 (sortedMult D F T) ≤ (nuSel D F : ℚ) := by
  have hlin : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (triArcs D T₁ ∩ triArcs D T₂).card ≤ 1 := by
    intro T₁ _ T₂ _ hne
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    by_contra hee
    exact hne (dirTri_unique_of_two_arcs_general hee
      (mem_triArcs.mp (Finset.mem_inter.mp h1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2).1)
      (mem_triArcs.mp (Finset.mem_inter.mp h1).2) (mem_triArcs.mp (Finset.mem_inter.mp h2).2))
  have hmult_eq : colMult (triArcs D) F = arcMult D F := by
    funext e; dsimp only [colMult, arcMult]; congr 1; ext T; simp [mem_triArcs]
  have hno6 : ∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F,
      T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
      ∀ e₁₂ e₁₃ e₂₃ : Arc D, e₁₂ ≠ e₁₃ → e₁₂ ≠ e₂₃ → e₁₃ ≠ e₂₃ →
      e₁₂ ∈ triArcs D T₁ → e₁₂ ∈ triArcs D T₂ →
      e₁₃ ∈ triArcs D T₁ → e₁₃ ∈ triArcs D T₃ →
      e₂₃ ∈ triArcs D T₂ → e₂₃ ∈ triArcs D T₃ → False := by
    intro T₁ _ T₂ _ T₃ _ h12 h13 h23 e₁₂ e₁₃ e₂₃ he1 he2 he3 h1 h2 h3 h4 h5 h6
    exact dirC3_incidence_no_six_cycle D h12 h13 h23 he1 he2 he3
      (mem_triArcs.mp h1) (mem_triArcs.mp h3) (mem_triArcs.mp h2)
      (mem_triArcs.mp h5) (mem_triArcs.mp h4) (mem_triArcs.mp h6)
  obtain ⟨P, hPpack, hPbound⟩ := linearTriple_neighborhood_weight_bound
    (triArcs D) F (fun T _ => triArcs_card T) hlin (fun e => by rw [hmult_eq]; exact hcap e)
    hno6 packWeight45Sym packWeight45Sym_sym12 packWeight45Sym_sym23
    packWeight45Sym_mono packWeight45Sym_super packWeight45Sym_loss
  have hsum_eq : ∑ T ∈ F, packWeight45 (sortedMult D F T) =
      ∑ T ∈ F, tripleWeight packWeight45Sym (colMult (triArcs D) F) (triArcs D T) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
    rw [hmult_eq, tripleWeight_eq packWeight45Sym_sym12 packWeight45Sym_sym23 _ h12 h13 h23
      (triArcs_eq_triple T)]
    rfl
  have hP_le : (P.card : ℚ) ≤ (nuSel D F : ℚ) := by
    exact_mod_cast card_le_nuSel (D := D) (F := F) (P := P) hPpack
  rw [hsum_eq]
  exact hPbound.trans hP_le

/-- **Extended `1_{h ≥ 2}/60` Request-Matching Single-Arc Surplus Bound (Carbon #6 §1.3):**
Designating a canonical pair of mixed rows at every `h ≥ 2` shared arc extends the `1/60`
matching rebate from `h = 2` to all `h ≥ 2`, strengthening `singleArc_surplus_bound`. -/
lemma singleArc_surplus_bound_geTwo {k h a : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hh : h ≤ k) (ha : a ≤ h) :
    (1 / 2 : ℚ) - (3 / 5 : ℚ) * singleMarkProb k h a -
      (if 2 ≤ h then (1 / 60 : ℚ) else 0) - (if h = 1 then mixedRebate k else 0) ≤
    ((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((k + 2 : ℕ) : ℚ))) + (h : ℚ) * arcMixedAdj k := by
  have hbase := singleArc_surplus_bound hk2 hk3 hh ha
  by_cases hh2 : h = 2
  · subst hh2; simpa using hbase
  · by_cases hge : 2 ≤ h
    · simp only [hh2, ↓reduceIte] at hbase
      simp only [hge, ↓reduceIte]
      linarith
    · simp only [hh2, ↓reduceIte] at hbase
      simp only [hge, ↓reduceIte]
      exact hbase

/-- Pointwise cap-3 ratio bound `23 * coverCharge3 ≤ 45 * packWeight45` on all 7 non-peel profiles. -/
lemma coverCharge3_le_fortyFive_twentyThirds_packWeight45 {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b) (hbc : b ≤ c) (hc : c ≤ 3) :
    23 * coverCharge3 (a, b, c) ≤ 45 * packWeight45 (a, b, c) := by
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
  all_goals
    norm_num [coverCharge3, coverCharge3Sorted, arcBaseShare, arcMixedAdj, mixedRebate, jointProb,
      packWeight45, packWeight45Sorted]

private lemma sortedMult_bounds' {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset (DirTri D)}
    (hcap : MultCap D F 3) (hnob : ¬ HasBookRow D F) {T : DirTri D} (hTF : T ∈ F) :
    let p := sortedMult D F T
    1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 3 := by
  have ha1 := arcMult_pos_of_mem hTF (triArc1_mem T)
  have hb1 := arcMult_pos_of_mem hTF (triArc2_mem T)
  have hc1 := arcMult_pos_of_mem hTF (triArc3_mem T)
  have ha3 : arcMult D F (triArc1 T) ≤ 3 := hcap (triArc1 T)
  have hb3 : arcMult D F (triArc2 T) ≤ 3 := hcap (triArc2 T)
  have hc3 : arcMult D F (triArc3 T) ≤ 3 := hcap (triArc3 T)
  have ⟨hnb1, hnb2, hnb3⟩ := no_bookRow_mult_ge_two hnob hTF
  dsimp only [sortedMult, sort3]
  refine ⟨by omega, by omega, ?_, by omega, by omega⟩
  by_cases ha : arcMult D F (triArc1 T) = 1
  · have := hnb1 ha; omega
  · by_cases hb : arcMult D F (triArc2 T) = 1
    · have := hnb2 hb; omega
    · by_cases hc : arcMult D F (triArc3 T) = 1
      · have := hnb3 hc; omega
      · omega

/-- **Theorem 1.3 (Selected Oriented Cap-3 `23τ ≤ 45ν`):**
For EVERY finite oriented graph `D` and EVERY selected family `F` of directed triangles with
arc multiplicity `≤ 3` (`MultCap D F 3`):
`23 * tauSel D F ≤ 45 * nuSel D F`. -/
theorem oriented_multLeThree_sel_tuza_45_23 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    23 * tauSel D F ≤ 45 * nuSel D F := by
  have hmain : ∀ (n : ℕ) (F : Finset (DirTri D)), F.card = n → MultCap D F 3 →
      23 * tauSel D F ≤ 45 * nuSel D F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard hcapF
      by_cases hbook : HasBookRow D F
      · obtain ⟨T₀, hT₀, e₁, e₂, e₃, harcs, hm1, hm2⟩ := hbook
        let F' := F \ (F.filter fun T => triHasArc D T e₃)
        have hlt : F'.card < n := by
          rw [← hcard]
          exact (book_reduction_defect_drop hT₀ harcs hm1 hm2).1
        have hchild := ih F'.card hlt F' rfl (multCap_subset Finset.sdiff_subset hcapF)
        exact book_peel_preserves_ratio (by omega : 23 ≤ 45) hT₀ harcs hm1 hm2 hchild
      · have hcov := capThree_jointMark_cover_upper_bound hOr hcapF hbook
        have hpack := capThree_packing_weight_45_23_lower_bound hcapF
        have hpt : ∑ T ∈ F, (23 : ℚ) * coverCharge3 (sortedMult D F T) ≤
            ∑ T ∈ F, (45 : ℚ) * packWeight45 (sortedMult D F T) :=
          Finset.sum_le_sum fun T hTF => by
            have ⟨h1, h2, h3, h4, h5⟩ := sortedMult_bounds' hcapF hbook hTF
            exact coverCharge3_le_fortyFive_twentyThirds_packWeight45 h1 h2 h3 h4 h5
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hpt
        have hq : (23 : ℚ) * (tauSel D F : ℚ) ≤ (45 : ℚ) * (nuSel D F : ℚ) := by linarith
        exact_mod_cast hq
  exact hmain F.card F rfl hcap

/-- **Theorem 1.3 (Full Oriented `MultLeThree` `23τ ≤ 45ν`):**
For EVERY finite oriented graph `D` with `MultLeThree D`:
`23 * tauC3 D ≤ 45 * nuC3 D`. -/
theorem oriented_multLeThree_tuza_45_23 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (hmult : MultLeThree D) :
    23 * tauC3 D ≤ 45 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_multLeThree_sel_tuza_45_23 hOr
    (fun e => by simpa [trisContaining] using hmult e)

/-- **Theorem 1.3 (Arbitrary-Multiplicity 1-Arc-Glued Cap-3 & Width-3 Hierarchy at `23τ ≤ 45ν`):**
For EVERY finite oriented graph `D` and EVERY family `F` in `GluedCapThreeWidthThree D`:
1. Every subfamily `F' ⊆ F` satisfies `23 * tauSel D F' ≤ 45 * nuSel D F'`;
2. Every subfamily `F' ⊆ F` and binary column cost/capacity vector `c : Arc D → {0, 1}` satisfies
   `23 * setTauBin (F'.image (triArcs D)) c ≤ 45 * setNuBin (F'.image (triArcs D)) c`. -/
theorem glued_capThree_and_widthThree_tuza_45_23 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hG : GluedCapThreeWidthThree D F) :
    (∀ F' ⊆ F, 23 * tauSel D F' ≤ 45 * nuSel D F') ∧
    (∀ F' ⊆ F, ∀ c : Arc D → ℕ, (∀ e, c e ≤ 1) →
      23 * setTauBin (F'.image (triArcs D)) c ≤ 45 * setNuBin (F'.image (triArcs D)) c) := by
  have hset : ∀ H ⊆ F.image (triArcs D), 23 * setTau H ≤ 45 * setNu H := by
    induction hG with
    | @capThree F₀ hmult =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      exact oriented_multLeThree_sel_tuza_45_23 hOr (multCap_subset (Finset.filter_subset _ _) hmult)
    | @widthThree F₀ h3 =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      have h43 := widthThree_support_hereditary_four_thirds hOr h3 F' (Finset.filter_subset _ _)
      omega
    | @glue F₁ F₂ _ _ hshare ih1 ih2 =>
      have hne1 : ∀ r ∈ F₁.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hne2 : ∀ r ∈ F₂.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hbi1 : (F₁.image (triArcs D)).biUnion id = usedArcs D F₁ := by ext e; simp [usedArcs]
      have hbi2 : (F₂.image (triArcs D)).biUnion id = usedArcs D F₂ := by ext e; simp [usedArcs]
      have hgl := (hereditary_oneSharedCol_gluing (a := 23) (b := 45) (by omega) (by omega)
        hne1 hne2 (by rw [hbi1, hbi2]; exact hshare) ih1 ih2).1
      intro H hH
      rw [Finset.image_union] at hH
      exact hgl H hH
  refine ⟨fun F' hF' => ?_, fun F' hF' c hc => ?_⟩
  · rw [tauSel_eq_setTau, nuSel_eq_setNu]
    exact hset (F'.image (triArcs D)) (Finset.image_subset_image hF')
  · have hne' : ∀ r ∈ F'.image (triArcs D), r.Nonempty := fun r hr => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
    rw [setTauBin_eq_setTau_filter hne' hc]
    exact hset _ ((@Finset.filter_subset _ (fun r => ∀ e ∈ r, 1 ≤ c e)
      (fun _ => Finset.decidableDforallFinset) _).trans (Finset.image_subset_image hF'))

end CapThreeFortyFiveTwentyThirds

/-! ## Section 4: Theorem 1.4 — Abstract `H₁₀` Non-Orientability Separation (`τ*/ν = 4/3`) -/

section AbstractH10Separation

/-- Ordered triples of the 10-row, 14-column cap-3 abstract §1 linear triple system `H₁₀`. -/
def h10Triple : Fin 10 → Fin 14 × Fin 14 × Fin 14
  | 0 => (0, 7, 10)
  | 1 => (0, 1, 11)
  | 2 => (4, 6, 9)
  | 3 => (2, 9, 10)
  | 4 => (2, 8, 11)
  | 5 => (0, 5, 6)
  | 6 => (6, 8, 12)
  | 7 => (2, 3, 13)
  | 8 => (3, 7, 12)
  | 9 => (1, 3, 4)

/-- Column-set representation of each row of `H₁₀`. -/
def h10Cols (r : Fin 10) : Finset (Fin 14) :=
  let t := h10Triple r
  {t.1, t.2.1, t.2.2}

/-- The 10-row set system `H₁₀` on `Fin 14`. -/
def h10System : Finset (Finset (Fin 14)) :=
  Finset.univ.image h10Cols

/-- The `10 × 14` `{0, 1}` incidence matrix of `H₁₀`. -/
def h10Matrix : Matrix (Fin 10) (Fin 14) ℤ :=
  fun r c => if c ∈ h10Cols r then 1 else 0

private lemma h10Cols_card : ∀ r : Fin 10, (h10Cols r).card = 3 := by decide +kernel

private lemma h10Cols_inj : Function.Injective h10Cols := by
  have h : ∀ r₁ r₂ : Fin 10, h10Cols r₁ = h10Cols r₂ → r₁ = r₂ := by decide +kernel
  exact fun _ _ heq => h _ _ heq

private lemma h10Cols_linear :
    ∀ r₁ r₂ : Fin 10, r₁ ≠ r₂ → (h10Cols r₁ ∩ h10Cols r₂).card ≤ 1 := by
  decide +kernel

private lemma h10Cols_cap3 :
    ∀ c : Fin 14, (Finset.univ.filter fun r : Fin 10 => c ∈ h10Cols r).card ≤ 3 := by
  decide +kernel

private lemma h10Cols_pairwise_common :
    ∀ r₁ r₂ r₃ : Fin 10, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      (h10Cols r₁ ∩ h10Cols r₂).Nonempty →
      (h10Cols r₁ ∩ h10Cols r₃).Nonempty →
      (h10Cols r₂ ∩ h10Cols r₃).Nonempty →
      (h10Cols r₁ ∩ h10Cols r₂ ∩ h10Cols r₃).Nonempty := by
  decide +kernel

private lemma h10Cols_no_six_cycle :
    ∀ r₁ r₂ r₃ : Fin 10, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      ∀ c₁₂ c₁₃ c₂₃ : Fin 14, c₁₂ ≠ c₁₃ → c₁₂ ≠ c₂₃ → c₁₃ ≠ c₂₃ →
        c₁₂ ∈ h10Cols r₁ → c₁₂ ∈ h10Cols r₂ →
        c₁₃ ∈ h10Cols r₁ → c₁₃ ∈ h10Cols r₃ →
        c₂₃ ∈ h10Cols r₂ → c₂₃ ∈ h10Cols r₃ → False := by
  intro r₁ r₂ r₃ h12 h13 h23 c₁₂ c₁₃ c₂₃ hc1 hc2 _ h1a h2a h1b h3b h2c h3c
  obtain ⟨c₀, hc₀⟩ := h10Cols_pairwise_common r₁ r₂ r₃ h12 h13 h23
    ⟨c₁₂, Finset.mem_inter.mpr ⟨h1a, h2a⟩⟩
    ⟨c₁₃, Finset.mem_inter.mpr ⟨h1b, h3b⟩⟩
    ⟨c₂₃, Finset.mem_inter.mpr ⟨h2c, h3c⟩⟩
  have h12_eq : c₀ = c₁₂ := Finset.card_le_one.mp (h10Cols_linear r₁ r₂ h12) c₀
    (Finset.mem_inter.mp hc₀).1 c₁₂ (Finset.mem_inter.mpr ⟨h1a, h2a⟩)
  have h13_eq : c₀ = c₁₃ := Finset.card_le_one.mp (h10Cols_linear r₁ r₃ h13) c₀
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hc₀).1).1,
      (Finset.mem_inter.mp hc₀).2⟩) c₁₃ (Finset.mem_inter.mpr ⟨h1b, h3b⟩)
  exact hc1 (h12_eq.symm.trans h13_eq)

private lemma h10_no_four_packing :
    ∀ r₁ r₂ r₃ r₄ : Fin 10, r₁ < r₂ → r₂ < r₃ → r₃ < r₄ →
      ¬ (Disjoint (h10Cols r₁) (h10Cols r₂) ∧ Disjoint (h10Cols r₁) (h10Cols r₃) ∧
         Disjoint (h10Cols r₁) (h10Cols r₄) ∧ Disjoint (h10Cols r₂) (h10Cols r₃) ∧
         Disjoint (h10Cols r₂) (h10Cols r₄) ∧ Disjoint (h10Cols r₃) (h10Cols r₄)) := by
  decide +kernel

private lemma h10_setNu_eq_three : setNu h10System = 3 := by
  apply le_antisymm
  · obtain ⟨P, hP, hPc⟩ := exists_max_setPacking h10System
    rw [← hPc]
    by_contra hgt
    push Not at hgt
    have h4 : 4 ≤ P.card := by omega
    obtain ⟨S, hSP, hS4⟩ := Finset.exists_subset_card_eq h4
    have hSsub : S ⊆ h10System := hSP.trans hP.1
    let R : Finset (Fin 10) := Finset.univ.filter fun r => h10Cols r ∈ S
    have hRcard : R.card = 4 := by
      have himg : R.image h10Cols = S := by
        ext x; simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hx
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hSsub hx)
          exact ⟨r, hx, rfl⟩
      rw [← hS4, ← himg, Finset.card_image_of_injective R h10Cols_inj]
    let emb : Fin 4 ↪o Fin 10 := R.orderEmbOfFin hRcard
    have hmem : ∀ i : Fin 4, h10Cols (emb i) ∈ P := fun i =>
      hSP (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R hRcard i)).2
    have hlt : ∀ i j : Fin 4, i < j → emb i < emb j := fun _ _ h => emb.lt_iff_lt.mpr h
    have hdisj : ∀ i j : Fin 4, i < j → Disjoint (h10Cols (emb i)) (h10Cols (emb j)) := fun i j hij =>
      hP.2 _ (hmem i) _ (hmem j) fun heq => ne_of_lt (hlt i j hij) (h10Cols_inj heq)
    exact h10_no_four_packing (emb 0) (emb 1) (emb 2) (emb 3)
      (hlt 0 1 (by decide)) (hlt 1 2 (by decide)) (hlt 2 3 (by decide))
      ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
       hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide)⟩
  · let P₃ : Finset (Finset (Fin 14)) := {h10Cols 0, h10Cols 2, h10Cols 4}
    have hP₃ : IsSetPacking h10System P₃ := by
      refine ⟨fun x hx => ?_, fun a ha b hb hne => ?_⟩
      · simp only [P₃, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem h10Cols (Finset.mem_univ _)
      · simp only [P₃, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact (hne rfl).elim | decide +kernel
    have hc3 : P₃.card = 3 := by decide +kernel
    rw [← hc3]
    exact card_le_setNu hP₃

/-- Explicit optimal fractional packing `y` of `H₁₀` of total mass `4` (`1/2` on 8 rows, `0` on
rows `5, 7`). -/
noncomputable def h10FracPacking (r : Fin 10) : ℝ :=
  if r = 5 ∨ r = 7 then 0 else 1 / 2

/-- Explicit optimal 4-column cover `{0, 2, 3, 6}` of `H₁₀`. -/
def h10Cover : Finset (Fin 14) := {0, 2, 3, 6}

private lemma h10_lp_values :
    tauStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    nuStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    setTau h10System = 4 := by
  have hdual : tauStar h10Matrix (fun _ => 1) (fun _ => 1) =
      nuStar h10Matrix (fun _ => 1) (fun _ => 1) :=
    lp_packing_covering_duality
      (fun r c => by dsimp only [h10Matrix]; split_ifs <;> omega)
      (fun _ => 1) (fun _ => 1)
      (fun r _ => ⟨(h10Triple r).1, by simp [h10Matrix, h10Cols]⟩)
  let xCov : Fin 14 → ℝ := fun c => if c ∈ h10Cover then 1 else 0
  have hx_cov : IsFracCover h10Matrix (fun _ => 1) xCov := by
    refine ⟨fun c => by dsimp only [xCov]; split_ifs <;> norm_num, fun r => ?_⟩
    have hex : ∃ c ∈ h10Cover, c ∈ h10Cols r := by
      revert r; decide +kernel
    obtain ⟨c₀, hc₀_cov, hc₀_row⟩ := hex
    have hterm : (h10Matrix r c₀ : ℝ) * xCov c₀ ≤
        ∑ c : Fin 14, (h10Matrix r c : ℝ) * xCov c :=
      Finset.single_le_sum (f := fun c : Fin 14 => (h10Matrix r c : ℝ) * xCov c)
        (fun c _ => mul_nonneg (by dsimp only [h10Matrix]; split_ifs <;> norm_num)
          (by dsimp only [xCov]; split_ifs <;> norm_num))
        (Finset.mem_univ c₀)
    have hval : (h10Matrix r c₀ : ℝ) * xCov c₀ = 1 := by
      simp [h10Matrix, xCov, hc₀_cov, hc₀_row]
    simpa [hval] using hterm
  have hx_sum : ∑ c : Fin 14, ((1 : ℕ) : ℝ) * xCov c = 4 := by
    have hcard : h10Cover.card = 4 := by decide +kernel
    simp only [Nat.cast_one, one_mul, xCov]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; norm_num
  have htau_le4 : tauStar h10Matrix (fun _ => 1) (fun _ => 1) ≤ 4 := by
    have hbdd : BddBelow {v : ℝ | ∃ x : Fin 14 → ℝ,
        IsFracCover h10Matrix (fun _ => 1) x ∧ ∑ c : Fin 14, ((1 : ℕ) : ℝ) * x c = v} :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun c _ => by simpa using hx.1 c⟩
    exact csInf_le hbdd ⟨xCov, hx_cov, hx_sum⟩
  have hy_pak : IsFracPacking h10Matrix (fun _ => 1) h10FracPacking := by
    refine ⟨fun r => by dsimp only [h10FracPacking]; split_ifs <;> norm_num, fun c => ?_⟩
    have hcnt : (Finset.univ.filter fun r : Fin 10 => c ∈ h10Cols r ∧ ¬ (r = 5 ∨ r = 7)).card ≤ 2 := by
      revert c; decide +kernel
    have hsum : ∑ r : Fin 10, (h10Matrix r c : ℝ) * h10FracPacking r =
        ((Finset.univ.filter fun r : Fin 10 => c ∈ h10Cols r ∧ ¬ (r = 5 ∨ r = 7)).card : ℝ) *
          (1 / 2 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [h10Matrix, h10FracPacking]
      split_ifs <;> simp_all
    rw [hsum]
    have hcntR : ((Finset.univ.filter fun r : Fin 10 => c ∈ h10Cols r ∧ ¬ (r = 5 ∨ r = 7)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcnt
    simp only [Nat.cast_one]; linarith
  have hy_sum : ∑ r : Fin 10, ((1 : ℕ) : ℝ) * h10FracPacking r = 4 := by
    have hcnt : (Finset.univ.filter fun r : Fin 10 => ¬ (r = 5 ∨ r = 7)).card = 8 := by
      decide +kernel
    simp only [Nat.cast_one, one_mul]
    have heq : ∑ r : Fin 10, h10FracPacking r =
        ((Finset.univ.filter fun r : Fin 10 => ¬ (r = 5 ∨ r = 7)).card : ℝ) * (1 / 2 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [h10FracPacking]; split_ifs <;> simp_all
    rw [heq, hcnt]; norm_num
  have hnu_ge4 : 4 ≤ nuStar h10Matrix (fun _ => 1) (fun _ => 1) := by
    have hbdd : BddAbove {v : ℝ | ∃ y : Fin 10 → ℝ,
        IsFracPacking h10Matrix (fun _ => 1) y ∧ ∑ r : Fin 10, ((1 : ℕ) : ℝ) * y r = v} :=
      ⟨4, by
        rintro _ ⟨y, hy, rfl⟩
        exact (weak_packing_covering_le hx_cov hy).trans (le_of_eq hx_sum)⟩
    exact le_csSup hbdd ⟨h10FracPacking, hy_pak, hy_sum⟩
  have htauStar_eq : tauStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 := by linarith
  have hnuStar_eq : nuStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 := by linarith
  have hsetTau_eq : setTau h10System = 4 := by
    apply le_antisymm
    · have hcov : IsSetCover h10System h10Cover := by
        intro s hs
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
        revert r; decide +kernel
      have hc4 : h10Cover.card = 4 := by decide +kernel
      exact (setTau_le_card hcov).trans (le_of_eq hc4)
    · have hne : ∀ s ∈ h10System, s.Nonempty := fun s hs => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.card_pos.mp (by rw [h10Cols_card r]; omega)
      obtain ⟨C, hC, hCc⟩ := exists_min_setCover hne
      let xC : Fin 14 → ℝ := fun c => if c ∈ C then 1 else 0
      have hxC_cov : IsFracCover h10Matrix (fun _ => 1) xC := by
        refine ⟨fun c => by dsimp only [xC]; split_ifs <;> norm_num, fun r => ?_⟩
        obtain ⟨c₀, hc₀C, hc₀r⟩ := hC (h10Cols r) (Finset.mem_image_of_mem h10Cols (Finset.mem_univ r))
        have hterm : (h10Matrix r c₀ : ℝ) * xC c₀ ≤ ∑ c : Fin 14, (h10Matrix r c : ℝ) * xC c :=
          Finset.single_le_sum (f := fun c : Fin 14 => (h10Matrix r c : ℝ) * xC c)
            (fun c _ => mul_nonneg (by dsimp only [h10Matrix]; split_ifs <;> norm_num)
              (by dsimp only [xC]; split_ifs <;> norm_num))
            (Finset.mem_univ c₀)
        have hval : (h10Matrix r c₀ : ℝ) * xC c₀ = 1 := by simp [h10Matrix, xC, hc₀C, hc₀r]
        simpa [hval] using hterm
      have hxC_sum : ∑ c : Fin 14, ((1 : ℕ) : ℝ) * xC c = (C.card : ℝ) := by
        simp only [Nat.cast_one, one_mul, xC]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      have h4_le : (4 : ℝ) ≤ (C.card : ℝ) := by
        rw [← hy_sum, ← hxC_sum]
        exact weak_packing_covering_le hxC_cov hy_pak
      have h4_nat : 4 ≤ C.card := by exact_mod_cast h4_le
      omega
  exact ⟨htauStar_eq, hnuStar_eq, hsetTau_eq⟩

/-! ### Depth-3 Endpoint-Equality Reachability Certificate Across All `2^10` Cyclic Orientations -/

/-- Endpoint-incidence equality edges of row `r` under cyclic orientation bit `rev : Bool`. -/
def rowEqEdges (r : Fin 10) (rev : Bool) : List (ℕ × ℕ) :=
  let t := h10Triple r
  let a := t.1.1
  let b := if rev then t.2.2.1 else t.2.1.1
  let c := if rev then t.2.1.1 else t.2.2.1
  [(2 * a + 1, 2 * b), (2 * b + 1, 2 * c), (2 * c + 1, 2 * a)]

/-- All `18` endpoint-equality edges generated by the 6-row obstruction core `(0..5)` under
orientation bitmask `mask : Fin 64`. -/
def core6Edges (mask : Fin 64) : List (ℕ × ℕ) :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 10)).flatMap fun r =>
    rowEqEdges r (Nat.testBit mask.1 r.1)

/-- Immediate neighbors of endpoint `u` in undirected equality graph `edges`. -/
def eqNbrs (edges : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  edges.flatMap fun p =>
    (if p.1 == u then [p.2] else []) ++ (if p.2 == u then [p.1] else [])

/-- Depth-`n` reachability list from starting endpoints `S` in `edges`. -/
def reachList (edges : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0, S => S
  | n + 1, S => reachList edges n (S ++ S.flatMap (eqNbrs edges))

/-- Soundness of `reachList`: every endpoint reachable from `s` evaluates to the same vertex
`ep x = ep s` under any endpoint valuation `ep` respecting `edges`. -/
lemma reachList_sound {V : Type*} (edges : List (ℕ × ℕ)) (ep : ℕ → V)
    (h : ∀ p ∈ edges, ep p.1 = ep p.2) (s : ℕ) :
    ∀ (n : ℕ) (S : List ℕ), (∀ u ∈ S, ep u = ep s) →
      ∀ x ∈ reachList edges n S, ep x = ep s := by
  intro n
  induction n with
  | zero => intro S hS x hx; exact hS x hx
  | succ n ih =>
    intro S hS x hx
    refine ih _ (fun u hu => ?_) x hx
    simp only [List.mem_append, List.mem_flatMap, eqNbrs] at hu
    rcases hu with hu | ⟨v, hvS, p, hpE, hup⟩
    · exact hS u hu
    · rcases hup with h1 | h2
      · by_cases hpe : p.1 == v
        · simp only [hpe, ↓reduceIte, List.mem_singleton] at h1
          have hpv : p.1 = v := beq_iff_eq.mp hpe
          rw [h1, ← h p hpE, hpv, hS v hvS]
        · simp [hpe] at h1
      · by_cases hpe : p.2 == v
        · simp only [hpe, ↓reduceIte, List.mem_singleton] at h2
          have hpv : p.2 = v := beq_iff_eq.mp hpe
          rw [h2, h p hpE, hpv, hS v hvS]
        · simp [hpe] at h2

/-- The 11 columns used by rows `0..5` of `H₁₀`. -/
def core6Cols : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Depth-3 refutation test for orientation `mask : Fin 64` of the 6-row obstruction core:
detects a forced loop, duplicate arc, or antiparallel digon. -/
def refutesCore6 (mask : Fin 64) : Bool :=
  let es := core6Edges mask
  core6Cols.any (fun c => (2 * c + 1) ∈ reachList es 3 [2 * c]) ||
  core6Cols.any (fun c1 =>
    let r0 := reachList es 3 [2 * c1]
    let r1 := reachList es 3 [2 * c1 + 1]
    core6Cols.any fun c2 =>
      (c1 != c2 && (2 * c2 ∈ r0) && (2 * c2 + 1 ∈ r1)) ||
      ((2 * c2 + 1 ∈ r0) && (2 * c2 ∈ r1)))

/-- Pure-kernel certification that every one of the `2^6 = 64` cyclic orientations of the 6-row
core (and hence every one of all `2^10 = 1024` cyclic orientations of `H₁₀`) forces a loop,
duplicate arc, or digon! -/
theorem h10_all_orientations_refuted :
    (∀ mask : Fin 64, refutesCore6 mask = true) ∧
    (∀ mask10 : Fin 1024, refutesCore6 ⟨mask10.1 % 64, Nat.mod_lt _ (by omega)⟩ = true) := by
  have h64 : ∀ mask : Fin 64, refutesCore6 mask = true := by decide +kernel
  exact ⟨h64, fun mask10 => h64 ⟨mask10.1 % 64, Nat.mod_lt _ (by omega)⟩⟩

/-- In any directed triangle `T`, three pairwise distinct arcs `e_a, e_b, e_c` of `T` satisfy
one of the two cyclic head-to-tail orientations. -/
private lemma dirTri_three_arcs_cyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {T : DirTri D} {ea eb ec : Arc D}
    (hab : ea ≠ eb) (hac : ea ≠ ec) (hbc : eb ≠ ec)
    (ha : triHasArc D T ea) (hb : triHasArc D T eb) (hc : triHasArc D T ec) :
    (ea.1.2 = eb.1.1 ∧ eb.1.2 = ec.1.1 ∧ ec.1.2 = ea.1.1) ∨
    (ea.1.2 = ec.1.1 ∧ ec.1.2 = eb.1.1 ∧ eb.1.2 = ea.1.1) := by
  have hvab : ea.1 ≠ eb.1 := fun h => hab (Subtype.ext h)
  have hvac : ea.1 ≠ ec.1 := fun h => hac (Subtype.ext h)
  have hvbc : eb.1 ≠ ec.1 := fun h => hbc (Subtype.ext h)
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
  all_goals first
    | exact (hvab (ha.trans hb.symm)).elim
    | exact (hvac (ha.trans hc.symm)).elim
    | exact (hvbc (hb.trans hc.symm)).elim
    | (left; rw [ha, hb, hc]; exact ⟨rfl, rfl, rfl⟩)
    | (right; rw [ha, hb, hc]; exact ⟨rfl, rfl, rfl⟩)

/-- **Theorem 1.4 (Abstract `H₁₀` Non-Orientability Separation — Carbon #6 §1.4):**
`H₁₀` is a 10-row, 14-column cap-3 abstract §1 linear triple system (3 columns/row, pairwise
intersection `≤ 1`, column multiplicity `≤ 3`, zero incidence 6-cycles) attaining
`ν(H₁₀) = 3`, `τ(H₁₀) = 4`, `τ*(H₁₀) = ν*(H₁₀) = 4` (`τ*/ν = 4/3 > 5/4`),
yet has ZERO embeddings into any finite oriented graph across all `2^10` cyclic orientations! -/
theorem abstract_H10_four_thirds_non_orientable :
    (h10System.card = 10) ∧
    (∀ r : Fin 10, (h10Cols r).card = 3) ∧
    (∀ r₁ r₂ : Fin 10, r₁ ≠ r₂ → (h10Cols r₁ ∩ h10Cols r₂).card ≤ 1) ∧
    (∀ c : Fin 14, colMult h10Cols Finset.univ c ≤ 3) ∧
    (∀ r₁ r₂ r₃ : Fin 10, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      ∀ c₁₂ c₁₃ c₂₃ : Fin 14, c₁₂ ≠ c₁₃ → c₁₂ ≠ c₂₃ → c₁₃ ≠ c₂₃ →
        c₁₂ ∈ h10Cols r₁ → c₁₂ ∈ h10Cols r₂ →
        c₁₃ ∈ h10Cols r₁ → c₁₃ ∈ h10Cols r₃ →
        c₂₃ ∈ h10Cols r₂ → c₂₃ ∈ h10Cols r₃ → False) ∧
    setNu h10System = 3 ∧
    setTau h10System = 4 ∧
    tauStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    nuStar h10Matrix (fun _ => 1) (fun _ => 1) = 4 ∧
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Digraph V), D.IsOriented →
      ¬ ∃ (fArc : Fin 14 → Arc D) (fTri : Fin 10 → DirTri D),
        Function.Injective fArc ∧ Function.Injective fTri ∧
        ∀ r : Fin 10, ∀ c : Fin 14, c ∈ h10Cols r ↔ triHasArc D (fTri r) (fArc c)) := by
  have hcard10 : h10System.card = 10 := by
    rw [h10System, Finset.card_image_of_injective _ h10Cols_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨htauS, hnuS, htau⟩ := h10_lp_values
  refine ⟨hcard10, h10Cols_card, h10Cols_linear, h10Cols_cap3, h10Cols_no_six_cycle,
    h10_setNu_eq_three, htau, htauS, hnuS, ?_⟩
  intro V _ _ D hOr ⟨fArc, fTri, hfArc_inj, _, hinc⟩
  have hVne : Nonempty V := ⟨(fArc 0).1.1⟩
  let v₀ : V := Classical.arbitrary V
  -- Endpoint valuation `ep : ℕ → V` sending `2*c ↦ (fArc c).src`, `2*c+1 ↦ (fArc c).tgt`.
  let ep : ℕ → V := fun n =>
    if h : n / 2 < 14 then
      if n % 2 = 0 then (fArc ⟨n / 2, h⟩).1.1 else (fArc ⟨n / 2, h⟩).1.2
    else v₀
  have hep_src : ∀ (c : ℕ) (hc : c < 14), ep (2 * c) = (fArc ⟨c, hc⟩).1.1 := fun c hc => by
    have hdiv : (2 * c) / 2 = c := by omega
    have hmod : (2 * c) % 2 = 0 := by omega
    dsimp only [ep]; simp [hdiv, hmod, hc]
  have hep_tgt : ∀ (c : ℕ) (hc : c < 14), ep (2 * c + 1) = (fArc ⟨c, hc⟩).1.2 := fun c hc => by
    have hdiv : (2 * c + 1) / 2 = c := by omega
    have hmod : (2 * c + 1) % 2 = 1 := by omega
    dsimp only [ep]; simp [hdiv, hmod, hc]
  -- Extract cyclic orientation bit `b r : Bool` for each row `r : Fin 10`.
  have hrow_bit : ∀ r : Fin 10, ∃ rev : Bool, ∀ p ∈ rowEqEdges r rev, ep p.1 = ep p.2 := by
    intro r
    have hdistinct : (h10Triple r).1 ≠ (h10Triple r).2.1 ∧
        (h10Triple r).1 ≠ (h10Triple r).2.2 ∧ (h10Triple r).2.1 ≠ (h10Triple r).2.2 := by
      revert r; decide +kernel
    let a := (h10Triple r).1
    let b := (h10Triple r).2.1
    let c := (h10Triple r).2.2
    have ha : triHasArc D (fTri r) (fArc a) := (hinc r a).mp (by simp [h10Cols, a])
    have hb : triHasArc D (fTri r) (fArc b) := (hinc r b).mp (by simp [h10Cols, b])
    have hc : triHasArc D (fTri r) (fArc c) := (hinc r c).mp (by simp [h10Cols, c])
    have hcyc := dirTri_three_arcs_cyclic
      (fun h => hdistinct.1 (hfArc_inj h))
      (fun h => hdistinct.2.1 (hfArc_inj h))
      (fun h => hdistinct.2.2 (hfArc_inj h)) ha hb hc
    rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨false, fun p hp => ?_⟩
      simp only [rowEqEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hep_tgt _ a.2, hep_src _ b.2]; exact h1
      · rw [hep_tgt _ b.2, hep_src _ c.2]; exact h2
      · rw [hep_tgt _ c.2, hep_src _ a.2]; exact h3
    · refine ⟨true, fun p hp => ?_⟩
      simp only [rowEqEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hep_tgt _ a.2, hep_src _ c.2]; exact h1
      · rw [hep_tgt _ c.2, hep_src _ b.2]; exact h2
      · rw [hep_tgt _ b.2, hep_src _ a.2]; exact h3
  choose rev hrev using hrow_bit
  -- Pack the 6 bits `rev 0..5` into `mask : Fin 64`.
  let bitVal (i : Fin 6) : ℕ := if rev ⟨i.1, by omega⟩ then 2 ^ i.1 else 0
  let mNat : ℕ := bitVal 0 + bitVal 1 + bitVal 2 + bitVal 3 + bitVal 4 + bitVal 5
  have hm_lt : mNat < 64 := by
    have h0 : bitVal 0 ≤ 1 := by dsimp only [bitVal]; split_ifs <;> norm_num
    have h1 : bitVal 1 ≤ 2 := by dsimp only [bitVal]; split_ifs <;> norm_num
    have h2 : bitVal 2 ≤ 4 := by dsimp only [bitVal]; split_ifs <;> norm_num
    have h3 : bitVal 3 ≤ 8 := by dsimp only [bitVal]; split_ifs <;> norm_num
    have h4 : bitVal 4 ≤ 16 := by dsimp only [bitVal]; split_ifs <;> norm_num
    have h5 : bitVal 5 ≤ 32 := by dsimp only [bitVal]; split_ifs <;> norm_num
    dsimp only [mNat]; omega
  let mask : Fin 64 := ⟨mNat, hm_lt⟩
  have hbit_eq : ∀ r ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 10)),
      Nat.testBit mask.1 r.1 = rev r := by
    intro r hr
    have hbits_all : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
        Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) i.1 =
          match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
      decide +kernel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 0
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 1
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 2
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 3
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 4
    · exact hbits_all (rev 0) (rev 1) (rev 2) (rev 3) (rev 4) (rev 5) 5
  have hedges_ok : ∀ p ∈ core6Edges mask, ep p.1 = ep p.2 := by
    intro p hp
    simp only [core6Edges, List.mem_flatMap] at hp
    obtain ⟨r, hr, hp_r⟩ := hp
    rw [hbit_eq r hr] at hp_r
    exact hrev r p hp_r
  have hcol_lt14 : ∀ c ∈ core6Cols, c < 14 := by decide +kernel
  -- Apply the kernel-certified refutation `h10_all_orientations_refuted.1 mask`!
  have href := h10_all_orientations_refuted.1 mask
  simp only [refutesCore6, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne] at href
  rcases href with ⟨c, hc, hloop⟩ | ⟨c1, hc1, c2, hc2, ⟨⟨hne, h00⟩, h11⟩ | ⟨h01, h10⟩⟩
  · have hlt := hcol_lt14 c hc
    have heq := reachList_sound (core6Edges mask) ep hedges_ok (2 * c) 3 [2 * c]
      (fun u hu => by simp at hu; rw [hu]) (2 * c + 1) hloop
    rw [hep_tgt c hlt, hep_src c hlt] at heq
    have hadj := (fArc ⟨c, hlt⟩).2
    rw [heq] at hadj
    exact D.loopless _ hadj
  · have hlt1 := hcol_lt14 c1 hc1
    have hlt2 := hcol_lt14 c2 hc2
    have hs := reachList_sound (core6Edges mask) ep hedges_ok (2 * c1) 3 [2 * c1]
      (fun u hu => by simp at hu; rw [hu]) (2 * c2) h00
    have ht := reachList_sound (core6Edges mask) ep hedges_ok (2 * c1 + 1) 3 [2 * c1 + 1]
      (fun u hu => by simp at hu; rw [hu]) (2 * c2 + 1) h11
    rw [hep_src c2 hlt2, hep_src c1 hlt1] at hs
    rw [hep_tgt c2 hlt2, hep_tgt c1 hlt1] at ht
    have hf_eq : fArc ⟨c2, hlt2⟩ = fArc ⟨c1, hlt1⟩ := Subtype.ext (Prod.ext hs ht)
    have hc_eq : c2 = c1 := congrArg Fin.val (hfArc_inj hf_eq)
    exact hne hc_eq.symm
  · have hlt1 := hcol_lt14 c1 hc1
    have hlt2 := hcol_lt14 c2 hc2
    have hs := reachList_sound (core6Edges mask) ep hedges_ok (2 * c1) 3 [2 * c1]
      (fun u hu => by simp at hu; rw [hu]) (2 * c2 + 1) h01
    have ht := reachList_sound (core6Edges mask) ep hedges_ok (2 * c1 + 1) 3 [2 * c1 + 1]
      (fun u hu => by simp at hu; rw [hu]) (2 * c2) h10
    rw [hep_tgt c2 hlt2, hep_src c1 hlt1] at hs
    rw [hep_src c2 hlt2, hep_tgt c1 hlt1] at ht
    have ha1 := (fArc ⟨c1, hlt1⟩).2
    have ha2 := (fArc ⟨c2, hlt2⟩).2
    rw [ht, hs] at ha2
    exact hOr _ _ ha1 ha2

end AbstractH10Separation

end DATG.Targets.Tuza.PotentialRoundingFortyTwo
