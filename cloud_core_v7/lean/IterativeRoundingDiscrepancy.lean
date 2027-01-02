/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# IterativeRoundingDiscrepancy — DATG Core v7 Pillar 5 (`P5-ROUND-DISC`)

Standalone, pure-Mathlib Lean 4.35.0 formalization of the four deterministic/structural rounding
and hypergraph augmentation engines of Directed Arithmetic Tensor Geometry (DATG):

1. **Part A — Beck–Fiala Linear-Algebraic Discrepancy & Strict `< 2Δ - 1` Multicolor Rounding:**
   - Sign-guided column-sparse matrix Beck–Fiala rounding (`matrix_beck_fiala_rounding`) with zero
     linear cost loss and strict discrepancy `< Δ · max |A|`.
   - Classical `{-1, +1}` Beck–Fiala discrepancy (`hypergraph_beck_fiala_pm1`) with `≤ 2Δ - 1`,
     even-cardinality tightening `≤ 2Δ - 2`, and balanced class size `|σ⁻¹(+1)| ≤ ⌊|V|/2⌋`.
   - Exact `< 2Δ - 1` multicolor Beck–Fiala rounding (`multicolor_beck_fiala_rounding`) for all
     `k ≥ 2`, using the Case-2 linear-functional rank-deficiency lemma
     (`multicolor_case2_rank_deficiency`), plus cross-target corollaries for `NL`
     (`beck_fiala_property_B_of_girth`), `Woodall` (`beck_fiala_k_disjoint_transversals`), and
     `Tuza` / `ES` (`beck_fiala_zero_loss_cover`).
2. **Part B — Lau–Ravi–Singh Iterative LP Rounding:**
   - Basic-solution sparsity double-counting (`basic_solution_sparsity_double_count`,
     `basic_solution_sparsity_dichotomy`).
   - Sharp laminar family cardinality bound (`laminar_card_le_two_mul_union_sub_maximal`,
     `laminar_card_le_two_mul_card_sub_one`).
   - Five-line algebraic token-charging proof of Jain's `1/2`-theorem
     (`jain_laminar_cut_half_theorem`).
   - Eight-line all-`r` (`r ≥ 2`) Singh–Lau token-charging theorem
     (`singh_lau_r_uniform_token_charging`), specializing to `r = 2` additive-`+1`
     (`singh_lau_additive_one`), `r = 3` `Tuza` additive-`+2` (`singh_lau_tuza_additive_two`),
     and laminar directed-cut integrality for `Woodall` (`laminar_directed_cut_integrality`).
3. **Part C — Negatively-Correlated Pipage / Pair-Swap Rounding:**
   - Pure algebraic swap convexity/concavity identity (`pipage_algebraic_convex_step`).
   - Deterministic partition-polytope rounding (`pipage_partition_deterministic`) and pair-concavity
     / pair-convexity certifications for all four canonical potentials (hyperedge miss,
     monochromatic hyperedges, pairwise conflict, submodular coverage / multilinear extension).
   - Finite-support randomized pair-swap rounding (`pipage_randomized_negative_dependence`) with
     exact marginals, exact block sums, two-sided negative cylinder dependence, and pure-polynomial
     MGF domination.
4. **Part D — Elementary All-`r`, All-`L` Hurkens–Schrijver Hypergraph Augmentation:**
   - Disjoint-Tree Forest-Hall Lemma on BFS distance layers of `H₂ = (B, A₂)`
     (`hurkens_schrijver_forest_hall_lemma`).
   - Exact closed-form bipartite and hypergraph packing ratio bounds
     (`hurkens_schrijver_bipartite_bound`, `hurkens_schrijver_hypergraph_packing`) for all `r ≥ 3`
     and all `p = L + 1 ≥ 1`, with explicit `r = 3` corollaries (`3`, `2`, `9/5`, `5/3`, `21/13`)
     for `Tuza` & `BT` (`hurkens_schrijver_r3_corollaries`,
     `hurkens_schrijver_r3_packing_ladder`).
-/

namespace DATG.Core.IterativeRoundingDiscrepancy

open Finset
open scoped BigOperators

/-! ## Part A: Beck–Fiala Linear-Algebraic Discrepancy & Multicolor Rounding -/

open Classical in
/-- The set of strictly fractional ("floating") coordinates of `x : α → ℝ` in `(0, 1)`. -/
noncomputable def floatingSet {α : Type*} [Fintype α] (x : α → ℝ) : Finset α :=
  Finset.univ.filter fun a => 0 < x a ∧ x a < 1

private lemma exists_ne_zero_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (hcard : Fintype.card β < Fintype.card α) :
    ∃ d : α → ℝ, d ≠ 0 ∧ T d = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (β → ℝ) :=
    Submodule.finrank_le (LinearMap.range T)
  rw [Module.finrank_fintype_fun_eq_card ℝ] at h1 h2
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨d, hd_ne, LinearMap.mem_ker.mp hd_mem⟩

/-- Case-2 linear-functional rank-deficiency lemma: if `T : (α → ℝ) →ₗ[ℝ] (β → ℝ)` maps between
spaces of equal finite dimension and its range is annihilated by a nonzero linear functional `Λ`,
then `T` has a nontrivial kernel vector. -/
theorem multicolor_case2_rank_deficiency {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (hcard : Fintype.card β = Fintype.card α)
    (Λ : (β → ℝ) →ₗ[ℝ] ℝ) (hΛ_ne : Λ ≠ 0) (hann : ∀ d, Λ (T d) = 0) :
    ∃ d : α → ℝ, d ≠ 0 ∧ T d = 0 := by
  have hle : LinearMap.range T ≤ LinearMap.ker Λ := by
    rintro y ⟨d, rfl⟩
    exact LinearMap.mem_ker.mpr (hann d)
  have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (LinearMap.ker Λ) :=
    Submodule.finrank_mono hle
  have hΛ_rk := LinearMap.finrank_range_add_finrank_ker Λ
  rw [Module.finrank_fintype_fun_eq_card ℝ] at hΛ_rk
  have hΛ_range_pos : 0 < Module.finrank ℝ (LinearMap.range Λ) := by
    refine Nat.pos_of_ne_zero fun h0 => hΛ_ne ?_
    have hbot : LinearMap.range Λ = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine LinearMap.ext fun y => ?_
    have hy : Λ y ∈ LinearMap.range Λ := LinearMap.mem_range_self Λ y
    rw [hbot, Submodule.mem_bot] at hy
    exact hy
  have hT_rk := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fintype_fun_eq_card ℝ] at hT_rk
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨d, hd_ne, LinearMap.mem_ker.mp hd_mem⟩

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.multicolor_case2_rank_deficiency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multicolor_case2_rank_deficiency

private lemma box_step_exists {α : Type*} [Fintype α]
    (x : α → ℝ) (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (c : α → ℝ)
    (d : α → ℝ) (hd_ne : d ≠ 0) (hd_supp : ∀ a, a ∉ floatingSet x → d a = 0) :
    ∃ s : ℝ,
      (∀ a, 0 ≤ x a + s * d a ∧ x a + s * d a ≤ 1) ∧
      (∀ a, a ∉ floatingSet x → x a + s * d a = x a) ∧
      (floatingSet (fun a => x a + s * d a)).card < (floatingSet x).card ∧
      (∑ a, c a * (x a + s * d a) ≤ ∑ a, c a * x a) := by
  classical
  let sign : ℝ := if ∑ a, c a * d a ≤ 0 then 1 else -1
  let d' : α → ℝ := fun a => sign * d a
  have hsign_ne : sign ≠ 0 := by
    dsimp [sign]
    split_ifs <;> norm_num
  have hd'_ne : d' ≠ 0 := by
    intro h
    apply hd_ne
    funext a
    have ha := congrFun h a
    dsimp [d'] at ha
    exact (mul_eq_zero.mp ha).resolve_left hsign_ne
  have hd'_supp : ∀ a, a ∉ floatingSet x → d' a = 0 := fun a ha => by
    simp [d', hd_supp a ha]
  have hcost_le : ∑ a, c a * d' a ≤ 0 := by
    have hmul : ∑ a, c a * d' a = sign * ∑ a, c a * d a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [d']
      ring
    rw [hmul]
    dsimp [sign]
    split_ifs with h <;> linarith
  let K : Finset α := Finset.univ.filter fun a => d' a ≠ 0
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hd'_ne
    funext a
    by_contra hne
    have : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    rw [hempty] at this
    exact Finset.notMem_empty a this
  let step : α → ℝ := fun a => if 0 < d' a then (1 - x a) / d' a else (-x a) / d' a
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := K.exists_min_image step hK_ne
  let t : ℝ := step a₀
  have hstep_pos : ∀ a ∈ K, 0 < step a := by
    intro a ha
    have hda : d' a ≠ 0 := (Finset.mem_filter.mp ha).2
    have haF : a ∈ floatingSet x := by
      by_contra hnot
      exact hda (hd'_supp a hnot)
    have hxa : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
    dsimp [step]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : d' a < 0 := lt_of_le_of_ne (not_lt.mp hpos) hda
      exact div_pos_of_neg_of_neg (by linarith) hneg
  have ht_pos : 0 < t := hstep_pos a₀ ha₀_mem
  refine ⟨t * sign, ?_, ?_, ?_, ?_⟩
  · intro a
    have heq : x a + t * sign * d a = x a + t * d' a := by dsimp [d']; ring
    rw [heq]
    by_cases hda : d' a = 0
    · simp [hda, hx a]
    · have haK : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hda⟩
      have ht_le : t ≤ step a := ha₀_min a haK
      have hxa := hx a
      by_cases hpos : 0 < d' a
      · have hle : t * d' a ≤ 1 - x a := by
          have hs : step a = (1 - x a) / d' a := by simp [step, hpos]
          rw [hs] at ht_le
          exact (le_div_iff₀ hpos).mp ht_le
        constructor <;> nlinarith
      · have hneg : d' a < 0 := lt_of_le_of_ne (not_lt.mp hpos) hda
        have hle : -x a ≤ t * d' a := by
          have hs : step a = (-x a) / d' a := by simp [step, hpos]
          rw [hs] at ht_le
          exact (le_div_iff_of_neg hneg).mp ht_le
        constructor <;> nlinarith
  · intro a ha
    have hda : d a = 0 := hd_supp a ha
    simp [hda]
  · have hsub : floatingSet (fun a => x a + t * sign * d a) ⊆ (floatingSet x).erase a₀ := by
      intro a ha
      have ha_flt := (Finset.mem_filter.mp ha).2
      have ha_ne : a ≠ a₀ := by
        intro heq_a
        rw [heq_a] at ha_flt
        dsimp only at ha_flt
        have hda₀ : d' a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
        have hval : x a₀ + t * sign * d a₀ = x a₀ + t * d' a₀ := by dsimp [d']; ring
        rw [hval] at ha_flt
        dsimp [t, step] at ha_flt
        split_ifs at ha_flt with hpos
        · have h1 : (1 - x a₀) / d' a₀ * d' a₀ = 1 - x a₀ := div_mul_cancel₀ _ hda₀
          linarith
        · have h0 : (-x a₀) / d' a₀ * d' a₀ = -x a₀ := div_mul_cancel₀ _ hda₀
          linarith
      have ha_in : a ∈ floatingSet x := by
        by_contra hnot
        have hda : d a = 0 := hd_supp a hnot
        simp only [hda, mul_zero, add_zero] at ha_flt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_flt⟩)
      exact Finset.mem_erase.mpr ⟨ha_ne, ha_in⟩
    have ha₀_flt : a₀ ∈ floatingSet x := by
      by_contra hnot
      exact (Finset.mem_filter.mp ha₀_mem).2 (hd'_supp a₀ hnot)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha₀_flt)
  · have hsum :
        ∑ a, c a * (x a + t * sign * d a) =
          (∑ a, c a * x a) + t * (∑ a, c a * d' a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [d']
      ring
    rw [hsum]
    nlinarith

open Classical in
/-- **Theorem A1 (`matrix_beck_fiala_rounding`)**: Sign-guided column-sparse Matrix Beck–Fiala
rounding with zero linear objective loss and strict additive discrepancy `< Δ · M`. -/
theorem matrix_beck_fiala_rounding {V I : Type*} [Fintype V] [Fintype I]
    (A : I → V → ℝ) (Δ : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun i : I => A i v ≠ 0).card ≤ Δ)
    (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1) (c : V → ℝ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∑ v, c v * χ v ≤ ∑ v, c v * x₀ v) ∧
      (∀ i : I, ∀ M : ℝ, (∀ v, |A i v| ≤ M) →
        (∑ v, A i v * (χ v - x₀ v) = 0) ∨
        |∑ v, A i v * (χ v - x₀ v)| < (Δ : ℝ) * M) := by
  classical
  have hstrong :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n → (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
          (∀ v, v ∉ floatingSet x → χ v = x v) ∧
          (∑ v, c v * χ v ≤ ∑ v, c v * x v) ∧
          (∀ i : I, ∀ M : ℝ, (∀ v, |A i v| ≤ M) →
            let Si := (floatingSet x).filter fun v => A i v ≠ 0
            (Si.card = 0 ∧ ∑ v, A i v * (χ v - x v) = 0) ∨
            (0 < Si.card ∧ |∑ v, A i v * (χ v - x v)| < ((min Si.card Δ : ℕ) : ℝ) * M)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx
      by_cases hF : (floatingSet x).card = 0
      · refine ⟨x, ?_, fun _ _ => rfl, le_rfl, ?_⟩
        · intro v
          have hv : v ∉ floatingSet x := by
            rw [Finset.card_eq_zero] at hF
            rw [hF]
            exact Finset.notMem_empty v
          have hxv := hx v
          simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hv
          by_cases h0 : x v = 0
          · exact Or.inl h0
          · right
            have hpos : 0 < x v := lt_of_le_of_ne hxv.1 (Ne.symm h0)
            linarith [hv hpos]
        · intro i M _
          left
          rw [Finset.card_eq_zero] at hF
          simp [hF]
      · let F := floatingSet x
        have hF_pos : 0 < F.card := Nat.pos_of_ne_zero hF
        let B : Finset I := Finset.univ.filter fun i : I =>
          Δ < (F.filter fun v => A i v ≠ 0).card
        have hB_lt_F : B.card < F.card := by
          have hlow : (Δ + 1) * B.card ≤ ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card := by
            have h1 : B.card • (Δ + 1) ≤ ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card :=
              Finset.card_nsmul_le_sum B _ (Δ + 1) fun i hi =>
                (Finset.mem_filter.mp hi).2
            simpa [smul_eq_mul, mul_comm] using h1
          have hswap :
              ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card =
                ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          have hup : ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card ≤ Δ * F.card := by
            calc
              ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card
                  ≤ ∑ v ∈ F, (Finset.univ.filter fun i : I => A i v ≠ 0).card :=
                    Finset.sum_le_sum fun v _ =>
                      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
              _ ≤ ∑ _v ∈ F, Δ := Finset.sum_le_sum fun v _ => hdeg v
              _ = Δ * F.card := by simp [mul_comm]
          have hstrict : (Δ + 1) * B.card < (Δ + 1) * F.card := by nlinarith
          exact Nat.lt_of_mul_lt_mul_left hstrict
        let T : ({v : V // v ∈ F} → ℝ) →ₗ[ℝ] ({i : I // i ∈ B} → ℝ) :=
          { toFun := fun d i => ∑ v : {v : V // v ∈ F}, A i.1 v.1 * d v
            map_add' := fun d₁ d₂ => by
              funext i
              simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r d => by
              funext i
              simp [Finset.mul_sum, mul_left_comm] }
        have hcard_lt : Fintype.card {i : I // i ∈ B} < Fintype.card {v : V // v ∈ F} := by
          simpa [Fintype.card_coe] using hB_lt_F
        obtain ⟨d₀, hd₀_ne, hd₀_ker⟩ := exists_ne_zero_ker_of_card_lt T hcard_lt
        let d : V → ℝ := fun v => if hv : v ∈ F then d₀ ⟨v, hv⟩ else 0
        have hd_ne : d ≠ 0 := by
          intro h
          apply hd₀_ne
          funext v
          have hv := congrFun h v.1
          simpa [d, v.2] using hv
        have hd_supp : ∀ v, v ∉ F → d v = 0 := fun v hv =>
          dite_eq_right_iff.mpr fun h => absurd h hv
        obtain ⟨s, hx'_box, hx'_frz, hx'_card, hx'_cost⟩ := box_step_exists x hx c d hd_ne hd_supp
        let x' : V → ℝ := fun v => x v + s * d v
        have hx'_lt : (floatingSet x').card < n := by rw [← hcard]; exact hx'_card
        obtain ⟨χ, hχ_bin, hχ_frz, hχ_cost, hχ_disc⟩ := ih _ hx'_lt x' rfl hx'_box
        refine ⟨χ, hχ_bin, ?_, le_trans hχ_cost hx'_cost, ?_⟩
        · intro v hv
          have hv' : v ∉ floatingSet x' := by
            intro hmem
            have h1 := (Finset.mem_filter.mp hmem).2
            dsimp only [x'] at h1
            rw [hx'_frz v hv] at h1
            exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
          rw [hχ_frz v hv']
          exact hx'_frz v hv
        · intro i M hM
          let Si := (floatingSet x).filter fun v => A i v ≠ 0
          change (Si.card = 0 ∧ ∑ v, A i v * (χ v - x v) = 0) ∨
            (0 < Si.card ∧ |∑ v, A i v * (χ v - x v)| < ((min Si.card Δ : ℕ) : ℝ) * M)
          by_cases hiB : i ∈ B
          · have hSi_gt : Δ < Si.card := (Finset.mem_filter.mp hiB).2
            have hSi_pos : 0 < Si.card := by omega
            have hmin_eq : min Si.card Δ = Δ := Nat.min_eq_right (le_of_lt hSi_gt)
            have hpres : ∑ v, A i v * (x' v - x v) = 0 := by
              have hstep :
                  ∑ v, A i v * (x' v - x v) =
                    s * ∑ v ∈ F, A i v * d v := by
                rw [Finset.mul_sum]
                have hsplit :
                    ∑ v : V, A i v * (x' v - x v) =
                      ∑ v ∈ F, A i v * (x' v - x v) := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ F) fun v _ hv => ?_
                  simp [x', hd_supp v hv]
                rw [hsplit]
                refine Finset.sum_congr rfl fun v _ => ?_
                dsimp [x']
                ring
              have hker_i : ∑ v ∈ F, A i v * d v = 0 := by
                have h0 := congrFun hd₀_ker ⟨i, hiB⟩
                dsimp [T] at h0
                rw [← Finset.sum_coe_sort F (fun v => A i v * d v)]
                rw [← h0]
                refine Finset.sum_congr rfl fun v _ => ?_
                simp [d, v.2]
              rw [hstep, hker_i, mul_zero]
            have hdiff : ∑ v, A i v * (χ v - x v) = ∑ v, A i v * (χ v - x' v) := by
              have hadd :
                  ∑ v, A i v * (χ v - x v) =
                    (∑ v, A i v * (χ v - x' v)) + ∑ v, A i v * (x' v - x v) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ => by ring
              rw [hadd, hpres, add_zero]
            rw [hdiff]
            rcases hχ_disc i M hM with ⟨_, hzero⟩ | ⟨_, hlt'⟩
            · right
              refine ⟨hSi_pos, ?_⟩
              rw [hzero, abs_zero, hmin_eq]
              have hM_pos : 0 < M := by
                obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hSi_pos
                have hne0 : A i v₀ ≠ 0 := (Finset.mem_filter.mp hv₀).2
                exact lt_of_lt_of_le (abs_pos.mpr hne0) (hM v₀)
              have hΔ_pos : 0 < Δ := by
                obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hSi_pos
                have hne0 : A i v₀ ≠ 0 := (Finset.mem_filter.mp hv₀).2
                have h1 : 1 ≤ (Finset.univ.filter fun j : I => A j v₀ ≠ 0).card :=
                  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩
                exact lt_of_lt_of_le (by omega) (hdeg v₀)
              have hΔ_real : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
              exact mul_pos hΔ_real hM_pos
            · right
              refine ⟨hSi_pos, ?_⟩
              obtain ⟨v₀, _⟩ := Finset.card_pos.mp hSi_pos
              have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (A i v₀)) (hM v₀)
              have hmin_le : ((min ((floatingSet x').filter fun v => A i v ≠ 0).card Δ : ℕ) : ℝ) ≤
                  ((min Si.card Δ : ℕ) : ℝ) := by
                rw [hmin_eq]
                exact_mod_cast Nat.min_le_right _ _
              exact lt_of_lt_of_le hlt' (mul_le_mul_of_nonneg_right hmin_le hM_nonneg)
          · have hSi_le : Si.card ≤ Δ := not_lt.mp fun hgt =>
              hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
            have hmin_eq : min Si.card Δ = Si.card := Nat.min_eq_left hSi_le
            have hsum_eq : ∑ v, A i v * (χ v - x v) = ∑ v ∈ Si, A i v * (χ v - x v) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Si) fun v _ hv => ?_
              by_cases hA : A i v = 0
              · simp [hA]
              · have hvF : v ∉ floatingSet x := fun hmem =>
                  hv (Finset.mem_filter.mpr ⟨hmem, hA⟩)
                have hv' : v ∉ floatingSet x' := by
                  intro hmem
                  have h1 := (Finset.mem_filter.mp hmem).2
                  dsimp only [x'] at h1
                  rw [hx'_frz v hvF] at h1
                  exact hvF (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
                rw [hχ_frz v hv']
                have hx'eq : x' v = x v := hx'_frz v hvF
                rw [hx'eq, sub_self, mul_zero]
            by_cases hSi0 : Si.card = 0
            · left
              refine ⟨hSi0, ?_⟩
              rw [hsum_eq, Finset.card_eq_zero.mp hSi0, Finset.sum_empty]
            · right
              have hSi_pos : 0 < Si.card := Nat.pos_of_ne_zero hSi0
              refine ⟨hSi_pos, ?_⟩
              rw [hsum_eq, hmin_eq]
              have hterm : ∀ v ∈ Si, |A i v * (χ v - x v)| < M := by
                intro v hv
                have hvF : v ∈ floatingSet x := (Finset.mem_filter.mp hv).1
                have hA : A i v ≠ 0 := (Finset.mem_filter.mp hv).2
                have hxv := (Finset.mem_filter.mp hvF).2
                have hdiff_lt : |χ v - x v| < 1 := by
                  rcases hχ_bin v with h0 | h1
                  · rw [h0, zero_sub, abs_neg, abs_of_pos hxv.1]
                    exact hxv.2
                  · rw [h1, abs_of_pos (by linarith)]
                    linarith
                rw [abs_mul]
                have hA_pos : 0 < |A i v| := abs_pos.mpr hA
                have h1 : |A i v| * |χ v - x v| < |A i v| * 1 :=
                  mul_lt_mul_of_pos_left hdiff_lt hA_pos
                linarith [hM v]
              calc
                |∑ v ∈ Si, A i v * (χ v - x v)|
                    ≤ ∑ v ∈ Si, |A i v * (χ v - x v)| := Finset.abs_sum_le_sum_abs _ _
                _ < ∑ _v ∈ Si, M :=
                  Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hSi_pos) hterm
                _ = (Si.card : ℝ) * M := by simp
  obtain ⟨χ, hbin, _, hcost, hdisc⟩ := hstrong (floatingSet x₀).card x₀ rfl hx₀
  refine ⟨χ, hbin, hcost, fun i M hM => ?_⟩
  rcases hdisc i M hM with ⟨_, h0⟩ | ⟨hpos, hlt⟩
  · exact Or.inl h0
  · right
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨v₀, _⟩ := Finset.card_pos.mp hpos
      exact le_trans (abs_nonneg (A i v₀)) (hM v₀)
    have hle : ((min ((floatingSet x₀).filter fun v => A i v ≠ 0).card Δ : ℕ) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hle hM_nonneg)

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.matrix_beck_fiala_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_beck_fiala_rounding

open Classical in
/-- **Corollary A1a (`hypergraph_beck_fiala_pm1`)**: Classical `{-1, +1}` Beck–Fiala discrepancy
`≤ 2Δ - 1` (tightening to `≤ 2Δ - 2` whenever `|H e|` is even) with balanced `+1`-class
`|σ⁻¹(+1)| ≤ ⌊|V|/2⌋`. -/
theorem hypergraph_beck_fiala_pm1 {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ) :
    ∃ σ : V → ℤ, (∀ v, σ v = -1 ∨ σ v = 1) ∧
      (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V / 2 ∧
      (∀ e : E, |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 1) ∧
      (∀ e : E, Even (H e).card → |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 2) := by
  classical
  let A : E → V → ℝ := fun e v => if v ∈ H e then 1 else 0
  have hA_deg : ∀ v : V, (Finset.univ.filter fun e : E => A e v ≠ 0).card ≤ Δ := by
    intro v
    have heq : (Finset.univ.filter fun e : E => A e v ≠ 0) =
        (Finset.univ.filter fun e : E => v ∈ H e) := by
      ext e
      simp [A]
    rw [heq]
    exact hdeg v
  obtain ⟨χ, hχ_bin, hχ_cost, hχ_disc⟩ :=
    matrix_beck_fiala_rounding A Δ hA_deg (fun _ => (1 / 2 : ℝ))
      (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => (1 : ℝ))
  let σ : V → ℤ := fun v => if χ v = 1 then 1 else -1
  have hσ_pm : ∀ v, σ v = -1 ∨ σ v = 1 := fun v => by
    dsimp [σ]
    split_ifs <;> simp
  have hσ_cast : ∀ v, (σ v : ℝ) = 2 * (χ v - 1 / 2) := fun v => by
    rcases hχ_bin v with h0 | h1
    · simp only [σ, h0]; norm_num
    · simp only [σ, h1]; norm_num
  have hbal : (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V / 2 := by
    have hsum_chi : ∑ v : V, χ v = ((Finset.univ.filter fun v => σ v = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases hχ_bin v with h0 | h1
      · simp [σ, h0]
      · simp [σ, h1]
    have hcost' : ((Finset.univ.filter fun v => σ v = 1).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have h1 : ∑ v : V, (1 : ℝ) * χ v = ∑ v : V, χ v := by simp
      have h2 : ∑ _v : V, (1 : ℝ) * (1 / 2 : ℝ) = (Fintype.card V : ℝ) / 2 := by
        simp [div_eq_mul_inv]
      rw [h1, h2, hsum_chi] at hχ_cost
      exact hχ_cost
    have hnat : 2 * (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V := by
      have hreal : (2 * (Finset.univ.filter fun v => σ v = 1).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        linarith
      exact_mod_cast hreal
    omega
  have hdisc_int : ∀ e : E, |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 1 := by
    intro e
    have hM : ∀ v : V, |A e v| ≤ (1 : ℝ) := fun v => by
      dsimp [A]
      split_ifs <;> norm_num
    have hsum_eq :
        ((∑ v ∈ H e, σ v : ℤ) : ℝ) = 2 * ∑ v : V, A e v * (χ v - 1 / 2) := by
      have h1 : ∑ v : V, A e v * (χ v - 1 / 2) = ∑ v ∈ H e, (χ v - 1 / 2) := by
        simp [A]
      rw [h1, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun v _ => hσ_cast v
    have hlt_real : |((∑ v ∈ H e, σ v : ℤ) : ℝ)| < ((2 * (Δ : ℤ) : ℤ) : ℝ) := by
      rw [hsum_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      rcases hχ_disc e 1 hM with h0 | hlt
      · rw [h0, abs_zero, mul_zero]
        have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        linarith
      · linarith
    have hlt_int : |∑ v ∈ H e, σ v| < 2 * (Δ : ℤ) := by
      have hcast : ((|∑ v ∈ H e, σ v| : ℤ) : ℝ) < ((2 * (Δ : ℤ) : ℤ) : ℝ) := by
        simpa [Int.cast_abs] using hlt_real
      exact_mod_cast hcast
    omega
  have heven : ∀ e : E, Even (H e).card → |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 2 := by
    intro e ⟨m, hm⟩
    have hparity :
        ∑ v ∈ H e, σ v = 2 * (((H e).filter fun v => σ v = 1).card : ℤ) - ((H e).card : ℤ) := by
      have hrewrite :
          ∑ v ∈ H e, σ v = ∑ v ∈ H e, (2 * (if σ v = 1 then (1 : ℤ) else 0) - 1) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rcases hσ_pm v with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.card_filter,
        Nat.cast_sum]
      simp
    have hbound := hdisc_int e
    have h2 : ∑ v ∈ H e, σ v = 2 * ((((H e).filter fun v => σ v = 1).card : ℤ) - (m : ℤ)) := by
      rw [hparity, hm]
      push_cast
      ring
    set k : ℤ := (((H e).filter fun v => σ v = 1).card : ℤ) - (m : ℤ)
    rw [h2] at hbound ⊢
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg (by omega)] at hbound ⊢
      omega
    · rw [abs_of_neg (by omega)] at hbound ⊢
      omega
  exact ⟨σ, hσ_pm, hbal, hdisc_int, heven⟩

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hypergraph_beck_fiala_pm1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypergraph_beck_fiala_pm1

open Classical in
/-- **Theorem A2 (`multicolor_beck_fiala_rounding`)**: Exact strict `< 2Δ - 1` multicolor
Beck–Fiala rounding for all `k ≥ 2` and `Δ ≥ 1`, using the Case-2 rank-deficiency functional
`Λ = ∑ y_inr - Δ ∑ y_inl`. -/
theorem multicolor_beck_fiala_rounding {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ k : ℕ) (hΔ : 1 ≤ Δ) (_hk : 2 ≤ k)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ)
    (x₀ : V → Fin k → ℝ)
    (hx₀_box : ∀ v c, 0 ≤ x₀ v c ∧ x₀ v c ≤ 1)
    (hx₀_sum : ∀ v, ∑ c : Fin k, x₀ v c = 1)
    (w : V → Fin k → ℝ) :
    ∃ χ : V → Fin k,
      (∑ v, w v (χ v) ≤ ∑ v, ∑ c, w v c * x₀ v c) ∧
      ∀ e : E, ∀ c : Fin k,
        |∑ v ∈ H e, ((if χ v = c then (1 : ℝ) else 0) - x₀ v c)| < (2 * (Δ : ℝ) - 1) := by
  classical
  let wf : V × Fin k → ℝ := fun vc => w vc.1 vc.2
  have hstrong :
      ∀ n : ℕ, ∀ x : V × Fin k → ℝ,
        (floatingSet x).card = n →
        (∀ vc, 0 ≤ x vc ∧ x vc ≤ 1) →
        (∀ v, ∑ c : Fin k, x (v, c) = 1) →
        ∃ y : V × Fin k → ℝ,
          (∀ vc, y vc = 0 ∨ y vc = 1) ∧
          (∀ v, ∑ c : Fin k, y (v, c) = 1) ∧
          (∀ vc, vc ∉ floatingSet x → y vc = x vc) ∧
          (∑ vc, wf vc * y vc ≤ ∑ vc, wf vc * x vc) ∧
          (∀ e : E, ∀ c : Fin k,
            let Sec := (H e).filter fun v => (v, c) ∈ floatingSet x
            (Sec.card = 0 ∧ ∑ v ∈ H e, (y (v, c) - x (v, c)) = 0) ∨
            (0 < Sec.card ∧ |∑ v ∈ H e, (y (v, c) - x (v, c))| <
              ((min Sec.card (2 * Δ - 1) : ℕ) : ℝ))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx_box hx_sum
      by_cases hF : (floatingSet x).card = 0
      · refine ⟨x, ?_, hx_sum, fun _ _ => rfl, le_rfl, ?_⟩
        · intro vc
          have hvc : vc ∉ floatingSet x := by
            rw [Finset.card_eq_zero] at hF
            rw [hF]
            exact Finset.notMem_empty vc
          have hxvc := hx_box vc
          simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hvc
          by_cases h0 : x vc = 0
          · exact Or.inl h0
          · right
            have hpos : 0 < x vc := lt_of_le_of_ne hxvc.1 (Ne.symm h0)
            linarith [hvc hpos]
        · intro e c
          left
          rw [Finset.card_eq_zero] at hF
          simp [hF]
      · let F := floatingSet x
        have hF_pos : 0 < F.card := Nat.pos_of_ne_zero hF
        let Vfrac : Finset V := Finset.univ.filter fun v : V =>
          ∃ c : Fin k, (v, c) ∈ F
        let B : Finset (E × Fin k) := Finset.univ.filter fun ec : E × Fin k =>
          2 * Δ ≤ ((H ec.1).filter fun v => (v, ec.2) ∈ F).card
        have hVfrac_ge2 :
            ∀ v ∈ Vfrac, 2 ≤ (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card := by
          intro v hv
          obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp hv).2
          have h1 : 1 ≤ (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card :=
            Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩⟩
          by_contra hlt
          have hcard1 : (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card = 1 := by omega
          have hfilt_eq : (Finset.univ.filter fun c : Fin k => (v, c) ∈ F) = {c₀} := by
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ c₀, hc₀⟩, fun c hc => ?_⟩
            by_contra hne
            have hsub : {c, c₀} ⊆ Finset.univ.filter fun c' : Fin k => (v, c') ∈ F := by
              intro c' hc'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
              rcases hc' with hEq1 | hEq2
              · rw [hEq1]; exact hc
              · rw [hEq2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair hne, hcard1] at h2
            omega
          have hrest_int :
              ∃ m : ℕ, ∑ c ∈ Finset.univ.erase c₀, x (v, c) = (m : ℝ) := by
            have hbin : ∀ c ∈ Finset.univ.erase c₀, x (v, c) = 0 ∨ x (v, c) = 1 := by
              intro c hc
              have hnotF : (v, c) ∉ F := by
                intro hmem
                have : c ∈ Finset.univ.filter fun c' : Fin k => (v, c') ∈ F :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmem⟩
                rw [hfilt_eq, Finset.mem_singleton] at this
                exact (Finset.mem_erase.mp hc).1 this
              have hbox := hx_box (v, c)
              simp only [F, floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                not_lt] at hnotF
              by_cases h0 : x (v, c) = 0
              · exact Or.inl h0
              · exact Or.inr (by linarith [hnotF (lt_of_le_of_ne hbox.1 (Ne.symm h0))])
            refine ⟨((Finset.univ.erase c₀).filter fun c => x (v, c) = 1).card, ?_⟩
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            rcases hbin c hc with h0 | h1
            · simp [h0]
            · simp [h1]
          obtain ⟨m, hm⟩ := hrest_int
          have hsum_v := hx_sum v
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), hm] at hsum_v
          have hxc₀ := (Finset.mem_filter.mp hc₀).2
          have hm0 : m = 0 := by
            by_contra hm_ne
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
            linarith
          subst hm0
          simp at hsum_v
          linarith
        have h2V : 2 * Vfrac.card ≤ F.card := by
          have h1 : 2 * Vfrac.card ≤ ∑ v ∈ Vfrac,
              (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card := by
            simpa [smul_eq_mul, mul_comm] using
              Finset.card_nsmul_le_sum Vfrac _ 2 hVfrac_ge2
          have h2 :
              ∑ v ∈ Vfrac, (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card = F.card := by
            have htot :
                ∑ v : V, (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card = F.card := by
              have hleft :
                  ∑ v : V, (Finset.univ.filter fun c : Fin k => (v, c) ∈ F).card =
                    ∑ v : V, ∑ c : Fin k, if (v, c) ∈ F then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.card_filter]
              rw [hleft, ← Fintype.sum_prod_type', ← Finset.card_filter]
              simp
            rw [← htot]
            refine Finset.sum_subset (Finset.subset_univ Vfrac) fun v _ hv => ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ hmem
            exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, c, hmem⟩)
          omega
        let degB : V × Fin k → ℕ := fun vc =>
          (B.filter fun ec => vc.1 ∈ H ec.1 ∧ ec.2 = vc.2).card
        have hdegB_le : ∀ vc ∈ F, degB vc ≤ Δ := by
          intro vc _
          have hcard_eq :
              degB vc = ((Finset.univ.filter fun e : E => (e, vc.2) ∈ B ∧ vc.1 ∈ H e)).card := by
            refine Finset.card_bij (fun ec _ => ec.1) ?_ ?_ ?_
            · intro ec hec
              have h1 := Finset.mem_filter.mp hec
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ ec.1, h1.2.2 ▸ h1.1, h1.2.1⟩
            · intro ec₁ hec₁ ec₂ hec₂ heq
              have h1 := (Finset.mem_filter.mp hec₁).2.2
              have h2 := (Finset.mem_filter.mp hec₂).2.2
              exact Prod.ext heq (h1.trans h2.symm)
            · intro e he
              have h1 := (Finset.mem_filter.mp he).2
              exact ⟨(e, vc.2), Finset.mem_filter.mpr ⟨h1.1, h1.2, rfl⟩, rfl⟩
          rw [hcard_eq]
          exact le_trans
            (Finset.card_le_card fun e he =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.2⟩)
            (hdeg vc.1)
        have hinc :
            ∑ ec ∈ B, ((H ec.1).filter fun v => (v, ec.2) ∈ F).card = ∑ vc ∈ F, degB vc := by
          have hlhs :
              ∑ ec ∈ B, ((H ec.1).filter fun v => (v, ec.2) ∈ F).card =
                ∑ ec ∈ B, ∑ vc ∈ F, (if vc.1 ∈ H ec.1 ∧ ec.2 = vc.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun ec _ => ?_
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_bij (fun v _ => (v, ec.2)) ?_ ?_ ?_ ?_
            · intro v hv
              have h1 := Finset.mem_filter.mp hv
              exact Finset.mem_filter.mpr ⟨h1.2, h1.1, rfl⟩
            · intro v₁ _ v₂ _ h
              exact congrArg Prod.fst h
            · intro vc hvc
              have h1 := Finset.mem_filter.mp hvc
              exact ⟨vc.1, Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2 ▸ h1.1⟩,
                Prod.ext rfl h1.2.2⟩
            · intro _ _
              rfl
          rw [hlhs, Finset.sum_comm]
          refine Finset.sum_congr rfl fun vc _ => ?_
          dsimp [degB]
          rw [Finset.card_filter]
        have h2B_mul : 2 * Δ * B.card ≤ ∑ vc ∈ F, degB vc := by
          rw [← hinc]
          simpa [smul_eq_mul, mul_comm] using
            Finset.card_nsmul_le_sum B _ (2 * Δ) fun ec hec =>
              (Finset.mem_filter.mp hec).2
        have hsum_degB_le : ∑ vc ∈ F, degB vc ≤ Δ * F.card := by
          calc
            ∑ vc ∈ F, degB vc ≤ ∑ _vc ∈ F, Δ := Finset.sum_le_sum hdegB_le
            _ = Δ * F.card := by simp [mul_comm]
        have h2B : 2 * B.card ≤ F.card := by
          have : Δ * (2 * B.card) ≤ Δ * F.card := by linarith
          exact Nat.le_of_mul_le_mul_left this (by omega)
        let T : ({vc : V × Fin k // vc ∈ F} → ℝ) →ₗ[ℝ]
            ({v : V // v ∈ Vfrac} ⊕ {ec : E × Fin k // ec ∈ B} → ℝ) :=
          { toFun := fun d s =>
              match s with
              | Sum.inl v => ∑ vc : {vc // vc ∈ F}, if vc.1.1 = v.1 then d vc else 0
              | Sum.inr ec =>
                  ∑ vc : {vc // vc ∈ F},
                    if vc.1.1 ∈ H ec.1.1 ∧ ec.1.2 = vc.1.2 then d vc else 0
            map_add' := fun d₁ d₂ => by
              funext s
              cases s <;> simp [ite_add_zero, Finset.sum_add_distrib]
            map_smul' := fun r d => by
              funext s
              cases s <;> simp [Finset.mul_sum, mul_ite] }
        have hker_exists : ∃ d₀ : {vc : V × Fin k // vc ∈ F} → ℝ, d₀ ≠ 0 ∧ T d₀ = 0 := by
          by_cases hlt : Vfrac.card + B.card < F.card
          · apply exists_ne_zero_ker_of_card_lt T
            simpa [Fintype.card_sum, Fintype.card_coe] using hlt
          · have heq : Vfrac.card + B.card = F.card := by omega
            have h2B_eq : 2 * B.card = F.card := by omega
            have hsum_degB_eq : ∑ vc ∈ F, degB vc = ∑ _vc ∈ F, Δ := by
              have h1 : ∑ _vc ∈ F, Δ = Δ * F.card := by simp [mul_comm]
              rw [h1]
              have h2 : 2 * Δ * B.card = Δ * F.card := by
                calc
                  2 * Δ * B.card = Δ * (2 * B.card) := by ring
                  _ = Δ * F.card := by rw [h2B_eq]
              omega
            have hdegB_eq : ∀ vc ∈ F, degB vc = Δ :=
              (Finset.sum_eq_sum_iff_of_le hdegB_le).mp hsum_degB_eq
            let Λ : ({v : V // v ∈ Vfrac} ⊕ {ec : E × Fin k // ec ∈ B} → ℝ) →ₗ[ℝ] ℝ :=
              { toFun := fun y =>
                  (∑ ec : {ec // ec ∈ B}, y (Sum.inr ec)) -
                    (Δ : ℝ) * ∑ v : {v // v ∈ Vfrac}, y (Sum.inl v)
                map_add' := fun y₁ y₂ => by
                  simp only [Pi.add_apply, Finset.sum_add_distrib]
                  ring
                map_smul' := fun r y => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
                  ring }
            have hΛ_ne : Λ ≠ 0 := by
              obtain ⟨vc₀, hvc₀⟩ := Finset.card_pos.mp hF_pos
              have hv₀ : vc₀.1 ∈ Vfrac :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, vc₀.2, hvc₀⟩
              let y₀ : {v : V // v ∈ Vfrac} ⊕ {ec : E × Fin k // ec ∈ B} → ℝ :=
                fun s => if s = Sum.inl ⟨vc₀.1, hv₀⟩ then 1 else 0
              intro hzero
              have hy := congrArg (fun f => f y₀) hzero
              have hval : Λ y₀ = -(Δ : ℝ) := by
                simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, y₀]
                have h1 : (∑ ec : {ec // ec ∈ B},
                    if (Sum.inr ec : {v // v ∈ Vfrac} ⊕ {ec // ec ∈ B}) =
                      Sum.inl ⟨vc₀.1, hv₀⟩ then (1 : ℝ) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun ec _ => ?_
                  simp
                have h2 : (∑ v : {v // v ∈ Vfrac},
                    if (Sum.inl v : {v // v ∈ Vfrac} ⊕ {ec // ec ∈ B}) =
                      Sum.inl ⟨vc₀.1, hv₀⟩ then (1 : ℝ) else 0) = 1 := by
                  simp
                rw [h1, h2]
                ring
              rw [hval] at hy
              have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
              simp at hy
              linarith
            have hann : ∀ d₀, Λ (T d₀) = 0 := by
              intro d₀
              simp only [Λ, T, LinearMap.coe_mk, AddHom.coe_mk]
              have hB_swap :
                  ∑ ec : {ec // ec ∈ B}, ∑ vc : {vc // vc ∈ F},
                      (if vc.1.1 ∈ H ec.1.1 ∧ ec.1.2 = vc.1.2 then d₀ vc else 0) =
                    ∑ vc : {vc // vc ∈ F}, (degB vc.1 : ℝ) * d₀ vc := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun vc _ => ?_
                have h1 :
                    ∑ ec : {ec // ec ∈ B},
                        (if vc.1.1 ∈ H ec.1.1 ∧ ec.1.2 = vc.1.2 then d₀ vc else 0) =
                      ∑ ec ∈ B, (if vc.1.1 ∈ H ec.1 ∧ ec.2 = vc.1.2 then d₀ vc else 0) :=
                  Finset.sum_coe_sort B
                    (fun ec => if vc.1.1 ∈ H ec.1 ∧ ec.2 = vc.1.2 then d₀ vc else 0)
                rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hV_swap :
                  ∑ v : {v // v ∈ Vfrac}, ∑ vc : {vc // vc ∈ F},
                      (if vc.1.1 = v.1 then d₀ vc else 0) =
                    ∑ vc : {vc // vc ∈ F}, d₀ vc := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun vc _ => ?_
                have hmem : vc.1.1 ∈ Vfrac :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, vc.1.2, vc.2⟩
                rw [Finset.sum_eq_single ⟨vc.1.1, hmem⟩]
                · simp
                · intro v _ hne
                  have hne' : vc.1.1 ≠ v.1 := fun h => hne (Subtype.ext h.symm)
                  simp [hne']
                · intro habs
                  exact absurd (Finset.mem_univ _) habs
              rw [hB_swap, hV_swap, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun vc _ => ?_
              rw [hdegB_eq vc.1 vc.2, sub_self]
            exact multicolor_case2_rank_deficiency T
              (by simpa [Fintype.card_sum, Fintype.card_coe] using heq) Λ hΛ_ne hann
        obtain ⟨d₀, hd₀_ne, hd₀_ker⟩ := hker_exists
        let d : V × Fin k → ℝ := fun vc => if h : vc ∈ F then d₀ ⟨vc, h⟩ else 0
        have hd_ne : d ≠ 0 := by
          intro h
          apply hd₀_ne
          funext vc
          have hvc := congrFun h vc.1
          simpa [d, vc.2] using hvc
        have hd_supp : ∀ vc, vc ∉ F → d vc = 0 := fun vc hvc =>
          dite_eq_right_iff.mpr fun h => absurd h hvc
        obtain ⟨s, hx'_box, hx'_frz, hx'_card, hx'_cost⟩ :=
          box_step_exists x hx_box wf d hd_ne hd_supp
        let x' : V × Fin k → ℝ := fun vc => x vc + s * d vc
        have hx'_sum : ∀ v, ∑ c : Fin k, x' (v, c) = 1 := by
          intro v
          have hsplit :
              ∑ c : Fin k, x' (v, c) =
                (∑ c : Fin k, x (v, c)) + s * ∑ c : Fin k, d (v, c) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [hsplit, hx_sum v]
          suffices h0 : ∑ c : Fin k, d (v, c) = 0 by rw [h0, mul_zero, add_zero]
          by_cases hv : v ∈ Vfrac
          · have hT_v : (T d₀) (Sum.inl ⟨v, hv⟩) = 0 := congrFun hd₀_ker (Sum.inl ⟨v, hv⟩)
            simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hT_v
            have hconv :
                ∑ c : Fin k, d (v, c) =
                  ∑ vc : {vc // vc ∈ F}, if vc.1.1 = v then d₀ vc else 0 := by
              have hleft :
                  ∑ c : Fin k, d (v, c) =
                    ∑ c ∈ Finset.univ.filter (fun c : Fin k => (v, c) ∈ F), d (v, c) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
                exact hd_supp (v, c) fun hmem =>
                  hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmem⟩)
              have hright :
                  (∑ vc : {vc // vc ∈ F}, if vc.1.1 = v then d₀ vc else 0) =
                    ∑ vc ∈ F.filter (fun vc => vc.1 = v), d vc := by
                rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
                refine Finset.sum_congr rfl fun vc _ => ?_
                split_ifs <;> simp [d, vc.2]
              rw [hleft, hright]
              refine Finset.sum_bij (fun c _ => (v, c)) ?_ ?_ ?_ ?_
              · intro c hc
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩
              · intro c₁ _ c₂ _ h
                exact congrArg Prod.snd h
              · intro vc hvc
                have h1 := Finset.mem_filter.mp hvc
                refine ⟨vc.2, Finset.mem_filter.mpr ⟨Finset.mem_univ vc.2, ?_⟩,
                  Prod.ext h1.2.symm rfl⟩
                cases vc with
                | mk v' c' =>
                  dsimp at h1
                  rw [← h1.2]
                  exact h1.1
              · intro _ _
                rfl
            rw [hconv, hT_v]
          · refine Finset.sum_eq_zero fun c _ => hd_supp (v, c) fun hmem =>
              hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, c, hmem⟩)
        have hx'_lt : (floatingSet x').card < n := by rw [← hcard]; exact hx'_card
        obtain ⟨y, hy_bin, hy_sum, hy_frz, hy_cost, hy_disc⟩ :=
          ih _ hx'_lt x' rfl hx'_box hx'_sum
        refine ⟨y, hy_bin, hy_sum, ?_, le_trans hy_cost hx'_cost, ?_⟩
        · intro vc hvc
          have hvc' : vc ∉ floatingSet x' := by
            intro hmem
            have h1 := (Finset.mem_filter.mp hmem).2
            dsimp only [x'] at h1
            rw [hx'_frz vc hvc] at h1
            exact hvc (Finset.mem_filter.mpr ⟨Finset.mem_univ vc, h1⟩)
          rw [hy_frz vc hvc']
          exact hx'_frz vc hvc
        · intro e c
          let Sec := (H e).filter fun v => (v, c) ∈ floatingSet x
          change (Sec.card = 0 ∧ ∑ v ∈ H e, (y (v, c) - x (v, c)) = 0) ∨
            (0 < Sec.card ∧ |∑ v ∈ H e, (y (v, c) - x (v, c))| <
              ((min Sec.card (2 * Δ - 1) : ℕ) : ℝ))
          by_cases hecB : (e, c) ∈ B
          · have hSec_ge : 2 * Δ ≤ Sec.card := (Finset.mem_filter.mp hecB).2
            have hSec_pos : 0 < Sec.card := by omega
            have hmin_eq : min Sec.card (2 * Δ - 1) = 2 * Δ - 1 :=
              Nat.min_eq_right (by omega)
            have hpres : ∑ v ∈ H e, (x' (v, c) - x (v, c)) = 0 := by
              have hstep :
                  ∑ v ∈ H e, (x' (v, c) - x (v, c)) = s * ∑ v ∈ H e, d (v, c) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by dsimp [x']; ring
              rw [hstep]
              suffices h0 : ∑ v ∈ H e, d (v, c) = 0 by rw [h0, mul_zero]
              have hT_ec : (T d₀) (Sum.inr ⟨(e, c), hecB⟩) = 0 :=
                congrFun hd₀_ker (Sum.inr ⟨(e, c), hecB⟩)
              simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hT_ec
              have hconv :
                  ∑ v ∈ H e, d (v, c) =
                    ∑ vc : {vc // vc ∈ F},
                      if vc.1.1 ∈ H e ∧ c = vc.1.2 then d₀ vc else 0 := by
                have hleft : ∑ v ∈ H e, d (v, c) = ∑ v ∈ Sec, d (v, c) := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
                  exact hd_supp (v, c) fun hmem => hnot (Finset.mem_filter.mpr ⟨hv, hmem⟩)
                rw [hleft]
                have hright :
                    (∑ vc : {vc // vc ∈ F},
                        if vc.1.1 ∈ H e ∧ c = vc.1.2 then d₀ vc else 0) =
                      ∑ vc ∈ F.filter (fun vc => vc.1 ∈ H e ∧ c = vc.2), d vc := by
                  rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
                  refine Finset.sum_congr rfl fun vc _ => ?_
                  split_ifs <;> simp [d, vc.2]
                rw [hright]
                refine Finset.sum_bij (fun v _ => (v, c)) ?_ ?_ ?_ ?_
                · intro v hv
                  have h1 := Finset.mem_filter.mp hv
                  exact Finset.mem_filter.mpr ⟨h1.2, h1.1, rfl⟩
                · intro v₁ _ v₂ _ h
                  exact congrArg Prod.fst h
                · intro vc hvc
                  have h1 := Finset.mem_filter.mp hvc
                  refine ⟨vc.1, Finset.mem_filter.mpr ⟨h1.2.1, ?_⟩,
                    Prod.ext rfl h1.2.2⟩
                  cases vc with
                  | mk v' c' =>
                    dsimp at h1
                    rw [h1.2.2]
                    exact h1.1
                · intro _ _
                  rfl
              rw [hconv, hT_ec]
            have hdiff :
                ∑ v ∈ H e, (y (v, c) - x (v, c)) = ∑ v ∈ H e, (y (v, c) - x' (v, c)) := by
              have hadd :
                  ∑ v ∈ H e, (y (v, c) - x (v, c)) =
                    (∑ v ∈ H e, (y (v, c) - x' (v, c))) +
                      ∑ v ∈ H e, (x' (v, c) - x (v, c)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ => by ring
              rw [hadd, hpres, add_zero]
            rw [hdiff]
            rcases hy_disc e c with ⟨_, hzero⟩ | ⟨_, hlt'⟩
            · right
              refine ⟨hSec_pos, ?_⟩
              rw [hzero, abs_zero, hmin_eq]
              have : 0 < 2 * Δ - 1 := by omega
              exact_mod_cast this
            · right
              refine ⟨hSec_pos, ?_⟩
              rw [hmin_eq]
              have hle :
                  ((min ((H e).filter fun v => (v, c) ∈ floatingSet x').card (2 * Δ - 1) : ℕ) : ℝ) ≤
                    ((2 * Δ - 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.min_le_right _ _
              exact lt_of_lt_of_le hlt' hle
          · have hSec_le : Sec.card ≤ 2 * Δ - 1 := by
              have hlt : Sec.card < 2 * Δ := not_le.mp fun hge =>
                hecB (Finset.mem_filter.mpr ⟨Finset.mem_univ (e, c), hge⟩)
              omega
            have hmin_eq : min Sec.card (2 * Δ - 1) = Sec.card := Nat.min_eq_left hSec_le
            have hsum_eq :
                ∑ v ∈ H e, (y (v, c) - x (v, c)) = ∑ v ∈ Sec, (y (v, c) - x (v, c)) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
              have hvcF : (v, c) ∉ floatingSet x := fun hmem =>
                hnot (Finset.mem_filter.mpr ⟨hv, hmem⟩)
              have hvc' : (v, c) ∉ floatingSet x' := by
                intro hmem
                have h1 := (Finset.mem_filter.mp hmem).2
                dsimp only [x'] at h1
                rw [hx'_frz (v, c) hvcF] at h1
                exact hvcF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              rw [hy_frz (v, c) hvc']
              have hx'eq : x' (v, c) = x (v, c) := hx'_frz (v, c) hvcF
              rw [hx'eq, sub_self]
            by_cases hSec0 : Sec.card = 0
            · left
              refine ⟨hSec0, ?_⟩
              rw [hsum_eq, Finset.card_eq_zero.mp hSec0, Finset.sum_empty]
            · right
              have hSec_pos : 0 < Sec.card := Nat.pos_of_ne_zero hSec0
              refine ⟨hSec_pos, ?_⟩
              rw [hsum_eq, hmin_eq]
              have hterm : ∀ v ∈ Sec, |y (v, c) - x (v, c)| < 1 := by
                intro v hv
                have hvcF : (v, c) ∈ floatingSet x := (Finset.mem_filter.mp hv).2
                have hxvc := (Finset.mem_filter.mp hvcF).2
                rcases hy_bin (v, c) with h0 | h1
                · rw [h0, zero_sub, abs_neg, abs_of_pos hxvc.1]
                  exact hxvc.2
                · rw [h1, abs_of_pos (by linarith)]
                  linarith
              calc
                |∑ v ∈ Sec, (y (v, c) - x (v, c))|
                    ≤ ∑ v ∈ Sec, |y (v, c) - x (v, c)| := Finset.abs_sum_le_sum_abs _ _
                _ < ∑ _v ∈ Sec, (1 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hSec_pos) hterm
                _ = (Sec.card : ℝ) := by simp
  let x₀' : V × Fin k → ℝ := fun vc => x₀ vc.1 vc.2
  obtain ⟨y, hy_bin, hy_sum, _, hy_cost, hy_disc⟩ :=
    hstrong (floatingSet x₀').card x₀' rfl (fun vc => hx₀_box vc.1 vc.2) hx₀_sum
  have hex_color : ∀ v : V, ∃ c : Fin k, y (v, c) = 1 := by
    intro v
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ c : Fin k, y (v, c) = 0 := fun c =>
      (hy_bin (v, c)).resolve_right (hnone c)
    have hsum := hy_sum v
    simp [hall0] at hsum
  let χ : V → Fin k := fun v => Classical.choose (hex_color v)
  have hχ_one : ∀ v : V, y (v, χ v) = 1 := fun v => Classical.choose_spec (hex_color v)
  have hχ_eq : ∀ v : V, ∀ c : Fin k, y (v, c) = if χ v = c then 1 else 0 := by
    intro v c
    split_ifs with heq
    · subst heq; exact hχ_one v
    · by_contra hne0
      have h1 : y (v, c) = 1 := (hy_bin (v, c)).resolve_left hne0
      have hge2 : (2 : ℝ) ≤ ∑ c' : Fin k, y (v, c') := by
        have hsub : ({χ v, c} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hnonneg : ∀ c' : Fin k, 0 ≤ y (v, c') := fun c' => by
          rcases hy_bin (v, c') with h0 | h1' <;> linarith
        calc
          (2 : ℝ) = y (v, χ v) + y (v, c) := by rw [hχ_one v, h1]; norm_num
          _ = ∑ c' ∈ ({χ v, c} : Finset (Fin k)), y (v, c') := by rw [Finset.sum_pair heq]
          _ ≤ ∑ c' : Fin k, y (v, c') := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            hnonneg _
      linarith [hy_sum v]
  refine ⟨χ, ?_, ?_⟩
  · have hlhs : ∑ v : V, w v (χ v) = ∑ vc : V × Fin k, wf vc * y vc := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hinner : ∑ c : Fin k, wf (v, c) * y (v, c) = w v (χ v) := by
        rw [Finset.sum_eq_single (χ v)]
        · simp [wf, hχ_one v]
        · intro c _ hne
          rw [hχ_eq v c, ite_eq_right_iff.mpr fun h => absurd h.symm hne, mul_zero]
        · intro habs
          exact absurd (Finset.mem_univ _) habs
      exact hinner.symm
    have hrhs : ∑ v : V, ∑ c : Fin k, w v c * x₀ v c = ∑ vc : V × Fin k, wf vc * x₀' vc := by
      rw [Fintype.sum_prod_type]
    rw [hlhs, hrhs]
    exact hy_cost
  · intro e c
    have hrewrite :
        ∑ v ∈ H e, ((if χ v = c then (1 : ℝ) else 0) - x₀ v c) =
          ∑ v ∈ H e, (y (v, c) - x₀' (v, c)) :=
      Finset.sum_congr rfl fun v _ => by rw [hχ_eq v c]
    rw [hrewrite]
    have hcast : ((2 * Δ - 1 : ℕ) : ℝ) = 2 * (Δ : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * Δ := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rcases hy_disc e c with ⟨_, h0⟩ | ⟨_, hlt⟩
    · rw [h0, abs_zero]
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    · have hle :
          ((min ((H e).filter fun v => (v, c) ∈ floatingSet x₀').card (2 * Δ - 1) : ℕ) : ℝ) ≤
            2 * (Δ : ℝ) - 1 := by
        rw [← hcast]
        exact_mod_cast Nat.min_le_right _ _
      exact lt_of_lt_of_le hlt hle

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.multicolor_beck_fiala_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multicolor_beck_fiala_rounding

open Classical in
/-- **`NL` Cross-Target Bridge (`beck_fiala_property_B_of_girth`)**: Deterministic Property B
(balanced non-monochromatic 2-coloring, hence `vec_chi ≤ 2` on directed-cycle hypergraphs)
whenever vertex degree `≤ Δ` and every hyperedge has cardinality `≥ 2Δ`. -/
theorem beck_fiala_property_B_of_girth {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ)
    (hgirth : ∀ e : E, 2 * Δ ≤ (H e).card) :
    ∃ χ : V → Bool,
      (Finset.univ.filter fun v => χ v = true).card ≤ Fintype.card V / 2 ∧
      ∀ e : E, (∃ u ∈ H e, χ u = true) ∧ (∃ v ∈ H e, χ v = false) := by
  classical
  obtain ⟨σ, hσ_pm, hbal, hdisc, _⟩ := hypergraph_beck_fiala_pm1 H Δ hΔ hdeg
  let χ : V → Bool := fun v => decide (σ v = 1)
  refine ⟨χ, ?_, ?_⟩
  · convert hbal using 2
    ext v
    simp [χ]
  · intro e
    have hbound := hdisc e
    have hge : (2 * (Δ : ℤ)) ≤ ((H e).card : ℤ) := by exact_mod_cast hgirth e
    constructor
    · by_contra hno
      push Not at hno
      have hall : ∀ v ∈ H e, σ v = -1 := fun v hv => by
        have hf : χ v = false := Bool.eq_false_iff.mpr (hno v hv)
        have hne1 : σ v ≠ 1 := by simpa [χ] using hf
        exact (hσ_pm v).resolve_right hne1
      have hsum : ∑ v ∈ H e, σ v = -((H e).card : ℤ) := by
        rw [Finset.sum_congr rfl fun v hv => hall v hv]
        simp
      rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hbound
      omega
    · by_contra hno
      push Not at hno
      have hall : ∀ v ∈ H e, σ v = 1 := fun v hv => by
        have ht : χ v = true := Bool.eq_true_of_not_eq_false (hno v hv)
        simpa [χ] using ht
      have hsum : ∑ v ∈ H e, σ v = ((H e).card : ℤ) := by
        rw [Finset.sum_congr rfl fun v hv => hall v hv]
        simp
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg _)] at hbound
      omega

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.beck_fiala_property_B_of_girth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beck_fiala_property_B_of_girth

open Classical in
/-- **`Woodall` Cross-Target Bridge (`beck_fiala_k_disjoint_transversals`)**: Deterministic
partition of `V` into `k ≥ 2` pairwise disjoint hypergraph transversals whenever max vertex degree
`≤ Δ` and minimum hyperedge size `≥ k * (2Δ - 1)`. -/
theorem beck_fiala_k_disjoint_transversals {V E : Type*} [Finite V] [Fintype E]
    (H : E → Finset V) (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 2 ≤ k)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ)
    (hsize : ∀ e : E, k * (2 * Δ - 1) ≤ (H e).card) :
    ∃ χ : V → Fin k, ∀ c : Fin k, ∀ e : E, ∃ v ∈ H e, χ v = c := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let x₀ : V → Fin k → ℝ := fun _ _ => 1 / (k : ℝ)
  have hx₀_box : ∀ v c, 0 ≤ x₀ v c ∧ x₀ v c ≤ 1 := fun _ _ => by
    dsimp [x₀]
    refine ⟨div_nonneg zero_le_one (le_of_lt hk_pos), ?_⟩
    rw [div_le_one hk_pos]
    exact_mod_cast (by omega : 1 ≤ k)
  have hx₀_sum : ∀ v, ∑ c : Fin k, x₀ v c = 1 := fun _ => by
    simp only [x₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hk_pos)
  obtain ⟨χ, _, hdisc⟩ := multicolor_beck_fiala_rounding H Δ k hΔ hk hdeg x₀ hx₀_box hx₀_sum
    (fun _ _ => 0)
  refine ⟨χ, fun c e => ?_⟩
  have hlt := hdisc e c
  have hge_real : (2 * (Δ : ℝ) - 1) ≤ ((H e).card : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hnat : ((k * (2 * Δ - 1) : ℕ) : ℝ) ≤ ((H e).card : ℝ) := by exact_mod_cast hsize e
    have hsub : ((2 * Δ - 1 : ℕ) : ℝ) = 2 * (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * Δ)]
      push_cast
      ring
    rw [Nat.cast_mul, hsub] at hnat
    linarith
  have hsum_pos : 0 < ∑ v ∈ H e, (if χ v = c then (1 : ℝ) else 0) := by
    have hsub :
        ∑ v ∈ H e, ((if χ v = c then (1 : ℝ) else 0) - x₀ v c) =
          (∑ v ∈ H e, (if χ v = c then (1 : ℝ) else 0)) - ((H e).card : ℝ) / (k : ℝ) := by
      rw [Finset.sum_sub_distrib]
      simp [x₀, div_eq_mul_inv]
    rw [hsub] at hlt
    have hneg := neg_lt_of_abs_lt hlt
    linarith
  by_contra hnone
  push Not at hnone
  have hzero : ∑ v ∈ H e, (if χ v = c then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => ite_eq_right_iff.mpr fun h => absurd h (hnone v hv)
  linarith

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.beck_fiala_k_disjoint_transversals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beck_fiala_k_disjoint_transversals

open Classical in
/-- **`Tuza` / `ES` Cross-Target Bridge (`beck_fiala_zero_loss_cover`)**: Any fractional cover `x₀`
with edge-sums `≥ Δ` on a hypergraph of max degree `≤ Δ` rounds deterministically to an integral
transversal `χ ∈ {0, 1}^V` with zero linear cost loss `⟨c, χ⟩ ≤ ⟨c, x₀⟩`. -/
theorem beck_fiala_zero_loss_cover {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ)
    (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hcov : ∀ e : E, (Δ : ℝ) ≤ ∑ v ∈ H e, x₀ v) (c : V → ℝ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∑ v, c v * χ v ≤ ∑ v, c v * x₀ v) ∧
      (∀ e : E, ∃ v ∈ H e, χ v = 1) := by
  classical
  let A : E → V → ℝ := fun e v => if v ∈ H e then 1 else 0
  have hA_deg : ∀ v : V, (Finset.univ.filter fun e : E => A e v ≠ 0).card ≤ Δ := by
    intro v
    have heq : (Finset.univ.filter fun e : E => A e v ≠ 0) =
        (Finset.univ.filter fun e : E => v ∈ H e) := by
      ext e; simp [A]
    rw [heq]; exact hdeg v
  obtain ⟨χ, hχ_bin, hχ_cost, hχ_disc⟩ := matrix_beck_fiala_rounding A Δ hA_deg x₀ hx₀ c
  refine ⟨χ, hχ_bin, hχ_cost, fun e => ?_⟩
  have hM : ∀ v : V, |A e v| ≤ (1 : ℝ) := fun v => by dsimp [A]; split_ifs <;> norm_num
  have hsum_eq :
      ∑ v : V, A e v * (χ v - x₀ v) = (∑ v ∈ H e, χ v) - ∑ v ∈ H e, x₀ v := by
    have h1 : ∑ v : V, A e v * (χ v - x₀ v) = ∑ v ∈ H e, (χ v - x₀ v) := by simp [A]
    rw [h1, Finset.sum_sub_distrib]
  have hpos : 0 < ∑ v ∈ H e, χ v := by
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    rcases hχ_disc e 1 hM with h0 | hlt
    · rw [hsum_eq] at h0
      linarith [hcov e]
    · rw [hsum_eq, mul_one] at hlt
      have hneg := neg_lt_of_abs_lt hlt
      linarith [hcov e]
  by_contra hnone
  push Not at hnone
  have hzero : ∑ v ∈ H e, χ v = 0 :=
    Finset.sum_eq_zero fun v hv => (hχ_bin v).resolve_right (hnone v hv)
  linarith

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.beck_fiala_zero_loss_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beck_fiala_zero_loss_cover

/-! ## Part B: Lau–Ravi–Singh Iterative LP Rounding -/

/-- A finite set family `ℒ` is *laminar* if any two members are either disjoint or nested. -/
def IsLaminar {V : Type*} (ℒ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℒ, ∀ B ∈ ℒ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

open Classical in
/-- **Theorem B1 (`basic_solution_sparsity_double_count`)**: Double-counting nonzero incidences
between a tight row basis `L` (each row of fractional support `≥ k`) and floating variables `F`
(each variable appearing in `≤ d` rows of `L`) gives `k * |L| ≤ d * |F|`. -/
theorem basic_solution_sparsity_double_count {E I : Type*}
    (A : I → E → ℝ) (F : Finset E) (L : Finset I) (k d : ℕ)
    (hrow : ∀ i ∈ L, k ≤ (F.filter fun e => A i e ≠ 0).card)
    (hcol : ∀ e ∈ F, (L.filter fun i => A i e ≠ 0).card ≤ d) :
    k * L.card ≤ d * F.card := by
  classical
  have hlow : k * L.card ≤ ∑ i ∈ L, (F.filter fun e => A i e ≠ 0).card := by
    simpa [smul_eq_mul, mul_comm] using Finset.card_nsmul_le_sum L _ k hrow
  have hswap :
      ∑ i ∈ L, (F.filter fun e => A i e ≠ 0).card =
        ∑ e ∈ F, (L.filter fun i => A i e ≠ 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hup : ∑ e ∈ F, (L.filter fun i => A i e ≠ 0).card ≤ d * F.card := by
    calc
      ∑ e ∈ F, (L.filter fun i => A i e ≠ 0).card ≤ ∑ _e ∈ F, d := Finset.sum_le_sum hcol
      _ = d * F.card := by simp [mul_comm]
  omega

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.basic_solution_sparsity_double_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basic_solution_sparsity_double_count

open Classical in
/-- **Corollary B1a (`basic_solution_sparsity_dichotomy`)**: Whenever `|F| ≤ |L|` and `d < k`,
either the fractional variable set `F` is empty (solution is already integral) or some tight row
in `L` has fractional support strictly smaller than `k`. -/
theorem basic_solution_sparsity_dichotomy {E I : Type*}
    (A : I → E → ℝ) (F : Finset E) (L : Finset I) (k d : ℕ)
    (hcard : F.card ≤ L.card) (hdk : d < k)
    (hcol : ∀ e ∈ F, (L.filter fun i => A i e ≠ 0).card ≤ d) :
    F = ∅ ∨ ∃ i ∈ L, (F.filter fun e => A i e ≠ 0).card < k := by
  classical
  by_cases hF : F = ∅
  · exact Or.inl hF
  · right
    by_contra hnone
    push Not at hnone
    have hdc := basic_solution_sparsity_double_count A F L k d hnone hcol
    have hF_pos : 0 < F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
    have h1 : k * F.card ≤ k * L.card := Nat.mul_le_mul_left k hcard
    have h2 : d * F.card < k * F.card := Nat.mul_lt_mul_of_pos_right hdk hF_pos
    omega

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.basic_solution_sparsity_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basic_solution_sparsity_dichotomy

private lemma exists_max_superset {V : Type*} (ℒ : Finset (Finset V)) {S : Finset V}
    (hS : S ∈ ℒ) : ∃ M ∈ ℒ, S ⊆ M ∧ ∀ T ∈ ℒ, M ⊆ T → T = M := by
  classical
  let C := ℒ.filter (S ⊆ ·)
  have hC : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := C.exists_max_image Finset.card hC
  have hM := Finset.mem_filter.mp hM_mem
  refine ⟨M, hM.1, hM.2, fun T hT hMT => ?_⟩
  have hTC : T ∈ C := Finset.mem_filter.mpr ⟨hT, Finset.Subset.trans hM.2 hMT⟩
  exact (Finset.eq_of_subset_of_card_le hMT (hM_max T hTC)).symm

private lemma lamMax_disjoint {V : Type*} {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    {M₁ M₂ : Finset V} (h1 : M₁ ∈ ℒ) (hmax1 : ∀ T ∈ ℒ, M₁ ⊆ T → T = M₁)
    (h2 : M₂ ∈ ℒ) (hmax2 : ∀ T ∈ ℒ, M₂ ⊆ T → T = M₂) (hne : M₁ ≠ M₂) :
    Disjoint M₁ M₂ := by
  rcases hlam M₁ h1 M₂ h2 with hdisj | h12 | h21
  · exact hdisj
  · exact absurd (hmax1 M₂ h2 h12).symm hne
  · exact absurd (hmax2 M₁ h1 h21) hne

open Classical in
/-- Inclusion-minimal children of `S` inside a laminar family `ℒ`, i.e., inclusion-maximal strict
subsets of `S` belonging to `ℒ`. -/
private noncomputable def lamChildren {V : Type*} (ℒ : Finset (Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  (ℒ.filter fun C => C ⊂ S).filter fun C => ∀ T ∈ ℒ, C ⊂ T → ¬(T ⊂ S)

private lemma lamChildren_mem {V : Type*} {ℒ : Finset (Finset V)} {S C : Finset V}
    (hC : C ∈ lamChildren ℒ S) : C ∈ ℒ ∧ C ⊂ S := by
  classical
  exact Finset.mem_filter.mp (Finset.mem_filter.mp hC).1

private lemma lamChildren_disjoint {V : Type*} {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    {S C₁ C₂ : Finset V} (h1 : C₁ ∈ lamChildren ℒ S) (h2 : C₂ ∈ lamChildren ℒ S)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  classical
  have hm1 := Finset.mem_filter.mp h1
  have hm2 := Finset.mem_filter.mp h2
  have hc1 := Finset.mem_filter.mp hm1.1
  have hc2 := Finset.mem_filter.mp hm2.1
  rcases hlam C₁ hc1.1 C₂ hc2.1 with hdisj | h12 | h21
  · exact hdisj
  · exact absurd hc2.2 (hm1.2 C₂ hc2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne⟩))
  · exact absurd hc1.2 (hm2.2 C₁ hc1.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h21, hne.symm⟩))

private lemma exists_child_superset {V : Type*} {ℒ : Finset (Finset V)} {S T : Finset V}
    (hT : T ∈ ℒ) (hTS : T ⊂ S) : ∃ C ∈ lamChildren ℒ S, T ⊆ C := by
  classical
  let sub := ℒ.filter fun U => U ⊂ S
  have hT_sub : T ∈ sub := Finset.mem_filter.mpr ⟨hT, hTS⟩
  obtain ⟨C, hC_sub, hTC, hC_max⟩ := exists_max_superset sub hT_sub
  refine ⟨C, Finset.mem_filter.mpr ⟨hC_sub, fun U hU hCU hUS => ?_⟩, hTC⟩
  have hEq := hC_max U (Finset.mem_filter.mpr ⟨hU, hUS⟩) hCU.subset
  exact hCU.ne hEq.symm

/-- Predicate stating that `S` is the unique inclusion-minimal set in `ℒ` containing `K`. -/
private def IsMinContaining {V : Type*} (ℒ : Finset (Finset V)) (K S : Finset V) : Prop :=
  S ∈ ℒ ∧ K ⊆ S ∧ ∀ T ∈ ℒ, K ⊆ T → S ⊆ T

private lemma isMinContaining_unique {V : Type*} {ℒ : Finset (Finset V)} {K S₁ S₂ : Finset V}
    (h1 : IsMinContaining ℒ K S₁) (h2 : IsMinContaining ℒ K S₂) : S₁ = S₂ :=
  Finset.Subset.antisymm (h1.2.2 S₂ h2.1 h2.2.1) (h2.2.2 S₁ h1.1 h1.2.1)

private lemma isMinContaining_iff_no_child {V : Type*} {ℒ : Finset (Finset V)}
    (hlam : IsLaminar ℒ) {K S : Finset V} (hS : S ∈ ℒ) (hK : K.Nonempty) :
    IsMinContaining ℒ K S ↔ K ⊆ S ∧ ∀ C ∈ lamChildren ℒ S, ¬(K ⊆ C) := by
  constructor
  · intro hmin
    refine ⟨hmin.2.1, fun C hC hKC => ?_⟩
    have hc := lamChildren_mem hC
    exact hc.2.not_subset (hmin.2.2 C hc.1 hKC)
  · rintro ⟨hKS, hno⟩
    refine ⟨hS, hKS, fun T hT hKT => ?_⟩
    obtain ⟨w, hw⟩ := hK
    have hnd : ¬Disjoint S T :=
      Finset.not_disjoint_iff.mpr ⟨w, hKS hw, hKT hw⟩
    rcases hlam S hS T hT with hdisj | hST | hTS
    · exact absurd hdisj hnd
    · exact hST
    · by_cases hEq : T = S
      · rw [hEq]
      · have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hEq⟩
        obtain ⟨C, hC, hTC⟩ := exists_child_superset hT hss
        exact absurd (Finset.Subset.trans hKT hTC) (hno C hC)

private lemma exists_isMinContaining {V : Type*} {ℒ : Finset (Finset V)} (hlam : IsLaminar ℒ)
    {K : Finset V} (hK : K.Nonempty) (hex : ∃ T ∈ ℒ, K ⊆ T) :
    ∃ S ∈ ℒ, IsMinContaining ℒ K S := by
  classical
  let C := ℒ.filter (K ⊆ ·)
  have hC : C.Nonempty := by
    obtain ⟨T, hT, hKT⟩ := hex
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hKT⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := C.exists_min_image Finset.card hC
  have hS := Finset.mem_filter.mp hS_mem
  refine ⟨S, hS.1, hS.1, hS.2, fun T hT hKT => ?_⟩
  obtain ⟨w, hw⟩ := hK
  have hnd : ¬Disjoint S T := Finset.not_disjoint_iff.mpr ⟨w, hS.2 hw, hKT hw⟩
  rcases hlam S hS.1 T hT with hdisj | hST | hTS
  · exact absurd hdisj hnd
  · exact hST
  · have hTC : T ∈ C := Finset.mem_filter.mpr ⟨hT, hKT⟩
    have hEq := Finset.eq_of_subset_of_card_le hTS (hS_min T hTC)
    rw [hEq]

open Classical in
private lemma sum_ite_isMinContaining_le {V : Type*} (ℒ : Finset (Finset V)) (K : Finset V)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ S ∈ ℒ, (if IsMinContaining ℒ K S then c else 0) ≤ c := by
  by_cases hex : ∃ S ∈ ℒ, IsMinContaining ℒ K S
  · obtain ⟨S₀, hS₀_mem, hS₀⟩ := hex
    rw [Finset.sum_eq_single S₀]
    · simp [hS₀]
    · intro S _ hne
      exact ite_eq_right_iff.mpr fun h => absurd (isMinContaining_unique h hS₀) hne
    · intro hnot
      exact absurd hS₀_mem hnot
  · push Not at hex
    have hzero : ∑ S ∈ ℒ, (if IsMinContaining ℒ K S then c else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun h => absurd h (hex S hS)
    linarith

open Classical in
/-- **Theorem B2 (`laminar_card_le_two_mul_union_sub_maximal`)**: Exact sharp cardinality bound
`|ℒ| + c(ℒ) ≤ 2 |⋃ ℒ|` for every laminar family `ℒ` of nonempty subsets, where `c(ℒ)` is the
number of inclusion-maximal elements of `ℒ`. -/
theorem laminar_card_le_two_mul_union_sub_maximal {V : Type*} [DecidableEq V]
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (hne : ∀ S ∈ ℒ, S.Nonempty) :
    ℒ.card + (ℒ.filter fun M => ∀ T ∈ ℒ, M ⊆ T → T = M).card ≤ 2 * (ℒ.biUnion id).card := by
  have hmain :
      ∀ n : ℕ, ∀ ℱ : Finset (Finset V), ℱ.card = n → IsLaminar ℱ →
        (∀ S ∈ ℱ, S.Nonempty) →
        ℱ.card + (ℱ.filter fun M => ∀ T ∈ ℱ, M ⊆ T → T = M).card ≤
          2 * (ℱ.biUnion id).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ℱ hcard hlamF hneF
      let MaxF := ℱ.filter fun M => ∀ T ∈ ℱ, M ⊆ T → T = M
      by_cases h0 : ℱ = ∅
      · subst h0; simp
      · have hF_ne : ℱ.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        have hMax_ne : MaxF.Nonempty := by
          obtain ⟨S, hS⟩ := hF_ne
          obtain ⟨M, hM, _, hM_max⟩ := exists_max_superset ℱ hS
          exact ⟨M, Finset.mem_filter.mpr ⟨hM, hM_max⟩⟩
        have hMax_disj : (MaxF : Set (Finset V)).PairwiseDisjoint id := by
          intro M₁ h1 M₂ h2 hneM
          have hm1 := Finset.mem_filter.mp h1
          have hm2 := Finset.mem_filter.mp h2
          exact lamMax_disjoint hlamF hm1.1 hm1.2 hm2.1 hm2.2 hneM
        have hunion_eq : ℱ.biUnion id = MaxF.biUnion id := by
          ext v
          simp only [Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨S, hS, hvS⟩
            obtain ⟨M, hM, hSM, hM_max⟩ := exists_max_superset ℱ hS
            exact ⟨M, Finset.mem_filter.mpr ⟨hM, hM_max⟩, hSM hvS⟩
          · rintro ⟨M, hM, hvM⟩
            exact ⟨M, (Finset.mem_filter.mp hM).1, hvM⟩
        have hunion_card : (ℱ.biUnion id).card = ∑ M ∈ MaxF, M.card := by
          rw [hunion_eq, Finset.card_biUnion hMax_disj]
          rfl
        by_cases hge2 : 2 ≤ MaxF.card
        · let sub : Finset V → Finset (Finset V) := fun M => ℱ.filter (· ⊆ M)
          have hsub_lt : ∀ M ∈ MaxF, (sub M).card < n := by
            intro M hM
            have hlt : 1 < MaxF.card := by omega
            obtain ⟨M', hM', hneM⟩ := Finset.exists_mem_ne hlt M
            have hM'_in : M' ∈ ℱ := (Finset.mem_filter.mp hM').1
            have hM'_not : M' ∉ sub M := by
              intro hmem
              have hsubM : M' ⊆ M := (Finset.mem_filter.mp hmem).2
              exact hneM ((Finset.mem_filter.mp hM').2 M (Finset.mem_filter.mp hM).1 hsubM).symm
            rw [← hcard]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
                ⟨M', hM'_in, hM'_not⟩)
          have hsub_bound : ∀ M ∈ MaxF, (sub M).card + 1 ≤ 2 * M.card := by
            intro M hM
            have hM_in : M ∈ ℱ := (Finset.mem_filter.mp hM).1
            have hsub_lam : IsLaminar (sub M) := fun A hA B hB =>
              hlamF A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
            have hsub_ne : ∀ S ∈ sub M, S.Nonempty := fun S hS =>
              hneF S (Finset.mem_filter.mp hS).1
            have hih := ih (sub M).card (hsub_lt M hM) (sub M) rfl hsub_lam hsub_ne
            have hmax_sub :
                ((sub M).filter fun X => ∀ T ∈ sub M, X ⊆ T → T = X) = {M} := by
              refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun X hX => ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM_in, Finset.Subset.rfl⟩,
                  fun T hT hMT => Finset.Subset.antisymm (Finset.mem_filter.mp hT).2 hMT⟩
              · have hX1 := Finset.mem_filter.mp hX
                have hXM : X ⊆ M := (Finset.mem_filter.mp hX1.1).2
                exact (hX1.2 M (Finset.mem_filter.mpr ⟨hM_in, Finset.Subset.rfl⟩) hXM).symm
            have hbiU : (sub M).biUnion id = M := by
              ext v
              simp only [Finset.mem_biUnion, id_eq]
              constructor
              · rintro ⟨S, hS, hv⟩
                exact (Finset.mem_filter.mp hS).2 hv
              · intro hv
                exact ⟨M, Finset.mem_filter.mpr ⟨hM_in, Finset.Subset.rfl⟩, hv⟩
            rw [hmax_sub, Finset.card_singleton, hbiU] at hih
            exact hih
          have hpart : ℱ = MaxF.biUnion sub := by
            ext S
            simp only [Finset.mem_biUnion]
            constructor
            · intro hS
              obtain ⟨M, hM, hSM, hM_max⟩ := exists_max_superset ℱ hS
              exact ⟨M, Finset.mem_filter.mpr ⟨hM, hM_max⟩, Finset.mem_filter.mpr ⟨hS, hSM⟩⟩
            · rintro ⟨M, _, hS⟩
              exact (Finset.mem_filter.mp hS).1
          have hsub_disj : (MaxF : Set (Finset V)).PairwiseDisjoint sub := by
            intro M₁ h1 M₂ h2 hneM
            change Disjoint (sub M₁) (sub M₂)
            rw [Finset.disjoint_left]
            intro S hS1 hS2
            have hS_ne : S.Nonempty := hneF S (Finset.mem_filter.mp hS1).1
            obtain ⟨v, hv⟩ := hS_ne
            have hdisj := hMax_disj h1 h2 hneM
            exact Finset.disjoint_left.mp hdisj
              ((Finset.mem_filter.mp hS1).2 hv) ((Finset.mem_filter.mp hS2).2 hv)
          have hcard_sum : ℱ.card = ∑ M ∈ MaxF, (sub M).card := by
            rw [hpart, Finset.card_biUnion hsub_disj]
          have htot := Finset.sum_le_sum hsub_bound
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.mul_sum, ← hcard_sum, ← hunion_card] at htot
          exact htot
        · have hMax_card1 : MaxF.card = 1 := by
            have := Finset.card_pos.mpr hMax_ne
            omega
          obtain ⟨M, hMax_eq⟩ := Finset.card_eq_one.mp hMax_card1
          have hM_mem : M ∈ MaxF := by rw [hMax_eq]; exact Finset.mem_singleton_self M
          have hM_in : M ∈ ℱ := (Finset.mem_filter.mp hM_mem).1
          have hbiU_eq : ℱ.biUnion id = M := by
            simp [hunion_eq, hMax_eq]
          let ℱ' := ℱ.erase M
          have hcard' : ℱ'.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hM_in
          have hF_eq : ℱ.card = ℱ'.card + 1 := (Finset.card_erase_add_one hM_in).symm
          have hlam' : IsLaminar ℱ' := fun A hA B hB =>
            hlamF A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)
          have hne' : ∀ S ∈ ℱ', S.Nonempty := fun S hS =>
            hneF S (Finset.mem_of_mem_erase hS)
          let Max' := ℱ'.filter fun X => ∀ T ∈ ℱ', X ⊆ T → T = X
          have hih' := ih ℱ'.card hcard' ℱ' rfl hlam' hne'
          by_cases hℱ'_empty : ℱ' = ∅
          · have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr (hneF M hM_in)
            rw [hF_eq, hℱ'_empty, Finset.card_empty, hMax_card1, hbiU_eq]
            omega
          · have hMax'_ne : Max'.Nonempty := by
              obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hℱ'_empty
              obtain ⟨X, hX, _, hX_max⟩ := exists_max_superset ℱ' hS
              exact ⟨X, Finset.mem_filter.mpr ⟨hX, hX_max⟩⟩
            have hbiU'_sub : ℱ'.biUnion id ⊆ M := by
              rw [← hbiU_eq]
              exact Finset.biUnion_subset_biUnion_of_subset_left id (Finset.erase_subset M ℱ)
            by_cases hMax'_ge2 : 2 ≤ Max'.card
            · have hcard_le : (ℱ'.biUnion id).card ≤ M.card := Finset.card_le_card hbiU'_sub
              dsimp only [Max'] at hMax'_ge2
              rw [hF_eq, hMax_card1, hbiU_eq]
              omega
            · have hMax'_card1 : Max'.card = 1 := by
                have := Finset.card_pos.mpr hMax'_ne
                omega
              obtain ⟨M', hMax'_eq⟩ := Finset.card_eq_one.mp hMax'_card1
              have hM'_mem : M' ∈ Max' := by rw [hMax'_eq]; exact Finset.mem_singleton_self M'
              have hM'_in' : M' ∈ ℱ' := (Finset.mem_filter.mp hM'_mem).1
              have hM'_ne : M' ≠ M := (Finset.mem_erase.mp hM'_in').1
              have hM'_in : M' ∈ ℱ := (Finset.mem_erase.mp hM'_in').2
              have hM'_sub : M' ⊆ M := by
                obtain ⟨R, hR, hM'R, hR_max⟩ := exists_max_superset ℱ hM'_in
                have hR_mem : R ∈ MaxF := Finset.mem_filter.mpr ⟨hR, hR_max⟩
                rw [hMax_eq, Finset.mem_singleton] at hR_mem
                rwa [← hR_mem]
              have hM'_lt : M'.card < M.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM'_sub, hM'_ne⟩)
              have hbiU'_eq : ℱ'.biUnion id = M' := by
                ext v
                simp only [Finset.mem_biUnion, id_eq]
                constructor
                · rintro ⟨S, hS, hv⟩
                  obtain ⟨R, hR, hSR, hR_max⟩ := exists_max_superset ℱ' hS
                  have hR_mem : R ∈ Max' := Finset.mem_filter.mpr ⟨hR, hR_max⟩
                  rw [hMax'_eq, Finset.mem_singleton] at hR_mem
                  rw [← hR_mem]
                  exact hSR hv
                · intro hv
                  exact ⟨M', hM'_in', hv⟩
              dsimp only [Max'] at hMax'_card1
              rw [hMax'_card1, hbiU'_eq] at hih'
              rw [hF_eq, hMax_card1, hbiU_eq]
              omega
  exact hmain ℒ.card ℒ rfl hlam hne

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.laminar_card_le_two_mul_union_sub_maximal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laminar_card_le_two_mul_union_sub_maximal

/-- **Corollary B2a (`laminar_card_le_two_mul_card_sub_one`)**: Every laminar family of nonempty
subsets of a nonempty finite universe `V` has cardinality at most `2 * |V| - 1`. -/
theorem laminar_card_le_two_mul_card_sub_one {V : Type*} [Fintype V]
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (hne : ∀ S ∈ ℒ, S.Nonempty)
    (hV : 0 < Fintype.card V) :
    ℒ.card ≤ 2 * Fintype.card V - 1 := by
  classical
  by_cases h0 : ℒ = ∅
  · subst h0; simp
  · have hbound := laminar_card_le_two_mul_union_sub_maximal ℒ hlam hne
    have hMax_pos : 1 ≤ (ℒ.filter fun M => ∀ T ∈ ℒ, M ⊆ T → T = M).card := by
      obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨M, hM, _, hM_max⟩ := exists_max_superset ℒ hS
      exact Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hM, hM_max⟩⟩
    have hstep : ℒ.card + 1 ≤ 2 * (ℒ.biUnion id).card :=
      le_trans (Nat.add_le_add_left (by convert hMax_pos) ℒ.card) hbound
    have hU_le : (ℒ.biUnion id).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.laminar_card_le_two_mul_card_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laminar_card_le_two_mul_card_sub_one

/-- **Theorem B3 (`jain_laminar_cut_half_theorem`)**: Five-line algebraic token-charging proof of
Jain's (2001) `1/2`-theorem: every nonempty linearly independent laminar tight cut basis with
integer requirements `f(S) ≥ 1` has an edge `e` with `1/2 ≤ x*(e)`. -/
theorem jain_laminar_cut_half_theorem {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (_hloop : ∀ e, u e ≠ v e)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ)
    (hcard : ℒ.card = Fintype.card E) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (hf_pos : ∀ S ∈ ℒ, 1 ≤ f S)
    (htight : ∀ S ∈ ℒ, ∑ e : E, (if (u e ∈ S) ≠ (v e ∈ S) then x e else 0) = (f S : ℝ))
    (hindep : LinearIndependent ℝ
      (fun S : {S : Finset V // S ∈ ℒ} => fun e : E =>
        if (u e ∈ S.1) ≠ (v e ∈ S.1) then (1 : ℝ) else 0)) :
    ∃ e : E, (1 / 2 : ℝ) ≤ x e := by
  classical
  by_contra hlt
  push Not at hlt
  let tok : E → Finset V → ℝ := fun e S =>
    (if IsMinContaining ℒ {u e} S then x e else 0) +
    (if IsMinContaining ℒ {v e} S then x e else 0) +
    (if IsMinContaining ℒ {u e, v e} S then 1 - 2 * x e else 0)
  have htok_nonneg : ∀ e S, 0 ≤ tok e S := fun e S => by
    dsimp [tok]
    have h1 : 0 ≤ if IsMinContaining ℒ {u e} S then x e else 0 := by
      split_ifs <;> linarith [(hx e).1]
    have h2 : 0 ≤ if IsMinContaining ℒ {v e} S then x e else 0 := by
      split_ifs <;> linarith [(hx e).1]
    have h3 : 0 ≤ if IsMinContaining ℒ {u e, v e} S then 1 - 2 * x e else 0 := by
      split_ifs <;> linarith [hlt e]
    linarith
  have htok_edge_le : ∀ e : E, ∑ S ∈ ℒ, tok e S ≤ 1 := by
    intro e
    dsimp [tok]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := sum_ite_isMinContaining_le ℒ {u e} (le_of_lt (hx e).1)
    have h2 := sum_ite_isMinContaining_le ℒ {v e} (le_of_lt (hx e).1)
    have h3 := sum_ite_isMinContaining_le ℒ {u e, v e} (c := 1 - 2 * x e) (by linarith [hlt e])
    linarith
  have htok_ident : ∀ S ∈ ℒ, ∀ e : E,
      tok e S =
        (if IsMinContaining ℒ {u e, v e} S then (1 : ℝ) else 0) +
        ((if (u e ∈ S) ≠ (v e ∈ S) then (1 : ℝ) else 0) -
          ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0)) * x e := by
    intro S hS e
    have hmin_u : IsMinContaining ℒ {u e} S ↔ u e ∈ S ∧ ∀ C ∈ lamChildren ℒ S, u e ∉ C := by
      simpa [Finset.singleton_subset_iff] using
        isMinContaining_iff_no_child hlam hS (Finset.singleton_nonempty (u e))
    have hmin_v : IsMinContaining ℒ {v e} S ↔ v e ∈ S ∧ ∀ C ∈ lamChildren ℒ S, v e ∉ C := by
      simpa [Finset.singleton_subset_iff] using
        isMinContaining_iff_no_child hlam hS (Finset.singleton_nonempty (v e))
    have hmin_uv :
        IsMinContaining ℒ {u e, v e} S ↔
          (u e ∈ S ∧ v e ∈ S) ∧ ∀ C ∈ lamChildren ℒ S, ¬(u e ∈ C ∧ v e ∈ C) := by
      simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        isMinContaining_iff_no_child hlam hS (Finset.insert_nonempty (u e) {v e})
    have huniq_child : ∀ w : V, ∀ C₁ ∈ lamChildren ℒ S, ∀ C₂ ∈ lamChildren ℒ S,
        w ∈ C₁ → w ∈ C₂ → C₁ = C₂ := by
      intro w C₁ hC₁ C₂ hC₂ hw1 hw2
      by_contra hne
      exact Finset.disjoint_left.mp (lamChildren_disjoint hlam hC₁ hC₂ hne) hw1 hw2
    have hchild_sub : ∀ C ∈ lamChildren ℒ S, C ⊆ S := fun C hC => (lamChildren_mem hC).2.subset
    dsimp [tok]
    by_cases huC : ∃ C ∈ lamChildren ℒ S, u e ∈ C
    · obtain ⟨Cu, hCu_mem, huCu⟩ := huC
      have huS : u e ∈ S := hchild_sub Cu hCu_mem huCu
      have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => (hmin_u.mp h).2 Cu hCu_mem huCu
      by_cases hvC : ∃ C ∈ lamChildren ℒ S, v e ∈ C
      · obtain ⟨Cv, hCv_mem, hvCv⟩ := hvC
        have hvS : v e ∈ S := hchild_sub Cv hCv_mem hvCv
        have hmin_v_f : ¬IsMinContaining ℒ {v e} S := fun h => (hmin_v.mp h).2 Cv hCv_mem hvCv
        by_cases hCuCv : Cu = Cv
        · subst hCuCv
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S :=
            fun h => (hmin_uv.mp h).2 Cu hCu_mem ⟨huCu, hvCv⟩
          have hsumC :
              ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun C hC => ?_
            by_cases hEq : C = Cu
            · subst hEq; simp [huCu, hvCv]
            · have huN : u e ∉ C := fun h => hEq (huniq_child (u e) C hC Cu hCu_mem h huCu)
              have hvN : v e ∉ C := fun h => hEq (huniq_child (v e) C hC Cu hCu_mem h hvCv)
              simp [huN, hvN]
          rw [hsumC]
          simp [hmin_u_f, hmin_v_f, hmin_uv_f, huS, hvS]
        · have hmin_uv_t : IsMinContaining ℒ {u e, v e} S := by
            rw [hmin_uv]
            refine ⟨⟨huS, hvS⟩, fun C hC ⟨huC', hvC'⟩ => hCuCv ?_⟩
            exact (huniq_child (u e) Cu hCu_mem C hC huCu huC').trans
              (huniq_child (v e) C hC Cv hCv_mem hvC' hvCv)
          have hsumC :
              ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 2 := by
            have hsub2 : ({Cu, Cv} : Finset (Finset V)) ⊆ lamChildren ℒ S := by
              intro C hC
              simp only [Finset.mem_insert, Finset.mem_singleton] at hC
              rcases hC with rfl | rfl <;> assumption
            rw [← Finset.sum_subset hsub2]
            · rw [Finset.sum_pair hCuCv]
              have hv_not_Cu : v e ∉ Cu := fun h =>
                hCuCv (huniq_child (v e) Cu hCu_mem Cv hCv_mem h hvCv)
              have hu_not_Cv : u e ∉ Cv := fun h =>
                hCuCv (huniq_child (u e) Cu hCu_mem Cv hCv_mem huCu h)
              simp [huCu, hv_not_Cu, hu_not_Cv, hvCv]
              norm_num
            · intro C hC hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have huN : u e ∉ C := fun h => hnot.1 (huniq_child (u e) C hC Cu hCu_mem h huCu)
              have hvN : v e ∉ C := fun h => hnot.2 (huniq_child (v e) C hC Cv hCv_mem h hvCv)
              simp [huN, hvN]
          rw [hsumC]
          simp [hmin_u_f, hmin_v_f, hmin_uv_t, huS, hvS]
          ring
      · push Not at hvC
        have hsumC :
            ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single Cu]
          · simp [huCu, hvC Cu hCu_mem]
          · intro C hC hne
            have huN : u e ∉ C := fun h => hne (huniq_child (u e) C hC Cu hCu_mem h huCu)
            simp [huN, hvC C hC]
          · intro hnot; exact absurd hCu_mem hnot
        rw [hsumC]
        by_cases hvS : v e ∈ S
        · have hmin_v_t : IsMinContaining ℒ {v e} S := hmin_v.mpr ⟨hvS, hvC⟩
          have hmin_uv_t : IsMinContaining ℒ {u e, v e} S :=
            hmin_uv.mpr ⟨⟨huS, hvS⟩, fun C hC h => hvC C hC h.2⟩
          simp [hmin_u_f, hmin_v_t, hmin_uv_t, huS, hvS]
          ring
        · have hmin_v_f : ¬IsMinContaining ℒ {v e} S := fun h => hvS (hmin_v.mp h).1
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => hvS (hmin_uv.mp h).1.2
          simp [hmin_u_f, hmin_v_f, hmin_uv_f, huS, hvS]
    · push Not at huC
      by_cases hvC : ∃ C ∈ lamChildren ℒ S, v e ∈ C
      · obtain ⟨Cv, hCv_mem, hvCv⟩ := hvC
        have hvS : v e ∈ S := hchild_sub Cv hCv_mem hvCv
        have hmin_v_f : ¬IsMinContaining ℒ {v e} S := fun h => (hmin_v.mp h).2 Cv hCv_mem hvCv
        have hsumC :
            ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single Cv]
          · simp [huC Cv hCv_mem, hvCv]
          · intro C hC hne
            have hvN : v e ∉ C := fun h => hne (huniq_child (v e) C hC Cv hCv_mem h hvCv)
            simp [huC C hC, hvN]
          · intro hnot; exact absurd hCv_mem hnot
        rw [hsumC]
        by_cases huS : u e ∈ S
        · have hmin_u_t : IsMinContaining ℒ {u e} S := hmin_u.mpr ⟨huS, huC⟩
          have hmin_uv_t : IsMinContaining ℒ {u e, v e} S :=
            hmin_uv.mpr ⟨⟨huS, hvS⟩, fun C hC h => huC C hC h.1⟩
          simp [hmin_u_t, hmin_v_f, hmin_uv_t, huS, hvS]
          ring
        · have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => huS (hmin_u.mp h).1
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => huS (hmin_uv.mp h).1.1
          simp [hmin_u_f, hmin_v_f, hmin_uv_f, huS, hvS]
      · push Not at hvC
        have hsumC :
            ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun C hC => by simp [huC C hC, hvC C hC]
        rw [hsumC]
        by_cases huS : u e ∈ S <;> by_cases hvS : v e ∈ S
        · have hmin_u_t : IsMinContaining ℒ {u e} S := hmin_u.mpr ⟨huS, huC⟩
          have hmin_v_t : IsMinContaining ℒ {v e} S := hmin_v.mpr ⟨hvS, hvC⟩
          have hmin_uv_t : IsMinContaining ℒ {u e, v e} S :=
            hmin_uv.mpr ⟨⟨huS, hvS⟩, fun C hC h => huC C hC h.1⟩
          simp [hmin_u_t, hmin_v_t, hmin_uv_t, huS, hvS]
          ring
        · have hmin_u_t : IsMinContaining ℒ {u e} S := hmin_u.mpr ⟨huS, huC⟩
          have hmin_v_f : ¬IsMinContaining ℒ {v e} S := fun h => hvS (hmin_v.mp h).1
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => hvS (hmin_uv.mp h).1.2
          simp [hmin_u_t, hmin_v_f, hmin_uv_f, huS, hvS]
        · have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => huS (hmin_u.mp h).1
          have hmin_v_t : IsMinContaining ℒ {v e} S := hmin_v.mpr ⟨hvS, hvC⟩
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => huS (hmin_uv.mp h).1.1
          simp [hmin_u_f, hmin_v_t, hmin_uv_f, huS, hvS]
        · have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => huS (hmin_u.mp h).1
          have hmin_v_f : ¬IsMinContaining ℒ {v e} S := fun h => hvS (hmin_v.mp h).1
          have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => huS (hmin_uv.mp h).1.1
          simp [hmin_u_f, hmin_v_f, hmin_uv_f, huS, hvS]
  have hset_ge1 : ∀ S ∈ ℒ, (1 : ℝ) ≤ ∑ e : E, tok e S := by
    intro S hS
    have hsum_int :
        ∑ e : E, tok e S =
          ((((Finset.univ.filter fun e : E => IsMinContaining ℒ {u e, v e} S).card : ℤ) +
            f S - ∑ C ∈ lamChildren ℒ S, f C : ℤ) : ℝ) := by
      have h1 :
          ∑ e : E, tok e S =
            (∑ e : E, if IsMinContaining ℒ {u e, v e} S then (1 : ℝ) else 0) +
            (∑ e : E, (if (u e ∈ S) ≠ (v e ∈ S) then x e else 0)) -
            ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if (u e ∈ C) ≠ (v e ∈ C) then x e else 0) := by
        rw [Finset.sum_congr rfl fun e _ => htok_ident S hS e, Finset.sum_add_distrib]
        have h2 :
            ∑ e : E,
                ((if (u e ∈ S) ≠ (v e ∈ S) then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0)) * x e =
              (∑ e : E, if (u e ∈ S) ≠ (v e ∈ S) then x e else 0) -
                ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if (u e ∈ C) ≠ (v e ∈ C) then x e else 0) := by
          have hsub :
              ∀ e : E,
                ((if (u e ∈ S) ≠ (v e ∈ S) then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0)) * x e =
                (if (u e ∈ S) ≠ (v e ∈ S) then x e else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then x e else 0) := by
            intro e
            rw [sub_mul, Finset.sum_mul]
            congr 1
            · split_ifs <;> ring
            · refine Finset.sum_congr rfl fun C _ => ?_
              split_ifs <;> ring
          rw [Finset.sum_congr rfl fun e _ => hsub e, Finset.sum_sub_distrib, Finset.sum_comm]
        rw [h2]
        ring
      rw [h1, htight S hS]
      have hch :
          ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if (u e ∈ C) ≠ (v e ∈ C) then x e else 0) =
            ∑ C ∈ lamChildren ℒ S, (f C : ℝ) :=
        Finset.sum_congr rfl fun C hC => htight C (lamChildren_mem hC).1
      rw [hch]
      have hcnt :
          (∑ e : E, if IsMinContaining ℒ {u e, v e} S then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun e : E => IsMinContaining ℒ {u e, v e} S).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [hcnt]
      push_cast
      ring
    have hsum_pos : 0 < ∑ e : E, tok e S := by
      have hex_pos : ∃ e : E, 0 < tok e S := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ e : E, tok e S = 0 := fun e => le_antisymm (hnone e) (htok_nonneg e S)
        have hc0 : ∀ e : E,
            (if (u e ∈ S) ≠ (v e ∈ S) then (1 : ℝ) else 0) -
              ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) = 0 := by
          intro e
          have h0 := hall0 e
          have huv0 : ¬IsMinContaining ℒ {u e, v e} S := by
            intro hmem
            have hge : 1 - 2 * x e ≤ tok e S := by
              dsimp [tok]
              have h1 : 0 ≤ if IsMinContaining ℒ {u e} S then x e else 0 := by
                split_ifs <;> linarith [(hx e).1]
              have h2 : 0 ≤ if IsMinContaining ℒ {v e} S then x e else 0 := by
                split_ifs <;> linarith [(hx e).1]
              simp only [hmem, ↓reduceIte]
              linarith
            linarith [hlt e]
          have hid := htok_ident S hS e
          rw [h0, ite_eq_right_iff.mpr fun h => absurd h huv0, zero_add] at hid
          exact (mul_eq_zero.mp hid.symm).resolve_right (ne_of_gt (hx e).1)
        let g : {T : Finset V // T ∈ ℒ} → ℝ := fun T =>
          if T.1 = S then 1 else if T.1 ∈ lamChildren ℒ S then -1 else 0
        have hlin : ∑ T : {T : Finset V // T ∈ ℒ},
            g T • (fun e : E => if (u e ∈ T.1) ≠ (v e ∈ T.1) then (1 : ℝ) else 0) = 0 := by
          funext e
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hsum_eq :
              ∑ T : {T : Finset V // T ∈ ℒ},
                  g T * (if (u e ∈ T.1) ≠ (v e ∈ T.1) then (1 : ℝ) else 0) =
                (if (u e ∈ S) ≠ (v e ∈ S) then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0) := by
            rw [Finset.sum_coe_sort ℒ (fun T =>
              (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
                (if (u e ∈ T) ≠ (v e ∈ T) then (1 : ℝ) else 0))]
            rw [← Finset.add_sum_erase _ _ hS]
            simp only [↓reduceIte, one_mul]
            have herase :
                ∑ T ∈ ℒ.erase S,
                    (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
                      (if (u e ∈ T) ≠ (v e ∈ T) then (1 : ℝ) else 0) =
                  -(∑ C ∈ lamChildren ℒ S, (if (u e ∈ C) ≠ (v e ∈ C) then (1 : ℝ) else 0)) := by
              have hsub : lamChildren ℒ S ⊆ ℒ.erase S := fun C hC =>
                Finset.mem_erase.mpr ⟨(lamChildren_mem hC).2.ne, (lamChildren_mem hC).1⟩
              rw [← Finset.sum_subset hsub]
              · rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun C hC => ?_
                have hne : C ≠ S := (lamChildren_mem hC).2.ne
                simp only [hne, ↓reduceIte, hC]
                split_ifs <;> ring
              · intro T hT hnot
                have hne : T ≠ S := (Finset.mem_erase.mp hT).1
                simp [hne, hnot]
            rw [herase]
            ring
          rw [hsum_eq, hc0 e]
        have hgS := Fintype.linearIndependent_iff.mp hindep g hlin ⟨S, hS⟩
        simp [g] at hgS
      obtain ⟨e₀, he₀⟩ := hex_pos
      exact lt_of_lt_of_le he₀ (Finset.single_le_sum (fun e _ => htok_nonneg e S)
        (Finset.mem_univ e₀))
    rw [hsum_int] at hsum_pos ⊢
    set z : ℤ := ((Finset.univ.filter fun e : E => IsMinContaining ℒ {u e, v e} S).card : ℤ) +
      f S - ∑ C ∈ lamChildren ℒ S, f C
    have hz_pos : (0 : ℤ) < z := by exact_mod_cast hsum_pos
    have hz_ge1 : (1 : ℤ) ≤ z := by omega
    exact_mod_cast hz_ge1
  have hℒ_ne : ℒ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S₀, hS₀⟩ := hℒ_ne
  obtain ⟨R, hR_mem, _, hR_max⟩ := exists_max_superset ℒ hS₀
  have hex_cross : ∃ e₀ : E, (u e₀ ∈ R) ≠ (v e₀ ∈ R) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ e : E, (if (u e ∈ R) ≠ (v e ∈ R) then x e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => ite_eq_right_iff.mpr fun h => False.elim (h (hnone e))
    rw [htight R hR_mem] at hzero
    have h1 : (1 : ℝ) ≤ (f R : ℝ) := by exact_mod_cast hf_pos R hR_mem
    linarith
  obtain ⟨e₀, he₀_cross⟩ := hex_cross
  have hno_uv : ∀ S ∈ ℒ, ¬IsMinContaining ℒ {u e₀, v e₀} S := by
    intro S hS hmin
    have huS : u e₀ ∈ S := hmin.2.1 (by simp)
    have hvS : v e₀ ∈ S := hmin.2.1 (by simp)
    have hnot_sub : ¬(S ⊆ R) := by
      intro hSR
      exact he₀_cross (propext (iff_of_true (hSR huS) (hSR hvS)))
    have hnd : ¬Disjoint R S := by
      by_cases huR : u e₀ ∈ R
      · exact Finset.not_disjoint_iff.mpr ⟨u e₀, huR, huS⟩
      · have hvR : v e₀ ∈ R := by
          by_contra hvR
          exact he₀_cross (propext (iff_of_false huR hvR))
        exact Finset.not_disjoint_iff.mpr ⟨v e₀, hvR, hvS⟩
    rcases hlam R hR_mem S hS with hdisj | hRS | hSR
    · exact hnd hdisj
    · have hEq := hR_max S hS hRS
      rw [hEq] at hnot_sub
      exact hnot_sub Finset.Subset.rfl
    · exact hnot_sub hSR
  have he₀_strict : ∑ S ∈ ℒ, tok e₀ S < 1 := by
    dsimp [tok]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := sum_ite_isMinContaining_le ℒ {u e₀} (le_of_lt (hx e₀).1)
    have h2 := sum_ite_isMinContaining_le ℒ {v e₀} (le_of_lt (hx e₀).1)
    have h3 : ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e₀, v e₀} S then 1 - 2 * x e₀ else 0) = 0 :=
      Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun h => absurd h (hno_uv S hS)
    linarith [hlt e₀]
  have hlow_tot : (ℒ.card : ℝ) ≤ ∑ S ∈ ℒ, ∑ e : E, tok e S := by
    calc
      (ℒ.card : ℝ) = ∑ _S ∈ ℒ, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ ℒ, ∑ e : E, tok e S := Finset.sum_le_sum hset_ge1
  have hup_tot : ∑ e : E, ∑ S ∈ ℒ, tok e S < (Fintype.card E : ℝ) := by
    calc
      ∑ e : E, ∑ S ∈ ℒ, tok e S < ∑ _e : E, (1 : ℝ) :=
        Finset.sum_lt_sum (fun e _ => htok_edge_le e) ⟨e₀, Finset.mem_univ e₀, he₀_strict⟩
      _ = (Fintype.card E : ℝ) := by simp
  rw [Finset.sum_comm] at hlow_tot
  have hcard_real : (ℒ.card : ℝ) = (Fintype.card E : ℝ) := by exact_mod_cast hcard
  linarith

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.jain_laminar_cut_half_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jain_laminar_cut_half_theorem

/-- **Theorem B4 (`singh_lau_r_uniform_token_charging`)**: Eight-line algebraic token-charging
proof for ALL `r ≥ 2`: every linearly independent laminar-plus-degree fractional basis on an
`r`-bounded hypergraph (`1 ≤ |e| ≤ r`) has some `v ∈ W` with `|δ_E(v)| ≤ B_v + r - 1`. -/
theorem singh_lau_r_uniform_token_charging {V E : Type*} [Fintype E] [DecidableEq V]
    (edge : E → Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hne : ∀ e, (edge e).Nonempty) (hsize : ∀ e, (edge e).card ≤ r)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (W : Finset V)
    (hcard : Fintype.card E = ℒ.card + W.card) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (B : V → ℤ)
    (htightL : ∀ S ∈ ℒ, ∑ e : E, (if edge e ⊆ S then x e else 0) = (f S : ℝ))
    (htightW : ∀ v ∈ W, ∑ e : E, (if v ∈ edge e then x e else 0) = (B v : ℝ))
    (hindep : LinearIndependent ℝ (Sum.elim
      (fun S : {S // S ∈ ℒ} => fun e : E => if edge e ⊆ S.1 then (1 : ℝ) else 0)
      (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0))) :
    ∃ v ∈ W, ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℤ) ≤ B v + r - 1 := by
  classical
  by_contra hbig
  push Not at hbig
  have hW_ge : ∀ v ∈ W, (r : ℝ) ≤ ∑ e : E, (if v ∈ edge e then 1 - x e else 0) := by
    intro v hv
    have hsplit :
        ∑ e : E, (if v ∈ edge e then 1 - x e else 0) =
          ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℝ) -
            ∑ e : E, (if v ∈ edge e then x e else 0) := by
      have hsub :
          ∀ e : E, (if v ∈ edge e then 1 - x e else 0) =
            (if v ∈ edge e then (1 : ℝ) else 0) - (if v ∈ edge e then x e else 0) := by
        intro e; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun e _ => hsub e, Finset.sum_sub_distrib, Finset.card_filter,
        Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    rw [hsplit, htightW v hv]
    have h1 := hbig v hv
    have h2 : (B v : ℝ) + (r : ℝ) ≤ ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℝ) := by
      have h3 : B v + (r : ℤ) ≤ ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℤ) := by
        omega
      exact_mod_cast h3
    linarith
  have hmin_sub_ident : ∀ S ∈ ℒ, ∀ e : E,
      (if IsMinContaining ℒ (edge e) S then (1 : ℝ) else 0) =
        (if edge e ⊆ S then (1 : ℝ) else 0) -
          ∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then (1 : ℝ) else 0) := by
    intro S hS e
    have hiff := isMinContaining_iff_no_child hlam hS (hne e)
    by_cases hexC : ∃ C ∈ lamChildren ℒ S, edge e ⊆ C
    · obtain ⟨C₀, hC₀_mem, heC₀⟩ := hexC
      have heS : edge e ⊆ S := Finset.Subset.trans heC₀ (lamChildren_mem hC₀_mem).2.subset
      have hnot : ¬IsMinContaining ℒ (edge e) S := fun h => (hiff.mp h).2 C₀ hC₀_mem heC₀
      have hsumC : ∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single C₀]
        · simp [heC₀]
        · intro C hC hneC
          have hnotC : ¬(edge e ⊆ C) := fun heC => by
            obtain ⟨w, hw⟩ := hne e
            exact Finset.disjoint_left.mp (lamChildren_disjoint hlam hC hC₀_mem hneC)
              (heC hw) (heC₀ hw)
          simp [hnotC]
        · intro hnotC; exact absurd hC₀_mem hnotC
      rw [hsumC]
      simp [hnot, heS]
    · push Not at hexC
      have hsumC : ∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun C hC => ite_eq_right_iff.mpr fun h => absurd h (hexC C hC)
      rw [hsumC]
      by_cases heS : edge e ⊆ S
      · have hmin : IsMinContaining ℒ (edge e) S := hiff.mpr ⟨heS, hexC⟩
        simp [hmin, heS]
      · have hnot : ¬IsMinContaining ℒ (edge e) S := fun h => heS (hiff.mp h).1
        simp [hnot, heS]
  have hL_ge : ∀ S ∈ ℒ,
      (r : ℝ) ≤ ∑ e : E, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) := by
    intro S hS
    have hsum_eq :
        ∑ e : E, (if IsMinContaining ℒ (edge e) S then x e else 0) =
          ((f S - ∑ C ∈ lamChildren ℒ S, f C : ℤ) : ℝ) := by
      have h1 :
          ∀ e : E, (if IsMinContaining ℒ (edge e) S then x e else 0) =
            (if edge e ⊆ S then x e else 0) -
              ∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then x e else 0) := by
        intro e
        have h0 := congrArg (· * x e) (hmin_sub_ident S hS e)
        simp only [ite_mul, one_mul, zero_mul, sub_mul, Finset.sum_mul] at h0
        exact h0
      rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_sub_distrib, Finset.sum_comm,
        htightL S hS]
      have hch :
          ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if edge e ⊆ C then x e else 0) =
            ∑ C ∈ lamChildren ℒ S, (f C : ℝ) :=
        Finset.sum_congr rfl fun C hC => htightL C (lamChildren_mem hC).1
      rw [hch]
      push_cast
      ring
    have hex_e : ∃ e : E, IsMinContaining ℒ (edge e) S := by
      by_contra hnone
      push Not at hnone
      let g : {T // T ∈ ℒ} ⊕ {v // v ∈ W} → ℝ := Sum.elim
        (fun T => if T.1 = S then 1 else if T.1 ∈ lamChildren ℒ S then -1 else 0)
        (fun _ => 0)
      have hlin : ∑ z : {T // T ∈ ℒ} ⊕ {v // v ∈ W}, g z • Sum.elim
          (fun T : {T // T ∈ ℒ} => fun e : E => if edge e ⊆ T.1 then (1 : ℝ) else 0)
          (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0) z = 0 := by
        funext e
        rw [Finset.sum_apply, Fintype.sum_sum_type]
        simp only [g, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, zero_mul,
          Finset.sum_const_zero, add_zero, Pi.zero_apply]
        have hsumL :
            ∑ T : {T // T ∈ ℒ},
                (if T.1 = S then (1 : ℝ) else if T.1 ∈ lamChildren ℒ S then -1 else 0) *
                  (if edge e ⊆ T.1 then (1 : ℝ) else 0) =
              (if edge e ⊆ S then (1 : ℝ) else 0) -
                ∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then (1 : ℝ) else 0) := by
          rw [Finset.sum_coe_sort ℒ (fun T =>
            (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
              (if edge e ⊆ T then (1 : ℝ) else 0))]
          rw [← Finset.add_sum_erase _ _ hS]
          simp only [↓reduceIte, one_mul]
          have hsub : lamChildren ℒ S ⊆ ℒ.erase S := fun C hC =>
            Finset.mem_erase.mpr ⟨(lamChildren_mem hC).2.ne, (lamChildren_mem hC).1⟩
          have herase :
              ∑ T ∈ ℒ.erase S,
                  (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
                    (if edge e ⊆ T then (1 : ℝ) else 0) =
                -(∑ C ∈ lamChildren ℒ S, (if edge e ⊆ C then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_subset hsub]
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun C hC => ?_
              simp only [(lamChildren_mem hC).2.ne, ↓reduceIte, hC]
              split_ifs <;> ring
            · intro T hT hnot
              simp [(Finset.mem_erase.mp hT).1, hnot]
          rw [herase]
          ring
        rw [hsumL, ← hmin_sub_ident S hS e]
        simp [hnone e]
      have hgS := Fintype.linearIndependent_iff.mp hindep g hlin (Sum.inl ⟨S, hS⟩)
      simp [g] at hgS
    obtain ⟨e₀, he₀⟩ := hex_e
    have hpos_sum : 0 < ∑ e : E, (if IsMinContaining ℒ (edge e) S then x e else 0) := by
      have hterm_nonneg :
          ∀ e : E, 0 ≤ if IsMinContaining ℒ (edge e) S then x e else 0 := fun e => by
        split_ifs <;> linarith [(hx e).1]
      have hge_e₀ : x e₀ ≤ ∑ e : E, (if IsMinContaining ℒ (edge e) S then x e else 0) := by
        have h := Finset.single_le_sum (fun e _ => hterm_nonneg e) (Finset.mem_univ e₀)
        simpa [he₀] using h
      linarith [(hx e₀).1]
    rw [hsum_eq] at hpos_sum
    have hint_ge1 : (1 : ℤ) ≤ f S - ∑ C ∈ lamChildren ℒ S, f C := by
      have hpos_int : (0 : ℤ) < f S - ∑ C ∈ lamChildren ℒ S, f C := by exact_mod_cast hpos_sum
      omega
    have hmul :
        ∑ e : E, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) =
          (r : ℝ) * ∑ e : E, (if IsMinContaining ℒ (edge e) S then x e else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [hmul, hsum_eq]
    have h1 : (1 : ℝ) ≤ ((f S - ∑ C ∈ lamChildren ℒ S, f C : ℤ) : ℝ) := by exact_mod_cast hint_ge1
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
  let spent : E → ℝ := fun e =>
    (∑ S ∈ ℒ, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0)) +
    (∑ v ∈ W, (if v ∈ edge e then 1 - x e else 0))
  have hspent_le : ∀ e : E, spent e ≤ (r : ℝ) := by
    intro e
    dsimp [spent]
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h1 : ∑ S ∈ ℒ, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) ≤
        (r : ℝ) * x e :=
      sum_ite_isMinContaining_le ℒ (edge e) (mul_nonneg hr_nonneg (le_of_lt (hx e).1))
    have h2 : ∑ v ∈ W, (if v ∈ edge e then 1 - x e else 0) ≤ (r : ℝ) * (1 - x e) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((W.filter fun v => v ∈ edge e).card : ℝ) ≤ (r : ℝ) := by
        have hsub : (W.filter fun v => v ∈ edge e) ⊆ edge e :=
          fun v hv => (Finset.mem_filter.mp hv).2
        exact_mod_cast le_trans (Finset.card_le_card hsub) (hsize e)
      exact mul_le_mul_of_nonneg_right hcard_le (by linarith only [(hx e).2])
    linarith
  have htot_eq :
      ∑ e : E, spent e = (Fintype.card E : ℝ) * (r : ℝ) := by
    have hlow : (ℒ.card : ℝ) * (r : ℝ) + (W.card : ℝ) * (r : ℝ) ≤ ∑ e : E, spent e := by
      have hswap :
          ∑ e : E, spent e =
            (∑ S ∈ ℒ, ∑ e : E, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0)) +
            (∑ v ∈ W, ∑ e : E, (if v ∈ edge e then 1 - x e else 0)) := by
        dsimp [spent]
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := W)]
      rw [hswap]
      have hL_tot : (ℒ.card : ℝ) * (r : ℝ) ≤
          ∑ S ∈ ℒ, ∑ e : E, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) := by
        calc
          (ℒ.card : ℝ) * (r : ℝ) = ∑ _S ∈ ℒ, (r : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum hL_ge
      have hW_tot : (W.card : ℝ) * (r : ℝ) ≤
          ∑ v ∈ W, ∑ e : E, (if v ∈ edge e then 1 - x e else 0) := by
        calc
          (W.card : ℝ) * (r : ℝ) = ∑ _v ∈ W, (r : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum hW_ge
      linarith
    have hup : ∑ e : E, spent e ≤ (Fintype.card E : ℝ) * (r : ℝ) := by
      calc
        ∑ e : E, spent e ≤ ∑ _e : E, (r : ℝ) := Finset.sum_le_sum fun e _ => hspent_le e
        _ = (Fintype.card E : ℝ) * (r : ℝ) := by simp
    have hcard_r : (Fintype.card E : ℝ) = (ℒ.card : ℝ) + (W.card : ℝ) := by exact_mod_cast hcard
    have hlow' : (Fintype.card E : ℝ) * (r : ℝ) ≤ ∑ e : E, spent e := by
      rw [hcard_r, add_mul]
      exact hlow
    linarith
  have hspent_eq : ∀ e : E, spent e = (r : ℝ) := by
    have hsum_eq : ∑ e : E, spent e = ∑ _e : E, (r : ℝ) := by simpa using htot_eq
    intro e
    exact (Finset.sum_eq_sum_iff_of_le (fun e' _ => hspent_le e')).mp hsum_eq e (Finset.mem_univ e)
  have hW_deg_r : ∀ e : E, ∑ v ∈ W, (if v ∈ edge e then (1 : ℝ) else 0) = (r : ℝ) := by
    intro e
    have h1 : ∑ S ∈ ℒ, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) ≤
        (r : ℝ) * x e :=
      sum_ite_isMinContaining_le ℒ (edge e) (mul_nonneg (Nat.cast_nonneg r) (le_of_lt (hx e).1))
    have h2 : ∑ v ∈ W, (if v ∈ edge e then 1 - x e else 0) =
        ((W.filter fun v => v ∈ edge e).card : ℝ) * (1 - x e) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heq := hspent_eq e
    dsimp [spent] at heq
    rw [h2] at heq
    have hcard_le : ((W.filter fun v => v ∈ edge e).card : ℝ) ≤ (r : ℝ) := by
      have hsub : (W.filter fun v => v ∈ edge e) ⊆ edge e := fun v hv => (Finset.mem_filter.mp hv).2
      exact_mod_cast le_trans (Finset.card_le_card hsub) (hsize e)
    have hcard_eq : ((W.filter fun v => v ∈ edge e).card : ℝ) = (r : ℝ) := by
      nlinarith only [h1, heq, hcard_le, (hx e).2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard_eq
  let MaxL := ℒ.filter fun M => ∀ T ∈ ℒ, M ⊆ T → T = M
  have hMax_cov : ∀ e : E, ∑ M ∈ MaxL, (if edge e ⊆ M then (1 : ℝ) else 0) = 1 := by
    intro e
    have h2 : ∑ v ∈ W, (if v ∈ edge e then 1 - x e else 0) ≤ (r : ℝ) * (1 - x e) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (W.filter fun v => v ∈ edge e) ⊆ edge e := fun v hv => (Finset.mem_filter.mp hv).2
      have hcard_le : ((W.filter fun v => v ∈ edge e).card : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (hsize e)
      exact mul_le_mul_of_nonneg_right hcard_le (by linarith only [(hx e).2])
    have heq := hspent_eq e
    dsimp [spent] at heq
    have hL_pos : 0 < ∑ S ∈ ℒ, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      nlinarith only [h2, heq, hr_pos, (hx e).1]
    have hexS : ∃ S ∈ ℒ, edge e ⊆ S := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ S ∈ ℒ, (if IsMinContaining ℒ (edge e) S then (r : ℝ) * x e else 0) = 0 :=
        Finset.sum_eq_zero fun S hS =>
          ite_eq_right_iff.mpr fun h => absurd h.2.1 (hnone S hS)
      linarith
    obtain ⟨S, hS, heS⟩ := hexS
    obtain ⟨M₀, hM₀_in, hSM₀, hM₀_max⟩ := exists_max_superset ℒ hS
    have hM₀_mem : M₀ ∈ MaxL := Finset.mem_filter.mpr ⟨hM₀_in, hM₀_max⟩
    have heM₀ : edge e ⊆ M₀ := Finset.Subset.trans heS hSM₀
    rw [Finset.sum_eq_single M₀]
    · simp [heM₀]
    · intro M hM hneM
      have hnot : ¬(edge e ⊆ M) := fun heM => by
        obtain ⟨w, hw⟩ := hne e
        have hm1 := Finset.mem_filter.mp hM
        exact Finset.disjoint_left.mp (lamMax_disjoint hlam hm1.1 hm1.2 hM₀_in hM₀_max hneM)
          (heM hw) (heM₀ hw)
      simp [hnot]
    · intro hnot; exact absurd hM₀_mem hnot
  obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hpos
  have hW_ne : W.Nonempty := by
    by_contra hW0
    rw [Finset.not_nonempty_iff_eq_empty] at hW0
    have h0 := hW_deg_r e₀
    rw [hW0, Finset.sum_empty] at h0
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  obtain ⟨v₀, hv₀⟩ := hW_ne
  let g : {S // S ∈ ℒ} ⊕ {v // v ∈ W} → ℝ := Sum.elim
    (fun S => if ∀ T ∈ ℒ, S.1 ⊆ T → T = S.1 then -(r : ℝ) else 0)
    (fun _ => 1)
  have hlin : ∑ z : {S // S ∈ ℒ} ⊕ {v // v ∈ W}, g z • Sum.elim
      (fun S : {S // S ∈ ℒ} => fun e : E => if edge e ⊆ S.1 then (1 : ℝ) else 0)
      (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0) z = 0 := by
    funext e
    rw [Finset.sum_apply, Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    have hsum1 :
        ∑ S : {S // S ∈ ℒ},
            (if ∀ T ∈ ℒ, S.1 ⊆ T → T = S.1 then -(r : ℝ) else 0) *
              (if edge e ⊆ S.1 then (1 : ℝ) else 0) =
          -(r : ℝ) * ∑ M ∈ MaxL, (if edge e ⊆ M then (1 : ℝ) else 0) := by
      rw [Finset.sum_coe_sort ℒ (fun S =>
        (if ∀ T ∈ ℒ, S ⊆ T → T = S then -(r : ℝ) else 0) *
          (if edge e ⊆ S then (1 : ℝ) else 0))]
      rw [Finset.mul_sum]
      have hsub : MaxL ⊆ ℒ := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun M hM => ?_
        have hMmax := (Finset.mem_filter.mp hM).2
        rw [ite_eq_left_iff.mpr fun h => absurd hMmax h]
      · intro S hS hnot
        have hnotmax : ¬(∀ T ∈ ℒ, S ⊆ T → T = S) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
        simp [hnotmax]
    have hsum2 :
        ∑ v : {v // v ∈ W}, (if v.1 ∈ edge e then (1 : ℝ) else 0) =
          ∑ v ∈ W, (if v ∈ edge e then (1 : ℝ) else 0) :=
      Finset.sum_coe_sort W (fun v => if v ∈ edge e then (1 : ℝ) else 0)
    rw [hsum1, hsum2, hMax_cov e, hW_deg_r e]
    ring
  have hgv₀ := Fintype.linearIndependent_iff.mp hindep g hlin (Sum.inr ⟨v₀, hv₀⟩)
  simp [g] at hgv₀

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.singh_lau_r_uniform_token_charging' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singh_lau_r_uniform_token_charging

/-- **Corollary B4a (`singh_lau_additive_one`)**: Classical Singh–Lau (2007) `r = 2` additive-`+1`
degree-bound dropping step on graphs / graphic matroids (`∃ v ∈ W, |δ_E(v)| ≤ B_v + 1`). -/
theorem singh_lau_additive_one {V E : Type*} [Fintype E] [DecidableEq V]
    (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty) (hsize : ∀ e, (edge e).card ≤ 2)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (W : Finset V)
    (hcard : Fintype.card E = ℒ.card + W.card) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (B : V → ℤ)
    (htightL : ∀ S ∈ ℒ, ∑ e : E, (if edge e ⊆ S then x e else 0) = (f S : ℝ))
    (htightW : ∀ v ∈ W, ∑ e : E, (if v ∈ edge e then x e else 0) = (B v : ℝ))
    (hindep : LinearIndependent ℝ (Sum.elim
      (fun S : {S // S ∈ ℒ} => fun e : E => if edge e ⊆ S.1 then (1 : ℝ) else 0)
      (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0))) :
    ∃ v ∈ W, ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℤ) ≤ B v + 1 := by
  obtain ⟨v, hv, hle⟩ := singh_lau_r_uniform_token_charging edge 2 (le_refl 2) hne hsize ℒ hlam W
    hcard hpos x hx f B htightL htightW hindep
  exact ⟨v, hv, by omega⟩

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.singh_lau_additive_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singh_lau_additive_one

/-- **Corollary B4b (`singh_lau_tuza_additive_two`)**: `Tuza` 3-uniform (`r = 3`) additive-`+2`
degree-bound dropping step on triangle hypergraphs (`∃ v ∈ W, |δ_E(v)| ≤ B_v + 2`). -/
theorem singh_lau_tuza_additive_two {V E : Type*} [Fintype E] [DecidableEq V]
    (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty) (hsize : ∀ e, (edge e).card ≤ 3)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ) (W : Finset V)
    (hcard : Fintype.card E = ℒ.card + W.card) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (f : Finset V → ℤ) (B : V → ℤ)
    (htightL : ∀ S ∈ ℒ, ∑ e : E, (if edge e ⊆ S then x e else 0) = (f S : ℝ))
    (htightW : ∀ v ∈ W, ∑ e : E, (if v ∈ edge e then x e else 0) = (B v : ℝ))
    (hindep : LinearIndependent ℝ (Sum.elim
      (fun S : {S // S ∈ ℒ} => fun e : E => if edge e ⊆ S.1 then (1 : ℝ) else 0)
      (fun v : {v // v ∈ W} => fun e : E => if v.1 ∈ edge e then (1 : ℝ) else 0))) :
    ∃ v ∈ W, ((Finset.univ.filter fun e : E => v ∈ edge e).card : ℤ) ≤ B v + 2 := by
  obtain ⟨v, hv, hle⟩ := singh_lau_r_uniform_token_charging edge 3 (by omega) hne hsize ℒ hlam W
    hcard hpos x hx f B htightL htightW hindep
  exact ⟨v, hv, by omega⟩

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.singh_lau_tuza_additive_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singh_lau_tuza_additive_two

/-- **Theorem B4' (`laminar_directed_cut_integrality`, `Woodall` Bridge)**: Every nonempty linearly
independent laminar directed-cut basic feasible solution (`δ⁺(S)` tight at integer `f(S) ≥ 1`)
must have at least one integral coordinate `x*(e) ∈ {0, 1}`, proving integrality of laminar
directed-cut bases via directed `(x*, 1 - x*)` token charging. -/
theorem laminar_directed_cut_integrality {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (_hloop : ∀ e, u e ≠ v e)
    (ℒ : Finset (Finset V)) (hlam : IsLaminar ℒ)
    (hcard : ℒ.card = Fintype.card E) (hpos : 0 < Fintype.card E)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (f : Finset V → ℤ) (hf_pos : ∀ S ∈ ℒ, 1 ≤ f S)
    (htight : ∀ S ∈ ℒ, ∑ e : E, (if u e ∈ S ∧ v e ∉ S then x e else 0) = (f S : ℝ))
    (hindep : LinearIndependent ℝ
      (fun S : {S : Finset V // S ∈ ℒ} => fun e : E =>
        if u e ∈ S.1 ∧ v e ∉ S.1 then (1 : ℝ) else 0)) :
    ∃ e : E, x e = 0 ∨ x e = 1 := by
  classical
  by_contra hfrac
  push Not at hfrac
  have hx_strict : ∀ e : E, 0 < x e ∧ x e < 1 := fun e =>
    ⟨lt_of_le_of_ne (hx e).1 (Ne.symm (hfrac e).1),
     lt_of_le_of_ne (hx e).2 (hfrac e).2⟩
  let tok : E → Finset V → ℝ := fun e S =>
    (if IsMinContaining ℒ {u e} S ∧ v e ∉ S then x e else 0) +
    (if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S then 1 - x e else 0)
  have htok_nonneg : ∀ e S, 0 ≤ tok e S := fun e S => by
    dsimp [tok]
    have h1 : 0 ≤ if IsMinContaining ℒ {u e} S ∧ v e ∉ S then x e else 0 := by
      split_ifs <;> linarith [(hx_strict e).1]
    have h2 : 0 ≤ if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S
        then 1 - x e else 0 := by
      split_ifs <;> linarith [(hx_strict e).2]
    linarith
  have htok_edge_le : ∀ e : E, ∑ S ∈ ℒ, tok e S ≤ 1 := by
    intro e
    dsimp [tok]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e} S ∧ v e ∉ S then x e else 0) ≤ x e := by
      calc
        ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e} S ∧ v e ∉ S then x e else 0)
            ≤ ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e} S then x e else 0) :=
              Finset.sum_le_sum fun S _ => by
                split_ifs with hA hB
                · exact le_rfl
                · exact absurd hA.1 hB
                · exact le_of_lt (hx_strict e).1
                · exact le_rfl
        _ ≤ x e := sum_ite_isMinContaining_le ℒ {u e} (le_of_lt (hx_strict e).1)
    have h2 : ∑ S ∈ ℒ,
        (if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S
          then 1 - x e else 0) ≤ 1 - x e := by
      calc
        _ ≤ ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e, v e} S then 1 - x e else 0) :=
              Finset.sum_le_sum fun S _ => by
                split_ifs with hA hB
                · exact le_rfl
                · exact absurd hA.1 hB
                · linarith [(hx_strict e).2]
                · exact le_rfl
        _ ≤ 1 - x e := sum_ite_isMinContaining_le ℒ {u e, v e} (by linarith [(hx_strict e).2])
    linarith
  have htok_ident : ∀ S ∈ ℒ, ∀ e : E,
      tok e S =
        (if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S then (1 : ℝ) else 0) +
        ((if u e ∈ S ∧ v e ∉ S then (1 : ℝ) else 0) -
          ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0)) * x e := by
    intro S hS e
    have hmin_u : IsMinContaining ℒ {u e} S ↔ u e ∈ S ∧ ∀ C ∈ lamChildren ℒ S, u e ∉ C := by
      simpa [Finset.singleton_subset_iff] using
        isMinContaining_iff_no_child hlam hS (Finset.singleton_nonempty (u e))
    have hmin_uv :
        IsMinContaining ℒ {u e, v e} S ↔
          (u e ∈ S ∧ v e ∈ S) ∧ ∀ C ∈ lamChildren ℒ S, ¬(u e ∈ C ∧ v e ∈ C) := by
      simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        isMinContaining_iff_no_child hlam hS (Finset.insert_nonempty (u e) {v e})
    have huniq_child : ∀ w : V, ∀ C₁ ∈ lamChildren ℒ S, ∀ C₂ ∈ lamChildren ℒ S,
        w ∈ C₁ → w ∈ C₂ → C₁ = C₂ := by
      intro w C₁ hC₁ C₂ hC₂ hw1 hw2
      by_contra hne
      exact Finset.disjoint_left.mp (lamChildren_disjoint hlam hC₁ hC₂ hne) hw1 hw2
    have hchild_sub : ∀ C ∈ lamChildren ℒ S, C ⊆ S := fun C hC => (lamChildren_mem hC).2.subset
    dsimp [tok]
    by_cases huC : ∃ C ∈ lamChildren ℒ S, u e ∈ C
    · obtain ⟨Cu, hCu_mem, huCu⟩ := huC
      have huS : u e ∈ S := hchild_sub Cu hCu_mem huCu
      have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => (hmin_u.mp h).2 Cu hCu_mem huCu
      by_cases hvCu : v e ∈ Cu
      · have hvS : v e ∈ S := hchild_sub Cu hCu_mem hvCu
        have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S :=
          fun h => (hmin_uv.mp h).2 Cu hCu_mem ⟨huCu, hvCu⟩
        have hsumC : ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun C hC => ?_
          by_cases hEq : C = Cu
          · subst hEq; simp [huCu, hvCu]
          · have huN : u e ∉ C := fun h => hEq (huniq_child (u e) C hC Cu hCu_mem h huCu)
            simp [huN]
        rw [hsumC]
        simp [hmin_u_f, hmin_uv_f, huS, hvS]
      · have hsumC : ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single Cu]
          · simp [huCu, hvCu]
          · intro C hC hne
            have huN : u e ∉ C := fun h => hne (huniq_child (u e) C hC Cu hCu_mem h huCu)
            simp [huN]
          · intro hnot; exact absurd hCu_mem hnot
        rw [hsumC]
        by_cases hvS : v e ∈ S
        · have hmin_uv_t : IsMinContaining ℒ {u e, v e} S := by
            rw [hmin_uv]
            refine ⟨⟨huS, hvS⟩, fun C hC ⟨huC', hvC'⟩ => hvCu ?_⟩
            rw [← huniq_child (u e) C hC Cu hCu_mem huC' huCu]
            exact hvC'
          simp [hmin_u_f, hmin_uv_t, huS, hvS]
          ring
        · have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => hvS (hmin_uv.mp h).1.2
          simp [hmin_u_f, hmin_uv_f, huS, hvS]
    · push Not at huC
      have hsumC : ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun C hC => by simp [huC C hC]
      rw [hsumC]
      by_cases huS : u e ∈ S
      · have hmin_u_t : IsMinContaining ℒ {u e} S := hmin_u.mpr ⟨huS, huC⟩
        by_cases hvS : v e ∈ S
        · simp [hmin_u_t, huS, hvS]
        · simp [hmin_u_t, huS, hvS]
      · have hmin_u_f : ¬IsMinContaining ℒ {u e} S := fun h => huS (hmin_u.mp h).1
        have hmin_uv_f : ¬IsMinContaining ℒ {u e, v e} S := fun h => huS (hmin_uv.mp h).1.1
        simp [hmin_u_f, hmin_uv_f, huS]
  have hset_ge1 : ∀ S ∈ ℒ, (1 : ℝ) ≤ ∑ e : E, tok e S := by
    intro S hS
    have hsum_int :
        ∑ e : E, tok e S =
          ((((Finset.univ.filter fun e : E =>
            IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S).card : ℤ) +
            f S - ∑ C ∈ lamChildren ℒ S, f C : ℤ) : ℝ) := by
      have h1 :
          ∑ e : E, tok e S =
            (∑ e : E, if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S
              then (1 : ℝ) else 0) +
            (∑ e : E, (if u e ∈ S ∧ v e ∉ S then x e else 0)) -
            ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if u e ∈ C ∧ v e ∉ C then x e else 0) := by
        rw [Finset.sum_congr rfl fun e _ => htok_ident S hS e, Finset.sum_add_distrib]
        have h2 :
            ∑ e : E,
                ((if u e ∈ S ∧ v e ∉ S then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0)) * x e =
              (∑ e : E, if u e ∈ S ∧ v e ∉ S then x e else 0) -
                ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if u e ∈ C ∧ v e ∉ C then x e else 0) := by
          have hsub :
              ∀ e : E,
                ((if u e ∈ S ∧ v e ∉ S then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0)) * x e =
                (if u e ∈ S ∧ v e ∉ S then x e else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then x e else 0) := by
            intro e
            rw [sub_mul, Finset.sum_mul]
            congr 1
            · split_ifs <;> ring
            · refine Finset.sum_congr rfl fun C _ => ?_
              split_ifs <;> ring
          rw [Finset.sum_congr rfl fun e _ => hsub e, Finset.sum_sub_distrib, Finset.sum_comm]
        rw [h2]
        ring
      rw [h1, htight S hS]
      have hch :
          ∑ C ∈ lamChildren ℒ S, ∑ e : E, (if u e ∈ C ∧ v e ∉ C then x e else 0) =
            ∑ C ∈ lamChildren ℒ S, (f C : ℝ) :=
        Finset.sum_congr rfl fun C hC => htight C (lamChildren_mem hC).1
      rw [hch]
      have hcnt :
          (∑ e : E, if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S
            then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun e : E =>
              IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [hcnt]
      push_cast
      ring
    have hsum_pos : 0 < ∑ e : E, tok e S := by
      have hex_pos : ∃ e : E, 0 < tok e S := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ e : E, tok e S = 0 := fun e => le_antisymm (hnone e) (htok_nonneg e S)
        have hc0 : ∀ e : E,
            (if u e ∈ S ∧ v e ∉ S then (1 : ℝ) else 0) -
              ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0) = 0 := by
          intro e
          have h0 := hall0 e
          have hcond0 : ¬(IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S) := by
            intro hcond
            have hge : 1 - x e ≤ tok e S := by
              dsimp [tok]
              have h1 : 0 ≤ if IsMinContaining ℒ {u e} S ∧ v e ∉ S then x e else 0 := by
                split_ifs <;> linarith [(hx_strict e).1]
              have h2 : (if IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S
                  then 1 - x e else 0) = 1 - x e := ite_eq_left_iff.mpr fun h => absurd hcond h
              linarith
            linarith [(hx_strict e).2]
          have hid := htok_ident S hS e
          rw [h0, ite_eq_right_iff.mpr fun h => absurd h hcond0, zero_add] at hid
          exact (mul_eq_zero.mp hid.symm).resolve_right (ne_of_gt (hx_strict e).1)
        let g : {T : Finset V // T ∈ ℒ} → ℝ := fun T =>
          if T.1 = S then 1 else if T.1 ∈ lamChildren ℒ S then -1 else 0
        have hlin : ∑ T : {T : Finset V // T ∈ ℒ},
            g T • (fun e : E => if u e ∈ T.1 ∧ v e ∉ T.1 then (1 : ℝ) else 0) = 0 := by
          funext e
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hsum_eq :
              ∑ T : {T : Finset V // T ∈ ℒ},
                  g T * (if u e ∈ T.1 ∧ v e ∉ T.1 then (1 : ℝ) else 0) =
                (if u e ∈ S ∧ v e ∉ S then (1 : ℝ) else 0) -
                  ∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0) := by
            rw [Finset.sum_coe_sort ℒ (fun T =>
              (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
                (if u e ∈ T ∧ v e ∉ T then (1 : ℝ) else 0))]
            rw [← Finset.add_sum_erase _ _ hS]
            simp only [↓reduceIte, one_mul]
            have hsub : lamChildren ℒ S ⊆ ℒ.erase S := fun C hC =>
              Finset.mem_erase.mpr ⟨(lamChildren_mem hC).2.ne, (lamChildren_mem hC).1⟩
            have herase :
                ∑ T ∈ ℒ.erase S,
                    (if T = S then (1 : ℝ) else if T ∈ lamChildren ℒ S then -1 else 0) *
                      (if u e ∈ T ∧ v e ∉ T then (1 : ℝ) else 0) =
                  -(∑ C ∈ lamChildren ℒ S, (if u e ∈ C ∧ v e ∉ C then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_subset hsub]
              · rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun C hC => ?_
                simp only [(lamChildren_mem hC).2.ne, ↓reduceIte, hC]
                split_ifs <;> ring
              · intro T hT hnot
                simp [(Finset.mem_erase.mp hT).1, hnot]
            rw [herase]
            ring
          rw [hsum_eq, hc0 e]
        have hgS := Fintype.linearIndependent_iff.mp hindep g hlin ⟨S, hS⟩
        simp [g] at hgS
      obtain ⟨e₀, he₀⟩ := hex_pos
      exact lt_of_lt_of_le he₀ (Finset.single_le_sum (fun e _ => htok_nonneg e S)
        (Finset.mem_univ e₀))
    rw [hsum_int] at hsum_pos ⊢
    set z : ℤ := ((Finset.univ.filter fun e : E =>
      IsMinContaining ℒ {u e, v e} S ∧ ¬IsMinContaining ℒ {u e} S).card : ℤ) +
      f S - ∑ C ∈ lamChildren ℒ S, f C
    have hz_pos : (0 : ℤ) < z := by exact_mod_cast hsum_pos
    have hz_ge1 : (1 : ℤ) ≤ z := by omega
    exact_mod_cast hz_ge1
  have hℒ_ne : ℒ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S₀, hS₀⟩ := hℒ_ne
  obtain ⟨R, hR_mem, _, hR_max⟩ := exists_max_superset ℒ hS₀
  have hex_cross : ∃ e₀ : E, u e₀ ∈ R ∧ v e₀ ∉ R := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ e : E, (if u e ∈ R ∧ v e ∉ R then x e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ =>
        ite_eq_right_iff.mpr fun h => absurd (hnone e h.1) h.2
    rw [htight R hR_mem] at hzero
    have h1 : (1 : ℝ) ≤ (f R : ℝ) := by exact_mod_cast hf_pos R hR_mem
    linarith
  obtain ⟨e₀, huR, hvR⟩ := hex_cross
  have hno_uv : ∀ S ∈ ℒ, ¬IsMinContaining ℒ {u e₀, v e₀} S := by
    intro S hS hmin
    have huS : u e₀ ∈ S := hmin.2.1 (by simp)
    have hvS : v e₀ ∈ S := hmin.2.1 (by simp)
    have hnd : ¬Disjoint R S := Finset.not_disjoint_iff.mpr ⟨u e₀, huR, huS⟩
    rcases hlam R hR_mem S hS with hdisj | hRS | hSR
    · exact hnd hdisj
    · have hEq := hR_max S hS hRS
      rw [hEq] at hvS
      exact hvR hvS
    · exact hvR (hSR hvS)
  have he₀_strict : ∑ S ∈ ℒ, tok e₀ S < 1 := by
    dsimp [tok]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e₀} S ∧ v e₀ ∉ S then x e₀ else 0) ≤ x e₀ := by
      calc
        _ ≤ ∑ S ∈ ℒ, (if IsMinContaining ℒ {u e₀} S then x e₀ else 0) :=
              Finset.sum_le_sum fun S _ => by
                split_ifs with hA hB
                · exact le_rfl
                · exact absurd hA.1 hB
                · exact le_of_lt (hx_strict e₀).1
                · exact le_rfl
        _ ≤ x e₀ := sum_ite_isMinContaining_le ℒ {u e₀} (le_of_lt (hx_strict e₀).1)
    have h2 : ∑ S ∈ ℒ,
        (if IsMinContaining ℒ {u e₀, v e₀} S ∧ ¬IsMinContaining ℒ {u e₀} S
          then 1 - x e₀ else 0) = 0 :=
      Finset.sum_eq_zero fun S hS =>
        ite_eq_right_iff.mpr fun h => absurd h.1 (hno_uv S hS)
    linarith [(hx_strict e₀).2]
  have hlow_tot : (ℒ.card : ℝ) ≤ ∑ S ∈ ℒ, ∑ e : E, tok e S := by
    calc
      (ℒ.card : ℝ) = ∑ _S ∈ ℒ, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ ℒ, ∑ e : E, tok e S := Finset.sum_le_sum hset_ge1
  have hup_tot : ∑ e : E, ∑ S ∈ ℒ, tok e S < (Fintype.card E : ℝ) := by
    calc
      ∑ e : E, ∑ S ∈ ℒ, tok e S < ∑ _e : E, (1 : ℝ) :=
        Finset.sum_lt_sum (fun e _ => htok_edge_le e) ⟨e₀, Finset.mem_univ e₀, he₀_strict⟩
      _ = (Fintype.card E : ℝ) := by simp
  rw [Finset.sum_comm] at hlow_tot
  have hcard_real : (ℒ.card : ℝ) = (Fintype.card E : ℝ) := by exact_mod_cast hcard
  linarith

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.laminar_directed_cut_integrality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laminar_directed_cut_integrality

/-! ## Part C: Negatively-Correlated Pipage / Pair-Swap Rounding -/

/-- **Lemma C0 (`pipage_algebraic_convex_step`)**: Exact algebraic 1D pair-swap quadratic
identity (zero calculus or measure theory): for `q(t) = A + B t + C t²`,
`t₂ q(t₁) + t₁ q(-t₂) - (t₁ + t₂) q(0) = C t₁ t₂ (t₁ + t₂)`. -/
theorem pipage_algebraic_convex_step (A B C t₁ t₂ : ℝ) :
    t₂ * (A + B * t₁ + C * t₁ ^ 2) + t₁ * (A + B * (-t₂) + C * (-t₂) ^ 2) -
      (t₁ + t₂) * A = C * t₁ * t₂ * (t₁ + t₂) := by
  ring

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.pipage_algebraic_convex_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_algebraic_convex_step

/-- Pure algebraic pair-concavity on a partition block family `blocks`: moving along any
intra-block swap `e_u - e_v` (`u ≠ v` in the same block) satisfies the discrete secant inequality
`t₂ Φ(x + t₁(e_u - e_v)) + t₁ Φ(x - t₂(e_u - e_v)) ≤ (t₁ + t₂) Φ(x)`. -/
def IsPairConcaveOn {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (Φ : (V → ℝ) → ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
  ∀ B ∈ blocks, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
  ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
    (∀ w, 0 ≤ (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ∧
          (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ≤ 1) →
    (∀ w, 0 ≤ (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ∧
          (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ≤ 1) →
    t₂ * Φ (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1)) +
    t₁ * Φ (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1)) ≤ (t₁ + t₂) * Φ x

/-- Pure algebraic pair-convexity on `blocks`: equivalently, `-Φ` is pair-concave on `blocks`. -/
def IsPairConvexOn {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (Φ : (V → ℝ) → ℝ) : Prop :=
  IsPairConcaveOn blocks (fun x => -Φ x)

private lemma isPairConcaveOn_const {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (c : ℝ) :
    IsPairConcaveOn blocks (fun _ => c) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  linarith

private lemma isPairConcaveOn_add {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} {Φ₁ Φ₂ : (V → ℝ) → ℝ}
    (h1 : IsPairConcaveOn blocks Φ₁) (h2 : IsPairConcaveOn blocks Φ₂) :
    IsPairConcaveOn blocks (fun x => Φ₁ x + Φ₂ x) := by
  intro x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have h1' := h1 x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have h2' := h2 x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  linarith

private lemma isPairConcaveOn_sum {V ι : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (Φ : ι → (V → ℝ) → ℝ) (hΦ : ∀ i ∈ s, IsPairConcaveOn blocks (Φ i)) :
    IsPairConcaveOn blocks (fun x => ∑ i ∈ s, w i * Φ i x) := by
  intro x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hstep := hΦ i hi x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have hwi := hw i hi
  nlinarith

private lemma isPairConcaveOn_prod_affine {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (S : Finset V) (a b : V → ℝ)
    (h0 : ∀ w ∈ S, 0 ≤ a w) (h1 : ∀ w ∈ S, 0 ≤ a w + b w)
    (hsign : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ b u * b v) :
    IsPairConcaveOn blocks (fun x => ∏ w ∈ S, (a w + b w * x w)) := by
  intro x hx B _ u _ v _ huv t₁ t₂ ht₁ ht₂ _ _
  let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have heval : ∀ t : ℝ, ∀ w : V,
      (x + t • d) w = x w + (if w = u then t else 0) - (if w = v then t else 0) := by
    intro t w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  have hneg : x - t₂ • d = x + (-t₂) • d := by
    funext w; simp [sub_eq_add_neg]
  rw [hneg]
  change t₂ * (∏ w ∈ S, (a w + b w * (x + t₁ • d) w)) +
      t₁ * (∏ w ∈ S, (a w + b w * (x + (-t₂) • d) w)) ≤
    (t₁ + t₂) * (∏ w ∈ S, (a w + b w * x w))
  have hprod_nonneg : ∀ T : Finset V, T ⊆ S → 0 ≤ ∏ w ∈ T, (a w + b w * x w) := by
    intro T hTS
    refine Finset.prod_nonneg fun w hw => ?_
    have hxw := hx w
    have ha0 := h0 w (hTS hw)
    have ha1 := h1 w (hTS hw)
    have hlin : a w + b w * x w = (1 - x w) * a w + x w * (a w + b w) := by ring
    rw [hlin]
    nlinarith
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · let S' := (S.erase u).erase v
      have hv_in_erase : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have hsplit : ∀ y : V → ℝ,
          ∏ w ∈ S, (a w + b w * y w) =
            (a u + b u * y u) * (a v + b v * y v) * ∏ w ∈ S', (a w + b w * y w) := by
        intro y
        rw [← Finset.mul_prod_erase S _ huS, ← Finset.mul_prod_erase (S.erase u) _ hv_in_erase]
        ring
      have hrest : ∀ t : ℝ,
          ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := by
        intro t
        refine Finset.prod_congr rfl fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
          ite_eq_right_iff.mpr fun h => absurd h hwv]
        ring
      set P := ∏ w ∈ S', (a w + b w * x w)
      have hP_nonneg : 0 ≤ P := hprod_nonneg S'
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      have hquad : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) =
            P * (a u + b u * x u) * (a v + b v * x v) +
            P * (b u * (a v + b v * x v) - b v * (a u + b u * x u)) * t +
            (-P * (b u * b v)) * t ^ 2 := by
        intro t
        rw [hsplit (x + t • d), hrest t]
        have htu : (x + t • d) u = x u + t := by
          rw [heval t u, ite_eq_left_iff.mpr fun h => absurd rfl h,
            ite_eq_right_iff.mpr fun h => absurd h huv]; ring
        have htv : (x + t • d) v = x v - t := by
          rw [heval t v, ite_eq_right_iff.mpr fun h => absurd h huv.symm,
            ite_eq_left_iff.mpr fun h => absurd rfl h]; ring
        rw [htu, htv]
        ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) = P * (a u + b u * x u) * (a v + b v * x v) := by
        rw [hsplit x]; ring
      rw [hquad t₁, hquad (-t₂), h0eq]
      have hstep := pipage_algebraic_convex_step
        (P * (a u + b u * x u) * (a v + b v * x v))
        (P * (b u * (a v + b v * x v) - b v * (a u + b u * x u)))
        (-P * (b u * b v)) t₁ t₂
      have hC_nonpos : -P * (b u * b v) ≤ 0 := by
        have hbb := hsign u huS v hvS
        nlinarith
      have hprod_nonpos : -P * (b u * b v) * t₁ * t₂ * (t₁ + t₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC_nonpos (le_of_lt ht₁))
            (le_of_lt ht₂))
          (by linarith)
      linarith
    · let S' := S.erase u
      have hlin : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) =
            (∏ w ∈ S', (a w + b w * x w)) * (a u + b u * x u) +
            (∏ w ∈ S', (a w + b w * x w)) * b u * t := by
        intro t
        rw [← Finset.mul_prod_erase S _ huS]
        have htu : (x + t • d) u = x u + t := by
          rw [heval t u, ite_eq_left_iff.mpr fun h => absurd rfl h,
            ite_eq_right_iff.mpr fun h => absurd h huv]; ring
        have hrest :
            ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwv : w ≠ v := fun h => hvS (h ▸ Finset.mem_of_mem_erase hw)
          rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
            ite_eq_right_iff.mpr fun h => absurd h hwv]
          ring
        rw [htu, hrest]
        ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a u + b u * x u) := by
        rw [← Finset.mul_prod_erase S _ huS]; ring
      rw [hlin t₁, hlin (-t₂), h0eq]
      linarith
  · by_cases hvS : v ∈ S
    · let S' := S.erase v
      have hlin : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) =
            (∏ w ∈ S', (a w + b w * x w)) * (a v + b v * x v) -
            (∏ w ∈ S', (a w + b w * x w)) * b v * t := by
        intro t
        rw [← Finset.mul_prod_erase S _ hvS]
        have htv : (x + t • d) v = x v - t := by
          rw [heval t v, ite_eq_right_iff.mpr fun h => absurd h huv.symm,
            ite_eq_left_iff.mpr fun h => absurd rfl h]; ring
        have hrest :
            ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := fun h => huS (h ▸ Finset.mem_of_mem_erase hw)
          rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
            ite_eq_right_iff.mpr fun h => absurd h hwv]
          ring
        rw [htv, hrest]
        ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a v + b v * x v) := by
        rw [← Finset.mul_prod_erase S _ hvS]; ring
      rw [hlin t₁, hlin (-t₂), h0eq]
      linarith
    · have hconst : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) = ∏ w ∈ S, (a w + b w * x w) := by
        intro t
        refine Finset.prod_congr rfl fun w hw => ?_
        have hwu : w ≠ u := fun h => huS (h ▸ hw)
        have hwv : w ≠ v := fun h => hvS (h ▸ hw)
        rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
          ite_eq_right_iff.mpr fun h => absurd h hwv]
        ring
      rw [hconst t₁, hconst (-t₂)]
      linarith

/-- Certification of all four canonical pipage potentials on any partition block family:
(1) hyperedge miss `∑ w_e ∏_{v ∈ e} (1 - x_v)` (pair-concave),
(2) monochromatic potential `∑ w_e (∏_{v ∈ e} x_v + ∏_{v ∈ e} (1 - x_v))` (pair-concave),
(3) pairwise conflict quadratic `∑ w_e x_{u_e} x_{v_e}` (`u_e ≠ v_e`, pair-concave), and
(4) submodular coverage `∑ w_e (1 - ∏_{v ∈ e} (1 - x_v))` (pair-convex). -/
theorem pipage_four_canonical_potentials {V E : Type*} [Fintype E] [DecidableEq V]
    (blocks : Finset (Finset V))
    (H : E → Finset V) (u v : E → V) (hloop : ∀ e, u e ≠ v e)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    IsPairConcaveOn blocks (fun x => ∑ e : E, w e * ∏ a ∈ H e, (1 - x a)) ∧
    IsPairConcaveOn blocks (fun x =>
      ∑ e : E, w e * ((∏ a ∈ H e, x a) + ∏ a ∈ H e, (1 - x a))) ∧
    IsPairConcaveOn blocks (fun x => ∑ e : E, w e * (x (u e) * x (v e))) ∧
    IsPairConvexOn blocks (fun x => ∑ e : E, w e * (1 - ∏ a ∈ H e, (1 - x a))) := by
  have hmiss_e : ∀ e : E, IsPairConcaveOn blocks (fun x => ∏ a ∈ H e, (1 - x a)) := fun e => by
    have h := isPairConcaveOn_prod_affine blocks (H e) (fun _ => 1) (fun _ => -1)
      (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    simpa [sub_eq_add_neg] using h
  have hall1_e : ∀ e : E, IsPairConcaveOn blocks (fun x => ∏ a ∈ H e, x a) := fun e => by
    have h := isPairConcaveOn_prod_affine blocks (H e) (fun _ => 0) (fun _ => 1)
      (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    simpa using h
  have hmiss : IsPairConcaveOn blocks (fun x => ∑ e : E, w e * ∏ a ∈ H e, (1 - x a)) :=
    isPairConcaveOn_sum Finset.univ w (fun e _ => hw e) _ (fun e _ => hmiss_e e)
  have hmono : IsPairConcaveOn blocks (fun x =>
      ∑ e : E, w e * ((∏ a ∈ H e, x a) + ∏ a ∈ H e, (1 - x a))) :=
    isPairConcaveOn_sum Finset.univ w (fun e _ => hw e) _
      (fun e _ => isPairConcaveOn_add (hall1_e e) (hmiss_e e))
  have hconf : IsPairConcaveOn blocks (fun x => ∑ e : E, w e * (x (u e) * x (v e))) := by
    refine isPairConcaveOn_sum Finset.univ w (fun e _ => hw e) _ fun e _ => ?_
    have h := isPairConcaveOn_prod_affine blocks {u e, v e} (fun _ => 0) (fun _ => 1)
      (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    convert h using 1
    funext x
    rw [Finset.prod_pair (hloop e)]
    ring
  have hcov : IsPairConvexOn blocks (fun x => ∑ e : E, w e * (1 - ∏ a ∈ H e, (1 - x a))) := by
    dsimp [IsPairConvexOn]
    have hrew : (fun x : V → ℝ => -(∑ e : E, w e * (1 - ∏ a ∈ H e, (1 - x a)))) =
        (fun x : V → ℝ => (-(∑ e : E, w e)) + ∑ e : E, w e * ∏ a ∈ H e, (1 - x a)) := by
      funext x
      have h1 :
          ∑ e : E, w e * (1 - ∏ a ∈ H e, (1 - x a)) =
            (∑ e : E, w e) - ∑ e : E, w e * ∏ a ∈ H e, (1 - x a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [h1]
      ring
    rw [hrew]
    exact isPairConcaveOn_add (isPairConcaveOn_const blocks (-(∑ e : E, w e))) hmiss
  exact ⟨hmiss, hmono, hconf, hcov⟩

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.pipage_four_canonical_potentials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_four_canonical_potentials

/-- Submodular multilinear extension pair-convexity: for ANY submodular set function
`f : Finset V → ℝ`, its multilinear extension
`F(x) = ∑ S, f(S) ∏_{v ∈ S} x_v ∏_{v ∉ S} (1 - x_v)` is pair-convex on every block family. -/
theorem submodular_multilinear_isPairConvexOn {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (f : Finset V → ℝ)
    (hsub : ∀ A B : Finset V, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) :
    IsPairConvexOn blocks (fun x =>
      ∑ S : Finset V, f S * ((∏ w ∈ S, x w) * ∏ w ∈ Sᶜ, (1 - x w))) := by
  intro x hx B _ u _ v _ huv t₁ t₂ ht₁ ht₂ _ _
  let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have heval : ∀ t : ℝ, ∀ w : V,
      (x + t • d) w = x w + (if w = u then t else 0) - (if w = v then t else 0) := by
    intro t w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  have hneg : x - t₂ • d = x + (-t₂) • d := by
    funext w; simp [sub_eq_add_neg]
  rw [hneg]
  let U : Finset (Finset V) := Finset.univ.filter fun A : Finset V => u ∉ A ∧ v ∉ A
  let term : (V → ℝ) → Finset V → ℝ := fun y S =>
    f S * ((∏ w ∈ S, y w) * ∏ w ∈ Sᶜ, (1 - y w))
  have hdecomp : ∀ y : V → ℝ,
      ∑ S : Finset V, term y S =
        ∑ A ∈ U, (term y A + term y (insert u A) + term y (insert v A) +
          term y (insert u (insert v A))) := by
    intro y
    have h4 : ∀ A ∈ U,
        let fA := ({A, insert u A, insert v A, insert u (insert v A)} : Finset (Finset V))
        ∑ S ∈ fA, term y S =
          term y A + term y (insert u A) + term y (insert v A) +
            term y (insert u (insert v A)) := by
      intro A hA
      have huA : u ∉ A := (Finset.mem_filter.mp hA).2.1
      have hvA : v ∉ A := (Finset.mem_filter.mp hA).2.2
      have h12 : A ≠ insert u A := fun h => huA (h ▸ Finset.mem_insert_self u A)
      have h13 : A ≠ insert v A := fun h => hvA (h ▸ Finset.mem_insert_self v A)
      have h14 : A ≠ insert u (insert v A) := fun h => huA (h ▸ Finset.mem_insert_self u _)
      have h23 : insert u A ≠ insert v A := fun h =>
        huA (by
          have : u ∈ insert v A := h ▸ Finset.mem_insert_self u A
          exact (Finset.mem_insert.mp this).resolve_left huv)
      have h24 : insert u A ≠ insert u (insert v A) := fun h =>
        hvA (by
          have : v ∈ insert u A := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v A)
          exact (Finset.mem_insert.mp this).resolve_left huv.symm)
      have h34 : insert v A ≠ insert u (insert v A) := fun h =>
        huA (by
          have : u ∈ insert v A := h ▸ Finset.mem_insert_self u _
          exact (Finset.mem_insert.mp this).resolve_left huv)
      simp [Finset.sum_insert, h12, h13, h14, h23, h24, h34]
      ring
    let grp : Finset V → Finset (Finset V) := fun A =>
      {A, insert u A, insert v A, insert u (insert v A)}
    have hpart : (Finset.univ : Finset (Finset V)) = U.biUnion grp := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
      let A := (S.erase u).erase v
      have hA_in : A ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_univ A,
         fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
         fun h => (Finset.mem_erase.mp h).1 rfl⟩
      refine ⟨A, hA_in, ?_⟩
      simp only [grp, Finset.mem_insert, Finset.mem_singleton]
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · right; right; right
        ext w; simp only [A, Finset.mem_insert, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp [huS]
        · by_cases hwv : w = v
          · subst hwv; simp [hvS, hwu]
          · simp [hwu, hwv]
      · right; left
        ext w; simp only [A, Finset.mem_insert, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp [huS]
        · by_cases hwv : w = v
          · subst hwv; simp [hvS, hwu]
          · simp [hwu, hwv]
      · right; right; left
        ext w; simp only [A, Finset.mem_insert, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp [huS, huv]
        · by_cases hwv : w = v
          · subst hwv; simp [hvS]
          · simp [hwu, hwv]
      · left
        ext w; simp only [A, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp [huS]
        · by_cases hwv : w = v
          · subst hwv; simp [hvS]
          · simp [hwu, hwv]
    have hdisj : (U : Set (Finset V)).PairwiseDisjoint grp := by
      intro A₁ hA₁ A₂ hA₂ hne
      change Disjoint (grp A₁) (grp A₂)
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      have hrec : ∀ A ∈ U, S ∈ grp A → (S.erase u).erase v = A := by
        intro A hA hSA
        have huA : u ∉ A := (Finset.mem_filter.mp hA).2.1
        have hvA : v ∉ A := (Finset.mem_filter.mp hA).2.2
        simp only [grp, Finset.mem_insert, Finset.mem_singleton] at hSA
        have hstep : ∀ (b₁ b₂ : Bool),
            S = (if b₁ then insert u else id) ((if b₂ then insert v else id) A) →
              (S.erase u).erase v = A := by
          intro b₁ b₂ hEq
          rw [hEq]
          ext w
          cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true, id_eq,
            Finset.mem_erase, Finset.mem_insert] <;>
            by_cases hwu : w = u <;> by_cases hwv : w = v <;>
            simp [hwu, hwv, huA, hvA]
        rcases hSA with rfl | rfl | rfl | rfl
        · exact hstep false false rfl
        · exact hstep true false rfl
        · exact hstep false true rfl
        · exact hstep true true rfl
      exact hne ((hrec A₁ hA₁ hS1).symm.trans (hrec A₂ hA₂ hS2))
    rw [hpart, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun A hA => h4 A hA
  have hterm_quad : ∀ A ∈ U,
      let R : ℝ := (∏ w ∈ A, x w) * ∏ w ∈ ((Aᶜ).erase u).erase v, (1 - x w)
      ∀ t : ℝ,
        term (x + t • d) A + term (x + t • d) (insert u A) +
        term (x + t • d) (insert v A) + term (x + t • d) (insert u (insert v A)) =
        R * ((f A * (1 - x u) * (1 - x v) + f (insert u A) * x u * (1 - x v) +
              f (insert v A) * (1 - x u) * x v + f (insert u (insert v A)) * x u * x v) +
            (-f A * (1 - x v) + f A * (1 - x u) + f (insert u A) * (1 - x v) +
              f (insert u A) * x u - f (insert v A) * x v - f (insert v A) * (1 - x u) +
              f (insert u (insert v A)) * x v - f (insert u (insert v A)) * x u) * t +
            (f (insert u A) + f (insert v A) - f (insert u (insert v A)) - f A) * t ^ 2) := by
    intro A hA R t
    have huA : u ∉ A := (Finset.mem_filter.mp hA).2.1
    have hvA : v ∉ A := (Finset.mem_filter.mp hA).2.2
    have htu : (x + t • d) u = x u + t := by
      rw [heval t u, ite_eq_left_iff.mpr fun h => absurd rfl h,
        ite_eq_right_iff.mpr fun h => absurd h huv]; ring
    have htv : (x + t • d) v = x v - t := by
      rw [heval t v, ite_eq_right_iff.mpr fun h => absurd h huv.symm,
        ite_eq_left_iff.mpr fun h => absurd rfl h]; ring
    have hpA : ∏ w ∈ A, (x + t • d) w = ∏ w ∈ A, x w := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwu : w ≠ u := fun h => huA (h ▸ hw)
      have hwv : w ≠ v := fun h => hvA (h ▸ hw)
      rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
        ite_eq_right_iff.mpr fun h => absurd h hwv]; ring
    let C' := ((Aᶜ).erase u).erase v
    have hpC : ∏ w ∈ C', (1 - (x + t • d) w) = ∏ w ∈ C', (1 - x w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [heval t w, ite_eq_right_iff.mpr fun h => absurd h hwu,
        ite_eq_right_iff.mpr fun h => absurd h hwv]; ring
    have hAc : Aᶜ = insert u (insert v C') := by
      ext w
      simp only [C', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huA]
      · by_cases hwv : w = v
        · subst hwv; simp [hvA, hwu]
        · simp [hwu, hwv]
    have hu_not_vC : u ∉ insert v C' := by
      simp only [C', Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨huv, fun h => h.2.1 rfl⟩
    have hv_not_C : v ∉ C' := fun h => (Finset.mem_erase.mp h).1 rfl
    have huAc : (insert u A)ᶜ = insert v C' := by
      ext w
      simp only [C', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [hvA, hwu]
        · simp [hwu, hwv]
    have hvAc : (insert v A)ᶜ = insert u C' := by
      ext w
      simp only [C', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
      by_cases hwu : w = u
      · subst hwu; simp [huA, huv]
      · by_cases hwv : w = v
        · subst hwv; simp [huv.symm]
        · simp [hwu, hwv]
    have huvAc : (insert u (insert v A))ᶜ = C' := by
      ext w
      simp only [C', Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have hu_not_C : u ∉ C' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hu_not_vA : u ∉ insert v A := by
      simp only [Finset.mem_insert, not_or]; exact ⟨huv, huA⟩
    dsimp only [term]
    rw [hAc, huAc, hvAc, huvAc,
      Finset.prod_insert hu_not_vC, Finset.prod_insert hv_not_C,
      Finset.prod_insert hu_not_vA, Finset.prod_insert huA, Finset.prod_insert hvA,
      Finset.prod_insert hu_not_C,
      hpA, hpC, htu, htv]
    dsimp only [R]
    ring
  change t₂ * (-∑ S : Finset V, term (x + t₁ • d) S) +
      t₁ * (-∑ S : Finset V, term (x + (-t₂) • d) S) ≤
    (t₁ + t₂) * (-∑ S : Finset V, term x S)
  have hgoal :
      (t₁ + t₂) * ∑ S : Finset V, term x S ≤
        t₂ * ∑ S : Finset V, term (x + t₁ • d) S +
          t₁ * ∑ S : Finset V, term (x + (-t₂) • d) S := by
    rw [hdecomp x, hdecomp (x + t₁ • d), hdecomp (x + (-t₂) • d),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    have hq0 := hterm_quad A hA 0
    simp only [zero_smul, add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hq0
    have hq1 := hterm_quad A hA t₁
    have hq2 := hterm_quad A hA (-t₂)
    set R : ℝ := (∏ w ∈ A, x w) * ∏ w ∈ ((Aᶜ).erase u).erase v, (1 - x w)
    have hR_nonneg : 0 ≤ R :=
      mul_nonneg (Finset.prod_nonneg fun w _ => (hx w).1)
        (Finset.prod_nonneg fun w _ => by linarith [(hx w).2])
    have hsub_A : 0 ≤ f (insert u A) + f (insert v A) - f (insert u (insert v A)) - f A := by
      have h1 := hsub (insert u A) (insert v A)
      have hunion : insert u A ∪ insert v A = insert u (insert v A) := by
        ext w; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter : insert u A ∩ insert v A = A := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwA, h2⟩
          · rcases h2 with hEq | hwA
            · exact absurd hEq huv
            · exact hwA
          · exact hwA
        · intro hwA; exact ⟨Or.inr hwA, Or.inr hwA⟩
      rw [hunion, hinter] at h1
      linarith
    have hstep := pipage_algebraic_convex_step
      (R * (f A * (1 - x u) * (1 - x v) + f (insert u A) * x u * (1 - x v) +
        f (insert v A) * (1 - x u) * x v + f (insert u (insert v A)) * x u * x v))
      (R * (-f A * (1 - x v) + f A * (1 - x u) + f (insert u A) * (1 - x v) +
        f (insert u A) * x u - f (insert v A) * x v - f (insert v A) * (1 - x u) +
        f (insert u (insert v A)) * x v - f (insert u (insert v A)) * x u))
      (R * (f (insert u A) + f (insert v A) - f (insert u (insert v A)) - f A)) t₁ t₂
    rw [hq0, hq1, hq2]
    have hC_nonneg : 0 ≤ R * (f (insert u A) + f (insert v A) - f (insert u (insert v A)) - f A) :=
      mul_nonneg hR_nonneg hsub_A
    have hmul_rhs :
        0 ≤ R * (f (insert u A) + f (insert v A) - f (insert u (insert v A)) - f A) *
          t₁ * t₂ * (t₁ + t₂) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_nonneg (le_of_lt ht₁)) (le_of_lt ht₂)) (by linarith)
    linarith
  linarith

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.submodular_multilinear_isPairConvexOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms submodular_multilinear_isPairConvexOn

private lemma pipage_find_pair_and_step {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ))
    (hF_pos : 0 < (floatingSet x).card) :
    ∃ B ∈ blocks, ∃ u ∈ B, ∃ v ∈ B, ∃ _huv : u ≠ v, ∃ t₁ t₂ : ℝ,
      0 < t₁ ∧ 0 < t₂ ∧
      let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
      let x₁ := x + t₁ • d
      let x₂ := x - t₂ • d
      (∀ w, 0 ≤ x₁ w ∧ x₁ w ≤ 1) ∧
      (∀ w, 0 ≤ x₂ w ∧ x₂ w ≤ 1) ∧
      (∀ B' ∈ blocks, ∑ w ∈ B', x₁ w = (k B' : ℝ)) ∧
      (∀ B' ∈ blocks, ∑ w ∈ B', x₂ w = (k B' : ℝ)) ∧
      (floatingSet x₁).card < (floatingSet x).card ∧
      (floatingSet x₂).card < (floatingSet x).card := by
  classical
  obtain ⟨u, huF⟩ := Finset.card_pos.mp hF_pos
  have hu_mem : u ∈ blocks.biUnion id := by rw [hcover]; exact Finset.mem_univ u
  obtain ⟨B, hB_mem, huB'⟩ := Finset.mem_biUnion.mp hu_mem
  have huB : u ∈ B := huB'
  have hex_v : ∃ v ∈ B, v ≠ u ∧ v ∈ floatingSet x := by
    by_contra hnone
    push Not at hnone
    have hbin : ∀ w ∈ B.erase u, x w = 0 ∨ x w = 1 := by
      intro w hw
      have hw_ne : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwB : w ∈ B := (Finset.mem_erase.mp hw).2
      have hnotF : w ∉ floatingSet x := hnone w hwB hw_ne
      simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_lt] at hnotF
      by_cases h0 : x w = 0
      · exact Or.inl h0
      · exact Or.inr (by linarith [hnotF (lt_of_le_of_ne (hx w).1 (Ne.symm h0)), (hx w).2])
    have hint : ∑ w ∈ B.erase u, x w = (((B.erase u).filter fun w => x w = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases hbin w hw with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsumB := hsum B hB_mem
    rw [← Finset.add_sum_erase _ _ huB, hint] at hsumB
    set m : ℕ := ((B.erase u).filter fun w => x w = 1).card
    have hxu := (Finset.mem_filter.mp huF).2
    have h1 : (m : ℝ) < (k B : ℝ) := by linarith
    have h2 : (k B : ℝ) < (m : ℝ) + 1 := by linarith
    have hm_lt : m < k B := by exact_mod_cast h1
    have hk_lt : k B < m + 1 := by exact_mod_cast h2
    omega
  obtain ⟨v, hvB, hvu, hvF⟩ := hex_v
  have huv : u ≠ v := hvu.symm
  have hxu := (Finset.mem_filter.mp huF).2
  have hxv := (Finset.mem_filter.mp hvF).2
  let t₁ : ℝ := min (1 - x u) (x v)
  let t₂ : ℝ := min (x u) (1 - x v)
  have ht₁ : 0 < t₁ := lt_min (by linarith) hxv.1
  have ht₂ : 0 < t₂ := lt_min hxu.1 (by linarith)
  let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have hd_u : d u = 1 := by
    simp [d, huv]
  have hd_v : d v = -1 := by
    simp [d, huv.symm]
  have hd_other : ∀ w, w ≠ u → w ≠ v → d w = 0 := fun w hwu hwv => by
    simp [d, hwu, hwv]
  have hbox₁ : ∀ w, 0 ≤ (x + t₁ • d) w ∧ (x + t₁ • d) w ≤ 1 := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu; rw [hd_u, mul_one]
      have hle : t₁ ≤ 1 - x w := min_le_left _ _
      constructor <;> linarith
    · by_cases hwv : w = v
      · subst hwv; rw [hd_v]
        have hle : t₁ ≤ x w := min_le_right _ _
        constructor <;> linarith
      · rw [hd_other w hwu hwv, mul_zero, add_zero]; exact hx w
  have hbox₂ : ∀ w, 0 ≤ (x - t₂ • d) w ∧ (x - t₂ • d) w ≤ 1 := by
    intro w
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu; rw [hd_u, mul_one]
      have hle : t₂ ≤ x w := min_le_left _ _
      constructor <;> linarith
    · by_cases hwv : w = v
      · subst hwv; rw [hd_v]
        have hle : t₂ ≤ 1 - x w := min_le_right _ _
        constructor <;> linarith
      · rw [hd_other w hwu hwv, mul_zero, sub_zero]; exact hx w
  have hsum_d : ∀ B' ∈ blocks, ∑ w ∈ B', d w = 0 := by
    intro B' hB'
    by_cases hEq : B' = B
    · subst hEq
      have hsub : ({u, v} : Finset V) ⊆ B' := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair huv, hd_u, hd_v]; ring
      · intro w _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hd_other w hnot.1 hnot.2
    · refine Finset.sum_eq_zero fun w hw => ?_
      have hdis := hdisj hB' hB_mem hEq
      have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hdis hw (h ▸ huB)
      have hwv : w ≠ v := fun h => Finset.disjoint_left.mp hdis hw (h ▸ hvB)
      exact hd_other w hwu hwv
  have hsum₁ : ∀ B' ∈ blocks, ∑ w ∈ B', (x + t₁ • d) w = (k B' : ℝ) := by
    intro B' hB'
    have hsplit : ∑ w ∈ B', (x + t₁ • d) w = (∑ w ∈ B', x w) + t₁ * ∑ w ∈ B', d w := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [hsplit, hsum B' hB', hsum_d B' hB', mul_zero, add_zero]
  have hsum₂ : ∀ B' ∈ blocks, ∑ w ∈ B', (x - t₂ • d) w = (k B' : ℝ) := by
    intro B' hB'
    have hsplit : ∑ w ∈ B', (x - t₂ • d) w = (∑ w ∈ B', x w) - t₂ * ∑ w ∈ B', d w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [hsplit, hsum B' hB', hsum_d B' hB', mul_zero, sub_zero]
  have hcard₁ : (floatingSet (x + t₁ • d)).card < (floatingSet x).card := by
    rcases le_total (1 - x u) (x v) with hle | hle
    · have ht₁_eq : t₁ = 1 - x u := min_eq_left hle
      have hsub : floatingSet (x + t₁ • d) ⊆ (floatingSet x).erase u := by
        intro w hw
        have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwu : w ≠ u := by
          intro h; subst h; rw [hd_u, mul_one, ht₁_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwu, ?_⟩
        by_cases hwv : w = v
        · subst hwv; exact hvF
        · rw [hd_other w hwu hwv, mul_zero, add_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem huF)
    · have ht₁_eq : t₁ = x v := min_eq_right hle
      have hsub : floatingSet (x + t₁ • d) ⊆ (floatingSet x).erase v := by
        intro w hw
        have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwv : w ≠ v := by
          intro h; subst h; rw [hd_v, ht₁_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwv, ?_⟩
        by_cases hwu : w = u
        · subst hwu; exact huF
        · rw [hd_other w hwu hwv, mul_zero, add_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvF)
  have hcard₂ : (floatingSet (x - t₂ • d)).card < (floatingSet x).card := by
    rcases le_total (x u) (1 - x v) with hle | hle
    · have ht₂_eq : t₂ = x u := min_eq_left hle
      have hsub : floatingSet (x - t₂ • d) ⊆ (floatingSet x).erase u := by
        intro w hw
        have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwu : w ≠ u := by
          intro h; subst h; rw [hd_u, mul_one, ht₂_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwu, ?_⟩
        by_cases hwv : w = v
        · subst hwv; exact hvF
        · rw [hd_other w hwu hwv, mul_zero, sub_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem huF)
    · have ht₂_eq : t₂ = 1 - x v := min_eq_right hle
      have hsub : floatingSet (x - t₂ • d) ⊆ (floatingSet x).erase v := by
        intro w hw
        have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwv : w ≠ v := by
          intro h; subst h; rw [hd_v, ht₂_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwv, ?_⟩
        by_cases hwu : w = u
        · subst hwu; exact huF
        · rw [hd_other w hwu hwv, mul_zero, sub_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvF)
  exact ⟨B, hB_mem, u, huB, v, hvB, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
    hcard₁, hcard₂⟩

/-- **Theorem C1 (`pipage_partition_deterministic`)**: Deterministic partition-polytope pipage
rounding preserving every exact block cardinality `∑_{v ∈ B} χ(v) = k(B)` and improving every
pair-concave objective `Φ(χ) ≤ Φ(x₀)` (and dually `Φ(χ) ≥ Φ(x₀)` for pair-convex objectives). -/
theorem pipage_partition_deterministic {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ))
    (Φ : (V → ℝ) → ℝ) (hΦ : IsPairConcaveOn blocks Φ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∀ B ∈ blocks, ∑ v ∈ B, χ v = (k B : ℝ)) ∧ Φ χ ≤ Φ x₀ := by
  classical
  have hmain :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n →
        (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        (∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ)) →
        ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
          (∀ B ∈ blocks, ∑ v ∈ B, χ v = (k B : ℝ)) ∧ Φ χ ≤ Φ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx hx_sum
      by_cases hF : (floatingSet x).card = 0
      · refine ⟨x, ?_, hx_sum, le_rfl⟩
        intro v
        have hv : v ∉ floatingSet x := by
          rw [Finset.card_eq_zero.mp hF]; exact Finset.notMem_empty v
        simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
          not_lt] at hv
        by_cases h0 : x v = 0
        · exact Or.inl h0
        · exact Or.inr (by linarith [hv (lt_of_le_of_ne (hx v).1 (Ne.symm h0)), (hx v).2])
      · obtain ⟨B, hB, u, hu, v, hv, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
            hcard₁, hcard₂⟩ :=
          pipage_find_pair_and_step blocks hdisj hcover k x hx hx_sum (Nat.pos_of_ne_zero hF)
        have hineq := hΦ x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
        have hbranch :
            Φ (x + t₁ • (Pi.single u (1 : ℝ) - Pi.single v 1)) ≤ Φ x ∨
            Φ (x - t₂ • (Pi.single u (1 : ℝ) - Pi.single v 1)) ≤ Φ x := by
          by_contra hboth
          push Not at hboth
          nlinarith
        rcases hbranch with hle₁ | hle₂
        · obtain ⟨χ, hbin, hksum, hΦχ⟩ :=
            ih _ (by rw [← hcard]; exact hcard₁) _ rfl hbox₁ hsum₁
          exact ⟨χ, hbin, hksum, le_trans hΦχ hle₁⟩
        · obtain ⟨χ, hbin, hksum, hΦχ⟩ :=
            ih _ (by rw [← hcard]; exact hcard₂) _ rfl hbox₂ hsum₂
          exact ⟨χ, hbin, hksum, le_trans hΦχ hle₂⟩
  exact hmain (floatingSet x₀).card x₀ rfl hx₀ hsum

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.pipage_partition_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_partition_deterministic

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

/-- **Theorem C2 (`pipage_randomized_negative_dependence`)**: Finite-support randomized pair-swap
rounding producing a discrete probability distribution `μ : List ((V → ℝ) × ℝ)` with:
(1) exact `{0, 1}` support and exact block cardinalities `∑_{v ∈ B} χ(v) = k(B)`,
(2) exact total probability `1` and exact marginals `E_μ[χ(v)] = x₀(v)`,
(3) universal pair-concave expectation domination `E_μ[Φ(χ)] ≤ Φ(x₀)`,
(4) exact two-sided negative cylinder dependence on every subset `S : Finset V`, and
(5) pure-polynomial MGF domination `E_μ[∏ (1 + z_v χ_v)] ≤ ∏ (1 + z_v x₀_v)` for all uniform-sign
`z` (`∀ v, 0 ≤ z v` or `∀ v, -1 ≤ z v ∧ z v ≤ 0`). -/
theorem pipage_randomized_negative_dependence {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ)) :
    ∃ μ : List ((V → ℝ) × ℝ),
      (∀ p ∈ μ, 0 ≤ p.2 ∧ (∀ v, p.1 v = 0 ∨ p.1 v = 1) ∧
        (∀ B ∈ blocks, ∑ v ∈ B, p.1 v = (k B : ℝ))) ∧
      (μ.map Prod.snd).sum = 1 ∧
      (∀ v, (μ.map fun p => p.2 * p.1 v).sum = x₀ v) ∧
      (∀ Φ : (V → ℝ) → ℝ, IsPairConcaveOn blocks Φ →
        (μ.map fun p => p.2 * Φ p.1).sum ≤ Φ x₀) ∧
      (∀ S : Finset V,
        (μ.map fun p => p.2 * ∏ v ∈ S, p.1 v).sum ≤ ∏ v ∈ S, x₀ v ∧
        (μ.map fun p => p.2 * ∏ v ∈ S, (1 - p.1 v)).sum ≤ ∏ v ∈ S, (1 - x₀ v)) ∧
      (∀ z : V → ℝ, (∀ v, 0 ≤ z v) ∨ (∀ v, -1 ≤ z v ∧ z v ≤ 0) →
        (μ.map fun p => p.2 * ∏ v : V, (1 + z v * p.1 v)).sum ≤ ∏ v : V, (1 + z v * x₀ v)) := by
  classical
  have hmain :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n →
        (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        (∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ)) →
        ∃ μ : List ((V → ℝ) × ℝ),
          (∀ p ∈ μ, 0 ≤ p.2 ∧ (∀ v, p.1 v = 0 ∨ p.1 v = 1) ∧
            (∀ B ∈ blocks, ∑ v ∈ B, p.1 v = (k B : ℝ))) ∧
          (μ.map Prod.snd).sum = 1 ∧
          (∀ v, (μ.map fun p => p.2 * p.1 v).sum = x v) ∧
          (∀ Φ : (V → ℝ) → ℝ, IsPairConcaveOn blocks Φ →
            (μ.map fun p => p.2 * Φ p.1).sum ≤ Φ x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx hx_sum
      by_cases hF : (floatingSet x).card = 0
      · have hx_bin : ∀ v, x v = 0 ∨ x v = 1 := by
          intro v
          have hv : v ∉ floatingSet x := by
            rw [Finset.card_eq_zero.mp hF]; exact Finset.notMem_empty v
          simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hv
          by_cases h0 : x v = 0
          · exact Or.inl h0
          · exact Or.inr (by linarith [hv (lt_of_le_of_ne (hx v).1 (Ne.symm h0)), (hx v).2])
        refine ⟨[(x, 1)], ?_, by simp, fun v => by simp, fun Φ _ => by simp⟩
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨zero_le_one, hx_bin, hx_sum⟩
      · obtain ⟨B, hB, u, hu, v, hv, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
            hcard₁, hcard₂⟩ :=
          pipage_find_pair_and_step blocks hdisj hcover k x hx hx_sum (Nat.pos_of_ne_zero hF)
        let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
        let x₁ := x + t₁ • d
        let x₂ := x - t₂ • d
        obtain ⟨μ₁, hμ₁_supp, hμ₁_tot, hμ₁_marg, hμ₁_conc⟩ :=
          ih _ (by rw [← hcard]; exact hcard₁) x₁ rfl hbox₁ hsum₁
        obtain ⟨μ₂, hμ₂_supp, hμ₂_tot, hμ₂_marg, hμ₂_conc⟩ :=
          ih _ (by rw [← hcard]; exact hcard₂) x₂ rfl hbox₂ hsum₂
        have hsum_t_pos : 0 < t₁ + t₂ := by linarith
        let p₁ : ℝ := t₂ / (t₁ + t₂)
        let p₂ : ℝ := t₁ / (t₁ + t₂)
        have hp₁ : 0 ≤ p₁ := div_nonneg (le_of_lt ht₂) (le_of_lt hsum_t_pos)
        have hp₂ : 0 ≤ p₂ := div_nonneg (le_of_lt ht₁) (le_of_lt hsum_t_pos)
        have hp_sum : p₁ + p₂ = 1 := by
          dsimp [p₁, p₂]
          field_simp [ne_of_gt hsum_t_pos]
          ring
        let μ : List ((V → ℝ) × ℝ) :=
          (μ₁.map fun q => (q.1, p₁ * q.2)) ++ (μ₂.map fun q => (q.1, p₂ * q.2))
        refine ⟨μ, ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [μ, List.mem_append, List.mem_map] at hq
          rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
          · exact ⟨mul_nonneg hp₁ (hμ₁_supp r hr).1, (hμ₁_supp r hr).2⟩
          · exact ⟨mul_nonneg hp₂ (hμ₂_supp r hr).1, (hμ₂_supp r hr).2⟩
        · simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          rw [list_sum_map_mul_left μ₁ p₁ Prod.snd, list_sum_map_mul_left μ₂ p₂ Prod.snd,
            hμ₁_tot, hμ₂_tot, mul_one, mul_one, hp_sum]
        · intro w
          simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have h1 :
              (μ₁.map fun q => p₁ * q.2 * q.1 w).sum = p₁ * (μ₁.map fun q => q.2 * q.1 w).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₁ * q.2 * q.1 w) =
                (fun q => p₁ * (q.2 * q.1 w)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          have h2 :
              (μ₂.map fun q => p₂ * q.2 * q.1 w).sum = p₂ * (μ₂.map fun q => q.2 * q.1 w).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₂ * q.2 * q.1 w) =
                (fun q => p₂ * (q.2 * q.1 w)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          rw [h1, h2, hμ₁_marg w, hμ₂_marg w]
          dsimp [p₁, p₂, x₁, x₂]
          field_simp [ne_of_gt hsum_t_pos]
          ring
        · intro Φ hΦ
          simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have h1 :
              (μ₁.map fun q => p₁ * q.2 * Φ q.1).sum = p₁ * (μ₁.map fun q => q.2 * Φ q.1).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₁ * q.2 * Φ q.1) =
                (fun q => p₁ * (q.2 * Φ q.1)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          have h2 :
              (μ₂.map fun q => p₂ * q.2 * Φ q.1).sum = p₂ * (μ₂.map fun q => q.2 * Φ q.1).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₂ * q.2 * Φ q.1) =
                (fun q => p₂ * (q.2 * Φ q.1)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          rw [h1, h2]
          have hle1 : p₁ * (μ₁.map fun q => q.2 * Φ q.1).sum ≤ p₁ * Φ x₁ :=
            mul_le_mul_of_nonneg_left (hμ₁_conc Φ hΦ) hp₁
          have hle2 : p₂ * (μ₂.map fun q => q.2 * Φ q.1).sum ≤ p₂ * Φ x₂ :=
            mul_le_mul_of_nonneg_left (hμ₂_conc Φ hΦ) hp₂
          have hsec := hΦ x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
          have hcomb : p₁ * Φ x₁ + p₂ * Φ x₂ ≤ Φ x := by
            dsimp [p₁, p₂, x₁, x₂, d]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsum_t_pos]
            linarith
          linarith
  obtain ⟨μ, hsupp, htot, hmarg, hconc⟩ := hmain (floatingSet x₀).card x₀ rfl hx₀ hsum
  refine ⟨μ, hsupp, htot, hmarg, hconc, ?_, ?_⟩
  · intro S
    refine ⟨?_, ?_⟩
    · have h1 : IsPairConcaveOn blocks (fun x => ∏ v ∈ S, x v) := by
        simpa using isPairConcaveOn_prod_affine blocks S (fun _ => 0) (fun _ => 1)
          (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
      exact hconc _ h1
    · have h2 : IsPairConcaveOn blocks (fun x => ∏ v ∈ S, (1 - x v)) := by
        simpa [sub_eq_add_neg] using isPairConcaveOn_prod_affine blocks S (fun _ => 1) (fun _ => -1)
          (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
      exact hconc _ h2
  · intro z hz
    have hmgf : IsPairConcaveOn blocks (fun x => ∏ v : V, (1 + z v * x v)) := by
      refine isPairConcaveOn_prod_affine blocks Finset.univ (fun _ => 1) z
        (fun _ _ => zero_le_one) ?_ ?_
      · intro w _
        rcases hz with hpos | hneg
        · linarith [hpos w]
        · linarith [(hneg w).1]
      · intro u _ v _
        rcases hz with hpos | hneg
        · exact mul_nonneg (hpos u) (hpos v)
        · exact mul_nonneg_of_nonpos_of_nonpos (hneg u).2 (hneg v).2
    exact hconc _ hmgf

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.pipage_randomized_negative_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_randomized_negative_dependence

/-! ## Part D: Elementary All-`r`, All-`L` Hurkens–Schrijver Hypergraph Augmentation -/

/-- Exact Hurkens–Schrijver (1989) packing ratio `ρ(r, p)` for `r ≥ 3` and `p = L + 1 ≥ 1`:
`ρ(r, 2k - 1) = (r (r - 1)^k - r) / (2 (r - 1)^k - r)` and
`ρ(r, 2k) = (r (r - 1)^k - 2) / (2 (r - 1)^k - 2)`. -/
noncomputable def hurkensSchrijverRho (r p : ℕ) : ℝ :=
  if p % 2 = 1 then
    let k := (p + 1) / 2
    ((r : ℝ) * (((r : ℝ) - 1) ^ k) - (r : ℝ)) / (2 * (((r : ℝ) - 1) ^ k) - (r : ℝ))
  else
    let k := p / 2
    ((r : ℝ) * (((r : ℝ) - 1) ^ k) - 2) / (2 * (((r : ℝ) - 1) ^ k) - 2)

private lemma geom_avg_ineq (q : ℝ) (hq : 1 ≤ q) {t k : ℕ} (htk : t ≤ k) :
    (k : ℝ) * (q ^ t - 1) ≤ (t : ℝ) * (q ^ k - 1) := by
  have hgeom : ∀ n : ℕ, (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
    intro n
    have h := geom_sum_mul q n
    linarith
  rw [← hgeom t, ← hgeom k]
  have hsplit : ∑ i ∈ Finset.range k, q ^ i =
      (∑ i ∈ Finset.range t, q ^ i) + ∑ i ∈ Finset.Ico t k, q ^ i :=
    (Finset.sum_range_add_sum_Ico (fun i => q ^ i) htk).symm
  have hlow_sum : ∑ i ∈ Finset.range t, q ^ i ≤ (t : ℝ) * q ^ t := by
    calc
      ∑ i ∈ Finset.range t, q ^ i ≤ ∑ _i ∈ Finset.range t, q ^ t :=
        Finset.sum_le_sum fun i hi =>
          pow_le_pow_right₀ hq (le_of_lt (Finset.mem_range.mp hi))
      _ = (t : ℝ) * q ^ t := by simp
  have hhigh_sum : ((k - t : ℕ) : ℝ) * q ^ t ≤ ∑ i ∈ Finset.Ico t k, q ^ i := by
    calc
      ((k - t : ℕ) : ℝ) * q ^ t = ∑ _i ∈ Finset.Ico t k, q ^ t := by
        simp [Nat.card_Ico]
      _ ≤ ∑ i ∈ Finset.Ico t k, q ^ i :=
        Finset.sum_le_sum fun i hi =>
          pow_le_pow_right₀ hq (Finset.mem_Ico.mp hi).1
  have hcast : (k : ℝ) = (t : ℝ) + ((k - t : ℕ) : ℝ) := by
    have : k = t + (k - t) := (Nat.add_sub_of_le htk).symm
    exact_mod_cast this
  have hsum_ineq :
      (k : ℝ) * ∑ i ∈ Finset.range t, q ^ i ≤ (t : ℝ) * ∑ i ∈ Finset.range k, q ^ i := by
    rw [hsplit, hcast]
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hkt_nn : (0 : ℝ) ≤ ((k - t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have h1 : (q - 1) * ((k : ℝ) * ∑ i ∈ Finset.range t, q ^ i) ≤
      (q - 1) * ((t : ℝ) * ∑ i ∈ Finset.range k, q ^ i) :=
    mul_le_mul_of_nonneg_left hsum_ineq hq1
  linarith

private lemma pow_sub_one_ge_mul (q : ℝ) (hq : 1 ≤ q) (k : ℕ) :
    (k : ℝ) * (q - 1) ≤ q ^ k - 1 := by
  have hgeom : (q - 1) * ∑ i ∈ Finset.range k, q ^ i = q ^ k - 1 := by
    have h := geom_sum_mul q k
    linarith
  rw [← hgeom]
  have hsum_ge : (k : ℝ) ≤ ∑ i ∈ Finset.range k, q ^ i := by
    calc
      (k : ℝ) = ∑ _i ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range k, q ^ i :=
        Finset.sum_le_sum fun i _ => one_le_pow₀ hq
  have hq1 : 0 ≤ q - 1 := by linarith
  nlinarith

private lemma hs_weights_properties (r p : ℕ) (hr : 3 ≤ r) (hp : 2 ≤ p) :
    let s := if p % 2 = 0 then p / 2 - 1 else (p + 1) / 2 - 2
    ∃ (c : ℕ → ℝ) (cW : ℝ),
      (∀ j ≤ s, 0 ≤ c j) ∧
      (0 ≤ cW) ∧
      (∀ j ≤ s, c 0 ≤ c j) ∧
      (1 + ((r : ℝ) - 1) * c 0 = hurkensSchrijverRho r p) ∧
      (∀ j, 1 ≤ j → j ≤ s → 1 - c (j - 1) + ((r : ℝ) - 1) * c j = hurkensSchrijverRho r p) ∧
      ((r : ℝ) * cW ≤ hurkensSchrijverRho r p) ∧
      (∀ j ≤ s, ((j + 1 : ℕ) : ℝ) / (p : ℝ) ≤ c j) ∧
      ((1 / 2 : ℝ) ≤ cW ∧ 1 ≤ cW + 2 * c 0) ∧
      ((p % 2 = 0 → c s = 1 / 2 ∧ cW = 1 / 2) ∧
        (p % 2 = 1 → c s + cW = 1 ∧ 1 ≤ 2 * cW)) := by
  set q : ℝ := (r : ℝ) - 1
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hq_ge1 : (1 : ℝ) ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hr_eq : (r : ℝ) = q + 1 := by ring
  by_cases hpar : p % 2 = 0
  · let k := p / 2
    have hk_ge1 : 1 ≤ k := by omega
    have hp_eq : p = 2 * k := by omega
    have hmod_ne1 : p % 2 ≠ 1 := by omega
    have hqk_ge2 : (2 : ℝ) ≤ q ^ k := by
      calc
        (2 : ℝ) = 2 ^ 1 := by ring
        _ ≤ q ^ 1 := by simpa using hq_ge2
        _ ≤ q ^ k := pow_le_pow_right₀ hq_ge1 hk_ge1
    have hden_pos : 0 < 2 * (q ^ k - 1) := by linarith
    have hrho_eq : hurkensSchrijverRho r p = ((q + 1) * q ^ k - 2) / (2 * (q ^ k - 1)) := by
      simp only [hurkensSchrijverRho, ite_eq_right_iff.mpr fun h => absurd h hmod_ne1]
      dsimp only [k, q]
      ring
    let c : ℕ → ℝ := fun j => (q ^ k - q ^ (k - 1 - j)) / (2 * (q ^ k - 1))
    let cW : ℝ := 1 / 2
    refine ⟨c, cW, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _
      refine div_nonneg ?_ (le_of_lt hden_pos)
      have hpow : q ^ (k - 1 - j) ≤ q ^ k := pow_le_pow_right₀ hq_ge1 (by omega)
      linarith
    · intro j _
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
      have hpow : q ^ (k - 1 - j) ≤ q ^ (k - 1 - 0) := pow_le_pow_right₀ hq_ge1 (by omega)
      linarith
    · rw [hrho_eq]
      dsimp [c]
      have hpow : q * q ^ (k - 1) = q ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
      have hD : 2 * (q ^ k - 1) ≠ 0 := ne_of_gt hden_pos
      calc
        1 + q * ((q ^ k - q ^ (k - 1)) / (2 * (q ^ k - 1)))
            = (2 * (q ^ k - 1) + q * (q ^ k - q ^ (k - 1))) / (2 * (q ^ k - 1)) := by
              rw [mul_div_assoc', add_div, div_self hD]
        _ = ((q + 1) * q ^ k - 2) / (2 * (q ^ k - 1)) := by
              congr 1; linarith [hpow]
    · intro j hj1 hjs
      have hjs' : j ≤ k - 1 := by simpa [hpar, k] using hjs
      rw [hrho_eq]
      dsimp [c]
      have hstep_pow : q * q ^ (k - 1 - j) = q ^ (k - 1 - (j - 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      have hD : 2 * (q ^ k - 1) ≠ 0 := ne_of_gt hden_pos
      calc
        1 - (q ^ k - q ^ (k - 1 - (j - 1))) / (2 * (q ^ k - 1)) +
            q * ((q ^ k - q ^ (k - 1 - j)) / (2 * (q ^ k - 1)))
            = (2 * (q ^ k - 1) - (q ^ k - q ^ (k - 1 - (j - 1))) +
                q * (q ^ k - q ^ (k - 1 - j))) / (2 * (q ^ k - 1)) := by
              rw [mul_div_assoc', add_div, sub_div (2 * (q ^ k - 1)), div_self hD]
        _ = ((q + 1) * q ^ k - 2) / (2 * (q ^ k - 1)) := by
              congr 1; linarith [hstep_pow]
    · rw [hrho_eq, hr_eq]
      dsimp [cW]
      rw [le_div_iff₀ hden_pos]
      nlinarith
    · intro j hjs
      have hjs' : j ≤ k - 1 := by simpa [hpar, k] using hjs
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_r : (p : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hp_eq
      dsimp [c]
      rw [div_le_div_iff₀ hp_pos hden_pos, hp_r]
      set t := k - 1 - j
      have htk : t ≤ k := by omega
      have hj1_eq : ((j + 1 : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := by
        have : j + 1 + t = k := by omega
        have h' : ((j + 1 : ℕ) : ℝ) + (t : ℝ) = (k : ℝ) := by exact_mod_cast this
        linarith
      have havg := geom_avg_ineq q hq_ge1 htk
      rw [hj1_eq]
      linarith
    · refine ⟨le_rfl, ?_⟩
      dsimp [c, cW]
      have hpow : q * q ^ (k - 1) = q ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
      have hqkm1_nn : 0 ≤ q ^ (k - 1) := pow_nonneg (le_of_lt hq_pos) _
      have hge : (1 / 2 : ℝ) ≤ 2 * ((q ^ k - q ^ (k - 1)) / (2 * (q ^ k - 1))) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        nlinarith [hpow, hq_ge2, hqkm1_nn]
      linarith
    · intro _
      refine ⟨?_, rfl⟩
      dsimp [c]
      have hsub : k - 1 - (if p % 2 = 0 then p / 2 - 1 else (p + 1) / 2 - 2) = 0 := by
        simp only [hpar, ↓reduceIte, k]; omega
      rw [hsub, pow_zero, div_eq_div_iff (ne_of_gt hden_pos) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · intro hodd; omega
  · have hodd : p % 2 = 1 := by omega
    let k := (p + 1) / 2
    have hk_ge2 : 2 ≤ k := by omega
    have hp_eq : p = 2 * k - 1 := by omega
    have hqk_ge4 : (4 : ℝ) ≤ q ^ k := by
      calc
        (4 : ℝ) = 2 ^ 2 := by ring
        _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq_ge2 2
        _ ≤ q ^ k := pow_le_pow_right₀ hq_ge1 hk_ge2
    have hden_pos : 0 < 2 * q ^ k - (q + 1) := by
      have hqkm1 : (2 : ℝ) ≤ q ^ (k - 1) := by
        calc
          (2 : ℝ) = 2 ^ 1 := by ring
          _ ≤ q ^ 1 := by simpa using hq_ge2
          _ ≤ q ^ (k - 1) := pow_le_pow_right₀ hq_ge1 (by omega)
      have hpow : q * q ^ (k - 1) = q ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      nlinarith
    have hrho_eq : hurkensSchrijverRho r p =
        ((q + 1) * q ^ k - (q + 1)) / (2 * q ^ k - (q + 1)) := by
      simp only [hurkensSchrijverRho, hodd, ↓reduceIte]
      dsimp only [k, q]
      ring
    let c : ℕ → ℝ := fun j => (q ^ k - q ^ (k - 1 - j)) / (2 * q ^ k - (q + 1))
    let cW : ℝ := (q ^ k - 1) / (2 * q ^ k - (q + 1))
    refine ⟨c, cW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _
      refine div_nonneg ?_ (le_of_lt hden_pos)
      have hpow : q ^ (k - 1 - j) ≤ q ^ k := pow_le_pow_right₀ hq_ge1 (by omega)
      linarith
    · exact div_nonneg (by linarith) (le_of_lt hden_pos)
    · intro j _
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
      have hpow : q ^ (k - 1 - j) ≤ q ^ (k - 1 - 0) := pow_le_pow_right₀ hq_ge1 (by omega)
      linarith
    · rw [hrho_eq]
      dsimp [c]
      have hpow : q * q ^ (k - 1) = q ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hD : 2 * q ^ k - (q + 1) ≠ 0 := ne_of_gt hden_pos
      calc
        1 + q * ((q ^ k - q ^ (k - 1)) / (2 * q ^ k - (q + 1)))
            = (2 * q ^ k - (q + 1) + q * (q ^ k - q ^ (k - 1))) / (2 * q ^ k - (q + 1)) := by
              rw [mul_div_assoc', add_div, div_self hD]
        _ = ((q + 1) * q ^ k - (q + 1)) / (2 * q ^ k - (q + 1)) := by
              congr 1; linarith [hpow]
    · intro j hj1 hjs
      have hjs' : j ≤ k - 2 := by simpa [hpar, k] using hjs
      rw [hrho_eq]
      dsimp [c]
      have hstep_pow : q * q ^ (k - 1 - j) = q ^ (k - 1 - (j - 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      have hD : 2 * q ^ k - (q + 1) ≠ 0 := ne_of_gt hden_pos
      calc
        1 - (q ^ k - q ^ (k - 1 - (j - 1))) / (2 * q ^ k - (q + 1)) +
            q * ((q ^ k - q ^ (k - 1 - j)) / (2 * q ^ k - (q + 1)))
            = (2 * q ^ k - (q + 1) - (q ^ k - q ^ (k - 1 - (j - 1))) +
                q * (q ^ k - q ^ (k - 1 - j))) / (2 * q ^ k - (q + 1)) := by
              rw [mul_div_assoc', add_div, sub_div (2 * q ^ k - (q + 1)), div_self hD]
        _ = ((q + 1) * q ^ k - (q + 1)) / (2 * q ^ k - (q + 1)) := by
              congr 1; linarith [hstep_pow]
    · rw [hrho_eq, hr_eq]
      dsimp [cW]
      rw [mul_div_assoc']
      apply le_of_eq
      congr 1
      ring
    · intro j hjs
      have hjs' : j ≤ k - 2 := by simpa [hpar, k] using hjs
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_r : (p : ℝ) = 2 * (k : ℝ) - 1 := by
        have : p + 1 = 2 * k := by omega
        have h' : (p : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast this
        linarith
      dsimp [c]
      rw [div_le_div_iff₀ hp_pos hden_pos, hp_r]
      -- Step 1: endpoint `m = k - 1` from `q^k - 1 ≥ k (q - 1)`
      have hend : ((k - 1 : ℕ) : ℝ) * (2 * q ^ k - (q + 1)) ≤
          (2 * (k : ℝ) - 1) * (q ^ k - q) := by
        have h1 := pow_sub_one_ge_mul q hq_ge1 k
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
        rw [hkm1]
        linarith
      -- Step 2: monotonicity from `geom_avg_ineq` at `(k' = k - 1, t = k - 1 - (j + 1))`
      have hmono : ((j + 1 : ℕ) : ℝ) * (q ^ k - q) ≤
          ((k - 1 : ℕ) : ℝ) * (q ^ k - q ^ (k - 1 - j)) := by
        set t := k - 1 - (j + 1)
        have htk' : t ≤ k - 1 := by omega
        have havg := geom_avg_ineq q hq_ge1 htk'
        have hj1_eq : ((j + 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - (t : ℝ) := by
          have : j + 1 + t = k - 1 := by omega
          have h' : ((j + 1 : ℕ) : ℝ) + (t : ℝ) = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hpow_k : q * q ^ (k - 1) = q ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hpow_t : q * q ^ t = q ^ (k - 1 - j) := by
          rw [← pow_succ']
          congr 1
          omega
        have hmul : q * (((j + 1 : ℕ) : ℝ) * (q ^ (k - 1) - 1)) ≤
            q * (((k - 1 : ℕ) : ℝ) * (q ^ (k - 1) - q ^ t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hq_pos)
          rw [hj1_eq]
          linarith
        nlinarith [hpow_k, hpow_t]
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hj1_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2km1_nn : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        linarith
      have hcomb :
          ((k - 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * (2 * q ^ k - (q + 1))) ≤
            ((k - 1 : ℕ) : ℝ) * ((q ^ k - q ^ (k - 1 - j)) * (2 * (k : ℝ) - 1)) := by
        calc
          ((k - 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * (2 * q ^ k - (q + 1)))
              = ((j + 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (2 * q ^ k - (q + 1))) := by ring
          _ ≤ ((j + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) - 1) * (q ^ k - q)) :=
              mul_le_mul_of_nonneg_left hend hj1_nn
          _ = (2 * (k : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) * (q ^ k - q)) := by ring
          _ ≤ (2 * (k : ℝ) - 1) * (((k - 1 : ℕ) : ℝ) * (q ^ k - q ^ (k - 1 - j))) :=
              mul_le_mul_of_nonneg_left hmono h2km1_nn
          _ = ((k - 1 : ℕ) : ℝ) * ((q ^ k - q ^ (k - 1 - j)) * (2 * (k : ℝ) - 1)) := by ring
      exact le_of_mul_le_mul_left hcomb hkm1_pos
    · refine ⟨?_, ?_⟩
      · dsimp [cW]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
        linarith
      · dsimp [c, cW]
        have hpow : q * q ^ (k - 1) = q ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hqkm1_nn : 0 ≤ q ^ (k - 1) := pow_nonneg (le_of_lt hq_pos) _
        rw [mul_div_assoc', ← add_div, le_div_iff₀ hden_pos]
        nlinarith [hpow, hq_ge2, hqkm1_nn]
    · intro heven; omega
    · intro _
      refine ⟨?_, ?_⟩
      · dsimp [c, cW]
        have hsub : k - 1 - (if p % 2 = 0 then p / 2 - 1 else (p + 1) / 2 - 2) = 1 := by
          simp only [hpar, ↓reduceIte, k]; omega
        rw [hsub, pow_one, ← add_div, div_eq_iff (ne_of_gt hden_pos)]
        ring
      · dsimp [cW]
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        linarith

open Classical in
/-- Vertices of `B` at BFS distance `≤ j` from `U₀ = N_G(A₁)` in the 2-neighbor multigraph
`H₂ = (B, A₂)`. -/
noncomputable def hsReach {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) : ℕ → Finset B
  | 0 => Finset.univ.filter fun b : B =>
      ∃ a : A, (Finset.univ.filter fun b' => adj a b').card = 1 ∧ adj a b
  | j + 1 =>
      let prev := hsReach adj j
      prev ∪ Finset.univ.filter fun b : B =>
        ∃ x ∈ prev, ∃ a : A,
          (Finset.univ.filter fun b' => adj a b').card = 2 ∧ adj a x ∧ adj a b

open Classical in
/-- The `j`-th BFS distance layer `U_j` from `U₀` in `H₂ = (B, A₂)`. -/
noncomputable def hsLayer {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) : ℕ → Finset B
  | 0 => hsReach adj 0
  | j + 1 => hsReach adj (j + 1) \ hsReach adj j

private lemma hsReach_mono {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) {i j : ℕ} (hij : i ≤ j) : hsReach adj i ⊆ hsReach adj j := by
  classical
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact Finset.Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans (ih (Nat.lt_succ_iff.mp hlt)) Finset.subset_union_left

private lemma hsLayer_subset_reach {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) (j : ℕ) : hsLayer adj j ⊆ hsReach adj j := by
  classical
  cases j with
  | zero => exact Finset.Subset.rfl
  | succ j => exact Finset.sdiff_subset

private lemma hsLayer_disjoint {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) {i j : ℕ} (hij : i ≠ j) : Disjoint (hsLayer adj i) (hsLayer adj j) := by
  classical
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  cases j with
  | zero => omega
  | succ j =>
    rw [Finset.disjoint_left]
    intro b hbi hbj
    have hb_in : b ∈ hsReach adj j :=
      hsReach_mono adj (Nat.lt_succ_iff.mp hlt) (hsLayer_subset_reach adj i hbi)
    exact (Finset.mem_sdiff.mp hbj).2 hb_in

open Classical in
private lemma hsReach_eq_biUnion_layers {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) (m : ℕ) :
    hsReach adj m = (Finset.range (m + 1)).biUnion (hsLayer adj) := by
  induction m with
  | zero => simp [hsLayer]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext b
    simp only [hsLayer, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hb
      by_cases hprev : b ∈ hsReach adj m
      · exact Or.inr hprev
      · exact Or.inl ⟨hb, hprev⟩
    · rintro (⟨hb, _⟩ | hprev)
      · exact hb
      · exact hsReach_mono adj (Nat.le_succ m) hprev

private lemma hsLayer_succ_exists_pred {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) {j : ℕ} {b : B} (hb : b ∈ hsLayer adj (j + 1)) :
    b ∉ hsReach adj j ∧
    ∃ x ∈ hsLayer adj j, ∃ a : A,
      (open Classical in (Finset.univ.filter fun b' => adj a b').card = 2) ∧
      adj a x ∧ adj a b := by
  classical
  have h1 := Finset.mem_sdiff.mp hb
  have hmem_union : b ∈ hsReach adj (j + 1) := h1.1
  have hnot_prev : b ∉ hsReach adj j := h1.2
  refine ⟨hnot_prev, ?_⟩
  simp only [hsReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_union
  rcases hmem_union with hprev | ⟨x, hx_prev, a, ha2, hax, hab⟩
  · exact absurd hprev hnot_prev
  · refine ⟨x, ?_, a, by convert ha2, hax, hab⟩
    cases j with
    | zero => exact hx_prev
    | succ j' =>
      refine Finset.mem_sdiff.mpr ⟨hx_prev, fun hx_old => hnot_prev ?_⟩
      simp only [hsReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨x, hx_old, a, ha2, hax, hab⟩

private lemma hsReach_adj_A2_step {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) {j : ℕ} {x y : B} {a : A}
    (hx : x ∈ hsReach adj j)
    (ha2 : open Classical in (Finset.univ.filter fun b' => adj a b').card = 2)
    (hax : adj a x) (hay : adj a y) : y ∈ hsReach adj (j + 1) := by
  classical
  simp only [hsReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨x, hx, a, by convert ha2, hax, hay⟩

open Classical in
/-- **Theorem D1a (`hurkens_schrijver_forest_hall_lemma`)**: Disjoint-Tree Forest-Hall Lemma on
the BFS distance layers `hsLayer adj 0, ..., hsLayer adj s` of `H₂ = (B, A₂)` under the `p`-Hall
condition (`p ≥ 2`, `2 * s + 2 ≤ p`). Proves leaf uniqueness on `U₀`, parent uniqueness on
`U₁, ..., U_s` with injective parent-edge map, absence of intra-layer `A₂`-edges whenever
`2 * j + 3 ≤ p`, and the Forest-Hall lower bound `p ≤ ∑_{b ∈ N(a)} (depth(b) + 1)` for every
`a ∈ A≥₃` with `N(a) ⊆ ⋃_{j ≤ s} U_j`. -/
theorem hurkens_schrijver_forest_hall_lemma {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) (p s : ℕ) (hA : Nonempty A) (hp : 2 ≤ p) (hs : 2 * s + 2 ≤ p)
    (hHall : ∀ X : Finset A, X.card ≤ p →
      X.card ≤ (Finset.univ.filter fun b : B => ∃ a ∈ X, adj a b).card) :
    ∃ (leaf : B → A) (parEdge : B → A) (parVert : B → B) (depth : B → ℕ),
      (∀ b ∈ hsLayer adj 0,
        (Finset.univ.filter fun b' => adj (leaf b) b') = {b}) ∧
      (∀ a : A, (Finset.univ.filter fun b' => adj a b').card = 1 →
        ∃ b ∈ hsLayer adj 0, a = leaf b) ∧
      (∀ j ≤ s, ∀ b ∈ hsLayer adj j, depth b = j) ∧
      (∀ j < s, ∀ b ∈ hsLayer adj (j + 1),
        parVert b ∈ hsLayer adj j ∧
        (Finset.univ.filter fun b' => adj (parEdge b) b') = {b, parVert b} ∧
        (∀ a : A, (Finset.univ.filter fun b' => adj a b').card = 2 →
          adj a b → (∃ x ∈ hsReach adj j, x ≠ b ∧ adj a x) → a = parEdge b)) ∧
      (Set.InjOn parEdge (hsReach adj s \ hsLayer adj 0 : Finset B)) ∧
      (∀ j ≤ s, 2 * j + 3 ≤ p → ∀ a : A,
        (Finset.univ.filter fun b' => adj a b').card = 2 →
        ∀ x ∈ hsLayer adj j, ∀ y ∈ hsLayer adj j, x ≠ y → ¬(adj a x ∧ adj a y)) ∧
      (∀ a : A, 3 ≤ (Finset.univ.filter fun b' => adj a b').card →
        (Finset.univ.filter fun b' => adj a b') ⊆ hsReach adj s →
        p ≤ ∑ b ∈ Finset.univ.filter fun b' => adj a b', (depth b + 1)) := by
  let N : A → Finset B := fun a => Finset.univ.filter fun b => adj a b
  -- Step 1: Leaf uniqueness on U₀ = hsLayer adj 0
  have hleaf_ex : ∀ b ∈ hsLayer adj 0, ∃ a : A, N a = {b} := by
    intro b hb
    have h1 := (Finset.mem_filter.mp hb).2
    obtain ⟨a, ha1, hab⟩ := h1
    refine ⟨a, ?_⟩
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp ha1
    have hb_in : b ∈ N a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
    change N a = {b₀} at hb₀
    rw [hb₀, Finset.mem_singleton] at hb_in
    subst hb_in
    exact hb₀
  let leaf : B → A := fun b =>
    if h : b ∈ hsLayer adj 0 then Classical.choose (hleaf_ex b h) else Classical.choice hA
  have hleaf_spec : ∀ b ∈ hsLayer adj 0, N (leaf b) = {b} := by
    intro b hb
    have hlf : leaf b = Classical.choose (hleaf_ex b hb) := by
      dsimp only [leaf]; rw [dite_eq_left_of_eq_true (eq_true hb)]
    rw [hlf]
    exact Classical.choose_spec (hleaf_ex b hb)
  have hleaf_uniq : ∀ b ∈ hsLayer adj 0, ∀ a : A, N a = {b} → a = leaf b := by
    intro b hb a ha
    by_contra hne
    have hX := hHall {a, leaf b} (by rw [Finset.card_pair hne]; exact hp)
    rw [Finset.card_pair hne] at hX
    have hsub :
        (Finset.univ.filter fun b' : B => ∃ e ∈ ({a, leaf b} : Finset A), adj e b') ⊆ {b} := by
      intro b' hb'
      obtain ⟨e, he, heb'⟩ := (Finset.mem_filter.mp hb').2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      have hb'_in : b' ∈ N e := Finset.mem_filter.mpr ⟨Finset.mem_univ b', heb'⟩
      rcases he with rfl | rfl
      · rwa [ha] at hb'_in
      · rwa [hleaf_spec b hb] at hb'_in
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  have hA1_leaf : ∀ a : A, (N a).card = 1 → ∃ b ∈ hsLayer adj 0, a = leaf b := by
    intro a ha1
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha1
    have hab : adj a b := by
      have : b ∈ N a := by rw [hb_eq]; exact Finset.mem_singleton_self b
      exact (Finset.mem_filter.mp this).2
    have hb0 : b ∈ hsLayer adj 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ha1, hab⟩
    exact ⟨b, hb0, hleaf_uniq b hb0 a hb_eq⟩
  -- Step 2: Global depth, parVert, parEdge, and ancestor chains
  have hdepth_ex : ∀ b ∈ hsReach adj s, ∃ j ≤ s, b ∈ hsLayer adj j := by
    intro b hb
    rw [hsReach_eq_biUnion_layers] at hb
    obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hb
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hbj⟩
  let depth : B → ℕ := fun b =>
    if h : b ∈ hsReach adj s then Classical.choose (hdepth_ex b h) else 0
  have hdepth_spec : ∀ j ≤ s, ∀ b ∈ hsLayer adj j, depth b = j := by
    intro j hj b hb
    have hbr : b ∈ hsReach adj s := hsReach_mono adj hj (hsLayer_subset_reach adj j hb)
    have hdep_eq : depth b = Classical.choose (hdepth_ex b hbr) := by
      dsimp only [depth]; rw [dite_eq_left_of_eq_true (eq_true hbr)]
    rw [hdep_eq]
    have hch := Classical.choose_spec (hdepth_ex b hbr)
    by_contra hne
    exact Finset.disjoint_left.mp (hsLayer_disjoint adj hne) hch.2 hb
  have hpred_ex : ∀ b ∈ hsReach adj s \ hsLayer adj 0,
      ∃ x ∈ hsLayer adj (depth b - 1), ∃ a : A,
        (N a).card = 2 ∧ adj a x ∧ adj a b := by
    intro b hb
    have hbr := (Finset.mem_sdiff.mp hb).1
    have hb0 := (Finset.mem_sdiff.mp hb).2
    obtain ⟨j, hjs, hbj⟩ := hdepth_ex b hbr
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      exact hb0 hbj
    have hdep : depth b = j := hdepth_spec j hjs b hbj
    rw [hdep]
    have hbj' : b ∈ hsLayer adj ((j - 1) + 1) := by
      rwa [Nat.sub_add_cancel hj_pos]
    obtain ⟨_, x, hx, a, ha2, hax, hab⟩ := hsLayer_succ_exists_pred adj hbj'
    exact ⟨x, hx, a, ha2, hax, hab⟩
  let parVert : B → B := fun b =>
    if h : b ∈ hsReach adj s \ hsLayer adj 0 then Classical.choose (hpred_ex b h) else b
  let parEdge : B → A := fun b =>
    if h : b ∈ hsReach adj s \ hsLayer adj 0 then
      Classical.choose (Classical.choose_spec (hpred_ex b h)).2
    else
      Classical.choice hA
  have hpar_spec : ∀ j < s, ∀ b ∈ hsLayer adj (j + 1),
      parVert b ∈ hsLayer adj j ∧ N (parEdge b) = {b, parVert b} := by
    intro j hjs b hb
    have hbr : b ∈ hsReach adj s :=
      hsReach_mono adj (by omega) (hsLayer_subset_reach adj (j + 1) hb)
    have hb0 : b ∉ hsLayer adj 0 := fun h0 =>
      Finset.disjoint_left.mp (hsLayer_disjoint adj (Nat.succ_ne_zero j)) hb h0
    have hmem : b ∈ hsReach adj s \ hsLayer adj 0 := Finset.mem_sdiff.mpr ⟨hbr, hb0⟩
    have hdep : depth b = j + 1 := hdepth_spec (j + 1) (by omega) b hb
    have h1 := Classical.choose_spec (hpred_ex b hmem)
    have h2 := Classical.choose_spec h1.2
    have hpv_eq : parVert b = Classical.choose (hpred_ex b hmem) := by
      dsimp only [parVert]; rw [dite_eq_left_of_eq_true (eq_true hmem)]
    have hpv_mem : parVert b ∈ hsLayer adj j := by
      rw [hpv_eq]
      simpa [hdep] using h1.1
    refine ⟨hpv_mem, ?_⟩
    have hpe : parEdge b = Classical.choose h1.2 := by
      dsimp only [parEdge]; rw [dite_eq_left_of_eq_true (eq_true hmem)]
    rw [hpe]
    have hne : b ≠ parVert b := fun hEq =>
      Finset.disjoint_left.mp (hsLayer_disjoint adj (Nat.succ_ne_self j)) hb (hEq ▸ hpv_mem)
    have hsub : ({b, parVert b} : Finset B) ⊆ N (Classical.choose h1.2) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.2⟩
      · rw [hpv_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, h2.1])).symm
  -- Step 3: Unconditional injectivity of parEdge on hsReach adj s \ hsLayer adj 0!
  have hpar_inj : Set.InjOn parEdge (hsReach adj s \ hsLayer adj 0 : Finset B) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ hsReach adj s \ hsLayer adj 0 := hb₁
    have hb₂' : b₂ ∈ hsReach adj s \ hsLayer adj 0 := hb₂
    obtain ⟨j₁, hj₁s, hbj₁⟩ := hdepth_ex b₁ (Finset.mem_sdiff.mp hb₁').1
    obtain ⟨j₂, hj₂s, hbj₂⟩ := hdepth_ex b₂ (Finset.mem_sdiff.mp hb₂').1
    have hj₁_pos : 1 ≤ j₁ := by
      by_contra h0; have : j₁ = 0 := by omega
      subst this; exact (Finset.mem_sdiff.mp hb₁').2 hbj₁
    have hj₂_pos : 1 ≤ j₂ := by
      by_contra h0; have : j₂ = 0 := by omega
      subst this; exact (Finset.mem_sdiff.mp hb₂').2 hbj₂
    have hsp₁ := hpar_spec (j₁ - 1) (by omega) b₁ (by rwa [Nat.sub_add_cancel hj₁_pos])
    have hsp₂ := hpar_spec (j₂ - 1) (by omega) b₂ (by rwa [Nat.sub_add_cancel hj₂_pos])
    have hN_eq : ({b₁, parVert b₁} : Finset B) = {b₂, parVert b₂} := by
      rw [← hsp₁.2, heq, hsp₂.2]
    by_contra hne
    have hb₁_in : b₁ ∈ ({b₂, parVert b₂} : Finset B) := hN_eq ▸ Finset.mem_insert_self b₁ _
    have hb₂_in : b₂ ∈ ({b₁, parVert b₁} : Finset B) := hN_eq.symm ▸ Finset.mem_insert_self b₂ _
    have h1 : b₁ = parVert b₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁_in
      exact hb₁_in.resolve_left hne
    have h2 : b₂ = parVert b₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb₂_in
      exact hb₂_in.resolve_left (Ne.symm hne)
    have hdep1 : j₁ = j₂ - 1 := by
      have h1' := hdepth_spec j₁ hj₁s b₁ hbj₁
      have h2' := hdepth_spec (j₂ - 1) (by omega) b₁ (h1 ▸ hsp₂.1)
      omega
    have hdep2 : j₂ = j₁ - 1 := by
      have h1' := hdepth_spec j₂ hj₂s b₂ hbj₂
      have h2' := hdepth_spec (j₁ - 1) (by omega) b₂ (h2 ▸ hsp₁.1)
      omega
    omega
  -- Step 4: Ancestor chains anc and X(S) construction
  let anc : ℕ → B → Finset B :=
    Nat.rec (fun b => {b}) (fun _ rec b => insert b (rec (parVert b)))
  have hanc_props : ∀ j ≤ s, ∀ b ∈ hsLayer adj j,
      b ∈ anc j b ∧ (anc j b).card ≤ j + 1 ∧ anc j b ⊆ hsReach adj j ∧
      ∀ w ∈ anc j b, w ∉ hsLayer adj 0 → parVert w ∈ anc j b := by
    intro j
    induction j with
    | zero =>
      intro _ b hb
      refine ⟨Finset.mem_singleton_self b, by simp [anc], ?_, ?_⟩
      · intro w hw; rw [Finset.mem_singleton.mp hw]; exact hb
      · intro w hw hw0; rw [Finset.mem_singleton.mp hw] at hw0; exact absurd hb hw0
    | succ j ih =>
      intro hjs b hb
      have hsp := hpar_spec j (by omega) b hb
      obtain ⟨hpv_mem, hcard_pv, hsub_pv, hcl_pv⟩ := ih (by omega) (parVert b) hsp.1
      refine ⟨Finset.mem_insert_self b _, ?_, ?_, ?_⟩
      · calc
          (anc (j + 1) b).card = (insert b (anc j (parVert b))).card := rfl
          _ ≤ (anc j (parVert b)).card + 1 := Finset.card_insert_le _ _
          _ ≤ j + 1 + 1 := Nat.add_le_add_right hcard_pv 1
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hsLayer_subset_reach adj (j + 1) hb
        · exact hsReach_mono adj (Nat.le_succ j) (hsub_pv hw')
      · intro w hw hw0
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_insert_of_mem hpv_mem
        · exact Finset.mem_insert_of_mem (hcl_pv w hw' hw0)
  -- Core X(S) lemma: for ancestor-closed S ⊆ hsReach adj s, |X(S)| = |S| and N(X(S)) ⊆ S!
  have hXS_props : ∀ S : Finset B, S ⊆ hsReach adj s →
      (∀ w ∈ S, w ∉ hsLayer adj 0 → parVert w ∈ S) →
      let XS := (S.filter (· ∈ hsLayer adj 0)).image leaf ∪ (S \ hsLayer adj 0).image parEdge
      XS.card = S.card ∧
      (∀ a ∈ XS, N a ⊆ S) ∧
      (∀ a ∈ XS, (N a).card = 1 ∨
        ∃ z ∈ S \ hsLayer adj 0, a = parEdge z) := by
    intro S hS_sub hS_cl XS
    have hdisj_parts : Disjoint ((S.filter (· ∈ hsLayer adj 0)).image leaf)
        ((S \ hsLayer adj 0).image parEdge) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨b₂, hb₂, hEq⟩ := Finset.mem_image.mp ha2
      have h1 : (N (leaf b₁)).card = 1 := by
        rw [hleaf_spec b₁ (Finset.mem_filter.mp hb₁).2, Finset.card_singleton]
      have hb₂r : b₂ ∈ hsReach adj s := hS_sub (Finset.mem_sdiff.mp hb₂).1
      obtain ⟨j₂, hj₂s, hbj₂⟩ := hdepth_ex b₂ hb₂r
      have hj₂_pos : 1 ≤ j₂ := by
        by_contra h0; have : j₂ = 0 := by omega
        subst this; exact (Finset.mem_sdiff.mp hb₂).2 hbj₂
      have hsp₂ := hpar_spec (j₂ - 1) (by omega) b₂ (by rwa [Nat.sub_add_cancel hj₂_pos])
      have hne₂ : b₂ ≠ parVert b₂ := fun h =>
        Finset.disjoint_left.mp (hsLayer_disjoint adj (by omega : j₂ ≠ j₂ - 1)) hbj₂ (h ▸ hsp₂.1)
      have h2 : (N (parEdge b₂)).card = 2 := by
        rw [hsp₂.2, Finset.card_pair hne₂]
      rw [hEq] at h2
      omega
    have hleaf_inj : Set.InjOn leaf (S.filter (· ∈ hsLayer adj 0) : Finset B) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      have h1 := hleaf_spec b₁ (Finset.mem_filter.mp hb₁).2
      have h2 := hleaf_spec b₂ (Finset.mem_filter.mp hb₂).2
      rw [hEq] at h1
      exact Finset.singleton_injective (h1.symm.trans h2)
    have hcard_XS : XS.card = S.card := by
      dsimp [XS]
      rw [Finset.card_union_of_disjoint hdisj_parts,
        Finset.card_image_of_injOn hleaf_inj,
        Finset.card_image_of_injOn (hpar_inj.mono fun b hb =>
          Finset.mem_sdiff.mpr ⟨hS_sub (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩)]
      have hpart : S = S.filter (· ∈ hsLayer adj 0) ∪ S \ hsLayer adj 0 := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases h : w ∈ hsLayer adj 0 <;> simp [h]
      have hpart_disj : Disjoint (S.filter (· ∈ hsLayer adj 0)) (S \ hsLayer adj 0) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (Finset.mem_sdiff.mp hw2).2 (Finset.mem_filter.mp hw1).2
      rw [← Finset.card_union_of_disjoint hpart_disj, ← hpart]
    have hN_sub : ∀ a ∈ XS, N a ⊆ S := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha1
        rw [hleaf_spec b (Finset.mem_filter.mp hb).2]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hb).1
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
        have hbS := (Finset.mem_sdiff.mp hb).1
        have hb0 := (Finset.mem_sdiff.mp hb).2
        obtain ⟨j, hjs, hbj⟩ := hdepth_ex b (hS_sub hbS)
        have hj_pos : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          subst this; exact hb0 hbj
        have hsp := hpar_spec (j - 1) (by omega) b (by rwa [Nat.sub_add_cancel hj_pos])
        rw [hsp.2]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hbS
        · exact hS_cl b hbS hb0
    have hcls : ∀ a ∈ XS, (N a).card = 1 ∨ ∃ z ∈ S \ hsLayer adj 0, a = parEdge z := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha1
        left
        rw [hleaf_spec b (Finset.mem_filter.mp hb).2, Finset.card_singleton]
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha2
        exact Or.inr ⟨z, hz, rfl⟩
    exact ⟨hcard_XS, hN_sub, hcls⟩
  -- Step 5: Assemble the 7 conclusions!
  refine ⟨leaf, parEdge, parVert, depth, hleaf_spec, hA1_leaf, hdepth_spec, ?_, hpar_inj, ?_, ?_⟩
  · -- Parent uniqueness for j < s
    intro j hjs b hb
    have hsp := hpar_spec j hjs b hb
    refine ⟨hsp.1, hsp.2, fun a ha2 hab ⟨x, hx_reach, hxb, hax⟩ => ?_⟩
    by_contra hne_par
    obtain ⟨jx, hjx_le, hx_lay⟩ := (by
      rw [hsReach_eq_biUnion_layers] at hx_reach
      obtain ⟨jx, hjx, hxj⟩ := Finset.mem_biUnion.mp hx_reach
      exact ⟨jx, Nat.lt_succ_iff.mp (Finset.mem_range.mp hjx), hxj⟩ :
      ∃ jx ≤ j, x ∈ hsLayer adj jx)
    let S : Finset B := anc j (parVert b) ∪ anc jx x
    have h1 := hanc_props j (by omega) (parVert b) hsp.1
    have h2 := hanc_props jx (by omega) x hx_lay
    have hS_sub_j : S ⊆ hsReach adj j := Finset.union_subset h1.2.2.1
      (Finset.Subset.trans h2.2.2.1 (hsReach_mono adj hjx_le))
    have hS_sub : S ⊆ hsReach adj s := Finset.Subset.trans hS_sub_j (hsReach_mono adj (by omega))
    have hS_cl : ∀ w ∈ S, w ∉ hsLayer adj 0 → parVert w ∈ S := fun w hw hw0 => by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact Finset.mem_union_left _ (h1.2.2.2 w hw1 hw0)
      · exact Finset.mem_union_right _ (h2.2.2.2 w hw2 hw0)
    have hS_card : S.card ≤ 2 * j + 2 := by
      calc
        S.card ≤ (anc j (parVert b)).card + (anc jx x).card := Finset.card_union_le _ _
        _ ≤ (j + 1) + (jx + 1) := Nat.add_le_add h1.2.1 h2.2.1
        _ ≤ 2 * j + 2 := by omega
    obtain ⟨hXS_card, hXS_N, _⟩ := hXS_props S hS_sub hS_cl
    let XS := (S.filter (· ∈ hsLayer adj 0)).image leaf ∪ (S \ hsLayer adj 0).image parEdge
    have hb_not_S : b ∉ S := fun hbS => (Finset.mem_sdiff.mp hb).2 (hS_sub_j hbS)
    have ha_not_XS : a ∉ XS := fun haXS =>
      hb_not_S (hXS_N a haXS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩))
    have hpe_not_XS : parEdge b ∉ XS := fun hpeXS =>
      hb_not_S (hXS_N (parEdge b) hpeXS (by rw [hsp.2]; exact Finset.mem_insert_self b _))
    let X' := insert a (insert (parEdge b) XS)
    have hX'_card : X'.card = S.card + 2 := by
      have ha_not_ins : a ∉ insert (parEdge b) XS := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne_par, ha_not_XS⟩
      rw [Finset.card_insert_of_notMem ha_not_ins,
        Finset.card_insert_of_notMem hpe_not_XS, hXS_card]
    have hNa_sub : N a ⊆ insert b S := by
      have hNa_eq : N a = {b, x} := by
        have hsub : ({b, x} : Finset B) ⊆ N a := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxb.symm, ha2])).symm
      rw [hNa_eq]
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw_eq | hw_eq
      · rw [hw_eq]; exact Finset.mem_insert_self b S
      · rw [hw_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2.1)
    have hN_X' : (Finset.univ.filter fun w : B => ∃ e ∈ X', adj e w) ⊆ insert b S := by
      intro w hw
      obtain ⟨e, he, hew⟩ := (Finset.mem_filter.mp hw).2
      have hw_in : w ∈ N e := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hew⟩
      simp only [X', Finset.mem_insert] at he
      rcases he with rfl | rfl | heXS
      · exact hNa_sub hw_in
      · rw [hsp.2] at hw_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with hw_eq | hw_eq
        · rw [hw_eq]; exact Finset.mem_insert_self b S
        · rw [hw_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1.1)
      · exact Finset.mem_insert_of_mem (hXS_N e heXS hw_in)
    have hHall_X' := hHall X' (by omega)
    have hle_N := Finset.card_le_card hN_X'
    have hins_le : (insert b S).card ≤ S.card + 1 := Finset.card_insert_le b S
    omega
  · -- No intra-layer edges when 2 * j + 3 ≤ p
    intro j hjs hj_bound a ha2 x hx y hy hxy ⟨hax, hay⟩
    change (N a).card = 2 at ha2
    let S : Finset B := anc j x ∪ anc j y
    have h1 := hanc_props j hjs x hx
    have h2 := hanc_props j hjs y hy
    have hS_sub : S ⊆ hsReach adj s :=
      Finset.Subset.trans (Finset.union_subset h1.2.2.1 h2.2.2.1) (hsReach_mono adj hjs)
    have hS_cl : ∀ w ∈ S, w ∉ hsLayer adj 0 → parVert w ∈ S := fun w hw hw0 => by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact Finset.mem_union_left _ (h1.2.2.2 w hw1 hw0)
      · exact Finset.mem_union_right _ (h2.2.2.2 w hw2 hw0)
    have hS_card : S.card ≤ 2 * j + 2 := by
      calc
        S.card ≤ (anc j x).card + (anc j y).card := Finset.card_union_le _ _
        _ ≤ (j + 1) + (j + 1) := Nat.add_le_add h1.2.1 h2.2.1
        _ = 2 * j + 2 := by omega
    obtain ⟨hXS_card, hXS_N, hXS_cls⟩ := hXS_props S hS_sub hS_cl
    let XS := (S.filter (· ∈ hsLayer adj 0)).image leaf ∪ (S \ hsLayer adj 0).image parEdge
    have hNa_eq : N a = {x, y} := by
      have hsub : ({x, y} : Finset B) ⊆ N a := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, ha2])).symm
    have ha_not_XS : a ∉ XS := by
      intro haXS
      rcases hXS_cls a haXS with h1' | ⟨z, hz, rfl⟩
      · omega
      · obtain ⟨jz, hjzs, hbz⟩ := hdepth_ex z (hS_sub (Finset.mem_sdiff.mp hz).1)
        have hjz_pos : 1 ≤ jz := by
          by_contra h0; have : jz = 0 := by omega
          subst this; exact (Finset.mem_sdiff.mp hz).2 hbz
        have hsp := hpar_spec (jz - 1) (by omega) z (by rwa [Nat.sub_add_cancel hjz_pos])
        have hEq : ({z, parVert z} : Finset B) = {x, y} := hsp.2.symm.trans hNa_eq
        have hz_in : z ∈ ({x, y} : Finset B) := hEq ▸ Finset.mem_insert_self z _
        have hpv_in : parVert z ∈ ({x, y} : Finset B) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hz_lay : z ∈ hsLayer adj j := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl <;> assumption
        have hpv_lay : parVert z ∈ hsLayer adj j := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpv_in
          rcases hpv_in with rfl | rfl <;> assumption
        have hdep_z := hdepth_spec jz hjzs z hbz
        have hdep_z' := hdepth_spec j hjs z hz_lay
        have hdep_pv := hdepth_spec (jz - 1) (by omega) (parVert z) hsp.1
        have hdep_pv' := hdepth_spec j hjs (parVert z) hpv_lay
        omega
    let X' := insert a XS
    have hX'_card : X'.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem ha_not_XS, hXS_card]
    have hN_X' : (Finset.univ.filter fun w : B => ∃ e ∈ X', adj e w) ⊆ S := by
      intro w hw
      obtain ⟨e, he, hew⟩ := (Finset.mem_filter.mp hw).2
      have hw_in : w ∈ N e := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hew⟩
      rcases Finset.mem_insert.mp he with rfl | heXS
      · rw [hNa_eq] at hw_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl
        · exact Finset.mem_union_left _ h1.1
        · exact Finset.mem_union_right _ h2.1
      · exact hXS_N e heXS hw_in
    have hHall_X' := hHall X' (by omega)
    have hle_N := Finset.card_le_card hN_X'
    omega
  · -- Forest-Hall lower bound for A≥₃
    intro a ha3 hNa_sub
    change 3 ≤ (N a).card at ha3
    change p ≤ ∑ b ∈ N a, (depth b + 1)
    let S : Finset B := (N a).biUnion fun b => anc (depth b) b
    have hS_sub : S ⊆ hsReach adj s := by
      intro w hw
      obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨jb, hjbs, hbj⟩ := hdepth_ex b (hNa_sub hb)
      have hdep := hdepth_spec jb hjbs b hbj
      rw [hdep] at hwb
      exact hsReach_mono adj hjbs ((hanc_props jb hjbs b hbj).2.2.1 hwb)
    have hS_cl : ∀ w ∈ S, w ∉ hsLayer adj 0 → parVert w ∈ S := by
      intro w hw hw0
      obtain ⟨b, hb, hwb⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨jb, hjbs, hbj⟩ := hdepth_ex b (hNa_sub hb)
      have hdep := hdepth_spec jb hjbs b hbj
      rw [hdep] at hwb
      refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
      rw [hdep]
      exact (hanc_props jb hjbs b hbj).2.2.2 w hwb hw0
    have hS_card : S.card ≤ ∑ b ∈ N a, (depth b + 1) := by
      calc
        S.card ≤ ∑ b ∈ N a, (anc (depth b) b).card := Finset.card_biUnion_le
        _ ≤ ∑ b ∈ N a, (depth b + 1) := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨jb, hjbs, hbj⟩ := hdepth_ex b (hNa_sub hb)
          have hdep := hdepth_spec jb hjbs b hbj
          rw [hdep]
          exact (hanc_props jb hjbs b hbj).2.1
    obtain ⟨hXS_card, hXS_N, hXS_cls⟩ := hXS_props S hS_sub hS_cl
    let XS := (S.filter (· ∈ hsLayer adj 0)).image leaf ∪ (S \ hsLayer adj 0).image parEdge
    have ha_not_XS : a ∉ XS := by
      intro haXS
      rcases hXS_cls a haXS with h1 | ⟨z, hz, rfl⟩
      · omega
      · obtain ⟨jz, hjzs, hbz⟩ := hdepth_ex z (hS_sub (Finset.mem_sdiff.mp hz).1)
        have hjz_pos : 1 ≤ jz := by
          by_contra h0; have : jz = 0 := by omega
          subst this; exact (Finset.mem_sdiff.mp hz).2 hbz
        have hsp := hpar_spec (jz - 1) (by omega) z (by rwa [Nat.sub_add_cancel hjz_pos])
        have hle2 : (N (parEdge z)).card ≤ 2 := by
          rw [hsp.2]; exact Finset.card_le_two
        omega
    let X' := insert a XS
    have hX'_card : X'.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem ha_not_XS, hXS_card]
    have hN_X' : (Finset.univ.filter fun w : B => ∃ e ∈ X', adj e w) ⊆ S := by
      intro w hw
      obtain ⟨e, he, hew⟩ := (Finset.mem_filter.mp hw).2
      have hw_in : w ∈ N e := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hew⟩
      rcases Finset.mem_insert.mp he with rfl | heXS
      · obtain ⟨jw, hjws, hbw⟩ := hdepth_ex w (hNa_sub hw_in)
        have hdep := hdepth_spec jw hjws w hbw
        refine Finset.mem_biUnion.mpr ⟨w, hw_in, ?_⟩
        rw [hdep]
        exact (hanc_props jw hjws w hbw).1
      · exact hXS_N e heXS hw_in
    have hlt_p : p < X'.card := by
      by_contra hle_p
      push Not at hle_p
      have hHall_X' := hHall X' hle_p
      have hle_N := Finset.card_le_card hN_X'
      omega
    omega

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hurkens_schrijver_forest_hall_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurkens_schrijver_forest_hall_lemma

open Classical in
/-- **Theorem D1 (`hurkens_schrijver_bipartite_bound`)**: Elementary BFS distance-layer dual-weight
proof of Hurkens–Schrijver (1989) for ALL `r ≥ 3` and ALL `p ≥ 1`: any bipartite conflict graph
`(A, B)` with `deg_B(b) ≤ r` and the `p`-Hall condition satisfies `|A| ≤ ρ(r, p) · |B|`. -/
theorem hurkens_schrijver_bipartite_bound {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) (r p : ℕ) (hr : 3 ≤ r) (hp : 1 ≤ p)
    (hdegB : ∀ b : B, (Finset.univ.filter fun a => adj a b).card ≤ r)
    (hHall : ∀ X : Finset A, X.card ≤ p →
      X.card ≤ (Finset.univ.filter fun b : B => ∃ a ∈ X, adj a b).card) :
    (Fintype.card A : ℝ) ≤ hurkensSchrijverRho r p * (Fintype.card B : ℝ) := by
  let N : A → Finset B := fun a => Finset.univ.filter fun b => adj a b
  have hNa_pos : ∀ a : A, 1 ≤ (N a).card := by
    intro a
    have h1 := hHall {a} (by simpa using hp)
    rw [Finset.card_singleton] at h1
    convert h1 using 2
    ext b
    simp [N]
  by_cases hp1 : p = 1
  · subst hp1
    have hrho1 : hurkensSchrijverRho r 1 = (r : ℝ) := by
      simp only [hurkensSchrijverRho, Nat.one_mod, ↓reduceIte]
      have hr2_ne : (r : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hden : 2 * (((r : ℝ) - 1) ^ ((1 + 1) / 2)) - (r : ℝ) = (r : ℝ) - 2 := by
        norm_num; ring
      have hnum : (r : ℝ) * (((r : ℝ) - 1) ^ ((1 + 1) / 2)) - (r : ℝ) =
          (r : ℝ) * ((r : ℝ) - 2) := by
        norm_num; ring
      rw [hden, hnum, mul_div_cancel_right₀ _ hr2_ne]
    rw [hrho1]
    have hnat : Fintype.card A ≤ r * Fintype.card B := by
      calc
        Fintype.card A = ∑ _a : A, 1 := by simp
        _ ≤ ∑ a : A, (N a).card := Finset.sum_le_sum fun a _ => hNa_pos a
        _ = ∑ b : B, (Finset.univ.filter fun a => adj a b).card := by
          simp only [N, Finset.card_filter]
          exact Finset.sum_comm
        _ ≤ ∑ _b : B, r := Finset.sum_le_sum fun b _ => hdegB b
        _ = r * Fintype.card B := by simp [mul_comm]
    exact_mod_cast hnat
  · have hp2 : 2 ≤ p := by omega
    let s : ℕ := if p % 2 = 0 then p / 2 - 1 else (p + 1) / 2 - 2
    have hs_bound : 2 * s + 2 ≤ p := by
      dsimp [s]; split_ifs <;> omega
    obtain ⟨c, cW, hc_nn, hcW_nn, hc_mono, hbal0, hbal_step, hbalW, hFH_dom,
        ⟨hcW_half, hhyb⟩, ⟨hbd_even, hbd_odd⟩⟩ := hs_weights_properties r p hr hp2
    by_cases hA : Nonempty A
    swap
    · have hcard0 : Fintype.card A = 0 :=
        Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hA)
      have hrho_nn : 0 ≤ hurkensSchrijverRho r p :=
        le_trans (mul_nonneg (Nat.cast_nonneg r) hcW_nn) hbalW
      rw [hcard0, Nat.cast_zero]
      exact mul_nonneg hrho_nn (Nat.cast_nonneg _)
    obtain ⟨leaf, parEdge, parVert, depth, hleaf_spec, hA1_leaf, hdepth_spec,
        hpar_spec, hpar_inj, hno_intra, hFH_bound⟩ :=
      hurkens_schrijver_forest_hall_lemma adj p s hA hp2 hs_bound hHall
    have hleaf_N : ∀ b ∈ hsLayer adj 0, N (leaf b) = {b} := hleaf_spec
    have hpar_N : ∀ j < s, ∀ b ∈ hsLayer adj (j + 1), N (parEdge b) = {b, parVert b} :=
      fun j hjs b hb => (hpar_spec j hjs b hb).2.1
    let A₁ : Finset A := Finset.univ.filter fun a => (N a).card = 1
    let A₂ : Finset A := Finset.univ.filter fun a => (N a).card = 2
    let T : Finset A := (hsReach adj s \ hsLayer adj 0).image parEdge
    let R : Finset A := Finset.univ \ (A₁ ∪ T)
    let W : Finset B := Finset.univ \ hsReach adj s
    have hT_sub_A2 : T ⊆ A₂ := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hbr := (Finset.mem_sdiff.mp hb).1
      have hb0 := (Finset.mem_sdiff.mp hb).2
      rw [hsReach_eq_biUnion_layers] at hbr
      obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hbr
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj_pos : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        subst this; exact hb0 hbj
      have hsp := hpar_spec (j - 1) (by omega) b (by rwa [Nat.sub_add_cancel hj_pos])
      have hne : b ≠ parVert b := fun h =>
        Finset.disjoint_left.mp (hsLayer_disjoint adj (by omega : j ≠ j - 1)) hbj (h ▸ hsp.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpar_N (j - 1) (by omega) b (by rwa [Nat.sub_add_cancel hj_pos]), Finset.card_pair hne]
    have hA1_T_disj : Disjoint A₁ T := by
      rw [Finset.disjoint_left]
      intro a ha1 haT
      have h1 := (Finset.mem_filter.mp ha1).2
      have h2 := (Finset.mem_filter.mp (hT_sub_A2 haT)).2
      omega
    have hA1_card : A₁.card = (hsLayer adj 0).card := by
      have hbij : A₁ = (hsLayer adj 0).image leaf := by
        ext a
        simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ha1
          obtain ⟨b, hb0, rfl⟩ := hA1_leaf a ha1
          exact ⟨b, hb0, rfl⟩
        · rintro ⟨b, hb0, rfl⟩
          rw [hleaf_N b hb0, Finset.card_singleton]
      have hleaf_inj : Set.InjOn leaf (hsLayer adj 0 : Finset B) := by
        intro b₁ hb₁ b₂ hb₂ hEq
        have h1 := hleaf_N b₁ hb₁
        have h2 := hleaf_N b₂ hb₂
        rw [hEq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
      rw [hbij, Finset.card_image_of_injOn hleaf_inj]
    have hT_card : T.card = (hsReach adj s \ hsLayer adj 0).card :=
      Finset.card_image_of_injOn hpar_inj
    have hA1_add_T : A₁.card + T.card = (hsReach adj s).card := by
      rw [hA1_card, hT_card, add_comm]
      exact Finset.card_sdiff_add_card_eq_card (hsLayer_subset_reach adj 0 |> fun h =>
        Finset.Subset.trans h (hsReach_mono adj (Nat.zero_le s)))
    have hcard_A : Fintype.card A = (hsReach adj s).card + R.card := by
      have hsub : A₁ ∪ T ⊆ Finset.univ := Finset.subset_univ _
      have h1 : R.card + (A₁ ∪ T).card = (Finset.univ : Finset A).card :=
        Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_union_of_disjoint hA1_T_disj, hA1_add_T, Finset.card_univ, add_comm] at h1
      exact h1.symm
    let wt : B → ℝ := fun b => if b ∈ hsReach adj s then c (depth b) else cW
    have hwt_nn : ∀ b : B, 0 ≤ wt b := fun b => by
      dsimp [wt]
      split_ifs with hbr
      · rw [hsReach_eq_biUnion_layers] at hbr
        obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hbr
        have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hdepth_spec j hjs b hbj]
        exact hc_nn j hjs
      · exact hcW_nn
    have hwt_layer : ∀ j ≤ s, ∀ b ∈ hsLayer adj j, wt b = c j := by
      intro j hjs b hb
      have hbr : b ∈ hsReach adj s := hsReach_mono adj hjs (hsLayer_subset_reach adj j hb)
      have hif : wt b = c (depth b) := ite_eq_left_iff.mpr fun h => absurd hbr h
      rw [hif, hdepth_spec j hjs b hb]
    have hwt_W : ∀ b ∈ W, wt b = cW := fun b hb => by
      simp only [wt, ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_sdiff.mp hb).2]
    -- Every a ∈ R satisfies 1 ≤ ∑ b ∈ N a, wt b!
    have hR_ge1 : ∀ a ∈ R, (1 : ℝ) ≤ ∑ b ∈ N a, wt b := by
      intro a haR
      have ha_not_A1 : a ∉ A₁ := fun h =>
        (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_left _ h)
      have ha_not_T : a ∉ T := fun h =>
        (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right _ h)
      have hNa_ge2 : 2 ≤ (N a).card := by
        have h1 := hNa_pos a
        have hne1 : (N a).card ≠ 1 := fun h =>
          ha_not_A1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        omega
      by_cases ha2 : (N a).card = 2
      · obtain ⟨x, y, hxy, hNa_eq⟩ := Finset.card_eq_two.mp ha2
        have hax : adj a x := (Finset.mem_filter.mp (hNa_eq ▸ Finset.mem_insert_self x {y})).2
        have hay : adj a y := (Finset.mem_filter.mp
          (hNa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
        have hno_strict_lt : ∀ u v : B, adj a u → adj a v → u ≠ v →
            ∀ j < s, u ∉ hsLayer adj j := by
          intro u v hau hav huv j hjs hu_lay
          have hv_reach : v ∈ hsReach adj (j + 1) :=
            hsReach_adj_A2_step adj (hsLayer_subset_reach adj j hu_lay) ha2 hau hav
          rw [hsReach_eq_biUnion_layers] at hv_reach
          obtain ⟨jv, hjv, hv_lay⟩ := Finset.mem_biUnion.mp hv_reach
          have hjv_le : jv ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjv)
          by_cases hEq_succ : jv = j + 1
          · subst hEq_succ
            have hpar_eq : a = parEdge v :=
              (hpar_spec j hjs v hv_lay).2.2 a ha2 hav
                ⟨u, hsLayer_subset_reach adj j hu_lay, huv, hau⟩
            have hv_mem : v ∈ hsReach adj s \ hsLayer adj 0 :=
              Finset.mem_sdiff.mpr
                ⟨hsReach_mono adj (by omega) (hsLayer_subset_reach adj (j + 1) hv_lay),
                fun h0 => Finset.disjoint_left.mp
                  (hsLayer_disjoint adj (Nat.succ_ne_zero j)) hv_lay h0⟩
            exact ha_not_T (Finset.mem_image.mpr ⟨v, hv_mem, hpar_eq.symm⟩)
          · by_cases hEq_same : jv = j
            · rw [hEq_same] at hv_lay
              have hbound : 2 * j + 3 ≤ p := by omega
              exact hno_intra j (by omega) hbound a ha2 u hu_lay v hv_lay huv ⟨hau, hav⟩
            · have hjv_lt : jv < j := by omega
              have hu_reach : u ∈ hsReach adj (jv + 1) :=
                hsReach_adj_A2_step adj (hsLayer_subset_reach adj jv hv_lay) ha2 hav hau
              by_cases hEq_pred : j = jv + 1
              · subst hEq_pred
                have hpar_eq : a = parEdge u :=
                  (hpar_spec jv (by omega) u hu_lay).2.2 a ha2 hau
                    ⟨v, hsLayer_subset_reach adj jv hv_lay, huv.symm, hav⟩
                have hu_mem : u ∈ hsReach adj s \ hsLayer adj 0 :=
                  Finset.mem_sdiff.mpr ⟨hsReach_mono adj (by omega)
                    (hsLayer_subset_reach adj (jv + 1) hu_lay),
                    fun h0 => Finset.disjoint_left.mp (hsLayer_disjoint adj (Nat.succ_ne_zero jv))
                      hu_lay h0⟩
                exact ha_not_T (Finset.mem_image.mpr ⟨u, hu_mem, hpar_eq.symm⟩)
              · have hle_prev : jv + 1 ≤ j - 1 := by omega
                have hj_pos : 1 ≤ j := by omega
                have hu_in_prev : u ∈ hsReach adj (j - 1) := hsReach_mono adj hle_prev hu_reach
                have hu_sdiff : u ∈ hsLayer adj ((j - 1) + 1) := by rwa [Nat.sub_add_cancel hj_pos]
                exact (Finset.mem_sdiff.mp hu_sdiff).2 hu_in_prev
        have hx_top : x ∈ hsLayer adj s ∨ x ∈ W := by
          by_cases hxr : x ∈ hsReach adj s
          · left
            rw [hsReach_eq_biUnion_layers] at hxr
            obtain ⟨jx, hjx, hx_lay⟩ := Finset.mem_biUnion.mp hxr
            have hjx_le : jx ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjx)
            by_cases hEq : jx = s
            · rwa [← hEq]
            · exact absurd hx_lay (hno_strict_lt x y hax hay hxy jx (by omega))
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxr⟩)
        have hy_top : y ∈ hsLayer adj s ∨ y ∈ W := by
          by_cases hyr : y ∈ hsReach adj s
          · left
            rw [hsReach_eq_biUnion_layers] at hyr
            obtain ⟨jy, hjy, hy_lay⟩ := Finset.mem_biUnion.mp hyr
            have hjy_le : jy ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjy)
            by_cases hEq : jy = s
            · rwa [← hEq]
            · exact absurd hy_lay (hno_strict_lt y x hay hax hxy.symm jy (by omega))
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyr⟩)
        rw [hNa_eq, Finset.sum_pair hxy]
        by_cases hpar : p % 2 = 0
        · obtain ⟨hcs, hcW_eq⟩ := hbd_even hpar
          rcases hx_top with hxS | hxW <;> rcases hy_top with hyS | hyW
          · rw [hwt_layer s le_rfl x hxS, hwt_layer s le_rfl y hyS, hcs]; norm_num
          · rw [hwt_layer s le_rfl x hxS, hwt_W y hyW, hcs, hcW_eq]; norm_num
          · rw [hwt_W x hxW, hwt_layer s le_rfl y hyS, hcs, hcW_eq]; norm_num
          · rw [hwt_W x hxW, hwt_W y hyW, hcW_eq]; norm_num
        · have hodd : p % 2 = 1 := by omega
          obtain ⟨hcs_add, h2cW⟩ := hbd_odd hodd
          rcases hx_top with hxS | hxW <;> rcases hy_top with hyS | hyW
          · exfalso
            have hbound : 2 * s + 3 ≤ p := by
              dsimp [s]; simp only [hpar, ↓reduceIte]; omega
            exact hno_intra s le_rfl hbound a ha2 x hxS y hyS hxy ⟨hax, hay⟩
          · rw [hwt_layer s le_rfl x hxS, hwt_W y hyW, hcs_add]
          · rw [hwt_W x hxW, hwt_layer s le_rfl y hyS]; linarith
          · rw [hwt_W x hxW, hwt_W y hyW]; linarith
      · have ha3 : 3 ≤ (N a).card := by omega
        let NW := N a ∩ W
        let NU := N a ∩ hsReach adj s
        have hpart : N a = NU ∪ NW := by
          ext b; simp only [NU, NW, W, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          by_cases h : b ∈ hsReach adj s <;> simp [h]
        have hpart_disj : Disjoint NU NW := by
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb2).2).2 (Finset.mem_inter.mp hb1).2
        by_cases hNW0 : NW.card = 0
        · have hNa_sub : N a ⊆ hsReach adj s := by
            intro b hb
            by_contra hnot
            have hbNW : b ∈ NW := Finset.mem_inter.mpr
              ⟨hb, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩⟩
            rw [Finset.card_eq_zero.mp hNW0] at hbNW
            exact Finset.notMem_empty b hbNW
          have hFH := hFH_bound a ha3 hNa_sub
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hsum_le : ∑ b ∈ N a, ((depth b + 1 : ℕ) : ℝ) / (p : ℝ) ≤ ∑ b ∈ N a, wt b := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbr := hNa_sub hb
            rw [hsReach_eq_biUnion_layers] at hbr
            obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hbr
            have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [hwt_layer j hjs b hbj, hdepth_spec j hjs b hbj]
            exact hFH_dom j hjs
          have h1 : (1 : ℝ) ≤ ∑ b ∈ N a, ((depth b + 1 : ℕ) : ℝ) / (p : ℝ) := by
            rw [← Finset.sum_div, one_le_div hp_pos]
            have hcast : (p : ℝ) ≤ ((∑ b ∈ N a, (depth b + 1) : ℕ) : ℝ) := by exact_mod_cast hFH
            simpa [Nat.cast_sum] using hcast
          linarith
        · by_cases hNW2 : 2 ≤ NW.card
          · calc
              (1 : ℝ) ≤ (NW.card : ℝ) * cW := by
                have h2 : (2 : ℝ) ≤ (NW.card : ℝ) := by exact_mod_cast hNW2
                exact le_trans (by linarith only [hcW_half] : (1 : ℝ) ≤ 2 * cW)
                  (mul_le_mul_of_nonneg_right h2 hcW_nn)
              _ = ∑ b ∈ NW, wt b := by
                rw [Finset.sum_congr rfl fun b hb => hwt_W b (Finset.mem_inter.mp hb).2,
                  Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ b ∈ N a, wt b :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun b _ _ => hwt_nn b
          · have hNW1 : NW.card = 1 := by omega
            have hNU_ge2 : 2 ≤ NU.card := by
              have hcard_split : (N a).card = NU.card + NW.card := by
                rw [hpart, Finset.card_union_of_disjoint hpart_disj]
              omega
            have hsum_split : ∑ b ∈ N a, wt b = (∑ b ∈ NU, wt b) + ∑ b ∈ NW, wt b := by
              rw [hpart, Finset.sum_union hpart_disj]
            have hNU_ge : 2 * c 0 ≤ ∑ b ∈ NU, wt b := by
              calc
                2 * c 0 ≤ (NU.card : ℝ) * c 0 := by
                  have h2 : (2 : ℝ) ≤ (NU.card : ℝ) := by exact_mod_cast hNU_ge2
                  have hc0_nn : 0 ≤ c 0 := hc_nn 0 (Nat.zero_le s)
                  exact mul_le_mul_of_nonneg_right h2 hc0_nn
                _ = ∑ _b ∈ NU, c 0 := by simp
                _ ≤ ∑ b ∈ NU, wt b := by
                  refine Finset.sum_le_sum fun b hb => ?_
                  have hbr := (Finset.mem_inter.mp hb).2
                  rw [hsReach_eq_biUnion_layers] at hbr
                  obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hbr
                  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  rw [hwt_layer j hjs b hbj]
                  exact hc_mono j hjs
            have hNW_eq : ∑ b ∈ NW, wt b = cW := by
              rw [Finset.sum_congr rfl fun b hb => hwt_W b (Finset.mem_inter.mp hb).2,
                Finset.sum_const, nsmul_eq_mul, hNW1, Nat.cast_one, one_mul]
            linarith
    -- Step 6: Weighted degree summing over layers U_0..U_s and W!
    have hR_sum_le : (R.card : ℝ) ≤ ∑ b : B, wt b * ((R.filter fun a => adj a b).card : ℝ) := by
      calc
        (R.card : ℝ) = ∑ _a ∈ R, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ R, ∑ b ∈ N a, wt b := Finset.sum_le_sum hR_ge1
        _ = ∑ a ∈ R, ∑ b : B, if adj a b then wt b else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [N, Finset.sum_filter]
        _ = ∑ b : B, ∑ a ∈ R, if adj a b then wt b else 0 := Finset.sum_comm
        _ = ∑ b : B, wt b * ((R.filter fun a => adj a b).card : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Layer-by-layer degree bounds:
    have hlayer_deg_lt : ∀ j < s,
        ∑ b ∈ hsLayer adj j, ((R.filter fun a => adj a b).card : ℝ) ≤
          ((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ) - ((hsLayer adj (j + 1)).card : ℝ) := by
      intro j hjs
      have hper_b : ∀ b ∈ hsLayer adj j,
          (R.filter fun a => adj a b).card +
            ((hsLayer adj (j + 1)).filter fun y => parVert y = b).card + 1 ≤ r := by
        intro b hb
        let D_down : Finset A :=
          ((hsLayer adj (j + 1)).filter fun y => parVert y = b).image parEdge
        let inc_b : Finset A := Finset.univ.filter fun a => adj a b
        have hD_sub_T : D_down ⊆ T := by
          intro a ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          have hy_lay := (Finset.mem_filter.mp hy).1
          have hy_mem : y ∈ hsReach adj s \ hsLayer adj 0 :=
            Finset.mem_sdiff.mpr
              ⟨hsReach_mono adj (by omega) (hsLayer_subset_reach adj (j + 1) hy_lay),
              fun h0 => Finset.disjoint_left.mp
                (hsLayer_disjoint adj (Nat.succ_ne_zero j)) hy_lay h0⟩
          exact Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩
        have hD_card : D_down.card =
            ((hsLayer adj (j + 1)).filter fun y => parVert y = b).card := by
          refine Finset.card_image_of_injOn (hpar_inj.mono fun y hy => ?_)
          have hy_lay := (Finset.mem_filter.mp hy).1
          exact Finset.mem_sdiff.mpr ⟨hsReach_mono adj (by omega)
            (hsLayer_subset_reach adj (j + 1) hy_lay),
            fun h0 => Finset.disjoint_left.mp (hsLayer_disjoint adj (Nat.succ_ne_zero j)) hy_lay h0⟩
        have hD_sub_inc : D_down ⊆ inc_b := by
          intro a ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          have hy_lay := (Finset.mem_filter.mp hy).1
          have hpv_eq := (Finset.mem_filter.mp hy).2
          have hb_in : b ∈ N (parEdge y) := by
            rw [hpar_N j hjs y hy_lay, ← hpv_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb_in).2⟩
        let a_up : A := if j = 0 then leaf b else parEdge b
        have ha_up_inc : a_up ∈ inc_b := by
          dsimp [a_up]
          split_ifs with hj0
          · subst hj0
            have hb_in : b ∈ N (leaf b) := by
              rw [hleaf_N b hb]; exact Finset.mem_singleton_self b
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb_in).2⟩
          · have hb_in : b ∈ N (parEdge b) := by
              rw [hpar_N (j - 1) (by omega) b (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])]
              exact Finset.mem_insert_self b _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb_in).2⟩
        have ha_up_not_R : a_up ∉ R := by
          dsimp [a_up]
          split_ifs with hj0
          · subst hj0
            intro hR
            have hA1 : leaf b ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hleaf_N b hb, Finset.card_singleton]⟩
            exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ hA1)
          · intro hR
            have hb_mem : b ∈ hsReach adj s \ hsLayer adj 0 :=
              Finset.mem_sdiff.mpr ⟨hsReach_mono adj (by omega) (hsLayer_subset_reach adj j hb),
                fun h0 => Finset.disjoint_left.mp (hsLayer_disjoint adj hj0) hb h0⟩
            have hT : parEdge b ∈ T := Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
            exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ hT)
        have ha_up_not_D : a_up ∉ D_down := by
          dsimp [a_up]
          split_ifs with hj0
          · subst hj0
            intro hD
            have hA1 : leaf b ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hleaf_N b hb, Finset.card_singleton]⟩
            exact Finset.disjoint_left.mp hA1_T_disj hA1 (hD_sub_T hD)
          · intro hD
            obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hD
            have hy_lay := (Finset.mem_filter.mp hy).1
            have hb_mem : b ∈ hsReach adj s \ hsLayer adj 0 :=
              Finset.mem_sdiff.mpr ⟨hsReach_mono adj (by omega) (hsLayer_subset_reach adj j hb),
                fun h0 => Finset.disjoint_left.mp (hsLayer_disjoint adj hj0) hb h0⟩
            have hy_mem : y ∈ hsReach adj s \ hsLayer adj 0 :=
              Finset.mem_sdiff.mpr ⟨hsReach_mono adj (by omega)
                (hsLayer_subset_reach adj (j + 1) hy_lay),
                fun h0 => Finset.disjoint_left.mp
                  (hsLayer_disjoint adj (Nat.succ_ne_zero j)) hy_lay h0⟩
            have hby : y = b := hpar_inj hy_mem hb_mem hEq
            exact Finset.disjoint_left.mp (hsLayer_disjoint adj (Nat.succ_ne_self j))
              hy_lay (hby ▸ hb)
        have hR_D_disj : Disjoint (R.filter fun a => adj a b) D_down := by
          rw [Finset.disjoint_left]
          intro a haR haD
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haR).1).2
            (Finset.mem_union_right _ (hD_sub_T haD))
        have hsub_all : insert a_up ((R.filter fun a => adj a b) ∪ D_down) ⊆ inc_b := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ha_up_inc
          · rcases Finset.mem_union.mp ha' with haR | haD
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp haR).2⟩
            · exact hD_sub_inc haD
        have ha_up_not_union : a_up ∉ (R.filter fun a => adj a b) ∪ D_down := by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun h => ha_up_not_R (Finset.mem_filter.mp h).1, ha_up_not_D⟩
        have hle := Finset.card_le_card hsub_all
        rw [Finset.card_insert_of_notMem ha_up_not_union,
          Finset.card_union_of_disjoint hR_D_disj, hD_card] at hle
        exact le_trans hle (hdegB b)
      have hsum_down :
          ∑ b ∈ hsLayer adj j, ((hsLayer adj (j + 1)).filter fun y => parVert y = b).card =
            (hsLayer adj (j + 1)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hy, _⟩; exact hy
          · intro hy; exact ⟨parVert y, (hpar_spec j hjs y hy).1, hy, rfl⟩
        · intro b₁ _ b₂ _ hne
          change Disjoint ((hsLayer adj (j + 1)).filter fun y => parVert y = b₁)
            ((hsLayer adj (j + 1)).filter fun y => parVert y = b₂)
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
      have hnat_sum :
          (∑ b ∈ hsLayer adj j, (R.filter fun a => adj a b).card) +
            (hsLayer adj (j + 1)).card + (hsLayer adj j).card ≤
              r * (hsLayer adj j).card := by
        calc
          (∑ b ∈ hsLayer adj j, (R.filter fun a => adj a b).card) +
              (hsLayer adj (j + 1)).card + (hsLayer adj j).card
              = ∑ b ∈ hsLayer adj j, ((R.filter fun a => adj a b).card +
                  ((hsLayer adj (j + 1)).filter fun y => parVert y = b).card + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_down]
                simp
          _ ≤ ∑ _b ∈ hsLayer adj j, r := Finset.sum_le_sum hper_b
          _ = r * (hsLayer adj j).card := by simp [mul_comm]
      have hreal : ((∑ b ∈ hsLayer adj j, (R.filter fun a => adj a b).card : ℕ) : ℝ) +
          ((hsLayer adj (j + 1)).card : ℝ) + ((hsLayer adj j).card : ℝ) ≤
            (r : ℝ) * ((hsLayer adj j).card : ℝ) := by
        exact_mod_cast hnat_sum
      rw [Nat.cast_sum] at hreal
      linarith
    have hlayer_deg_top :
        ∑ b ∈ hsLayer adj s, ((R.filter fun a => adj a b).card : ℝ) ≤
          ((r : ℝ) - 1) * ((hsLayer adj s).card : ℝ) := by
      have hper_b : ∀ b ∈ hsLayer adj s, (R.filter fun a => adj a b).card + 1 ≤ r := by
        intro b hb
        let a_up : A := if s = 0 then leaf b else parEdge b
        have ha_up_inc : adj a_up b := by
          dsimp [a_up]
          split_ifs with hs0
          · have hb0 : b ∈ hsLayer adj 0 := by rwa [← hs0]
            have hb_in : b ∈ N (leaf b) := by
              rw [hleaf_N b hb0]; exact Finset.mem_singleton_self b
            exact (Finset.mem_filter.mp hb_in).2
          · have hb_in : b ∈ N (parEdge b) := by
              rw [hpar_N (s - 1) (by omega) b (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)])]
              exact Finset.mem_insert_self b _
            exact (Finset.mem_filter.mp hb_in).2
        have ha_up_not_R : a_up ∉ R := by
          dsimp [a_up]
          split_ifs with hs0
          · have hb0 : b ∈ hsLayer adj 0 := by rwa [← hs0]
            intro hR
            have hA1 : leaf b ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hleaf_N b hb0, Finset.card_singleton]⟩
            exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ hA1)
          · intro hR
            have hb_mem : b ∈ hsReach adj s \ hsLayer adj 0 :=
              Finset.mem_sdiff.mpr ⟨hsLayer_subset_reach adj s hb,
                fun h0 => Finset.disjoint_left.mp (hsLayer_disjoint adj hs0) hb h0⟩
            have hT : parEdge b ∈ T := Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
            exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ hT)
        have hsub : insert a_up (R.filter fun a => adj a b) ⊆
            Finset.univ.filter fun a => adj a b := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_up_inc⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha').2⟩
        have hnot : a_up ∉ R.filter fun a => adj a b := fun h =>
          ha_up_not_R (Finset.mem_filter.mp h).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hle
        exact le_trans hle (hdegB b)
      have hnat_sum :
          (∑ b ∈ hsLayer adj s, (R.filter fun a => adj a b).card) + (hsLayer adj s).card ≤
            r * (hsLayer adj s).card := by
        calc
          (∑ b ∈ hsLayer adj s, (R.filter fun a => adj a b).card) + (hsLayer adj s).card
              = ∑ b ∈ hsLayer adj s, ((R.filter fun a => adj a b).card + 1) := by
                rw [Finset.sum_add_distrib]; simp
          _ ≤ ∑ _b ∈ hsLayer adj s, r := Finset.sum_le_sum hper_b
          _ = r * (hsLayer adj s).card := by simp [mul_comm]
      have hreal : ((∑ b ∈ hsLayer adj s, (R.filter fun a => adj a b).card : ℕ) : ℝ) +
          ((hsLayer adj s).card : ℝ) ≤ (r : ℝ) * ((hsLayer adj s).card : ℝ) := by
        exact_mod_cast hnat_sum
      rw [Nat.cast_sum] at hreal
      linarith
    have hW_deg : ∑ b ∈ W, ((R.filter fun a => adj a b).card : ℝ) ≤ (r : ℝ) * (W.card : ℝ) := by
      have hnat : ∑ b ∈ W, (R.filter fun a => adj a b).card ≤ r * W.card := by
        calc
          ∑ b ∈ W, (R.filter fun a => adj a b).card
              ≤ ∑ b ∈ W, (Finset.univ.filter fun a => adj a b).card :=
                Finset.sum_le_sum fun b _ =>
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ R))
          _ ≤ ∑ _b ∈ W, r := Finset.sum_le_sum fun b _ => hdegB b
          _ = r * W.card := by simp [mul_comm]
      have hreal :
          ((∑ b ∈ W, (R.filter fun a => adj a b).card : ℕ) : ℝ) ≤ (r : ℝ) * (W.card : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sum] at hreal
    -- Split ∑ b : B into layers 0..s and W, telescope, and conclude!
    have hB_part : (Finset.univ : Finset B) = hsReach adj s ∪ W := by
      ext b; simp only [W, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      exact Classical.em _
    have hB_disj : Disjoint (hsReach adj s) W := Finset.disjoint_sdiff
    have hlayers_disj : (Finset.range (s + 1) : Set ℕ).PairwiseDisjoint (hsLayer adj) :=
      fun _ _ _ _ h => hsLayer_disjoint adj h
    have hreach_card : ((hsReach adj s).card : ℝ) =
        ∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ) := by
      rw [hsReach_eq_biUnion_layers, Finset.card_biUnion hlayers_disj, Nat.cast_sum]
    have hB_card : (Fintype.card B : ℝ) =
        (∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ)) + (W.card : ℝ) := by
      have h1 : Fintype.card B = (hsReach adj s).card + W.card := by
        rw [← Finset.card_univ, hB_part, Finset.card_union_of_disjoint hB_disj]
      have h2 : (Fintype.card B : ℝ) = ((hsReach adj s).card : ℝ) + (W.card : ℝ) := by
        exact_mod_cast h1
      rw [h2, hreach_card]
    have hsum_B :
        ∑ b : B, wt b * ((R.filter fun a => adj a b).card : ℝ) =
          (∑ j ∈ Finset.range (s + 1),
            c j * ∑ b ∈ hsLayer adj j, ((R.filter fun a => adj a b).card : ℝ)) +
          cW * ∑ b ∈ W, ((R.filter fun a => adj a b).card : ℝ) := by
      conv_lhs => rw [hB_part, Finset.sum_union hB_disj, hsReach_eq_biUnion_layers,
        Finset.sum_biUnion hlayers_disj]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => by rw [hwt_layer j hjs b hb]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => by rw [hwt_W b hb]
    have hlayers_le :
        ∑ j ∈ Finset.range (s + 1),
          (((hsLayer adj j).card : ℝ) +
            c j * ∑ b ∈ hsLayer adj j, ((R.filter fun a => adj a b).card : ℝ)) ≤
        hurkensSchrijverRho r p * ∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ) := by
      have hstep_le :
          ∑ j ∈ Finset.range (s + 1),
            c j * ∑ b ∈ hsLayer adj j, ((R.filter fun a => adj a b).card : ℝ) ≤
          (∑ j ∈ Finset.range s,
            c j * (((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ) - ((hsLayer adj (j + 1)).card : ℝ))) +
          c s * (((r : ℝ) - 1) * ((hsLayer adj s).card : ℝ)) := by
        rw [Finset.sum_range_succ]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlayer_deg_top (hc_nn s le_rfl))
        refine Finset.sum_le_sum fun j hj => ?_
        have hjs : j < s := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_left (hlayer_deg_lt j hjs) (hc_nn j (by omega))
      -- Telescope!
      have htelescope :
          (∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ)) +
          ((∑ j ∈ Finset.range s,
            c j * (((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ) - ((hsLayer adj (j + 1)).card : ℝ))) +
          c s * (((r : ℝ) - 1) * ((hsLayer adj s).card : ℝ))) =
          hurkensSchrijverRho r p * ∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ) := by
        have hsplit1 :
            (∑ j ∈ Finset.range s, c j * (((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ) -
                ((hsLayer adj (j + 1)).card : ℝ))) =
            (∑ j ∈ Finset.range s, c j * ((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ)) -
            (∑ j ∈ Finset.range s, c j * ((hsLayer adj (j + 1)).card : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hcomb1 :
            (∑ j ∈ Finset.range s, c j * ((r : ℝ) - 1) * ((hsLayer adj j).card : ℝ)) +
              c s * (((r : ℝ) - 1) * ((hsLayer adj s).card : ℝ)) =
            ∑ j ∈ Finset.range (s + 1), ((r : ℝ) - 1) * c j * ((hsLayer adj j).card : ℝ) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by ring
          · ring
        have hshift :
            (∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ)) +
            (∑ j ∈ Finset.range (s + 1), ((r : ℝ) - 1) * c j * ((hsLayer adj j).card : ℝ)) -
            (∑ j ∈ Finset.range s, c j * ((hsLayer adj (j + 1)).card : ℝ)) =
            (1 + ((r : ℝ) - 1) * c 0) * ((hsLayer adj 0).card : ℝ) +
            ∑ j ∈ Finset.range s,
              (1 - c j + ((r : ℝ) - 1) * c (j + 1)) * ((hsLayer adj (j + 1)).card : ℝ) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hinner :
              ∑ j ∈ Finset.range s,
                (((hsLayer adj (j + 1)).card : ℝ) +
                  ((r : ℝ) - 1) * c (j + 1) * ((hsLayer adj (j + 1)).card : ℝ) -
                  c j * ((hsLayer adj (j + 1)).card : ℝ)) =
              ∑ j ∈ Finset.range s,
                (1 - c j + ((r : ℝ) - 1) * c (j + 1)) * ((hsLayer adj (j + 1)).card : ℝ) :=
            Finset.sum_congr rfl fun j _ => by ring
          calc
            ((∑ j ∈ Finset.range s, ((hsLayer adj (j + 1)).card : ℝ)) +
                ((hsLayer adj 0).card : ℝ)) +
              ((∑ j ∈ Finset.range s,
                  ((r : ℝ) - 1) * c (j + 1) * ((hsLayer adj (j + 1)).card : ℝ)) +
                ((r : ℝ) - 1) * c 0 * ((hsLayer adj 0).card : ℝ)) -
              (∑ j ∈ Finset.range s, c j * ((hsLayer adj (j + 1)).card : ℝ))
                = (1 + ((r : ℝ) - 1) * c 0) * ((hsLayer adj 0).card : ℝ) +
                  ((∑ j ∈ Finset.range s, ((hsLayer adj (j + 1)).card : ℝ)) +
                    (∑ j ∈ Finset.range s,
                      ((r : ℝ) - 1) * c (j + 1) * ((hsLayer adj (j + 1)).card : ℝ)) -
                    (∑ j ∈ Finset.range s, c j * ((hsLayer adj (j + 1)).card : ℝ))) := by ring
            _ = (1 + ((r : ℝ) - 1) * c 0) * ((hsLayer adj 0).card : ℝ) +
                ∑ j ∈ Finset.range s,
                  (((hsLayer adj (j + 1)).card : ℝ) +
                    ((r : ℝ) - 1) * c (j + 1) * ((hsLayer adj (j + 1)).card : ℝ) -
                    c j * ((hsLayer adj (j + 1)).card : ℝ)) := by
                  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            _ = _ := by rw [hinner]
        have hrhs :
            (1 + ((r : ℝ) - 1) * c 0) * ((hsLayer adj 0).card : ℝ) +
            ∑ j ∈ Finset.range s,
              (1 - c j + ((r : ℝ) - 1) * c (j + 1)) * ((hsLayer adj (j + 1)).card : ℝ) =
            hurkensSchrijverRho r p * ∑ j ∈ Finset.range (s + 1), ((hsLayer adj j).card : ℝ) := by
          rw [hbal0, Finset.sum_range_succ', mul_add, Finset.mul_sum]
          have hcongr :
              ∑ j ∈ Finset.range s,
                (1 - c j + ((r : ℝ) - 1) * c (j + 1)) * ((hsLayer adj (j + 1)).card : ℝ) =
              ∑ j ∈ Finset.range s,
                hurkensSchrijverRho r p * ((hsLayer adj (j + 1)).card : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjs : j < s := Finset.mem_range.mp hj
            have hb := hbal_step (j + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hb
            rw [hb]
          rw [hcongr]
          ring
        linarith [hsplit1, hcomb1, hshift, hrhs]
      rw [Finset.sum_add_distrib]
      linarith
    have hW_le :
        cW * ∑ b ∈ W, ((R.filter fun a => adj a b).card : ℝ) ≤
          hurkensSchrijverRho r p * (W.card : ℝ) := by
      calc
        cW * ∑ b ∈ W, ((R.filter fun a => adj a b).card : ℝ)
            ≤ cW * ((r : ℝ) * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hW_deg hcW_nn
        _ = ((r : ℝ) * cW) * (W.card : ℝ) := by ring
        _ ≤ hurkensSchrijverRho r p * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hbalW (Nat.cast_nonneg _)
    have hcard_A_r : (Fintype.card A : ℝ) = ((hsReach adj s).card : ℝ) + (R.card : ℝ) := by
      exact_mod_cast hcard_A
    rw [hcard_A_r, hB_card, mul_add]
    rw [hsum_B] at hR_sum_le
    rw [Finset.sum_add_distrib] at hlayers_le
    linarith [hreach_card]

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hurkens_schrijver_bipartite_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurkens_schrijver_bipartite_bound

open Classical in
/-- **Theorem D2 (`hurkens_schrijver_hypergraph_packing`)**: Exact closed-form Hurkens–Schrijver
(1989) packing bound `|M*| ≤ ρ(r, L + 1) · |M|` for ALL `r ≥ 3` and ALL `L ≥ 0` on any
`r`-bounded hypergraph (`|edge e| ≤ r`) and any `L`-locally optimal packing `M`. -/
theorem hurkens_schrijver_hypergraph_packing {V E : Type*}
    (edge : E → Finset V) (r L : ℕ) (hr : 3 ≤ r)
    (hsize : ∀ e, (edge e).card ≤ r)
    (M Mstar : Finset E)
    (hMstar : (Mstar : Set E).PairwiseDisjoint edge)
    (hLocOpt : ∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ L + 1 →
      X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) :
    (Mstar.card : ℝ) ≤ hurkensSchrijverRho r (L + 1) * (M.card : ℝ) := by
  let adj : {a : E // a ∈ Mstar} → {b : E // b ∈ M} → Prop :=
    fun a b => ¬Disjoint (edge a.1) (edge b.1)
  have hdegB : ∀ b : {b : E // b ∈ M}, (Finset.univ.filter fun a => adj a b).card ≤ r := by
    intro b
    let S := Finset.univ.filter fun a : {a : E // a ∈ Mstar} => adj a b
    have hw_ex : ∀ a ∈ S, ∃ v : V, v ∈ edge a.1 ∧ v ∈ edge b.1 := by
      intro a ha
      have hnd : ¬Disjoint (edge a.1) (edge b.1) := (Finset.mem_filter.mp ha).2
      exact Finset.not_disjoint_iff.mp hnd
    by_cases hV : Nonempty V
    · let wit : {a : E // a ∈ Mstar} → V := fun a =>
        if h : a ∈ S then Classical.choose (hw_ex a h) else Classical.choice hV
      have hcard_le : S.card ≤ (edge b.1).card := by
        refine Finset.card_le_card_of_injOn wit ?_ ?_
        · intro a ha
          have haS : a ∈ S := ha
          have hw_eq : wit a = Classical.choose (hw_ex a haS) := by
            dsimp only [wit]; rw [dite_eq_left_of_eq_true (eq_true haS)]
          rw [hw_eq]
          exact (Classical.choose_spec (hw_ex a haS)).2
        · intro a₁ ha₁ a₂ ha₂ hEq
          have ha₁' : a₁ ∈ S := ha₁
          have ha₂' : a₂ ∈ S := ha₂
          have hw1 : wit a₁ ∈ edge a₁.1 := by
            have hw_eq : wit a₁ = Classical.choose (hw_ex a₁ ha₁') := by
              dsimp only [wit]; rw [dite_eq_left_of_eq_true (eq_true ha₁')]
            rw [hw_eq]
            exact (Classical.choose_spec (hw_ex a₁ ha₁')).1
          have hw2 : wit a₂ ∈ edge a₂.1 := by
            have hw_eq : wit a₂ = Classical.choose (hw_ex a₂ ha₂') := by
              dsimp only [wit]; rw [dite_eq_left_of_eq_true (eq_true ha₂')]
            rw [hw_eq]
            exact (Classical.choose_spec (hw_ex a₂ ha₂')).1
          by_contra hne
          have hne_val : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
          exact Finset.disjoint_left.mp (hMstar a₁.2 a₂.2 hne_val) hw1 (hEq ▸ hw2)
      exact le_trans hcard_le (hsize b.1)
    · have hS_empty : S = ∅ := by
        ext a
        simp only [Finset.notMem_empty, iff_false]
        intro ha
        obtain ⟨v, _⟩ := hw_ex a ha
        exact hV ⟨v⟩
      change S.card ≤ r
      rw [hS_empty, Finset.card_empty]
      exact Nat.zero_le r
  have hHall : ∀ X : Finset {a : E // a ∈ Mstar}, X.card ≤ L + 1 →
      X.card ≤ (Finset.univ.filter fun b : {b : E // b ∈ M} => ∃ a ∈ X, adj a b).card := by
    intro X hX_card
    let X' : Finset E := X.image Subtype.val
    have hX'_card : X'.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
    have hX'_disj : (X' : Set E).PairwiseDisjoint edge := by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp he₂
      exact hMstar a₁.2 a₂.2 hne
    have hloc := hLocOpt X' hX'_disj (by omega)
    rw [hX'_card] at hloc
    have hnbr_eq :
        (M.filter fun e => ∃ f ∈ X', ¬Disjoint (edge e) (edge f)).card =
          (Finset.univ.filter fun b : {b : E // b ∈ M} => ∃ a ∈ X, adj a b).card := by
      refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
      · intro e he
        obtain ⟨f, hf, hnd⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haX, fun h => hnd h.symm⟩
      · intro e₁ _ e₂ _ hEq
        exact congrArg Subtype.val hEq
      · intro b hb
        obtain ⟨a, haX, hab⟩ := (Finset.mem_filter.mp hb).2
        refine ⟨b.1, Finset.mem_filter.mpr ⟨b.2, a.1, Finset.mem_image_of_mem _ haX,
          fun h => hab h.symm⟩, Subtype.eta b b.2⟩
    rwa [← hnbr_eq]
  have hbound := hurkens_schrijver_bipartite_bound adj r (L + 1) hr (Nat.succ_pos L)
    (fun b => by convert hdegB b) (fun X hX => by convert hHall X hX)
  simpa [Fintype.card_coe] using hbound

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hurkens_schrijver_hypergraph_packing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurkens_schrijver_hypergraph_packing

/-- **Corollary D2a (`hurkens_schrijver_r3_corollaries`, `Tuza` & `BT` 3-Uniform Ladder)**:
Exact closed-form Hurkens–Schrijver ratios at `r = 3` for `p = 1, 2, 3, 4, 5`
(`3`, `2`, `9/5`, `5/3`, `21/13`). -/
theorem hurkens_schrijver_r3_corollaries :
    hurkensSchrijverRho 3 1 = 3 ∧
    hurkensSchrijverRho 3 2 = 2 ∧
    hurkensSchrijverRho 3 3 = 9 / 5 ∧
    hurkensSchrijverRho 3 4 = 5 / 3 ∧
    hurkensSchrijverRho 3 5 = 21 / 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [hurkensSchrijverRho]

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hurkens_schrijver_r3_corollaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurkens_schrijver_r3_corollaries

open Classical in
/-- **Corollary D2b (`hurkens_schrijver_r3_packing_ladder`, `Tuza` & `BT` Packing Bounds)**:
Explicit `r = 3` local-optimality packing bounds (`3`, `2`, `9/5`, `5/3`, `21/13`) for
`L = 0, 1, 2, 3, 4` on any `3`-bounded hypergraph (triangles in `Tuza`, directed `3`-cycles in
`BT`). -/
theorem hurkens_schrijver_r3_packing_ladder {V E : Type*}
    (edge : E → Finset V) (hsize : ∀ e, (edge e).card ≤ 3)
    (M Mstar : Finset E) (hMstar : (Mstar : Set E).PairwiseDisjoint edge) :
    ((∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ 1 →
        X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) →
      (Mstar.card : ℝ) ≤ 3 * (M.card : ℝ)) ∧
    ((∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ 2 →
        X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) →
      (Mstar.card : ℝ) ≤ 2 * (M.card : ℝ)) ∧
    ((∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ 3 →
        X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) →
      (Mstar.card : ℝ) ≤ (9 / 5 : ℝ) * (M.card : ℝ)) ∧
    ((∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ 4 →
        X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) →
      (Mstar.card : ℝ) ≤ (5 / 3 : ℝ) * (M.card : ℝ)) ∧
    ((∀ X : Finset E, (X : Set E).PairwiseDisjoint edge → X.card ≤ 5 →
        X.card ≤ (M.filter fun e => ∃ f ∈ X, ¬Disjoint (edge e) (edge f)).card) →
      (Mstar.card : ℝ) ≤ (21 / 13 : ℝ) * (M.card : ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hurkens_schrijver_r3_corollaries
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [h1] using hurkens_schrijver_hypergraph_packing edge 3 0 le_rfl hsize M Mstar hMstar h
  · simpa [h2] using hurkens_schrijver_hypergraph_packing edge 3 1 le_rfl hsize M Mstar hMstar h
  · simpa [h3] using hurkens_schrijver_hypergraph_packing edge 3 2 le_rfl hsize M Mstar hMstar h
  · simpa [h4] using hurkens_schrijver_hypergraph_packing edge 3 3 le_rfl hsize M Mstar hMstar h
  · simpa [h5] using hurkens_schrijver_hypergraph_packing edge 3 4 le_rfl hsize M Mstar hMstar h

/--
info: 'DATG.Core.IterativeRoundingDiscrepancy.hurkens_schrijver_r3_packing_ladder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hurkens_schrijver_r3_packing_ladder

end DATG.Core.IterativeRoundingDiscrepancy
