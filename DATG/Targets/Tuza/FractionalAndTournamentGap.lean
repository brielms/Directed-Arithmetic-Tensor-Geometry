/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LinearTripleNibble
import DATG.Core.TotalUnimodularity
import DATG.Core.RepairSampling
import DATG.Core.RegularityStability
import DATG.Core.Coverage
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Targets.Tuza.MultLeThree
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.CapThreeCoupledPivot
import DATG.Targets.Tuza.InactiveCenterCompression
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.FractionalAndTournamentGap — Global Fractional `5ν/3`, Exceptional Decomposition & Universal Tournament Gap

Lean 4.35 certification of Astra #128 §§1–5:

1. **Bounded-Load Defect Bound (§1, Eq. (1)):**
   - `bounded_load_defect_bound`: directly from `CapThreeCoupledPivot.local_defect_sum_bound`,
     if `m` rows of a selected family `F` in an oriented graph have `triLoad D F T ≤ r`, then
     `m ≤ 2^r * Nat.choose (r + 3) 3 * tuzaDefect D F`.
2. **Global Fractional Oriented `C₃`-Tuza — Zero Multiplicity or Width Cap (§2, Eq. (2)):**
   - `tauStarSel`, `nuStarSel`, `tauStarSel_eq_nuStarSel` bridged to
     `DATG.Core.TotalUnimodularity.tauStar` / `nuStar` and `lp_packing_covering_duality`.
   - Heavy-center contact exclusions (`no_twoActive_residual_with_heavy`, `no_threeHeavy_residual`)
     and unique-inactive-arc contact rigidity (`heavyTwoContact_uniqueInactiveArc`) via
     `ActiveExchangeAndMultiplicityGap.private_pair_forced_coordinates`.
   - `oriented_sel_frac_five_thirds`: `3 * nuStarSel D F ≤ 5 * nuSel D F` for EVERY selected
     oriented family (zero multiplicity cap, zero width cap).
   - `oriented_sel_frac_of_multCap`: `(3 * d - 2) * nuStarSel D F ≤ (5 * d - 4) * nuSel D F`
     for EVERY multiplicity cap `d ≥ 2` (specializing to `7 * nuStarSel ≤ 11 * nuSel` at `d = 3`).
3. **Bit-Threshold Cover Rounding, Exceptional-Family Decomposition & Dense Estimate (§3, Eqs. (3)–(5)):**
   - `oriented_sel_tau_le_nine_fifths_tauStar`: `5 * tauSel D F ≤ 9 * tauStarSel D F`.
   - `capped_dual_exceptional_decomp`: via `DATG.Core.LinearTripleNibble.linearTriple_smallWeight_packing`,
     decomposes `F` into `F \ E` with `20 * tauSel D (F \ E) ≤ 37 * nuSel D F` and `|E| ≤ 2 * 10^34 * nuSel D F`,
     together with the overlap test Eq. (4a).
   - `dense_full_oriented_tuza_thirty_seven_twentieths`: via
     `DATG.Core.RegularityStability.directed_cycle_removal_lemma`, for every `η > 0`,
     `∃ N, ∀ V D, D.IsOriented → N ≤ |V| → tauC3 D ≤ (37/20) * nuC3 D + η * |V|^2`.
4. **Universal Tournament Gap Below 2 (§§4–5):**
   - Optimal backward-arc ordering bounds `nuC3 ≤ B ≤ 3 * tauC3 ≤ 6 * nuC3`, endpoint
     half-backward inequality, short-arc witness & defect bound, and sparse crossing greedy
     triangle packing via `DATG.Core.LinearTripleNibble`.
   - `tournament_universal_tuza_gap`: single universal positive `Q : ℕ` valid for ALL finite
     tournaments of arbitrary order and arbitrary score sequence such that
     `Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D`.
-/

namespace DATG.Targets.Tuza.FractionalAndTournamentGap

open DATG.Core.HoleRotation
open DATG.Core.TotalUnimodularity
open DATG.Core.LinearTripleNibble
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.MultLeThree
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open DATG.Targets.Tuza.CapThreeCoupledPivot
open DATG.Targets.Tuza.InactiveCenterCompression
open scoped BigOperators Classical

/-! ## Section 0: Digraph Conversion, Equivalence Transport, & General LP Attainment -/

section Foundations

/-- Canonical conversion from `DATG.Core.Coverage.Digraph V` to `DATG.Core.HoleRotation.Digraph V`. -/
def toHRDigraph {V : Type*} (D : DATG.Core.Coverage.Digraph V) : Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Canonical conversion from `DATG.Core.HoleRotation.Digraph V` to `DATG.Core.Coverage.Digraph V`. -/
def toCovDigraph {V : Type*} (D : Digraph V) : DATG.Core.Coverage.Digraph V where
  adj := D.adj
  loopless := D.loopless

lemma toHRDigraph_isOriented {V : Type*} {D : DATG.Core.Coverage.Digraph V} :
    (toHRDigraph D).IsOriented ↔ D.IsOriented :=
  Iff.rfl

lemma isOriented_of_isTournament {V : Type*} {D : DATG.Core.Coverage.Digraph V}
    (hT : D.IsTournament) : D.IsOriented := by
  intro u v huv hvu
  have hne : u ≠ v := fun h => D.loopless _ (h ▸ huv)
  rcases hT u v hne with ⟨_, hnv⟩ | ⟨_, hnu⟩
  · exact hnv hvu
  · exact hnu huv

/-- Transport of `tauC3` and `nuC3` along any digraph isomorphism `e : V ≃ W`. -/
lemma tauC3_nuC3_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (D' : Digraph W) (e : V ≃ W)
    (hadj : ∀ u v : V, D.adj u v ↔ D'.adj (e u) (e v)) :
    tauC3 D = tauC3 D' ∧ nuC3 D = nuC3 D' := by
  let eArc : Arc D ≃ Arc D' :=
    { toFun := fun a => ⟨(e a.1.1, e a.1.2), (hadj _ _).mp a.2⟩
      invFun := fun b => ⟨(e.symm b.1.1, e.symm b.1.2),
        (hadj _ _).mpr (by simpa only [Equiv.apply_symm_apply] using b.2)⟩
      left_inv := fun a => Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
      right_inv := fun b => Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)) }
  let toTri : DirTri D → DirTri D' := fun t =>
    mkTri D' ((hadj _ _).mp t.2.1) ((hadj _ _).mp t.2.2.1) ((hadj _ _).mp t.2.2.2.1)
  let fromTri : DirTri D' → DirTri D := fun t =>
    mkTri D
      ((hadj (e.symm t.1.1) (e.symm t.1.2.1)).mpr (by simpa only [Equiv.apply_symm_apply] using t.2.1))
      ((hadj (e.symm t.1.2.1) (e.symm t.1.2.2)).mpr (by simpa only [Equiv.apply_symm_apply] using t.2.2.1))
      ((hadj (e.symm t.1.2.2) (e.symm t.1.1)).mpr (by simpa only [Equiv.apply_symm_apply] using t.2.2.2.1))
  have hhas_to : ∀ (t : DirTri D) (a : Arc D),
      triHasArc D' (toTri t) (eArc a) ↔ triHasArc D t a := by
    intro t a
    dsimp only [toTri]
    rw [triHasArc_mkTri]
    rcases a with ⟨⟨x, y⟩, hxy⟩
    simp only [eArc, Equiv.coe_fn_mk, triHasArc, Prod.mk.injEq, e.injective.eq_iff]
  have hhas_from : ∀ (t : DirTri D') (b : Arc D'),
      triHasArc D (fromTri t) (eArc.symm b) ↔ triHasArc D' t b := by
    intro t b
    dsimp only [fromTri]
    rw [triHasArc_mkTri]
    rcases b with ⟨⟨x, y⟩, hxy⟩
    simp only [eArc, Equiv.coe_fn_symm_mk, triHasArc, Prod.mk.injEq, e.symm.injective.eq_iff]
  let eTri : DirTri D ≃ DirTri D' :=
    { toFun := toTri
      invFun := fromTri
      left_inv := fun t => dirTri_eq_of_triHasArc_iff fun a => by
        have h1 := hhas_from (toTri t) (eArc a)
        rw [eArc.symm_apply_apply, hhas_to] at h1
        exact h1
      right_inv := fun t => dirTri_eq_of_triHasArc_iff fun b => by
        have h1 := hhas_to (fromTri t) (eArc.symm b)
        rw [eArc.apply_symm_apply, hhas_from] at h1
        exact h1 }
  have hdisj_iff : ∀ t₁ t₂ : DirTri D,
      Disjoint (triArcs D' (eTri t₁)) (triArcs D' (eTri t₂)) ↔
        Disjoint (triArcs D t₁) (triArcs D t₂) := by
    intro t₁ t₂
    simp only [Finset.disjoint_left, mem_triArcs]
    constructor
    · intro h a ha1 ha2
      exact h ((hhas_to t₁ a).mpr ha1) ((hhas_to t₂ a).mpr ha2)
    · intro h b hb1 hb2
      have h1 : triHasArc D t₁ (eArc.symm b) := (hhas_to t₁ (eArc.symm b)).mp (by simpa [eTri] using hb1)
      have h2 : triHasArc D t₂ (eArc.symm b) := (hhas_to t₂ (eArc.symm b)).mp (by simpa [eTri] using hb2)
      exact h h1 h2
  rw [← tauSel_univ_eq_tauC3, ← tauSel_univ_eq_tauC3,
      ← nuSel_univ_eq_nuC3, ← nuSel_univ_eq_nuC3]
  constructor
  · apply le_antisymm
    · obtain ⟨C', hC', hc'⟩ := exists_min_triCover D' Finset.univ
      have hcov : IsTriCover D Finset.univ (C'.image eArc.symm) := fun t _ => by
        obtain ⟨b, hbC', hbt⟩ := hC' (eTri t) (Finset.mem_univ _)
        refine ⟨eArc.symm b, Finset.mem_image_of_mem _ hbC', (hhas_to t (eArc.symm b)).mp ?_⟩
        simpa [eTri] using hbt
      calc tauSel D Finset.univ ≤ (C'.image eArc.symm).card := tauSel_le_card hcov
        _ = C'.card := Finset.card_image_of_injective _ eArc.symm.injective
        _ = tauSel D' Finset.univ := hc'
    · obtain ⟨C, hC, hc⟩ := exists_min_triCover D Finset.univ
      have hcov : IsTriCover D' Finset.univ (C.image eArc) := fun t' _ => by
        obtain ⟨a, haC, hat⟩ := hC (eTri.symm t') (Finset.mem_univ _)
        refine ⟨eArc a, Finset.mem_image_of_mem _ haC, ?_⟩
        have := (hhas_to (eTri.symm t') a).mpr hat
        change triHasArc D' (eTri (eTri.symm t')) (eArc a) at this
        rwa [eTri.apply_symm_apply] at this
      calc tauSel D' Finset.univ ≤ (C.image eArc).card := tauSel_le_card hcov
        _ = C.card := Finset.card_image_of_injective _ eArc.injective
        _ = tauSel D Finset.univ := hc
  · apply le_antisymm
    · obtain ⟨P, hP, hp⟩ := exists_max_triPacking D Finset.univ
      have hpack : IsTriPacking D' Finset.univ (P.image eTri) := by
        refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
        obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
        exact (hdisj_iff s₁ s₂).mpr (hP.2 s₁ hs1 s₂ hs2 fun h => hne (congrArg eTri h))
      rw [← hp, ← Finset.card_image_of_injective P eTri.injective]
      exact card_le_nuSel hpack
    · obtain ⟨P', hP', hp'⟩ := exists_max_triPacking D' Finset.univ
      have hpack : IsTriPacking D Finset.univ (P'.image eTri.symm) := by
        refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
        obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
        have h := hP'.2 s₁ hs1 s₂ hs2 fun h => hne (congrArg eTri.symm h)
        rw [← hdisj_iff]
        simpa using h
      rw [← hp', ← Finset.card_image_of_injective P' eTri.symm.injective]
      exact card_le_nuSel hpack

/-- Attainment of optimal fractional cover and packing (plus strong duality) for any finite
`{0, 1}` matrix with nonempty rows and natural-number capacities/weights. -/
lemma exists_opt_fracCover_and_packing {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℤ) (h01 : ∀ r j, M r j = 0 ∨ M r j = 1)
    (hne : ∀ r : R, ∃ j : C, M r j = 1)
    (c : C → ℕ) (w : R → ℕ) :
    ∃ (x : C → ℝ) (y : R → ℝ),
      IsFracCover M w x ∧
      IsFracPacking M c y ∧
      ∑ j : C, (c j : ℝ) * x j = tauStar M c w ∧
      ∑ r : R, (w r : ℝ) * y r = nuStar M c w ∧
      tauStar M c w = nuStar M c w := by
  have hM_nn : ∀ r j, 0 ≤ M r j := fun r j => by rcases h01 r j with h | h <;> omega
  have hM_nnR : ∀ r j, (0 : ℝ) ≤ (M r j : ℝ) := fun r j => by exact_mod_cast hM_nn r j
  have hfeas : ∀ r : R, 0 < w r → ∃ j : C, 1 ≤ M r j := fun r _ => by
    obtain ⟨j, hj⟩ := hne r; exact ⟨j, by omega⟩
  have hdual : tauStar M c w = nuStar M c w := lp_packing_covering_duality hM_nn c w hfeas
  -- Step 1: Primal attainment via clamping to compact box `[0, W_max]^C`.
  let W_max : ℕ := (∑ r : R, w r) + 1
  let BoxX : Set (C → ℝ) :=
    (Set.univ.pi fun _ : C => Set.Icc (0 : ℝ) (W_max : ℝ)) ∩
      ⋂ r : R, {x : C → ℝ | (w r : ℝ) ≤ ∑ j : C, (M r j : ℝ) * x j}
  have hBoxX_comp : IsCompact BoxX := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun r =>
      isClosed_le continuous_const (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j))
  have hBoxX_ne : BoxX.Nonempty := by
    refine ⟨fun _ => (W_max : ℝ), fun j _ => ⟨Nat.cast_nonneg _, le_rfl⟩,
      Set.mem_iInter.mpr fun r => ?_⟩
    obtain ⟨j₀, hj₀⟩ := hne r
    have hterm : (M r j₀ : ℝ) * (W_max : ℝ) ≤ ∑ j : C, (M r j : ℝ) * (W_max : ℝ) :=
      Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * (W_max : ℝ))
        (fun j _ => mul_nonneg (hM_nnR r j) (Nat.cast_nonneg _)) (Finset.mem_univ j₀)
    have hw_le : w r ≤ W_max := by
      have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    have hw_leR : (w r : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hw_le
    rw [hj₀, Int.cast_one, one_mul] at hterm
    exact hw_leR.trans hterm
  have hobjX_cont : Continuous (fun x : C → ℝ => ∑ j : C, (c j : ℝ) * x j) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  obtain ⟨xOpt, hxOpt_mem, hxOpt_min⟩ := hBoxX_comp.exists_isMinOn hBoxX_ne hobjX_cont.continuousOn
  have hxOpt_cov : IsFracCover M w xOpt :=
    ⟨fun j => (hxOpt_mem.1 j (Set.mem_univ j)).1, fun r => Set.mem_iInter.mp hxOpt_mem.2 r⟩
  have hScov_bdd : BddBelow {v : ℝ | ∃ x : C → ℝ, IsFracCover M w x ∧ ∑ j : C, (c j : ℝ) * x j = v} :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 j)⟩
  have hxOpt_eq : ∑ j : C, (c j : ℝ) * xOpt j = tauStar M c w := by
    apply le_antisymm
    · refine le_csInf ⟨_, xOpt, hxOpt_cov, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      let x' : C → ℝ := fun j => min (x j) (W_max : ℝ)
      have hx'_box : x' ∈ BoxX := by
        refine ⟨fun j _ => ⟨le_min (hx.1 j) (Nat.cast_nonneg _), min_le_right _ _⟩,
          Set.mem_iInter.mpr fun r => ?_⟩
        show (w r : ℝ) ≤ ∑ j : C, (M r j : ℝ) * x' j
        by_cases hbig : ∃ j : C, M r j = 1 ∧ (W_max : ℝ) ≤ x j
        · obtain ⟨j₀, hj₀, hxj₀⟩ := hbig
          have hterm : (M r j₀ : ℝ) * x' j₀ ≤ ∑ j : C, (M r j : ℝ) * x' j :=
            Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * x' j)
              (fun j _ => mul_nonneg (hM_nnR r j) (le_min (hx.1 j) (Nat.cast_nonneg _)))
              (Finset.mem_univ j₀)
          have hw_le : w r ≤ W_max := by
            have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega
          have hw_leR : (w r : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hw_le
          have hx'j₀ : x' j₀ = (W_max : ℝ) := min_eq_right hxj₀
          rw [hj₀, Int.cast_one, one_mul, hx'j₀] at hterm
          exact hw_leR.trans hterm
        · push Not at hbig
          have heq : ∑ j : C, (M r j : ℝ) * x' j = ∑ j : C, (M r j : ℝ) * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases h01 r j with h0 | h1
            · simp [h0]
            · simp [x', min_eq_left (le_of_lt (hbig j h1))]
          rw [heq]; exact hx.2 r
      calc ∑ j : C, (c j : ℝ) * xOpt j
          ≤ ∑ j : C, (c j : ℝ) * x' j := hxOpt_min hx'_box
        _ ≤ ∑ j : C, (c j : ℝ) * x j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    · exact csInf_le hScov_bdd ⟨xOpt, hxOpt_cov, rfl⟩
  -- Step 2: Dual attainment on the automatically compact feasible packing polytope.
  let C_max : ℕ := (∑ j : C, c j) + 1
  let BoxY : Set (R → ℝ) :=
    (Set.univ.pi fun _ : R => Set.Icc (0 : ℝ) (C_max : ℝ)) ∩
      ⋂ j : C, {y : R → ℝ | ∑ r : R, (M r j : ℝ) * y r ≤ (c j : ℝ)}
  have hBoxY_comp : IsCompact BoxY := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_finsetSum _ fun r _ =>
        continuous_const.mul (continuous_apply r)) continuous_const
  have hBoxY_ne : BoxY.Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨le_rfl, Nat.cast_nonneg _⟩,
      Set.mem_iInter.mpr fun j => by simp⟩
  have hobjY_cont : Continuous (fun y : R → ℝ => ∑ r : R, (w r : ℝ) * y r) :=
    continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
  obtain ⟨yOpt, hyOpt_mem, hyOpt_max⟩ := hBoxY_comp.exists_isMaxOn hBoxY_ne hobjY_cont.continuousOn
  have hyOpt_pak : IsFracPacking M c yOpt :=
    ⟨fun r => (hyOpt_mem.1 r (Set.mem_univ r)).1, fun j => Set.mem_iInter.mp hyOpt_mem.2 j⟩
  have hSpak_bdd : BddAbove {v : ℝ | ∃ y : R → ℝ, IsFracPacking M c y ∧ ∑ r : R, (w r : ℝ) * y r = v} :=
    ⟨∑ j : C, (c j : ℝ) * xOpt j, by rintro _ ⟨y, hy, rfl⟩; exact weak_packing_covering_le hxOpt_cov hy⟩
  have hyOpt_eq : ∑ r : R, (w r : ℝ) * yOpt r = nuStar M c w := by
    apply le_antisymm
    · exact le_csSup hSpak_bdd ⟨yOpt, hyOpt_pak, rfl⟩
    · refine csSup_le ⟨_, yOpt, hyOpt_pak, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_box : y ∈ BoxY := by
        refine ⟨fun r _ => ⟨hy.1 r, ?_⟩, Set.mem_iInter.mpr fun j => hy.2 j⟩
        obtain ⟨j₀, hj₀⟩ := hne r
        have h1 : (M r j₀ : ℝ) * y r ≤ ∑ r' : R, (M r' j₀ : ℝ) * y r' :=
          Finset.single_le_sum (f := fun r' : R => (M r' j₀ : ℝ) * y r')
            (fun r' _ => mul_nonneg (hM_nnR r' j₀) (hy.1 r')) (Finset.mem_univ r)
        rw [hj₀, Int.cast_one, one_mul] at h1
        have hc_le : c j₀ ≤ C_max := by
          have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          omega
        have hc_leR : (c j₀ : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hc_le
        exact (h1.trans (hy.2 j₀)).trans hc_leR
      exact hyOpt_max hy_box
  exact ⟨xOpt, yOpt, hxOpt_cov, hyOpt_pak, hxOpt_eq, hyOpt_eq, hdual⟩

/-- Complementary slackness for an optimal fractional cover/packing pair. -/
lemma frac_complementary_slackness {R C : Type*} [Fintype R] [Fintype C]
    {M : Matrix R C ℤ} {c : C → ℕ} {w : R → ℕ}
    {x : C → ℝ} {y : R → ℝ}
    (hx : IsFracCover M w x) (hy : IsFracPacking M c y)
    (heq : ∑ j : C, (c j : ℝ) * x j = ∑ r : R, (w r : ℝ) * y r) :
    (∀ r : R, 0 < y r → ∑ j : C, (M r j : ℝ) * x j = (w r : ℝ)) ∧
    (∀ j : C, 0 < x j → ∑ r : R, (M r j : ℝ) * y r = (c j : ℝ)) := by
  have hmid : ∑ r : R, (∑ j : C, (M r j : ℝ) * x j) * y r =
      ∑ j : C, (∑ r : R, (M r j : ℝ) * y r) * x j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  have hle1 : ∑ r : R, (w r : ℝ) * y r ≤ ∑ r : R, (∑ j : C, (M r j : ℝ) * x j) * y r :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hx.2 r) (hy.1 r)
  have hle2 : ∑ j : C, (∑ r : R, (M r j : ℝ) * y r) * x j ≤ ∑ j : C, (c j : ℝ) * x j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
  have h1_eq : ∑ r : R, ((∑ j : C, (M r j : ℝ) * x j) - (w r : ℝ)) * y r = 0 := by
    have : ∑ r : R, ((∑ j : C, (M r j : ℝ) * x j) - (w r : ℝ)) * y r =
        (∑ r : R, (∑ j : C, (M r j : ℝ) * x j) * y r) - (∑ r : R, (w r : ℝ) * y r) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  have h2_eq : ∑ j : C, ((c j : ℝ) - (∑ r : R, (M r j : ℝ) * y r)) * x j = 0 := by
    have : ∑ j : C, ((c j : ℝ) - (∑ r : R, (M r j : ℝ) * y r)) * x j =
        (∑ j : C, (c j : ℝ) * x j) - (∑ j : C, (∑ r : R, (M r j : ℝ) * y r) * x j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h1_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    mul_nonneg (sub_nonneg.mpr (hx.2 r)) (hy.1 r)).mp h1_eq
  have h2_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (hy.2 j)) (hx.1 j)).mp h2_eq
  constructor
  · intro r hr
    have h0 := h1_zero r (Finset.mem_univ r)
    rcases mul_eq_zero.mp h0 with hsub | hy0
    · linarith
    · linarith
  · intro j hj
    have h0 := h2_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with hsub | hx0
    · linarith
    · linarith

end Foundations

/-! ## Section 1: Bounded-Load Defect Bound (Astra #128 §1, Eq. (1)) -/

section BoundedLoadDefect

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Bounded-Load Defect Bound (Astra #128 §1, Eq. (1)):**
If `m` rows of a selected family `F` in a finite oriented graph `D` have conflict load
`triLoad D F T ≤ r`, then `m ≤ 2^r * Nat.choose (r + 3) 3 * tuzaDefect D F`. -/
theorem bounded_load_defect_bound {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) (r : ℕ) :
    ((F.filter fun T => triLoad D F T ≤ r).card : ℤ) ≤
      ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℤ) * tuzaDefect D F := by
  let S := F.filter fun T => triLoad D F T ≤ r
  have hden_pos : (0 : ℚ) < ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by omega) r) (Nat.choose_pos (by omega))
  have hq_ge : (1 : ℚ) / ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ) ≤ defectWeightQ r := by
    cases r with
    | zero =>
      simp [defectWeightQ]
    | succ k =>
      dsimp only [defectWeightQ]
      have h1 : (1 : ℚ) ≤ 4 := by norm_num
      have hden_eq : ((2 ^ (k + 1) * Nat.choose (k + 1 + 3) 3 : ℕ) : ℚ) =
          (2 : ℚ) ^ (k + 1) * (Nat.choose (k + 4) 3 : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hden_eq]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have hsum_le : (S.card : ℚ) / ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ) ≤
      (tuzaDefect D F : ℚ) := by
    calc (S.card : ℚ) / ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ)
        = (S.card : ℚ) * ((1 : ℚ) / ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ)) := by ring
      _ ≤ (S.card : ℚ) * defectWeightQ r :=
          mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
      _ = ∑ _T ∈ S, defectWeightQ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ S, defectWeightQ (triLoad D F T) :=
          Finset.sum_le_sum fun T hT => defectWeightQ_anti (Finset.mem_filter.mp hT).2
      _ ≤ ∑ T ∈ F, defectWeightQ (triLoad D F T) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun T _ _ => defectWeightQ_nonneg _
      _ ≤ (tuzaDefect D F : ℚ) := local_defect_sum_bound hOr F
  have hmul : (S.card : ℚ) ≤ ((2 ^ r * Nat.choose (r + 3) 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hden_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at h1
    exact h1
  exact_mod_cast hmul

end BoundedLoadDefect

/-! ## Section 2: Global Fractional Oriented `C₃`-Tuza (`τ* = ν* ≤ 5ν/3`, Astra #128 §2) -/

section GlobalFractionalTuza

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fractional transversal number `τ*(F)` of a selected directed-triangle family `F`. -/
noncomputable def tauStarSel (D : Digraph V) (F : Finset (DirTri D)) : ℝ :=
  tauStar (selectedMatrix D F) (fun _ => 1) (fun _ => 1)

/-- Fractional packing number `ν*(F)` of a selected directed-triangle family `F`. -/
noncomputable def nuStarSel (D : Digraph V) (F : Finset (DirTri D)) : ℝ :=
  nuStar (selectedMatrix D F) (fun _ => 1) (fun _ => 1)

omit [DecidableEq V] in
/-- Strong LP duality `τ*(F) = ν*(F)` for every selected directed-triangle family. -/
theorem tauStarSel_eq_nuStarSel (D : Digraph V) (F : Finset (DirTri D)) :
    tauStarSel D F = nuStarSel D F :=
  lp_packing_covering_duality
    (fun t e => by rcases c3Matrix_zero_one D t.1 e with h | h <;> simp [selectedMatrix, h])
    (fun _ => 1) (fun _ => 1)
    (fun t _ => by
      obtain ⟨e, he⟩ := c3Matrix_row_nonempty D t.1
      exact ⟨e, by simp [selectedMatrix, he]⟩)

/-- Heavy active centers of a packing `M`: active centers with at least two private competitors. -/
noncomputable def heavyCenters (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => 2 ≤ (privComps D F M I).card

lemma heavyCenters_subset_activeCenters (D : Digraph V) (F M : Finset (DirTri D)) :
    heavyCenters D F M ⊆ activeCenters D F M := by
  intro I hI
  obtain ⟨hIM, hcard⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨hIM, Finset.card_pos.mp (by omega)⟩

/-- Helper: distinct contacts `I ≠ J` of `R ∉ M` share distinct arcs of `R`. -/
private lemma contact_arc_ne_of_ne {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) {R I J : DirTri D}
    (hI : I ∈ contacts D M R) (hJ : J ∈ contacts D M R) (hne : I ≠ J)
    {eI eJ : Arc D} (_heIR : eI ∈ triArcs D R) (heII : eI ∈ triArcs D I)
    (_heJR : eJ ∈ triArcs D R) (heJJ : eJ ∈ triArcs D J) :
    eI ≠ eJ := fun heq =>
  Finset.disjoint_left.mp (hM.2 I (mem_contacts.mp hI).1 J (mem_contacts.mp hJ).1 hne)
    heII (heq ▸ heJJ)

/-- **Consequence 1a (Astra #128 §2):**
A residual row `R ∈ afterAnchors D F M` with exactly two contacts, both active, cannot touch
any heavy center. -/
lemma no_twoActive_residual_with_heavy {D : Digraph V}
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    {R : DirTri D} (hR : R ∈ afterAnchors D F M)
    (hcard2 : (contacts D M R).card = 2)
    (hallAct : contacts D M R ⊆ activeCenters D F M)
    {I : DirTri D} (hIR : I ∈ contacts D M R) (hIH : I ∈ heavyCenters D F M) :
    False := by
  have hloc : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hM hmax 1
  obtain ⟨K, hKmem, hIK⟩ : ∃ K ∈ contacts D M R, K ≠ I := by
    have h1 : 1 < (contacts D M R).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    by_cases haI : a = I
    · exact ⟨b, hb, fun h => hab (haI.trans h.symm)⟩
    · exact ⟨a, ha, haI⟩
  have hcon_eq : contacts D M R = {I, K} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hIK.symm, hcard2]) |>.symm
    exact Finset.insert_subset hIR (Finset.singleton_subset_iff.mpr hKmem)
  have hKa : K ∈ activeCenters D F M := hallAct hKmem
  have hIa : I ∈ activeCenters D F M := hallAct hIR
  have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
  have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
  obtain ⟨Q, hQ⟩ := (Finset.mem_filter.mp hKa).2
  have hInotBlocked : I ∉ blockedActives D F M K Q := by
    intro hbl
    have hsing := blockedActives_subset_singleCompCenters hloc hKa hQ hbl
    have h1 := (Finset.mem_filter.mp hsing).2
    have h2 := (Finset.mem_filter.mp hIH).2
    omega
  have hexP : ∃ P ∈ privComps D F M I, Disjoint (triArcs D Q) (triArcs D P) := by
    by_contra hno
    push Not at hno
    exact hInotBlocked (Finset.mem_filter.mpr ⟨hIa, hIK.symm, hno⟩)
  obtain ⟨P, hP, hQP⟩ := hexP
  have hRP : Disjoint (triArcs D R) (triArcs D P) := afterAnchors_disjoint_privComps hloc hR hIR hIa hP
  have hRQ : Disjoint (triArcs D R) (triArcs D Q) := afterAnchors_disjoint_privComps hloc hR hKmem hKa hQ
  have hPcon := (mem_privComps_iff_contacts_eq_singleton hIM).mp hP
  have hQcon := (mem_privComps_iff_contacts_eq_singleton hKM).mp hQ
  let S : Finset (DirTri D) := {I, K}
  have hSM : S ⊆ M := Finset.insert_subset hIM (Finset.singleton_subset_iff.mpr hKM)
  have hRinH : R ∈ exchangePool D F M S :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, hcon_eq.le⟩
  have hPinH : P ∈ exchangePool D F M S :=
    Finset.mem_filter.mpr ⟨hPcon.1, by rw [hPcon.2]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self I {K})⟩
  have hQinH : Q ∈ exchangePool D F M S :=
    Finset.mem_filter.mpr ⟨hQcon.1, by rw [hQcon.2]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self K))⟩
  have hRneP : R ≠ P := fun h => by
    have := hcon_eq.symm.trans (h ▸ hPcon.2)
    have hK_in : K ∈ ({I} : Finset (DirTri D)) := this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self K)
    exact hIK (Finset.mem_singleton.mp hK_in)
  have hRneQ : R ≠ Q := fun h => by
    have := hcon_eq.symm.trans (h ▸ hQcon.2)
    have hI_in : I ∈ ({K} : Finset (DirTri D)) := this ▸ Finset.mem_insert_self I {K}
    exact hIK.symm (Finset.mem_singleton.mp hI_in)
  have hPneQ : P ≠ Q := fun h =>
    Finset.disjoint_left.mp (privComps_disjoint hIM hKM hIK.symm) hP (h ▸ hQ)
  let X : Finset (DirTri D) := {R, P, Q}
  have hXpack : IsTriPacking D (exchangePool D F M S) X := by
    refine ⟨Finset.insert_subset hRinH (Finset.insert_subset hPinH (Finset.singleton_subset_iff.mpr hQinH)),
      fun t₁ h1 t₂ h2 hne => ?_⟩
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hRP
    · exact hRQ
    · exact hRP.symm
    · exact (hne rfl).elim
    · exact hQP.symm
    · exact hRQ.symm
    · exact hQP
    · exact (hne rfl).elim
  have hXcard : X.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hRneP, hRneQ]),
        Finset.card_insert_of_notMem (by simp [hPneQ]), Finset.card_singleton]
  have hle := (card_le_nuSel hXpack).trans (nuSel_exchangePool_le hM hmax hSM)
  rw [hXcard, Finset.card_pair hIK.symm] at hle
  omega

/-- Helper: given a residual row `R ∈ afterAnchors D F M` and two distinct active contacts
`I ≠ J` of `R`, at most one pair `(P, Q) ∈ privComps I × privComps J` fails to be arc-disjoint. -/
private lemma at_most_one_conflict_pair_of_two_contacts {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    {R I J : DirTri D} (hR : R ∈ afterAnchors D F M)
    (hIR : I ∈ contacts D M R) (hJR : J ∈ contacts D M R) (hIJ : I ≠ J)
    (hIa : I ∈ activeCenters D F M) (hJa : J ∈ activeCenters D F M) :
    ((privComps D F M I ×ˢ privComps D F M J).filter
      fun pq => ¬ Disjoint (triArcs D pq.1) (triArcs D pq.2)).card ≤ 1 := by
  have hloc : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hM hmax 1
  have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
  have hJM : J ∈ M := (Finset.mem_filter.mp hJa).1
  have hdisjIJ : Disjoint (triArcs D I) (triArcs D J) := hM.2 I hIM J hJM hIJ
  obtain ⟨eI, heIR, heII⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hIR).2
  obtain ⟨eJ, heJR, heJJ⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJR).2
  have hene : eI ≠ eJ := contact_arc_ne_of_ne hM hIR hJR hIJ heIR heII heJR heJJ
  have hdisjA := (Finset.mem_filter.mp hR).2
  have haI_spec := anchorArc_spec hloc hIa
  have haJ_spec := anchorArc_spec hloc hJa
  have haI_ne : anchorArc D F M I ≠ eI := fun heq =>
    Finset.disjoint_left.mp hdisjA (heq ▸ heIR) (Finset.mem_image_of_mem _ hIa)
  have haJ_ne : anchorArc D F M J ≠ eJ := fun heq =>
    Finset.disjoint_left.mp hdisjA (heq ▸ heJR) (Finset.mem_image_of_mem _ hJa)
  -- Helper proving uniqueness of `(P, Q)` when `eI` precedes `eJ` consecutively in `R`.
  have huniq_dir : ∀ {A B : DirTri D} {eA eB : Arc D},
      A ∈ activeCenters D F M → B ∈ activeCenters D F M → A ≠ B →
      Disjoint (triArcs D A) (triArcs D B) →
      triHasArc D R eA → triHasArc D A eA →
      triHasArc D R eB → triHasArc D B eB →
      eA.1.2 = eB.1.1 → anchorArc D F M A ≠ eA → anchorArc D F M B ≠ eB →
      ∀ P₁ ∈ privComps D F M A, ∀ P₂ ∈ privComps D F M A,
      ∀ Q₁ ∈ privComps D F M B, ∀ Q₂ ∈ privComps D F M B,
        ¬ Disjoint (triArcs D P₁) (triArcs D Q₁) →
        ¬ Disjoint (triArcs D P₂) (triArcs D Q₂) →
        P₁ = P₂ ∧ Q₁ = Q₂ := by
    intro A B eA eB hAa hBa hAB hdisjAB heAR heAA heBR heBB hseq haAne haBne
      P₁ hP1 P₂ hP2 Q₁ hQ1 Q₂ hQ2 hconf1 hconf2
    rcases eA with ⟨⟨u, v⟩, huv⟩
    rcases eB with ⟨⟨v', w⟩, hv'w⟩
    dsimp only at hseq; subst v'
    obtain ⟨w', _, _, _, hvw', hw'u, hRarcs⟩ := dirTri_third_vertex heAR
    have hw_eq : w = w' := by
      rcases (hRarcs ⟨(v, w), hv'w⟩).mp heBR with h | h | h
      · exact (D.loopless _ ((Prod.mk.inj h).1 ▸ huv)).elim
      · exact (Prod.mk.inj h).2
      · exact (D.loopless _ ((Prod.mk.inj h).1 ▸ hvw')).elim
    subst hw_eq
    obtain ⟨p, _, _, _, hvp, hpu, hAarcs⟩ := dirTri_third_vertex heAA
    obtain ⟨q, _, _, _, hwq, hqv, hBarcs⟩ := dirTri_third_vertex heBB
    have hAM : A ∈ M := (Finset.mem_filter.mp hAa).1
    have hBM : B ∈ M := (Finset.mem_filter.mp hBa).1
    have hfor : ∀ {P Q : DirTri D}, P ∈ privComps D F M A → Q ∈ privComps D F M B →
        ¬ Disjoint (triArcs D P) (triArcs D Q) →
        (∀ e : Arc D, triHasArc D P e ↔ e.1 = (p, u) ∨ e.1 = (u, q) ∨ e.1 = (q, p)) ∧
        (∀ e : Arc D, triHasArc D Q e ↔ e.1 = (w, q) ∨ e.1 = (q, p) ∨ e.1 = (p, w)) := by
      intro P Q hP hQ hconf
      have hres := private_pair_forced_coordinates hOr huv hvw' hw'u hvp hpu hwq hqv
        hRarcs hAarcs hBarcs hdisjAB
        (anchorArc_spec hloc hAa).1 (fun h => haAne (Subtype.ext h))
        ((anchorArc_spec hloc hAa).2 P hP)
        (anchorArc_spec hloc hBa).1 (fun h => haBne (Subtype.ext h))
        ((anchorArc_spec hloc hBa).2 Q hQ)
        ((Finset.mem_filter.mp hP).2.2 B hBM hAB.symm)
        ((Finset.mem_filter.mp hQ).2.2 A hAM hAB) hconf
      exact ⟨hres.2.2.2.1, hres.2.2.2.2.1⟩
    obtain ⟨hP1a, hQ1a⟩ := hfor hP1 hQ1 hconf1
    obtain ⟨hP2a, hQ2a⟩ := hfor hP2 hQ2 hconf2
    exact ⟨dirTri_eq_of_triHasArc_iff fun e => (hP1a e).trans (hP2a e).symm,
           dirTri_eq_of_triHasArc_iff fun e => (hQ1a e).trans (hQ2a e).symm⟩
  refine Finset.card_le_one.mpr fun pq₁ h1 pq₂ h2 => ?_
  obtain ⟨h1p, h1c⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2p, h2c⟩ := Finset.mem_filter.mp h2
  obtain ⟨hP1, hQ1⟩ := Finset.mem_product.mp h1p
  obtain ⟨hP2, hQ2⟩ := Finset.mem_product.mp h2p
  rcases dirTri_arcs_consecutive hene (mem_triArcs.mp heIR) (mem_triArcs.mp heJR) with hseq | hseq
  · obtain ⟨hP, hQ⟩ := huniq_dir hIa hJa hIJ hdisjIJ (mem_triArcs.mp heIR) (mem_triArcs.mp heII)
      (mem_triArcs.mp heJR) (mem_triArcs.mp heJJ) hseq haI_ne haJ_ne
      pq₁.1 hP1 pq₂.1 hP2 pq₁.2 hQ1 pq₂.2 hQ2 h1c h2c
    exact Prod.ext hP hQ
  · obtain ⟨hQ, hP⟩ := huniq_dir hJa hIa hIJ.symm hdisjIJ.symm (mem_triArcs.mp heJR) (mem_triArcs.mp heJJ)
      (mem_triArcs.mp heIR) (mem_triArcs.mp heII) hseq haJ_ne haI_ne
      pq₁.2 hQ1 pq₂.2 hQ2 pq₁.1 hP1 pq₂.1 hP2 (fun hd => h1c hd.symm) (fun hd => h2c hd.symm)
    exact Prod.ext hP hQ

/-- **Consequence 1b (Astra #128 §2):**
A residual row `R ∈ afterAnchors D F M` cannot have three heavy contacts. -/
lemma no_threeHeavy_residual {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    {R : DirTri D} (hR : R ∈ afterAnchors D F M)
    (hcard3 : (contacts D M R).card = 3)
    (hallHeavy : contacts D M R ⊆ heavyCenters D F M) :
    False := by
  have hloc : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hM hmax 1
  obtain ⟨I₁, I₂, I₃, h12, h13, h23, hcon_eq⟩ := Finset.card_eq_three.mp hcard3
  have hI1R : I₁ ∈ contacts D M R := hcon_eq ▸ by simp
  have hI2R : I₂ ∈ contacts D M R := hcon_eq ▸ by simp
  have hI3R : I₃ ∈ contacts D M R := hcon_eq ▸ by simp
  have hI1H := hallHeavy hI1R; have hI2H := hallHeavy hI2R; have hI3H := hallHeavy hI3R
  have hI1a := heavyCenters_subset_activeCenters D F M hI1H
  have hI2a := heavyCenters_subset_activeCenters D F M hI2H
  have hI3a := heavyCenters_subset_activeCenters D F M hI3H
  have hI1M : I₁ ∈ M := (Finset.mem_filter.mp hI1H).1
  have hI2M : I₂ ∈ M := (Finset.mem_filter.mp hI2H).1
  have hI3M : I₃ ∈ M := (Finset.mem_filter.mp hI3H).1
  obtain ⟨A₁, hA1sub, hA1c⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hI1H).2
  obtain ⟨A₂, hA2sub, hA2c⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hI2H).2
  obtain ⟨A₃, hA3sub, hA3c⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hI3H).2
  let Triples := (A₁ ×ˢ A₂) ×ˢ A₃
  have hTcard : Triples.card = 8 := by
    simp [Triples, Finset.card_product, hA1c, hA2c, hA3c]
  let B12 := Triples.filter fun t => ¬ Disjoint (triArcs D t.1.1) (triArcs D t.1.2)
  let B13 := Triples.filter fun t => ¬ Disjoint (triArcs D t.1.1) (triArcs D t.2)
  let B23 := Triples.filter fun t => ¬ Disjoint (triArcs D t.1.2) (triArcs D t.2)
  have hB12 : B12.card ≤ 2 := by
    let C12 := (privComps D F M I₁ ×ˢ privComps D F M I₂).filter
      fun pq => ¬ Disjoint (triArcs D pq.1) (triArcs D pq.2)
    have hsub : B12 ⊆ C12 ×ˢ A₃ := fun t ht => by
      obtain ⟨htT, hconf⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp htT
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hA1sub ht1, hA2sub ht2⟩, hconf⟩, ht3⟩
    have hc1 := at_most_one_conflict_pair_of_two_contacts hOr hM hmax hR hI1R hI2R h12 hI1a hI2a
    calc B12.card ≤ (C12 ×ˢ A₃).card := Finset.card_le_card hsub
      _ = C12.card * A₃.card := Finset.card_product _ _
      _ ≤ 1 * 2 := Nat.mul_le_mul hc1 (le_of_eq hA3c)
      _ = 2 := by omega
  have hB13 : B13.card ≤ 2 := by
    let C13 := (privComps D F M I₁ ×ˢ privComps D F M I₃).filter
      fun pq => ¬ Disjoint (triArcs D pq.1) (triArcs D pq.2)
    let f : ((DirTri D × DirTri D) × DirTri D) → ((DirTri D × DirTri D) × DirTri D) :=
      fun t => ((t.1.1, t.2), t.1.2)
    have hinj : Set.InjOn f B13 := fun t₁ _ t₂ _ heq => by
      dsimp only [f] at heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨ha, hb⟩
      exact Prod.ext (Prod.ext ha h2) hb
    have hsub : B13.image f ⊆ C13 ×ˢ A₂ := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨htT, hconf⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp htT
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hA1sub ht1, hA3sub ht3⟩, hconf⟩, ht2⟩
    have hc1 := at_most_one_conflict_pair_of_two_contacts hOr hM hmax hR hI1R hI3R h13 hI1a hI3a
    calc B13.card = (B13.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (C13 ×ˢ A₂).card := Finset.card_le_card hsub
      _ = C13.card * A₂.card := Finset.card_product _ _
      _ ≤ 1 * 2 := Nat.mul_le_mul hc1 (le_of_eq hA2c)
      _ = 2 := by omega
  have hB23 : B23.card ≤ 2 := by
    let C23 := (privComps D F M I₂ ×ˢ privComps D F M I₃).filter
      fun pq => ¬ Disjoint (triArcs D pq.1) (triArcs D pq.2)
    let f : ((DirTri D × DirTri D) × DirTri D) → ((DirTri D × DirTri D) × DirTri D) :=
      fun t => ((t.1.2, t.2), t.1.1)
    have hinj : Set.InjOn f B23 := fun t₁ _ t₂ _ heq => by
      dsimp only [f] at heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨ha, hb⟩
      exact Prod.ext (Prod.ext h2 ha) hb
    have hsub : B23.image f ⊆ C23 ×ˢ A₁ := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨htT, hconf⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht12, ht3⟩ := Finset.mem_product.mp htT
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht12
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hA2sub ht2, hA3sub ht3⟩, hconf⟩, ht1⟩
    have hc1 := at_most_one_conflict_pair_of_two_contacts hOr hM hmax hR hI2R hI3R h23 hI2a hI3a
    calc B23.card = (B23.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (C23 ×ˢ A₁).card := Finset.card_le_card hsub
      _ = C23.card * A₁.card := Finset.card_product _ _
      _ ≤ 1 * 2 := Nat.mul_le_mul hc1 (le_of_eq hA1c)
      _ = 2 := by omega
  have hbad_lt : (B12 ∪ B13 ∪ B23).card < Triples.card := by
    have h1 := Finset.card_union_le (B12 ∪ B13) B23
    have h2 := Finset.card_union_le B12 B13
    omega
  obtain ⟨⟨⟨P₁, P₂⟩, P₃⟩, hgood⟩ :=
    Finset.sdiff_nonempty.mpr fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hbad_lt)
  obtain ⟨hmemT, hnotBad⟩ := Finset.mem_sdiff.mp hgood
  obtain ⟨hmem12, hP3A⟩ := Finset.mem_product.mp hmemT
  obtain ⟨hP1A, hP2A⟩ := Finset.mem_product.mp hmem12
  have hP1 := hA1sub hP1A; have hP2 := hA2sub hP2A; have hP3 := hA3sub hP3A
  have hd12 : Disjoint (triArcs D P₁) (triArcs D P₂) := by
    by_contra h; exact hnotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmemT, h⟩)))
  have hd13 : Disjoint (triArcs D P₁) (triArcs D P₃) := by
    by_contra h; exact hnotBad (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmemT, h⟩)))
  have hd23 : Disjoint (triArcs D P₂) (triArcs D P₃) := by
    by_contra h; exact hnotBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmemT, h⟩))
  have hdR1 := afterAnchors_disjoint_privComps hloc hR hI1R hI1a hP1
  have hdR2 := afterAnchors_disjoint_privComps hloc hR hI2R hI2a hP2
  have hdR3 := afterAnchors_disjoint_privComps hloc hR hI3R hI3a hP3
  let S : Finset (DirTri D) := {I₁, I₂, I₃}
  have hSM : S ⊆ M := Finset.insert_subset hI1M (Finset.insert_subset hI2M (Finset.singleton_subset_iff.mpr hI3M))
  have hP1c := (mem_privComps_iff_contacts_eq_singleton hI1M).mp hP1
  have hP2c := (mem_privComps_iff_contacts_eq_singleton hI2M).mp hP2
  have hP3c := (mem_privComps_iff_contacts_eq_singleton hI3M).mp hP3
  have hRinH : R ∈ exchangePool D F M S := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, hcon_eq.le⟩
  have hP1H : P₁ ∈ exchangePool D F M S := Finset.mem_filter.mpr ⟨hP1c.1, by rw [hP1c.2]; simp [S]⟩
  have hP2H : P₂ ∈ exchangePool D F M S := Finset.mem_filter.mpr ⟨hP2c.1, by rw [hP2c.2]; simp [S]⟩
  have hP3H : P₃ ∈ exchangePool D F M S := Finset.mem_filter.mpr ⟨hP3c.1, by rw [hP3c.2]; simp [S]⟩
  have hne_of_disj : ∀ {a b : DirTri D}, Disjoint (triArcs D a) (triArcs D b) → a ≠ b := by
    intro a b hd heq
    obtain ⟨e, he⟩ := triArcs_nonempty a
    exact Finset.disjoint_left.mp hd he (heq ▸ he)
  let X : Finset (DirTri D) := {R, P₁, P₂, P₃}
  have hXpack : IsTriPacking D (exchangePool D F M S) X := by
    refine ⟨Finset.insert_subset hRinH (Finset.insert_subset hP1H (Finset.insert_subset hP2H
      (Finset.singleton_subset_iff.mpr hP3H))), fun t₁ h1 t₂ h2 hne => ?_⟩
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | exact hdR1 | exact hdR2 | exact hdR3
                    | exact hdR1.symm | exact hdR2.symm | exact hdR3.symm
                    | exact hd12 | exact hd13 | exact hd23
                    | exact hd12.symm | exact hd13.symm | exact hd23.symm
  have hXcard : X.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_of_disj hdR1, hne_of_disj hdR2, hne_of_disj hdR3]),
        Finset.card_insert_of_notMem (by simp [hne_of_disj hd12, hne_of_disj hd13]),
        Finset.card_insert_of_notMem (by simp [hne_of_disj hd23]), Finset.card_singleton]
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := (card_le_nuSel hXpack).trans (nuSel_exchangePool_le hM hmax hSM)
  omega

/-- **Consequence 2 (`heavyTwoContact_uniqueInactiveArc`, Astra #128 §2):**
For a fixed inactive center `J`, all residual two-contact rows whose other contact is heavy use
at most **one** arc of `J`. -/
theorem heavyTwoContact_uniqueInactiveArc {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    {J : DirTri D} (hJi : J ∈ inactiveCenters D F M)
    {R S I K : DirTri D}
    (hR : R ∈ afterAnchors D F M) (hS : S ∈ afterAnchors D F M)
    (hIH : I ∈ heavyCenters D F M) (hKH : K ∈ heavyCenters D F M)
    (hRcon : contacts D M R = {J, I}) (hScon : contacts D M S = {J, K})
    {eR eS : Arc D}
    (heRR : eR ∈ triArcs D R) (heRJ : eR ∈ triArcs D J)
    (heSS : eS ∈ triArcs D S) (heSJ : eS ∈ triArcs D J) :
    eR = eS := by
  by_contra hene
  have hloc : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hM hmax 1
  have hJM : J ∈ M := (Finset.mem_filter.mp hJi).1
  have hIa := heavyCenters_subset_activeCenters D F M hIH
  have hKa := heavyCenters_subset_activeCenters D F M hKH
  have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
  have hKM : K ∈ M := (Finset.mem_filter.mp hKH).1
  have hJI : J ≠ I := fun h => (Finset.mem_filter.mp hJi).2 (h ▸ (Finset.mem_filter.mp hIa).2)
  have hJK : J ≠ K := fun h => (Finset.mem_filter.mp hJi).2 (h ▸ (Finset.mem_filter.mp hKa).2)
  have hRneJ : R ≠ J := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2 (h ▸ hJM)
  have hSneJ : S ≠ J := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hJM)
  have hdisjRS : Disjoint (triArcs D R) (triArcs D S) :=
    disjoint_of_distinct_shared_arcs hRneJ hSneJ hene
      (mem_triArcs.mp heRJ) (mem_triArcs.mp heRR) (mem_triArcs.mp heSJ) (mem_triArcs.mp heSS)
  have hne_of_disj : ∀ {a b : DirTri D}, Disjoint (triArcs D a) (triArcs D b) → a ≠ b := by
    intro a b hd heq; obtain ⟨e, he⟩ := triArcs_nonempty a; exact Finset.disjoint_left.mp hd he (heq ▸ he)
  have hIR : I ∈ contacts D M R := hRcon ▸ by simp
  have hKS : K ∈ contacts D M S := hScon ▸ by simp
  by_cases hIK : I = K
  · subst hIK
    obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hIa).2
    have hdRP := afterAnchors_disjoint_privComps hloc hR hIR hIa hP
    have hdSP := afterAnchors_disjoint_privComps hloc hS hKS hIa hP
    have hPcon := (mem_privComps_iff_contacts_eq_singleton hIM).mp hP
    let U : Finset (DirTri D) := {J, I}
    have hUM : U ⊆ M := Finset.insert_subset hJM (Finset.singleton_subset_iff.mpr hIM)
    let X : Finset (DirTri D) := {R, S, P}
    have hXpack : IsTriPacking D (exchangePool D F M U) X := by
      refine ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, hRcon.le⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, hScon.le⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hPcon.1, by rw [hPcon.2]; simp [U]⟩))),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | exact hdisjRS | exact hdisjRS.symm
                      | exact hdRP | exact hdRP.symm | exact hdSP | exact hdSP.symm
    have hXcard : X.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_of_disj hdisjRS, hne_of_disj hdRP]),
          Finset.card_insert_of_notMem (by simp [hne_of_disj hdSP]), Finset.card_singleton]
    have hle := (card_le_nuSel hXpack).trans (nuSel_exchangePool_le hM hmax hUM)
    rw [hXcard, Finset.card_pair hJI] at hle
    omega
  · -- Case `I ≠ K`:
    have hIK : I ≠ K := hIK
    -- Helper: at most one `P ∈ privComps A` can meet an outside row `W` whose contacts exclude `A` and have size 2.
    have hatMostOne : ∀ {A B W : DirTri D},
        A ∈ activeCenters D F M → B ∈ M → A ≠ B → A ≠ J → B ≠ J →
        contacts D M W = {J, B} → W ∉ M →
        ((privComps D F M A).filter fun P => ¬ Disjoint (triArcs D P) (triArcs D W)).card ≤ 1 := by
      intro A B W hAa hBM hAB hAJ hBJ hWcon hWnM
      have hAM : A ∈ M := (Finset.mem_filter.mp hAa).1
      obtain ⟨eW1, heW1W, heW1J⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp (hWcon ▸ Finset.mem_insert_self J {B})).2
      obtain ⟨eW2, heW2W, heW2B⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp (hWcon ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))).2
      have he12 : eW1 ≠ eW2 := fun h =>
        Finset.disjoint_left.mp (hM.2 J hJM B hBM hBJ.symm) heW1J (h ▸ heW2B)
      -- Every `P ∈ privComps A` meeting `W` must hit the unique third arc of `W` (since `P` avoids `J` and `B`)
      -- AND also contains `anchorArc A`, which lies in `A` hence differs from any arc of `W`!
      refine Finset.card_le_one.mpr fun P₁ h1 P₂ h2 => ?_
      obtain ⟨hP1, hnd1⟩ := Finset.mem_filter.mp h1
      obtain ⟨hP2, hnd2⟩ := Finset.mem_filter.mp h2
      obtain ⟨a₁, ha1P1, ha1W⟩ := Finset.not_disjoint_iff.mp hnd1
      obtain ⟨a₂, ha2P2, ha2W⟩ := Finset.not_disjoint_iff.mp hnd2
      have ha1_ne1 : a₁ ≠ eW1 := fun h =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hP1).2.2 J hJM hAJ.symm) ha1P1 (h ▸ heW1J)
      have ha1_ne2 : a₁ ≠ eW2 := fun h =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hP1).2.2 B hBM hAB.symm) ha1P1 (h ▸ heW2B)
      have ha2_ne1 : a₂ ≠ eW1 := fun h =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hP2).2.2 J hJM hAJ.symm) ha2P2 (h ▸ heW1J)
      have ha2_ne2 : a₂ ≠ eW2 := fun h =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hP2).2.2 B hBM hAB.symm) ha2P2 (h ▸ heW2B)
      have ha_eq : a₁ = a₂ := by
        have hrem : ((triArcs D W).erase eW1 |>.erase eW2).card = 1 := by
          have h1' : (triArcs D W).card = 3 := triArcs_card W
          have h2' : ((triArcs D W).erase eW1).card = 2 := by
            have := Finset.card_erase_add_one heW1W; omega
          have heW2_er : eW2 ∈ (triArcs D W).erase eW1 := Finset.mem_erase.mpr ⟨he12.symm, heW2W⟩
          have := Finset.card_erase_add_one heW2_er; omega
        exact Finset.card_le_one.mp (le_of_eq hrem)
          a₁ (Finset.mem_erase.mpr ⟨ha1_ne2, Finset.mem_erase.mpr ⟨ha1_ne1, ha1W⟩⟩)
          a₂ (Finset.mem_erase.mpr ⟨ha2_ne2, Finset.mem_erase.mpr ⟨ha2_ne1, ha2W⟩⟩)
      subst ha_eq
      have hne_anch : a₁ ≠ anchorArc D F M A := fun h => by
        have hA_in : A ∈ contacts D M W := mem_contacts.mpr ⟨hAM, Finset.not_disjoint_iff.mpr
          ⟨a₁, ha1W, h ▸ mem_triArcs.mpr (anchorArc_spec hloc hAa).1⟩⟩
        rw [hWcon, Finset.mem_insert, Finset.mem_singleton] at hA_in
        rcases hA_in with h1' | h2'
        · exact hAJ h1'
        · exact hAB h2'
      exact dirTri_unique_of_two_arcs_general hne_anch
        (mem_triArcs.mp ha1P1) ((anchorArc_spec hloc hAa).2 P₁ hP1)
        (mem_triArcs.mp ha2P2) ((anchorArc_spec hloc hAa).2 P₂ hP2)
    -- Subclaim B: Cannot simultaneously have `P' ∈ privComps I` meeting `S` AND `Q' ∈ privComps K` meeting `R`!
    have hnot_both : ¬ ((∃ P' ∈ privComps D F M I, ¬ Disjoint (triArcs D P') (triArcs D S)) ∧
        (∃ Q' ∈ privComps D F M K, ¬ Disjoint (triArcs D Q') (triArcs D R))) := by
      rintro ⟨⟨P', hP', hP'S⟩, ⟨Q', hQ', hQ'R⟩⟩
      -- Helper for the ordered direction `e1.2 = e2.1` on `J`:
      have h5cycle : ∀ {W₁ W₂ A B PA PB : DirTri D} {e1 e2 : Arc D},
          W₁ ∈ afterAnchors D F M → W₂ ∈ afterAnchors D F M →
          A ∈ activeCenters D F M → B ∈ activeCenters D F M →
          A ≠ B → A ≠ J → B ≠ J →
          contacts D M W₁ = {J, A} → contacts D M W₂ = {J, B} →
          Disjoint (triArcs D W₁) (triArcs D W₂) →
          triHasArc D J e1 → triHasArc D W₁ e1 →
          triHasArc D J e2 → triHasArc D W₂ e2 →
          e1.1.2 = e2.1.1 →
          PA ∈ privComps D F M A → ¬ Disjoint (triArcs D PA) (triArcs D W₂) →
          PB ∈ privComps D F M B → ¬ Disjoint (triArcs D PB) (triArcs D W₁) →
          False := by
        intro W₁ W₂ A B PA PB e1 e2 hW1 hW2 hAa hBa hAB hAJ hBJ hW1c hW2c hdisjW
          he1J he1W1 he2J he2W2 hseq hPA hPAW2 hPB hPBW1
        have hAM : A ∈ M := (Finset.mem_filter.mp hAa).1
        have hBM : B ∈ M := (Finset.mem_filter.mp hBa).1
        rcases e1 with ⟨⟨u, v⟩, huv⟩
        rcases e2 with ⟨⟨v', w⟩, hv'w⟩
        dsimp only at hseq; subst v'
        obtain ⟨w', _, _, _, hvw', hw'u, hJarcs⟩ := dirTri_third_vertex he1J
        have hw_eq : w = w' := by
          rcases (hJarcs ⟨(v, w), hv'w⟩).mp he2J with h | h | h
          · exact (D.loopless _ ((Prod.mk.inj h).1 ▸ huv)).elim
          · exact (Prod.mk.inj h).2
          · exact (D.loopless _ ((Prod.mk.inj h).1 ▸ hvw')).elim
        subst hw_eq
        obtain ⟨p, _, _, _, hvp, hpu, hW1arcs⟩ := dirTri_third_vertex he1W1
        obtain ⟨q, _, _, _, hwq, hqv, hW2arcs⟩ := dirTri_third_vertex he2W2
        -- Cycle 1: `(J, W₁, W₂, A, PA)`
        obtain ⟨aA, haAW1, haAA⟩ := Finset.not_disjoint_iff.mp
          (mem_contacts.mp (hW1c ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self A))).2
        have haA_ne : aA.1 ≠ (u, v) := fun h =>
          Finset.disjoint_left.mp (hM.2 A hAM J hJM hAJ) haAA
            (by have : aA = ⟨(u, v), huv⟩ := Subtype.ext h; exact this ▸ mem_triArcs.mpr he1J)
        obtain ⟨aPA, haPAP, haPAW2⟩ := Finset.not_disjoint_iff.mp hPAW2
        have haPA_ne : aPA.1 ≠ (v, w) := fun h =>
          Finset.disjoint_left.mp ((Finset.mem_filter.mp hPA).2.2 J hJM hAJ.symm) haPAP
            (by have : aPA = ⟨(v, w), hv'w⟩ := Subtype.ext h; exact this ▸ mem_triArcs.mpr he2J)
        have hA_disj_W2 : Disjoint (triArcs D A) (triArcs D W₂) := by
          by_contra hnd
          have hmem : A ∈ contacts D M W₂ := mem_contacts.mpr ⟨hAM, fun hd => hnd hd.symm⟩
          rw [hW2c, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> [exact hAJ h; exact hAB h]
        have hPA_disj_W1 : Disjoint (triArcs D PA) (triArcs D W₁) :=
          (afterAnchors_disjoint_privComps hloc hW1 (hW1c ▸ by simp) hAa hPA).symm
        have hA_conf_PA : ¬ Disjoint (triArcs D A) (triArcs D PA) :=
          Finset.not_disjoint_iff.mpr ⟨anchorArc D F M A,
            mem_triArcs.mpr (anchorArc_spec hloc hAa).1,
            mem_triArcs.mpr ((anchorArc_spec hloc hAa).2 PA hPA)⟩
        have hc1 := private_pair_forced_coordinates hOr huv hvw' hw'u hvp hpu hwq hqv
          hJarcs hW1arcs hW2arcs hdisjW
          (mem_triArcs.mp haAW1) haA_ne (mem_triArcs.mp haAA)
          (mem_triArcs.mp haPAW2) haPA_ne (mem_triArcs.mp haPAP)
          hA_disj_W2 hPA_disj_W1 hA_conf_PA
        -- Cycle 2: `(J, W₁, W₂, PB, B)`
        obtain ⟨aPB, haPBP, haPBW1⟩ := Finset.not_disjoint_iff.mp hPBW1
        have haPB_ne : aPB.1 ≠ (u, v) := fun h =>
          Finset.disjoint_left.mp ((Finset.mem_filter.mp hPB).2.2 J hJM hBJ.symm) haPBP
            (by have : aPB = ⟨(u, v), huv⟩ := Subtype.ext h; exact this ▸ mem_triArcs.mpr he1J)
        obtain ⟨aB, haBW2, haBB⟩ := Finset.not_disjoint_iff.mp
          (mem_contacts.mp (hW2c ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))).2
        have haB_ne : aB.1 ≠ (v, w) := fun h =>
          Finset.disjoint_left.mp (hM.2 B hBM J hJM hBJ) haBB
            (by have : aB = ⟨(v, w), hv'w⟩ := Subtype.ext h; exact this ▸ mem_triArcs.mpr he2J)
        have hPB_disj_W2 : Disjoint (triArcs D PB) (triArcs D W₂) :=
          (afterAnchors_disjoint_privComps hloc hW2 (hW2c ▸ by simp) hBa hPB).symm
        have hB_disj_W1 : Disjoint (triArcs D B) (triArcs D W₁) := by
          by_contra hnd
          have hmem : B ∈ contacts D M W₁ := mem_contacts.mpr ⟨hBM, fun hd => hnd hd.symm⟩
          rw [hW1c, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> [exact hBJ h; exact hAB h.symm]
        have hPB_conf_B : ¬ Disjoint (triArcs D PB) (triArcs D B) :=
          Finset.not_disjoint_iff.mpr ⟨anchorArc D F M B,
            mem_triArcs.mpr ((anchorArc_spec hloc hBa).2 PB hPB),
            mem_triArcs.mpr (anchorArc_spec hloc hBa).1⟩
        have hc2 := private_pair_forced_coordinates hOr huv hvw' hw'u hvp hpu hwq hqv
          hJarcs hW1arcs hW2arcs hdisjW
          (mem_triArcs.mp haPBW1) haPB_ne (mem_triArcs.mp haPBP)
          (mem_triArcs.mp haBW2) haB_ne (mem_triArcs.mp haBB)
          hPB_disj_W2 hB_disj_W1 hPB_conf_B
        -- Both `A` and `PB` have identical arcs `(p, u), (u, q), (q, p)`, so `A = PB`, contradicting `A ∈ M` and `PB ∉ M`!
        have hA_eq_PB : A = PB :=
          dirTri_eq_of_triHasArc_iff fun e => (hc1.2.2.2.1 e).trans (hc2.2.2.2.1 e).symm
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hPB).1).2 (hA_eq_PB ▸ hAM)
      rcases dirTri_arcs_consecutive hene (mem_triArcs.mp heRJ) (mem_triArcs.mp heSJ) with hseq | hseq
      · exact h5cycle hR hS hIa hKa hIK hJI.symm hJK.symm hRcon hScon hdisjRS
          (mem_triArcs.mp heRJ) (mem_triArcs.mp heRR) (mem_triArcs.mp heSJ) (mem_triArcs.mp heSS)
          hseq hP' hP'S hQ' hQ'R
      · exact h5cycle hS hR hKa hIa hIK.symm hJK.symm hJI.symm hScon hRcon hdisjRS.symm
          (mem_triArcs.mp heSJ) (mem_triArcs.mp heSS) (mem_triArcs.mp heRJ) (mem_triArcs.mp heRR)
          hseq hQ' hQ'R hP' hP'S
    -- Now pick disjoint `P ∈ privComps I` (avoiding `S`) and `Q ∈ privComps K` (avoiding `R`)!
    have hexPQ : ∃ P ∈ privComps D F M I, ∃ Q ∈ privComps D F M K,
        Disjoint (triArcs D P) (triArcs D S) ∧ Disjoint (triArcs D Q) (triArcs D R) ∧
        Disjoint (triArcs D P) (triArcs D Q) := by
      have hSneM : S ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2
      have hRneM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2
      by_cases hIall : ∀ P ∈ privComps D F M I, Disjoint (triArcs D P) (triArcs D S)
      · -- At most 1 member of `privComps K` hits `R`, while `|privComps K| ≥ 2`, so some `Q` avoids `R`.
        have hbadK := hatMostOne hKa hIM hIK.symm hJK.symm hJI.symm hRcon hRneM
        have hKge2 : 2 ≤ (privComps D F M K).card := (Finset.mem_filter.mp hKH).2
        have hgoodK_ne : ((privComps D F M K).filter fun Q => Disjoint (triArcs D Q) (triArcs D R)).Nonempty := by
          have hsp := Finset.card_filter_add_card_filter_not (s := privComps D F M K)
            (p := fun Q => Disjoint (triArcs D Q) (triArcs D R))
          exact Finset.card_pos.mp (by omega)
        obtain ⟨Q, hQfilt⟩ := hgoodK_ne
        obtain ⟨hQ, hQR⟩ := Finset.mem_filter.mp hQfilt
        have hInotBl : I ∉ blockedActives D F M K Q := fun hbl => by
          have h1 := (Finset.mem_filter.mp (blockedActives_subset_singleCompCenters hloc hKa hQ hbl)).2
          have h2 := (Finset.mem_filter.mp hIH).2; omega
        have hexP : ∃ P ∈ privComps D F M I, Disjoint (triArcs D Q) (triArcs D P) := by
          by_contra hno; push Not at hno
          exact hInotBl (Finset.mem_filter.mpr ⟨hIa, hIK, hno⟩)
        obtain ⟨P, hP, hQP⟩ := hexP
        exact ⟨P, hP, Q, hQ, hIall P hP, hQR, hQP.symm⟩
      · -- Some `P' ∈ privComps I` hits `S`, so by `hnot_both`, ALL `Q ∈ privComps K` avoid `R`!
        push Not at hIall
        have hKall : ∀ Q ∈ privComps D F M K, Disjoint (triArcs D Q) (triArcs D R) := by
          intro Q hQ
          by_contra hnd; exact hnot_both ⟨hIall, ⟨Q, hQ, hnd⟩⟩
        have hbadI := hatMostOne hIa hKM hIK hJI.symm hJK.symm hScon hSneM
        have hIge2 : 2 ≤ (privComps D F M I).card := (Finset.mem_filter.mp hIH).2
        have hgoodI_ne : ((privComps D F M I).filter fun P => Disjoint (triArcs D P) (triArcs D S)).Nonempty := by
          have hsp := Finset.card_filter_add_card_filter_not (s := privComps D F M I)
            (p := fun P => Disjoint (triArcs D P) (triArcs D S))
          exact Finset.card_pos.mp (by omega)
        obtain ⟨P, hPfilt⟩ := hgoodI_ne
        obtain ⟨hP, hPS⟩ := Finset.mem_filter.mp hPfilt
        have hKnotBl : K ∉ blockedActives D F M I P := fun hbl => by
          have h1 := (Finset.mem_filter.mp (blockedActives_subset_singleCompCenters hloc hIa hP hbl)).2
          have h2 := (Finset.mem_filter.mp hKH).2; omega
        have hexQ : ∃ Q ∈ privComps D F M K, Disjoint (triArcs D P) (triArcs D Q) := by
          by_contra hno; push Not at hno
          exact hKnotBl (Finset.mem_filter.mpr ⟨hKa, hIK.symm, hno⟩)
        obtain ⟨Q, hQ, hPQ⟩ := hexQ
        exact ⟨P, hP, Q, hQ, hPS, hKall Q hQ, hPQ⟩
    obtain ⟨P, hP, Q, hQ, hPS, hQR, hPQ⟩ := hexPQ
    have hRP := afterAnchors_disjoint_privComps hloc hR hIR hIa hP
    have hSQ := afterAnchors_disjoint_privComps hloc hS hKS hKa hQ
    have hPcon := (mem_privComps_iff_contacts_eq_singleton hIM).mp hP
    have hQcon := (mem_privComps_iff_contacts_eq_singleton hKM).mp hQ
    let U : Finset (DirTri D) := {J, I, K}
    have hUM : U ⊆ M := Finset.insert_subset hJM (Finset.insert_subset hIM (Finset.singleton_subset_iff.mpr hKM))
    let X : Finset (DirTri D) := {R, S, P, Q}
    have hXpack : IsTriPacking D (exchangePool D F M U) X := by
      refine ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, by rw [hRcon]; simp [U]⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, by rw [hScon]; simp [U]⟩)
          (Finset.insert_subset (Finset.mem_filter.mpr ⟨hPcon.1, by rw [hPcon.2]; simp [U]⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hQcon.1, by rw [hQcon.2]; simp [U]⟩)))),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | exact hdisjRS | exact hdisjRS.symm
                      | exact hRP | exact hRP.symm | exact hQR | exact hQR.symm
                      | exact hPS | exact hPS.symm | exact hSQ | exact hSQ.symm
                      | exact hPQ | exact hPQ.symm
    have hXcard : X.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_of_disj hdisjRS, hne_of_disj hRP, hne_of_disj hQR.symm]),
          Finset.card_insert_of_notMem (by simp [hne_of_disj hPS.symm, hne_of_disj hSQ]),
          Finset.card_insert_of_notMem (by simp [hne_of_disj hPQ]), Finset.card_singleton]
    have hUcard : U.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hJI, hJK]), Finset.card_pair hIK]
    have hle := (card_le_nuSel hXpack).trans (nuSel_exchangePool_le hM hmax hUM)
    omega

/-- Core fractional packing bound parameterized by `a ∈ [0, 1]` bounding each heavy group's
net surplus `∑_{P ∈ P_I} y_P - y_I ≤ a`. Yields both the universal `5/3` bound (`a = 1`) and
the multiplicity-cap `d` bound (`a = (d - 2) / d`). -/
private lemma oriented_sel_frac_of_surplus_cap {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) {a : ℝ} (ha_nn : 0 ≤ a) (ha_le1 : a ≤ 1)
    (y : {t : DirTri D // t ∈ F} → ℝ)
    (hy : IsFracPacking (selectedMatrix D F) (fun _ => 1) y)
    (hsurp : ∀ (M : Finset (DirTri D)), IsTriPacking D F M → M.card = nuSel D F →
      ∀ I ∈ heavyCenters D F M,
        (∀ P ∈ privComps D F M I,
          (if hP : P ∈ F then y ⟨P, hP⟩ else 0) ≤ (if hI : I ∈ F then y ⟨I, hI⟩ else 0)) →
        (∑ P ∈ privComps D F M I, if hP : P ∈ F then y ⟨P, hP⟩ else 0) -
          (if hI : I ∈ F then y ⟨I, hI⟩ else 0) ≤ a) :
    (2 + a) * (2 * (∑ t : {t : DirTri D // t ∈ F}, y t) - 3 * (nuSel D F : ℝ)) ≤
      a * (nuSel D F : ℝ) := by
  let y0 : DirTri D → ℝ := fun T => if h : T ∈ F then y ⟨T, h⟩ else 0
  have hy0_nn : ∀ T : DirTri D, 0 ≤ y0 T := fun T => by
    dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
  have hY_eq : ∑ T ∈ F, y0 T = ∑ t : {t : DirTri D // t ∈ F}, y t := by
    rw [← Finset.sum_attach F y0]
    refine Finset.sum_congr rfl fun t _ => by simp [y0, t.2]
  let arcLoad (e : Arc D) : ℝ := ∑ T ∈ F.filter (fun T => triHasArc D T e), y0 T
  have harcLoad_le1 : ∀ e : Arc D, arcLoad e ≤ 1 := fun e => by
    have h1 := hy.2 e
    have heq : arcLoad e = ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t := by
      dsimp only [arcLoad]
      rw [Finset.sum_filter, ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [selectedMatrix, c3Matrix, y0, t.2, ↓reduceDIte]
      split_ifs <;> simp
    rw [heq]; simpa using h1
  -- Pick a maximum packing `M` maximizing total `y0`-weight `∑ I ∈ M, y0 I`.
  let MaxPacks := F.powerset.filter fun M => IsTriPacking D F M ∧ M.card = nuSel D F
  obtain ⟨M₀, hM₀, hM₀c⟩ := exists_max_triPacking D F
  have hMP_ne : MaxPacks.Nonempty :=
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₀.1, hM₀, hM₀c⟩⟩
  obtain ⟨M, hMmem, hMmax_y⟩ := MaxPacks.exists_max_image (fun P => ∑ I ∈ P, y0 I) hMP_ne
  obtain ⟨_, hM, hmax⟩ := Finset.mem_filter.mp hMmem
  have hloc : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hM hmax 1
  -- Swap optimality: `y0 P ≤ y0 I` for every private competitor `P ∈ privComps D F M I`.
  have hswap_le : ∀ I ∈ activeCenters D F M, ∀ P ∈ privComps D F M I, y0 P ≤ y0 I := by
    intro I hIa P hP
    have hIM : I ∈ M := (Finset.mem_filter.mp hIa).1
    obtain ⟨hPFM, _, hPother⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPF, hPnM⟩ := Finset.mem_sdiff.mp hPFM
    let M' := insert P (M.erase I)
    have hPnE : P ∉ M.erase I := fun h => hPnM (Finset.mem_erase.mp h).2
    have hM'pack : IsTriPacking D F M' := by
      refine ⟨Finset.insert_subset hPF ((Finset.erase_subset I M).trans hM.1),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [M', Finset.mem_insert, Finset.mem_erase] at h1 h2
      rcases h1 with rfl | ⟨h1ne, h1M⟩ <;> rcases h2 with rfl | ⟨h2ne, h2M⟩
      · exact (hne rfl).elim
      · exact hPother t₂ h2M h2ne
      · exact (hPother t₁ h1M h1ne).symm
      · exact hM.2 t₁ h1M t₂ h2M hne
    have hM'card : M'.card = nuSel D F := by
      dsimp only [M']
      rw [Finset.card_insert_of_notMem hPnE, Finset.card_erase_of_mem hIM]
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨I, hIM⟩
      omega
    have hle := hMmax_y M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'pack.1, hM'pack, hM'card⟩)
    rw [Finset.sum_insert hPnE] at hle
    have hMsum := Finset.add_sum_erase M y0 hIM
    linarith
  -- Partition `F` into `M`, `Priv`, `R2`, `R3`.
  let Priv := (activeCenters D F M).biUnion (privComps D F M)
  let R2 := (F \ M).filter fun R => (contacts D M R).card = 2
  let R3 := (F \ M).filter fun R => (contacts D M R).card = 3
  have hPriv_eq : Priv = (F \ M).filter fun R => (contacts D M R).card = 1 := by
    ext R
    simp only [Priv, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨I, hIa, hP⟩
      have hIM := (Finset.mem_filter.mp hIa).1
      obtain ⟨hRFM, hcon⟩ := (mem_privComps_iff_contacts_eq_singleton hIM).mp hP
      exact ⟨hRFM, by rw [hcon, Finset.card_singleton]⟩
    · rintro ⟨hRFM, hcard1⟩
      obtain ⟨I, hcon⟩ := Finset.card_eq_one.mp hcard1
      have hIM : I ∈ M := (mem_contacts.mp (hcon ▸ Finset.mem_singleton_self I)).1
      have hRP : R ∈ privComps D F M I := (mem_privComps_iff_contacts_eq_singleton hIM).mpr ⟨hRFM, hcon⟩
      exact ⟨I, Finset.mem_filter.mpr ⟨hIM, ⟨R, hRP⟩⟩, hRP⟩
  have hPriv_disj : ((activeCenters D F M) : Set (DirTri D)).PairwiseDisjoint (privComps D F M) :=
    fun I hI J hJ hne => privComps_disjoint (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).1 hne
  -- Define summary quantities `Y, C, C_A, C_H, Q, W2, Z, U`.
  set Y : ℝ := ∑ T ∈ F, y0 T
  set C : ℝ := ∑ I ∈ M, y0 I
  set C_A : ℝ := ∑ I ∈ activeCenters D F M, y0 I
  set C_H : ℝ := ∑ I ∈ heavyCenters D F M, y0 I
  set Q : ℝ := ∑ I ∈ activeCenters D F M, ∑ P ∈ privComps D F M I, y0 P
  set W2 : ℝ := ∑ R ∈ R2, y0 R
  set Z : ℝ := ∑ R ∈ R3, y0 R
  set U : ℝ := ∑ I ∈ M, ∑ e ∈ triArcs D I, (1 - arcLoad e)
  have hQ_eq : Q = ∑ R ∈ Priv, y0 R := (Finset.sum_biUnion hPriv_disj).symm
  have hF_split : Y = C + Q + W2 + Z := by
    have hFM_split : ∑ R ∈ F \ M, y0 R = Q + W2 + Z := by
      have h12 : Disjoint Priv R2 := by
        rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h13 : Disjoint (Priv ∪ R2) R3 := by
        rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
        have h3 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · have := (Finset.mem_filter.mp ha).2; omega
        · have := (Finset.mem_filter.mp hb).2; omega
      have hunion : F \ M = (Priv ∪ R2) ∪ R3 := by
        ext R
        simp only [Finset.mem_union, hPriv_eq, R2, R3, Finset.mem_filter]
        constructor
        · intro hRFM
          have hpos : 1 ≤ (contacts D M R).card :=
            Finset.card_pos.mpr (contacts_nonempty_of_locallyExchangeMax hloc (Finset.mem_sdiff.mp hRFM).1)
          have hle3 : (contacts D M R).card ≤ 3 := contacts_card_le_three hM R
          have hcases : (contacts D M R).card = 1 ∨ (contacts D M R).card = 2 ∨ (contacts D M R).card = 3 := by omega
          rcases hcases with h | h | h
          · exact Or.inl (Or.inl ⟨hRFM, h⟩)
          · exact Or.inl (Or.inr ⟨hRFM, h⟩)
          · exact Or.inr ⟨hRFM, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      rw [hunion, Finset.sum_union h13, Finset.sum_union h12, hQ_eq]
    have hF_eq : Y = C + ∑ R ∈ F \ M, y0 R := by
      dsimp only [Y, C]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM.1]
    linarith
  -- Double-count incidences on the `3 * M.card` packed arcs `Msup := M.biUnion (triArcs D)`.
  let Msup : Finset (Arc D) := M.biUnion (triArcs D)
  have hM_disj_arcs : (M : Set (DirTri D)).PairwiseDisjoint (triArcs D) :=
    fun I hI J hJ hne => hM.2 I hI J hJ hne
  have hcard_inter_M : ∀ R ∈ F \ M, (triArcs D R ∩ Msup).card = (contacts D M R).card := by
    intro R hRFM
    have hRnM : R ∉ M := (Finset.mem_sdiff.mp hRFM).2
    have hex : ∀ e ∈ triArcs D R ∩ Msup, ∃ I ∈ contacts D M R, e ∈ triArcs D I := by
      intro e he
      obtain ⟨heR, heSup⟩ := Finset.mem_inter.mp he
      obtain ⟨I, hIM, heI⟩ := Finset.mem_biUnion.mp heSup
      exact ⟨I, mem_contacts.mpr ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e, heR, heI⟩⟩, heI⟩
    refine Finset.card_bij (fun e he => (hex e he).choose) (fun e he => (hex e he).choose_spec.1)
      (fun e₁ h1 e₂ h2 heq => ?_) (fun I hI => ?_)
    · by_contra hne
      set I := (hex e₁ h1).choose
      have hRneI : R ≠ I := fun h => hRnM (h ▸ (mem_contacts.mp (hex e₁ h1).choose_spec.1).1)
      exact hRneI (dirTri_unique_of_two_arcs_general hne
        (mem_triArcs.mp (Finset.mem_inter.mp h1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2).1)
        (mem_triArcs.mp (hex e₁ h1).choose_spec.2) (mem_triArcs.mp (heq ▸ (hex e₂ h2).choose_spec.2)))
    · obtain ⟨hIM, hnd⟩ := mem_contacts.mp hI
      obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hnd
      have he_in : e ∈ triArcs D R ∩ Msup := Finset.mem_inter.mpr ⟨heR, Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩⟩
      refine ⟨e, he_in, ?_⟩
      set I' := (hex e he_in).choose
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 I' (mem_contacts.mp (hex e he_in).choose_spec.1).1 I hIM hne)
        (hex e he_in).choose_spec.2 heI
  -- Incidence identity: `2 * Y - 3 * M.card = Q - C - Z - U`.
  have hS0_id : 2 * Y - 3 * (M.card : ℝ) = Q - C - Z - U := by
    have hLHS : ∑ e ∈ Msup, arcLoad e = 3 * (M.card : ℝ) - U := by
      have hsum_bi : ∑ e ∈ Msup, arcLoad e = ∑ I ∈ M, ∑ e ∈ triArcs D I, arcLoad e :=
        Finset.sum_biUnion hM_disj_arcs
      rw [hsum_bi]
      have h3M : (3 * (M.card : ℝ)) = ∑ I ∈ M, ∑ _e ∈ triArcs D I, (1 : ℝ) := by
        simp [triArcs_card]; ring
      rw [h3M]; dsimp only [U]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hRHS : ∑ e ∈ Msup, arcLoad e = 3 * C + Q + 2 * W2 + 3 * Z := by
      have hswap : ∑ e ∈ Msup, arcLoad e = ∑ T ∈ F, ((triArcs D T ∩ Msup).card : ℝ) * y0 T := by
        dsimp only [arcLoad]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Msup.filter (fun e => triHasArc D T e) = triArcs D T ∩ Msup := by
          ext e; simp [Finset.mem_inter, mem_triArcs, and_comm]
        rw [hfilt]
      rw [hswap]
      have hsplitM : ∑ T ∈ F, ((triArcs D T ∩ Msup).card : ℝ) * y0 T =
          (∑ I ∈ M, ((triArcs D I ∩ Msup).card : ℝ) * y0 I) +
          (∑ R ∈ F \ M, ((triArcs D R ∩ Msup).card : ℝ) * y0 R) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM.1]
      rw [hsplitM]
      have hMterm : ∑ I ∈ M, ((triArcs D I ∩ Msup).card : ℝ) * y0 I = 3 * C := by
        dsimp only [C]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hIM => ?_
        have hsub : triArcs D I ⊆ Msup := Finset.subset_biUnion_of_mem (triArcs D) hIM
        rw [Finset.inter_eq_left.mpr hsub, triArcs_card I]; norm_num
      have hFMterm : ∑ R ∈ F \ M, ((triArcs D R ∩ Msup).card : ℝ) * y0 R = Q + 2 * W2 + 3 * Z := by
        have hrew : ∑ R ∈ F \ M, ((triArcs D R ∩ Msup).card : ℝ) * y0 R =
            ∑ R ∈ F \ M, ((contacts D M R).card : ℝ) * y0 R :=
          Finset.sum_congr rfl fun R hR => by rw [hcard_inter_M R hR]
        rw [hrew]
        have h12 : Disjoint Priv R2 := by
          rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have h13 : Disjoint (Priv ∪ R2) R3 := by
          rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
          have h3 := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with ha | hb
          · have := (Finset.mem_filter.mp ha).2; omega
          · have := (Finset.mem_filter.mp hb).2; omega
        have hunion : F \ M = (Priv ∪ R2) ∪ R3 := by
          ext R; simp only [Finset.mem_union, hPriv_eq, R2, R3, Finset.mem_filter]
          constructor
          · intro hRFM
            have hpos := Finset.card_pos.mpr (contacts_nonempty_of_locallyExchangeMax hloc (Finset.mem_sdiff.mp hRFM).1)
            have hle3 := contacts_card_le_three hM R
            have hc : (contacts D M R).card = 1 ∨ (contacts D M R).card = 2 ∨ (contacts D M R).card = 3 := by omega
            rcases hc with h | h | h
            · exact Or.inl (Or.inl ⟨hRFM, h⟩)
            · exact Or.inl (Or.inr ⟨hRFM, h⟩)
            · exact Or.inr ⟨hRFM, h⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        rw [hunion, Finset.sum_union h13, Finset.sum_union h12]
        have hP1 : ∑ R ∈ Priv, ((contacts D M R).card : ℝ) * y0 R = Q := by
          rw [hQ_eq]
          refine Finset.sum_congr rfl fun R hR => by
            rw [hPriv_eq] at hR; rw [(Finset.mem_filter.mp hR).2]; norm_num
        have hP2 : ∑ R ∈ R2, ((contacts D M R).card : ℝ) * y0 R = 2 * W2 := by
          dsimp only [W2]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_filter.mp hR).2]; norm_num
        have hP3 : ∑ R ∈ R3, ((contacts D M R).card : ℝ) * y0 R = 3 * Z := by
          dsimp only [Z]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_filter.mp hR).2]; norm_num
        rw [hP1, hP2, hP3]
      rw [hMterm, hFMterm]; ring
    linarith
  -- Surplus bound: `Q - C ≤ a * |heavyCenters|`, hence `S₀ ≤ a * H - Z`.
  let H : ℝ := ((heavyCenters D F M).card : ℝ)
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun e _ =>
    sub_nonneg.mpr (harcLoad_le1 e)
  have hQC_le : Q - C ≤ a * H := by
    have hQ_all : Q = ∑ I ∈ M, ∑ P ∈ privComps D F M I, y0 P := by
      dsimp only [Q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIM hnot => ?_
      have hemp : privComps D F M I = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
        hnot (Finset.mem_filter.mpr ⟨hIM, hne⟩)
      simp [hemp]
    rw [hQ_all]; dsimp only [C]
    rw [← Finset.sum_sub_distrib]
    calc ∑ I ∈ M, ((∑ P ∈ privComps D F M I, y0 P) - y0 I)
        ≤ ∑ I ∈ M, if I ∈ heavyCenters D F M then a else 0 := by
          refine Finset.sum_le_sum fun I hIM => ?_
          by_cases hIH : I ∈ heavyCenters D F M
          · rw [ite_eq_left hIH]
            have hIa := heavyCenters_subset_activeCenters D F M hIH
            exact hsurp M hM hmax I hIH fun P hP => hswap_le I hIa P hP
          · rw [ite_eq_right hIH]
            have hlt2 : (privComps D F M I).card ≤ 1 := by
              by_contra hge; exact hIH (Finset.mem_filter.mpr ⟨hIM, by omega⟩)
            by_cases hne : (privComps D F M I).Nonempty
            · have hcard1 : (privComps D F M I).card = 1 := by
                have := Finset.card_pos.mpr hne; omega
              obtain ⟨P, hPeq⟩ := Finset.card_eq_one.mp hcard1
              have hIa : I ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hIM, hne⟩
              have hle := hswap_le I hIa P (hPeq ▸ Finset.mem_singleton_self P)
              rw [hPeq, Finset.sum_singleton]; linarith
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
              linarith [hy0_nn I]
      _ = a * H := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfilt : M.filter (fun I => I ∈ heavyCenters D F M) = heavyCenters D F M := by
            ext I; simp [heavyCenters]
          rw [hfilt]
  -- Heavy non-anchor capacity bound: `2 * H ≤ 2 * C_H + U + D + (A - Q - C_A) + 2 * Z`.
  let NonAnch (I : DirTri D) : Finset (Arc D) := (triArcs D I).erase (anchorArc D F M I)
  let HNA : Finset (Arc D) := (heavyCenters D F M).biUnion NonAnch
  have hHNA_disj : ((heavyCenters D F M) : Set (DirTri D)).PairwiseDisjoint NonAnch :=
    fun I hI J hJ hne =>
      (hM.2 I (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).1
            J (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).1 hne).mono
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hHNA_card : (HNA.card : ℝ) = 2 * H := by
    have hnat : HNA.card = 2 * (heavyCenters D F M).card := by
      rw [Finset.card_biUnion hHNA_disj]
      have h2 : ∀ I ∈ heavyCenters D F M, (NonAnch I).card = 2 := fun I hI => by
        have hIa := heavyCenters_subset_activeCenters D F M hI
        have ha := mem_triArcs.mpr (anchorArc_spec hloc hIa).1
        have h3 := triArcs_card I
        have := Finset.card_erase_add_one ha
        dsimp only [NonAnch]; omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [H]; exact_mod_cast hnat
  have hHNA_sub_Msup : HNA ⊆ Msup := fun e he => by
    obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨I, (Finset.mem_filter.mp hIH).1, Finset.mem_of_mem_erase heI⟩
  have hHNA_disj_anch : Disjoint HNA (anchorsOnly D F M) := by
    rw [Finset.disjoint_left]
    intro e heH heA
    obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp heH
    obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp heA
    have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
    have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
    by_cases hIK : I = K
    · subst hIK; exact (Finset.mem_erase.mp heI).1 rfl
    · exact Finset.disjoint_left.mp (hM.2 I hIM K hKM hIK)
        (Finset.mem_of_mem_erase heI) (mem_triArcs.mpr (anchorArc_spec hloc hKa).1)
  have h2H_split : 2 * H = (∑ e ∈ HNA, (1 - arcLoad e)) + ∑ T ∈ F, ((triArcs D T ∩ HNA).card : ℝ) * y0 T := by
    have h1 : 2 * H = ∑ e ∈ HNA, ((1 - arcLoad e) + arcLoad e) := by
      simp [hHNA_card]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    dsimp only [arcLoad]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : HNA.filter (fun e => triHasArc D T e) = triArcs D T ∩ HNA := by
      ext e; simp [Finset.mem_inter, mem_triArcs, and_comm]
    rw [hfilt]
  have hunused_le : ∑ e ∈ HNA, (1 - arcLoad e) ≤ U := by
    have hUeq : U = ∑ e ∈ Msup, (1 - arcLoad e) := (Finset.sum_biUnion hM_disj_arcs).symm
    rw [hUeq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hHNA_sub_Msup fun e _ _ => sub_nonneg.mpr (harcLoad_le1 e)
  -- Bound each of the 4 parts of `∑ T ∈ F, |(triArcs T ∩ HNA)| * y0 T`:
  have hpart_M : ∑ I ∈ M, ((triArcs D I ∩ HNA).card : ℝ) * y0 I = 2 * C_H := by
    have heq : ∀ I ∈ M, ((triArcs D I ∩ HNA).card : ℝ) * y0 I =
        if I ∈ heavyCenters D F M then 2 * y0 I else 0 := by
      intro I hIM
      by_cases hIH : I ∈ heavyCenters D F M
      · rw [ite_eq_left hIH]
        have hinter : triArcs D I ∩ HNA = NonAnch I := by
          ext e
          simp only [Finset.mem_inter, HNA, Finset.mem_biUnion]
          constructor
          · rintro ⟨heI, K, hKH, heK⟩
            have hKM := (Finset.mem_filter.mp hKH).1
            by_cases hIK : I = K
            · subst hIK; exact heK
            · exact (Finset.disjoint_left.mp (hM.2 I hIM K hKM hIK) heI (Finset.mem_of_mem_erase heK)).elim
          · intro heI; exact ⟨Finset.mem_of_mem_erase heI, I, hIH, heI⟩
        have hIa := heavyCenters_subset_activeCenters D F M hIH
        have h2 : (NonAnch I).card = 2 := by
          have := Finset.card_erase_add_one (mem_triArcs.mpr (anchorArc_spec hloc hIa).1)
          have := triArcs_card I; dsimp only [NonAnch]; omega
        rw [hinter, h2]; norm_num
      · rw [ite_eq_right hIH]
        have hemp : triArcs D I ∩ HNA = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heI, heH⟩ := Finset.mem_inter.mp he
          obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp heH
          have hIK : I ≠ K := fun h => hIH (h ▸ hKH)
          exact Finset.disjoint_left.mp (hM.2 I hIM K (Finset.mem_filter.mp hKH).1 hIK)
            heI (Finset.mem_of_mem_erase heK)
        simp [hemp]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1; dsimp only [C_H]; congr 1; ext I; simp [heavyCenters]
  have hpart_Priv : ∑ R ∈ Priv, ((triArcs D R ∩ HNA).card : ℝ) * y0 R = 0 := by
    refine Finset.sum_eq_zero fun R hR => ?_
    obtain ⟨I, hIa, hRP⟩ := Finset.mem_biUnion.mp hR
    have hIM := (Finset.mem_filter.mp hIa).1
    have hRneI : R ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hRP).1).2 (h ▸ hIM)
    have hemp : triArcs D R ∩ HNA = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heR, heH⟩ := Finset.mem_inter.mp he
      obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp heH
      have hKM := (Finset.mem_filter.mp hKH).1
      by_cases hKI : K = I
      · subst hKI
        obtain ⟨hne_a, heK'⟩ := Finset.mem_erase.mp heK
        exact hRneI (dirTri_unique_of_two_arcs_general hne_a
          (mem_triArcs.mp heR) ((anchorArc_spec hloc hIa).2 R hRP)
          (mem_triArcs.mp heK') (anchorArc_spec hloc hIa).1)
      · exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hRP).2.2 K hKM hKI)
          heR (Finset.mem_of_mem_erase heK)
    simp [hemp]
  let R2_res := R2.filter fun R => R ∈ afterAnchors D F M
  let R2_anch := R2.filter fun R => R ∉ afterAnchors D F M
  have hpart_R2res : ∑ R ∈ R2_res, ((triArcs D R ∩ HNA).card : ℝ) * y0 R ≤
      ((inactiveCenters D F M).card : ℝ) := by
    let R2_resH := R2_res.filter fun R => (triArcs D R ∩ HNA).Nonempty
    -- Every `R ∈ R2_resH` has `|(triArcs R ∩ HNA)| = 1` and contacts a unique inactive center `J` and a heavy center `I`.
    have hR2resH_prop : ∀ R ∈ R2_resH,
        (triArcs D R ∩ HNA).card = 1 ∧
        ∃ J ∈ inactiveCenters D F M, ∃ I ∈ heavyCenters D F M, contacts D M R = {J, I} := by
      intro R hR
      obtain ⟨hRres, hne⟩ := Finset.mem_filter.mp hR
      obtain ⟨hR2, hRaa⟩ := Finset.mem_filter.mp hRres
      obtain ⟨hRFM, hcard2⟩ := Finset.mem_filter.mp hR2
      obtain ⟨e, he⟩ := hne
      obtain ⟨heR, heH⟩ := Finset.mem_inter.mp he
      obtain ⟨I, hIH, heI⟩ := Finset.mem_biUnion.mp heH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      have hIR : I ∈ contacts D M R := mem_contacts.mpr
        ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e, heR, Finset.mem_of_mem_erase heI⟩⟩
      obtain ⟨J, hJR, hJI⟩ : ∃ J ∈ contacts D M R, J ≠ I := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (contacts D M R).card)
        by_cases haI : a = I
        · exact ⟨b, hb, fun h => hab (haI.trans h.symm)⟩
        · exact ⟨a, ha, haI⟩
      have hcon_eq : contacts D M R = {J, I} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hJR (Finset.singleton_subset_iff.mpr hIR))
          (by rw [Finset.card_pair hJI, hcard2])).symm
      have hJM : J ∈ M := (mem_contacts.mp hJR).1
      have hJi : J ∈ inactiveCenters D F M := by
        by_contra hnot
        have hJa : J ∈ activeCenters D F M := by
          simp only [inactiveCenters, activeCenters, Finset.mem_filter] at hnot ⊢
          exact ⟨hJM, by tauto⟩
        have hallA : contacts D M R ⊆ activeCenters D F M := by
          rw [hcon_eq]
          exact Finset.insert_subset hJa (Finset.singleton_subset_iff.mpr (heavyCenters_subset_activeCenters D F M hIH))
        exact no_twoActive_residual_with_heavy hM hmax hRaa hcard2 hallA hIR hIH
      have hcard1 : (triArcs D R ∩ HNA).card = 1 := by
        refine le_antisymm ?_ (Finset.card_pos.mpr ⟨e, he⟩)
        refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
        obtain ⟨he1R, he1H⟩ := Finset.mem_inter.mp h1
        obtain ⟨he2R, he2H⟩ := Finset.mem_inter.mp h2
        obtain ⟨K₁, hK1H, he1K⟩ := Finset.mem_biUnion.mp he1H
        obtain ⟨K₂, hK2H, he2K⟩ := Finset.mem_biUnion.mp he2H
        have hK1M := (Finset.mem_filter.mp hK1H).1
        have hK2M := (Finset.mem_filter.mp hK2H).1
        have hK1c : K₁ ∈ contacts D M R := mem_contacts.mpr
          ⟨hK1M, Finset.not_disjoint_iff.mpr ⟨e₁, he1R, Finset.mem_of_mem_erase he1K⟩⟩
        have hK2c : K₂ ∈ contacts D M R := mem_contacts.mpr
          ⟨hK2M, Finset.not_disjoint_iff.mpr ⟨e₂, he2R, Finset.mem_of_mem_erase he2K⟩⟩
        have hK1neJ : K₁ ≠ J := fun h => (Finset.mem_filter.mp hJi).2
          (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hK1H)).2)
        have hK2neJ : K₂ ≠ J := fun h => (Finset.mem_filter.mp hJi).2
          (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hK2H)).2)
        rw [hcon_eq, Finset.mem_insert, Finset.mem_singleton] at hK1c hK2c
        have hK1I : K₁ = I := hK1c.resolve_left hK1neJ
        have hK2I : K₂ = I := hK2c.resolve_left hK2neJ
        rw [hK1I] at he1K
        rw [hK2I] at he2K
        by_contra hne_e
        have hRneI : R ≠ I := fun h => (Finset.mem_sdiff.mp hRFM).2 (h ▸ hIM)
        exact hRneI (dirTri_unique_of_two_arcs_general hne_e
          (mem_triArcs.mp he1R) (mem_triArcs.mp he2R)
          (mem_triArcs.mp (Finset.mem_of_mem_erase he1K))
          (mem_triArcs.mp (Finset.mem_of_mem_erase he2K)))
      exact ⟨hcard1, J, hJi, I, hIH, hcon_eq⟩
    have hsum_eq : ∑ R ∈ R2_res, ((triArcs D R ∩ HNA).card : ℝ) * y0 R = ∑ R ∈ R2_resH, y0 R := by
      rw [← Finset.sum_filter_add_sum_filter_not R2_res (fun R => (triArcs D R ∩ HNA).Nonempty)]
      have hzero : ∑ R ∈ R2_res.filter (fun R => ¬ (triArcs D R ∩ HNA).Nonempty),
          ((triArcs D R ∩ HNA).card : ℝ) * y0 R = 0 :=
        Finset.sum_eq_zero fun R hR => by
          have hemp := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hR).2
          simp [hemp]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun R hR => by rw [(hR2resH_prop R hR).1]; norm_num
    rw [hsum_eq]
    let Bucket (J : DirTri D) : Finset (DirTri D) := R2_resH.filter fun R => J ∈ contacts D M R
    have hsub_b : R2_resH ⊆ (inactiveCenters D F M).biUnion Bucket := fun R hR => by
      obtain ⟨_, J, hJi, I, _, hcon⟩ := hR2resH_prop R hR
      exact Finset.mem_biUnion.mpr ⟨J, hJi, Finset.mem_filter.mpr ⟨hR, hcon ▸ by simp⟩⟩
    have hper_J : ∀ J ∈ inactiveCenters D F M, ∑ R ∈ Bucket J, y0 R ≤ 1 := by
      intro J hJi
      by_cases hBne : (Bucket J).Nonempty
      · obtain ⟨R₀, hR₀⟩ := hBne
        obtain ⟨hR₀H, hJR₀⟩ := Finset.mem_filter.mp hR₀
        obtain ⟨e₀, he0R, he0J⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJR₀).2
        obtain ⟨_, J₀, hJ0i, I₀, hI0H, hR0con⟩ := hR2resH_prop R₀ hR₀H
        have hJeq : J = J₀ := by
          rw [hR0con, Finset.mem_insert, Finset.mem_singleton] at hJR₀
          exact hJR₀.resolve_right fun h => (Finset.mem_filter.mp hJi).2
            (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hI0H)).2)
        subst hJeq
        have hsub_e0 : Bucket J ⊆ F.filter (fun T => triHasArc D T e₀) := fun S hS => by
          obtain ⟨hSH, hJS⟩ := Finset.mem_filter.mp hS
          obtain ⟨_, J₁, _, I₁, hI1H, hScon⟩ := hR2resH_prop S hSH
          have hJ1eq : J = J₁ := by
            rw [hScon, Finset.mem_insert, Finset.mem_singleton] at hJS
            exact hJS.resolve_right fun h => (Finset.mem_filter.mp hJi).2
              (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hI1H)).2)
          subst hJ1eq
          obtain ⟨eS, heSS, heSJ⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJS).2
          have heq := heavyTwoContact_uniqueInactiveArc hOr hM hmax hJi
            (Finset.mem_filter.mp (Finset.mem_filter.mp hR₀H).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hSH).1).2
            hI0H hI1H hR0con hScon he0R he0J heSS heSJ
          have hSF : S ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSH).1).1).1).1
          exact Finset.mem_filter.mpr ⟨hSF, mem_triArcs.mp (heq ▸ heSS)⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_e0 fun _ _ _ => hy0_nn _).trans (harcLoad_le1 e₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.sum_empty]; norm_num
    calc ∑ R ∈ R2_resH, y0 R
        ≤ ∑ R ∈ (inactiveCenters D F M).biUnion Bucket, y0 R :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ => hy0_nn _
      _ ≤ ∑ J ∈ inactiveCenters D F M, ∑ R ∈ Bucket J, y0 R := by
          -- Buckets are in fact pairwise disjoint since each `R ∈ R2_resH` has a unique inactive contact!
          have hdisjB : ((inactiveCenters D F M) : Set (DirTri D)).PairwiseDisjoint Bucket := by
            intro J₁ h1 J₂ h2 hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro R hR1 hR2
            obtain ⟨hRH, hJ1R⟩ := Finset.mem_filter.mp hR1
            obtain ⟨_, hJ2R⟩ := Finset.mem_filter.mp hR2
            obtain ⟨_, J₀, _, I₀, hI0H, hcon⟩ := hR2resH_prop R hRH
            rw [hcon, Finset.mem_insert, Finset.mem_singleton] at hJ1R hJ2R
            have h1' : J₁ = J₀ := hJ1R.resolve_right fun h =>
              (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
                (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hI0H)).2)
            have h2' : J₂ = J₀ := hJ2R.resolve_right fun h =>
              (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
                (h ▸ (Finset.mem_filter.mp (heavyCenters_subset_activeCenters D F M hI0H)).2)
            exact hne (h1'.trans h2'.symm)
          rw [Finset.sum_biUnion hdisjB]
      _ ≤ ∑ _J ∈ inactiveCenters D F M, (1 : ℝ) := Finset.sum_le_sum hper_J
      _ = ((inactiveCenters D F M).card : ℝ) := by simp
  have hpart_R2anch : ∑ R ∈ R2_anch, ((triArcs D R ∩ HNA).card : ℝ) * y0 R ≤
      ((activeCenters D F M).card : ℝ) - Q - C_A := by
    -- Every `R ∈ R2_anch` hits at least one active anchor `anchorArc K` and at most one arc in `HNA`.
    have hcard_le1 : ∀ R ∈ R2_anch, (triArcs D R ∩ HNA).card ≤ 1 := by
      intro R hR
      obtain ⟨hR2, hnotA⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRFM, hcard2⟩ := Finset.mem_filter.mp hR2
      have hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M) := fun hd =>
        hnotA (Finset.mem_filter.mpr ⟨hRFM, hd⟩)
      obtain ⟨a, haR, haA⟩ := Finset.not_disjoint_iff.mp hhitA
      have haM : a ∈ Msup := by
        obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp haA
        exact Finset.mem_biUnion.mpr ⟨K, (Finset.mem_filter.mp hKa).1,
          mem_triArcs.mpr (anchorArc_spec hloc hKa).1⟩
      have ha_not : a ∉ triArcs D R ∩ HNA := fun h =>
        Finset.disjoint_left.mp hHNA_disj_anch (Finset.mem_inter.mp h).2 haA
      have hsub : triArcs D R ∩ HNA ⊆ (triArcs D R ∩ Msup).erase a := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ he),
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, hHNA_sub_Msup (Finset.mem_inter.mp he).2⟩⟩
      have hcardM := hcard_inter_M R hRFM
      have ha_inM : a ∈ triArcs D R ∩ Msup := Finset.mem_inter.mpr ⟨haR, haM⟩
      have := Finset.card_erase_add_one ha_inM
      have := Finset.card_le_card hsub
      omega
    have hle_sum : ∑ R ∈ R2_anch, ((triArcs D R ∩ HNA).card : ℝ) * y0 R ≤ ∑ R ∈ R2_anch, y0 R := by
      refine Finset.sum_le_sum fun R hR => ?_
      have h1 : ((triArcs D R ∩ HNA).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1 R hR
      nlinarith [hy0_nn R]
    let AnchHit (K : DirTri D) : Finset (DirTri D) :=
      R2_anch.filter fun R => triHasArc D R (anchorArc D F M K)
    have hsub_anch : R2_anch ⊆ (activeCenters D F M).biUnion AnchHit := fun R hR => by
      obtain ⟨hR2, hnotA⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRFM, _⟩ := Finset.mem_filter.mp hR2
      have hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M) := fun hd =>
        hnotA (Finset.mem_filter.mpr ⟨hRFM, hd⟩)
      obtain ⟨a, haR, haA⟩ := Finset.not_disjoint_iff.mp hhitA
      obtain ⟨K, hKa, rfl⟩ := Finset.mem_image.mp haA
      exact Finset.mem_biUnion.mpr ⟨K, hKa, Finset.mem_filter.mpr ⟨hR, mem_triArcs.mp haR⟩⟩
    have hper_K : ∀ K ∈ activeCenters D F M,
        ∑ R ∈ AnchHit K, y0 R ≤ 1 - y0 K - ∑ P ∈ privComps D F M K, y0 P := by
      intro K hKa
      have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
      let eK := anchorArc D F M K
      let AllK := F.filter fun T => triHasArc D T eK
      have hK_in : K ∈ AllK := Finset.mem_filter.mpr ⟨hM.1 hKM, (anchorArc_spec hloc hKa).1⟩
      have hP_sub : privComps D F M K ⊆ AllK := fun P hP =>
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1,
          (anchorArc_spec hloc hKa).2 P hP⟩
      have hA_sub : AnchHit K ⊆ AllK := fun R hR => by
        obtain ⟨hRa, htr⟩ := Finset.mem_filter.mp hR
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hRa).1).1).1, htr⟩
      have hK_notP : K ∉ privComps D F M K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hKM
      have hK_notA : K ∉ AnchHit K := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).2 hKM
      have hdisj_PA : Disjoint (privComps D F M K) (AnchHit K) := by
        rw [Finset.disjoint_left]; intro R hRP hRA
        have h1 := ((mem_privComps_iff_contacts_eq_singleton hKM).mp hRP).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hRA).1).1).2
        rw [h1, Finset.card_singleton] at h2; omega
      have hdisj_KPA : Disjoint (insert K (privComps D F M K)) (AnchHit K) := by
        rw [Finset.disjoint_insert_left]; exact ⟨hK_notA, hdisj_PA⟩
      have hunion_sub : insert K (privComps D F M K) ∪ AnchHit K ⊆ AllK :=
        Finset.union_subset (Finset.insert_subset hK_in hP_sub) hA_sub
      have hle_load := (Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun _ _ _ => hy0_nn _).trans
        (harcLoad_le1 eK)
      rw [Finset.sum_union hdisj_KPA, Finset.sum_insert hK_notP] at hle_load
      linarith
    have hsum_bi_le : ∑ R ∈ (activeCenters D F M).biUnion AnchHit, y0 R ≤
        ∑ K ∈ activeCenters D F M, ∑ R ∈ AnchHit K, y0 R := by
      induction (activeCenters D F M) using Finset.induction_on with
      | empty => simp
      | insert K s hK ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hK]
        have hu : ∑ R ∈ AnchHit K ∪ s.biUnion AnchHit, y0 R ≤
            (∑ R ∈ AnchHit K, y0 R) + ∑ R ∈ s.biUnion AnchHit, y0 R := by
          rw [← Finset.sum_union_inter]
          have hnn : 0 ≤ ∑ R ∈ AnchHit K ∩ s.biUnion AnchHit, y0 R :=
            Finset.sum_nonneg fun _ _ => hy0_nn _
          linarith
        linarith
    calc ∑ R ∈ R2_anch, ((triArcs D R ∩ HNA).card : ℝ) * y0 R
        ≤ ∑ R ∈ R2_anch, y0 R := hle_sum
      _ ≤ ∑ R ∈ (activeCenters D F M).biUnion AnchHit, y0 R :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_anch fun _ _ _ => hy0_nn _
      _ ≤ ∑ K ∈ activeCenters D F M, ∑ R ∈ AnchHit K, y0 R := hsum_bi_le
      _ ≤ ∑ K ∈ activeCenters D F M, (1 - y0 K - ∑ P ∈ privComps D F M K, y0 P) :=
          Finset.sum_le_sum hper_K
      _ = ((activeCenters D F M).card : ℝ) - Q - C_A := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          dsimp only [Q, C_A]; ring
  have hpart_R3 : ∑ R ∈ R3, ((triArcs D R ∩ HNA).card : ℝ) * y0 R ≤ 2 * Z := by
    dsimp only [Z]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR => ?_
    have hcard_le2 : (triArcs D R ∩ HNA).card ≤ 2 := by
      have hle3 : (triArcs D R ∩ HNA).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (triArcs_card R))
      by_contra hgt
      have hcard3 : (triArcs D R ∩ HNA).card = 3 := by omega
      have hsub_HNA : triArcs D R ⊆ HNA := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [triArcs_card R, hcard3])
        rw [← heq]; exact Finset.inter_subset_right
      obtain ⟨hRFM, hcon3⟩ := Finset.mem_filter.mp hR
      have hRaa : R ∈ afterAnchors D F M :=
        Finset.mem_filter.mpr ⟨hRFM, hHNA_disj_anch.mono_left hsub_HNA⟩
      have hallH : contacts D M R ⊆ heavyCenters D F M := by
        intro I hIR
        obtain ⟨hIM, hnd⟩ := mem_contacts.mp hIR
        obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hnd
        obtain ⟨K, hKH, heK⟩ := Finset.mem_biUnion.mp (hsub_HNA heR)
        have hIK : I = K := by
          by_contra hne
          exact Finset.disjoint_left.mp (hM.2 I hIM K (Finset.mem_filter.mp hKH).1 hne)
            heI (Finset.mem_of_mem_erase heK)
        exact hIK ▸ hKH
      exact no_threeHeavy_residual hOr hM hmax hRaa hcon3 hallH
    have hle2R : ((triArcs D R ∩ HNA).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
    exact mul_le_mul_of_nonneg_right hle2R (hy0_nn R)
  -- Stitch all parts of `2 * H` together!
  have h2H_le : 2 * H ≤ 2 * C_H + U + ((inactiveCenters D F M).card : ℝ) +
      (((activeCenters D F M).card : ℝ) - Q - C_A) + 2 * Z := by
    have hF_de : ∑ T ∈ F, ((triArcs D T ∩ HNA).card : ℝ) * y0 T =
        (∑ I ∈ M, ((triArcs D I ∩ HNA).card : ℝ) * y0 I) +
        (∑ R ∈ Priv, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R2_res, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R2_anch, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) +
        (∑ R ∈ R3, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) := by
      have h12 : Disjoint Priv R2 := by
        rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h13 : Disjoint (Priv ∪ R2) R3 := by
        rw [hPriv_eq, Finset.disjoint_left]; intro R h1 h2
        have h3 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · have := (Finset.mem_filter.mp ha).2; omega
        · have := (Finset.mem_filter.mp hb).2; omega
      have hunion : F \ M = (Priv ∪ R2) ∪ R3 := by
        ext R; simp only [Finset.mem_union, hPriv_eq, R2, R3, Finset.mem_filter]
        constructor
        · intro hRFM
          have hpos := Finset.card_pos.mpr (contacts_nonempty_of_locallyExchangeMax hloc (Finset.mem_sdiff.mp hRFM).1)
          have hle3 := contacts_card_le_three hM R
          have hc : (contacts D M R).card = 1 ∨ (contacts D M R).card = 2 ∨ (contacts D M R).card = 3 := by omega
          rcases hc with h | h | h
          · exact Or.inl (Or.inl ⟨hRFM, h⟩)
          · exact Or.inl (Or.inr ⟨hRFM, h⟩)
          · exact Or.inr ⟨hRFM, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hR2_sp : ∑ R ∈ R2, ((triArcs D R ∩ HNA).card : ℝ) * y0 R =
          (∑ R ∈ R2_res, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) +
          (∑ R ∈ R2_anch, ((triArcs D R ∩ HNA).card : ℝ) * y0 R) :=
        (Finset.sum_filter_add_sum_filter_not R2 (fun R => R ∈ afterAnchors D F M) _).symm
      rw [← Finset.union_sdiff_of_subset hM.1, Finset.sum_union Finset.disjoint_sdiff,
          hunion, Finset.sum_union h13, Finset.sum_union h12, hR2_sp]
      ring
    linarith
  -- Final linear combination: `(2 + a) * S₀ ≤ a * ν`.
  have hCH_le_CA : C_H ≤ C_A :=
    Finset.sum_le_sum_of_subset_of_nonneg (heavyCenters_subset_activeCenters D F M) fun _ _ _ => hy0_nn _
  have hCA_le_C : C_A ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hy0_nn _
  have hAD_eq : ((activeCenters D F M).card : ℝ) + ((inactiveCenters D F M).card : ℝ) = (M.card : ℝ) := by
    exact_mod_cast activeCenters_add_inactiveCenters D F M
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => hy0_nn _
  have hS0_b1 : 2 * Y - 3 * (M.card : ℝ) ≤ a * H - Z := by linarith
  have hS0_b2 : 2 * Y - 3 * (M.card : ℝ) ≤ (M.card : ℝ) - 2 * H + Z := by linarith
  have hcomb : (2 + a) * (2 * Y - 3 * (M.card : ℝ)) ≤ a * (M.card : ℝ) := by
    have h1 : 2 * (2 * Y - 3 * (M.card : ℝ)) ≤ 2 * (a * H - Z) := by linarith
    have h2 : a * (2 * Y - 3 * (M.card : ℝ)) ≤ a * ((M.card : ℝ) - 2 * H + Z) :=
      mul_le_mul_of_nonneg_left hS0_b2 ha_nn
    have h3 : (a - 2) * Z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hZ_nn
    nlinarith
  rw [← hY_eq, ← hmax]
  exact hcomb

/-- **Global Fractional Oriented `C₃`-Tuza (`3ν* ≤ 5ν`, zero multiplicity or width cap — Astra #128 §2):**
For EVERY finite oriented graph `D` and EVERY selected directed-triangle family `F`:
`tauStarSel D F = nuStarSel D F` and `3 * nuStarSel D F ≤ 5 * nuSel D F`. -/
theorem oriented_sel_frac_five_thirds {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) :
    tauStarSel D F = nuStarSel D F ∧ 3 * nuStarSel D F ≤ 5 * (nuSel D F : ℝ) := by
  refine ⟨tauStarSel_eq_nuStarSel D F, ?_⟩
  obtain ⟨_, y, _, hy, _, hy_eq, _⟩ := exists_opt_fracCover_and_packing (selectedMatrix D F)
    (fun t e => c3Matrix_zero_one D t.1 e) (fun t => c3Matrix_row_nonempty D t.1)
    (fun _ => 1) (fun _ => 1)
  have hsum_eq : ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F := by
    simpa [nuStarSel] using hy_eq
  have hmain := oriented_sel_frac_of_surplus_cap hOr F (a := 1) zero_le_one le_rfl y hy
    (fun M hM hmax I hIH _ => by
      have hloc := isLocallyExchangeMax_of_max hM hmax 1
      have hIa := heavyCenters_subset_activeCenters D F M hIH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      let eI := anchorArc D F M I
      have hload := hy.2 eI
      let y0 : DirTri D → ℝ := fun T => if h : T ∈ F then y ⟨T, h⟩ else 0
      have hy0_nn : ∀ T, 0 ≤ y0 T := fun T => by dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
      have hInotP : I ∉ privComps D F M I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hIM
      have hsub : insert I (privComps D F M I) ⊆ F.filter fun T => triHasArc D T eI :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hM.1 hIM, (anchorArc_spec hloc hIa).1⟩)
          (fun P hP => Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1, (anchorArc_spec hloc hIa).2 P hP⟩)
      have hle1 : y0 I + ∑ P ∈ privComps D F M I, y0 P ≤ 1 := by
        rw [← Finset.sum_insert hInotP]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := y0) hsub fun _ _ _ => hy0_nn _
        have h2 : ∑ T ∈ F.filter (fun T => triHasArc D T eI), y0 T =
            ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t eI : ℝ) * y t := by
          rw [Finset.sum_filter, ← Finset.sum_attach F]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [selectedMatrix, c3Matrix, y0, t.2, ↓reduceDIte]
          split_ifs <;> simp
        rw [h2] at h1
        simpa using h1.trans hload
      have hnnI := hy0_nn I
      change (∑ P ∈ privComps D F M I, y0 P) - y0 I ≤ 1
      linarith)
  rw [hsum_eq] at hmain
  linarith

/-- **Multiplicity-Cap Fractional Oriented `C₃`-Tuza (Astra #128 §2):**
For EVERY multiplicity cap `d ≥ 2`, EVERY finite oriented graph `D`, and EVERY selected family
`F` with `MultCap D F d`:
`((3 * d - 2 : ℕ) : ℝ) * nuStarSel D F ≤ ((5 * d - 4 : ℕ) : ℝ) * nuSel D F`. -/
theorem oriented_sel_frac_of_multCap {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} {d : ℕ} (hd : 2 ≤ d) (hmult : MultCap D F d) :
    ((3 * d - 2 : ℕ) : ℝ) * nuStarSel D F ≤ ((5 * d - 4 : ℕ) : ℝ) * (nuSel D F : ℝ) := by
  obtain ⟨_, y, _, hy, _, hy_eq, _⟩ := exists_opt_fracCover_and_packing (selectedMatrix D F)
    (fun t e => c3Matrix_zero_one D t.1 e) (fun t => c3Matrix_row_nonempty D t.1)
    (fun _ => 1) (fun _ => 1)
  have hsum_eq : ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F := by
    simpa [nuStarSel] using hy_eq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let a : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd_pos)
  have ha_le1 : a ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
  have hmain := oriented_sel_frac_of_surplus_cap hOr F ha_nn ha_le1 y hy
    (fun M hM hmax I hIH hswap => by
      have hloc := isLocallyExchangeMax_of_max hM hmax 1
      have hIa := heavyCenters_subset_activeCenters D F M hIH
      have hIM : I ∈ M := (Finset.mem_filter.mp hIH).1
      let eI := anchorArc D F M I
      let y0 : DirTri D → ℝ := fun T => if h : T ∈ F then y ⟨T, h⟩ else 0
      have hy0_nn : ∀ T, 0 ≤ y0 T := fun T => by dsimp only [y0]; split_ifs; exact hy.1 _; exact le_rfl
      have hInotP : I ∉ privComps D F M I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hIM
      have hsub : insert I (privComps D F M I) ⊆ F.filter fun T => triHasArc D T eI :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hM.1 hIM, (anchorArc_spec hloc hIa).1⟩)
          (fun P hP => Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1, (anchorArc_spec hloc hIa).2 P hP⟩)
      have hle1 : y0 I + ∑ P ∈ privComps D F M I, y0 P ≤ 1 := by
        rw [← Finset.sum_insert hInotP]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := y0) hsub fun _ _ _ => hy0_nn _
        have h2 : ∑ T ∈ F.filter (fun T => triHasArc D T eI), y0 T =
            ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t eI : ℝ) * y t := by
          rw [Finset.sum_filter, ← Finset.sum_attach F]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [selectedMatrix, c3Matrix, y0, t.2, ↓reduceDIte]
          split_ifs <;> simp
        rw [h2] at h1
        simpa using h1.trans (hy.2 eI)
      have hcard_le : (privComps D F M I).card + 1 ≤ d := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hInotP] at h1
        exact h1.trans (hmult eI)
      have hsum_le_d : ∑ P ∈ privComps D F M I, y0 P ≤ ((d : ℝ) - 1) * y0 I := by
        calc ∑ P ∈ privComps D F M I, y0 P
            ≤ ∑ _P ∈ privComps D F M I, y0 I := Finset.sum_le_sum fun P hP => hswap P hP
          _ = ((privComps D F M I).card : ℝ) * y0 I := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) - 1) * y0 I := by
              refine mul_le_mul_of_nonneg_right ?_ (hy0_nn I)
              have hc : ((privComps D F M I).card : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hcard_le
              linarith
      change (∑ P ∈ privComps D F M I, y0 P) - y0 I ≤ a
      dsimp only [a]
      rw [le_div_iff₀ hd_pos]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith)
  rw [hsum_eq] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain (le_of_lt hd_pos)
  have hcast1 : ((3 * d - 2 : ℕ) : ℝ) = 3 * (d : ℝ) - 2 := by
    have : 2 ≤ 3 * d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hcast2 : ((5 * d - 4 : ℕ) : ℝ) = 5 * (d : ℝ) - 4 := by
    have : 4 ≤ 5 * d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hcast1, hcast2]
  have hid : (2 + a) * (2 * nuStarSel D F - 3 * (nuSel D F : ℝ)) * (d : ℝ) =
      (3 * (d : ℝ) - 2) * (2 * nuStarSel D F - 3 * (nuSel D F : ℝ)) := by
    dsimp only [a]; field_simp [ne_of_gt hd_pos]; ring
  have hid2 : a * (nuSel D F : ℝ) * (d : ℝ) = ((d : ℝ) - 2) * (nuSel D F : ℝ) := by
    dsimp only [a]; field_simp [ne_of_gt hd_pos]
  rw [hid, hid2] at hmul
  linarith

/-- Specialization at multiplicity cap `d = 3`: `7 * nuStarSel D F ≤ 11 * nuSel D F`. -/
theorem oriented_sel_frac_multLeThree {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hmult : MultCap D F 3) :
    7 * nuStarSel D F ≤ 11 * (nuSel D F : ℝ) := by
  have h := oriented_sel_frac_of_multCap hOr (d := 3) (by omega) hmult
  norm_num at h
  exact h

end GlobalFractionalTuza

/-! ## Section 3: Bit-Threshold Cover Rounding, Exceptional Decomposition & Dense Estimate (§3, Eqs. (3)–(5)) -/

section RoundingAndDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Piecewise step weight `q40(w) ∈ {0, 12, 18, 21, 24, 30}` measuring `40 ×` the purchase
probability of an arc of fractional weight `w < 5/9` under the `(6, 3, 1)` bit-threshold scheme. -/
private noncomputable def q40 (w : ℝ) : ℝ :=
  if w ≤ 0 then 0
  else if w ≤ 1 / 9 then 12
  else if w ≤ 2 / 9 then 18
  else if w ≤ 3 / 9 then 21
  else if w ≤ 4 / 9 then 24
  else 30

/-- Elementary 3-weight bound: for `a, b, c ∈ [0, 5/9)` summing to `1`, `q40 a + q40 b + q40 c ≤ 72`. -/
private lemma q40_triple_le_72 {a b c : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha5 : a < 5 / 9) (hb5 : b < 5 / 9) (hc5 : c < 5 / 9)
    (hsum : a + b + c = 1) :
    q40 a + q40 b + q40 c ≤ 72 := by
  have hord : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x < 5 / 9 → y < 5 / 9 → z < 5 / 9 →
      z ≤ y → y ≤ x → x + y + z = 1 → q40 x + q40 y + q40 z ≤ 72 := by
    intro x y z hx0 hy0 hz0 hx5 hy5 hz5 hzy hyx hxyz
    have hq_le : ∀ t, q40 t ≤ 30 := fun t => by dsimp only [q40]; split_ifs <;> norm_num
    have hq_le24 : ∀ t, t ≤ 4 / 9 → q40 t ≤ 24 := fun t ht => by dsimp only [q40]; split_ifs <;> linarith
    have hq_le21 : ∀ t, t ≤ 3 / 9 → q40 t ≤ 21 := fun t ht => by dsimp only [q40]; split_ifs <;> linarith
    have hq_le18 : ∀ t, t ≤ 2 / 9 → q40 t ≤ 18 := fun t ht => by dsimp only [q40]; split_ifs <;> linarith
    have hq_le12 : ∀ t, t ≤ 1 / 9 → q40 t ≤ 12 := fun t ht => by dsimp only [q40]; split_ifs <;> linarith
    by_cases hx4 : x ≤ 4 / 9
    · linarith [hq_le24 x hx4, hq_le24 y (hyx.trans hx4), hq_le24 z (hzy.trans (hyx.trans hx4))]
    · push Not at hx4
      by_cases hy4 : 4 / 9 < y
      · have hz1 : z ≤ 1 / 9 := by linarith
        linarith [hq_le x, hq_le y, hq_le12 z hz1]
      · push Not at hy4
        by_cases hy3 : 3 / 9 < y
        · have hz2 : z ≤ 2 / 9 := by linarith
          linarith [hq_le x, hq_le24 y hy4, hq_le18 z hz2]
        · push Not at hy3
          linarith [hq_le x, hq_le21 y hy3, hq_le21 z (hzy.trans hy3)]
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;> rcases le_total a c with hac | hca
  · linarith [hord hc0 hb0 ha0 hc5 hb5 ha5 hab hbc (by linarith)]
  · linarith [hord hb0 ha0 hc0 hb5 ha5 hc5 hca hab (by linarith)]
  · linarith [hord hb0 hc0 ha0 hb5 hc5 ha5 hac hcb (by linarith)]
  · linarith [hord hb0 ha0 hc0 hb5 ha5 hc5 hca hab (by linarith)]
  · linarith [hord hc0 ha0 hb0 hc5 ha5 hb5 hba hac (by linarith)]
  · linarith [hord ha0 hc0 hb0 ha5 hc5 hb5 hbc hca (by linarith)]
  · linarith [hord hc0 ha0 hb0 hc5 ha5 hb5 hba hac (by linarith)]
  · linarith [hord ha0 hb0 hc0 ha5 hb5 hc5 hcb hba (by linarith)]

/-- Fair-bit two-coordinate fiber count: for distinct vertices `u ≠ v`, each of the 4 Boolean
value pairs `(b₁, b₂)` occurs in exactly `|V → Bool| / 4` colorings. -/
private lemma card_bool_two_coords {u v : V} (huv : u ≠ v) (b₁ b₂ : Bool) :
    4 * (Finset.univ.filter fun f : V → Bool => f u = b₁ ∧ f v = b₂).card =
      Fintype.card (V → Bool) := by
  let Fib (x y : Bool) : Finset (V → Bool) := Finset.univ.filter fun f => f u = x ∧ f v = y
  have heq : ∀ x y : Bool, (Fib x y).card = (Fib b₁ b₂).card := by
    intro x y
    let sw (f : V → Bool) : V → Bool :=
      fun z => if z = u then (if x = b₁ then f z else !f z)
               else if z = v then (if y = b₂ then f z else !f z)
               else f z
    have hinv : ∀ f, sw (sw f) = f := fun f => by
      funext z; dsimp only [sw]
      by_cases hzu : z = u
      · subst hzu; simp; split_ifs <;> simp
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]; split_ifs <;> simp
        · simp [hzu, hzv]
    refine Finset.card_bij (fun f _ => sw f)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hf).2
        dsimp only [sw]
        constructor
        · simp only [↓reduceIte, hu]; cases x <;> cases b₁ <;> simp
        · simp only [huv.symm, ↓reduceIte, hv]; cases y <;> cases b₂ <;> simp⟩)
      (fun f₁ _ f₂ _ h => by have := congrArg sw h; rwa [hinv, hinv] at this)
      (fun g hg => ⟨sw g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hg).2
        dsimp only [sw]
        constructor
        · simp only [↓reduceIte, hu]; cases x <;> cases b₁ <;> simp
        · simp only [huv.symm, ↓reduceIte, hv]; cases y <;> cases b₂ <;> simp⟩, hinv g⟩)
  have hpart : (Finset.univ : Finset (V → Bool)) =
      (Fib true true ∪ Fib true false) ∪ (Fib false true ∪ Fib false false) := by
    ext f; simp [Fib]
    cases f u <;> cases f v <;> simp
  have hd1 : Disjoint (Fib true true) (Fib true false) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; simp_all
  have hd2 : Disjoint (Fib false true) (Fib false false) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; simp_all
  have hd12 : Disjoint (Fib true true ∪ Fib true false) (Fib false true ∪ Fib false false) := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_union.mp h1 with ha | ha <;> rcases Finset.mem_union.mp h2 with hb | hb
    all_goals
      have hfu1 := (Finset.mem_filter.mp ha).2.1
      have hfu2 := (Finset.mem_filter.mp hb).2.1
      simp_all
  have htot : Fintype.card (V → Bool) =
      (Fib true true).card + (Fib true false).card + (Fib false true).card + (Fib false false).card := by
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd12,
        Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
  rw [htot, heq true true, heq true false, heq false true, heq false false]
  ring

/-- Exact identity equating the `(6, 3, 1)` threshold indicator sum to `q40 t`. -/
private lemma q40_eq_weighted_thresh (t : ℝ) :
    6 * ((if (4 : ℝ) / 9 < t then (1 : ℝ) else 0) + 2 * (if (0 : ℝ) / 9 < t then 1 else 0)) +
      3 * ((if (3 : ℝ) / 9 < t then (1 : ℝ) else 0) + 2 * (if (1 : ℝ) / 9 < t then 1 else 0)) +
      ((if (2 : ℝ) / 9 < t then (1 : ℝ) else 0) + 2 * (if (2 : ℝ) / 9 < t then 1 else 0)) = q40 t := by
  dsimp only [q40]
  by_cases h0 : t ≤ 0
  · rw [ite_eq_left h0, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    norm_num
  · rw [ite_eq_right h0]
    by_cases h1 : t ≤ 1 / 9
    · rw [ite_eq_left h1, ite_eq_right (by linarith), ite_eq_left (by linarith),
          ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      norm_num
    · rw [ite_eq_right h1]
      by_cases h2 : t ≤ 2 / 9
      · rw [ite_eq_left h2, ite_eq_right (by linarith), ite_eq_left (by linarith),
            ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith)]
        norm_num
      · rw [ite_eq_right h2]
        by_cases h3 : t ≤ 3 / 9
        · rw [ite_eq_left h3, ite_eq_right (by linarith), ite_eq_left (by linarith),
              ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
          norm_num
        · rw [ite_eq_right h3]
          by_cases h4 : t ≤ 4 / 9
          · rw [ite_eq_left h4, ite_eq_right (by linarith), ite_eq_left (by linarith),
                ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
            norm_num
          · rw [ite_eq_right h4, ite_eq_left (by linarith), ite_eq_left (by linarith),
                ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
            norm_num

/-- Fiber evaluation for a single arc `u → v` with weight `w < 5/9` under the `(b, c)` threshold rule. -/
private lemma bitThresh_arc_sum {u v : V} (huv : u ≠ v) {w : ℝ} (hw5 : w < 5 / 9) (b c : ℕ) :
    4 * (∑ f : V → Bool,
      if (if f u = true ∧ f v = false then (5 / 9 : ℝ) < w
          else if f u = false ∧ f v = true then (b : ℝ) / 9 < w
          else (c : ℝ) / 9 < w) then (1 : ℝ) else 0) =
      (Fintype.card (V → Bool) : ℝ) *
        ((if (b : ℝ) / 9 < w then (1 : ℝ) else 0) +
         2 * (if (c : ℝ) / 9 < w then (1 : ℝ) else 0)) := by
  have h5 : ¬ (5 / 9 : ℝ) < w := not_lt.mpr (le_of_lt hw5)
  let Fib (b₁ b₂ : Bool) : Finset (V → Bool) := Finset.univ.filter fun f => f u = b₁ ∧ f v = b₂
  have hFib : ∀ b₁ b₂ : Bool, 4 * ((Fib b₁ b₂).card : ℝ) = (Fintype.card (V → Bool) : ℝ) := by
    intro b₁ b₂; exact_mod_cast card_bool_two_coords huv b₁ b₂
  have hpart : (Finset.univ : Finset (V → Bool)) =
      (Fib true true ∪ Fib true false) ∪ (Fib false true ∪ Fib false false) := by
    ext f; simp only [Fib, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases f u <;> cases f v <;> simp
  have hd1 : Disjoint (Fib true true) (Fib true false) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
      rw [a] at b; exact Bool.noConfusion b
  have hd2 : Disjoint (Fib false true) (Fib false false) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
      rw [a] at b; exact Bool.noConfusion b
  have hd12 : Disjoint (Fib true true ∪ Fib true false) (Fib false true ∪ Fib false false) :=
    Finset.disjoint_left.mpr fun f h1 h2 => by
      have ha : f u = true := by
        rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hb : f u = false := by
        rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
      rw [ha] at hb; exact Bool.noConfusion hb
  let g (f : V → Bool) : ℝ :=
    if (if f u = true ∧ f v = false then (5 / 9 : ℝ) < w
        else if f u = false ∧ f v = true then (b : ℝ) / 9 < w
        else (c : ℝ) / 9 < w) then (1 : ℝ) else 0
  have hTT : ∑ f ∈ Fib true true, g f = ((Fib true true).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0) := by
    calc ∑ f ∈ Fib true true, g f
        = ∑ _f ∈ Fib true true, (if (c : ℝ) / 9 < w then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun f hf => by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2; simp [g, h1, h2]
      _ = ((Fib true true).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hTF : ∑ f ∈ Fib true false, g f = 0 :=
    Finset.sum_eq_zero fun f hf => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2; simp [g, h1, h2, h5]
  have hFT : ∑ f ∈ Fib false true, g f = ((Fib false true).card : ℝ) * (if (b : ℝ) / 9 < w then 1 else 0) := by
    calc ∑ f ∈ Fib false true, g f
        = ∑ _f ∈ Fib false true, (if (b : ℝ) / 9 < w then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun f hf => by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2; simp [g, h1, h2]
      _ = ((Fib false true).card : ℝ) * (if (b : ℝ) / 9 < w then 1 else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hFF : ∑ f ∈ Fib false false, g f = ((Fib false false).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0) := by
    calc ∑ f ∈ Fib false false, g f
        = ∑ _f ∈ Fib false false, (if (c : ℝ) / 9 < w then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun f hf => by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2; simp [g, h1, h2]
      _ = ((Fib false false).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsp : ∑ f : V → Bool, g f =
      (∑ f ∈ Fib true true, g f) + (∑ f ∈ Fib true false, g f) +
      (∑ f ∈ Fib false true, g f) + (∑ f ∈ Fib false false, g f) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd12, Finset.sum_union hd1, Finset.sum_union hd2]; ring
  change 4 * (∑ f : V → Bool, g f) = _
  rw [hsp, hTT, hTF, hFT, hFF]
  calc 4 * (((Fib true true).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0) + 0 +
            ((Fib false true).card : ℝ) * (if (b : ℝ) / 9 < w then 1 else 0) +
            ((Fib false false).card : ℝ) * (if (c : ℝ) / 9 < w then 1 else 0))
      = (4 * ((Fib true true).card : ℝ)) * (if (c : ℝ) / 9 < w then 1 else 0) +
        (4 * ((Fib false true).card : ℝ)) * (if (b : ℝ) / 9 < w then 1 else 0) +
        (4 * ((Fib false false).card : ℝ)) * (if (c : ℝ) / 9 < w then 1 else 0) := by ring
    _ = (Fintype.card (V → Bool) : ℝ) *
          ((if (b : ℝ) / 9 < w then (1 : ℝ) else 0) +
           2 * (if (c : ℝ) / 9 < w then (1 : ℝ) else 0)) := by
        rw [hFib true true, hFib false true, hFib false false]; ring

omit [DecidableEq V] in
/-- **Bit-Threshold Cover Rounding (Astra #128 §3, Eq. (3)):**
For EVERY finite digraph `D` and EVERY selected directed-triangle family `F`:
`5 * (tauSel D F : ℝ) ≤ 9 * tauStarSel D F`. -/
theorem oriented_sel_tau_le_nine_fifths_tauStar (D : Digraph V) (F : Finset (DirTri D)) :
    5 * (tauSel D F : ℝ) ≤ 9 * tauStarSel D F := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    obtain ⟨x, y, hx_cov, hy_pak, hx_eq, hy_eq, hdual⟩ := exists_opt_fracCover_and_packing
      (selectedMatrix D F) (fun t e => c3Matrix_zero_one D t.1 e) (fun t => c3Matrix_row_nonempty D t.1)
      (fun _ => 1) (fun _ => 1)
    have hsum_x : ∑ e : Arc D, x e = tauStarSel D F := by simpa [tauStarSel] using hx_eq
    have hsum_y : ∑ t : {t : DirTri D // t ∈ F}, y t = nuStarSel D F := by simpa [nuStarSel] using hy_eq
    have htau_eq_nu : tauStarSel D F = nuStarSel D F := hdual
    by_cases hbig : ∃ e₀ : Arc D, (5 / 9 : ℝ) ≤ x e₀
    · obtain ⟨e₀, he₀⟩ := hbig
      let F' := F.filter fun T => ¬ triHasArc D T e₀
      have hF'_lt : F'.card < F.card := by
        by_contra hge
        have hEqF : F' = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (not_lt.mp hge)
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
          have hrest : ∑ e ∈ Finset.univ.erase e₀, (1 : ℝ) * x' e = ∑ e ∈ Finset.univ.erase e₀, x e :=
            Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
          rw [hrest]; simp [x']
        have hbdd : BddBelow {v : ℝ | ∃ x : Arc D → ℝ,
            IsFracCover (selectedMatrix D F) (fun _ => 1) x ∧ ∑ e : Arc D, ((1 : ℕ) : ℝ) * x e = v} :=
          ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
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
        have hrest : ∑ e ∈ Finset.univ.erase e₀, ((1 : ℕ) : ℝ) * x' e = ∑ e ∈ Finset.univ.erase e₀, x e :=
          Finset.sum_congr rfl fun e he => by simp [x', (Finset.mem_erase.mp he).1]
        rw [hrest]; simp [x']
      have hbdd' : BddBelow {v : ℝ | ∃ u : Arc D → ℝ,
          IsFracCover (selectedMatrix D F') (fun _ => 1) u ∧ ∑ e : Arc D, ((1 : ℕ) : ℝ) * u e = v} :=
        ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
      have htauStar' : tauStarSel D F' ≤ tauStarSel D F - 5 / 9 := by
        have h1 : tauStarSel D F' ≤ ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e :=
          csInf_le hbdd' ⟨x', hx'_cov, rfl⟩
        linarith
      have hIH := ih F'.card (by omega) F' rfl
      have htauR : (tauSel D F : ℝ) ≤ 1 + (tauSel D F' : ℝ) := by exact_mod_cast htau_step
      linarith
    · -- Case 2: `∀ e, x e < 5 / 9`. Use the `(6, 3, 1)` bit-threshold scheme!
      push Not at hbig
      have ⟨hcs_row, hcs_col⟩ := frac_complementary_slackness hx_cov hy_pak (by linarith)
      let covOf (f : V → Bool) (b c : ℕ) : Finset (Arc D) :=
        Finset.univ.filter fun e : Arc D =>
          if f e.1.1 = true ∧ f e.1.2 = false then (5 / 9 : ℝ) < x e
          else if f e.1.1 = false ∧ f e.1.2 = true then (b : ℝ) / 9 < x e
          else (c : ℝ) / 9 < x e
      have hcov_valid : ∀ (f : V → Bool) (b c : ℕ), b + c = 4 → c ≤ 2 →
          IsTriCover D F (covOf f b c) := by
        intro f b c hbc hc2 T hTF
        let e1 : Arc D := ⟨(T.1.1, T.1.2.1), T.2.1⟩
        let e2 : Arc D := ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩
        let e3 : Arc D := ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩
        have h12 : e1 ≠ e2 := fun h => (dirTri_verts_ne T).1 (congrArg (fun a : Arc D => a.1.1) h)
        have h23 : e2 ≠ e3 := fun h => (dirTri_verts_ne T).2.1 (congrArg (fun a : Arc D => a.1.1) h)
        have h31 : e3 ≠ e1 := fun h => (dirTri_verts_ne T).2.2 (congrArg (fun a : Arc D => a.1.1) h)
        have hsum_T : 1 ≤ x e1 + x e2 + x e3 := by
          have hrow := hx_cov.2 ⟨T, hTF⟩
          have heq : ∑ e : Arc D, (selectedMatrix D F ⟨T, hTF⟩ e : ℝ) * x e = x e1 + x e2 + x e3 := by
            have htri : triArcs D T = {e1, e2, e3} := by
              ext e; simp [mem_triArcs, triHasArc, e1, e2, e3, Subtype.ext_iff]
            have hf : ∑ e : Arc D, (selectedMatrix D F ⟨T, hTF⟩ e : ℝ) * x e =
                ∑ e ∈ triArcs D T, x e := by
              have hfilt : (Finset.univ.filter fun e : Arc D => triHasArc D T e) = triArcs D T := by
                ext e; simp [mem_triArcs]
              rw [← hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp only [selectedMatrix, c3Matrix]; split_ifs <;> simp
            rw [hf, htri, Finset.sum_insert (by simp [h12, h31.symm]),
                Finset.sum_insert (by simp [h23]), Finset.sum_singleton]; ring
          simpa [heq] using hrow
        have hx1 := hbig e1; have hx2 := hbig e2; have hx3 := hbig e3
        have hbcR : (b : ℝ) + (c : ℝ) = 4 := by exact_mod_cast hbc
        have hc2R : (c : ℝ) ≤ 2 := by exact_mod_cast hc2
        by_contra hno
        push Not at hno
        have hn1 : e1 ∉ covOf f b c := fun h => hno e1 h (Or.inl rfl)
        have hn2 : e2 ∉ covOf f b c := fun h => hno e2 h (Or.inr (Or.inl rfl))
        have hn3 : e3 ∉ covOf f b c := fun h => hno e3 h (Or.inr (Or.inr rfl))
        simp only [covOf, Finset.mem_filter, Finset.mem_univ, true_and, e1, e2, e3] at hn1 hn2 hn3
        cases hf1 : f T.1.1 <;> cases hf2 : f T.1.2.1 <;> cases hf3 : f T.1.2.2 <;>
          simp [hf1, hf2, hf3] at hn1 hn2 hn3 <;> linarith
      have htau_avg : 10 * (Fintype.card (V → Bool) : ℝ) * (tauSel D F : ℝ) ≤
          ∑ f : V → Bool, (6 * ((covOf f 4 0).card : ℝ) + 3 * ((covOf f 3 1).card : ℝ) +
            ((covOf f 2 2).card : ℝ)) := by
        have hper : ∀ f : V → Bool, 10 * (tauSel D F : ℝ) ≤
            6 * ((covOf f 4 0).card : ℝ) + 3 * ((covOf f 3 1).card : ℝ) + ((covOf f 2 2).card : ℝ) := by
          intro f
          have h1 : (tauSel D F : ℝ) ≤ ((covOf f 4 0).card : ℝ) := by
            exact_mod_cast tauSel_le_card (hcov_valid f 4 0 (by omega) (by omega))
          have h2 : (tauSel D F : ℝ) ≤ ((covOf f 3 1).card : ℝ) := by
            exact_mod_cast tauSel_le_card (hcov_valid f 3 1 (by omega) (by omega))
          have h3 : (tauSel D F : ℝ) ≤ ((covOf f 2 2).card : ℝ) := by
            exact_mod_cast tauSel_le_card (hcov_valid f 2 2 (by omega) (by omega))
          linarith
        calc 10 * (Fintype.card (V → Bool) : ℝ) * (tauSel D F : ℝ)
            = ∑ _f : V → Bool, 10 * (tauSel D F : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ f : V → Bool, (6 * ((covOf f 4 0).card : ℝ) + 3 * ((covOf f 3 1).card : ℝ) +
                ((covOf f 2 2).card : ℝ)) := Finset.sum_le_sum fun f _ => hper f
      have hcard_sum : ∀ b c : ℕ,
          ∑ f : V → Bool, ((covOf f b c).card : ℝ) =
            ∑ e : Arc D, ∑ f : V → Bool, if e ∈ covOf f b c then (1 : ℝ) else 0 := by
        intro b c
        have hrew : ∀ f : V → Bool, ((covOf f b c).card : ℝ) =
            ∑ e : Arc D, if e ∈ covOf f b c then (1 : ℝ) else 0 := fun f => by simp
        simp_rw [hrew]; exact Finset.sum_comm
      have hper_arc : ∀ e : Arc D,
          4 * (6 * (∑ f : V → Bool, if e ∈ covOf f 4 0 then (1 : ℝ) else 0) +
               3 * (∑ f : V → Bool, if e ∈ covOf f 3 1 then (1 : ℝ) else 0) +
               (∑ f : V → Bool, if e ∈ covOf f 2 2 then (1 : ℝ) else 0)) =
            (Fintype.card (V → Bool) : ℝ) * q40 (x e) := by
        intro e
        have huv : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
        have hcnt : ∀ b c : ℕ,
            4 * (∑ f : V → Bool, if e ∈ covOf f b c then (1 : ℝ) else 0) =
              (Fintype.card (V → Bool) : ℝ) *
                ((if (b : ℝ) / 9 < x e then (1 : ℝ) else 0) +
                 2 * (if (c : ℝ) / 9 < x e then (1 : ℝ) else 0)) := fun b c => by
          simpa only [covOf, Finset.mem_filter, Finset.mem_univ, true_and] using
            bitThresh_arc_sum huv (hbig e) b c
        have h40 := hcnt 4 0; have h31 := hcnt 3 1; have h22 := hcnt 2 2
        calc 4 * (6 * (∑ f : V → Bool, if e ∈ covOf f 4 0 then (1 : ℝ) else 0) +
                  3 * (∑ f : V → Bool, if e ∈ covOf f 3 1 then (1 : ℝ) else 0) +
                  (∑ f : V → Bool, if e ∈ covOf f 2 2 then (1 : ℝ) else 0))
            = 6 * (4 * ∑ f : V → Bool, if e ∈ covOf f 4 0 then (1 : ℝ) else 0) +
              3 * (4 * ∑ f : V → Bool, if e ∈ covOf f 3 1 then (1 : ℝ) else 0) +
              (4 * ∑ f : V → Bool, if e ∈ covOf f 2 2 then (1 : ℝ) else 0) := by ring
          _ = (Fintype.card (V → Bool) : ℝ) *
                (6 * ((if (4 : ℝ) / 9 < x e then (1 : ℝ) else 0) + 2 * (if (0 : ℝ) / 9 < x e then 1 else 0)) +
                 3 * ((if (3 : ℝ) / 9 < x e then (1 : ℝ) else 0) + 2 * (if (1 : ℝ) / 9 < x e then 1 else 0)) +
                 ((if (2 : ℝ) / 9 < x e then (1 : ℝ) else 0) + 2 * (if (2 : ℝ) / 9 < x e then 1 else 0))) := by
              rw [h40, h31, h22]; push_cast; ring
          _ = (Fintype.card (V → Bool) : ℝ) * q40 (x e) := by rw [q40_eq_weighted_thresh]
      have h40_le : 40 * (tauSel D F : ℝ) ≤ ∑ e : Arc D, q40 (x e) := by
        have hposB : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
          exact_mod_cast (Fintype.card_pos (α := V → Bool))
        have hmul4 : (Fintype.card (V → Bool) : ℝ) * (40 * (tauSel D F : ℝ)) ≤
            (Fintype.card (V → Bool) : ℝ) * (∑ e : Arc D, q40 (x e)) := by
          have hsum_eq : 4 * ∑ f : V → Bool, (6 * ((covOf f 4 0).card : ℝ) +
              3 * ((covOf f 3 1).card : ℝ) + ((covOf f 2 2).card : ℝ)) =
              (Fintype.card (V → Bool) : ℝ) * (∑ e : Arc D, q40 (x e)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hcard_sum 4 0, hcard_sum 3 1, hcard_sum 2 2,
                Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => hper_arc e
          linarith
        exact le_of_mul_le_mul_left hmul4 hposB
      -- Complementary slackness: `∑ e, q40 (x e) = ∑ t, y t * ∑ e ∈ triArcs t, q40 (x e) ≤ 72 * nuStarSel`.
      have hq_sum_le : ∑ e : Arc D, q40 (x e) ≤ 72 * nuStarSel D F := by
        have hcol_rew : ∀ e : Arc D, q40 (x e) =
            q40 (x e) * ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t := by
          intro e
          by_cases hpos : 0 < x e
          · have h1 := hcs_col e hpos
            simp only [Nat.cast_one] at h1
            rw [h1, mul_one]
          · have hx0 : x e ≤ 0 := not_lt.mp hpos
            simp [q40, hx0]
        calc ∑ e : Arc D, q40 (x e)
            = ∑ e : Arc D, q40 (x e) * ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t :=
                Finset.sum_congr rfl fun e _ => hcol_rew e
          _ = ∑ t : {t : DirTri D // t ∈ F}, y t *
                (∑ e : Arc D, (selectedMatrix D F t e : ℝ) * q40 (x e)) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by ring
          _ ≤ ∑ t : {t : DirTri D // t ∈ F}, y t * 72 := by
                refine Finset.sum_le_sum fun t _ => ?_
                by_cases hyt : 0 < y t
                · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hyt)
                  let e1 : Arc D := ⟨(t.1.1.1, t.1.1.2.1), t.1.2.1⟩
                  let e2 : Arc D := ⟨(t.1.1.2.1, t.1.1.2.2), t.1.2.2.1⟩
                  let e3 : Arc D := ⟨(t.1.1.2.2, t.1.1.1), t.1.2.2.2.1⟩
                  have h12 : e1 ≠ e2 := fun h => (dirTri_verts_ne t.1).1 (congrArg (fun a : Arc D => a.1.1) h)
                  have h23 : e2 ≠ e3 := fun h => (dirTri_verts_ne t.1).2.1 (congrArg (fun a : Arc D => a.1.1) h)
                  have h31 : e3 ≠ e1 := fun h => (dirTri_verts_ne t.1).2.2 (congrArg (fun a : Arc D => a.1.1) h)
                  have htri : triArcs D t.1 = {e1, e2, e3} := by
                    ext e; simp [mem_triArcs, triHasArc, e1, e2, e3, Subtype.ext_iff]
                  have hsum_f : ∀ g : Arc D → ℝ,
                      ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * g e = g e1 + g e2 + g e3 := by
                    intro g
                    have hfilt : (Finset.univ.filter fun e : Arc D => triHasArc D t.1 e) = triArcs D t.1 := by
                      ext e; simp [mem_triArcs]
                    have h1 : ∑ e : Arc D, (selectedMatrix D F t e : ℝ) * g e = ∑ e ∈ triArcs D t.1, g e := by
                      rw [← hfilt, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun e _ => ?_
                      simp only [selectedMatrix, c3Matrix]; split_ifs <;> simp
                    rw [h1, htri, Finset.sum_insert (by simp [h12, h31.symm]),
                        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]; ring
                  have hxsum : x e1 + x e2 + x e3 = 1 := by
                    have := hcs_row t hyt
                    rw [hsum_f x] at this; simpa using this
                  rw [hsum_f (fun e => q40 (x e))]
                  exact q40_triple_le_72 (hx_cov.1 e1) (hx_cov.1 e2) (hx_cov.1 e3)
                    (hbig e1) (hbig e2) (hbig e3) hxsum
                · have hy0 : y t = 0 := le_antisymm (not_lt.mp hyt) (hy_pak.1 t)
                  simp [hy0]
          _ = 72 * nuStarSel D F := by rw [← Finset.sum_mul, hsum_y, mul_comm]
      linarith

/-- **Capped-Dual Exceptional-Family Decomposition & Overlap Test (Astra #128 §3, Eqs. (4) & (4a)):**
For EVERY finite oriented graph `D` and EVERY selected directed-triangle family `F`, there exist
an optimal `10^(-32)`-capped fractional packing `y` of mass `Y`, dual cover `(x, z)` with
`∑ x_e + 10^(-32) ∑ z_T = Y`, and exceptional subfamily `E = {T ∈ F | z_T > 1/100}` such that:
1. `|E| ≤ 2 * 10^34 * nuSel D F`;
2. `20 * tauSel D (F \ E) ≤ 37 * nuSel D F` and `20 * tauSel D F ≤ 37 * nuSel D F + 40 * nuSel D E`;
3. **Overlap test (Eq. (4a)):** for EVERY maximum packing `P` of `E`, if the surviving mass
   `Y - L_P` of `y` on rows arc-disjoint from `P` satisfies `(19 / 20) * (∑ x_e) ≤ Y - L_P`, then
   `20 * tuzaDefect D F ≥ (nuSel D F - nuSel D E) + 20 * tuzaDefect D E`. -/
theorem capped_dual_exceptional_decomp {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) :
    ∃ (E : Finset (DirTri D)) (x : Arc D → ℝ) (y : {t : DirTri D // t ∈ F} → ℝ),
      E ⊆ F ∧
      (∀ e, 0 ≤ x e) ∧
      (∀ t, 0 ≤ y t ∧ y t ≤ (1 / 10 ^ 32 : ℝ)) ∧
      (∀ e : Arc D, ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t ≤ 1) ∧
      E.card ≤ 2 * 10 ^ 34 * nuSel D F ∧
      20 * tauSel D (F \ E) ≤ 37 * nuSel D F ∧
      20 * tauSel D F ≤ 37 * nuSel D F + 40 * nuSel D E ∧
      (∀ P : Finset (DirTri D), IsTriPacking D E P → P.card = nuSel D E →
        let Y : ℝ := ∑ t : {t : DirTri D // t ∈ F}, y t
        let X : ℝ := ∑ e : Arc D, x e
        let L_P : ℝ := ∑ t ∈ Finset.univ.filter (fun t : {t : DirTri D // t ∈ F} =>
          ∃ Q ∈ P, ¬ Disjoint (triArcs D t.1) (triArcs D Q)), y t
        (19 / 20 : ℝ) * X ≤ Y - L_P →
        ((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 20 * tuzaDefect D E ≤ 20 * tuzaDefect D F) := by
  let M_cap : ℕ := 10 ^ 32
  have hMcap_pos : (0 : ℝ) < (M_cap : ℝ) := by dsimp only [M_cap]; positivity
  -- Extended matrix appending singleton columns indexed by `{t // t ∈ F}` with capacity `1`.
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
    have hsum : ∑ t' : {t : DirTri D // t ∈ F}, (M_ext t' (Sum.inr t) : ℝ) * Ytilde t' = Ytilde t := by
      rw [Finset.sum_eq_single t (fun t' _ hne => by simp [M_ext, hne]) (fun h => (h (Finset.mem_univ t)).elim)]
      simp [M_ext]
    rw [hsum] at h1
    dsimp only [y, M_cap]
    have h1' : Ytilde t ≤ 1 := by simpa [c_ext] using h1
    have hdiv := div_le_div_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ ((10 ^ 32 : ℕ) : ℝ))
    have hM : ((10 ^ 32 : ℕ) : ℝ) = (10 : ℝ) ^ 32 := by norm_num
    rw [hM] at hdiv ⊢
    exact hdiv
  have hy_load : ∀ e : Arc D, ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t ≤ 1 := fun e => by
    have h1 := hYt_pak.2 (Sum.inl e)
    have hsum : ∑ t : {t : DirTri D // t ∈ F}, (selectedMatrix D F t e : ℝ) * y t =
        (∑ t : {t : DirTri D // t ∈ F}, (M_ext t (Sum.inl e) : ℝ) * Ytilde t) / (M_cap : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ => by dsimp only [y, M_ext]; ring
    rw [hsum, div_le_one hMcap_pos]
    simpa [c_ext] using h1
  -- Duality equation: `X + (1 / 10^32) * ∑ z_t = Y`.
  have hduality : X + (∑ t : {t : DirTri D // t ∈ F}, z t) / (M_cap : ℝ) = Y := by
    have heq_opt : ∑ col : Arc D ⊕ {t : DirTri D // t ∈ F}, (c_ext col : ℝ) * xz col =
        ∑ t : {t : DirTri D // t ∈ F}, ((1 : ℕ) : ℝ) * Ytilde t := by linarith
    rw [Fintype.sum_sum_type] at heq_opt
    have hL : ∑ e : Arc D, (c_ext (Sum.inl e) : ℝ) * xz (Sum.inl e) = (M_cap : ℝ) * X := by
      dsimp only [c_ext, X]; rw [Finset.mul_sum]
    have hR : ∑ t : {t : DirTri D // t ∈ F}, (c_ext (Sum.inr t) : ℝ) * xz (Sum.inr t) =
        ∑ t : {t : DirTri D // t ∈ F}, z t := by
      refine Finset.sum_congr rfl fun t _ => by simp [c_ext, z]
    have hY_def : ∑ t : {t : DirTri D // t ∈ F}, ((1 : ℕ) : ℝ) * Ytilde t = (M_cap : ℝ) * Y := by
      dsimp only [Y, y]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Nat.cast_one, one_mul, mul_div_cancel₀ _ (ne_of_gt hMcap_pos)]
    rw [hL, hR, hY_def] at heq_opt
    have hdiv := congrArg (fun v => v / (M_cap : ℝ)) heq_opt
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos), mul_div_cancel_left₀ _ (ne_of_gt hMcap_pos)] at hdiv
    exact hdiv
  have hrow_cov : ∀ t : {t : DirTri D // t ∈ F},
      (1 : ℝ) ≤ (∑ e : Arc D, (selectedMatrix D F t e : ℝ) * x e) + z t := fun t => by
    have h1 := hxz_cov.2 t
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ t' : {t : DirTri D // t ∈ F}, (M_ext t (Sum.inr t') : ℝ) * xz (Sum.inr t') = z t := by
      rw [Finset.sum_eq_single t (fun t' _ hne => by simp [M_ext, hne.symm]) (fun h => (h (Finset.mem_univ t)).elim)]
      simp [M_ext, z]
    rw [h2] at h1; simpa [M_ext, x] using h1
  -- Apply Sovereign Core Engine #46 (`linearTriple_smallWeight_packing`) to `y`!
  have hcols_3 : ∀ t : {t : DirTri D // t ∈ F}, (triArcs D t.1).card = 3 := fun t => triArcs_card t.1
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
  -- Define exceptional subfamily `E = {T ∈ F | z_T > 1 / 100}`.
  let E : Finset (DirTri D) := F.filter fun T => ∃ hT : T ∈ F, (1 / 100 : ℝ) < z ⟨T, hT⟩
  have hE_sub : E ⊆ F := Finset.filter_subset _ _
  have hE_card : E.card ≤ 2 * 10 ^ 34 * nuSel D F := by
    let Esub : Finset {t : DirTri D // t ∈ F} := Finset.univ.filter fun t => (1 / 100 : ℝ) < z t
    have hEcard_eq : E.card = Esub.card :=
      Finset.card_bij (fun T hT => ⟨T, hE_sub hT⟩)
        (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨_, hTF, hz⟩ := Finset.mem_filter.mp hT; exact hz⟩)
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
      push_cast
      nlinarith
    exact_mod_cast hcast
  -- Fractional cover `(100 / 99) * x` on `F \ E` gives `tauStarSel (F \ E) ≤ (100 / 99) * X`.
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
        IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) u ∧ ∑ e : Arc D, ((1 : ℕ) : ℝ) * u e = v} :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hu.1 e)⟩
    have hle := csInf_le hbdd ⟨x', hx'_cov, rfl⟩
    have hcost : ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e = (100 / 99 : ℝ) * X := by
      dsimp only [x', X]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    exact hle.trans (le_of_eq hcost)
  have htau_FE_X : (tauSel D (F \ E) : ℝ) ≤ (20 / 11 : ℝ) * X := by
    have hround := oriented_sel_tau_le_nine_fifths_tauStar D (F \ E)
    linarith
  have hX_le_Y : X ≤ Y := by
    have hznn : 0 ≤ (∑ t : {t : DirTri D // t ∈ F}, z t) / (M_cap : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun t _ => hz_nn t) (le_of_lt hMcap_pos)
    linarith
  have htau_FE_nu : 20 * tauSel D (F \ E) ≤ 37 * nuSel D F := by
    have hR : 20 * (tauSel D (F \ E) : ℝ) ≤ 37 * (nuSel D F : ℝ) := by linarith
    exact_mod_cast hR
  have htau_F_split : tauSel D F ≤ tauSel D (F \ E) + tauSel D E := by
    obtain ⟨C₁, hC₁, hc1⟩ := exists_min_triCover D (F \ E)
    obtain ⟨C₂, hC₂, hc2⟩ := exists_min_triCover D E
    have hcov : IsTriCover D F (C₁ ∪ C₂) := fun T hTF => by
      by_cases hTE : T ∈ E
      · obtain ⟨e, he, hT⟩ := hC₂ T hTE; exact ⟨e, Finset.mem_union_right _ he, hT⟩
      · obtain ⟨e, he, hT⟩ := hC₁ T (Finset.mem_sdiff.mpr ⟨hTF, hTE⟩); exact ⟨e, Finset.mem_union_left _ he, hT⟩
    calc tauSel D F ≤ (C₁ ∪ C₂).card := tauSel_le_card hcov
      _ ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
      _ = tauSel D (F \ E) + tauSel D E := by rw [hc1, hc2]
  have htauE_le_2nuE : tauSel D E ≤ 2 * nuSel D E := by
    have hdef := local_defect_sum_bound hOr E
    have hnn : (0 : ℚ) ≤ ∑ T ∈ E, defectWeightQ (triLoad D E T) :=
      Finset.sum_nonneg fun T _ => defectWeightQ_nonneg _
    have hZ : (0 : ℤ) ≤ tuzaDefect D E := by exact_mod_cast hnn.trans hdef
    dsimp only [tuzaDefect] at hZ; omega
  have htau_F_bound : 20 * tauSel D F ≤ 37 * nuSel D F + 40 * nuSel D E := by omega
  refine ⟨E, x, y, hE_sub, hx_nn, fun t => ⟨hy_nn t, hy_cap t⟩, hy_load,
    hE_card, htau_FE_nu, htau_F_bound, ?_⟩
  -- Overlap test Eq. (4a):
  intro P hP hPcard Y' X' L_P hoverlap
  let ySurv : {t : DirTri D // t ∈ F} → ℝ := fun t =>
    if ∀ Q ∈ P, Disjoint (triArcs D t.1) (triArcs D Q) then y t else 0
  have hyS_nn : ∀ t, 0 ≤ ySurv t := fun t => by dsimp only [ySurv]; split_ifs; exact hy_nn t; exact le_rfl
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
    rcases Finset.mem_union.mp h1 with h1P | h1S <;> rcases Finset.mem_union.mp h2 with h2P | h2S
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
  have htauFE_39 : 20 * (tauSel D (F \ E) : ℝ) ≤ 39 * ((nuSel D F : ℝ) - (nuSel D E : ℝ)) := by
    have h1 : (99 / 100 : ℝ) * ((19 / 20 : ℝ) * X) ≤ (nuSel D F : ℝ) - (nuSel D E : ℝ) := by
      have : X' = X := rfl
      linarith
    have hX_nn : 0 ≤ X := Finset.sum_nonneg fun e _ => hx_nn e
    linarith
  have htauF_R : (tauSel D F : ℝ) ≤ (tauSel D (F \ E) : ℝ) + (tauSel D E : ℝ) := by
    exact_mod_cast htau_F_split
  have hfinal_R : (((nuSel D F : ℤ) - (nuSel D E : ℤ)) + 20 * tuzaDefect D E : ℝ) ≤
      (20 * tuzaDefect D F : ℝ) := by
    dsimp only [tuzaDefect]; push_cast; linarith
  exact_mod_cast hfinal_R

/-- **Dense Full Oriented `C₃`-Tuza (`τ ≤ 37ν/20 + η n²`, Astra #128 §3, Eq. (5)):**
For every `η > 0`, there exists `N` such that EVERY finite oriented digraph `D` on `|V| ≥ N`
vertices (with all its directed triangles selected) satisfies
`(tauC3 (toHRDigraph D) : ℝ) ≤ (37 / 20 : ℝ) * (nuC3 (toHRDigraph D) : ℝ) + η * (Fintype.card V : ℝ) ^ 2`. -/
theorem dense_full_oriented_tuza_thirty_seven_twentieths {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
      D.IsOriented → N ≤ Fintype.card V →
      (tauC3 (toHRDigraph D) : ℝ) ≤
        (37 / 20 : ℝ) * (nuC3 (toHRDigraph D) : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hrem⟩ :=
    DATG.Core.RegularityStability.directed_cycle_removal_lemma (q := 3) (by omega) hη
  refine ⟨Nat.ceil (12 * (10 : ℝ) ^ 34 / ε₀) + 1, ?_⟩
  intro V _ _ D hOr hN
  let Dh : Digraph V := toHRDigraph D
  have hOrH : Dh.IsOriented := hOr
  obtain ⟨E, _, _, _, _, _, _, hE_card, htau_FE, _, _⟩ :=
    capped_dual_exceptional_decomp hOrH (Finset.univ : Finset (DirTri Dh))
  have hnu_eq : nuSel Dh Finset.univ = nuC3 Dh := nuSel_univ_eq_nuC3 Dh
  have htau_eq : tauSel Dh Finset.univ = tauC3 Dh := tauSel_univ_eq_tauC3 Dh
  -- Crude upper bound `nuC3 Dh ≤ |V|^2` (each packed triangle uses 3 distinct arcs in `V × V`).
  have hnu_le_n2 : nuC3 Dh ≤ (Fintype.card V) ^ 2 := by
    obtain ⟨P, hP, hPc⟩ := exists_max_triPacking Dh Finset.univ
    rw [← hnu_eq, ← hPc]
    have hdisj : (P : Set (DirTri Dh)).PairwiseDisjoint (triArcs Dh) :=
      fun t₁ h1 t₂ h2 hne => hP.2 t₁ h1 t₂ h2 hne
    have h3P : 3 * P.card ≤ Fintype.card (Arc Dh) := by
      calc 3 * P.card = ∑ _t ∈ P, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ P, (triArcs Dh t).card := Finset.sum_congr rfl fun t _ => (triArcs_card t).symm
        _ = (P.biUnion (triArcs Dh)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Arc Dh)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Arc Dh) := Finset.card_univ
    have harc_le : Fintype.card (Arc Dh) ≤ (Fintype.card V) ^ 2 := by
      have h1 : Fintype.card (Arc Dh) ≤ Fintype.card (V × V) := Fintype.card_subtype_le _
      rw [Fintype.card_prod, ← sq] at h1; exact h1
    omega
  obtain ⟨C₁, hC₁_cov, hC₁_card⟩ := exists_min_triCover Dh (Finset.univ \ E)
  -- Delete arcs of `C₁` from `D` to form `G : Coverage.Digraph V`.
  let G : DATG.Core.Coverage.Digraph V :=
    { adj := fun u v => ∃ h : D.adj u v, (⟨(u, v), h⟩ : Arc Dh) ∉ C₁
      loopless := fun v ⟨h, _⟩ => D.loopless v h }
  -- Bound `simpleDirCycleCount G 3 ≤ 3 * E.card`.
  have hcyc_le : DATG.Core.RegularityStability.simpleDirCycleCount G 3 ≤ 3 * E.card := by
    let S_cyc := Finset.univ.filter fun f : Fin 3 ↪ V =>
      DATG.Core.RegularityStability.IsSimpleDirCycle G 3 f
    let mapT (f : Fin 3 ↪ V) (hf : f ∈ S_cyc) : DirTri Dh :=
      mkTri Dh (a := f 0) (b := f 1) (c := f 2)
        ((Finset.mem_filter.mp hf).2 0).1 ((Finset.mem_filter.mp hf).2 1).1
        ((Finset.mem_filter.mp hf).2 2).1
    let mapF (f : Fin 3 ↪ V) (hf : f ∈ S_cyc) : DirTri Dh × Fin 3 :=
      let T := mapT f hf
      (T, if f 0 = T.1.1 then 0 else if f 0 = T.1.2.1 then 1 else 2)
    have hmem_E : ∀ f (hf : f ∈ S_cyc), (mapF f hf).1 ∈ E := by
      intro f hf
      have hcy := (Finset.mem_filter.mp hf).2
      have h01 := hcy 0; have h12 := hcy 1; have h20 := hcy 2
      dsimp only [DATG.Core.RegularityStability.cycNext] at h01 h12 h20
      change mapT f hf ∈ E
      by_contra hnotE
      obtain ⟨e, heC, heT⟩ := hC₁_cov (mapT f hf) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE⟩)
      rcases (triHasArc_mkTri _ _ _ e).mp heT with h | h | h
      · exact h01.2 (by convert heC using 1; exact Subtype.ext h.symm)
      · exact h12.2 (by convert heC using 1; exact Subtype.ext h.symm)
      · exact h20.2 (by convert heC using 1; exact Subtype.ext h.symm)
    have hinj : ∀ f₁ (h1 : f₁ ∈ S_cyc) f₂ (h2 : f₂ ∈ S_cyc), mapF f₁ h1 = mapF f₂ h2 → f₁ = f₂ := by
      intro f₁ h1 f₂ h2 heq
      have hcy1 := (Finset.mem_filter.mp h1).2
      have hcy2 := (Finset.mem_filter.mp h2).2
      have hT_eq : mapT f₁ h1 = mapT f₂ h2 := congrArg Prod.fst heq
      have hi_eq : (if f₁ 0 = (mapT f₁ h1).1.1 then (0 : Fin 3) else if f₁ 0 = (mapT f₁ h1).1.2.1 then 1 else 2) =
          (if f₂ 0 = (mapT f₂ h2).1.1 then 0 else if f₂ 0 = (mapT f₂ h2).1.2.1 then 1 else 2) :=
        congrArg Prod.snd heq
      set T := mapT f₁ h1
      have hfv1 : f₁ 0 ∈ triVerts Dh T := by
        have h10 : Dh.adj (f₁ 0) (f₁ 1) := (hcy1 0).1
        have h11 : Dh.adj (f₁ 1) (f₁ 2) := (hcy1 1).1
        have h12 : Dh.adj (f₁ 2) (f₁ 0) := (hcy1 2).1
        have hTeq : T = mkTri Dh h10 h11 h12 := rfl
        rw [hTeq, triVerts_mkTri]; simp
      have hfv2 : f₂ 0 ∈ triVerts Dh T := by
        have h20 : Dh.adj (f₂ 0) (f₂ 1) := (hcy2 0).1
        have h21 : Dh.adj (f₂ 1) (f₂ 2) := (hcy2 1).1
        have h22 : Dh.adj (f₂ 2) (f₂ 0) := (hcy2 2).1
        have hTeq : T = mkTri Dh h20 h21 h22 := hT_eq
        rw [hTeq, triVerts_mkTri]; simp
      have h0_eq : f₁ 0 = f₂ 0 := by
        rw [← hT_eq] at hi_eq
        simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hfv1 hfv2
        have hne := dirTri_verts_ne T
        rcases hfv1 with h1v | h1v | h1v <;> rcases hfv2 with h2v | h2v | h2v
        all_goals
          simp [h1v, h2v, hne.1.symm, hne.2.1.symm, hne.2.2] at hi_eq ⊢
      have h1_eq : f₁ 1 = f₂ 1 := by
        have ha1 : triHasArc Dh T ⟨(f₁ 0, f₁ 1), (hcy1 0).1⟩ :=
          (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
        have ha2 : triHasArc Dh T ⟨(f₂ 0, f₂ 1), (hcy2 0).1⟩ := by
          rw [hT_eq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
        have heqA := dirTri_arc_fst_inj ha1 ha2 h0_eq
        exact (Prod.mk.inj (congrArg Subtype.val heqA)).2
      have h2_eq : f₁ 2 = f₂ 2 := by
        have ha1 : triHasArc Dh T ⟨(f₁ 1, f₁ 2), (hcy1 1).1⟩ :=
          (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
        have ha2 : triHasArc Dh T ⟨(f₂ 1, f₂ 2), (hcy2 1).1⟩ := by
          rw [hT_eq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
        have heqA := dirTri_arc_fst_inj ha1 ha2 h1_eq
        exact (Prod.mk.inj (congrArg Subtype.val heqA)).2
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
                rw [dite_eq_left hf]; exact Finset.mem_product.mpr ⟨hmem_E f hf, Finset.mem_univ _⟩)
              (fun f₁ h1 f₂ h2 h => by
                simp only [Finset.mem_coe] at h1 h2
                dsimp only at h
                rw [dite_eq_left h1, dite_eq_left h2] at h
                exact hinj f₁ h1 f₂ h2 h)
        _ = 3 * E.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    · have hemp : S_cyc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      change S_cyc.card ≤ 3 * E.card
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  -- Apply `directed_cycle_removal_lemma` to `G`!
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
        (ε₀ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
      refine mul_lt_mul_of_pos_right (by linarith) hn2_pos
    calc (DATG.Core.RegularityStability.simpleDirCycleCount G 3 : ℝ)
        ≤ 6 * (10 : ℝ) ^ 34 * (Fintype.card V : ℝ) ^ 2 := hle1
      _ < (ε₀ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 := hstrict
      _ = ε₀ * (Fintype.card V : ℝ) ^ 3 := by ring
  obtain ⟨G', _, hdel_le, hG'zero⟩ := hrem G hfew
  -- Collect the deleted arcs of `G \ G'` back into `C₂ : Finset (Arc Dh)`.
  let DelPairs := DATG.Core.GaloisResidual.arcSet G \ DATG.Core.GaloisResidual.arcSet G'
  let C₂ : Finset (Arc Dh) := Finset.univ.filter fun e : Arc Dh => e.1 ∈ DelPairs
  have hC₂_card : C₂.card ≤ DelPairs.card := by
    refine Finset.card_le_card_of_injOn (fun e : Arc Dh => e.1)
      (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have hcov_all : IsTriCover Dh Finset.univ (C₁ ∪ C₂) := by
    intro T _
    by_contra hno
    push Not at hno
    have hnot1 : ∀ e : Arc Dh, triHasArc Dh T e → e ∉ C₁ := fun e he hC => hno e (Finset.mem_union_left _ hC) he
    have hnot2 : ∀ e : Arc Dh, triHasArc Dh T e → e ∉ C₂ := fun e he hC => hno e (Finset.mem_union_right _ hC) he
    have hinG' : ∀ e : Arc Dh, triHasArc Dh T e → G'.adj e.1.1 e.1.2 := by
      intro e he
      have hGe : G.adj e.1.1 e.1.2 := ⟨e.2, hnot1 e he⟩
      have hnotDel : e.1 ∉ DelPairs := fun hd => hnot2 e he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      by_contra hnotG'
      exact hnotDel (Finset.mem_sdiff.mpr ⟨by simp [DATG.Core.GaloisResidual.arcSet, hGe],
        by simp [DATG.Core.GaloisResidual.arcSet, hnotG']⟩)
    -- Construct an injective `Fin 3 ↪ V` witnessing a simple directed 3-cycle in `G'`!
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
  have htau_le : (tauC3 Dh : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) := by
    have hnat : tauC3 Dh ≤ C₁.card + C₂.card := by
      rw [← htau_eq]
      exact (tauSel_le_card hcov_all).trans (Finset.card_union_le C₁ C₂)
    exact_mod_cast hnat
  have hC1_le : (C₁.card : ℝ) ≤ (37 / 20 : ℝ) * (nuC3 Dh : ℝ) := by
    rw [hC₁_card]
    have hR : 20 * (tauSel Dh (Finset.univ \ E) : ℝ) ≤ 37 * (nuC3 Dh : ℝ) := by
      rw [← hnu_eq]; exact_mod_cast htau_FE
    linarith
  have hC2_le : (C₂.card : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 :=
    (by exact_mod_cast hC₂_card : (C₂.card : ℝ) ≤ (DelPairs.card : ℝ)).trans hdel_le
  linarith

/-- `HoleRotation.Digraph` wrapper of `dense_full_oriented_tuza_thirty_seven_twentieths`. -/
theorem dense_full_oriented_tuza_thirty_seven_twentieths_hr {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Digraph V),
      D.IsOriented → N ≤ Fintype.card V →
      (tauC3 D : ℝ) ≤ (37 / 20 : ℝ) * (nuC3 D : ℝ) + η * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := dense_full_oriented_tuza_thirty_seven_twentieths hη
  exact ⟨N, fun V _ _ D hOr hcard => hN V (toCovDigraph D) hOr hcard⟩

end RoundingAndDecomposition

/-! ## Section 4: Tournament Minimum-Backward Ordering, Short-Arc Defect, & Sparse Crossing (§4) -/

section TournamentOrderingAndCrossing

/-- Backward pairs `(i, j)` (`i < j` with arc `j → i`) in an ordered digraph on `Fin n`. -/
noncomputable def bwdPairs {n : ℕ} (T : Digraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ T.adj p.2 p.1

/-- An ordered digraph on `Fin n` has a minimum-backward-arc ordering if no permutation of `Fin n`
strictly reduces the number of backward arcs. -/
def IsMinBwdOrder {n : ℕ} (T : Digraph (Fin n)) : Prop :=
  ∀ π : Equiv.Perm (Fin n),
    (bwdPairs T).card ≤
      (Finset.univ.filter fun p : Fin n × Fin n => (π p.1).1 < (π p.2).1 ∧ T.adj p.2 p.1).card

/-- Short backward pairs of length `j - i ≤ R`. -/
noncomputable def shortBwd {n : ℕ} (T : Digraph (Fin n)) (R : ℕ) : Finset (Fin n × Fin n) :=
  (bwdPairs T).filter fun p => p.2.1 - p.1.1 ≤ R

/-- Total number of backward pairs incident to position `v` (as either left or right endpoint). -/
noncomputable def bwdDeg {n : ℕ} (T : Digraph (Fin n)) (v : Fin n) : ℕ :=
  ((bwdPairs T).filter fun p => p.1 = v ∨ p.2 = v).card

lemma bwdPairs_lt {n : ℕ} {T : Digraph (Fin n)} {p : Fin n × Fin n} (hp : p ∈ bwdPairs T) :
    p.1.1 < p.2.1 :=
  (Finset.mem_filter.mp hp).2.1

lemma bwdPairs_adj {n : ℕ} {T : Digraph (Fin n)} {p : Fin n × Fin n} (hp : p ∈ bwdPairs T) :
    T.adj p.2 p.1 :=
  (Finset.mem_filter.mp hp).2.2

/-- Every finite tournament has a relabeling `σ : V ≃ Fin |V|` whose induced tournament on
`Fin |V|` attains the minimum backward-arc count. -/
lemma exists_minBwdOrder_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (D : DATG.Core.Coverage.Digraph V) (hTour : D.IsTournament) :
    ∃ (T : Digraph (Fin (Fintype.card V))) (σ : V ≃ Fin (Fintype.card V)),
      (toCovDigraph T).IsTournament ∧
      IsMinBwdOrder T ∧
      (∀ u v : V, D.adj u v ↔ T.adj (σ u) (σ v)) := by
  let n := Fintype.card V
  let bwdOf (σ : V ≃ Fin n) : ℕ :=
    (Finset.univ.filter fun p : V × V => (σ p.1).1 < (σ p.2).1 ∧ D.adj p.2 p.1).card
  have hne : (Finset.univ : Finset (V ≃ Fin n)).Nonempty := ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσmin⟩ := Finset.exists_min_image (Finset.univ : Finset (V ≃ Fin n)) bwdOf hne
  let T : Digraph (Fin n) :=
    { adj := fun i j => D.adj (σ.symm i) (σ.symm j)
      loopless := fun i h => D.loopless (σ.symm i) h }
  have hTTour : (toCovDigraph T).IsTournament := fun i j hij =>
    hTour (σ.symm i) (σ.symm j) fun h => hij (σ.symm.injective h)
  have hTmin : IsMinBwdOrder T := by
    intro π
    have h1 := hσmin (σ.trans π) (Finset.mem_univ _)
    have heqL : (bwdPairs T).card = bwdOf σ := by
      refine Finset.card_bij (fun p _ => (σ.symm p.1, σ.symm p.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hp).2
          simpa using And.intro hlt hadj⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (σ.symm.injective (congrArg Prod.fst h))
          (σ.symm.injective (congrArg Prod.snd h)))
        (fun q hq => ⟨(σ q.1, σ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hq).2
          simpa [T] using And.intro hlt hadj⟩, by simp⟩)
    have heqR : (Finset.univ.filter fun p : Fin n × Fin n => (π p.1).1 < (π p.2).1 ∧ T.adj p.2 p.1).card =
        bwdOf (σ.trans π) := by
      refine Finset.card_bij (fun p _ => (σ.symm p.1, σ.symm p.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hp).2
          simpa [Equiv.trans_apply] using And.intro hlt hadj⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (σ.symm.injective (congrArg Prod.fst h))
          (σ.symm.injective (congrArg Prod.snd h)))
        (fun q hq => ⟨(σ q.1, σ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hq).2
          simpa [T, Equiv.trans_apply] using And.intro hlt hadj⟩, by simp⟩)
    rw [heqL, heqR]; exact h1
  refine ⟨T, σ, hTTour, hTmin, fun u v => ?_⟩
  simp [T]

/-- Weak duality `nuSel D F ≤ tauSel D F` (for any finite digraph and selected family). -/
lemma nuSel_le_tauSel {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset (DirTri D)) :
    nuSel D F ≤ tauSel D F := by
  obtain ⟨P, hP, hPc⟩ := exists_max_triPacking D F
  obtain ⟨C, hC, hCc⟩ := exists_min_triCover D F
  rw [← hPc, ← hCc]
  by_cases hPe : P.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hPe
    have hex : ∀ t ∈ P, ∃ e ∈ C, triHasArc D t e := fun t ht => hC t (hP.1 ht)
    choose f hfC hft using hex
    refine Finset.card_le_card_of_injOn (fun t => if ht : t ∈ P then f t ht else f t₀ ht₀)
      (fun t ht => by
        simp only [Finset.mem_coe] at ht ⊢
        rw [dite_eq_left ht]; exact hfC t ht)
      (fun t₁ h1 t₂ h2 heq => by
        simp only [Finset.mem_coe] at h1 h2
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hP.2 t₁ h1 t₂ h2 hne)
          (mem_triArcs.mpr (hft t₁ h1)) (mem_triArcs.mpr (heq ▸ hft t₂ h2)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPe, Finset.card_empty]
    exact Nat.zero_le _

/-- Every directed triangle on `Fin n` contains at least one backward arc. -/
lemma dirTri_has_bwdPair {n : ℕ} (T : Digraph (Fin n)) (t : DirTri T) :
    ∃ (p : Fin n × Fin n) (hp : p ∈ bwdPairs T), triHasArc T t ⟨(p.2, p.1), bwdPairs_adj hp⟩ := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc, hca, hne1, hne2⟩
  by_cases h1 : b.1 < a.1
  · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hab⟩, Or.inl rfl⟩
  · by_cases h2 : c.1 < b.1
    · exact ⟨(c, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hbc⟩, Or.inr (Or.inl rfl)⟩
    · have hab_ne : a ≠ b := fun h => T.loopless _ (h ▸ hab)
      have hbc_ne : b ≠ c := fun h => T.loopless _ (h ▸ hbc)
      have h3 : a.1 < c.1 := by
        have h1' : a.1 < b.1 := lt_of_le_of_ne (not_lt.mp h1) (fun h => hab_ne (Fin.ext h))
        have h2' : b.1 < c.1 := lt_of_le_of_ne (not_lt.mp h2) (fun h => hbc_ne (Fin.ext h))
        omega
      exact ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hca⟩, Or.inr (Or.inr rfl)⟩

/-- Basic lower bound: `nuC3 T ≤ tauC3 T ≤ (bwdPairs T).card`. -/
lemma tauC3_le_bwdPairs {n : ℕ} (T : Digraph (Fin n)) :
    tauC3 T ≤ (bwdPairs T).card := by
  rw [← tauSel_univ_eq_tauC3]
  let C : Finset (Arc T) := (bwdPairs T).attach.image fun p => ⟨(p.1.2, p.1.1), bwdPairs_adj p.2⟩
  have hcov : IsTriCover T Finset.univ C := fun t _ => by
    obtain ⟨p, hp, hhas⟩ := dirTri_has_bwdPair T t
    exact ⟨⟨(p.2, p.1), bwdPairs_adj hp⟩,
      Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, hhas⟩
  calc tauSel T Finset.univ ≤ C.card := tauSel_le_card hcov
    _ ≤ (bwdPairs T).attach.card := Finset.card_image_le
    _ = (bwdPairs T).card := Finset.card_attach

lemma nuC3_le_bwdPairs {n : ℕ} (T : Digraph (Fin n)) :
    nuC3 T ≤ (bwdPairs T).card := by
  have h1 : nuC3 T ≤ tauC3 T := by
    rw [← nuSel_univ_eq_nuC3, ← tauSel_univ_eq_tauC3]
    exact nuSel_le_tauSel T Finset.univ
  exact h1.trans (tauC3_le_bwdPairs T)

/-- Upper bound `tauC3 D ≤ 2 * nuC3 D` for any finite oriented graph `D`. -/
lemma tauC3_le_two_nuC3 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) :
    tauC3 D ≤ 2 * nuC3 D := by
  have hdef := local_defect_sum_bound hOr (Finset.univ : Finset (DirTri D))
  have hnn : (0 : ℚ) ≤ ∑ T : DirTri D, defectWeightQ (triLoad D Finset.univ T) :=
    Finset.sum_nonneg fun _ _ => defectWeightQ_nonneg _
  have hZ : (0 : ℤ) ≤ tuzaDefect D Finset.univ := by exact_mod_cast hnn.trans hdef
  dsimp only [tuzaDefect] at hZ
  rw [nuSel_univ_eq_nuC3, tauSel_univ_eq_tauC3] at hZ
  omega

/-- Recursive pivot ordering bound (Astra #128 §4): for every finite tournament `D` and every
directed-triangle cover `C`, there exists a linear ordering `σ : V ≃ Fin |V|` with at most
`3 * C.card` backward arcs. -/
lemma exists_order_bwd_le_three_cover :
    ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (D : Digraph V), (toCovDigraph D).IsTournament →
      ∀ (C : Finset (Arc D)), IsTriCover D Finset.univ C →
      ∃ σ : V ≃ Fin n,
        (Finset.univ.filter fun p : V × V => (σ p.1).1 < (σ p.2).1 ∧ D.adj p.2 p.1).card ≤
          3 * C.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ hn D hTour C hC
    have hOr : D.IsOriented := isOriented_of_isTournament hTour
    by_cases hTri : (Finset.univ : Finset (DirTri D)).Nonempty
    · -- Nonempty triangles: pivot at vertex `v₀` with `crossBwd v₀ ≤ 3 * loss v₀`.
      let InV (v : V) : Finset V := Finset.univ.filter fun u => D.adj u v
      let OutV (v : V) : Finset V := Finset.univ.filter fun w => D.adj v w
      let CrossBwd (v : V) : Finset (V × V) :=
        (InV v ×ˢ OutV v).filter fun p => D.adj p.2 p.1
      let Cin (v : V) : Finset (Arc D) := C.filter fun e => e.1.1 ∈ InV v ∧ e.1.2 ∈ InV v
      let Cout (v : V) : Finset (Arc D) := C.filter fun e => e.1.1 ∈ OutV v ∧ e.1.2 ∈ OutV v
      let Closs (v : V) : Finset (Arc D) := C \ (Cin v ∪ Cout v)
      have hCross_eq : ∀ v : V, (CrossBwd v).card = (trisAt D Finset.univ v).card := by
        intro v
        refine Finset.card_bij
          (fun p hp => by
            have h1 := Finset.mem_filter.mp hp
            have h2 := Finset.mem_product.mp h1.1
            have huv : D.adj p.1 v := (Finset.mem_filter.mp h2.1).2
            have hvw : D.adj v p.2 := (Finset.mem_filter.mp h2.2).2
            exact mkTri D hvw h1.2 huv)
          (fun p hp => by
            have h1 := Finset.mem_filter.mp hp
            have h2 := Finset.mem_product.mp h1.1
            have huv : D.adj p.1 v := (Finset.mem_filter.mp h2.1).2
            have hvw : D.adj v p.2 := (Finset.mem_filter.mp h2.2).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [triVerts_mkTri]; simp)
          (fun p₁ h1 p₂ h2 heq => by
            have ha1 := Finset.mem_filter.mp h1; have hb1 := Finset.mem_product.mp ha1.1
            have ha2 := Finset.mem_filter.mp h2; have hb2 := Finset.mem_product.mp ha2.1
            have hv1 : D.adj v p₁.2 := (Finset.mem_filter.mp hb1.2).2
            have hu1 : D.adj p₁.1 v := (Finset.mem_filter.mp hb1.1).2
            have hv2 : D.adj v p₂.2 := (Finset.mem_filter.mp hb2.2).2
            have hu2 : D.adj p₂.1 v := (Finset.mem_filter.mp hb2.1).2
            have hhas1 : triHasArc D (mkTri D hv1 ha1.2 hu1) ⟨(v, p₁.2), hv1⟩ :=
              (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
            have hhas2 : triHasArc D (mkTri D hv1 ha1.2 hu1) ⟨(v, p₂.2), hv2⟩ := by
              rw [heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
            have hw : p₁.2 = p₂.2 := (Prod.mk.inj (congrArg Subtype.val (dirTri_arc_fst_inj hhas1 hhas2 rfl))).2
            have hhas1' : triHasArc D (mkTri D hv1 ha1.2 hu1) ⟨(p₁.2, p₁.1), ha1.2⟩ :=
              (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
            have hhas2' : triHasArc D (mkTri D hv1 ha1.2 hu1) ⟨(p₂.2, p₂.1), ha2.2⟩ := by
              rw [heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
            have hu : p₁.1 = p₂.1 := (Prod.mk.inj (congrArg Subtype.val (dirTri_arc_fst_inj hhas1' hhas2' hw))).2
            exact Prod.ext hu hw)
          (fun t ht => by
            have hv : v ∈ triVerts D t := (Finset.mem_filter.mp ht).2
            let w := (outArcAt D v t).1.2
            let u := (inArcAt D v t).1.1
            have hvw : D.adj v w := by
              have := (outArcAt D v t).2; rwa [outArcAt_fst hv] at this
            have huv : D.adj u v := by
              have := (inArcAt D v t).2; rwa [inArcAt_snd hv] at this
            have hwu : D.adj w u := by
              have h1 := (oppArcAt D v t).2
              have hep := oppArcAt_endpoints hv
              rwa [hep.1, hep.2.1] at h1
            have hp : (u, w) ∈ CrossBwd v :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩, hwu⟩
            refine ⟨(u, w), hp, ?_⟩
            have hne_a : outArcAt D v t ≠ inArcAt D v t := fun h => by
              have h1 := outArcAt_fst hv; have h2 := inArcAt_snd hv
              have h3 := (outArcAt D v t).2; rw [h1, h, h2] at h3
              exact D.loopless v h3
            refine dirTri_unique_of_two_arcs_general hne_a ?_ ?_ (outArcAt_mem v t) (inArcAt_mem v t)
            · refine (triHasArc_mkTri _ _ _ _).mpr (Or.inl ?_)
              exact Prod.ext (outArcAt_fst hv) rfl
            · refine (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inr ?_))
              exact Prod.ext rfl (inArcAt_snd hv))
      have hsum_cross : ∑ v : V, (CrossBwd v).card = 3 * (Finset.univ : Finset (DirTri D)).card := by
        calc ∑ v : V, (CrossBwd v).card
            = ∑ v : V, (trisAt D Finset.univ v).card := Finset.sum_congr rfl fun v _ => hCross_eq v
          _ = ∑ v : V, ∑ t : DirTri D, if v ∈ triVerts D t then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => by simp [trisAt]
          _ = ∑ t : DirTri D, ∑ v : V, if v ∈ triVerts D t then 1 else 0 := Finset.sum_comm
          _ = ∑ t : DirTri D, (triVerts D t).card := by
              refine Finset.sum_congr rfl fun t _ => by simp
          _ = ∑ _t : DirTri D, 3 := Finset.sum_congr rfl fun t _ => triVerts_card t
          _ = 3 * (Finset.univ : Finset (DirTri D)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      -- Lower bound `∑ v, (Closs v).card ≥ |DirTri D|`.
      have hsum_loss : (Finset.univ : Finset (DirTri D)).card ≤ ∑ v : V, (Closs v).card := by
        have hcov_ex : ∀ t : DirTri D, ∃ e ∈ C, triHasArc D t e := fun t => hC t (Finset.mem_univ t)
        choose covE hcovC hcovT using hcov_ex
        have hthird_ex : ∀ t : DirTri D, ∃ v : V,
            v ≠ (covE t).1.1 ∧ v ≠ (covE t).1.2 ∧ D.adj (covE t).1.2 v ∧ D.adj v (covE t).1.1 ∧
            ∀ a : Arc D, triHasArc D t a ↔ a.1 = (covE t).1 ∨ a.1 = ((covE t).1.2, v) ∨ a.1 = (v, (covE t).1.1) :=
          fun t => by
            obtain ⟨v, _, h2, h3, h4, h5, harcs⟩ := dirTri_third_vertex (hcovT t)
            exact ⟨v, h3, h2.symm, h4, h5, harcs⟩
        choose oppV hopp1 hopp2 hoppIn hoppOut hoppArcs using hthird_ex
        have hmem_loss : ∀ t : DirTri D, covE t ∈ Closs (oppV t) := fun t => by
          refine Finset.mem_sdiff.mpr ⟨hcovC t, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · have h_in := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2
            exact hOr _ _ (hoppOut t) h_in
          · have h_out := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2
            exact hOr _ _ h_out (hoppIn t)
        have hcard_sigma : (Finset.univ : Finset (DirTri D)).card ≤
            ((Finset.univ : Finset V).sigma Closs).card := by
          refine Finset.card_le_card_of_injOn (fun t : DirTri D => ⟨oppV t, covE t⟩)
            (fun t _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmem_loss t⟩)
            (fun t₁ _ t₂ _ heq => by
              have hv : oppV t₁ = oppV t₂ := congrArg Sigma.fst heq
              have he : covE t₁ = covE t₂ := by
                have := congrArg Sigma.snd heq
                simpa using this
              refine dirTri_eq_of_triHasArc_iff fun a => ?_
              rw [hoppArcs t₁ a, hoppArcs t₂ a, hv, he])
        rwa [Finset.card_sigma] at hcard_sigma
      -- Pigeonhole: pick pivot `v₀` with `(CrossBwd v₀).card ≤ 3 * (Closs v₀).card`.
      have hVne : (Finset.univ : Finset V).Nonempty := by
        obtain ⟨t, _⟩ := hTri; exact ⟨t.1.1, Finset.mem_univ _⟩
      have hex_piv : ∃ v₀ : V, (CrossBwd v₀).card ≤ 3 * (Closs v₀).card := by
        by_contra hno
        push Not at hno
        have hlt : ∑ v : V, 3 * (Closs v).card < ∑ v : V, (CrossBwd v).card :=
          Finset.sum_lt_sum_of_nonempty hVne fun v _ => hno v
        rw [← Finset.mul_sum] at hlt
        omega
      obtain ⟨v₀, hv₀⟩ := hex_piv
      -- Induced subtournaments on `InV v₀` and `OutV v₀`.
      let V1 := {u : V // u ∈ InV v₀}
      let V2 := {w : V // w ∈ OutV v₀}
      let D1 : Digraph V1 := { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
      let D2 : Digraph V2 := { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
      have hT1 : (toCovDigraph D1).IsTournament := fun a b hab => hTour a.1 b.1 (fun h => hab (Subtype.ext h))
      have hT2 : (toCovDigraph D2).IsTournament := fun a b hab => hTour a.1 b.1 (fun h => hab (Subtype.ext h))
      have hdisj_IO : Disjoint (InV v₀) (OutV v₀) :=
        Finset.disjoint_left.mpr fun x h1 h2 => hOr x v₀ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hv0_not_I : v₀ ∉ InV v₀ := fun h => D.loopless v₀ (Finset.mem_filter.mp h).2
      have hv0_not_O : v₀ ∉ OutV v₀ := fun h => D.loopless v₀ (Finset.mem_filter.mp h).2
      have hpartV : (Finset.univ : Finset V) = insert v₀ (InV v₀ ∪ OutV v₀) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, InV, OutV,
          Finset.mem_filter, true_and, true_iff]
        by_cases hx : x = v₀
        · exact Or.inl hx
        · rcases hTour x v₀ hx with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      have hcard_sum : (InV v₀).card + (OutV v₀).card + 1 = n := by
        have h1 : (Finset.univ : Finset V).card = n := by simpa using hn
        rw [hpartV, Finset.card_insert_of_notMem (by simp [hv0_not_I, hv0_not_O]),
            Finset.card_union_of_disjoint hdisj_IO] at h1
        omega
      have hcard1 : Fintype.card V1 = (InV v₀).card := Fintype.card_coe _
      have hcard2 : Fintype.card V2 = (OutV v₀).card := Fintype.card_coe _
      -- Restrict cover `C` to `D1` and `D2`.
      let C1 : Finset (Arc D1) := Finset.univ.filter fun e => (⟨(e.1.1.1, e.1.2.1), e.2⟩ : Arc D) ∈ Cin v₀
      let C2 : Finset (Arc D2) := Finset.univ.filter fun e => (⟨(e.1.1.1, e.1.2.1), e.2⟩ : Arc D) ∈ Cout v₀
      have hC1_card : C1.card ≤ (Cin v₀).card :=
        Finset.card_le_card_of_injOn (fun e : Arc D1 => (⟨(e.1.1.1, e.1.2.1), e.2⟩ : Arc D))
          (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
          (fun e₁ _ e₂ _ h => Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun a : Arc D => a.1.1) h))
            (Subtype.ext (congrArg (fun a : Arc D => a.1.2) h))))
      have hC2_card : C2.card ≤ (Cout v₀).card :=
        Finset.card_le_card_of_injOn (fun e : Arc D2 => (⟨(e.1.1.1, e.1.2.1), e.2⟩ : Arc D))
          (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
          (fun e₁ _ e₂ _ h => Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun a : Arc D => a.1.1) h))
            (Subtype.ext (congrArg (fun a : Arc D => a.1.2) h))))
      have hC1_cov : IsTriCover D1 Finset.univ C1 := fun t _ => by
        let tD : DirTri D := mkTri D t.2.1 t.2.2.1 t.2.2.2.1
        obtain ⟨e, heC, heT⟩ := hC tD (Finset.mem_univ _)
        rcases (triHasArc_mkTri _ _ _ e).mp heT with h | h | h
        · refine ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.1.2, t.1.2.1.2⟩⟩, Or.inl rfl⟩
        · refine ⟨⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.2.1.2, t.1.2.2.2⟩⟩, Or.inr (Or.inl rfl)⟩
        · refine ⟨⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.2.2.2, t.1.1.2⟩⟩, Or.inr (Or.inr rfl)⟩
      have hC2_cov : IsTriCover D2 Finset.univ C2 := fun t _ => by
        let tD : DirTri D := mkTri D t.2.1 t.2.2.1 t.2.2.2.1
        obtain ⟨e, heC, heT⟩ := hC tD (Finset.mem_univ _)
        rcases (triHasArc_mkTri _ _ _ e).mp heT with h | h | h
        · refine ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.1.2, t.1.2.1.2⟩⟩, Or.inl rfl⟩
        · refine ⟨⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.2.1.2, t.1.2.2.2⟩⟩, Or.inr (Or.inl rfl)⟩
        · refine ⟨⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨by convert heC using 1; exact Subtype.ext h.symm, t.1.2.2.2, t.1.1.2⟩⟩, Or.inr (Or.inr rfl)⟩
      obtain ⟨σ1, hσ1⟩ := ih (InV v₀).card (by omega) V1 hcard1 D1 hT1 C1 hC1_cov
      obtain ⟨σ2, hσ2⟩ := ih (OutV v₀).card (by omega) V2 hcard2 D2 hT2 C2 hC2_cov
      -- Concatenate `σ1`, `v₀`, `σ2` into `σ : V ≃ Fin n`.
      let n1 := (InV v₀).card
      let toF (x : V) : Fin n :=
        if hx1 : x ∈ InV v₀ then ⟨(σ1 ⟨x, hx1⟩).1, by have := (σ1 ⟨x, hx1⟩).isLt; omega⟩
        else if hx2 : x ∈ OutV v₀ then ⟨n1 + 1 + (σ2 ⟨x, hx2⟩).1, by have := (σ2 ⟨x, hx2⟩).isLt; omega⟩
        else ⟨n1, by omega⟩
      have htoF_inj : Function.Injective toF := by
        intro x y hxy
        have hval := congrArg Fin.val hxy
        dsimp only [toF] at hval
        by_cases hx1 : x ∈ InV v₀ <;> by_cases hy1 : y ∈ InV v₀
        · simp only [hx1, hy1, ↓reduceDIte] at hval
          exact congrArg Subtype.val (σ1.injective (Fin.ext hval))
        · by_cases hy2 : y ∈ OutV v₀
          · simp only [hx1, hy1, hy2, ↓reduceDIte] at hval
            have := (σ1 ⟨x, hx1⟩).isLt; omega
          · simp only [hx1, hy1, hy2, ↓reduceDIte] at hval
            have := (σ1 ⟨x, hx1⟩).isLt; omega
        · by_cases hx2 : x ∈ OutV v₀
          · simp only [hx1, hy1, hx2, ↓reduceDIte] at hval
            have := (σ1 ⟨y, hy1⟩).isLt; omega
          · simp only [hx1, hy1, hx2, ↓reduceDIte] at hval
            have := (σ1 ⟨y, hy1⟩).isLt; omega
        · by_cases hx2 : x ∈ OutV v₀ <;> by_cases hy2 : y ∈ OutV v₀
          · simp only [hx1, hy1, hx2, hy2, ↓reduceDIte] at hval
            have hval' : (σ2 ⟨x, hx2⟩).1 = (σ2 ⟨y, hy2⟩).1 := by omega
            exact congrArg Subtype.val (σ2.injective (Fin.ext hval'))
          · simp only [hx1, hy1, hx2, hy2, ↓reduceDIte] at hval; omega
          · simp only [hx1, hy1, hx2, hy2, ↓reduceDIte] at hval; omega
          · have hxv : x = v₀ := by
              have hmem : x ∈ insert v₀ (InV v₀ ∪ OutV v₀) := hpartV ▸ Finset.mem_univ x
              simp [hx1, hx2] at hmem; exact hmem
            have hyv : y = v₀ := by
              have hmem : y ∈ insert v₀ (InV v₀ ∪ OutV v₀) := hpartV ▸ Finset.mem_univ y
              simp [hy1, hy2] at hmem; exact hmem
            exact hxv.trans hyv.symm
      have hcard_eq : Fintype.card V = Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
      let σ : V ≃ Fin n := Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩)
      refine ⟨σ, ?_⟩
      let Btot := Finset.univ.filter fun p : V × V => (σ p.1).1 < (σ p.2).1 ∧ D.adj p.2 p.1
      let B1 := (Finset.univ.filter fun p : V1 × V1 => (σ1 p.1).1 < (σ1 p.2).1 ∧ D1.adj p.2 p.1).image
        (fun p => (p.1.1, p.2.1))
      let B2 := (Finset.univ.filter fun p : V2 × V2 => (σ2 p.1).1 < (σ2 p.2).1 ∧ D2.adj p.2 p.1).image
        (fun p => (p.1.1, p.2.1))
      have hBsub : Btot ⊆ B1 ∪ B2 ∪ CrossBwd v₀ := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hxy).2
        change (toF x).1 < (toF y).1 at hlt
        dsimp only [toF] at hlt
        by_cases hx1 : x ∈ InV v₀
        · by_cases hy1 : y ∈ InV v₀
          · simp only [hx1, hy1, ↓reduceDIte] at hlt
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(⟨x, hx1⟩, ⟨y, hy1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩))
          · by_cases hy2 : y ∈ OutV v₀
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hx1, hy2⟩, hadj⟩)
            · have hyv : y = v₀ := by
                have hmem : y ∈ insert v₀ (InV v₀ ∪ OutV v₀) := hpartV ▸ Finset.mem_univ y
                simp [hy1, hy2] at hmem; exact hmem
              subst y
              exact (hOr x v₀ (Finset.mem_filter.mp hx1).2 hadj).elim
        · by_cases hx2 : x ∈ OutV v₀
          · by_cases hy1 : y ∈ InV v₀
            · simp only [hx1, hx2, hy1, ↓reduceDIte] at hlt
              have := (σ1 ⟨y, hy1⟩).isLt; omega
            · by_cases hy2 : y ∈ OutV v₀
              · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hlt
                have hlt2 : (σ2 ⟨x, hx2⟩).1 < (σ2 ⟨y, hy2⟩).1 := by omega
                refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(⟨x, hx2⟩, ⟨y, hy2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, hadj⟩, rfl⟩))
              · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hlt; omega
          · have hxv : x = v₀ := by
              have hmem : x ∈ insert v₀ (InV v₀ ∪ OutV v₀) := hpartV ▸ Finset.mem_univ x
              simp [hx1, hx2] at hmem; exact hmem
            subst x
            by_cases hy1 : y ∈ InV v₀
            · simp only [hv0_not_I, hv0_not_O, hy1, ↓reduceDIte] at hlt
              have := (σ1 ⟨y, hy1⟩).isLt; omega
            · by_cases hy2 : y ∈ OutV v₀
              · exact (hOr v₀ y (Finset.mem_filter.mp hy2).2 hadj).elim
              · simp only [hv0_not_I, hv0_not_O, hy1, hy2, ↓reduceDIte] at hlt; omega
      have hCinOut_disj : Disjoint (Cin v₀) (Cout v₀) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hdisj_IO (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hCinOut_sub : Cin v₀ ∪ Cout v₀ ⊆ C :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hCsplit : (Cin v₀).card + (Cout v₀).card + (Closs v₀).card = C.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hCinOut_sub
        rw [Finset.card_union_of_disjoint hCinOut_disj] at h1
        dsimp only [Closs]; omega
      have hB1_le : B1.card ≤ 3 * (Cin v₀).card :=
        Finset.card_image_le.trans (hσ1.trans (Nat.mul_le_mul_left 3 hC1_card))
      have hB2_le : B2.card ≤ 3 * (Cout v₀).card :=
        Finset.card_image_le.trans (hσ2.trans (Nat.mul_le_mul_left 3 hC2_card))
      have htot_le : Btot.card ≤ B1.card + B2.card + (CrossBwd v₀).card := by
        have h1 := (Finset.card_le_card hBsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le B1 B2
        omega
      change Btot.card ≤ 3 * C.card
      omega
    · -- Triangle-free tournament: transitive, so `inDeg` gives an exact 0-backward-arc ordering!
      have hnoTri : ∀ a b c : V, D.adj a b → D.adj b c → ¬ D.adj c a := fun a b c hab hbc hca =>
        hTri ⟨mkTri D hab hbc hca, Finset.mem_univ _⟩
      have htrans : ∀ a b c : V, D.adj a b → D.adj b c → D.adj a c := by
        intro a b c hab hbc
        have hac : a ≠ c := fun h => hOr a b hab (h ▸ hbc)
        rcases hTour a c hac with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hnoTri a b c hab hbc h).elim
      let inDeg (v : V) : ℕ := (Finset.univ.filter fun u : V => D.adj u v).card
      have hinDeg_lt : ∀ u v : V, D.adj u v → inDeg u < inDeg v := by
        intro u v huv
        refine Finset.card_lt_card ⟨fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans w u v (Finset.mem_filter.mp hw).2 huv⟩, ?_⟩
        intro hsub
        have hu_in : u ∈ Finset.univ.filter fun w : V => D.adj w v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        exact D.loopless u (Finset.mem_filter.mp (hsub hu_in)).2
      have hinDeg_lt_n : ∀ v : V, inDeg v < n := by
        intro v
        have hss : (Finset.univ.filter fun u : V => D.adj u v) ⊂ Finset.univ := by
          refine ⟨Finset.subset_univ _, fun h => ?_⟩
          exact D.loopless v (Finset.mem_filter.mp (h (Finset.mem_univ v))).2
        have hlt := Finset.card_lt_card hss
        rw [Finset.card_univ, hn] at hlt
        exact hlt
      let toF (v : V) : Fin n := ⟨inDeg v, hinDeg_lt_n v⟩
      have htoF_inj : Function.Injective toF := fun u v heq => by
        by_contra hne
        have hval : inDeg u = inDeg v := congrArg Fin.val heq
        rcases hTour u v hne with ⟨h, _⟩ | ⟨h, _⟩
        · have := hinDeg_lt u v h; omega
        · have := hinDeg_lt v u h; omega
      let σ : V ≃ Fin n := Equiv.ofBijective toF
        ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, by rw [Fintype.card_fin]; exact hn⟩)
      refine ⟨σ, ?_⟩
      have hemp : (Finset.univ.filter fun p : V × V => (σ p.1).1 < (σ p.2).1 ∧ D.adj p.2 p.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨u, v⟩ _ ⟨hlt, hvu⟩
        have hlt' : inDeg v < inDeg u := hinDeg_lt v u hvu
        change inDeg u < inDeg v at hlt
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

/-- Minimum-backward-arc ordering satisfies `B ≤ 3 * tauC3 T` and `B ≤ 6 * nuC3 T`. -/
lemma minBwd_le_three_tauC3 {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T) :
    (bwdPairs T).card ≤ 3 * tauC3 T := by
  rw [← tauSel_univ_eq_tauC3]
  obtain ⟨C, hC, hCc⟩ := exists_min_triCover T Finset.univ
  obtain ⟨σ, hσ⟩ := exists_order_bwd_le_three_cover n (Fin n) (Fintype.card_fin n) T hT C hC
  have h1 := hmin σ
  rw [← hCc]
  exact h1.trans hσ

lemma minBwd_le_six_nuC3 {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T) :
    (bwdPairs T).card ≤ 6 * nuC3 T := by
  have h1 := minBwd_le_three_tauC3 hT hmin
  have h2 := tauC3_le_two_nuC3 (isOriented_of_isTournament hT)
  omega

/-- Endpoint half-backward inequality (left endpoint, Astra #128 §4): in a minimum-backward-arc
ordering of a tournament, for any `i < j`, at most `(j - i) / 2` vertices `k ∈ (i, j]` have a
backward arc `k → i`. -/
lemma minBwd_left_deg_le {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {i j : Fin n} (hij : i.1 < j.1) :
    2 * ((bwdPairs T).filter fun p => p.1 = i ∧ p.2.1 ≤ j.1).card ≤ j.1 - i.1 := by
  -- Rotate `i` right to position `j`, shifting `(i, j]` down by `1`.
  let toP (x : Fin n) : Fin n :=
    if x = i then j
    else if h : i.1 < x.1 ∧ x.1 ≤ j.1 then ⟨x.1 - 1, by omega⟩
    else x
  let invP (y : Fin n) : Fin n :=
    if y = j then i
    else if h : i.1 ≤ y.1 ∧ y.1 < j.1 then ⟨y.1 + 1, by have := j.isLt; omega⟩
    else y
  have hleft : Function.LeftInverse invP toP := fun x => by
    dsimp only [toP, invP]
    by_cases hxi : x = i
    · subst x; simp
    · by_cases hmid : i.1 < x.1 ∧ x.1 ≤ j.1
      · rw [ite_eq_right hxi, dite_eq_left hmid]
        have hnej : (⟨x.1 - 1, by omega⟩ : Fin n) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hmid' : i.1 ≤ (⟨x.1 - 1, by omega⟩ : Fin n).1 ∧ (⟨x.1 - 1, by omega⟩ : Fin n).1 < j.1 := by
          dsimp only; omega
        rw [ite_eq_right hnej, dite_eq_left hmid']
        exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hxi, dite_eq_right hmid]
        have hnej : x ≠ j := fun h => hmid ⟨by rw [h]; exact hij, by rw [h]⟩
        have hnot' : ¬ (i.1 ≤ x.1 ∧ x.1 < j.1) := by
          intro h'; apply hmid
          have hne : x.1 ≠ i.1 := fun he => hxi (Fin.ext he)
          omega
        rw [ite_eq_right hnej, dite_eq_right hnot']
  have hright : Function.RightInverse invP toP := fun y => by
    dsimp only [toP, invP]
    by_cases hyj : y = j
    · subst y; simp
    · by_cases hmid : i.1 ≤ y.1 ∧ y.1 < j.1
      · rw [ite_eq_right hyj, dite_eq_left hmid]
        have hnei : (⟨y.1 + 1, by have := j.isLt; omega⟩ : Fin n) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hmid' : i.1 < (⟨y.1 + 1, by have := j.isLt; omega⟩ : Fin n).1 ∧
            (⟨y.1 + 1, by have := j.isLt; omega⟩ : Fin n).1 ≤ j.1 := by
          dsimp only; omega
        rw [ite_eq_right hnei, dite_eq_left hmid']
        exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hyj, dite_eq_right hmid]
        have hnei : y ≠ i := fun h => hmid ⟨by rw [h], by rw [h]; exact hij⟩
        have hnot' : ¬ (i.1 < y.1 ∧ y.1 ≤ j.1) := by
          intro h'; apply hmid
          have hne : y.1 ≠ j.1 := fun he => hyj (Fin.ext he)
          omega
        rw [ite_eq_right hnei, dite_eq_right hnot']
  let π : Equiv.Perm (Fin n) := ⟨toP, invP, hleft, hright⟩
  have hopt := hmin π
  let B0 := bwdPairs T
  let B1 := Finset.univ.filter fun p : Fin n × Fin n => (π p.1).1 < (π p.2).1 ∧ T.adj p.2 p.1
  let Span : Finset (Fin n) := Finset.univ.filter fun k => i.1 < k.1 ∧ k.1 ≤ j.1
  let BwdSpan : Finset (Fin n × Fin n) := B0.filter fun p => p.1 = i ∧ p.2.1 ≤ j.1
  let FwdSpan : Finset (Fin n × Fin n) := Span.filter (fun k => T.adj i k) |>.image fun k => (k, i)
  have horder_pres : ∀ a b : Fin n, a ≠ i → b ≠ i → ((π a).1 < (π b).1 ↔ a.1 < b.1) := by
    intro a b ha hb
    change (toP a).1 < (toP b).1 ↔ a.1 < b.1
    dsimp only [toP]
    rw [ite_eq_right ha, ite_eq_right hb]
    have ha_ne : a.1 ≠ i.1 := fun h => ha (Fin.ext h)
    have hb_ne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
    split_ifs <;> (try dsimp only) <;> omega
  have horder_out : ∀ k : Fin n, k ≠ i → ¬ (i.1 < k.1 ∧ k.1 ≤ j.1) →
      (((π i).1 < (π k).1 ↔ i.1 < k.1) ∧ ((π k).1 < (π i).1 ↔ k.1 < i.1)) := by
    intro k hk hnot
    change ((toP i).1 < (toP k).1 ↔ i.1 < k.1) ∧ ((toP k).1 < (toP i).1 ↔ k.1 < i.1)
    dsimp only [toP]
    rw [ite_eq_left rfl, ite_eq_right hk, dite_eq_right hnot]
    have hk_ne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
    omega
  have hB1_eq : B1 = (B0 \ BwdSpan) ∪ FwdSpan := by
    ext ⟨a, b⟩
    simp only [B1, B0, BwdSpan, FwdSpan, bwdPairs, Span, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hai : a = i
    · subst a
      constructor
      · rintro ⟨hlt, hadj⟩
        have hbi : b ≠ i := fun h => T.loopless i (h ▸ hadj)
        have hnot_mid : ¬ (i.1 < b.1 ∧ b.1 ≤ j.1) := by
          intro hmid
          change (toP i).1 < (toP b).1 at hlt
          dsimp only [toP] at hlt
          rw [ite_eq_left rfl, ite_eq_right hbi, dite_eq_left hmid] at hlt
          dsimp only at hlt; omega
        have hlt' : i.1 < b.1 := (horder_out b hbi hnot_mid).1.mp hlt
        exact Or.inl ⟨⟨hlt', hadj⟩, fun h => hnot_mid ⟨hlt', h.2.2⟩⟩
      · rintro (⟨⟨hlt, hadj⟩, hnot⟩ | ⟨k, ⟨hmid, _⟩, heq⟩)
        · have hbi : b ≠ i := fun h => T.loopless i (h ▸ hadj)
          have hnot_mid : ¬ (i.1 < b.1 ∧ b.1 ≤ j.1) := fun h => hnot ⟨⟨hlt, hadj⟩, rfl, h.2⟩
          exact ⟨(horder_out b hbi hnot_mid).1.mpr hlt, hadj⟩
        · have hk_eq : k = i := (Prod.mk.inj heq).1
          subst k; omega
    · by_cases hbi : b = i
      · subst b
        constructor
        · rintro ⟨hlt, hadj⟩
          by_cases hmid : i.1 < a.1 ∧ a.1 ≤ j.1
          · exact Or.inr ⟨a, ⟨hmid, hadj⟩, rfl⟩
          · have hlt' : a.1 < i.1 := (horder_out a hai hmid).2.mp hlt
            exact Or.inl ⟨⟨hlt', hadj⟩, fun h => hai h.2.1⟩
        · rintro (⟨⟨hlt, hadj⟩, _⟩ | ⟨k, ⟨hmid, hadj⟩, heq⟩)
          · have hnot_mid : ¬ (i.1 < a.1 ∧ a.1 ≤ j.1) := by omega
            exact ⟨(horder_out a hai hnot_mid).2.mpr hlt, hadj⟩
          · have hka : k = a := (Prod.mk.inj heq).1
            subst k
            refine ⟨?_, hadj⟩
            change (toP a).1 < (toP i).1
            dsimp only [toP]
            rw [ite_eq_right hai, dite_eq_left hmid, ite_eq_left rfl]
            dsimp only; omega
      · constructor
        · rintro ⟨hlt, hadj⟩
          exact Or.inl ⟨⟨(horder_pres a b hai hbi).mp hlt, hadj⟩, fun h => hai h.2.1⟩
        · rintro (⟨⟨hlt, hadj⟩, _⟩ | ⟨_, _, heq⟩)
          · exact ⟨(horder_pres a b hai hbi).mpr hlt, hadj⟩
          · exact (hbi (Prod.mk.inj heq).2.symm).elim
  have hBwd_sub : BwdSpan ⊆ B0 := Finset.filter_subset _ _
  have hdisj : Disjoint (B0 \ BwdSpan) FwdSpan := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    obtain ⟨k, hkF, heq⟩ := Finset.mem_image.mp h2
    have hmid := (Finset.mem_filter.mp (Finset.mem_filter.mp hkF).1).2
    have hka : k = a := (Prod.mk.inj heq).1
    have hbi : i = b := (Prod.mk.inj heq).2
    subst k; subst b
    have hlt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
    dsimp only at hlt; omega
  have hB1_card : B1.card = B0.card - BwdSpan.card + FwdSpan.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hBwd_sub
    rw [hB1_eq, Finset.card_union_of_disjoint hdisj]
    omega
  have hSpan_card : Span.card = j.1 - i.1 := by
    rw [← Finset.card_range (j.1 - i.1)]
    refine Finset.card_bij (fun k _ => k.1 - (i.1 + 1))
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ h1 k₂ h2 h => Fin.ext (by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
      (fun m hm => ⟨⟨i.1 + 1 + m, by have := Finset.mem_range.mp hm; have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩,
        by dsimp only; omega⟩)
  have hFwd_card : FwdSpan.card = (Span.filter fun k => T.adj i k).card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hBwd_card : BwdSpan.card = (Span.filter fun k => ¬ T.adj i k).card := by
    refine Finset.card_bij (fun p _ => p.2)
      (fun p hp => by
        obtain ⟨hpB, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hpB).2
        subst hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp2⟩,
          fun hik => isOriented_of_isTournament hT _ _ hik hadj⟩)
      (fun p₁ h1 p₂ h2 h => Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) h)
      (fun k hk => by
        obtain ⟨hkS, hnot⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkS).2
        have hne : i ≠ k := fun h => by subst h; omega
        have hki : T.adj k i := by
          rcases hT i k hne with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hnot h).elim
          · exact h
        exact ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hki⟩, rfl, h2⟩, rfl⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Span) (p := fun k => T.adj i k)
  have hle_B0 : BwdSpan.card ≤ B0.card := Finset.card_le_card hBwd_sub
  change B0.card ≤ B1.card at hopt
  change 2 * BwdSpan.card ≤ j.1 - i.1
  omega

/-- Endpoint half-backward inequality (right endpoint, Astra #128 §4): in a minimum-backward-arc
ordering of a tournament, for any `i < j`, at most `(j - i) / 2` vertices `k ∈ [i, j)` have a
backward arc `j → k`. -/
lemma minBwd_right_deg_le {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {i j : Fin n} (hij : i.1 < j.1) :
    2 * ((bwdPairs T).filter fun p => p.2 = j ∧ i.1 ≤ p.1.1).card ≤ j.1 - i.1 := by
  -- Rotate `j` left to position `i`, shifting `[i, j)` up by `1`.
  let toP (x : Fin n) : Fin n :=
    if x = j then i
    else if h : i.1 ≤ x.1 ∧ x.1 < j.1 then ⟨x.1 + 1, by have := j.isLt; omega⟩
    else x
  let invP (y : Fin n) : Fin n :=
    if y = i then j
    else if h : i.1 < y.1 ∧ y.1 ≤ j.1 then ⟨y.1 - 1, by omega⟩
    else y
  have hleft : Function.LeftInverse invP toP := fun x => by
    dsimp only [toP, invP]
    by_cases hxj : x = j
    · subst x; simp
    · by_cases hmid : i.1 ≤ x.1 ∧ x.1 < j.1
      · rw [ite_eq_right hxj, dite_eq_left hmid]
        have hnei : (⟨x.1 + 1, by have := j.isLt; omega⟩ : Fin n) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hmid' : i.1 < (⟨x.1 + 1, by have := j.isLt; omega⟩ : Fin n).1 ∧
            (⟨x.1 + 1, by have := j.isLt; omega⟩ : Fin n).1 ≤ j.1 := by
          dsimp only; omega
        rw [ite_eq_right hnei, dite_eq_left hmid']
        exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hxj, dite_eq_right hmid]
        have hnei : x ≠ i := fun h => hmid ⟨by rw [h], by rw [h]; exact hij⟩
        have hnot' : ¬ (i.1 < x.1 ∧ x.1 ≤ j.1) := by
          intro h'; apply hmid
          have hne : x.1 ≠ j.1 := fun he => hxj (Fin.ext he)
          omega
        rw [ite_eq_right hnei, dite_eq_right hnot']
  have hright : Function.RightInverse invP toP := fun y => by
    dsimp only [toP, invP]
    by_cases hyi : y = i
    · subst y; simp
    · by_cases hmid : i.1 < y.1 ∧ y.1 ≤ j.1
      · rw [ite_eq_right hyi, dite_eq_left hmid]
        have hnej : (⟨y.1 - 1, by omega⟩ : Fin n) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hmid' : i.1 ≤ (⟨y.1 - 1, by omega⟩ : Fin n).1 ∧
            (⟨y.1 - 1, by omega⟩ : Fin n).1 < j.1 := by
          dsimp only; omega
        rw [ite_eq_right hnej, dite_eq_left hmid']
        exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hyi, dite_eq_right hmid]
        have hnej : y ≠ j := fun h => hmid ⟨by rw [h]; exact hij, by rw [h]⟩
        have hnot' : ¬ (i.1 ≤ y.1 ∧ y.1 < j.1) := by
          intro h'; apply hmid
          have hne : y.1 ≠ i.1 := fun he => hyi (Fin.ext he)
          omega
        rw [ite_eq_right hnej, dite_eq_right hnot']
  let π : Equiv.Perm (Fin n) := ⟨toP, invP, hleft, hright⟩
  have hopt := hmin π
  let B0 := bwdPairs T
  let B1 := Finset.univ.filter fun p : Fin n × Fin n => (π p.1).1 < (π p.2).1 ∧ T.adj p.2 p.1
  let Span : Finset (Fin n) := Finset.univ.filter fun k => i.1 ≤ k.1 ∧ k.1 < j.1
  let BwdSpan : Finset (Fin n × Fin n) := B0.filter fun p => p.2 = j ∧ i.1 ≤ p.1.1
  let FwdSpan : Finset (Fin n × Fin n) := Span.filter (fun k => T.adj k j) |>.image fun k => (j, k)
  have horder_pres : ∀ a b : Fin n, a ≠ j → b ≠ j → ((π a).1 < (π b).1 ↔ a.1 < b.1) := by
    intro a b ha hb
    change (toP a).1 < (toP b).1 ↔ a.1 < b.1
    dsimp only [toP]
    rw [ite_eq_right ha, ite_eq_right hb]
    have ha_ne : a.1 ≠ j.1 := fun h => ha (Fin.ext h)
    have hb_ne : b.1 ≠ j.1 := fun h => hb (Fin.ext h)
    split_ifs <;> (try dsimp only) <;> omega
  have horder_out : ∀ k : Fin n, k ≠ j → ¬ (i.1 ≤ k.1 ∧ k.1 < j.1) →
      (((π j).1 < (π k).1 ↔ j.1 < k.1) ∧ ((π k).1 < (π j).1 ↔ k.1 < j.1)) := by
    intro k hk hnot
    change ((toP j).1 < (toP k).1 ↔ j.1 < k.1) ∧ ((toP k).1 < (toP j).1 ↔ k.1 < j.1)
    dsimp only [toP]
    rw [ite_eq_left rfl, ite_eq_right hk, dite_eq_right hnot]
    have hk_ne : k.1 ≠ j.1 := fun h => hk (Fin.ext h)
    omega
  have hB1_eq : B1 = (B0 \ BwdSpan) ∪ FwdSpan := by
    ext ⟨a, b⟩
    simp only [B1, B0, BwdSpan, FwdSpan, bwdPairs, Span, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hbj : b = j
    · subst b
      constructor
      · rintro ⟨hlt, hadj⟩
        have haj : a ≠ j := fun h => T.loopless j (h ▸ hadj)
        have hnot_mid : ¬ (i.1 ≤ a.1 ∧ a.1 < j.1) := by
          intro hmid
          change (toP a).1 < (toP j).1 at hlt
          dsimp only [toP] at hlt
          rw [ite_eq_right haj, dite_eq_left hmid, ite_eq_left rfl] at hlt
          dsimp only at hlt; omega
        have hlt' : a.1 < j.1 := (horder_out a haj hnot_mid).2.mp hlt
        exact Or.inl ⟨⟨hlt', hadj⟩, fun h => hnot_mid ⟨h.2.2, hlt'⟩⟩
      · rintro (⟨⟨hlt, hadj⟩, hnot⟩ | ⟨k, ⟨hmid, _⟩, heq⟩)
        · have haj : a ≠ j := fun h => T.loopless j (h ▸ hadj)
          have hnot_mid : ¬ (i.1 ≤ a.1 ∧ a.1 < j.1) := fun h => hnot ⟨⟨hlt, hadj⟩, rfl, h.1⟩
          exact ⟨(horder_out a haj hnot_mid).2.mpr hlt, hadj⟩
        · have hkj : k = j := (Prod.mk.inj heq).2
          subst k; omega
    · by_cases haj : a = j
      · subst a
        constructor
        · rintro ⟨hlt, hadj⟩
          by_cases hmid : i.1 ≤ b.1 ∧ b.1 < j.1
          · exact Or.inr ⟨b, ⟨hmid, hadj⟩, rfl⟩
          · have hlt' : j.1 < b.1 := (horder_out b hbj hmid).1.mp hlt
            exact Or.inl ⟨⟨hlt', hadj⟩, fun h => hbj h.2.1⟩
        · rintro (⟨⟨hlt, hadj⟩, _⟩ | ⟨k, ⟨hmid, hadj⟩, heq⟩)
          · have hnot_mid : ¬ (i.1 ≤ b.1 ∧ b.1 < j.1) := by omega
            exact ⟨(horder_out b hbj hnot_mid).1.mpr hlt, hadj⟩
          · have hkb : k = b := (Prod.mk.inj heq).2
            subst k
            refine ⟨?_, hadj⟩
            change (toP j).1 < (toP b).1
            dsimp only [toP]
            rw [ite_eq_left rfl, ite_eq_right hbj, dite_eq_left hmid]
            dsimp only; omega
      · constructor
        · rintro ⟨hlt, hadj⟩
          exact Or.inl ⟨⟨(horder_pres a b haj hbj).mp hlt, hadj⟩, fun h => hbj h.2.1⟩
        · rintro (⟨⟨hlt, hadj⟩, _⟩ | ⟨_, _, heq⟩)
          · exact ⟨(horder_pres a b haj hbj).mpr hlt, hadj⟩
          · exact (haj (Prod.mk.inj heq).1.symm).elim
  have hBwd_sub : BwdSpan ⊆ B0 := Finset.filter_subset _ _
  have hdisj : Disjoint (B0 \ BwdSpan) FwdSpan := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    obtain ⟨k, hkF, heq⟩ := Finset.mem_image.mp h2
    have hmid := (Finset.mem_filter.mp (Finset.mem_filter.mp hkF).1).2
    have haj : j = a := (Prod.mk.inj heq).1
    have hkb : k = b := (Prod.mk.inj heq).2
    subst a; subst k
    have hlt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
    dsimp only at hlt; omega
  have hB1_card : B1.card = B0.card - BwdSpan.card + FwdSpan.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hBwd_sub
    rw [hB1_eq, Finset.card_union_of_disjoint hdisj]
    omega
  have hSpan_card : Span.card = j.1 - i.1 := by
    rw [← Finset.card_range (j.1 - i.1)]
    refine Finset.card_bij (fun k _ => k.1 - i.1)
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ h1 k₂ h2 h => Fin.ext (by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
      (fun m hm => ⟨⟨i.1 + m, by have := Finset.mem_range.mp hm; have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩,
        by dsimp only; omega⟩)
  have hFwd_card : FwdSpan.card = (Span.filter fun k => T.adj k j).card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hBwd_card : BwdSpan.card = (Span.filter fun k => ¬ T.adj k j).card := by
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        obtain ⟨hpB, hp2, hp1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hpB).2
        subst hp2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hlt⟩,
          fun hkj => isOriented_of_isTournament hT _ _ hkj hadj⟩)
      (fun p₁ h1 p₂ h2 h => Prod.ext h ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
      (fun k hk => by
        obtain ⟨hkS, hnot⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkS).2
        have hne : k ≠ j := fun h => by subst h; omega
        have hjk : T.adj j k := by
          rcases hT k j hne with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hnot h).elim
          · exact h
        exact ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hjk⟩, rfl, h1⟩, rfl⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Span) (p := fun k => T.adj k j)
  have hle_B0 : BwdSpan.card ≤ B0.card := Finset.card_le_card hBwd_sub
  change B0.card ≤ B1.card at hopt
  change 2 * BwdSpan.card ≤ j.1 - i.1
  omega

/-- Every backward arc `(i, j) ∈ bwdPairs T` in a minimum-backward-arc tournament ordering has
an interior witness `i < k < j` with `i → k → j`. -/
lemma exists_bwd_witness {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {p : Fin n × Fin n} (hp : p ∈ bwdPairs T) :
    ∃ k : Fin n, p.1.1 < k.1 ∧ k.1 < p.2.1 ∧ T.adj p.1 k ∧ T.adj k p.2 := by
  obtain ⟨hij, hji⟩ := (Finset.mem_filter.mp hp).2
  let Mid : Finset (Fin n) := Finset.univ.filter fun k => p.1.1 < k.1 ∧ k.1 < p.2.1
  let BadL : Finset (Fin n) := Mid.filter fun k => T.adj k p.1
  let BadR : Finset (Fin n) := Mid.filter fun k => T.adj p.2 k
  have hMid_card : Mid.card = p.2.1 - p.1.1 - 1 := by
    rw [← Finset.card_range (p.2.1 - p.1.1 - 1)]
    refine Finset.card_bij (fun k _ => k.1 - (p.1.1 + 1))
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun k₁ h1 k₂ h2 h => Fin.ext (by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
      (fun m hm => ⟨⟨p.1.1 + 1 + m, by have := Finset.mem_range.mp hm; have := p.2.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩,
        by dsimp only; omega⟩)
  have hL_le : BadL.card + 1 ≤ ((bwdPairs T).filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card := by
    let S := (bwdPairs T).filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, rfl, le_rfl⟩
    have hsub : BadL.image (fun k => (p.1, k)) ⊆ S.erase p := fun q hq => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hkM, hkp1⟩ := Finset.mem_filter.mp hk
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkM).2
      refine Finset.mem_erase.mpr ⟨fun heq => by have := congrArg (fun x : Fin n × Fin n => x.2.1) heq; dsimp only at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hkp1⟩, rfl, le_of_lt h2⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at h1
    have h2 := Finset.card_erase_add_one hpS
    change BadL.card + 1 ≤ S.card
    omega
  have hR_le : BadR.card + 1 ≤ ((bwdPairs T).filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card := by
    let S := (bwdPairs T).filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, rfl, le_rfl⟩
    have hsub : BadR.image (fun k => (k, p.2)) ⊆ S.erase p := fun q hq => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hkM, hp2k⟩ := Finset.mem_filter.mp hk
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkM).2
      refine Finset.mem_erase.mpr ⟨fun heq => by have := congrArg (fun x : Fin n × Fin n => x.1.1) heq; dsimp only at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hp2k⟩, rfl, le_of_lt h1⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at h1
    have h2 := Finset.card_erase_add_one hpS
    change BadR.card + 1 ≤ S.card
    omega
  have hhalfL := minBwd_left_deg_le hT hmin hij
  have hhalfR := minBwd_right_deg_le hT hmin hij
  have hlt_mid : (BadL ∪ BadR).card < Mid.card := by
    have hu := Finset.card_union_le BadL BadR
    omega
  obtain ⟨k, hk⟩ := Finset.sdiff_nonempty.mpr fun hsub =>
    absurd (Finset.card_le_card hsub) (not_le.mpr hlt_mid)
  obtain ⟨hkM, hkNot⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkM).2
  have hne1 : p.1 ≠ k := fun h => by subst h; omega
  have hne2 : k ≠ p.2 := fun h => by subst h; omega
  have h1adj : T.adj p.1 k := by
    rcases hT p.1 k hne1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (hkNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkM, h⟩))).elim
  have h2adj : T.adj k p.2 := by
    rcases hT k p.2 hne2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (hkNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, h⟩))).elim
  exact ⟨k, h1, h2, h1adj, h2adj⟩

/-- **Short-Arc Defect Bound (Astra #128 §4):**
In a minimum-backward-arc tournament ordering with `R ≥ 1`, if at least `B / 1000` backward arcs
have length `≤ R`, then with `H₀ = 10^5 * (R + 1)^2` and `r₀ = 3 * (R + 2 * H₀)`:
`(B : ℤ) ≤ (2000 * 2^r₀ * Nat.choose (r₀ + 3) 3 : ℤ) * tuzaDefect T Finset.univ`. -/
lemma tournament_short_arc_defect_bound {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {R : ℕ} (hR : 1 ≤ R)
    (hshort : (bwdPairs T).card ≤ 1000 * (shortBwd T R).card) :
    let H₀ := 10 ^ 5 * (R + 1) ^ 2
    let r₀ := 3 * (R + 2 * H₀)
    ((bwdPairs T).card : ℤ) ≤
      ((2000 * 2 ^ r₀ * Nat.choose (r₀ + 3) 3 : ℕ) : ℤ) * tuzaDefect T Finset.univ := by
  intro H₀ r₀
  have hOr : T.IsOriented := isOriented_of_isTournament hT
  let B := (bwdPairs T).card
  let High : Finset (Fin n) := Finset.univ.filter fun v => H₀ < bwdDeg T v
  have hsum_deg : ∑ v : Fin n, bwdDeg T v = 2 * B := by
    calc ∑ v : Fin n, bwdDeg T v
        = ∑ v : Fin n, ∑ p ∈ bwdPairs T, if p.1 = v ∨ p.2 = v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by simp [bwdDeg]
      _ = ∑ p ∈ bwdPairs T, ∑ v : Fin n, if p.1 = v ∨ p.2 = v then 1 else 0 := Finset.sum_comm
      _ = ∑ _p ∈ bwdPairs T, 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p.1 ≠ p.2 := fun h => by have := bwdPairs_lt hp; rw [h] at this; omega
          have hfilt : (Finset.univ.filter fun v : Fin n => p.1 = v ∨ p.2 = v) = {p.1, p.2} := by
            ext v; simp [eq_comm]
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_pair hne]; rfl
      _ = 2 * B := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hHigh_le : H₀ * High.card ≤ 2 * B := by
    calc H₀ * High.card = ∑ _v ∈ High, H₀ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ High, bwdDeg T v := Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin n, bwdDeg T v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * B := hsum_deg
  -- Choose one interior witness `wit p` for each short backward pair `p`.
  have hwit_ex : ∀ p : Fin n × Fin n, p ∈ bwdPairs T →
      ∃ k : Fin n, p.1.1 < k.1 ∧ k.1 < p.2.1 ∧ T.adj p.1 k ∧ T.adj k p.2 :=
    fun p hp => exists_bwd_witness hT hmin hp
  let wit (p : Fin n × Fin n) : Fin n :=
    if hp : p ∈ bwdPairs T then Classical.choose (hwit_ex p hp) else p.1
  have hwit_spec : ∀ p ∈ bwdPairs T,
      p.1.1 < (wit p).1 ∧ (wit p).1 < p.2.1 ∧ T.adj p.1 (wit p) ∧ T.adj (wit p) p.2 := fun p hp => by
    dsimp only [wit]; rw [dite_eq_left hp]; exact Classical.choose_spec (hwit_ex p hp)
  let BadShort := (shortBwd T R).filter fun p => p.1 ∈ High ∨ p.2 ∈ High ∨ wit p ∈ High
  let GoodShort := shortBwd T R \ BadShort
  -- Each vertex `v` lies in at most `(R + 1)^2` witnessed short triples.
  have hper_v : ∀ v : Fin n,
      ((shortBwd T R).filter fun p => p.1 = v ∨ p.2 = v ∨ wit p = v).card ≤ (R + 1) ^ 2 := by
    intro v
    have hcard_prod : (Finset.range (R + 1) ×ˢ Finset.range (R + 1)).card = (R + 1) ^ 2 := by
      rw [Finset.card_product, Finset.card_range, sq]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (v.1 - p.1.1, p.2.1 - v.1))
      (fun p hp => by
        obtain ⟨hpS, hrole⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hpB, hlen⟩ := Finset.mem_filter.mp hpS
        have hlt := bwdPairs_lt hpB
        have hw := hwit_spec p hpB
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
        · dsimp only; rcases hrole with h | h | h <;> rw [← h] <;> omega
        · dsimp only; rcases hrole with h | h | h <;> rw [← h] <;> omega)
      (fun p₁ h1 p₂ h2 heq => by
        obtain ⟨hp1S, hr1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        obtain ⟨hp2S, hr2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        have hlt1 := bwdPairs_lt (Finset.mem_filter.mp hp1S).1
        have hlt2 := bwdPairs_lt (Finset.mem_filter.mp hp2S).1
        have hw1 := hwit_spec p₁ (Finset.mem_filter.mp hp1S).1
        have hw2 := hwit_spec p₂ (Finset.mem_filter.mp hp2S).1
        have h1lo : p₁.1.1 ≤ v.1 ∧ v.1 ≤ p₁.2.1 := by rcases hr1 with rfl | rfl | hEq <;> omega
        have h2lo : p₂.1.1 ≤ v.1 ∧ v.1 ≤ p₂.2.1 := by rcases hr2 with rfl | rfl | hEq <;> omega
        have hf1 := (Prod.mk.inj heq).1
        have hf2 := (Prod.mk.inj heq).2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hBad_le : BadShort.card ≤ (R + 1) ^ 2 * High.card := by
    have hsub : BadShort ⊆ High.biUnion fun v => (shortBwd T R).filter fun p => p.1 = v ∨ p.2 = v ∨ wit p = v := by
      intro p hp
      obtain ⟨hpS, hrole⟩ := Finset.mem_filter.mp hp
      rcases hrole with h1 | h2 | h3
      · exact Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_filter.mpr ⟨hpS, Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨p.2, h2, Finset.mem_filter.mpr ⟨hpS, Or.inr (Or.inl rfl)⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨wit p, h3, Finset.mem_filter.mpr ⟨hpS, Or.inr (Or.inr rfl)⟩⟩
    calc BadShort.card
        ≤ (High.biUnion fun v => (shortBwd T R).filter fun p => p.1 = v ∨ p.2 = v ∨ wit p = v).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ v ∈ High, ((shortBwd T R).filter fun p => p.1 = v ∨ p.2 = v ∨ wit p = v).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ High, (R + 1) ^ 2 := Finset.sum_le_sum fun v _ => hper_v v
      _ = (R + 1) ^ 2 * High.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hGood_ge : B ≤ 2000 * GoodShort.card := by
    have h1 : 10 ^ 5 * BadShort.card ≤ 2 * B := by
      calc 10 ^ 5 * BadShort.card
          ≤ 10 ^ 5 * ((R + 1) ^ 2 * High.card) := Nat.mul_le_mul_left _ hBad_le
        _ = H₀ * High.card := by dsimp only [H₀]; ring
        _ ≤ 2 * B := hHigh_le
    have h2 : GoodShort.card + BadShort.card = (shortBwd T R).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  -- Map `GoodShort` injectively to directed triangles of `triLoad ≤ r₀`.
  have hGood_sub : GoodShort ⊆ bwdPairs T :=
    (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  -- Helper: any arc `e = (u, v)` with low-degree endpoints (`u, v ∉ High`) and span `≤ R`
  -- has `arcMult T Finset.univ e ≤ R + 2 * H₀`.
  have harc_mult_le : ∀ e : Arc T, e.1.1 ∉ High → e.1.2 ∉ High →
      (max e.1.1.1 e.1.2.1 - min e.1.1.1 e.1.2.1) ≤ R →
      arcMult T Finset.univ e ≤ R + 2 * H₀ := by
    intro e huNot hvNot hspan
    let u := e.1.1; let v := e.1.2
    have hu_deg : bwdDeg T u ≤ H₀ := not_lt.mp fun h => huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv_deg : bwdDeg T v ≤ H₀ := not_lt.mp fun h => hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let TrisE := (Finset.univ : Finset (DirTri T)).filter fun t => triHasArc T t e
    have hthird_ex : ∀ t ∈ TrisE, ∃ w : Fin n,
        w ≠ u ∧ w ≠ v ∧ T.adj v w ∧ T.adj w u ∧
        ∀ a : Arc T, triHasArc T t a ↔ a.1 = (u, v) ∨ a.1 = (v, w) ∨ a.1 = (w, u) := fun t ht => by
      obtain ⟨w, _, h2, h3, h4, h5, harcs⟩ := dirTri_third_vertex (Finset.mem_filter.mp ht).2
      exact ⟨w, h3, h2.symm, h4, h5, harcs⟩
    let thirdV (t : DirTri T) : Fin n :=
      if ht : t ∈ TrisE then Classical.choose (hthird_ex t ht) else u
    have hthird_spec : ∀ t ∈ TrisE,
        thirdV t ≠ u ∧ thirdV t ≠ v ∧ T.adj v (thirdV t) ∧ T.adj (thirdV t) u ∧
        ∀ a : Arc T, triHasArc T t a ↔ a.1 = (u, v) ∨ a.1 = (v, thirdV t) ∨ a.1 = (thirdV t, u) := by
      intro t ht; dsimp only [thirdV]; rw [dite_eq_left ht]; exact Classical.choose_spec (hthird_ex t ht)
    have hinj_w : Set.InjOn thirdV TrisE := fun t₁ h1 t₂ h2 heq => by
      refine dirTri_eq_of_triHasArc_iff fun a => ?_
      rw [(hthird_spec t₁ h1).2.2.2.2 a, (hthird_spec t₂ h2).2.2.2.2 a, heq]
    let W := TrisE.image thirdV
    have hcard_eq : TrisE.card = W.card := (Finset.card_image_of_injOn hinj_w).symm
    let W_mid := W.filter fun w => min u.1 v.1 ≤ w.1 ∧ w.1 ≤ max u.1 v.1
    let W_lo := W.filter fun w => w.1 < min u.1 v.1
    let W_hi := W.filter fun w => max u.1 v.1 < w.1
    have hW_sub : W ⊆ W_mid ∪ W_lo ∪ W_hi := fun w hw => by
      by_cases h1 : w.1 < min u.1 v.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
      · by_cases h2 : max u.1 v.1 < w.1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, by omega, by omega⟩))
    have hmid_le : W_mid.card ≤ R := by
      rw [← Finset.card_range R]
      refine Finset.card_le_card_of_injOn (fun w : Fin n => w.1 - min u.1 v.1 - 1)
        (fun w hw => by
          obtain ⟨hwW, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwW
          have hne_u := (hthird_spec t ht).1
          have hne_v := (hthird_spec t ht).2.1
          have hgt : min u.1 v.1 < (thirdV t).1 := by
            have hu1 : (thirdV t).1 ≠ u.1 := fun h => hne_u (Fin.ext h)
            have hv1 : (thirdV t).1 ≠ v.1 := fun h => hne_v (Fin.ext h)
            omega
          have hlt : (thirdV t).1 < max u.1 v.1 := by
            have hu1 : (thirdV t).1 ≠ u.1 := fun h => hne_u (Fin.ext h)
            have hv1 : (thirdV t).1 ≠ v.1 := fun h => hne_v (Fin.ext h)
            omega
          exact Finset.mem_range.mpr (by dsimp only; omega))
        (fun w₁ h1 w₂ h2 heq => by
          obtain ⟨hw1W, hlo1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
          obtain ⟨hw2W, hlo2, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
          obtain ⟨t₁, ht1, rfl⟩ := Finset.mem_image.mp hw1W
          obtain ⟨t₂, ht2, rfl⟩ := Finset.mem_image.mp hw2W
          have hne1u : (thirdV t₁).1 ≠ u.1 := fun h => (hthird_spec t₁ ht1).1 (Fin.ext h)
          have hne1v : (thirdV t₁).1 ≠ v.1 := fun h => (hthird_spec t₁ ht1).2.1 (Fin.ext h)
          have hne2u : (thirdV t₂).1 ≠ u.1 := fun h => (hthird_spec t₂ ht2).1 (Fin.ext h)
          have hne2v : (thirdV t₂).1 ≠ v.1 := fun h => (hthird_spec t₂ ht2).2.1 (Fin.ext h)
          dsimp only at heq
          exact Fin.ext (by omega))
    have hlo_le : W_lo.card ≤ bwdDeg T v :=
      Finset.card_le_card_of_injOn (fun w : Fin n => (w, v))
        (fun w hw => by
          obtain ⟨hwW, hlt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwW
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, (hthird_spec t ht).2.2.1⟩, Or.inr rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)
    have hhi_le : W_hi.card ≤ bwdDeg T u :=
      Finset.card_le_card_of_injOn (fun w : Fin n => (u, w))
        (fun w hw => by
          obtain ⟨hwW, hgt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwW
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, (hthird_spec t ht).2.2.2.1⟩, Or.inl rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
    have htot := (Finset.card_le_card hW_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    change TrisE.card ≤ R + 2 * H₀
    omega
  have hGood_le_filt : GoodShort.card ≤
      ((Finset.univ : Finset (DirTri T)).filter fun t => triLoad T Finset.univ t ≤ r₀).card := by
    by_cases hGne : GoodShort.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hGne
      let mkGood (p : Fin n × Fin n) (hp : p ∈ bwdPairs T) : DirTri T :=
        mkTri T (hwit_spec p hp).2.2.1 (hwit_spec p hp).2.2.2 (bwdPairs_adj hp)
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : p ∈ bwdPairs T then mkGood p hp else mkGood p₀ (hGood_sub hp₀))
        (fun p hp => by
          have hpG : p ∈ GoodShort := Finset.mem_coe.mp hp
          have hpB : p ∈ bwdPairs T := hGood_sub hpG
          simp only [Finset.mem_coe]
          rw [dite_eq_left hpB]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨hpS, hnotB⟩ := Finset.mem_sdiff.mp hpG
          have hlen : p.2.1 - p.1.1 ≤ R := (Finset.mem_filter.mp hpS).2
          have hw := hwit_spec p hpB
          have hn1 : p.1 ∉ High := fun h => hnotB (Finset.mem_filter.mpr ⟨hpS, Or.inl h⟩)
          have hn2 : p.2 ∉ High := fun h => hnotB (Finset.mem_filter.mpr ⟨hpS, Or.inr (Or.inl h)⟩)
          have hnw : wit p ∉ High := fun h => hnotB (Finset.mem_filter.mpr ⟨hpS, Or.inr (Or.inr h)⟩)
          have hper_arc : ∀ e ∈ triArcs T (mkGood p hpB), arcMult T Finset.univ e ≤ R + 2 * H₀ := by
            intro e he
            rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp he) with h | h | h
            · have h1 : e.1.1 = p.1 := by rw [h]
              have h2 : e.1.2 = wit p := by rw [h]
              exact harc_mult_le e (h1 ▸ hn1) (h2 ▸ hnw) (by rw [h1, h2]; omega)
            · have h1 : e.1.1 = wit p := by rw [h]
              have h2 : e.1.2 = p.2 := by rw [h]
              exact harc_mult_le e (h1 ▸ hnw) (h2 ▸ hn2) (by rw [h1, h2]; omega)
            · have h1 : e.1.1 = p.2 := by rw [h]
              have h2 : e.1.2 = p.1 := by rw [h]
              exact harc_mult_le e (h1 ▸ hn2) (h2 ▸ hn1) (by rw [h1, h2]; omega)
          calc triLoad T Finset.univ (mkGood p hpB)
              = ∑ e ∈ triArcs T (mkGood p hpB), (arcMult T Finset.univ e - 1) := rfl
            _ ≤ ∑ _e ∈ triArcs T (mkGood p hpB), (R + 2 * H₀) :=
                Finset.sum_le_sum fun e he => Nat.sub_le_of_le_add ((hper_arc e he).trans (Nat.le_succ _))
            _ = 3 * (R + 2 * H₀) := by rw [Finset.sum_const, triArcs_card, smul_eq_mul])
        (fun p₁ h1 p₂ h2 heq => by
          have hp1 := hGood_sub (Finset.mem_coe.mp h1)
          have hp2 := hGood_sub (Finset.mem_coe.mp h2)
          dsimp only at heq
          rw [dite_eq_left hp1, dite_eq_left hp2] at heq
          -- Unique backward arc of `mkGood p₁ hp1` is `(p₁.2, p₁.1)`.
          have hhas : triHasArc T (mkGood p₂ hp2) ⟨(p₁.2, p₁.1), bwdPairs_adj hp1⟩ := by
            rw [← heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inr rfl))
          have hlt1 := bwdPairs_lt hp1
          have hw2 := hwit_spec p₂ hp2
          rcases (triHasArc_mkTri _ _ _ _).mp hhas with h | h | h
          · have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
            dsimp only at ha hb; omega
          · have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
            dsimp only at ha hb; omega
          · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hGne, Finset.card_empty]
      exact Nat.zero_le _
  have hdef := bounded_load_defect_bound hOr (Finset.univ : Finset (DirTri T)) r₀
  have h1 : (B : ℤ) ≤ 2000 * (GoodShort.card : ℤ) := by exact_mod_cast hGood_ge
  have h2 : (GoodShort.card : ℤ) ≤ (((Finset.univ : Finset (DirTri T)).filter fun t => triLoad T Finset.univ t ≤ r₀).card : ℤ) := by
    exact_mod_cast hGood_le_filt
  have hmul : 2000 * (GoodShort.card : ℤ) ≤
      2000 * (((2 ^ r₀ * Nat.choose (r₀ + 3) 3 : ℕ) : ℤ) * tuzaDefect T Finset.univ) :=
    mul_le_mul_of_nonneg_left (h2.trans hdef) (by norm_num)
  have hcast : ((2000 * 2 ^ r₀ * Nat.choose (r₀ + 3) 3 : ℕ) : ℤ) =
      2000 * ((2 ^ r₀ * Nat.choose (r₀ + 3) 3 : ℕ) : ℤ) := by
    rw [Nat.mul_assoc, Nat.cast_mul]; rfl
  rw [hcast]
  linarith

/-! ### Interval-Block Partition Helpers & Sparse Crossing Lemma (§4) -/

/-- Unique block containing position `x` in an interval partition `blocks` of `Fin n`. -/
private noncomputable def blkOf {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) (x : Fin n) : Finset (Fin n) :=
  Classical.choose (Finset.mem_biUnion.mp (by rw [hpart.2.2.1]; exact Finset.mem_univ x))

private lemma blkOf_spec {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) (x : Fin n) :
    blkOf hpart x ∈ blocks ∧ x ∈ blkOf hpart x :=
  Classical.choose_spec (Finset.mem_biUnion.mp (by rw [hpart.2.2.1]; exact Finset.mem_univ x))

private lemma blkOf_eq_of_mem {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) {P : Finset (Fin n)} {x : Fin n}
    (hP : P ∈ blocks) (hx : x ∈ P) :
    blkOf hpart x = P := by
  have h1 := blkOf_spec hpart x
  by_contra hne
  exact Finset.disjoint_left.mp (hpart.2.1 h1.1 hP hne) h1.2 hx

private lemma isCrossing_iff_blkOf_ne {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) (u v : Fin n) :
    IsCrossing blocks (u, v) ↔ blkOf hpart u ≠ blkOf hpart v := by
  constructor
  · intro hcr heq
    have hu := blkOf_spec hpart u
    have hv := blkOf_spec hpart v
    exact hcr (blkOf hpart u) hu.1 ⟨hu.2, heq ▸ hv.2⟩
  · intro hne P hP ⟨hu, hv⟩
    exact hne ((blkOf_eq_of_mem hpart hP hu).trans (blkOf_eq_of_mem hpart hP hv).symm)

private lemma block_span_eq_card {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) {P : Finset (Fin n)} (hP : P ∈ blocks) :
    (P.max' (hpart.1 P hP)).1 - (P.min' (hpart.1 P hP)).1 + 1 = P.card := by
  let pMin := P.min' (hpart.1 P hP)
  let pMax := P.max' (hpart.1 P hP)
  have hmin_mem : pMin ∈ P := Finset.min'_mem P _
  have hmax_mem : pMax ∈ P := Finset.max'_mem P _
  have hle : pMin.1 ≤ pMax.1 := Finset.min'_le P pMax hmax_mem
  have hPeq : P = Finset.univ.filter fun z : Fin n => pMin.1 ≤ z.1 ∧ z.1 ≤ pMax.1 := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz; exact ⟨Finset.min'_le P z hz, Finset.le_max' P z hz⟩
    · rintro ⟨h1, h2⟩; exact hpart.2.2.2 P hP pMin hmin_mem pMax hmax_mem z h1 h2
  change pMax.1 - pMin.1 + 1 = P.card
  rw [hPeq, ← Finset.card_range (pMax.1 - pMin.1 + 1)]
  symm
  refine Finset.card_bij (fun z _ => z.1 - pMin.1)
    (fun z hz => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hz).2; omega))
    (fun z₁ h1 z₂ h2 h => Fin.ext (by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
    (fun m hm => ⟨⟨pMin.1 + m, by have := Finset.mem_range.mp hm; have := pMax.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩,
      by dsimp only; omega⟩)

private lemma block_dist_lt_card {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) {P : Finset (Fin n)} (hP : P ∈ blocks)
    {x y : Fin n} (hx : x ∈ P) (hy : y ∈ P) (hxy : x.1 ≤ y.1) :
    y.1 - x.1 < P.card := by
  have h1 := Finset.min'_le P x hx
  have h2 := Finset.le_max' P y hy
  have hsp := block_span_eq_card hpart hP
  change (P.min' (hpart.1 P hP)).1 ≤ x.1 at h1
  change y.1 ≤ (P.max' (hpart.1 P hP)).1 at h2
  omega

private lemma blkMin_lt_of_lt_of_ne {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) {u v : Fin n}
    (huv : u.1 < v.1) (hne : blkOf hpart u ≠ blkOf hpart v) :
    ((blkOf hpart u).min' (hpart.1 _ (blkOf_spec hpart u).1)).1 <
      ((blkOf hpart v).min' (hpart.1 _ (blkOf_spec hpart v).1)).1 := by
  let Pu := blkOf hpart u; let Pv := blkOf hpart v
  have hPu := blkOf_spec hpart u; have hPv := blkOf_spec hpart v
  change (Pu.min' (hpart.1 Pu hPu.1)).1 < (Pv.min' (hpart.1 Pv hPv.1)).1
  by_contra hge
  have hmu_le : (Pu.min' (hpart.1 Pu hPu.1)).1 ≤ u.1 := Finset.min'_le Pu u hPu.2
  have hmv_mem : Pv.min' (hpart.1 Pv hPv.1) ∈ Pv := Finset.min'_mem Pv _
  have hu_in_Pv : u ∈ Pv :=
    hpart.2.2.2 Pv hPv.1 (Pv.min' (hpart.1 Pv hPv.1)) hmv_mem v hPv.2 u (by omega) (le_of_lt huv)
  exact hne (blkOf_eq_of_mem hpart hPv.1 hu_in_Pv)

/-- Loss 1 of the Sparse Crossing Lemma: candidates whose endpoint block exceeds `δ * ℓ` number
at most `B / 10000`. -/
private lemma sparse_crossing_badBlk_bound {n : ℕ} {T : Digraph (Fin n)}
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks)
    {a : ℝ} (ha_pos : 0 < a)
    (hsq : (∑ P ∈ blocks.filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2) ≤
      121 * ((10 ^ 6 : ℕ) : ℝ) ^ 2 * ((bwdPairs T).card : ℝ) / a)
    (S₀ : Finset (Fin n × Fin n))
    (hS₀_sub : S₀ ⊆ bwdPairs T)
    (hS₀_len : ∀ p ∈ S₀, (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hS₀_sparse : ∀ p ∈ S₀, ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
      (intervalCount (bwdPairs T) l r : ℝ) ≤ ((1 / 10 ^ 32 : ℝ) * a) * ((r - l + 1 : ℕ) : ℝ) ^ 2) :
    ((S₀.filter fun p =>
      (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.1).card : ℝ) ∨
      (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.2).card : ℝ)).card : ℝ) ≤
      (1 / 10000 : ℝ) * ((bwdPairs T).card : ℝ) := by
  let Bset := bwdPairs T
  let b : ℝ := (1 / 10 ^ 32 : ℝ) * a
  let Sbad := S₀.filter fun p =>
    (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.1).card : ℝ) ∨
    (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.2).card : ℝ)
  let NS := blocks.filter fun P => 1 < P.card
  let Buck (P : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    Sbad.filter fun p =>
      (blkOf hpart p.1 = P ∧ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < (P.card : ℝ)) ∨
      (blkOf hpart p.2 = P ∧ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) < (P.card : ℝ))
  have hsub : Sbad ⊆ NS.biUnion Buck := by
    intro p hp
    obtain ⟨hp0, hbig⟩ := Finset.mem_filter.mp hp
    have hlen := hS₀_len p hp0
    rcases hbig with h1 | h2
    · have hgt1 : 1 < (blkOf hpart p.1).card := by
        have hR : (1 : ℝ) < ((blkOf hpart p.1).card : ℝ) := by linarith
        exact_mod_cast hR
      exact Finset.mem_biUnion.mpr ⟨blkOf hpart p.1,
        Finset.mem_filter.mpr ⟨(blkOf_spec hpart p.1).1, hgt1⟩,
        Finset.mem_filter.mpr ⟨hp, Or.inl ⟨rfl, h1⟩⟩⟩
    · have hgt1 : 1 < (blkOf hpart p.2).card := by
        have hR : (1 : ℝ) < ((blkOf hpart p.2).card : ℝ) := by linarith
        exact_mod_cast hR
      exact Finset.mem_biUnion.mpr ⟨blkOf hpart p.2,
        Finset.mem_filter.mpr ⟨(blkOf_spec hpart p.2).1, hgt1⟩,
        Finset.mem_filter.mpr ⟨hp, Or.inr ⟨rfl, h2⟩⟩⟩
  have hper_P : ∀ P ∈ NS, ((Buck P).card : ℝ) ≤ 25 * b * (10 ^ 12 : ℝ) * (P.card : ℝ) ^ 2 := by
    intro P hPNS
    have hP : P ∈ blocks := (Finset.mem_filter.mp hPNS).1
    by_cases hBne : (Buck P).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hBne
      let pMin := (P.min' (hpart.1 P hP)).1
      let pMax := (P.max' (hpart.1 P hP)).1
      have hsp := block_span_eq_card hpart hP
      let pad := 10 ^ 6 * P.card
      let lP := pMin - pad
      let rP := min (n - 1) (pMax + pad)
      have hrP_lt : rP < n := by
        have := (P.max' (hpart.1 P hP)).isLt; omega
      have hin_int : ∀ p ∈ Buck P, lP ≤ p.1.1 ∧ p.2.1 ≤ rP := by
        intro p hp
        obtain ⟨hpBad, hside⟩ := Finset.mem_filter.mp hp
        have hpB : p ∈ Bset := hS₀_sub (Finset.mem_filter.mp hpBad).1
        have hlt := bwdPairs_lt hpB
        have hlen_le : p.2.1 - p.1.1 ≤ pad := by
          have hR : ((p.2.1 - p.1.1 : ℕ) : ℝ) < (pad : ℝ) := by
            dsimp only [pad]; push_cast
            rcases hside with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
          exact Nat.le_of_lt (by exact_mod_cast hR)
        have hp2n : p.2.1 ≤ n - 1 := by have := p.2.isLt; omega
        rcases hside with ⟨heq, _⟩ | ⟨heq, _⟩
        · have hp1P : p.1 ∈ P := heq ▸ (blkOf_spec hpart p.1).2
          have h1 : pMin ≤ p.1.1 := Finset.min'_le P p.1 hp1P
          have h2 : p.1.1 ≤ pMax := Finset.le_max' P p.1 hp1P
          exact ⟨by omega, le_min hp2n (by omega)⟩
        · have hp2P : p.2 ∈ P := heq ▸ (blkOf_spec hpart p.2).2
          have h1 : pMin ≤ p.2.1 := Finset.min'_le P p.2 hp2P
          have h2 : p.2.1 ≤ pMax := Finset.le_max' P p.2 hp2P
          exact ⟨by omega, le_min hp2n (by omega)⟩
      have hBuck_sub : Buck P ⊆ Bset.filter fun p => lP ≤ p.1.1 ∧ p.2.1 ≤ rP := fun p hp =>
        Finset.mem_filter.mpr ⟨hS₀_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, hin_int p hp⟩
      have hcard_le : ((Buck P).card : ℝ) ≤ (intervalCount Bset lP rP : ℝ) := by
        exact_mod_cast Finset.card_le_card hBuck_sub
      have hp₀0 : p₀ ∈ S₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1
      have hp₀_in := hin_int p₀ hp₀
      have hsp_p0 := hS₀_sparse p₀ hp₀0 lP rP hp₀_in.1 hp₀_in.2 hrP_lt
      have hlen_int : rP - lP + 1 ≤ 5 * 10 ^ 6 * P.card := by
        have h1 : rP ≤ pMax + pad := min_le_right _ _
        have h2 : pMin ≤ pMax := Finset.min'_le P _ (Finset.max'_mem P _)
        dsimp only [pad, lP]; omega
      have hlen_R : ((rP - lP + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (10 ^ 6 : ℝ) * (P.card : ℝ)) ^ 2 := by
        have hc : ((rP - lP + 1 : ℕ) : ℝ) ≤ 5 * (10 ^ 6 : ℝ) * (P.card : ℝ) := by exact_mod_cast hlen_int
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      calc ((Buck P).card : ℝ) ≤ (intervalCount Bset lP rP : ℝ) := hcard_le
        _ ≤ b * ((rP - lP + 1 : ℕ) : ℝ) ^ 2 := hsp_p0
        _ ≤ b * (5 * (10 ^ 6 : ℝ) * (P.card : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hlen_R hb_nn
        _ = 25 * b * (10 ^ 12 : ℝ) * (P.card : ℝ) ^ 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty, Nat.cast_zero]
      dsimp only [b]; positivity
  have hsum_le : (Sbad.card : ℝ) ≤ 25 * b * (10 ^ 12 : ℝ) * ∑ P ∈ NS, (P.card : ℝ) ^ 2 := by
    have hnat : Sbad.card ≤ ∑ P ∈ NS, (Buck P).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (Sbad.card : ℝ) ≤ ∑ P ∈ NS, ((Buck P).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ P ∈ NS, (25 * b * (10 ^ 12 : ℝ) * (P.card : ℝ) ^ 2) := Finset.sum_le_sum hper_P
      _ = 25 * b * (10 ^ 12 : ℝ) * ∑ P ∈ NS, (P.card : ℝ) ^ 2 := (Finset.mul_sum ..).symm
  have hcoef_nn : 0 ≤ 25 * b * (10 ^ 12 : ℝ) := by dsimp only [b]; positivity
  have hmul := mul_le_mul_of_nonneg_left hsq hcoef_nn
  have hprod_eq : 25 * b * (10 ^ 12 : ℝ) * (121 * ((10 ^ 6 : ℕ) : ℝ) ^ 2 * ((bwdPairs T).card : ℝ) / a) =
      (3025 / 10 ^ 8 : ℝ) * ((bwdPairs T).card : ℝ) := by
    dsimp only [b]; push_cast; field_simp [ne_of_gt ha_pos]; ring
  have hmul' : 25 * b * (10 ^ 12 : ℝ) * ∑ P ∈ NS, (P.card : ℝ) ^ 2 ≤
      (3025 / 10 ^ 8 : ℝ) * ((bwdPairs T).card : ℝ) := hmul.trans_eq hprod_eq
  have hB_nn : (0 : ℝ) ≤ ((bwdPairs T).card : ℝ) := Nat.cast_nonneg _
  change (Sbad.card : ℝ) ≤ (1 / 10000 : ℝ) * ((bwdPairs T).card : ℝ)
  linarith [hsum_le, hmul', hB_nn]

/-- State of the greedy sparse crossing triangle packing algorithm. -/
private structure GreedyState (n : ℕ) where
  packed : Finset (Fin n × Fin n × Fin n)
  failL  : Fin n → Finset (Fin n × Fin n)
  failR  : Fin n → Finset (Fin n × Fin n)

/-- Forward arcs `{(i, k), (k, j)}` already consumed by `st.packed`. -/
private def usedFwdArcs {n : ℕ} (st : GreedyState n) : Finset (Fin n × Fin n) :=
  st.packed.biUnion fun q => {(q.1, q.2.1), (q.2.1, q.2.2)}

/-- Number of packed triples in `st.packed` using vertex `v` as their middle vertex. -/
private def midCount {n : ℕ} (st : GreedyState n) (v : Fin n) : ℕ :=
  (st.packed.filter fun q => q.2.1 = v).card

/-- Full inductive invariant of `GreedyState` along the length-sorted candidate list. -/
private def GreedyInv {n : ℕ} (T : Digraph (Fin n)) {blocks : Finset (Finset (Fin n))}
    (hpart : IsIntervalPartition n blocks) (proc : List (Fin n × Fin n)) (st : GreedyState n) : Prop :=
  (∀ q ∈ st.packed,
    (q.1, q.2.2) ∈ proc ∧ q.1.1 < q.2.1.1 ∧ q.2.1.1 < q.2.2.1 ∧
    q.2.1 ∉ blkOf hpart q.1 ∧ q.2.1 ∉ blkOf hpart q.2.2 ∧
    T.adj q.1 q.2.1 ∧ T.adj q.2.1 q.2.2) ∧
  (∀ q₁ ∈ st.packed, ∀ q₂ ∈ st.packed, q₁ ≠ q₂ →
    (q₁.1, q₁.2.2) ≠ (q₂.1, q₂.2.2) ∧
    Disjoint ({(q₁.1, q₁.2.1), (q₁.2.1, q₁.2.2)} : Finset (Fin n × Fin n))
             {(q₂.1, q₂.2.1), (q₂.2.1, q₂.2.2)}) ∧
  (∀ u : Fin n, (∀ r ∈ st.failL u, r ∈ proc ∧ r.1 = u) ∧ (∀ r ∈ st.failR u, r ∈ proc ∧ r.2 = u)) ∧
  (∀ q ∈ st.packed, ∀ u : Fin n, (q.1, q.2.2) ∉ st.failL u ∧ (q.1, q.2.2) ∉ st.failR u) ∧
  proc.length = st.packed.card + (∑ u : Fin n, (st.failL u).card) + (∑ u : Fin n, (st.failR u).card) ∧
  (∀ v : Fin n, ∀ ℓ : ℕ, (∀ q ∈ st.packed, q.2.2.1 - q.1.1 ≤ ℓ) →
    (midCount st v : ℝ) < (1 / 10 ^ 6 : ℝ) * (ℓ : ℝ) + 1) ∧
  (∀ u : Fin n, ((st.failL u).card : ℝ) ≤
    27 * (1 / 10 ^ 6 : ℝ) * (((bwdPairs T).filter fun q => q.1 = u).card : ℝ)) ∧
  (∀ u : Fin n, ((st.failR u).card : ℝ) ≤
    27 * (1 / 10 ^ 6 : ℝ) * (((bwdPairs T).filter fun q => q.2 = u).card : ℝ))

/-- One step of the greedy sparse crossing packing algorithm: given a new candidate `p = (i, j)`
with length `ℓ ≥ 10^6`, sparse intervals at level `b ≤ 10^(-32)`, small endpoint blocks `≤ δ ℓ`,
at least one light endpoint (`< δ ℓ`), and `ℓ ≥` every previously processed length, either pack a
valid arc-disjoint crossing triangle on `p` or charge one failure to the charged endpoint while
preserving `GreedyInv`. -/
private lemma sparse_crossing_greedy_step {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks)
    {b : ℝ} (hb_le : b ≤ 1 / 10 ^ 32)
    {proc : List (Fin n × Fin n)} {st : GreedyState n}
    (hinv : GreedyInv T hpart proc st)
    (hproc_sub : ∀ r ∈ proc, r ∈ bwdPairs T)
    {p : Fin n × Fin n} (hpB : p ∈ bwdPairs T) (hpNotProc : p ∉ proc)
    (hp_len : (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hp_sparse : ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
      (intervalCount (bwdPairs T) l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2)
    (hp_blkL : ((blkOf hpart p.1).card : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hp_blkR : ((blkOf hpart p.2).card : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hp_light :
      (((bwdPairs T).filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card : ℝ) <
        (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) ∨
      (((bwdPairs T).filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card : ℝ) <
        (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hprev_len : ∀ r ∈ proc, r.2.1 - r.1.1 ≤ p.2.1 - p.1.1) :
    ∃ st' : GreedyState n, GreedyInv T hpart (p :: proc) st' := by
  let δ : ℝ := 1 / 10 ^ 6
  let i := p.1; let j := p.2; let ℓ := j.1 - i.1
  have hij : i.1 < j.1 := bwdPairs_lt hpB
  have hℓ_ge : 10 ^ 6 ≤ ℓ := by exact_mod_cast hp_len
  have hδℓ_ge1 : (1 : ℝ) ≤ δ * (ℓ : ℝ) := by
    have : (10 ^ 6 : ℝ) ≤ (ℓ : ℝ) := hp_len
    dsimp only [δ]; linarith
  have hpacked_len : ∀ q ∈ st.packed, q.2.2.1 - q.1.1 ≤ ℓ := fun q hq =>
    hprev_len (q.1, q.2.2) (hinv.1 q hq).1
  have hmid_cur : ∀ v : Fin n, (midCount st v : ℝ) < δ * (ℓ : ℝ) + 1 := fun v =>
    hinv.2.2.2.2.2.1 v ℓ hpacked_len
  let Mid : Finset (Fin n) := Finset.univ.filter fun k => i.1 < k.1 ∧ k.1 < j.1
  let GoodMid : Finset (Fin n) := Mid.filter fun k =>
    k ∉ blkOf hpart i ∧ k ∉ blkOf hpart j ∧
    T.adj i k ∧ T.adj k j ∧
    (i, k) ∉ usedFwdArcs st ∧ (k, j) ∉ usedFwdArcs st ∧
    (midCount st k : ℝ) < δ * (ℓ : ℝ)
  by_cases hGne : GoodMid.Nonempty
  · -- Pack triple `(i, k, j)`!
    obtain ⟨k, hk⟩ := hGne
    obtain ⟨hkM, hknI, hknJ, hik, hkj, hfwd1, hfwd2, hmk_lt⟩ := Finset.mem_filter.mp hk
    obtain ⟨hik_lt, hkj_lt⟩ := (Finset.mem_filter.mp hkM).2
    let q0 : Fin n × Fin n × Fin n := (i, k, j)
    have hq0_not : q0 ∉ st.packed := fun h => hpNotProc (hinv.1 q0 h).1
    let st' : GreedyState n := ⟨insert q0 st.packed, st.failL, st.failR⟩
    refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqOld
      · exact ⟨List.mem_cons_self .., hik_lt, hkj_lt, hknI, hknJ, hik, hkj⟩
      · have h := hinv.1 q hqOld
        exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · intro q₁ h1 q₂ h2 hne
      have hdisj_q0 : ∀ q ∈ st.packed,
          (q0.1, q0.2.2) ≠ (q.1, q.2.2) ∧
          Disjoint ({(q0.1, q0.2.1), (q0.2.1, q0.2.2)} : Finset (Fin n × Fin n))
                   {(q.1, q.2.1), (q.2.1, q.2.2)} := by
        intro q hq
        refine ⟨fun heq => hpNotProc (by
          have hp_eq : p = (q.1, q.2.2) := heq
          rw [hp_eq]; exact (hinv.1 q hq).1), ?_⟩
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have haU : a ∈ usedFwdArcs st := Finset.mem_biUnion.mpr ⟨q, hq, ha2⟩
        simp only [q0, Finset.mem_insert, Finset.mem_singleton] at ha1
        rcases ha1 with rfl | rfl
        · exact hfwd1 haU
        · exact hfwd2 haU
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hdisj_q0 q₂ h2'
      · exact ⟨(hdisj_q0 q₁ h1').1.symm, (hdisj_q0 q₁ h1').2.symm⟩
      · exact hinv.2.1 q₁ h1' q₂ h2' hne
    · intro u
      exact ⟨fun r hr => ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).1 r hr).1, ((hinv.2.2.1 u).1 r hr).2⟩,
             fun r hr => ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).2 r hr).1, ((hinv.2.2.1 u).2 r hr).2⟩⟩
    · intro q hq u
      rcases Finset.mem_insert.mp hq with rfl | hqOld
      · exact ⟨fun h => hpNotProc ((hinv.2.2.1 u).1 p h).1, fun h => hpNotProc ((hinv.2.2.1 u).2 p h).1⟩
      · exact hinv.2.2.2.1 q hqOld u
    · change (p :: proc).length = (insert q0 st.packed).card + (∑ u : Fin n, (st.failL u).card) +
        (∑ u : Fin n, (st.failR u).card)
      rw [List.length_cons, Finset.card_insert_of_notMem hq0_not, hinv.2.2.2.2.1]; omega
    · intro v ℓ' hlen'
      have hℓ_le : ℓ ≤ ℓ' := hlen' q0 (Finset.mem_insert_self _ _)
      have hℓ_leR : (ℓ : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hℓ_le
      by_cases hvk : v = k
      · subst v
        have hcnt : midCount st' k = midCount st k + 1 := by
          dsimp only [midCount, st']
          rw [Finset.filter_insert, ite_eq_left rfl,
              Finset.card_insert_of_notMem (fun h => hq0_not (Finset.mem_filter.mp h).1)]
        rw [hcnt, Nat.cast_add, Nat.cast_one]
        dsimp only [δ] at hmk_lt
        linarith
      · have hcnt : midCount st' v = midCount st v := by
          dsimp only [midCount, st']
          rw [Finset.filter_insert, ite_eq_right (Ne.symm hvk)]
        rw [hcnt]
        exact hinv.2.2.2.2.2.1 v ℓ' fun q hq => hlen' q (Finset.mem_insert_of_mem hq)
  · -- `GoodMid = ∅`: every `k ∈ Mid` fails one of the tests; charge a failure to the non-light endpoint!
    have hMid_card : Mid.card = ℓ - 1 := by
      rw [← Finset.card_range (ℓ - 1)]
      refine Finset.card_bij (fun k _ => k.1 - (i.1 + 1))
        (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        (fun k₁ h1 k₂ h2 h => Fin.ext (by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
        (fun m hm => ⟨⟨i.1 + 1 + m, by have := Finset.mem_range.mp hm; have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩,
          by dsimp only; omega⟩)
    -- Bound 1: `k ∈ Mid` with `midCount st k ≥ δ * ℓ` has card `≤ δ * ℓ`.
    let BadMidCnt := Mid.filter fun k => δ * (ℓ : ℝ) ≤ (midCount st k : ℝ)
    have hBadMidCnt_le : (BadMidCnt.card : ℝ) ≤ δ * (ℓ : ℝ) := by
      let lW := i.1 - ℓ
      let rW := min (n - 1) (j.1 + ℓ)
      have hrW_lt : rW < n := by have := j.isLt; omega
      have hW_len : rW - lW + 1 ≤ 4 * ℓ := by
        have h1 : rW ≤ j.1 + ℓ := min_le_right _ _
        dsimp only [lW, ℓ]; omega
      have hsum_mid : ∑ k ∈ Mid, midCount st k ≤ intervalCount (bwdPairs T) lW rW := by
        let Qmid := st.packed.filter fun q => q.2.1 ∈ Mid
        have hsum_eq : ∑ k ∈ Mid, midCount st k = Qmid.card := by
          calc ∑ k ∈ Mid, midCount st k
              = ∑ k ∈ Mid, ∑ q ∈ st.packed, if q.2.1 = k then 1 else 0 :=
                Finset.sum_congr rfl fun k _ => by simp [midCount]
            _ = ∑ q ∈ st.packed, ∑ k ∈ Mid, if q.2.1 = k then 1 else 0 := Finset.sum_comm
            _ = ∑ q ∈ st.packed, if q.2.1 ∈ Mid then 1 else 0 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                by_cases hqm : q.2.1 ∈ Mid
                · rw [ite_eq_left hqm, Finset.sum_eq_single q.2.1 (fun k _ hne => ite_eq_right hne.symm)
                      (fun h => (h hqm).elim), ite_eq_left rfl]
                · rw [ite_eq_right hqm]
                  exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => hqm (by rw [h]; exact hk)
            _ = Qmid.card := by simp [Qmid]
        rw [hsum_eq]
        refine Finset.card_le_card_of_injOn (fun q : Fin n × Fin n × Fin n => (q.1, q.2.2))
          (fun q hq => by
            obtain ⟨hqP, hqM⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hspec := hinv.1 q hqP
            have hqB : (q.1, q.2.2) ∈ bwdPairs T := hproc_sub _ hspec.1
            have hqlen := hpacked_len q hqP
            obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hqM).2
            have hq2n : q.2.2.1 ≤ n - 1 := by have := q.2.2.isLt; omega
            exact Finset.mem_filter.mpr ⟨hqB, by dsimp only [lW]; omega, le_min hq2n (by dsimp only; omega)⟩)
          (fun q₁ h1 q₂ h2 heq => by
            by_contra hne
            exact (hinv.2.1 q₁ (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
              q₂ (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 hne).1 heq)
      have hsp_W := hp_sparse lW rW (by dsimp only [lW]; omega)
        (le_min (by have := j.isLt; omega) (by omega)) hrW_lt
      have hprod_le : (BadMidCnt.card : ℝ) * (δ * (ℓ : ℝ)) ≤ (δ * (ℓ : ℝ)) * (δ * (ℓ : ℝ)) := by
        calc (BadMidCnt.card : ℝ) * (δ * (ℓ : ℝ))
            = ∑ _k ∈ BadMidCnt, (δ * (ℓ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ BadMidCnt, (midCount st k : ℝ) :=
              Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
          _ ≤ ∑ k ∈ Mid, (midCount st k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          _ ≤ (intervalCount (bwdPairs T) lW rW : ℝ) := by exact_mod_cast hsum_mid
          _ ≤ b * ((rW - lW + 1 : ℕ) : ℝ) ^ 2 := hsp_W
          _ ≤ (1 / 10 ^ 32 : ℝ) * (4 * (ℓ : ℝ)) ^ 2 := by
              have hlenR : ((rW - lW + 1 : ℕ) : ℝ) ≤ 4 * (ℓ : ℝ) := by exact_mod_cast hW_len
              have hsqR : ((rW - lW + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * (ℓ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hlenR 2
              have h1 := mul_le_mul_of_nonneg_right hb_le (sq_nonneg ((rW - lW + 1 : ℕ) : ℝ))
              have h2 := mul_le_mul_of_nonneg_left hsqR (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 32)
              linarith
          _ ≤ (δ * (ℓ : ℝ)) * (δ * (ℓ : ℝ)) := by
              have hℓ2 : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2 := sq_nonneg _
              dsimp only [δ]; nlinarith
      exact le_of_mul_le_mul_right hprod_le (by linarith)
    -- Bound 2: `k ∈ Mid` excluded by `i` or `j` used as a middle vertex (`≤ 4 * δ * ℓ`).
    let BadMidI := Mid.filter fun k => ∃ q ∈ st.packed, q.2.1 = i ∧ q.2.2 = k
    let BadMidJ := Mid.filter fun k => ∃ q ∈ st.packed, q.1 = k ∧ q.2.1 = j
    have hBadMidI_le : BadMidI.card ≤ midCount st i := by
      have hex : ∀ k ∈ BadMidI, ∃ q ∈ st.packed.filter (fun q => q.2.1 = i), q.2.2 = k := by
        intro k hk; obtain ⟨q, hq, h1, h2⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, h1⟩, h2⟩
      by_cases hne : BadMidI.Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        choose f hfP hfk using hex
        refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ BadMidI then f k hk else f k₀ hk₀)
          (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; rw [dite_eq_left hk]; exact hfP k hk)
          (fun k₁ h1 k₂ h2 heq => by
            simp only [Finset.mem_coe] at h1 h2; dsimp only at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            rw [← hfk k₁ h1, ← hfk k₂ h2, heq])
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hBadMidJ_le : BadMidJ.card ≤ midCount st j := by
      have hex : ∀ k ∈ BadMidJ, ∃ q ∈ st.packed.filter (fun q => q.2.1 = j), q.1 = k := by
        intro k hk; obtain ⟨q, hq, h1, h2⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, h2⟩, h1⟩
      by_cases hne : BadMidJ.Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        choose f hfP hfk using hex
        refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ BadMidJ then f k hk else f k₀ hk₀)
          (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; rw [dite_eq_left hk]; exact hfP k hk)
          (fun k₁ h1 k₂ h2 heq => by
            simp only [Finset.mem_coe] at h1 h2; dsimp only at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            rw [← hfk k₁ h1, ← hfk k₂ h2, heq])
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    -- Bound 3: `k ∈ Mid` excluded by `i` as left endpoint of a packed triple, and by `j` as right endpoint.
    let BadEndI := Mid.filter fun k => ∃ q ∈ st.packed, q.1 = i ∧ q.2.1 = k
    let BadEndJ := Mid.filter fun k => ∃ q ∈ st.packed, q.2.1 = k ∧ q.2.2 = j
    let BadDirI := Mid.filter fun k => T.adj k i
    let BadDirJ := Mid.filter fun k => T.adj j k
    let BadBlkI := Mid.filter fun k => k ∈ blkOf hpart i
    let BadBlkJ := Mid.filter fun k => k ∈ blkOf hpart j
    have hBlkI_le : BadBlkI.card ≤ (blkOf hpart i).card :=
      Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
    have hBlkJ_le : BadBlkJ.card ≤ (blkOf hpart j).card :=
      Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
    -- Every `k ∈ Mid` lies in the union of the 9 bad sets!
    have hMid_cov : Mid ⊆ BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ ∪ BadEndI ∪ BadMidI ∪ BadEndJ ∪ BadMidJ ∪ BadMidCnt := by
      intro k hkM
      have hnotG : k ∉ GoodMid := fun h => hGne ⟨k, h⟩
      simp only [GoodMid, Finset.mem_filter, hkM, true_and, not_and, not_lt] at hnotG
      by_cases h1 : k ∈ blkOf hpart i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hkM, h1⟩))))))))
      by_cases h2 : k ∈ blkOf hpart j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hkM, h2⟩))))))))
      have hne_ik : i ≠ k := fun h => by have := (Finset.mem_filter.mp hkM).2; subst h; omega
      have hne_kj : k ≠ j := fun h => by have := (Finset.mem_filter.mp hkM).2; subst h; omega
      by_cases h3 : T.adj k i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hkM, h3⟩)))))))
      have hik : T.adj i k := by
        rcases hT i k hne_ik with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (h3 h).elim
      by_cases h4 : T.adj j k
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, h4⟩))))))
      have hkj : T.adj k j := by
        rcases hT k j hne_kj with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (h4 h).elim
      by_cases h5 : (i, k) ∈ usedFwdArcs st
      · obtain ⟨q, hqP, hqA⟩ := Finset.mem_biUnion.mp h5
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hqA
        rcases hqA with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, q, hqP, ha.symm, hb.symm⟩)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, q, hqP, ha.symm, hb.symm⟩))))
      by_cases h6 : (k, j) ∈ usedFwdArcs st
      · obtain ⟨q, hqP, hqA⟩ := Finset.mem_biUnion.mp h6
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hqA
        rcases hqA with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, q, hqP, ha.symm, hb.symm⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, q, hqP, ha.symm, hb.symm⟩)))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkM, hnotG h1 h2 hik hkj h5 h6⟩)
    have hMid_sum : Mid.card ≤ BadBlkI.card + BadBlkJ.card + BadDirI.card + BadDirJ.card +
        BadEndI.card + BadMidI.card + BadEndJ.card + BadMidJ.card + BadMidCnt.card := by
      have h0 := Finset.card_le_card hMid_cov
      have h1 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ ∪ BadEndI ∪ BadMidI ∪ BadEndJ ∪ BadMidJ) BadMidCnt
      have h2 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ ∪ BadEndI ∪ BadMidI ∪ BadEndJ) BadMidJ
      have h3 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ ∪ BadEndI ∪ BadMidI) BadEndJ
      have h4 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ ∪ BadEndI) BadMidI
      have h5 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI ∪ BadDirJ) BadEndI
      have h6 := Finset.card_union_le (BadBlkI ∪ BadBlkJ ∪ BadDirI) BadDirJ
      have h7 := Finset.card_union_le (BadBlkI ∪ BadBlkJ) BadDirI
      have h8 := Finset.card_union_le BadBlkI BadBlkJ
      omega
    -- Left-side & right-side degree bounds for `BadDirI, BadEndI` and `BadDirJ, BadEndJ`:
    let SpanL := (bwdPairs T).filter fun q => q.1 = i ∧ q.2.1 ≤ j.1
    let SpanR := (bwdPairs T).filter fun q => q.2 = j ∧ i.1 ≤ q.1.1
    have hDirI_le : BadDirI.card + 1 ≤ SpanL.card := by
      have hpS : p ∈ SpanL := Finset.mem_filter.mpr ⟨hpB, rfl, le_rfl⟩
      have hsub : BadDirI.image (fun k => (i, k)) ⊆ SpanL.erase p := fun q hq => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hkM, hki⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkM).2
        exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg (fun x : Fin n × Fin n => x.2.1) heq; dsimp only at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hki⟩, rfl, le_of_lt h2⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2] at h1
      have h2 := Finset.card_erase_add_one hpS; omega
    have hDirJ_le : BadDirJ.card + 1 ≤ SpanR.card := by
      have hpS : p ∈ SpanR := Finset.mem_filter.mpr ⟨hpB, rfl, le_rfl⟩
      have hsub : BadDirJ.image (fun k => (k, j)) ⊆ SpanR.erase p := fun q hq => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hkM, hjk⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hkM).2
        exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg (fun x : Fin n × Fin n => x.1.1) heq; dsimp only at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hjk⟩, rfl, le_of_lt h1⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1] at h1
      have h2 := Finset.card_erase_add_one hpS; omega
    have hEndI_le : BadEndI.card + (st.failL i).card + 1 ≤ SpanL.card := by
      let PackL := (st.packed.filter fun q => q.1 = i).image fun q => (q.1, q.2.2)
      have hBadI_le_PackL : BadEndI.card ≤ PackL.card := by
        have hex : ∀ k ∈ BadEndI, ∃ q ∈ st.packed.filter (fun q => q.1 = i), q.2.1 = k := by
          intro k hk; obtain ⟨q, hq, h1, h2⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨q, Finset.mem_filter.mpr ⟨hq, h1⟩, h2⟩
        by_cases hne : BadEndI.Nonempty
        · obtain ⟨k₀, hk₀⟩ := hne
          choose f hfP hfk using hex
          refine Finset.card_le_card_of_injOn
            (fun k => if hk : k ∈ BadEndI then ((f k hk).1, (f k hk).2.2) else ((f k₀ hk₀).1, (f k₀ hk₀).2.2))
            (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; rw [dite_eq_left hk]; exact Finset.mem_image_of_mem _ (hfP k hk))
            (fun k₁ h1 k₂ h2 heq => by
              simp only [Finset.mem_coe] at h1 h2; dsimp only at heq
              rw [dite_eq_left h1, dite_eq_left h2] at heq
              have hqeq : f k₁ h1 = f k₂ h2 := by
                by_contra hne'
                exact (hinv.2.1 _ (Finset.mem_filter.mp (hfP k₁ h1)).1 _ (Finset.mem_filter.mp (hfP k₂ h2)).1 hne').1 heq
              rw [← hfk k₁ h1, ← hfk k₂ h2, hqeq])
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hPackL_sub : PackL ⊆ SpanL.erase p := fun r hr => by
        obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hqP, hq1⟩ := Finset.mem_filter.mp hqF
        have hspec := hinv.1 q hqP
        have hqB := hproc_sub _ hspec.1
        have hqlen := hpacked_len q hqP
        exact Finset.mem_erase.mpr ⟨fun heq => hpNotProc (heq ▸ hspec.1),
          Finset.mem_filter.mpr ⟨hqB, hq1, by
            dsimp only [ℓ] at hqlen; rw [hq1] at hqlen; have hltq := bwdPairs_lt hqB; dsimp only at hltq ⊢; omega⟩⟩
      have hFailL_sub : st.failL i ⊆ SpanL.erase p := fun r hr => by
        have h1 := (hinv.2.2.1 i).1 r hr
        have hrB := hproc_sub r h1.1
        have hrlen := hprev_len r h1.1
        exact Finset.mem_erase.mpr ⟨fun heq => hpNotProc (heq ▸ h1.1),
          Finset.mem_filter.mpr ⟨hrB, h1.2, by rw [h1.2] at hrlen; have := bwdPairs_lt hrB; omega⟩⟩
      have hdisj_PF : Disjoint PackL (st.failL i) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp h1
        exact (hinv.2.2.2.1 q (Finset.mem_filter.mp hqF).1 i).1 h2
      have hu := Finset.card_le_card (Finset.union_subset hPackL_sub hFailL_sub)
      rw [Finset.card_union_of_disjoint hdisj_PF] at hu
      have hpS : p ∈ SpanL := Finset.mem_filter.mpr ⟨hpB, rfl, le_rfl⟩
      have her := Finset.card_erase_add_one hpS
      omega
    have hEndJ_le : BadEndJ.card + (st.failR j).card + 1 ≤ SpanR.card := by
      let PackR := (st.packed.filter fun q => q.2.2 = j).image fun q => (q.1, q.2.2)
      have hBadJ_le_PackR : BadEndJ.card ≤ PackR.card := by
        have hex : ∀ k ∈ BadEndJ, ∃ q ∈ st.packed.filter (fun q => q.2.2 = j), q.2.1 = k := by
          intro k hk; obtain ⟨q, hq, h1, h2⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨q, Finset.mem_filter.mpr ⟨hq, h2⟩, h1⟩
        by_cases hne : BadEndJ.Nonempty
        · obtain ⟨k₀, hk₀⟩ := hne
          choose f hfP hfk using hex
          refine Finset.card_le_card_of_injOn
            (fun k => if hk : k ∈ BadEndJ then ((f k hk).1, (f k hk).2.2) else ((f k₀ hk₀).1, (f k₀ hk₀).2.2))
            (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; rw [dite_eq_left hk]; exact Finset.mem_image_of_mem _ (hfP k hk))
            (fun k₁ h1 k₂ h2 heq => by
              simp only [Finset.mem_coe] at h1 h2; dsimp only at heq
              rw [dite_eq_left h1, dite_eq_left h2] at heq
              have hqeq : f k₁ h1 = f k₂ h2 := by
                by_contra hne'
                exact (hinv.2.1 _ (Finset.mem_filter.mp (hfP k₁ h1)).1 _ (Finset.mem_filter.mp (hfP k₂ h2)).1 hne').1 heq
              rw [← hfk k₁ h1, ← hfk k₂ h2, hqeq])
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hPackR_sub : PackR ⊆ SpanR.erase p := fun r hr => by
        obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hqP, hq2⟩ := Finset.mem_filter.mp hqF
        have hspec := hinv.1 q hqP
        have hqB := hproc_sub _ hspec.1
        have hqlen := hpacked_len q hqP
        exact Finset.mem_erase.mpr ⟨fun heq => hpNotProc (heq ▸ hspec.1),
          Finset.mem_filter.mpr ⟨hqB, hq2, by
            dsimp only [ℓ] at hqlen; rw [hq2] at hqlen; have hltq := bwdPairs_lt hqB; dsimp only at hltq ⊢; omega⟩⟩
      have hFailR_sub : st.failR j ⊆ SpanR.erase p := fun r hr => by
        have h1 := (hinv.2.2.1 j).2 r hr
        have hrB := hproc_sub r h1.1
        have hrlen := hprev_len r h1.1
        exact Finset.mem_erase.mpr ⟨fun heq => hpNotProc (heq ▸ h1.1),
          Finset.mem_filter.mpr ⟨hrB, h1.2, by rw [h1.2] at hrlen; have := bwdPairs_lt hrB; omega⟩⟩
      have hdisj_PF : Disjoint PackR (st.failR j) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp h1
        exact (hinv.2.2.2.1 q (Finset.mem_filter.mp hqF).1 j).2 h2
      have hu := Finset.card_le_card (Finset.union_subset hPackR_sub hFailR_sub)
      rw [Finset.card_union_of_disjoint hdisj_PF] at hu
      have hpS : p ∈ SpanR := Finset.mem_filter.mpr ⟨hpB, rfl, le_rfl⟩
      have her := Finset.card_erase_add_one hpS
      omega
    -- Split by whether left endpoint `i` is light (charge `j`) or right endpoint `j` is light (charge `i`).
    rcases hp_light with hL_light | hR_light
    · -- `i` is light (`SpanL.card < δ * ℓ`): charge `j` (`failR j := insert p (st.failR j)`).
      have hpNotFail : p ∉ st.failR j := fun h => hpNotProc ((hinv.2.2.1 j).2 p h).1
      have hhalfR : 2 * SpanR.card ≤ ℓ := minBwd_right_deg_le hT hmin hij
      have hf_bound : ((st.failR j).card : ℝ) + 1 ≤ 27 * δ * (SpanR.card : ℝ) := by
        have hMidR : (ℓ : ℝ) - 1 ≤ (BadBlkI.card : ℝ) + (BadBlkJ.card : ℝ) + (BadDirI.card : ℝ) +
            (BadDirJ.card : ℝ) + (BadEndI.card : ℝ) + (BadMidI.card : ℝ) + (BadEndJ.card : ℝ) +
            (BadMidJ.card : ℝ) + (BadMidCnt.card : ℝ) := by
          have h1 : ℓ - 1 ≤ BadBlkI.card + BadBlkJ.card + BadDirI.card + BadDirJ.card +
              BadEndI.card + BadMidI.card + BadEndJ.card + BadMidJ.card + BadMidCnt.card := hMid_card ▸ hMid_sum
          have h1R : ((ℓ - 1 : ℕ) : ℝ) ≤
              ((BadBlkI.card + BadBlkJ.card + BadDirI.card + BadDirJ.card +
                BadEndI.card + BadMidI.card + BadEndJ.card + BadMidJ.card + BadMidCnt.card : ℕ) : ℝ) := by
            exact_mod_cast h1
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1R
          push_cast at h1R; exact h1R
        have hb1 : (BadBlkI.card : ℝ) ≤ δ * (ℓ : ℝ) := (by exact_mod_cast hBlkI_le : (BadBlkI.card : ℝ) ≤ _).trans hp_blkL
        have hb2 : (BadBlkJ.card : ℝ) ≤ δ * (ℓ : ℝ) := (by exact_mod_cast hBlkJ_le : (BadBlkJ.card : ℝ) ≤ _).trans hp_blkR
        have hb3 : (BadMidI.card : ℝ) ≤ 2 * (δ * (ℓ : ℝ)) := by
          have h1 : (BadMidI.card : ℝ) ≤ (midCount st i : ℝ) := by exact_mod_cast hBadMidI_le
          linarith [h1, hmid_cur i, hδℓ_ge1]
        have hb4 : (BadMidJ.card : ℝ) ≤ 2 * (δ * (ℓ : ℝ)) := by
          have h1 : (BadMidJ.card : ℝ) ≤ (midCount st j : ℝ) := by exact_mod_cast hBadMidJ_le
          linarith [h1, hmid_cur j, hδℓ_ge1]
        have hL_light' : (SpanL.card : ℝ) < δ * (ℓ : ℝ) := hL_light
        have hb5 : (BadDirI.card : ℝ) + 1 ≤ δ * (ℓ : ℝ) := by
          have h1 : (BadDirI.card : ℝ) + 1 ≤ (SpanL.card : ℝ) := by exact_mod_cast hDirI_le
          linarith [h1, hL_light']
        have hb6 : (BadEndI.card : ℝ) + 1 ≤ δ * (ℓ : ℝ) := by
          have h1 : (BadEndI.card : ℝ) + ((st.failL i).card : ℝ) + 1 ≤ (SpanL.card : ℝ) := by exact_mod_cast hEndI_le
          have hnn : (0 : ℝ) ≤ ((st.failL i).card : ℝ) := Nat.cast_nonneg _
          linarith [h1, hnn, hL_light']
        have hb7 : (BadDirJ.card : ℝ) + 1 ≤ (SpanR.card : ℝ) := by exact_mod_cast hDirJ_le
        have hb8 : (BadEndJ.card : ℝ) + ((st.failR j).card : ℝ) + 1 ≤ (SpanR.card : ℝ) := by exact_mod_cast hEndJ_le
        have hhalfR' : 2 * (SpanR.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hhalfR
        have hcomb : (ℓ : ℝ) - 1 ≤
            9 * (δ * (ℓ : ℝ)) + 2 * (SpanR.card : ℝ) - ((st.failR j).card : ℝ) - 4 := by
          linarith [hMidR, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hBadMidCnt_le]
        have hf_le : ((st.failR j).card : ℝ) + 1 ≤ 9 * (δ * (ℓ : ℝ)) := by
          linarith [hcomb, hhalfR']
        have hℓ_le_3d : (ℓ : ℝ) ≤ 3 * (SpanR.card : ℝ) := by
          have hnnf : (0 : ℝ) ≤ ((st.failR j).card : ℝ) := Nat.cast_nonneg _
          have hcomb' : (ℓ : ℝ) - 1 ≤
              9 * ((1 / 10 ^ 6 : ℝ) * (ℓ : ℝ)) + 2 * (SpanR.card : ℝ) - ((st.failR j).card : ℝ) - 4 := hcomb
          linarith [hcomb', hnnf]
        have hδ_pos : (0 : ℝ) ≤ 9 * δ := by dsimp only [δ]; positivity
        have hmul := mul_le_mul_of_nonneg_left hℓ_le_3d hδ_pos
        have h9eq : 9 * (δ * (ℓ : ℝ)) = (9 * δ) * (ℓ : ℝ) := by ring
        linarith [hf_le, hmul, h9eq]
      let st' : GreedyState n := ⟨st.packed, st.failL, Function.update st.failR j (insert p (st.failR j))⟩
      refine ⟨st', ?_, hinv.2.1, ?_, ?_, ?_, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, ?_⟩
      · intro q hq; have h := hinv.1 q hq; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro u
        refine ⟨fun r hr => ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).1 r hr).1, ((hinv.2.2.1 u).1 r hr).2⟩, ?_⟩
        intro r hr
        by_cases huj : u = j
        · subst u
          simp only [st', Function.update_self, Finset.mem_insert] at hr
          rcases hr with rfl | hrOld
          · exact ⟨List.mem_cons_self .., rfl⟩
          · exact ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 j).2 r hrOld).1, ((hinv.2.2.1 j).2 r hrOld).2⟩
        · simp only [st', Function.update_of_ne huj] at hr
          exact ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).2 r hr).1, ((hinv.2.2.1 u).2 r hr).2⟩
      · intro q hq u
        refine ⟨(hinv.2.2.2.1 q hq u).1, ?_⟩
        by_cases huj : u = j
        · subst u
          simp only [st', Function.update_self, Finset.mem_insert, not_or]
          exact ⟨fun heq => hpNotProc (heq ▸ (hinv.1 q hq).1), (hinv.2.2.2.1 q hq j).2⟩
        · simp only [st', Function.update_of_ne huj]; exact (hinv.2.2.2.1 q hq u).2
      · have hsumR : ∑ u : Fin n, (st'.failR u).card = (∑ u : Fin n, (st.failR u).card) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun u => (st.failR u).card) (Finset.mem_univ j)]
          have hrest : ∑ u ∈ Finset.univ.erase j, (st'.failR u).card = ∑ u ∈ Finset.univ.erase j, (st.failR u).card :=
            Finset.sum_congr rfl fun u hu => by simp [st', (Finset.mem_erase.mp hu).1]
          rw [hrest]; simp only [st', Function.update_self, Finset.card_insert_of_notMem hpNotFail]; omega
        change (p :: proc).length = st.packed.card + (∑ u : Fin n, (st.failL u).card) +
          (∑ u : Fin n, (st'.failR u).card)
        rw [List.length_cons, hsumR, hinv.2.2.2.2.1]; omega
      · intro u
        by_cases huj : u = j
        · subst u
          simp only [st', Function.update_self, Finset.card_insert_of_notMem hpNotFail, Nat.cast_add, Nat.cast_one]
          have hsub : SpanR ⊆ (bwdPairs T).filter fun q => q.2 = j :=
            fun q hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
          have hle : (SpanR.card : ℝ) ≤ (((bwdPairs T).filter fun q => q.2 = j).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h27 : (0 : ℝ) ≤ 27 * δ := by dsimp only [δ]; positivity
          exact hf_bound.trans (mul_le_mul_of_nonneg_left hle h27)
        · simp only [st', Function.update_of_ne huj]; exact hinv.2.2.2.2.2.2.2 u
    · -- `j` is light (`SpanR.card < δ * ℓ`): charge `i` (`failL i := insert p (st.failL i)`).
      have hpNotFail : p ∉ st.failL i := fun h => hpNotProc ((hinv.2.2.1 i).1 p h).1
      have hhalfL : 2 * SpanL.card ≤ ℓ := minBwd_left_deg_le hT hmin hij
      have hf_bound : ((st.failL i).card : ℝ) + 1 ≤ 27 * δ * (SpanL.card : ℝ) := by
        have hMidR : (ℓ : ℝ) - 1 ≤ (BadBlkI.card : ℝ) + (BadBlkJ.card : ℝ) + (BadDirI.card : ℝ) +
            (BadDirJ.card : ℝ) + (BadEndI.card : ℝ) + (BadMidI.card : ℝ) + (BadEndJ.card : ℝ) +
            (BadMidJ.card : ℝ) + (BadMidCnt.card : ℝ) := by
          have h1 : ℓ - 1 ≤ BadBlkI.card + BadBlkJ.card + BadDirI.card + BadDirJ.card +
              BadEndI.card + BadMidI.card + BadEndJ.card + BadMidJ.card + BadMidCnt.card := hMid_card ▸ hMid_sum
          have h1R : ((ℓ - 1 : ℕ) : ℝ) ≤
              ((BadBlkI.card + BadBlkJ.card + BadDirI.card + BadDirJ.card +
                BadEndI.card + BadMidI.card + BadEndJ.card + BadMidJ.card + BadMidCnt.card : ℕ) : ℝ) := by
            exact_mod_cast h1
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1R
          push_cast at h1R; exact h1R
        have hb1 : (BadBlkI.card : ℝ) ≤ δ * (ℓ : ℝ) := (by exact_mod_cast hBlkI_le : (BadBlkI.card : ℝ) ≤ _).trans hp_blkL
        have hb2 : (BadBlkJ.card : ℝ) ≤ δ * (ℓ : ℝ) := (by exact_mod_cast hBlkJ_le : (BadBlkJ.card : ℝ) ≤ _).trans hp_blkR
        have hb3 : (BadMidI.card : ℝ) ≤ 2 * (δ * (ℓ : ℝ)) := by
          have h1 : (BadMidI.card : ℝ) ≤ (midCount st i : ℝ) := by exact_mod_cast hBadMidI_le
          linarith [h1, hmid_cur i, hδℓ_ge1]
        have hb4 : (BadMidJ.card : ℝ) ≤ 2 * (δ * (ℓ : ℝ)) := by
          have h1 : (BadMidJ.card : ℝ) ≤ (midCount st j : ℝ) := by exact_mod_cast hBadMidJ_le
          linarith [h1, hmid_cur j, hδℓ_ge1]
        have hR_light' : (SpanR.card : ℝ) < δ * (ℓ : ℝ) := hR_light
        have hb5 : (BadDirJ.card : ℝ) + 1 ≤ δ * (ℓ : ℝ) := by
          have h1 : (BadDirJ.card : ℝ) + 1 ≤ (SpanR.card : ℝ) := by exact_mod_cast hDirJ_le
          linarith [h1, hR_light']
        have hb6 : (BadEndJ.card : ℝ) + 1 ≤ δ * (ℓ : ℝ) := by
          have h1 : (BadEndJ.card : ℝ) + ((st.failR j).card : ℝ) + 1 ≤ (SpanR.card : ℝ) := by exact_mod_cast hEndJ_le
          have hnn : (0 : ℝ) ≤ ((st.failR j).card : ℝ) := Nat.cast_nonneg _
          linarith [h1, hnn, hR_light']
        have hb7 : (BadDirI.card : ℝ) + 1 ≤ (SpanL.card : ℝ) := by exact_mod_cast hDirI_le
        have hb8 : (BadEndI.card : ℝ) + ((st.failL i).card : ℝ) + 1 ≤ (SpanL.card : ℝ) := by exact_mod_cast hEndI_le
        have hhalfL' : 2 * (SpanL.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hhalfL
        have hcomb : (ℓ : ℝ) - 1 ≤
            9 * (δ * (ℓ : ℝ)) + 2 * (SpanL.card : ℝ) - ((st.failL i).card : ℝ) - 4 := by
          linarith [hMidR, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hBadMidCnt_le]
        have hf_le : ((st.failL i).card : ℝ) + 1 ≤ 9 * (δ * (ℓ : ℝ)) := by
          linarith [hcomb, hhalfL']
        have hℓ_le_3d : (ℓ : ℝ) ≤ 3 * (SpanL.card : ℝ) := by
          have hnnf : (0 : ℝ) ≤ ((st.failL i).card : ℝ) := Nat.cast_nonneg _
          have hcomb' : (ℓ : ℝ) - 1 ≤
              9 * ((1 / 10 ^ 6 : ℝ) * (ℓ : ℝ)) + 2 * (SpanL.card : ℝ) - ((st.failL i).card : ℝ) - 4 := hcomb
          linarith [hcomb', hnnf]
        have hδ_pos : (0 : ℝ) ≤ 9 * δ := by dsimp only [δ]; positivity
        have hmul := mul_le_mul_of_nonneg_left hℓ_le_3d hδ_pos
        have h9eq : 9 * (δ * (ℓ : ℝ)) = (9 * δ) * (ℓ : ℝ) := by ring
        linarith [hf_le, hmul, h9eq]
      let st' : GreedyState n := ⟨st.packed, Function.update st.failL i (insert p (st.failL i)), st.failR⟩
      refine ⟨st', ?_, hinv.2.1, ?_, ?_, ?_, hinv.2.2.2.2.2.1, ?_, hinv.2.2.2.2.2.2.2⟩
      · intro q hq; have h := hinv.1 q hq; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro u
        refine ⟨?_, fun r hr => ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).2 r hr).1, ((hinv.2.2.1 u).2 r hr).2⟩⟩
        intro r hr
        by_cases hui : u = i
        · subst u
          simp only [st', Function.update_self, Finset.mem_insert] at hr
          rcases hr with rfl | hrOld
          · exact ⟨List.mem_cons_self .., rfl⟩
          · exact ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 i).1 r hrOld).1, ((hinv.2.2.1 i).1 r hrOld).2⟩
        · simp only [st', Function.update_of_ne hui] at hr
          exact ⟨List.mem_cons_of_mem _ ((hinv.2.2.1 u).1 r hr).1, ((hinv.2.2.1 u).1 r hr).2⟩
      · intro q hq u
        refine ⟨?_, (hinv.2.2.2.1 q hq u).2⟩
        by_cases hui : u = i
        · subst u
          simp only [st', Function.update_self, Finset.mem_insert, not_or]
          exact ⟨fun heq => hpNotProc (heq ▸ (hinv.1 q hq).1), (hinv.2.2.2.1 q hq i).1⟩
        · simp only [st', Function.update_of_ne hui]; exact (hinv.2.2.2.1 q hq u).1
      · have hsumL : ∑ u : Fin n, (st'.failL u).card = (∑ u : Fin n, (st.failL u).card) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun u => (st.failL u).card) (Finset.mem_univ i)]
          have hrest : ∑ u ∈ Finset.univ.erase i, (st'.failL u).card = ∑ u ∈ Finset.univ.erase i, (st.failL u).card :=
            Finset.sum_congr rfl fun u hu => by simp [st', (Finset.mem_erase.mp hu).1]
          rw [hrest]; simp only [st', Function.update_self, Finset.card_insert_of_notMem hpNotFail]; omega
        change (p :: proc).length = st.packed.card + (∑ u : Fin n, (st'.failL u).card) +
          (∑ u : Fin n, (st.failR u).card)
        rw [List.length_cons, hsumL, hinv.2.2.2.2.1]; omega
      · intro u
        by_cases hui : u = i
        · subst u
          simp only [st', Function.update_self, Finset.card_insert_of_notMem hpNotFail, Nat.cast_add, Nat.cast_one]
          have hsub : SpanL ⊆ (bwdPairs T).filter fun q => q.1 = i :=
            fun q hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩
          have hle : (SpanL.card : ℝ) ≤ (((bwdPairs T).filter fun q => q.1 = i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h27 : (0 : ℝ) ≤ 27 * δ := by dsimp only [δ]; positivity
          exact hf_bound.trans (mul_le_mul_of_nonneg_left hle h27)
        · simp only [st', Function.update_of_ne hui]; exact hinv.2.2.2.2.2.2.1 u

/-- Standalone greedy loop over a length-sorted candidate list `rem` (factored out for fast
elaboration). -/
private lemma sparse_crossing_greedy_loop {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks)
    {b : ℝ} (hb_le : b ≤ 1 / 10 ^ 32)
    (S₂ : Finset (Fin n × Fin n))
    (hS₂_B : ∀ p ∈ S₂, p ∈ bwdPairs T)
    (hS₂_len : ∀ p ∈ S₂, (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hS₂_sp : ∀ p ∈ S₂, ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
      (intervalCount (bwdPairs T) l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2)
    (hS₂_blk : ∀ p ∈ S₂,
      ((blkOf hpart p.1).card : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) ∧
      ((blkOf hpart p.2).card : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ))
    (hS₂_light : ∀ p ∈ S₂,
      (((bwdPairs T).filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card : ℝ) <
        (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ) ∨
      (((bwdPairs T).filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card : ℝ) <
        (1 / 10 ^ 6 : ℝ) * ((p.2.1 - p.1.1 : ℕ) : ℝ)) :
    ∀ (rem proc : List (Fin n × Fin n)) (st : GreedyState n),
      GreedyInv T hpart proc st →
      (∀ r ∈ proc, r ∈ S₂) →
      (∀ p ∈ rem, p ∈ S₂) →
      rem.Nodup →
      (∀ r ∈ proc, r ∉ rem) →
      (∀ r ∈ proc, ∀ p ∈ rem, r.2.1 - r.1.1 ≤ p.2.1 - p.1.1) →
      rem.Pairwise (fun x y => x.2.1 - x.1.1 ≤ y.2.1 - y.1.1) →
      ∃ stF : GreedyState n,
        GreedyInv T hpart (rem.reverse ++ proc) stF ∧
        (∀ q ∈ stF.packed, (q.1, q.2.2) ∈ S₂) := by
  intro rem
  induction rem with
  | nil =>
    intro proc st hinv hproc _ _ _ _ _
    exact ⟨st, by simpa using hinv, fun q hq => hproc _ (hinv.1 q hq).1⟩
  | cons p tail ih =>
    intro proc st hinv hproc hrem hnd hdisj hord hpw
    have hpS2 : p ∈ S₂ := hrem p (List.mem_cons_self ..)
    have hpNotProc : p ∉ proc := fun h => hdisj p h (List.mem_cons_self ..)
    obtain ⟨st', hinv'⟩ := sparse_crossing_greedy_step hT hmin hpart hb_le hinv
      (fun r hr => hS₂_B r (hproc r hr))
      (hS₂_B p hpS2) hpNotProc (hS₂_len p hpS2) (hS₂_sp p hpS2)
      (hS₂_blk p hpS2).1 (hS₂_blk p hpS2).2 (hS₂_light p hpS2)
      (fun r hr => hord r hr p (List.mem_cons_self ..))
    obtain ⟨hp_not_tail, htail_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp_pw, htail_pw⟩ := List.pairwise_cons.mp hpw
    obtain ⟨stF, hinvF, hmemF⟩ := ih (p :: proc) st' hinv'
      (fun r hr => by rcases List.mem_cons.mp hr with rfl | hr'; exact hpS2; exact hproc r hr')
      (fun x hx => hrem x (List.mem_cons_of_mem _ hx))
      htail_nd
      (fun r hr hx => by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hp_not_tail hx
        · exact hdisj r hr' (List.mem_cons_of_mem _ hx))
      (fun r hr x hx => by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hp_pw x hx
        · exact hord r hr' x (List.mem_cons_of_mem _ hx))
      htail_pw
    refine ⟨stF, ?_, hmemF⟩
    simpa [List.reverse_cons, List.append_assoc] using hinvF

/-- Empty initial `GreedyState` satisfies `GreedyInv`. -/
private lemma greedyInv_empty {n : ℕ} (T : Digraph (Fin n))
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks) :
    GreedyInv T hpart [] ⟨∅, fun _ => ∅, fun _ => ∅⟩ := by
  refine ⟨fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ => ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩,
    fun _ h => (Finset.notMem_empty _ h).elim,
    by simp, ?_, ?_, ?_⟩
  · intro v ℓ _
    have h0 : midCount (⟨∅, fun _ => ∅, fun _ => ∅⟩ : GreedyState n) v = 0 := by simp [midCount]
    rw [h0, Nat.cast_zero]; positivity
  · intro u
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]; positivity
  · intro u
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]; positivity

/-- **Sparse Crossing Lemma (Astra #128 §4):**
Given a minimum-backward-arc tournament ordering `T`, an interval partition `blocks` satisfying the
square bound of Eq. (6) at level `0 < a ≤ 1` with `L = 10^6`, `δ = 10^(-6)`, `ρ = 10^(-32)`,
`b = ρ * a`, and the set `S₀` of crossing backward pairs of length `≥ 10^6` whose every containing
interval has density `< b` (or `≤ b`), there exists a pairwise arc-disjoint packing `Q_pack` of
directed triangles using ONLY crossing arcs such that
`|S₀| ≤ |Q_pack| + (3 / 10000) * |bwdPairs T|`. -/
theorem tournament_sparse_crossing_packing {n : ℕ} {T : Digraph (Fin n)}
    (hT : (toCovDigraph T).IsTournament) (hmin : IsMinBwdOrder T)
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks)
    {a : ℝ} (ha_pos : 0 < a) (ha_le1 : a ≤ 1)
    (hsq : (∑ P ∈ blocks.filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2) ≤
      121 * ((10 ^ 6 : ℕ) : ℝ) ^ 2 * ((bwdPairs T).card : ℝ) / a) :
    let Bset := bwdPairs T
    let b : ℝ := (1 / 10 ^ 32 : ℝ) * a
    let S₀ : Finset (Fin n × Fin n) := Bset.filter fun p =>
      IsCrossing blocks p ∧ (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) ∧
      ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
        (intervalCount Bset l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2
    ∃ Q_pack : Finset (DirTri T),
      IsTriPacking T Finset.univ Q_pack ∧
      (∀ t ∈ Q_pack, ∀ e ∈ triArcs T t, IsCrossing blocks e.1) ∧
      (S₀.card : ℝ) ≤ (Q_pack.card : ℝ) + (3 / 10000 : ℝ) * (Bset.card : ℝ) := by
  intro Bset b S₀
  let δ : ℝ := 1 / 10 ^ 6
  have hS₀_sub : S₀ ⊆ Bset := Finset.filter_subset _ _
  have hS₀_cr : ∀ p ∈ S₀, IsCrossing blocks p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hS₀_len : ∀ p ∈ S₀, (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) := fun p hp => (Finset.mem_filter.mp hp).2.2.1
  have hS₀_sp : ∀ p ∈ S₀, ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
      (intervalCount Bset l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2 := fun p hp => (Finset.mem_filter.mp hp).2.2.2
  -- Loss 1: endpoint block size `> δ * ℓ`.
  let Sbad := S₀.filter fun p =>
    δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.1).card : ℝ) ∨
    δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) < ((blkOf hpart p.2).card : ℝ)
  have hLoss1 : (Sbad.card : ℝ) ≤ (1 / 10000 : ℝ) * (Bset.card : ℝ) :=
    sparse_crossing_badBlk_bound hpart ha_pos hsq S₀ hS₀_sub hS₀_len hS₀_sp
  -- Loss 2: both endpoints busy (`≥ δ * ℓ`), bounded via `LinearTripleNibble.sparse_pairs_two_busy_bound` (`S_max = 26`).
  let S₁ := S₀ \ Sbad
  let Sbusy := S₁.filter fun p =>
    δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤ (((Bset.filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card : ℕ) : ℝ) ∧
    δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤ (((Bset.filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card : ℕ) : ℝ)
  have hLoss2 : (Sbusy.card : ℝ) ≤ (1 / 10000 : ℝ) * (Bset.card : ℝ) := by
    have h2b := sparse_pairs_two_busy_bound Bset Sbusy (fun p hp => bwdPairs_lt hp)
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hS₀_sub))
      (by dsimp only [δ]; positivity) (by dsimp only [b]; positivity) (S_max := 26)
      (by dsimp only [δ]; norm_num)
      (fun p hp => hS₀_sp p (Finset.sdiff_subset (Finset.mem_filter.mp hp).1))
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
    have hcoef : 108 * (26 : ℝ) * b * (Bset.card : ℝ) / δ ^ 2 ≤ (1 / 10000 : ℝ) * (Bset.card : ℝ) := by
      have hBnn : (0 : ℝ) ≤ (Bset.card : ℝ) := Nat.cast_nonneg _
      have hb_le : b ≤ 1 / 10 ^ 32 := by dsimp only [b]; nlinarith
      have hstep : 108 * (26 : ℝ) * b * (Bset.card : ℝ) / δ ^ 2 ≤
          108 * (26 : ℝ) * (1 / 10 ^ 32 : ℝ) * (Bset.card : ℝ) / δ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg δ)
        have h1 := mul_le_mul_of_nonneg_left hb_le (by norm_num : (0 : ℝ) ≤ 108 * 26)
        exact mul_le_mul_of_nonneg_right h1 hBnn
      have hnum : 108 * (26 : ℝ) * (1 / 10 ^ 32 : ℝ) * (Bset.card : ℝ) / δ ^ 2 =
          (2808 / 10 ^ 20 : ℝ) * (Bset.card : ℝ) := by
        dsimp only [δ]; ring
      linarith
    exact h2b.trans hcoef
  -- Loss 3: greedy packing on `S₂ := S₁ \ Sbusy` sorted by nondecreasing length!
  let S₂ := S₁ \ Sbusy
  have hS₂_sub : S₂ ⊆ S₀ := Finset.sdiff_subset.trans Finset.sdiff_subset
  let lePair (x y : Fin n × Fin n) : Prop :=
    x.2.1 - x.1.1 < y.2.1 - y.1.1 ∨
      (x.2.1 - x.1.1 = y.2.1 - y.1.1 ∧ (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.2.1 ≤ y.2.1)))
  have : Std.Total lePair := ⟨fun x y => by dsimp only [lePair]; omega⟩
  have : Std.Antisymm lePair :=
    ⟨fun x y h1 h2 => by dsimp only [lePair] at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have : IsTrans (Fin n × Fin n) lePair :=
    ⟨fun x y z h1 h2 => by dsimp only [lePair] at h1 h2 ⊢; omega⟩
  let L_cand : List (Fin n × Fin n) := S₂.sort lePair
  have hL_nd : L_cand.Nodup := Finset.sort_nodup S₂ lePair
  have hL_len : L_cand.length = S₂.card := Finset.length_sort lePair
  have hL_mem : ∀ p, p ∈ L_cand ↔ p ∈ S₂ := fun p => Finset.mem_sort lePair
  have hL_pw : L_cand.Pairwise (fun x y => x.2.1 - x.1.1 ≤ y.2.1 - y.1.1) :=
    (Finset.pairwise_sort S₂ lePair).imp fun {x y} h => by dsimp only [lePair] at h; omega
  have hb_le : b ≤ 1 / 10 ^ 32 := by dsimp only [b]; nlinarith
  -- Run the greedy loop over `L_cand` via `sparse_crossing_greedy_loop`!
  obtain ⟨stF, hinvF, hpack_S2⟩ := sparse_crossing_greedy_loop hT hmin hpart hb_le S₂
    (fun p hp => hS₀_sub (hS₂_sub hp))
    (fun p hp => hS₀_len p (hS₂_sub hp))
    (fun p hp => hS₀_sp p (hS₂_sub hp))
    (fun p hp => by
      have hp1 := (Finset.mem_sdiff.mp hp).1
      have hp0 := (Finset.mem_sdiff.mp hp1).1
      have hnb := (Finset.mem_sdiff.mp hp1).2
      simp only [Sbad, Finset.mem_filter, hp0, true_and, not_or, not_lt] at hnb
      exact hnb)
    (fun p hp => by
      have hp1 := (Finset.mem_sdiff.mp hp).1
      have hnb := (Finset.mem_sdiff.mp hp).2
      simp only [Sbusy, Finset.mem_filter, hp1, true_and, not_and_or, not_le] at hnb
      exact hnb)
    L_cand [] ⟨∅, fun _ => ∅, fun _ => ∅⟩ (greedyInv_empty T hpart)
    (fun _ h => (List.not_mem_nil h).elim) (fun p hp => (hL_mem p).mp hp)
    hL_nd (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim) hL_pw
  -- Bound Loss 3: `∑ (|failL| + |failR|) ≤ 54 * δ * B ≤ B / 10000`.
  have hsum_degL : ∑ u : Fin n, ((Bset.filter fun q => q.1 = u).card : ℝ) = (Bset.card : ℝ) := by
    have hnat : ∑ u : Fin n, (Bset.filter fun q => q.1 = u).card = Bset.card := by
      calc ∑ u : Fin n, (Bset.filter fun q => q.1 = u).card
          = ∑ u : Fin n, ∑ q ∈ Bset, if q.1 = u then 1 else 0 :=
            Finset.sum_congr rfl fun u _ => by simp
        _ = ∑ q ∈ Bset, ∑ u : Fin n, if q.1 = u then 1 else 0 := Finset.sum_comm
        _ = ∑ _q ∈ Bset, 1 := Finset.sum_congr rfl fun q _ => by
            rw [Finset.sum_eq_single q.1 (fun u _ hne => ite_eq_right hne.symm)
              (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
        _ = Bset.card := by simp
    exact_mod_cast hnat
  have hsum_degR : ∑ u : Fin n, ((Bset.filter fun q => q.2 = u).card : ℝ) = (Bset.card : ℝ) := by
    have hnat : ∑ u : Fin n, (Bset.filter fun q => q.2 = u).card = Bset.card := by
      calc ∑ u : Fin n, (Bset.filter fun q => q.2 = u).card
          = ∑ u : Fin n, ∑ q ∈ Bset, if q.2 = u then 1 else 0 :=
            Finset.sum_congr rfl fun u _ => by simp
        _ = ∑ q ∈ Bset, ∑ u : Fin n, if q.2 = u then 1 else 0 := Finset.sum_comm
        _ = ∑ _q ∈ Bset, 1 := Finset.sum_congr rfl fun q _ => by
            rw [Finset.sum_eq_single q.2 (fun u _ hne => ite_eq_right hne.symm)
              (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
        _ = Bset.card := by simp
    exact_mod_cast hnat
  have hLoss3 : ((∑ u : Fin n, (stF.failL u).card) + (∑ u : Fin n, (stF.failR u).card) : ℝ) ≤
      (1 / 10000 : ℝ) * (Bset.card : ℝ) := by
    have hL : ∑ u : Fin n, ((stF.failL u).card : ℝ) ≤ 27 * δ * (Bset.card : ℝ) := by
      calc ∑ u : Fin n, ((stF.failL u).card : ℝ)
          ≤ ∑ u : Fin n, 27 * δ * (((Bset.filter fun q => q.1 = u).card : ℕ) : ℝ) :=
            Finset.sum_le_sum fun u _ => hinvF.2.2.2.2.2.2.1 u
        _ = 27 * δ * ∑ u : Fin n, ((Bset.filter fun q => q.1 = u).card : ℝ) := (Finset.mul_sum ..).symm
        _ = 27 * δ * (Bset.card : ℝ) := by rw [hsum_degL]
    have hR : ∑ u : Fin n, ((stF.failR u).card : ℝ) ≤ 27 * δ * (Bset.card : ℝ) := by
      calc ∑ u : Fin n, ((stF.failR u).card : ℝ)
          ≤ ∑ u : Fin n, 27 * δ * (((Bset.filter fun q => q.2 = u).card : ℕ) : ℝ) :=
            Finset.sum_le_sum fun u _ => hinvF.2.2.2.2.2.2.2 u
        _ = 27 * δ * ∑ u : Fin n, ((Bset.filter fun q => q.2 = u).card : ℝ) := (Finset.mul_sum ..).symm
        _ = 27 * δ * (Bset.card : ℝ) := by rw [hsum_degR]
    have hBnn : (0 : ℝ) ≤ (Bset.card : ℝ) := Nat.cast_nonneg _
    push_cast; dsimp only [δ] at hL hR; linarith
  -- Convert `stF.packed` into `Q_pack : Finset (DirTri T)`.
  let toTriQ (q : {q : Fin n × Fin n × Fin n // q ∈ stF.packed}) : DirTri T :=
    mkTri T (hinvF.1 q.1 q.2).2.2.2.2.2.1 (hinvF.1 q.1 q.2).2.2.2.2.2.2
      (bwdPairs_adj (hS₀_sub (hS₂_sub (hpack_S2 q.1 q.2))))
  have htoTriQ_disj : ∀ q₁ q₂ : {q : Fin n × Fin n × Fin n // q ∈ stF.packed},
      q₁ ≠ q₂ → Disjoint (triArcs T (toTriQ q₁)) (triArcs T (toTriQ q₂)) := by
    intro q₁ q₂ hne
    have hne' : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
    have h1 := hinvF.1 q₁.1 q₁.2
    have h2 := hinvF.1 q₂.1 q₂.2
    have hd := hinvF.2.1 q₁.1 q₁.2 q₂.1 q₂.2 hne'
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp he1) with ha | ha | ha <;>
    rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp he2) with hb | hb | hb
    · exact Finset.disjoint_left.mp hd.2 (Finset.mem_insert_self _ _)
        (ha.symm.trans hb ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hd.2 (Finset.mem_insert_self _ _)
        (ha.symm.trans hb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have heq := ha.symm.trans hb
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq; dsimp only at hx hy; omega
    · exact Finset.disjoint_left.mp hd.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (ha.symm.trans hb ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hd.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (ha.symm.trans hb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have heq := ha.symm.trans hb
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq; dsimp only at hx hy; omega
    · have heq := ha.symm.trans hb
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq; dsimp only at hx hy; omega
    · have heq := ha.symm.trans hb
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq; dsimp only at hx hy; omega
    · have heq := ha.symm.trans hb
      exact hd.1 (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
  have htoTriQ_inj : Function.Injective toTriQ := by
    intro q₁ q₂ heq
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (toTriQ q₁)
    exact Finset.disjoint_left.mp (htoTriQ_disj q₁ q₂ hne) he (heq ▸ he)
  let Q_pack : Finset (DirTri T) := stF.packed.attach.image toTriQ
  refine ⟨Q_pack, ?_, ?_, ?_⟩
  · refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp h2
    exact htoTriQ_disj q₁ q₂ fun h => hne (congrArg toTriQ h)
  · intro t ht e he
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
    have hq := hinvF.1 q.1 q.2
    have hcr := hS₀_cr (q.1.1, q.1.2.2) (hS₂_sub (hpack_S2 q.1 q.2))
    rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp he) with h | h | h
    · rw [h, isCrossing_iff_blkOf_ne hpart]
      intro heq; exact hq.2.2.2.1 (heq ▸ (blkOf_spec hpart q.1.2.1).2)
    · rw [h, isCrossing_iff_blkOf_ne hpart]
      intro heq; exact hq.2.2.2.2.1 (heq.symm ▸ (blkOf_spec hpart q.1.2.1).2)
    · rw [h, isCrossing_iff_blkOf_ne hpart]
      exact ((isCrossing_iff_blkOf_ne hpart q.1.1 q.1.2.2).mp hcr).symm
  · have hQcard : Q_pack.card = stF.packed.card := by
      dsimp only [Q_pack]
      rw [Finset.card_image_of_injective _ htoTriQ_inj, Finset.card_attach]
    have hS₂_eq : S₂.card = stF.packed.card + (∑ u : Fin n, (stF.failL u).card) + (∑ u : Fin n, (stF.failR u).card) := by
      have h1 := hinvF.2.2.2.2.1
      rw [List.append_nil, List.length_reverse, hL_len] at h1
      exact h1
    have hS₀_split : S₀.card = Sbad.card + Sbusy.card + S₂.card := by
      have hSbad_sub : Sbad ⊆ S₀ := Finset.filter_subset _ _
      have hSbusy_sub : Sbusy ⊆ S₁ := Finset.filter_subset _ _
      have h1 := Finset.card_sdiff_add_card_eq_card hSbad_sub
      have h2 := Finset.card_sdiff_add_card_eq_card hSbusy_sub
      change S₁.card + Sbad.card = S₀.card at h1
      change S₂.card + Sbusy.card = S₁.card at h2
      omega
    have hS₀_R : (S₀.card : ℝ) = (Sbad.card : ℝ) + (Sbusy.card : ℝ) + (Q_pack.card : ℝ) +
        ((∑ u : Fin n, (stF.failL u).card) + (∑ u : Fin n, (stF.failR u).card) : ℝ) := by
      have hnat : S₀.card = Sbad.card + Sbusy.card + Q_pack.card +
          ((∑ u : Fin n, (stF.failL u).card) + (∑ u : Fin n, (stF.failR u).card)) := by omega
      exact_mod_cast hnat
    linarith

end TournamentOrderingAndCrossing

/-! ## Section 5: The Headline Universal Tournament Gap Below 2 (§5) -/

section UniversalTournamentGap

/-- Every directed triangle `t` on `Fin n` that does NOT lie inside a single block of an interval
partition `blocks` contains at least one crossing backward arc. -/
private lemma crossing_tri_has_crossing_bwdPair {n : ℕ} {T : Digraph (Fin n)}
    {blocks : Finset (Finset (Fin n))} (hpart : IsIntervalPartition n blocks)
    (t : DirTri T)
    (hnot_int : ¬ ∃ P ∈ blocks, t.1.1 ∈ P ∧ t.1.2.1 ∈ P ∧ t.1.2.2 ∈ P) :
    ∃ (p : Fin n × Fin n) (hp : p ∈ bwdPairs T),
      IsCrossing blocks p ∧ triHasArc T t ⟨(p.2, p.1), bwdPairs_adj hp⟩ := by
  let a := t.1.1; let b := t.1.2.1; let c := t.1.2.2
  let minB (v : Fin n) : ℕ := ((blkOf hpart v).min' (hpart.1 _ (blkOf_spec hpart v).1)).1
  have hne_imp_min_ne : ∀ u v : Fin n, blkOf hpart u ≠ blkOf hpart v → minB u ≠ minB v := by
    intro u v hne heq
    have hm_eq : (blkOf hpart u).min' (hpart.1 _ (blkOf_spec hpart u).1) =
        (blkOf hpart v).min' (hpart.1 _ (blkOf_spec hpart v).1) := Fin.ext heq
    have hmem_u := Finset.min'_mem (blkOf hpart u) (hpart.1 _ (blkOf_spec hpart u).1)
    have hmem_v := Finset.min'_mem (blkOf hpart v) (hpart.1 _ (blkOf_spec hpart v).1)
    exact Finset.disjoint_left.mp (hpart.2.1 (blkOf_spec hpart u).1 (blkOf_spec hpart v).1 hne)
      hmem_u (hm_eq ▸ hmem_v)
  have hlt_of_min_lt : ∀ u v : Fin n, minB u < minB v → u.1 < v.1 := by
    intro u v hmlt
    have hne_blk : blkOf hpart u ≠ blkOf hpart v := fun h => by
      have : minB u = minB v := by dsimp only [minB]; simp [h]
      omega
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · exact hne_blk (by rw [Fin.ext heq])
    · have := blkMin_lt_of_lt_of_ne hpart hgt hne_blk.symm
      change minB v < minB u at this; omega
  have hnot_all_eq : ¬ (blkOf hpart a = blkOf hpart b ∧ blkOf hpart b = blkOf hpart c) := by
    rintro ⟨h1, h2⟩
    exact hnot_int ⟨blkOf hpart a, (blkOf_spec hpart a).1,
      (blkOf_spec hpart a).2, h1 ▸ (blkOf_spec hpart b).2, (h1.trans h2) ▸ (blkOf_spec hpart c).2⟩
  by_cases hA : minB b ≤ minB a ∧ minB c ≤ minB a
  · by_cases hab : blkOf hpart b ≠ blkOf hpart a
    · have hmlt : minB b < minB a := lt_of_le_of_ne hA.1 (hne_imp_min_ne b a hab)
      have hba_lt : b.1 < a.1 := hlt_of_min_lt b a hmlt
      have hp : (b, a) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_lt, t.2.1⟩
      exact ⟨(b, a), hp, (isCrossing_iff_blkOf_ne hpart b a).mpr hab, Or.inl rfl⟩
    · push Not at hab
      have hcb : blkOf hpart c ≠ blkOf hpart b := fun h => hnot_all_eq ⟨hab.symm, h.symm⟩
      have hmb_eq : minB b = minB a := by dsimp only [minB]; simp [hab]
      have hmlt : minB c < minB b := lt_of_le_of_ne (by omega) (hne_imp_min_ne c b hcb)
      have hcb_lt : c.1 < b.1 := hlt_of_min_lt c b hmlt
      have hp : (c, b) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb_lt, t.2.2.1⟩
      exact ⟨(c, b), hp, (isCrossing_iff_blkOf_ne hpart c b).mpr hcb, Or.inr (Or.inl rfl)⟩
  · by_cases hB : minB a ≤ minB b ∧ minB c ≤ minB b
    · by_cases hcb : blkOf hpart c ≠ blkOf hpart b
      · have hmlt : minB c < minB b := lt_of_le_of_ne hB.2 (hne_imp_min_ne c b hcb)
        have hcb_lt : c.1 < b.1 := hlt_of_min_lt c b hmlt
        have hp : (c, b) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb_lt, t.2.2.1⟩
        exact ⟨(c, b), hp, (isCrossing_iff_blkOf_ne hpart c b).mpr hcb, Or.inr (Or.inl rfl)⟩
      · push Not at hcb
        have hac : blkOf hpart a ≠ blkOf hpart c := fun h => hnot_all_eq ⟨h.trans hcb, hcb.symm⟩
        have hmc_eq : minB c = minB b := by dsimp only [minB]; simp [hcb]
        have hmlt : minB a < minB c := lt_of_le_of_ne (by omega) (hne_imp_min_ne a c hac)
        have hac_lt : a.1 < c.1 := hlt_of_min_lt a c hmlt
        have hp : (a, c) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac_lt, t.2.2.2.1⟩
        exact ⟨(a, c), hp, (isCrossing_iff_blkOf_ne hpart a c).mpr hac, Or.inr (Or.inr rfl)⟩
    · have hC : minB a ≤ minB c ∧ minB b ≤ minB c := by omega
      by_cases hac : blkOf hpart a ≠ blkOf hpart c
      · have hmlt : minB a < minB c := lt_of_le_of_ne hC.1 (hne_imp_min_ne a c hac)
        have hac_lt : a.1 < c.1 := hlt_of_min_lt a c hmlt
        have hp : (a, c) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac_lt, t.2.2.2.1⟩
        exact ⟨(a, c), hp, (isCrossing_iff_blkOf_ne hpart a c).mpr hac, Or.inr (Or.inr rfl)⟩
      · push Not at hac
        have hba : blkOf hpart b ≠ blkOf hpart a := fun h => hnot_all_eq ⟨h.symm, h.trans hac⟩
        have hma_eq : minB a = minB c := by dsimp only [minB]; simp [hac]
        have hmlt : minB b < minB a := lt_of_le_of_ne (by omega) (hne_imp_min_ne b a hba)
        have hba_lt : b.1 < a.1 := hlt_of_min_lt b a hmlt
        have hp : (b, a) ∈ bwdPairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_lt, t.2.1⟩
        exact ⟨(b, a), hp, (isCrossing_iff_blkOf_ne hpart b a).mpr hba, Or.inl rfl⟩

/-- Induced subdigraph of `T` on a block `P : Finset (Fin n)`. -/
private def blockDigraph {n : ℕ} (T : Digraph (Fin n)) (P : Finset (Fin n)) :
    Digraph {v : Fin n // v ∈ P} where
  adj u v := T.adj u.1 v.1
  loopless u := T.loopless u.1

/-- Lift a minimum cover and a maximum packing from the induced subdigraph on block `P` into `T`. -/
private lemma blockDigraph_lift_cover_and_packing {n : ℕ} (T : Digraph (Fin n)) (P : Finset (Fin n)) :
    (∃ C : Finset (Arc T), C.card ≤ tauC3 (blockDigraph T P) ∧
      ∀ t : DirTri T, t.1.1 ∈ P → t.1.2.1 ∈ P → t.1.2.2 ∈ P → ∃ e ∈ C, triHasArc T t e) ∧
    (∃ M : Finset (DirTri T), M.card = nuC3 (blockDigraph T P) ∧
      IsTriPacking T Finset.univ M ∧
      ∀ t ∈ M, ∀ e ∈ triArcs T t, e.1.1 ∈ P ∧ e.1.2 ∈ P) := by
  let TP := blockDigraph T P
  constructor
  · obtain ⟨C0, hC0, hC0c⟩ := exists_min_triCover TP Finset.univ
    rw [tauSel_univ_eq_tauC3] at hC0c
    let liftA (e : Arc TP) : Arc T := ⟨(e.1.1.1, e.1.2.1), e.2⟩
    refine ⟨C0.image liftA, Finset.card_image_le.trans (le_of_eq hC0c), ?_⟩
    intro t h1 h2 h3
    let tP : DirTri TP := mkTri TP (a := ⟨t.1.1, h1⟩) (b := ⟨t.1.2.1, h2⟩) (c := ⟨t.1.2.2, h3⟩)
      t.2.1 t.2.2.1 t.2.2.2.1
    obtain ⟨e0, he0C, he0t⟩ := hC0 tP (Finset.mem_univ _)
    refine ⟨liftA e0, Finset.mem_image_of_mem _ he0C, ?_⟩
    rcases (triHasArc_mkTri _ _ _ e0).mp he0t with h | h | h
    · have hx : e0.1.1.1 = t.1.1 := by rw [congrArg Prod.fst h]
      have hy : e0.1.2.1 = t.1.2.1 := by rw [congrArg Prod.snd h]
      exact Or.inl (Prod.ext hx hy)
    · have hx : e0.1.1.1 = t.1.2.1 := by rw [congrArg Prod.fst h]
      have hy : e0.1.2.1 = t.1.2.2 := by rw [congrArg Prod.snd h]
      exact Or.inr (Or.inl (Prod.ext hx hy))
    · have hx : e0.1.1.1 = t.1.2.2 := by rw [congrArg Prod.fst h]
      have hy : e0.1.2.1 = t.1.1 := by rw [congrArg Prod.snd h]
      exact Or.inr (Or.inr (Prod.ext hx hy))
  · obtain ⟨M0, hM0, hM0c⟩ := exists_max_triPacking TP Finset.univ
    rw [nuSel_univ_eq_nuC3] at hM0c
    let liftT (t : DirTri TP) : DirTri T := mkTri T t.2.1 t.2.2.1 t.2.2.2.1
    have hlift_disj : ∀ t₁ ∈ M0, ∀ t₂ ∈ M0, t₁ ≠ t₂ →
        Disjoint (triArcs T (liftT t₁)) (triArcs T (liftT t₂)) := by
      intro t₁ h1 t₂ h2 hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hhas_P : ∀ s : DirTri TP, e ∈ triArcs T (liftT s) →
          ∃ eP : Arc TP, eP.1.1.1 = e.1.1 ∧ eP.1.2.1 = e.1.2 ∧ eP ∈ triArcs TP s := by
        intro s hs
        rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp hs) with h | h | h
        · exact ⟨⟨(s.1.1, s.1.2.1), s.2.1⟩, by rw [h], by rw [h], mem_triArcs.mpr (Or.inl rfl)⟩
        · exact ⟨⟨(s.1.2.1, s.1.2.2), s.2.2.1⟩, by rw [h], by rw [h], mem_triArcs.mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨⟨(s.1.2.2, s.1.1), s.2.2.2.1⟩, by rw [h], by rw [h], mem_triArcs.mpr (Or.inr (Or.inr rfl))⟩
      obtain ⟨e1, hx1, hy1, hm1⟩ := hhas_P t₁ he1
      obtain ⟨e2, hx2, hy2, hm2⟩ := hhas_P t₂ he2
      have heq : e1 = e2 := Subtype.ext (Prod.ext (Subtype.ext (hx1.trans hx2.symm)) (Subtype.ext (hy1.trans hy2.symm)))
      exact Finset.disjoint_left.mp (hM0.2 t₁ h1 t₂ h2 hne) hm1 (heq ▸ hm2)
    have hlift_inj : Set.InjOn liftT M0 := fun t₁ h1 t₂ h2 heq => by
      by_contra hne
      obtain ⟨e, he⟩ := triArcs_nonempty (liftT t₁)
      exact Finset.disjoint_left.mp (hlift_disj t₁ h1 t₂ h2 hne) he (heq ▸ he)
    refine ⟨M0.image liftT, by rw [Finset.card_image_of_injOn hlift_inj, hM0c],
      ⟨Finset.subset_univ _, fun s₁ h1 s₂ h2 hne => by
        obtain ⟨t₁, ht1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨t₂, ht2, rfl⟩ := Finset.mem_image.mp h2
        exact hlift_disj t₁ ht1 t₂ ht2 fun h => hne (congrArg liftT h)⟩, ?_⟩
    intro s hs e he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    rcases (triHasArc_mkTri _ _ _ e).mp (mem_triArcs.mp he) with h | h | h
    · exact ⟨by rw [h]; exact t.1.1.2, by rw [h]; exact t.1.2.1.2⟩
    · exact ⟨by rw [h]; exact t.1.2.1.2, by rw [h]; exact t.1.2.2.2⟩
    · exact ⟨by rw [h]; exact t.1.2.2.2, by rw [h]; exact t.1.1.2⟩

/-- **HEADLINE THEOREM (Astra #128 §5 — Universal Tournament `C₃`-Tuza Gap Below 2):**
There exists a single universal positive natural number `Q` such that EVERY finite tournament `D`
(of arbitrary order and arbitrary score sequence) satisfies
`Q * tauC3 (toHRDigraph D) + nuC3 (toHRDigraph D) ≤ 2 * Q * nuC3 (toHRDigraph D)`,
i.e. `tauC3 D ≤ (2 - 1 / Q) * nuC3 D`. -/
theorem tournament_universal_tuza_gap :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : DATG.Core.Coverage.Digraph V),
        D.IsTournament →
        Q * tauC3 (toHRDigraph D) + nuC3 (toHRDigraph D) ≤ 2 * Q * nuC3 (toHRDigraph D) := by
  -- Universal parameters independent of any tournament.
  let L : ℕ := 10 ^ 6
  let ρ : ℝ := 1 / 10 ^ 32
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by dsimp only [ρ]; norm_num
  let a_min : ℝ := ρ ^ 9999
  have hamin_pos : 0 < a_min := pow_pos hρ_pos 9999
  let η : ℝ := a_min / (10 ^ 4 * 121 * (L : ℝ) ^ 2)
  have hη_pos : 0 < η := div_pos hamin_pos (by dsimp only [L]; positivity)
  obtain ⟨N_dense, hDense⟩ := dense_full_oriented_tuza_thirty_seven_twentieths hη_pos
  let N_eff : ℕ := max N_dense 2
  let R : ℕ := max N_eff (10 ^ 6)
  let H₀ : ℕ := 10 ^ 5 * (R + 1) ^ 2
  let r₀ : ℕ := 3 * (R + 2 * H₀)
  let Q : ℕ := 2000 * 2 ^ r₀ * Nat.choose (r₀ + 3) 3
  have hQ_ge8 : 8 ≤ Q := by
    have h1 : 1 ≤ 2 ^ r₀ := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ Nat.choose (r₀ + 3) 3 := Nat.choose_pos (by omega)
    dsimp only [Q]
    have h3 : 2000 * 1 * 1 ≤ 2000 * 2 ^ r₀ * Nat.choose (r₀ + 3) 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2000 h1) h2
    omega
  refine ⟨Q, by omega, ?_⟩
  intro V _ _ D hTour
  obtain ⟨T, σ, hT, hmin, hadj⟩ := exists_minBwdOrder_equiv D hTour
  have ⟨htau_eq, hnu_eq⟩ := tauC3_nuC3_equiv (toHRDigraph D) T σ hadj
  rw [htau_eq, hnu_eq]
  let n := Fintype.card V
  let Bset := bwdPairs T
  let B := Bset.card
  by_cases hB0 : B = 0
  · have htau0 : tauC3 T = 0 := Nat.eq_zero_of_le_zero (hB0 ▸ tauC3_le_bwdPairs T)
    rw [htau0, mul_zero, zero_add]
    have : 1 * nuC3 T ≤ (2 * Q) * nuC3 T := Nat.mul_le_mul_right _ (by omega)
    omega
  · -- Case split on short backward arcs of length `≤ R`.
    by_cases hshort : B ≤ 1000 * (shortBwd T R).card
    · -- Case 1: Many short backward arcs (`≥ B / 1000`) ⟹ bounded-load defect bound!
      have hdef := tournament_short_arc_defect_bound hT hmin (R := R) (by dsimp only [R]; omega) hshort
      have hnu_le_B : (nuC3 T : ℤ) ≤ (B : ℤ) := by exact_mod_cast nuC3_le_bwdPairs T
      have hdef_eq : tuzaDefect T Finset.univ = 2 * (nuC3 T : ℤ) - (tauC3 T : ℤ) := by
        dsimp only [tuzaDefect]; rw [nuSel_univ_eq_nuC3, tauSel_univ_eq_tauC3]
      rw [hdef_eq] at hdef
      have hZ : (Q : ℤ) * (tauC3 T : ℤ) + (nuC3 T : ℤ) ≤ 2 * (Q : ℤ) * (nuC3 T : ℤ) := by
        change (B : ℤ) ≤ (Q : ℤ) * (2 * (nuC3 T : ℤ) - (tauC3 T : ℤ)) at hdef
        linarith
      exact_mod_cast hZ
    · -- Case 2: Fewer than `B / 1000` short backward arcs ⟹ band pigeonhole + partition + sparse crossing!
      push Not at hshort
      -- Step 2.1: Band pigeonhole among `10000` disjoint bands `[ρ^(i+1), ρ^i)`.
      let Band (i : Fin 10000) : Finset (Fin n × Fin n) :=
        Bset.filter fun p => IsDensePair Bset (ρ ^ (i.1 + 1)) p ∧ ¬ IsDensePair Bset (ρ ^ i.1) p
      have hBand_disj : ((Finset.univ : Finset (Fin 10000)) : Set (Fin 10000)).PairwiseDisjoint Band := by
        intro i _ j _ hne
        change Disjoint (Band i) (Band j)
        rw [Finset.disjoint_left]
        intro p h1 h2
        have hmono : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → IsDensePair Bset c₂ p → IsDensePair Bset c₁ p := by
          intro c₁ c₂ hle ⟨l, r, h1', h2', h3', h4'⟩
          exact ⟨l, r, h1', h2', h3', (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans h4'⟩
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : ρ ^ j.1 ≤ ρ ^ (i.1 + 1) := pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by omega)
          exact (Finset.mem_filter.mp h2).2.2 (hmono hle (Finset.mem_filter.mp h1).2.1)
        · have hle : ρ ^ i.1 ≤ ρ ^ (j.1 + 1) := pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by omega)
          exact (Finset.mem_filter.mp h1).2.2 (hmono hle (Finset.mem_filter.mp h2).2.1)
      have hBand_sum : ∑ i : Fin 10000, (Band i).card ≤ B := by
        rw [← Finset.card_biUnion hBand_disj]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
      have hex_band : ∃ i₀ : Fin 10000, 10000 * (Band i₀).card ≤ B := by
        by_contra hno; push Not at hno
        have hlt : ∑ _i : Fin 10000, B < ∑ i : Fin 10000, 10000 * (Band i).card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hno i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at hlt
        omega
      obtain ⟨i₀, hi₀_card⟩ := hex_band
      let a : ℝ := ρ ^ i₀.1
      let b : ℝ := ρ * a
      have ha_pos : 0 < a := pow_pos hρ_pos _
      have ha_le1 : a ≤ 1 := pow_le_one₀ (le_of_lt hρ_pos) hρ_le1
      have hamin_le_a : a_min ≤ a := pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by have := i₀.isLt; omega)
      have hb_eq : b = ρ ^ (i₀.1 + 1) := by dsimp only [b, a]; rw [pow_succ']
      -- Step 2.2: Apply `LinearTripleNibble.padded_interval_partition` at level `a`.
      obtain ⟨blocks, hpart, hsq, hdense_cr⟩ :=
        padded_interval_partition Bset (fun p hp => bwdPairs_lt hp) (L := L) (by dsimp only [L]; omega) ha_pos
      -- Step 2.3: Apply `tournament_sparse_crossing_packing` at level `a`.
      obtain ⟨Q_pack, hQ_pack, hQ_cr, hS0_le⟩ :=
        tournament_sparse_crossing_packing hT hmin hpart ha_pos ha_le1 hsq
      -- Step 2.4: Dense covers & disjoint packings inside each large block `P ∈ Large`.
      let Large := blocks.filter fun P => N_eff ≤ P.card
      have hLarge_sub_NS : Large ⊆ blocks.filter fun P => 1 < P.card := fun P hP => by
        obtain ⟨hPb, hge⟩ := Finset.mem_filter.mp hP
        exact Finset.mem_filter.mpr ⟨hPb, by dsimp only [N_eff] at hge; omega⟩
      have hblock_ex : ∀ P : Finset (Fin n),
          ∃ C : Finset (Arc T), C.card ≤ tauC3 (blockDigraph T P) ∧
            ∀ t : DirTri T, t.1.1 ∈ P → t.1.2.1 ∈ P → t.1.2.2 ∈ P → ∃ e ∈ C, triHasArc T t e :=
        fun P => (blockDigraph_lift_cover_and_packing T P).1
      choose blkCov hblkCov_card hblkCov_hit using hblock_ex
      have hblock_pak : ∀ P : Finset (Fin n),
          ∃ M : Finset (DirTri T), M.card = nuC3 (blockDigraph T P) ∧
            IsTriPacking T Finset.univ M ∧
            ∀ t ∈ M, ∀ e ∈ triArcs T t, e.1.1 ∈ P ∧ e.1.2 ∈ P :=
        fun P => (blockDigraph_lift_cover_and_packing T P).2
      choose blkPak hblkPak_card hblkPak_pack hblkPak_in using hblock_pak
      -- Unite disjoint packings `(Large.biUnion blkPak) ∪ Q_pack` to get `P_sum + Q_pack.card ≤ nuC3 T`.
      have hPak_disj : (Large : Set (Finset (Fin n))).PairwiseDisjoint blkPak := by
        intro P₁ h1 P₂ h2 hne
        change Disjoint (blkPak P₁) (blkPak P₂)
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨e, he⟩ := triArcs_nonempty t
        have he1 := hblkPak_in P₁ t ht1 e he
        have he2 := hblkPak_in P₂ t ht2 e he
        exact Finset.disjoint_left.mp (hpart.2.1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
          he1.1 he2.1
      have hPak_disj_Q : Disjoint (Large.biUnion blkPak) Q_pack := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨P, hPL, htP⟩ := Finset.mem_biUnion.mp ht1
        obtain ⟨e, he⟩ := triArcs_nonempty t
        have heP := hblkPak_in P t htP e he
        exact hQ_cr t ht2 e he P (Finset.mem_filter.mp hPL).1 heP
      have hUnion_pack : IsTriPacking T Finset.univ ((Large.biUnion blkPak) ∪ Q_pack) := by
        refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_union.mp h1 with h1L | h1Q <;> rcases Finset.mem_union.mp h2 with h2L | h2Q
        · obtain ⟨P₁, hP1, ht1⟩ := Finset.mem_biUnion.mp h1L
          obtain ⟨P₂, hP2, ht2⟩ := Finset.mem_biUnion.mp h2L
          by_cases hPeq : P₁ = P₂
          · subst hPeq; exact (hblkPak_pack P₁).2 t₁ ht1 t₂ ht2 hne
          · rw [Finset.disjoint_left]; intro e he1 he2
            exact Finset.disjoint_left.mp (hpart.2.1 (Finset.mem_filter.mp hP1).1 (Finset.mem_filter.mp hP2).1 hPeq)
              (hblkPak_in P₁ t₁ ht1 e he1).1 (hblkPak_in P₂ t₂ ht2 e he2).1
        · obtain ⟨P₁, hP1, ht1⟩ := Finset.mem_biUnion.mp h1L
          rw [Finset.disjoint_left]; intro e he1 he2
          exact hQ_cr t₂ h2Q e he2 P₁ (Finset.mem_filter.mp hP1).1 (hblkPak_in P₁ t₁ ht1 e he1)
        · obtain ⟨P₂, hP2, ht2⟩ := Finset.mem_biUnion.mp h2L
          rw [Finset.disjoint_left]; intro e he1 he2
          exact hQ_cr t₁ h1Q e he1 P₂ (Finset.mem_filter.mp hP2).1 (hblkPak_in P₂ t₂ ht2 e he2)
        · exact hQ_pack.2 t₁ h1Q t₂ h2Q hne
      have hPQ_le_nu : (∑ P ∈ Large, (nuC3 (blockDigraph T P) : ℝ)) + (Q_pack.card : ℝ) ≤ (nuC3 T : ℝ) := by
        have hnat : (∑ P ∈ Large, nuC3 (blockDigraph T P)) + Q_pack.card ≤ nuC3 T := by
          rw [← nuSel_univ_eq_nuC3]
          calc (∑ P ∈ Large, nuC3 (blockDigraph T P)) + Q_pack.card
              = (∑ P ∈ Large, (blkPak P).card) + Q_pack.card := by
                congr 1; exact Finset.sum_congr rfl fun P _ => (hblkPak_card P).symm
            _ = (Large.biUnion blkPak).card + Q_pack.card := by rw [Finset.card_biUnion hPak_disj]
            _ = ((Large.biUnion blkPak) ∪ Q_pack).card := (Finset.card_union_of_disjoint hPak_disj_Q).symm
            _ ≤ nuSel T Finset.univ := card_le_nuSel hUnion_pack
        exact_mod_cast hnat
      -- Step 2.5: Global cover `C_all` uniting `Large` block covers, small-block internal backward arcs,
      -- and ALL crossing backward arcs!
      let SmallInt : Finset (Fin n × Fin n) :=
        Bset.filter fun p => ∃ P ∈ blocks, P.card < N_eff ∧ p.1 ∈ P ∧ p.2 ∈ P
      let CrossAll : Finset (Fin n × Fin n) := Bset.filter fun p => IsCrossing blocks p
      let bwdArcSet (S : Finset (Fin n × Fin n)) (hS : S ⊆ Bset) : Finset (Arc T) :=
        S.attach.image fun p => ⟨(p.1.2, p.1.1), bwdPairs_adj (hS p.2)⟩
      let C_large : Finset (Arc T) := Large.biUnion blkCov
      let C_extra : Finset (Arc T) :=
        bwdArcSet (SmallInt ∪ CrossAll) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hC_cov : IsTriCover T Finset.univ (C_large ∪ C_extra) := by
        intro t _
        by_cases hint : ∃ P ∈ blocks, t.1.1 ∈ P ∧ t.1.2.1 ∈ P ∧ t.1.2.2 ∈ P
        · obtain ⟨P, hPb, h1, h2, h3⟩ := hint
          by_cases hPL : N_eff ≤ P.card
          · obtain ⟨e, heC, heT⟩ := hblkCov_hit P t h1 h2 h3
            exact ⟨e, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPb, hPL⟩, heC⟩), heT⟩
          · obtain ⟨p, hpB, hhas⟩ := dirTri_has_bwdPair T t
            have hpInP : p.1 ∈ P ∧ p.2 ∈ P := by
              rcases hhas with h | h | h
              · exact ⟨by rw [(Prod.mk.inj h).2]; exact h2, by rw [(Prod.mk.inj h).1]; exact h1⟩
              · exact ⟨by rw [(Prod.mk.inj h).2]; exact h3, by rw [(Prod.mk.inj h).1]; exact h2⟩
              · exact ⟨by rw [(Prod.mk.inj h).2]; exact h1, by rw [(Prod.mk.inj h).1]; exact h3⟩
            have hpS : p ∈ SmallInt ∪ CrossAll := Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hpB, P, hPb, by omega, hpInP.1, hpInP.2⟩)
            exact ⟨⟨(p.2, p.1), bwdPairs_adj hpB⟩,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, rfl⟩), hhas⟩
        · obtain ⟨p, hpB, hcr, hhas⟩ := crossing_tri_has_crossing_bwdPair hpart t hint
          have hpS : p ∈ SmallInt ∪ CrossAll := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpB, hcr⟩)
          exact ⟨⟨(p.2, p.1), bwdPairs_adj hpB⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, rfl⟩), hhas⟩
      -- Bound `C_large.card` via `dense_full_oriented_tuza_thirty_seven_twentieths`.
      have hClarge_le : (C_large.card : ℝ) ≤
          (37 / 20 : ℝ) * (∑ P ∈ Large, (nuC3 (blockDigraph T P) : ℝ)) + (1 / 10000 : ℝ) * (B : ℝ) := by
        have hper_P : ∀ P ∈ Large, ((blkCov P).card : ℝ) ≤
            (37 / 20 : ℝ) * (nuC3 (blockDigraph T P) : ℝ) + η * (P.card : ℝ) ^ 2 := by
          intro P hPL
          have hPge : N_dense ≤ Fintype.card {v : Fin n // v ∈ P} := by
            rw [Fintype.card_coe]; have := (Finset.mem_filter.mp hPL).2; dsimp only [N_eff] at this; omega
          have hOrP : (toCovDigraph (blockDigraph T P)).IsOriented := fun u v h1 h2 =>
            isOriented_of_isTournament hT u.1 v.1 h1 h2
          have hd := hDense {v : Fin n // v ∈ P} (toCovDigraph (blockDigraph T P)) hOrP hPge
          rw [Fintype.card_coe] at hd
          have h1 : ((blkCov P).card : ℝ) ≤ (tauC3 (blockDigraph T P) : ℝ) := by exact_mod_cast hblkCov_card P
          exact h1.trans hd
        have herr_le : η * ∑ P ∈ Large, (P.card : ℝ) ^ 2 ≤ (1 / 10000 : ℝ) * (B : ℝ) := by
          have hsum_sq : ∑ P ∈ Large, (P.card : ℝ) ^ 2 ≤
              121 * (L : ℝ) ^ 2 * (B : ℝ) / a :=
            (Finset.sum_le_sum_of_subset_of_nonneg hLarge_sub_NS fun _ _ _ => sq_nonneg _).trans hsq
          have h1 := mul_le_mul_of_nonneg_left hsum_sq (le_of_lt hη_pos)
          have h2 : η * (121 * (L : ℝ) ^ 2 * (B : ℝ) / a) = (a_min / a) * ((1 / 10000 : ℝ) * (B : ℝ)) := by
            dsimp only [η, L]; field_simp [ne_of_gt ha_pos]; ring
          have h3 : a_min / a ≤ 1 := (div_le_one ha_pos).mpr hamin_le_a
          have h4 : (a_min / a) * ((1 / 10000 : ℝ) * (B : ℝ)) ≤ 1 * ((1 / 10000 : ℝ) * (B : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          calc η * ∑ P ∈ Large, (P.card : ℝ) ^ 2
              ≤ η * (121 * (L : ℝ) ^ 2 * (B : ℝ) / a) := h1
            _ = (a_min / a) * ((1 / 10000 : ℝ) * (B : ℝ)) := h2
            _ ≤ 1 * ((1 / 10000 : ℝ) * (B : ℝ)) := h4
            _ = (1 / 10000 : ℝ) * (B : ℝ) := one_mul _
        have hnat : C_large.card ≤ ∑ P ∈ Large, (blkCov P).card := Finset.card_biUnion_le
        calc (C_large.card : ℝ) ≤ ∑ P ∈ Large, ((blkCov P).card : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ P ∈ Large, ((37 / 20 : ℝ) * (nuC3 (blockDigraph T P) : ℝ) + η * (P.card : ℝ) ^ 2) :=
              Finset.sum_le_sum hper_P
          _ = (37 / 20 : ℝ) * (∑ P ∈ Large, (nuC3 (blockDigraph T P) : ℝ)) + η * ∑ P ∈ Large, (P.card : ℝ) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (37 / 20 : ℝ) * (∑ P ∈ Large, (nuC3 (blockDigraph T P) : ℝ)) + (1 / 10000 : ℝ) * (B : ℝ) :=
              add_le_add le_rfl herr_le
      -- Bound `C_extra.card ≤ SmallInt.card + CrossAll.card`.
      let CrossShort := CrossAll.filter fun p => p.2.1 - p.1.1 < 10 ^ 6
      let CrossLong := CrossAll.filter fun p => 10 ^ 6 ≤ p.2.1 - p.1.1
      let DenseCr := Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing blocks p
      let S₀ := Bset.filter fun p =>
        IsCrossing blocks p ∧ (10 ^ 6 : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) ∧
        ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
          (intervalCount Bset l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2
      have hSmallShort_le : (SmallInt.card : ℝ) + (CrossShort.card : ℝ) ≤ (1 / 1000 : ℝ) * (B : ℝ) := by
        have hdisj : Disjoint SmallInt CrossShort := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨_, P, hPb, _, hp1, hp2⟩ := Finset.mem_filter.mp h1
          have hcr := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact hcr P hPb ⟨hp1, hp2⟩
        have hsub : SmallInt ∪ CrossShort ⊆ shortBwd T R := by
          intro p hp
          rcases Finset.mem_union.mp hp with h1 | h2
          · obtain ⟨hpB, P, hPb, hPsmall, hp1, hp2⟩ := Finset.mem_filter.mp h1
            have hdist := block_dist_lt_card hpart hPb hp1 hp2 (le_of_lt (bwdPairs_lt hpB))
            exact Finset.mem_filter.mpr ⟨hpB, by dsimp only [R]; omega⟩
          · obtain ⟨hpC, hlt⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpC).1, by dsimp only [R]; omega⟩
        have hnat : SmallInt.card + CrossShort.card ≤ (shortBwd T R).card := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
        have hR : 1000 * ((SmallInt.card : ℝ) + (CrossShort.card : ℝ)) ≤ (B : ℝ) := by
          have : 1000 * (SmallInt.card + CrossShort.card) ≤ B := by omega
          exact_mod_cast this
        linarith
      have hLong_sub : CrossLong ⊆ DenseCr ∪ Band i₀ ∪ S₀ := by
        intro p hp
        obtain ⟨hpC, hlen⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpB, hcr⟩ := Finset.mem_filter.mp hpC
        by_cases hda : IsDensePair Bset a p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpB, hda, hcr⟩))
        · by_cases hdb : IsDensePair Bset (ρ ^ (i₀.1 + 1)) p
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpB, hdb, hda⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpB, hcr, by exact_mod_cast hlen, ?_⟩)
            intro l r hl hr hrn
            by_contra hgt; push Not at hgt
            exact hdb ⟨l, r, hl, hr, hrn, hb_eq ▸ le_of_lt hgt⟩
      have hCextra_le : (C_extra.card : ℝ) ≤ (Q_pack.card : ℝ) + (15 / 10000 : ℝ) * (B : ℝ) := by
        have h1 : C_extra.card ≤ SmallInt.card + CrossAll.card := by
          calc C_extra.card ≤ (SmallInt ∪ CrossAll).attach.card := Finset.card_image_le
            _ = (SmallInt ∪ CrossAll).card := Finset.card_attach
            _ ≤ SmallInt.card + CrossAll.card := Finset.card_union_le _ _
        have h2 : CrossAll.card = CrossLong.card + CrossShort.card := by
          have hs := Finset.card_filter_add_card_filter_not (s := CrossAll) (p := fun p => 10 ^ 6 ≤ p.2.1 - p.1.1)
          have hnot : CrossAll.filter (fun p => ¬ 10 ^ 6 ≤ p.2.1 - p.1.1) = CrossShort := by
            ext p; simp [CrossShort]
          rw [hnot] at hs; exact hs.symm
        have h3 : CrossLong.card ≤ DenseCr.card + (Band i₀).card + S₀.card := by
          have ha := Finset.card_le_card hLong_sub
          have hb := Finset.card_union_le (DenseCr ∪ Band i₀) S₀
          have hc := Finset.card_union_le DenseCr (Band i₀)
          omega
        have htotR : (C_extra.card : ℝ) ≤ (SmallInt.card : ℝ) + (CrossShort.card : ℝ) +
            (DenseCr.card : ℝ) + ((Band i₀).card : ℝ) + (S₀.card : ℝ) := by
          have hnat : C_extra.card ≤ SmallInt.card + CrossShort.card + DenseCr.card + (Band i₀).card + S₀.card := by omega
          exact_mod_cast hnat
        have hBand_R : ((Band i₀).card : ℝ) ≤ (1 / 10000 : ℝ) * (B : ℝ) := by
          have h : 10000 * ((Band i₀).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hi₀_card
          linarith
        have hDenseCr_R : (DenseCr.card : ℝ) ≤ (52 / 10 ^ 6 : ℝ) * (B : ℝ) := by
          have h : (DenseCr.card : ℝ) ≤ 52 * (B : ℝ) / (L : ℝ) := hdense_cr
          dsimp only [L] at h; push_cast at h; linarith
        have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
        have hS0_le' : (S₀.card : ℝ) ≤ (Q_pack.card : ℝ) + (3 / 10000 : ℝ) * (B : ℝ) := hS0_le
        linarith
      -- Final arithmetic assembly: `tauC3 T ≤ (37/20) * P_sum + Q_pack + (16/10000) * B ≤ (15/8) * nuC3 T`!
      have htau_le_all : (tauC3 T : ℝ) ≤ (C_large.card : ℝ) + (C_extra.card : ℝ) := by
        have hnat : tauC3 T ≤ C_large.card + C_extra.card := by
          rw [← tauSel_univ_eq_tauC3]
          exact (tauSel_le_card hC_cov).trans (Finset.card_union_le _ _)
        exact_mod_cast hnat
      have hB_le_6nu : (B : ℝ) ≤ 6 * (nuC3 T : ℝ) := by exact_mod_cast minBwd_le_six_nuC3 hT hmin
      have hP_nn : (0 : ℝ) ≤ ∑ P ∈ Large, (nuC3 (blockDigraph T P) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hQ_nn : (0 : ℝ) ≤ (Q_pack.card : ℝ) := Nat.cast_nonneg _
      have htau_15_8 : (tauC3 T : ℝ) ≤ (15 / 8 : ℝ) * (nuC3 T : ℝ) := by
        linarith [htau_le_all, hClarge_le, hCextra_le, hPQ_le_nu, hB_le_6nu, hQ_nn]
      have hQR : (8 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge8
      have hnu_nn : (0 : ℝ) ≤ (nuC3 T : ℝ) := Nat.cast_nonneg _
      have hfinal_R : (Q : ℝ) * (tauC3 T : ℝ) + (nuC3 T : ℝ) ≤ 2 * (Q : ℝ) * (nuC3 T : ℝ) := by
        have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left htau_15_8 hQ_nn
        have hcoeff : (Q : ℝ) * (15 / 8 : ℝ) + 1 ≤ 2 * (Q : ℝ) := by linarith [hQR]
        have h2 := mul_le_mul_of_nonneg_right hcoeff hnu_nn
        calc (Q : ℝ) * (tauC3 T : ℝ) + (nuC3 T : ℝ)
            ≤ (Q : ℝ) * ((15 / 8 : ℝ) * (nuC3 T : ℝ)) + (nuC3 T : ℝ) := add_le_add h1 le_rfl
          _ = ((Q : ℝ) * (15 / 8 : ℝ) + 1) * (nuC3 T : ℝ) := by ring
          _ ≤ (2 * (Q : ℝ)) * (nuC3 T : ℝ) := h2
          _ = 2 * (Q : ℝ) * (nuC3 T : ℝ) := by ring
      exact_mod_cast hfinal_R

/-- `HoleRotation.Digraph` wrapper of `tournament_universal_tuza_gap`. -/
theorem tournament_universal_tuza_gap_hr :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Digraph V),
        (toCovDigraph D).IsTournament →
        Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D := by
  obtain ⟨Q, hQ, hbound⟩ := tournament_universal_tuza_gap
  exact ⟨Q, hQ, fun V _ _ D hT => hbound V (toCovDigraph D) hT⟩

end UniversalTournamentGap

end DATG.Targets.Tuza.FractionalAndTournamentGap
