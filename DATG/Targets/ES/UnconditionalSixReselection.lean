/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.ES.AsymFiveAndWeightedDAG
import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.TotalBipartite
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.DPCG
import DATG.Core.PlanarDuality
import Mathlib.Tactic

/-!
# DATG.Targets.ES.UnconditionalSixReselection — Unconditional `Δ⁻ ≤ 6` (`1785 q₂ ≤ 926 |V|`), `Δ⁻ ≤ 7` (`9071 q₂ ≤ 5040 |V|`), & Zero-4CT 4-Layer Ordered Pair-Block Planar KP Law

Lean 4.35 certification of Carbon #5 Objective 3 (Theorems 3.1, 3.2, 3.3) for the Erdős–Székely
quasi-kernel conjecture (`ES-QK`), allowing arbitrary digons and unbounded out-degrees throughout,
with zero Four-Color Theorem assumptions:

1. **Theorem 3.1 (`deltaIn_le_six_q2_le_926_1785`, `deltaIn_le_six_q2_le_174_335`):**
   - Saddle-point 16:13 mixture (`kappaSaddleDeg`: `1, 277/435, 131/290, 39/145` for `d = 0, 1, 2, 3`)
     of the local palette-threshold rule `paletteThresholdSet` and the 3-block paired-color rule
     `tbEvenSet` (`r = 3`) on every induced subdigraph with `Δ⁻(D[T]) ≤ 3`.
   - Automatic isolation and pre-target peeling of top-weight asymmetric cycles `Cyc_top`
     (weight `4` at `Δ⁻ ≤ 6`, weight `5` at `Δ⁻ ≤ 7`), unified global-reselection weighted-DAG
     pricing engine combining `protected_image_bound`, `target_lemma_global_kp`, and
     `global_trim`, and parameterized forward-difference threshold verification.
   - Unconditional **`1785 * D.q2 ≤ 926 * Fintype.card V`** (`< 10/19`, `≈ 0.51877`) and
     off-the-shelf **`335 * D.q2 ≤ 174 * Fintype.card V`** for EVERY finite sink-free digraph `D`
     with `Δ⁻(D) ≤ 6` (arbitrary digons, zero forbidden cycles).
2. **Theorem 3.2 (`deltaIn_le_seven_q2_le_5040_9071`):**
   - Unconditional **`9071 * D.q2 ≤ 5040 * Fintype.card V`** (`< 9/16`, `≈ 0.55562`) for EVERY
     finite sink-free digraph `D` with `Δ⁻(D) ≤ 7` (arbitrary digons, zero forbidden cycles).
3. **Theorem 3.3 (`twoFoldNine_orderedPairBlock_kp`, `planar_deltaIn_le_three_vQK_le_34_63`,
   `planar_deltaIn_le_two_vQK_le_155_378`):**
   - Zero-4CT 4-layer ordered pair-block KP law on any two-fold 9-colored subdigraph `D[T]`,
     achieving exact survival `pBlock9 = (1, 223/378, 29/63, 5/12)` and global affine floor
     `pBlock9(d) ≥ 69/126 - (11/252) * d`.
   - Unconditional zero-4CT arbitrary-digon planar bounds:
     * `Δ⁻(D) ≤ 3 ⇒ HasQKLoadLe D (34/63)`, `63 * D.q2 ≤ 34 * |V|`, `DPCG.vQK ≤ 34/63 < 5/9 < 7/12`;
     * `Δ⁻(D) ≤ 2 ⇒ HasQKLoadLe D (155/378)`, `378 * D.q2 ≤ 155 * |V|`, `DPCG.vQK ≤ 155/378 < 1/2`.
-/

namespace DATG.Targets.ES.UnconditionalSixReselection

open Finset
open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.BrooksAndPlanar
open DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
open DATG.Targets.ES.AsymFiveAndWeightedDAG

/-! ## Section 1: 16:13 Saddle-Point 6-Color KP Law (`Δ⁻(D[T]) ≤ 3`) -/

section SaddlePointKP

variable {V : Type*} [Fintype V]

/-- Degree-sensitive survival floor of the 16:13 saddle-point mixture (`13 * tbEven + 16 * localPalette`
out of `29 * 720 = 20880`): `1, 277/435, 131/290, 39/145` for `d = 0, 1, 2, 3`. -/
noncomputable def kappaSaddleDeg : ℕ → ℝ
  | 0 => 1
  | 1 => 277 / 435
  | 2 => 131 / 290
  | _ => 39 / 145

lemma kappaSaddleDeg_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    kappaSaddleDeg d₂ ≤ kappaSaddleDeg d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold kappaSaddleDeg; norm_num
  | 0, 2 => unfold kappaSaddleDeg; norm_num
  | 0, _ + 3 => unfold kappaSaddleDeg; norm_num
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold kappaSaddleDeg; norm_num
  | 1, _ + 3 => unfold kappaSaddleDeg; norm_num
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold kappaSaddleDeg; norm_num
  | _ + 3, _ + 3 => exact le_rfl
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

private lemma tbEvenUnion_six_subset_local (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ b, tbEvenUnion D T (r := 3) col π b ⊆ T
  | 0 => Finset.empty_subset _
  | b + 1 => Finset.union_subset (tbEvenUnion_six_subset_local D T col π b)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma tbEvenSet_six_subset_local (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    tbEvenSet D T (r := 3) col π ⊆ T :=
  tbEvenUnion_six_subset_local D T col π 3

private lemma isKernelPerfect_tbEvenSet_six_local (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (π : Equiv.Perm (Fin 6)) :
    D.IsKernelPerfect (tbEvenSet D T (r := 3) col π) := by
  have hcol_ind : ∀ c : Fin 6, D.IsIndep (T.filter (fun v => col v = c)) := fun c u hu v hv hadj =>
    hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hblock_kp : ∀ b : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = b)) := by
    intro b
    by_cases hb : 2 * b + 1 < 6
    · let c₁ := π ⟨2 * b, by omega⟩
      let c₂ := π ⟨2 * b + 1, hb⟩
      have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = b) ⊆
          T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
        rcases (show (π.symm (col v)).val = 2 * b ∨ (π.symm (col v)).val = 2 * b + 1 by omega) with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, by
            have : π.symm (col v) = ⟨2 * b, by omega⟩ := Fin.ext h0
            dsimp only [c₁]; rw [← this, Equiv.apply_symm_apply]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, by
            have : π.symm (col v) = ⟨2 * b + 1, hb⟩ := Fin.ext h1
            dsimp only [c₂]; rw [← this, Equiv.apply_symm_apply]⟩)
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
    · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = b) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hdiv; have := (π.symm (col v)).isLt; omega
      rw [hemp]; intro U hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  suffices ∀ b, D.IsKernelPerfect (tbEvenUnion D T (r := 3) col π b) from this 3
  intro b
  induction b with
  | zero =>
    intro U hU; simp only [tbEvenUnion] at hU; rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  | succ b ih =>
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih
      (fun U hU => hblock_kp b U (hU.trans (Finset.filter_subset _ _)))
      (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)

/-- **16:13 Saddle-Point 6-Color KP Cover Law:**
Given any proper 6-coloring of `D[T]` with `Δ⁻(D[T]) ≤ 3`, the 16:13 mixture
`(13 * tbEven + 16 * paletteThreshold) / 20880` over `Equiv.Perm (Fin 6)` achieves
degree-sensitive survival `(1, 277/435, 131/290, 39/145)` for `d = 0, 1, 2, 3`. -/
theorem hasKPCoverProbFn_saddle_16_13 (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProbFn D T (fun v => kappaSaddleDeg (D.inDegOn T v)) := by
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let P (π : Equiv.Perm (Fin 6)) : Finset V := tbEvenSet D T (r := 3) col π
  let L (π : Equiv.Perm (Fin 6)) : Finset V := paletteThresholdSet D T col π
  have hP_mem : ∀ π, P π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (tbEvenSet_six_subset_local D T col π),
      isKernelPerfect_tbEvenSet_six_local D T hproper π⟩
  have hL_mem : ∀ π, L π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (paletteThresholdSet_subset D T col π),
      isKernelPerfect_paletteThresholdSet D T hproper π⟩
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 6))).card = 720 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  let μ : Finset V → ℝ := fun K =>
    ((13 * (Finset.univ.filter (fun π => P π = K)).card +
      16 * (Finset.univ.filter (fun π => L π = K)).card : ℕ) : ℝ) / 20880
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have h1 : Finset.univ.filter (fun π => P π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hP_mem π)
      have h2 : Finset.univ.filter (fun π => L π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hL_mem π)
      simp [μ, h1, h2]
    · have hsum_P : ∑ K ∈ KP, (Finset.univ.filter (fun π => P π = K)).card = 720 := by
        rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hbi : KP.biUnion (fun K => Finset.univ.filter (fun π => P π = K)) = Finset.univ := by
          ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨P π, hP_mem π, rfl⟩
        rw [hbi, hcard_perm]
      have hsum_L : ∑ K ∈ KP, (Finset.univ.filter (fun π => L π = K)).card = 720 := by
        rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hbi : KP.biUnion (fun K => Finset.univ.filter (fun π => L π = K)) = Finset.univ := by
          ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨L π, hL_mem π, rfl⟩
        rw [hbi, hcard_perm]
      have hnat : ∑ K ∈ KP, (13 * (Finset.univ.filter (fun π => P π = K)).card +
          16 * (Finset.univ.filter (fun π => L π = K)).card) = 20880 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_P, hsum_L]; norm_num
      dsimp only [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hnat]; norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  let Np := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ P π)).card
  let Nl := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ L π)).card
  have hcov_eq : ∑ K ∈ KP, (if v ∈ K then μ K else 0) = ((13 * Np + 16 * Nl : ℕ) : ℝ) / 20880 := by
    have hP_ev : ∑ K ∈ KP.filter (fun K => v ∈ K), (Finset.univ.filter (fun π => P π = K)).card = Np := by
      rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨K, ⟨_, hvK⟩, hPK⟩ => hPK ▸ hvK, fun hvP => ⟨P π, ⟨hP_mem π, hvP⟩, rfl⟩⟩
    have hL_ev : ∑ K ∈ KP.filter (fun K => v ∈ K), (Finset.univ.filter (fun π => L π = K)).card = Nl := by
      rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨K, ⟨_, hvK⟩, hLK⟩ => hLK ▸ hvK, fun hvL => ⟨L π, ⟨hL_mem π, hvL⟩, rfl⟩⟩
    rw [← Finset.sum_filter]
    dsimp only [μ]
    rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hP_ev, hL_ev]
  rw [hcov_eq]
  let Sv := paletteOf D T col v
  let s := Sv.card
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  let Kpreds : Finset V := (D.inNbrsOn T v).filter (fun u => (paletteOf D T col u \ Sv).Nonempty)
  obtain ⟨hNp1, hNp2, hNp3, hNp4⟩ := tbEvenSet_six_count_with_rescue D T hproper hvT
  -- Helper A: `IsFirstIn π Sv (col v)` always places `v ∈ L π`.
  have hFirst_sub_L : (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))).card ≤ Nl := by
    apply Finset.card_le_card
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, ?_, ?_⟩⟩
    · by_cases hs2 : 2 ≤ s
      · obtain ⟨_, hmv_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
        have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
          Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
        have hm_eq : ((paletteOf D T col v).image (rank6 π)).min' hne_v = rank6 π (col v) := by
          apply le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv))
          rcases Finset.mem_image.mp (Finset.min'_mem _ hne_v) with ⟨c, hc, hrc⟩
          by_cases hcv : c = col v
          · rw [← hrc, hcv]
          · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
        omega
      · have h6 : paletteThreshold D T col π v = 6 := (paletteThreshold_eq_six_iff D T col π v).mpr (by change s ≤ 1; omega)
        rw [h6]; exact le_of_lt (rank6_lt_six π (col v))
    · intro u huT huv hcu hlt
      have hcu_Sv : col u ∈ Sv := pred_col_mem_paletteOf D T col huT huv
      have hcu_ne : col u ≠ col v := hproper u huT v hvT huv
      have hs2 : 2 ≤ s := by
        have hsub : ({col u, col v} : Finset (Fin 6)) ⊆ Sv := fun c hc => by
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hcu_Sv
          · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv
        exact (Finset.card_pair hcu_ne).symm ▸ Finset.card_le_card hsub
      obtain ⟨_, _, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
        Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      have hm_le : ((paletteOf D T col v).image (rank6 π)).min' hne_v ≤ rank6 π (col v) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
      have hlt_vu := hmin (col u) hcu_Sv hcu_ne
      have hcu_ne_m : rank6 π (col u) ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by omega
      have htv_le_cu := hge_v (rank6 π (col u)) (Finset.mem_image_of_mem _ hcu_Sv) hcu_ne_m
      omega
  have hFirst_count : s * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))).card = 720 :=
    card_isFirstIn Sv hcv_Sv
  -- Helper B: exact candidate count (`1440 / s` for `s ≥ 2`) minus union of predecessor losses.
  have hCand_count : ∀ (hs2 : 2 ≤ s),
      s * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
        rank6 π (col v) ≤ paletteThreshold D T col π v)).card = 1440 := by
    intro hs2
    let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      rank6 π (col v) ≤ paletteThreshold D T col π v)
    let F1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))
    let F2 (c : Fin 6) := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Sv c (col v))
    have hCand_eq : Cand = F1 ∪ (Sv.erase (col v)).biUnion F2 := by
      ext π
      simp only [Cand, F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_univ, true_and]
      obtain ⟨htv_mem, hmv_lt, hlt_iff, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      constructor
      · intro hle
        by_cases hlt : rank6 π (col v) < paletteThreshold D T col π v
        · left
          have hm_eq := (hlt_iff _ (Finset.mem_image_of_mem _ hcv_Sv)).mp hlt
          refine ⟨hcv_Sv, fun x hx hxv => ?_⟩
          have hrx_ne : rank6 π x ≠ (Sv.image (rank6 π)).min' _ := fun h =>
            hxv (rank6_inj π (h.trans hm_eq.symm))
          have := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne
          omega
        · right
          have htv_eq : rank6 π (col v) = paletteThreshold D T col π v := by omega
          have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hcSv, hcm⟩
          have hcv_ne : c ≠ col v := fun h => by rw [h] at hcm; omega
          refine ⟨c, ⟨hcv_ne, hcSv⟩, hcSv, hcv_Sv, hcv_ne, by omega, fun x hx hxc hxv => ?_⟩
          have hrx_ne : rank6 π x ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := fun h =>
            hxc (rank6_inj π (h.trans hcm.symm))
          have hge := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne
          have hne : rank6 π x ≠ rank6 π (col v) := fun h => hxv (rank6_inj π h)
          omega
      · rintro (⟨_, hmin⟩ | ⟨c, ⟨hcv_ne, hcSv⟩, _, _, _, hlt_cv, hmin2⟩)
        · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          have hm_le : ((paletteOf D T col v).image (rank6 π)).min' hne_v ≤ rank6 π (col v) :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
          have hmin_ge : rank6 π (col v) ≤ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
            rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hc, hrc⟩
            by_cases hcv : c = col v
            · rw [← hrc, hcv]
            · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
          omega
        · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          have hcm : rank6 π c = ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
            apply le_antisymm
            · rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨x, hx, hrx⟩
              by_cases hxc : x = c
              · rw [← hrx, hxc]
              · by_cases hxv : x = col v
                · rw [← hrx, hxv]; exact le_of_lt hlt_cv
                · rw [← hrx]; exact le_of_lt (lt_trans hlt_cv (hmin2 x hx hxc hxv))
            · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcSv)
          have hne_m : rank6 π (col v) ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by omega
          rcases Finset.mem_image.mp htv_mem with ⟨x, hxSv, hrx⟩
          have hxc : x ≠ c := fun h => by rw [h] at hrx; omega
          by_cases hxv : x = col v
          · rw [← hrx, hxv]
          · have hlt := hmin2 x hxSv hxc hxv
            have hle := hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) hne_m
            omega
    have hF1_disj : Disjoint F1 ((Sv.erase (col v)).biUnion F2) :=
      Finset.disjoint_left.mpr fun π h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨c, hc, hπc⟩
        have hlt1 := (Finset.mem_filter.mp h1).2.2 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
        have hlt2 := (Finset.mem_filter.mp hπc).2.2.2.2.1
        omega
    have hF2_disj : Set.PairwiseDisjoint (↑(Sv.erase (col v)) : Set (Fin 6)) F2 := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2 with ⟨hc₁, _, hne1, hlt1, hmin1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hc₂, _, hne2, hlt2, hmin2⟩
      have h1' := hmin1 c₂ hc₂ hne.symm hne2
      have h2' := hmin2 c₁ hc₁ hne hne1
      omega
    have hsum_F2 : s * (s - 1) * ((Sv.erase (col v)).biUnion F2).card = (s - 1) * 720 := by
      rw [Finset.card_biUnion hF2_disj, Finset.mul_sum]
      have heq : ∀ c ∈ Sv.erase (col v), s * (s - 1) * (F2 c).card = 720 := fun c hc =>
        card_isFirstTwoIn Sv (Finset.mem_erase.mp hc).2 hcv_Sv (Finset.mem_erase.mp hc).1
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hcv_Sv, smul_eq_mul]
    have hF2_eq : s * ((Sv.erase (col v)).biUnion F2).card = 720 := by
      have hs1 : 0 < s - 1 := by omega
      have hmul : (s - 1) * (s * ((Sv.erase (col v)).biUnion F2).card) = (s - 1) * 720 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hs1 hmul
    change s * Cand.card = 1440
    rw [hCand_eq, Finset.card_union_of_disjoint hF1_disj, mul_add, hFirst_count, hF2_eq]
  have hNl_sub_union : ∀ (Cand : Finset (Equiv.Perm (Fin 6))),
      Cand = Finset.univ.filter (fun π => rank6 π (col v) ≤ paletteThreshold D T col π v) →
      Cand.card ≤ Nl + ∑ u ∈ D.inNbrsOn T v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)).card := by
    intro Cand hCand
    have hsub : Cand ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) ∪
        (D.inNbrsOn T v).biUnion (fun u => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)) := by
      intro π hπ
      rw [hCand] at hπ
      have hcv := (Finset.mem_filter.mp hπ).2
      by_cases hwin : ∀ u ∈ T, D.adj u v →
          rank6 π (col u) ≤ paletteThreshold D T col π u →
          ¬ paletteThreshold D T col π u < paletteThreshold D T col π v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_paletteThresholdSet.mpr ⟨hvT, hcv, hwin⟩⟩)
      · push Not at hwin
        rcases hwin with ⟨u, huT, huv, hcu, hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcu, hlt⟩⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hdv : D.inDegOn T v ≤ 3 := hΔ v hvT
  have hs_le : s ≤ D.inDegOn T v + 1 := paletteOf_card_le D T col v
  have hs_ge1 : 1 ≤ s := Finset.card_pos.mpr ⟨col v, hcv_Sv⟩
  have hs_ge2_of_pos : 1 ≤ D.inDegOn T v → 2 ≤ s := fun hpos => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
    have hsub : ({col u, col v} : Finset (Fin 6)) ⊆ Sv := fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact pred_col_mem_paletteOf D T col huT huv
      · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv
    exact (Finset.card_pair (hproper u huT v hvT huv)).symm ▸ Finset.card_le_card hsub
  have hh_le3 : ∀ u ∈ D.inNbrsOn T v, (paletteOf D T col u \ Sv).card ≤ 3 := fun u hu => by
    have huT : u ∈ T := (D.mem_inNbrsOn.mp hu).1
    have huv : D.adj u v := (D.mem_inNbrsOn.mp hu).2
    have h1 : 1 ≤ (paletteOf D T col u ∩ Sv).card :=
      Finset.card_pos.mpr ⟨col u, Finset.mem_inter.mpr
        ⟨col_mem_paletteOf D T col u, pred_col_mem_paletteOf D T col huT huv⟩⟩
    have h2 : (paletteOf D T col u).card ≤ 4 :=
      (paletteOf_card_le D T col u).trans (Nat.add_le_add_right (hΔ u huT) 1)
    have h3 := Finset.card_sdiff_add_card_inter (paletteOf D T col u) Sv
    omega
  have hh_le2_of_s4 : s = 4 → ∀ u ∈ D.inNbrsOn T v, (paletteOf D T col u \ Sv).card ≤ 2 := fun hs4 u _ => by
    have hle := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl :
      paletteOf D T col u \ Sv ⊆ Finset.univ \ Sv)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 ∨ D.inDegOn T v = 2 ∨ D.inDegOn T v = 3 by omega)
    with hd0 | hd1 | hd2 | hd3
  · -- `d = 0`, `s = 1`, target `20880` (`1`).
    have hs1 : s = 1 := by omega
    have hNp_720 : 720 ≤ Np := hNp1 hs1
    have hNl_720 : 720 ≤ Nl := by rw [hs1] at hFirst_count; omega
    dsimp only; rw [hd0]; simp only [kappaSaddleDeg]
    have hnum : (20880 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 20880 ≤ 13 * Np + 16 * Nl)
    linarith
  · -- `d = 1`, `s = 2`, target `13296` (`277 / 435`).
    have hs2 : s = 2 := by have := hs_ge2_of_pos (by omega); omega
    have hNp_432 : 432 ≤ Np := hNp2 hs2
    have hCand := hCand_count (by omega)
    rw [hs2] at hCand
    have hbound := hNl_sub_union _ rfl
    have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 240 := by
      calc ∑ u ∈ D.inNbrsOn T v, _
          ≤ ∑ _u ∈ D.inNbrsOn T v, 240 := Finset.sum_le_sum fun u hu =>
            (paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2).2.1 hs2 (hh_le3 u hu)
        _ = (D.inDegOn T v) * 240 := by simp [HoleRotation.Digraph.inDegOn]
        _ = 240 := by rw [hd1]
    dsimp only; rw [hd1]; simp only [kappaSaddleDeg]
    have hnum : (13296 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 13296 ≤ 13 * Np + 16 * Nl)
    linarith
  · -- `d = 2`, `s ∈ {2, 3}`, target `9432` (`131 / 290`).
    have hs23 : s = 2 ∨ s = 3 := by have := hs_ge2_of_pos (by omega); omega
    dsimp only; rw [hd2]; simp only [kappaSaddleDeg]
    rcases hs23 with hs2 | hs3
    · have hNp_432 : 432 ≤ Np := hNp2 hs2
      rw [hs2] at hFirst_count
      have hnum : (9432 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9432 ≤ 13 * Np + 16 * Nl)
      linarith
    · have hNp_312 : 312 ≤ Np := hNp3 hs3
      have hCand := hCand_count (by omega)
      rw [hs3] at hCand
      have hbound := hNl_sub_union _ rfl
      have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 144 := by
        calc ∑ u ∈ D.inNbrsOn T v, _
            ≤ ∑ _u ∈ D.inNbrsOn T v, 72 := Finset.sum_le_sum fun u hu =>
              (paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2).2.2.1 hs3 (hh_le3 u hu)
          _ = (D.inDegOn T v) * 72 := by simp [HoleRotation.Digraph.inDegOn]
          _ = 144 := by rw [hd2]
      have hnum : (9432 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9432 ≤ 13 * Np + 16 * Nl)
      linarith
  · -- `d = 3`, `s ∈ {2, 3, 4}`, target `5616` (`39 / 145`).
    have hs234 : s = 2 ∨ s = 3 ∨ s = 4 := by have := hs_ge2_of_pos (by omega); omega
    dsimp only; rw [hd3]; simp only [kappaSaddleDeg]
    rcases hs234 with hs2 | hs3 | hs4
    · have hNp_432 : 432 ≤ Np := hNp2 hs2
      have hnum : (5616 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 5616 ≤ 13 * Np + 16 * Nl)
      linarith
    · have hNp_312 : 312 ≤ Np := hNp3 hs3
      rw [hs3] at hFirst_count
      have hnum : (5616 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 5616 ≤ 13 * Np + 16 * Nl)
      linarith
    · have hNp_resc : 264 + 8 * Kpreds.card.choose 2 ≤ Np := hNp4 hs4 hd3
      have hCand := hCand_count (by omega)
      rw [hs4] at hCand
      have hbound := hNl_sub_union _ rfl
      have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 32 * Kpreds.card := by
        calc ∑ u ∈ D.inNbrsOn T v, _
            ≤ ∑ u ∈ D.inNbrsOn T v, (if u ∈ Kpreds then 32 else 0) := Finset.sum_le_sum fun u hu => by
              have hlb := paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2
              by_cases huK : u ∈ Kpreds
              · simp only [huK, ↓reduceIte]; exact hlb.2.2.2 hs4 (hh_le2_of_s4 hs4 u hu)
              · simp only [huK, ↓reduceIte]
                have h0 : (paletteOf D T col u \ Sv).card = 0 := by
                  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
                  intro hne; exact huK (Finset.mem_filter.mpr ⟨hu, hne⟩)
                exact le_of_eq (hlb.1 h0)
          _ = 32 * Kpreds.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            have hfilt : (D.inNbrsOn T v).filter (fun u => u ∈ Kpreds) = Kpreds := by
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun h => (Finset.mem_filter.mp h).1
            rw [hfilt]
      have hk_le3 : Kpreds.card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by change D.inDegOn T v ≤ 3; omega)
      have h5616 : 5616 ≤ 13 * Np + 16 * Nl := by
        rcases (show Kpreds.card = 0 ∨ Kpreds.card = 1 ∨ Kpreds.card = 2 ∨ Kpreds.card = 3 by omega)
          with hk | hk | hk | hk
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
      have hnum : (5616 : ℝ) ≤ ((13 * Np + 16 * Nl : ℕ) : ℝ) := by exact_mod_cast h5616
      linarith

/-- **Unconditional `Δ⁻(D[T]) ≤ 3` Saddle-Point KP Cover `(1, 277/435, 131/290, 39/145)`:**
Every finite induced subdigraph `D[T]` (arbitrary digons, sinks allowed) with `Δ⁻(D[T]) ≤ 3`
has a KP probability law simultaneously covering every `v ∈ T` with probability at least
`kappaSaddleDeg (D.inDegOn T v)`. -/
theorem inDegOn_le_three_kp_cover_saddle_16_13 (D : HoleRotation.Digraph V)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProbFn D T (fun v => kappaSaddleDeg (D.inDegOn T v)) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hTne : T.Nonempty
    · by_cases hstrong : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (D.stepIn T) u v
      · by_cases hcore : ∃ W : Finset V, W ⊆ T ∧ W.Nonempty ∧ ∀ w ∈ W, 6 ≤ D.totDegOn W w
        · rcases hcore with ⟨W, hWT, hWne, hW6⟩
          have hW_in_le : ∀ w ∈ W, D.inDegOn W w ≤ 3 := fun w hw =>
            (D.inDegOn_mono hWT w).trans (hΔ w (hWT hw))
          have hW_tot_le : ∀ w ∈ W, D.totDegOn W w ≤ D.outDegOn W w + D.inDegOn W w := fun w _ => by
            unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [D.undirNbrsOn_eq_union W w]; exact Finset.card_union_le _ _
          have hsum_eq : ∑ w ∈ W, D.totDegOn W w = 6 * W.card ∧
              ∑ w ∈ W, D.inDegOn W w = 3 * W.card := by
            have h1 : 6 * W.card ≤ ∑ w ∈ W, D.totDegOn W w := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW6
            have h2 : ∑ w ∈ W, D.totDegOn W w ≤ ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) :=
              Finset.sum_le_sum hW_tot_le
            have h3 : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 2 * ∑ w ∈ W, D.inDegOn W w := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W]; ring
            have h4 : ∑ w ∈ W, D.inDegOn W w ≤ 3 * W.card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW_in_le
            omega
          have hW_in3 : ∀ w ∈ W, D.inDegOn W w = 3 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW_in_le u hu) ⟨w, hw, by have := hW_in_le w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_tot6 : ∀ w ∈ W, D.totDegOn W w = 6 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW6 u hu) ⟨w, hw, by have := hW6 w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_no_in_ext : ∀ u ∈ T, ∀ w ∈ W, D.adj u w → u ∈ W := by
            intro u huT w hwW huw
            have hsub : D.inNbrsOn W w ⊆ D.inNbrsOn T w := Finset.filter_subset_filter _ hWT
            have hcard : (D.inNbrsOn T w).card ≤ (D.inNbrsOn W w).card := by
              change D.inDegOn T w ≤ D.inDegOn W w; rw [hW_in3 w hwW]; exact hΔ w (hWT hwW)
            exact (D.mem_inNbrsOn.mp ((Finset.eq_of_subset_of_card_le hsub hcard).symm ▸
              D.mem_inNbrsOn.mpr ⟨huT, huw⟩)).1
          have hWT_eq : W = T := by
            refine Finset.Subset.antisymm hWT fun u huT => ?_
            obtain ⟨w₀, hw₀⟩ := hWne
            have hreach := hstrong u huT w₀ (hWT hw₀)
            induction hreach using Relation.ReflTransGen.head_induction_on with
            | refl => exact hw₀
            | @head a b hab _ ih => exact hW_no_in_ext a hab.1 b (ih hab.2.1) hab.2.2
          subst hWT_eq
          have hT_out_in : ∀ w ∈ W, D.outDegOn W w + D.inDegOn W w = 6 := by
            have hsum_oi : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 6 * W.card := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W, hsum_eq.2]; ring
            intro w hw
            have hge : 6 ≤ D.outDegOn W w + D.inDegOn W w := by
              have := hW_tot_le w hw; have := hW_tot6 w hw; omega
            by_contra hne
            have hlt : ∑ _u ∈ W, 6 < ∑ u ∈ W, (D.outDegOn W u + D.inDegOn W u) :=
              Finset.sum_lt_sum (fun u hu => by have := hW_tot_le u hu; have := hW_tot6 u hu; omega)
                ⟨w, hw, by omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hT_reg : ∀ w ∈ W, D.inDegOn W w = 3 ∧ D.outDegOn W w = 3 ∧ D.totDegOn W w = 6 :=
            fun w hw => by
              have := hW_in3 w hw; have := hT_out_in w hw; have := hW_tot6 w hw
              exact ⟨by omega, by omega, by omega⟩
          have hT_ori : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → ¬ D.adj v u := by
            intro u hu v hv huv hvu
            have hcard_u : (D.outNbrsOn W u ∪ D.inNbrsOn W u).card = 6 := by
              rw [← D.undirNbrsOn_eq_union W u]; exact hW_tot6 u hu
            have hcard_inter : 1 ≤ (D.outNbrsOn W u ∩ D.inNbrsOn W u).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨D.mem_outNbrsOn.mpr ⟨hv, huv⟩, D.mem_inNbrsOn.mpr ⟨hv, hvu⟩⟩⟩
            have hiu := Finset.card_union_add_card_inter (D.outNbrsOn W u) (D.inNbrsOn W u)
            have := hT_out_in u hu
            unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this
            omega
          have hW_ge : 7 ≤ W.card := by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hsub : D.undirNbrsOn W w₀ ⊆ W.erase w₀ := fun u hu =>
              Finset.mem_erase.mpr ⟨by rintro rfl; rcases (D.mem_undirNbrsOn.mp hu).2 with h | h <;> exact D.loopless u h,
                (D.mem_undirNbrsOn.mp hu).1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hw₀] at hle
            have h6 := hW_tot6 w₀ hw₀; unfold HoleRotation.Digraph.totDegOn at h6; omega
          by_cases hcard_eq : W.card = 7
          · have ht := regular_odd_tournament_kp_cover D (r := 3) (by omega) W hcard_eq hT_ori hT_reg
            exact hasKPCoverProbFn_mono ht fun w hw => by
              rw [hW_in3 w hw]; unfold kappaSaddleDeg; norm_num
          · have hconn_u : ∀ u ∈ W, ∀ v ∈ W, D.undirReach W u v := fun u hu v hv =>
              Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) u v (hstrong u hu v hv)
            obtain ⟨col, hcol⟩ := IndegreeFive.brooks_regular_coloring D (Δ := 6) (by omega)
              W hconn_u hW_tot6 (by omega)
            exact hasKPCoverProbFn_saddle_16_13 D W hΔ hcol
        · push Not at hcore
          obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen D (k := 6) (by omega) T hcore
          exact hasKPCoverProbFn_saddle_16_13 D T hΔ hcol
      · push Not at hstrong
        rcases hstrong with ⟨u₀, hu₀T, v₀, hv₀T, hno_uv⟩
        let C : Finset V := T.filter (fun w => Relation.ReflTransGen (D.stepIn T) u₀ w)
        have hCT : C ⊆ T := Finset.filter_subset _ T
        have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀T, Relation.ReflTransGen.refl⟩
        have hv₀NotC : v₀ ∉ C := fun h => hno_uv (Finset.mem_filter.mp h).2
        have hC_lt : C.card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCT, fun h => hv₀NotC (h.symm ▸ hv₀T)⟩)
        have hR_lt : (T \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hCT, hn]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀C⟩
          have hle : C.card ≤ T.card := Finset.card_le_card hCT
          omega
        have hno_CR : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v := fun u hu v hv huv =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 ⟨hCT hu, (Finset.mem_sdiff.mp hv).1, huv⟩⟩)
        have hC_prob := ih C.card hC_lt C (fun v hv => (D.inDegOn_mono hCT v).trans (hΔ v (hCT hv))) rfl
        have hR_prob := ih (T \ C).card hR_lt (T \ C)
          (fun v hv => (D.inDegOn_mono Finset.sdiff_subset v).trans (hΔ v (Finset.sdiff_subset hv))) rfl
        exact hasKPCoverProbFn_of_outClosed D hCT hno_CR hC_prob hR_prob
          (fun v _ => kappaSaddleDeg_anti (D.inDegOn_mono hCT v))
          (fun v _ => kappaSaddleDeg_anti (D.inDegOn_mono Finset.sdiff_subset v))
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne; subst hTne
      let μ0 : Finset V → ℝ := fun K => if K = ∅ then 1 else 0
      have hEq : (∅ : Finset V).powerset.filter D.IsKernelPerfect = {∅} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        refine ⟨fun h => h.1, fun h => ⟨h, fun U hU => ?_⟩⟩
        rw [h] at hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h' => False.elim (Finset.notMem_empty _ h'), Finset.empty_subset _⟩
      refine ⟨μ0, ⟨fun K _ => by dsimp only [μ0]; split_ifs <;> norm_num,
        fun K hK => by
          have hne : K ≠ ∅ := fun h => hK (by rw [hEq, h]; exact Finset.mem_singleton_self _)
          simp [μ0, hne],
        by rw [hEq]; simp [μ0]⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

end SaddlePointKP

/-! ## Section 2: Unified Global-Reselection Weighted-DAG Engine (Theorems 3.1 & 3.2) -/

section GlobalReselectionWeightedDAG

variable {V : Type*} [Fintype V]

private lemma perm_exists_period_u6 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq

private lemma perm_iter_symm_u6 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period_u6 σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := fun q => by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_left (k + 1) hp)
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by apply σ.injective.iterate m; rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

omit [Fintype V] in
private lemma isAcyclic_union_of_no_back_arcs_u6 (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := fun t => by
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hi₀] using hfi₀B
      | succ t ih =>
        have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        have hs := hstep ((i₀ + t) % k) hlt
        have hnext_mem : f ((i₀ + (t + 1)) % k) ∈ A ∪ B ∧
            H.adj (f ((i₀ + t) % k)) (f ((i₀ + (t + 1)) % k)) := by
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
        rcases Finset.mem_union.mp hnext_mem.1 with hA' | hB'
        · exact False.elim (hno _ ih _ hA' hnext_mem.2)
        · exact hB'
    have hallB : ∀ i < k, f i ∈ B := fun i hi => by
      let t := (i + k - i₀) % k
      have hmod : (i₀ + t) % k = i := by
        have h1 : (i₀ + (i + k - i₀) % k) % k = (i₀ + (i + k - i₀)) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i₀ + (i + k - i₀) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [← hmod]; exact hstay t
    apply hB v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallB i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallB (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallB 0 hk
  · push Not at hhasB
    have hallA : ∀ i < k, f i ∈ A := fun i hi =>
      (Finset.mem_union.mp (hstep i hi).1).resolve_right (hhasB i hi)
    apply hA v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallA i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallA (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallA 0 hk

/-- Full outside-`Q` indegree bound for heavy vertices:
for every `v ∈ d.H`, `D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ D.inDeg v`. -/
private lemma inDegOn_outside_Q_bound {D : HoleRotation.Digraph V} (d : MinQKDecomp D) :
    ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ D.inDeg v := by
  intro v hvH
  obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
  let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
  have hsub : D.inNbrsOn (Finset.univ \ d.Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
    rcases Finset.mem_union.mp hu with huN | huQ
    · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huN).2⟩
    · rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
      · have hxX : u ∈ d.X := (Finset.mem_filter.mp huX).1
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u hxX⟩
  have hdisj : Disjoint (D.inNbrsOn (Finset.univ \ d.Q) v) (insert p Xv) :=
    Finset.disjoint_left.mpr fun u huN huQ => by
      have huNotQ : u ∉ d.Q := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp huN).1).2
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (d.hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
  have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
  change (D.inNbrsOn (Finset.univ \ d.Q) v).card + Xv.card + 1 ≤ (D.inNbrs v).card
  omega

/-- **Automatic Isolation & Pre-Target Peeling of Top-Weight Asymmetric Cycles (`w = d_max - 2`):**
Inside `W_top = {v ∈ d.H : d.w v = d_max - 2}`, every vertex has `D.inDegOn (V \ Q) v ≤ 1`.
Hence the directed cycles of `D.asym[W_top]` are pairwise disjoint, have length `≥ 3`, receive ZERO
entering arcs from `(V \ Q) \ O` in the FULL digraph `D` (not just `D.asym`), and deleting one
representative per cycle yields an asymmetric DAG pre-target `T_orbits` certifying both global and
local `R₀` coverage payoffs on every cycle `O`. -/
private lemma extract_top_weight_orbits {D : HoleRotation.Digraph V} (d : MinQKDecomp D)
    {d_max : ℕ} (hd : 4 ≤ d_max) (hΔ : ∀ v : V, D.inDeg v ≤ d_max) :
    let w_top := d_max - 2
    ∃ (orbits : Finset (Finset V)) (T_orbits : Finset V),
      let Cyc := orbits.biUnion id
      (∀ O ∈ orbits, O ⊆ d.H ∧ 3 ≤ O.card ∧ (∀ v ∈ O, d.w v = w_top)) ∧
      Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
      T_orbits ⊆ Cyc ∧
      D.asym.IsAcyclic T_orbits ∧
      (∀ O ∈ orbits, ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ O, D.adj u v → u ∈ O) ∧
      (∀ v ∈ d.H \ Cyc, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ d_max) ∧
      (∀ O ∈ orbits, ∀ S : Finset V, D.IsIndep S → T_orbits ⊆ D.closedIn S →
        (w_top - 1) * O.card - (w_top - 2) ≤
          (∑ v ∈ O ∩ D.closedIn S, (d.w v - 1)) + (O ∩ D.inNbrsSet S).card) ∧
      (∀ O ∈ orbits, ∀ R₀ : Finset V, R₀ ⊆ d.F → D.IsIndep R₀ → T_orbits ⊆ D.closedInOn d.F R₀ →
        (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) ∧
        (O ⊆ D.closedInOn d.F R₀ ∨
          (1 ≤ (O ∩ D.inNbrsOnSet d.F R₀).card ∧
            ((O ∩ D.inNbrsOnSet d.F R₀).card = 1 →
              1 ≤ (O ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card)))) := by
  intro w_top
  have hH_outQ : ∀ v ∈ d.H, D.inDegOn (Finset.univ \ d.Q) v + d.w v + 1 ≤ d_max := fun v hv =>
    (inDegOn_outside_Q_bound d v hv).trans (hΔ v)
  let W_top : Finset V := d.H.filter (fun v => d.w v = w_top)
  have hWtop_sub_H : W_top ⊆ d.H := Finset.filter_subset _ d.H
  have hWtop_in1 : ∀ v ∈ W_top, D.inDegOn (Finset.univ \ d.Q) v ≤ 1 := fun v hv => by
    have h1 := hH_outQ v (hWtop_sub_H hv)
    have h2 : d.w v = w_top := (Finset.mem_filter.mp hv).2
    omega
  have hH_sub_NQ : d.H ⊆ Finset.univ \ d.Q := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp d.disjoint_F_Q (d.H_subset_F hv)⟩
  let H := D.asym
  let Cyc : Finset V := W_top.filter (fun v => Relation.TransGen (H.stepIn W_top) v v)
  have hCyc_sub_Wtop : Cyc ⊆ W_top := Finset.filter_subset _ W_top
  have hCyc_sub_H : Cyc ⊆ d.H := hCyc_sub_Wtop.trans hWtop_sub_H
  have hCyc_uniq_full : ∀ v ∈ Cyc, ∃! u : V, u ∈ Finset.univ \ d.Q ∧ D.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvW, hcyc⟩
    have hex_u : ∃ u ∈ W_top, H.adj u v := by
      cases hcyc with
      | single h => exact ⟨v, hvW, h.2.2⟩
      | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huW, huv⟩
    refine ⟨u, ⟨hH_sub_NQ (hWtop_sub_H huW), huv.1⟩, fun u' ⟨hu'NQ, hu'v⟩ => ?_⟩
    by_contra hne
    have hsub : ({u', u} : Finset V) ⊆ D.inNbrsOn (Finset.univ \ d.Q) v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact D.mem_inNbrsOn.mpr ⟨hu'NQ, hu'v⟩
      · rw [Finset.mem_singleton.mp hz1]; exact D.mem_inNbrsOn.mpr ⟨hH_sub_NQ (hWtop_sub_H huW), huv.1⟩
    have h2 : 2 ≤ D.inDegOn (Finset.univ \ d.Q) v :=
      (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have := hWtop_in1 v hvW; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Finset.univ \ d.Q, D.adj u v → u ∈ Cyc ∧ H.adj u v := by
    intro v hv u huNQ huv
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_uniq_full v hv).choose_spec
    have hex_in : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in with ⟨w', hwCyc, hwv⟩
    have hu_eq : u = w' := (huniq.2 u ⟨huNQ, huv⟩).trans (huniq.2 w' ⟨hH_sub_NQ (hCyc_sub_H hwCyc), hwv.1⟩).symm
    exact hu_eq ▸ ⟨hwCyc, hwv⟩
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_uniq_full v.1 v.2).choose,
      (hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_uniq_full v.1 v.2).choose_spec.1.1
        (hCyc_uniq_full v.1 v.2).choose_spec.1.2).1⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_uniq_full v.1 v.2).choose_spec.1.1
      (hCyc_uniq_full v.1 v.2).choose_spec.1.2).2
  have hpred_surj : Function.Surjective predCyc := fun u => by
    have hcyc := (Finset.mem_filter.mp u.2).2
    have hex_out : ∃ v ∈ Cyc, H.adj u.1 v := by
      obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
      have h1 : H.stepIn W_top u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
      have hf1_cyc : Relation.TransGen (H.stepIn W_top) (f 1) (f 1) := by
        by_cases hk1 : k = 1
        · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
        · have hback : Relation.TransGen (H.stepIn W_top) (f 1) u.1 := by
            rw [HoleRotation.Digraph.transGen_iff_exists_walk]
            refine ⟨k - 1, fun i => f (i + 1), by omega, rfl, ?_, fun i hi => hfstep (i + 1) (by omega)⟩
            dsimp only; rw [show k - 1 + 1 = k by omega, hfk]
          exact Relation.TransGen.tail hback h1
      exact ⟨f 1, Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩, h1.2.2⟩
    rcases hex_out with ⟨v, hvCyc, huv⟩
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_uniq_full v hvCyc).choose_spec.2 u.1 ⟨hH_sub_NQ (hCyc_sub_H u.2), huv.1⟩).symm)⟩
  let predEquiv : Equiv.Perm {v // v ∈ Cyc} :=
    Equiv.ofBijective predCyc ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succCyc : Equiv.Perm {v // v ∈ Cyc} := predEquiv.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succCyc u).1 := fun u => by
    have h := hpred_adj (succCyc u)
    have hinv : predCyc (succCyc u) = u := predEquiv.apply_symm_apply u
    rwa [hinv] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V :=
    Cyc.filter (fun w' => ∃ hw : w' ∈ Cyc, ∃ k : ℕ, (succCyc^[k]) v = ⟨w', hw⟩)
  have horb_self : ∀ v : {v // v ∈ Cyc}, v.1 ∈ orb v := fun v => Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (succCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    exact Finset.mem_filter.mpr ⟨(succCyc u).2, (succCyc u).2, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have horb_closed_pred : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (predCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    obtain ⟨m, _, hsym⟩ := perm_iter_symm_u6 succCyc v k
    have hp : predCyc u = succCyc.symm u := rfl
    rw [hp]
    obtain ⟨p, hp_pos, hper⟩ := perm_exists_period_u6 succCyc v
    have hmul : ∀ q : ℕ, (succCyc^[q * p]) v = v := fun q => by
      induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    have hcomp : ∀ n : ℕ, succCyc.symm ((succCyc^[n + 1]) v) = (succCyc^[n]) v := fun n => by
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    refine Finset.mem_filter.mpr ⟨(succCyc.symm u).2, (succCyc.symm u).2, k + p - 1, ?_⟩
    have h1 : (succCyc^[k + p]) v = u := by
      rw [Function.iterate_add_apply, hper, hk]
    have h2 := hcomp (k + p - 1)
    rw [show k + p - 1 + 1 = k + p by omega, h1] at h2
    exact h2.symm
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := fun v₁ v₂ => by
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm_u6 succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm_u6 succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := fun O₁ hO₁ O₂ hO₂ hne => by
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv, fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => D.asym_isOriented v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have horbits_isol : ∀ O ∈ orbits, ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ O, D.adj u v → u ∈ O := by
    intro O hO u huNQ v hvO huv
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    have hvCyc : v ∈ Cyc := horb_sub_Cyc v₀ hvO
    have hu_eq : u = (predCyc ⟨v, hvCyc⟩).1 :=
      (hCyc_uniq_full v hvCyc).choose_spec.2 u ⟨huNQ, huv⟩
    rw [hu_eq]
    exact horb_closed_pred v₀ ⟨v, hvCyc⟩ hvO
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  let T_orbits : Finset V := Cyc \ Reps
  have hTorb_acyc : H.IsAcyclic T_orbits := by
    intro v hv
    obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
    have hf0C : f 0 ∈ Cyc := (Finset.mem_sdiff.mp (hfstep 0 hk).1).1
    have hstep_succ : ∀ i < k, ∃ (h1 : f i ∈ Cyc) (h2 : f (i + 1) ∈ Cyc),
        succCyc ⟨f i, h1⟩ = ⟨f (i + 1), h2⟩ := fun i hi => by
      have hs := hfstep i hi
      have h1 : f i ∈ Cyc := (Finset.mem_sdiff.mp hs.1).1
      have h2 : f (i + 1) ∈ Cyc := (Finset.mem_sdiff.mp hs.2.1).1
      have hpred : predCyc ⟨f (i + 1), h2⟩ = ⟨f i, h1⟩ :=
        Subtype.ext ((hCyc_uniq_full (f (i + 1)) h2).choose_spec.2 (f i) ⟨hH_sub_NQ (hCyc_sub_H h1), hs.2.2.1⟩).symm
      exact ⟨h1, h2, by rw [← hpred]; exact predEquiv.symm_apply_apply _⟩
    have hiter : ∀ t ≤ k, ∃ ht : f t ∈ Cyc, (succCyc^[t]) ⟨f 0, hf0C⟩ = ⟨f t, ht⟩ := fun t => by
      induction t with
      | zero => intro _; exact ⟨hf0C, rfl⟩
      | succ t ih =>
        intro htk
        obtain ⟨htC, hteq⟩ := ih (by omega)
        obtain ⟨_, ht1C, hstep1⟩ := hstep_succ t (by omega)
        exact ⟨ht1C, by rw [Function.iterate_succ_apply', hteq]; exact hstep1⟩
    have hmem_orb : ∀ m : ℕ, ((succCyc^[m]) ⟨f 0, hf0C⟩).1 ∈ T_orbits := by
      have hmod : ∀ m : ℕ, (succCyc^[m]) ⟨f 0, hf0C⟩ = (succCyc^[m % k]) ⟨f 0, hf0C⟩ := by
        have hper : (succCyc^[k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := by
          obtain ⟨hkC, hkeq⟩ := hiter k le_rfl
          exact hkeq.trans (Subtype.ext (hfk.trans hf0.symm))
        have hmul : ∀ q : ℕ, (succCyc^[q * k]) ⟨f 0, hf0C⟩ = ⟨f 0, hf0C⟩ := fun q => by
          induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
        intro m
        conv_lhs => rw [← Nat.div_add_mod m k, add_comm, mul_comm, Function.iterate_add_apply, hmul]
      intro m
      rw [hmod m]
      have hlt : m % k < k := Nat.mod_lt m hk
      obtain ⟨hC, heq⟩ := hiter (m % k) (le_of_lt hlt)
      rw [heq]; exact (hfstep (m % k) hlt).1
    let O₀ := orb ⟨f 0, hf0C⟩
    have hO₀_mem : O₀ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
    have hr_mem : rep O₀ hO₀_mem ∈ O₀ := hrep_mem O₀ hO₀_mem
    rcases (Finset.mem_filter.mp hr_mem).2 with ⟨hrC, m, hm⟩
    have hrmT : rep O₀ hO₀_mem ∈ T_orbits := by
      have := hmem_orb m; rw [hm] at this; exact this
    exact (Finset.mem_sdiff.mp hrmT).2 (Finset.mem_image.mpr ⟨⟨O₀, hO₀_mem⟩, Finset.mem_attach _ _, rfl⟩)
  have hO_inter_Reps : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  refine ⟨orbits, T_orbits, ?_, horbits_disj, by rw [horbits_biUnion]; exact Finset.sdiff_subset,
    hTorb_acyc, horbits_isol, fun v hv => hH_outQ v (Finset.mem_sdiff.mp hv).1, ?_, ?_⟩
  · intro O hO
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    exact ⟨hO_sub_Cyc.trans hCyc_sub_H, horbits_card3 O hO,
      fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2⟩
  · -- Global `S` guarantee on each `O ∈ orbits`:
    intro O hO S hS_ind hT_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w : ∀ v ∈ O, d.w v = w_top := fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedIn S := fun v hv => by
      have hvO : v ∈ O := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps O hO ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hT_cov (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩)⟩
    have hO_card3 := horbits_card3 O hO
    by_cases hfull : O ⊆ D.closedIn S
    · have hE_eq : ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) = (w_top - 1) * O.card := by
        rw [Finset.inter_eq_left.mpr hfull,
          Finset.sum_congr rfl fun v hv => by rw [hO_w v hv],
          Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    · have hrNotB : rep O hO ∉ D.closedIn S := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      have hEO_ge : (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) := by
        calc (w_top - 1) * (O.card - 1) = (w_top - 1) * (O.erase (rep O hO)).card := by
              rw [Finset.card_erase_of_mem (hrep_mem O hO)]
          _ = ∑ v ∈ O.erase (rep O hO), (d.w v - 1) := by
              rw [Finset.sum_congr rfl fun v hv => by rw [hO_w v (Finset.mem_of_mem_erase hv)],
                Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ O ∩ D.closedIn S, (d.w v - 1) := Finset.sum_le_sum_of_subset hO_er_cov
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succCyc r₀
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₁_cov : s₁.1 ∈ D.closedIn S := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notS : s₁.1 ∉ S := fun hsS => hrNotB (D.mem_closedIn.mpr (Or.inr ⟨s₁.1, hsS, (hsucc_adj r₀).1⟩))
      have hs₁_in : s₁.1 ∈ orb v₀ ∩ D.inNbrsSet S := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.mem_closedIn.mp hs₁_cov).resolve_left hs₁_notS⟩⟩
      have hτ_ge1 : 1 ≤ (orb v₀ ∩ D.inNbrsSet S).card := Finset.card_pos.mpr ⟨s₁.1, hs₁_in⟩
      have hmul : (w_top - 1) * (orb v₀).card = (w_top - 1) * ((orb v₀).card - 1) + (w_top - 1) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ (orb v₀).card)]
      omega
  · -- Local `R₀` guarantee on each `O ∈ orbits`:
    intro O hO R₀ hR₀F hR₀_ind hT_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w : ∀ v ∈ O, d.w v = w_top := fun v hv => (Finset.mem_filter.mp (hCyc_sub_Wtop (hO_sub_Cyc hv))).2
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedInOn d.F R₀ := fun v hv => by
      have hvO : v ∈ O := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps O hO ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hT_cov (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩)⟩
    have hEO_ge : (w_top - 1) * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) := by
      calc (w_top - 1) * (O.card - 1) = (w_top - 1) * (O.erase (rep O hO)).card := by
            rw [Finset.card_erase_of_mem (hrep_mem O hO)]
        _ = ∑ v ∈ O.erase (rep O hO), (d.w v - 1) := by
            rw [Finset.sum_congr rfl fun v hv => by rw [hO_w v (Finset.mem_of_mem_erase hv)],
              Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) := Finset.sum_le_sum_of_subset hO_er_cov
    refine ⟨hEO_ge, ?_⟩
    by_cases hfull : O ⊆ D.closedInOn d.F R₀
    · exact Or.inl hfull
    · right
      have hrNotB : rep O hO ∉ D.closedInOn d.F R₀ := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succCyc r₀; let s₂ := succCyc s₁
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₂O : s₂.1 ∈ orb v₀ := horb_closed_succ v₀ s₁ hs₁O
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₂_ne_s₁ : s₂.1 ≠ s₁.1 := fun h => H.loopless s₁.1 (h ▸ hsucc_adj s₁)
      have hs₂_ne_r₀ : s₂.1 ≠ r₀.1 := fun h => D.asym_isOriented r₀.1 s₁.1 (hsucc_adj r₀) (h ▸ hsucc_adj s₁)
      have hs₁_cov : s₁.1 ∈ D.closedInOn d.F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notR : s₁.1 ∉ R₀ := fun hsR => hrNotB
        (D.mem_closedInOn.mpr ⟨d.H_subset_F (hCyc_sub_H r₀.2), Or.inr ⟨s₁.1, hsR, (hsucc_adj r₀).1⟩⟩)
      have hs₁_I : s₁.1 ∈ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₁_cov).1, (D.mem_closedInOn.mp hs₁_cov).2.resolve_left hs₁_notR⟩⟩
      refine ⟨Finset.card_pos.mpr ⟨s₁.1, hs₁_I⟩, fun hτ1 => ?_⟩
      have hs₂_cov : s₂.1 ∈ D.closedInOn d.F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₂_ne_r₀, hs₂O⟩))).2
      have hs₂_R : s₂.1 ∈ R₀ := by
        by_contra hs₂NotR
        have hs₂_I : s₂.1 ∈ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := Finset.mem_inter.mpr ⟨hs₂O,
          Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₂_cov).1, (D.mem_closedInOn.mp hs₂_cov).2.resolve_left hs₂NotR⟩⟩
        have hsub : ({s₁.1, s₂.1} : Finset V) ⊆ orb v₀ ∩ D.inNbrsOnSet d.F R₀ := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hs₁_I
          · rw [Finset.mem_singleton.mp hz']; exact hs₂_I
        have h2 : 2 ≤ (orb v₀ ∩ D.inNbrsOnSet d.F R₀).card :=
          (Finset.card_pair hs₂_ne_s₁.symm).symm ▸ Finset.card_le_card hsub
        omega
      exact Finset.card_pos.mpr ⟨s₁.1, Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨d.H_subset_F (hCyc_sub_H s₁.2),
          ⟨s₂.1, Finset.mem_inter.mpr ⟨hs₂_R, d.H_subset_T (hCyc_sub_H s₂.2)⟩, (hsucc_adj s₁).1⟩⟩⟩⟩

omit [Fintype V] in
/-- **Weighted Maximum Asymmetric DAG Exchange with Pre-Target `T_pre`:**
Generalization of `AsymFiveAndWeightedDAG.maximum_weight_target_exchange` simultaneously hitting
an isolated asymmetric DAG pre-target `T_pre ⊆ F` (having zero entering arcs from `H₀`) AND a
maximum `a`-weight asymmetric DAG `K ⊆ H₀` by a single maximal independent 2-QK `R₀` of `D[F]`. -/
private theorem maximum_weight_target_exchange_with_pretarget
    (D : HoleRotation.Digraph V) (F H₀ T_pre : Finset V)
    (hHF : H₀ ⊆ F) (hTF : T_pre ⊆ F) (hT_acyc : D.asym.IsAcyclic T_pre)
    (hno_into_T : ∀ u ∈ H₀, ∀ v ∈ T_pre, ¬ D.asym.adj u v)
    (d_cap : ℕ) (w : V → ℕ) (a : V → ℝ)
    (ha_pos : ∀ v ∈ H₀, 0 < a v) (ha_ge1 : ∀ v ∈ H₀, 1 ≤ a v)
    (h2a : ∀ u ∈ H₀, ∀ v ∈ H₀, ∀ z ∈ H₀, a z < a u + a v)
    (hdeg : ∀ v ∈ H₀, D.asym.inDegOn F v + w v + 1 ≤ d_cap) :
    ∃ (K R₀ : Finset V) (b : V → V),
      K ⊆ H₀ ∧ D.asym.IsAcyclic K ∧
      D.IsQuasiKernelOn F 2 R₀ ∧
      T_pre ⊆ D.closedInOn F R₀ ∧
      K ⊆ D.closedInOn F R₀ ∧
      (let M := H₀ \ D.closedInOn F R₀
       let C := K ∩ D.inNbrsOnSet F R₀
       let R_K := K ∩ R₀
       let M_tight := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d_cap)
       (∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v) ∧
       (∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d_cap) ∧
       (∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v)) ∧
       Set.InjOn b M_tight ∧
       ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1)) := by
  let dags : Finset (Finset V) := H₀.powerset.filter D.asym.IsAcyclic
  have hdags_ne : dags.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), D.asym.isAcyclic_empty⟩⟩
  obtain ⟨K, hK_mem, hK_max⟩ := dags.exists_max_image (fun S => ∑ v ∈ S, a v) hdags_ne
  have hKH : K ⊆ H₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hK_mem).1
  have hK_acyc : D.asym.IsAcyclic K := (Finset.mem_filter.mp hK_mem).2
  have hTK_acyc : D.asym.IsAcyclic (T_pre ∪ K) :=
    isAcyclic_union_of_no_back_arcs_u6 D.asym hT_acyc hK_acyc (fun u hu v hv => hno_into_T u (hKH hu) v hv)
  obtain ⟨R₁, hR₁, hTK_cov₁⟩ :=
    IndegreeFive.target_lemma_on_asym_acyclic D F (T_pre ∪ K) (Finset.union_subset hTF (hKH.trans hHF)) hTK_acyc
  let extCands : Finset (Finset V) := F.powerset.filter (fun R => R₁ ⊆ R ∧ D.IsIndep R)
  have hR₁_mem : R₁ ∈ extCands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR₁.1, Finset.Subset.rfl, hR₁.2.1⟩
  obtain ⟨R₀, hR₀_mem, hR₀_max⟩ := extCands.exists_max_image Finset.card ⟨R₁, hR₁_mem⟩
  have hR₀_F : R₀ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₀_mem).1
  have hR₁_R₀ : R₁ ⊆ R₀ := (Finset.mem_filter.mp hR₀_mem).2.1
  have hR₀_ind : D.IsIndep R₀ := (Finset.mem_filter.mp hR₀_mem).2.2
  have hR₀_qk : D.IsQuasiKernelOn F 2 R₀ :=
    ⟨hR₀_F, hR₀_ind, hR₁.2.2.trans (D.iterClosedInOn_mono Finset.Subset.rfl hR₁_R₀ 2)⟩
  have hTK_cov : T_pre ∪ K ⊆ D.closedInOn F R₀ := hTK_cov₁.trans (D.closedInOn_mono Finset.Subset.rfl hR₁_R₀)
  have hT_cov : T_pre ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hTK_cov
  have hK_cov : K ⊆ D.closedInOn F R₀ := Finset.subset_union_right.trans hTK_cov
  have hR₀_max_ind : ∀ v ∈ F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v := by
    intro v hvF hvNot
    by_contra hno; push Not at hno
    let R' : Finset V := insert v R₀
    have hR'_ind : D.IsIndep R' := fun x hx y hy hadj => by
      rcases Finset.mem_insert.mp hx with rfl | hxR <;> rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact D.loopless _ hadj
      · exact (hno y hyR).1 hadj
      · exact (hno x hxR).2 hadj
      · exact hR₀_ind x hxR y hyR hadj
    have hR'_mem : R' ∈ extCands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvF hR₀_F),
        hR₁_R₀.trans (Finset.subset_insert v R₀), hR'_ind⟩
    have hle := hR₀_max R' hR'_mem
    rw [Finset.card_insert_of_notMem hvNot] at hle; omega
  let M : Finset V := H₀ \ D.closedInOn F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d_cap)
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, hHF (hKH hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp h1).2 r hr hvr
  have hEq9 : ∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v := by
    intro N hNM hN_acyc
    have hdisj_RN : Disjoint R_K N := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (hNM h2)).2 (D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp h1).2,
        Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hRN_sub_H : R_K ∪ N ⊆ H₀ :=
      Finset.union_subset (Finset.inter_subset_left.trans hKH) (hNM.trans Finset.sdiff_subset)
    have hRN_acyc : D.asym.IsAcyclic (R_K ∪ N) :=
      isAcyclic_union_of_no_back_arcs_u6 D.asym
        (D.asym.isAcyclic_of_isIndep fun x hx y hy hadj =>
          hR₀_ind x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hadj.1)
        hN_acyc
        (fun b hb r hr hadj => (Finset.mem_sdiff.mp (hNM hb)).2
          (D.mem_closedInOn.mpr ⟨hHF (Finset.mem_sdiff.mp (hNM hb)).1,
            Or.inr ⟨r, (Finset.mem_inter.mp hr).2, hadj.1⟩⟩))
    have hle := hK_max (R_K ∪ N) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRN_sub_H, hRN_acyc⟩)
    rw [Finset.sum_union hdisj_RN] at hle
    conv_rhs at hle => rw [hK_split]
    rw [Finset.sum_union hdisj_RKC] at hle
    linarith
  have hM_pred_R₀ : ∀ v ∈ M, ∃ r ∈ R₀, D.asym.adj r v := by
    intro v hvM
    have hvH : v ∈ H₀ := (Finset.mem_sdiff.mp hvM).1
    have hvNotB : v ∉ D.closedInOn F R₀ := (Finset.mem_sdiff.mp hvM).2
    have hvNotR₀ : v ∉ R₀ := fun hvR => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inl hvR⟩)
    obtain ⟨r, hrR₀, hadj⟩ := hR₀_max_ind v (hHF hvH) hvNotR₀
    have hnot_vr : ¬ D.adj v r := fun hvr => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inr ⟨r, hrR₀, hvr⟩⟩)
    rcases hadj with hvr | hrv
    · exact False.elim (hnot_vr hvr)
    · exact ⟨r, hrR₀, hrv, hnot_vr⟩
  have hM_pred_K : ∀ v ∈ M, ∃ k ∈ K, D.asym.adj k v := by
    intro v hvM
    have hvH : v ∈ H₀ := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    by_contra hno; push Not at hno
    have hins_acyc : D.asym.IsAcyclic (insert v K) := D.asym.isAcyclic_insert_of_no_in hK_acyc hno
    have hins_mem : insert v K ∈ dags :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvH hKH), hins_acyc⟩
    have hle := hK_max (insert v K) hins_mem
    rw [Finset.sum_insert hvNotK] at hle
    linarith [ha_pos v hvH]
  have hM_sub_F : M ⊆ F := Finset.sdiff_subset.trans hHF
  have hM_deg : ∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d_cap := by
    intro v hvM
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM
    have hr_not_M : r ∉ M := fun hrM =>
      (Finset.mem_sdiff.mp hrM).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hr_not_inM : r ∉ D.asym.inNbrsOn M v := fun h => hr_not_M (D.asym.mem_inNbrsOn.mp h).1
    have hsub : insert r (D.asym.inNbrsOn M v) ⊆ D.asym.inNbrsOn F v := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huM
      · exact D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩
      · exact D.asym.inNbrsOn_mono hM_sub_F v huM
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hr_not_inM] at hcard
    have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
    change (D.asym.inNbrsOn M v).card + w v + 2 ≤ d_cap
    change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d_cap at hdv
    omega
  have hTight_uniq : ∀ v ∈ M_tight,
      ∃ r ∈ R_K, D.asym.adj r v ∧ (∀ k ∈ K, D.asym.adj k v → k = r) := by
    intro v hvT
    have hvM : v ∈ M := (Finset.mem_filter.mp hvT).1
    have htight : D.asym.inDegOn M v + w v + 2 = d_cap := (Finset.mem_filter.mp hvT).2
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM
    obtain ⟨k, hkK, hkv⟩ := hM_pred_K v hvM
    have hout_eq : ∀ u₁ u₂ : V, u₁ ∈ D.asym.inNbrsOn F v → u₁ ∉ M →
        u₂ ∈ D.asym.inNbrsOn F v → u₂ ∉ M → u₁ = u₂ := by
      intro u₁ u₂ h1 hn1 h2 hn2
      by_contra hne
      have hsub : insert u₁ (insert u₂ (D.asym.inNbrsOn M v)) ⊆ D.asym.inNbrsOn F v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact h1
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact h2
          · exact D.asym.inNbrsOn_mono hM_sub_F v hz2
      have h1not : u₁ ∉ insert u₂ (D.asym.inNbrsOn M v) := fun hm => by
        rcases Finset.mem_insert.mp hm with h | h
        · exact hne h
        · exact hn1 (D.asym.mem_inNbrsOn.mp h).1
      have h2not : u₂ ∉ D.asym.inNbrsOn M v := fun hm => hn2 (D.asym.mem_inNbrsOn.mp hm).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not] at hcard
      have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
      change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d_cap at hdv
      change (D.asym.inNbrsOn M v).card + w v + 2 = d_cap at htight
      omega
    have hr_notM : r ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hk_notM : k ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hkK)
    have hrk : r = k := hout_eq r k (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM
      (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hkK), hkv⟩) hk_notM
    have hrRK : r ∈ R_K := Finset.mem_inter.mpr ⟨hrk ▸ hkK, hrR₀⟩
    refine ⟨r, hrRK, hrv, fun k' hk'K hk'v => ?_⟩
    have hk'_notM : k' ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hk'K)
    exact hout_eq k' r (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hk'K), hk'v⟩) hk'_notM
      (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM
  let b : V → V := fun v => if hv : v ∈ M_tight then (hTight_uniq v hv).choose else v
  have hb_spec : ∀ v ∈ M_tight,
      b v ∈ R_K ∧ D.asym.adj (b v) v ∧ ∀ k ∈ K, D.asym.adj k v → k = b v := fun v hv => by
    simp only [b, hv, ↓reduceDIte]; exact (hTight_uniq v hv).choose_spec
  have hb_val : ∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v) := by
    intro v hvT
    have hvM : v ∈ M := (Finset.mem_filter.mp hvT).1
    have hvH : v ∈ H₀ := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    obtain ⟨hbRK, _, hbUniq⟩ := hb_spec v hvT
    have hbK : b v ∈ K := (Finset.mem_inter.mp hbRK).1
    let K' : Finset V := insert v (K.erase (b v))
    have hK'_acyc : D.asym.IsAcyclic K' := by
      refine D.asym.isAcyclic_insert_of_no_in (hK_acyc.mono (Finset.erase_subset _ K)) fun u hu huv => ?_
      exact (Finset.mem_erase.mp hu).1 (hbUniq u (Finset.mem_erase.mp hu).2 huv)
    have hK'_sub : K' ⊆ H₀ := Finset.insert_subset hvH ((Finset.erase_subset _ K).trans hKH)
    have hle := hK_max K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'_sub, hK'_acyc⟩)
    have hvNotEr : v ∉ K.erase (b v) := fun h => hvNotK (Finset.erase_subset _ K h)
    have hsum_er : a (b v) + ∑ x ∈ K.erase (b v), a x = ∑ x ∈ K, a x := Finset.add_sum_erase K a hbK
    rw [Finset.sum_insert hvNotEr] at hle
    exact ⟨hbRK, by linarith⟩
  have hb_inj : Set.InjOn b M_tight := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁T : v₁ ∈ M_tight := Finset.mem_coe.mp hv₁
    have hv₂T : v₂ ∈ M_tight := Finset.mem_coe.mp hv₂
    by_contra hne
    have hv₁M : v₁ ∈ M := (Finset.mem_filter.mp hv₁T).1
    have hv₂M : v₂ ∈ M := (Finset.mem_filter.mp hv₂T).1
    have hv₁H : v₁ ∈ H₀ := (Finset.mem_sdiff.mp hv₁M).1
    have hv₂H : v₂ ∈ H₀ := (Finset.mem_sdiff.mp hv₂M).1
    let u₀ : V := b v₁
    have hu₀RK : u₀ ∈ R_K := (hb_spec v₁ hv₁T).1
    have hu₀K : u₀ ∈ K := (Finset.mem_inter.mp hu₀RK).1
    have hu₀H : u₀ ∈ H₀ := hKH hu₀K
    have hv₁NotK : v₁ ∉ K := fun h => (Finset.mem_sdiff.mp hv₁M).2 (hK_cov h)
    have hv₂NotK : v₂ ∉ K := fun h => (Finset.mem_sdiff.mp hv₂M).2 (hK_cov h)
    let Krest : Finset V := K.erase u₀
    let K'' : Finset V := ({v₁, v₂} : Finset V) ∪ Krest
    have hpair_acyc : D.asym.IsAcyclic ({v₁, v₂} : Finset V) := by
      refine D.asym.isAcyclic_of_totDegOn_le_one D.asym_isOriented fun x hx => ?_
      have hsub : D.asym.undirNbrsOn {v₁, v₂} x ⊆ ({v₁, v₂} : Finset V).erase x := fun z hz => by
        rcases D.asym.mem_undirNbrsOn.mp hz with ⟨hzP, hadj⟩
        exact Finset.mem_erase.mpr ⟨fun h => D.asym.undirAdj_irrefl x (h ▸ hadj), hzP⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx, Finset.card_pair hne] at hcard; exact hcard
    have hno_back : ∀ k ∈ Krest, ∀ z ∈ ({v₁, v₂} : Finset V), ¬ D.asym.adj k z := by
      intro k hk z hz hkz
      have hkK : k ∈ K := (Finset.mem_erase.mp hk).2
      have hkne : k ≠ u₀ := (Finset.mem_erase.mp hk).1
      rcases Finset.mem_insert.mp hz with hz1 | hz2
      · rw [hz1] at hkz; exact hkne ((hb_spec v₁ hv₁T).2.2 k hkK hkz)
      · rw [Finset.mem_singleton.mp hz2] at hkz; exact hkne (((hb_spec v₂ hv₂T).2.2 k hkK hkz).trans heq.symm)
    have hK''_acyc : D.asym.IsAcyclic K'' :=
      isAcyclic_union_of_no_back_arcs_u6 D.asym hpair_acyc (hK_acyc.mono (Finset.erase_subset u₀ K)) hno_back
    have hK''_sub : K'' ⊆ H₀ := Finset.union_subset
      (Finset.insert_subset hv₁H (Finset.singleton_subset_iff.mpr hv₂H)) ((Finset.erase_subset u₀ K).trans hKH)
    have hdisj_PK : Disjoint ({v₁, v₂} : Finset V) Krest := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzK : z ∈ K := (Finset.mem_erase.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h12
      · exact hv₁NotK hzK
      · exact hv₂NotK (Finset.mem_singleton.mp h12 ▸ hzK)
    have hle := hK_max K'' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK''_sub, hK''_acyc⟩)
    rw [Finset.sum_union hdisj_PK, Finset.sum_pair hne] at hle
    have hsum_er : a u₀ + ∑ x ∈ Krest, a x = ∑ x ∈ K, a x := Finset.add_sum_erase K a hu₀K
    have h2strict := h2a v₁ hv₁H v₂ hv₂H u₀ hu₀H
    linarith
  have hEq10 : ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1) := by
    have himg_sub : M_tight.image b ⊆ R_K := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩; exact (hb_val v hv).1
    calc ∑ v ∈ M_tight, (a v - 1)
        ≤ ∑ v ∈ M_tight, (a (b v) - 1) := Finset.sum_le_sum fun v hv => by linarith [(hb_val v hv).2]
      _ = ∑ r ∈ M_tight.image b, (a r - 1) :=
          (Finset.sum_image (f := fun r => a r - 1) (g := b) (fun x hx y hy hxy => hb_inj hx hy hxy)).symm
      _ ≤ ∑ r ∈ R_K, (a r - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun r hr _ => by
            have := ha_ge1 r (hKH (Finset.mem_inter.mp hr).1); linarith
  exact ⟨K, R₀, b, hKH, hK_acyc, hR₀_qk, hT_cov, hK_cov, hEq9, hM_deg, hb_val, hb_inj, hEq10⟩

/-- Generalized forward-difference monotonicity of `o ↦ a * pOrd i o + β * o` for arbitrary slope `β`. -/
private lemma forward_diff_pOrd_mono_beta {a β : ℝ} (ha : 0 ≤ a) (i o : ℕ) :
    ((a * pOrd i (o + 1) + β * ((o + 1 : ℕ) : ℝ)) - (a * pOrd i o + β * (o : ℝ))) ≤
    ((a * pOrd i (o + 2) + β * ((o + 2 : ℕ) : ℝ)) - (a * pOrd i (o + 1) + β * ((o + 1 : ℕ) : ℝ))) := by
  have hd : ∀ n : ℕ,
      (a * pOrd i (n + 1) + β * ((n + 1 : ℕ) : ℝ)) - (a * pOrd i n + β * (n : ℝ)) =
      β - a * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((i : ℝ) + (n : ℝ) + 1) * ((i : ℝ) + (n : ℝ) + 2))) := by
    intro n
    unfold pOrd
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 2 := by positivity
    field_simp
    ring
  rw [hd o, hd (o + 1)]
  suffices h : 1 / ((((o + 1 : ℕ) : ℝ) + 1) * (((o + 1 : ℕ) : ℝ) + 2)) -
      1 / (((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 1) * ((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 2)) ≤
      1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) by
    nlinarith
  have hdiff : (1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) -
      1 / (((o : ℝ) + 2) * ((o : ℝ) + 3))) -
      (1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3))) =
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) -
      2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) := by
    have h1 : (0 : ℝ) < (o : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (o : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (o : ℝ) + 3 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 1 := by positivity
    have h5 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 2 := by positivity
    have h6 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 3 := by positivity
    field_simp
    ring
  have hle_den : ((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3) ≤
      ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3) := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h12 : ((o : ℝ) + 1) * ((o : ℝ) + 2) ≤ ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul h12 (by linarith) (by positivity) (by positivity)
  have hpos_den : (0 : ℝ) < ((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3) := by positivity
  have hdiv_le : 2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) ≤
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) :=
    div_le_div_of_nonneg_left (by norm_num) hpos_den hle_den
  push_cast
  have hr1 : (o : ℝ) + 1 + 1 = (o : ℝ) + 2 := by ring
  have hr2 : (o : ℝ) + 1 + 2 = (o : ℝ) + 3 := by ring
  have hr3 : (i : ℝ) + ((o : ℝ) + 1) + 1 = (i : ℝ) + (o : ℝ) + 2 := by ring
  have hr4 : (i : ℝ) + ((o : ℝ) + 1) + 2 = (i : ℝ) + (o : ℝ) + 3 := by ring
  rw [hr1, hr2, hr3, hr4]
  linarith

/-- Threshold test proving `0 ≤ a * pOrd i o + β * o + c` for ALL unbounded `o : ℕ`
from finite checks up to `o₀` and a single forward-difference sign check at `o₀`. -/
private lemma local_nonneg_of_threshold_beta {a β c : ℝ} (ha : 0 ≤ a) {i o₀ : ℕ}
    (hsmall : ∀ o < o₀, 0 ≤ a * pOrd i o + β * (o : ℝ) + c)
    (hval : 0 ≤ a * pOrd i o₀ + β * (o₀ : ℝ) + c)
    (hdiff : 0 ≤ (a * pOrd i (o₀ + 1) + β * ((o₀ + 1 : ℕ) : ℝ)) -
      (a * pOrd i o₀ + β * (o₀ : ℝ))) :
    ∀ o : ℕ, 0 ≤ a * pOrd i o + β * (o : ℝ) + c := by
  have hdiff_ge : ∀ t : ℕ,
      0 ≤ (a * pOrd i (o₀ + t + 1) + β * ((o₀ + t + 1 : ℕ) : ℝ)) -
        (a * pOrd i (o₀ + t) + β * ((o₀ + t : ℕ) : ℝ)) := by
    intro t
    induction t with
    | zero => simpa using hdiff
    | succ t ih =>
      have hm := forward_diff_pOrd_mono_beta (β := β) ha i (o₀ + t)
      have h1 : o₀ + (t + 1) = o₀ + t + 1 := by omega
      have h2 : o₀ + t + 1 + 1 = o₀ + t + 2 := by omega
      rw [h1, h2]; linarith
  have htail : ∀ t : ℕ, 0 ≤ a * pOrd i (o₀ + t) + β * ((o₀ + t : ℕ) : ℝ) + c := by
    intro t
    induction t with
    | zero => simpa using hval
    | succ t ih =>
      have hd := hdiff_ge t
      rw [show o₀ + (t + 1) = o₀ + t + 1 by omega]; linarith
  intro o
  by_cases hlt : o < o₀
  · exact hsmall o hlt
  · have heq : o₀ + (o - o₀) = o := by omega
    rw [← heq]; exact htail (o - o₀)

/-- General reselection bonus `b₀(w)` for `w ≥ d_max - 4` in the global-reselection engine. -/
noncomputable def b0Bonus (d_max : ℕ) (qFn : ℕ → ℝ) (γ : ℝ) (w : ℕ) : ℝ :=
  if d_max - 4 ≤ w then ((w - 1 : ℕ) : ℝ) * qFn (d_max - 1 - w) / (1 + γ) else 0

/-- General weighted-DAG weight `a_w = 1 + (c_E - 1)*(w - 1) + b₀(w) + λ*w`. -/
noncomputable def aResel (d_max : ℕ) (qFn : ℕ → ℝ) (α γ lam : ℝ) (w : ℕ) : ℝ :=
  1 + ((α + γ) / (1 + γ) - 1) * ((w : ℝ) - 1) + b0Bonus d_max qFn γ w + lam * (w : ℝ)

/-- Reduced target surplus `t_red(w) = (w - 1) - b₀(w) - λ*w`. -/
noncomputable def tResel (d_max : ℕ) (qFn : ℕ → ℝ) (γ lam : ℝ) (w : ℕ) : ℝ :=
  ((w : ℝ) - 1) - b0Bonus d_max qFn γ w - lam * (w : ℝ)

/-- Local comparison functional with general reselection bonus `b₀`, slope `β`, and pricing `(α, γ)`. -/
noncomputable def FResel (d_max : ℕ) (qFn : ℕ → ℝ) (α γ lam β : ℝ) (w i o : ℕ) : ℝ :=
  aResel d_max qFn α γ lam w * pOrd i o +
    (if i + w + 2 = d_max then aResel d_max qFn α γ lam w - 1 else 0) -
    tResel d_max qFn γ lam w + β * ((o : ℝ) - (i : ℝ))

private lemma FResel_nonneg_of_threshold {d_max w i o₀ : ℕ} {qFn : ℕ → ℝ} {α γ lam β : ℝ}
    (ha : 0 ≤ aResel d_max qFn α γ lam w)
    (hsmall : ∀ o < o₀, 0 ≤ FResel d_max qFn α γ lam β w i o)
    (hval : 0 ≤ FResel d_max qFn α γ lam β w i o₀)
    (hdiff : 0 ≤ (aResel d_max qFn α γ lam w * pOrd i (o₀ + 1) + β * ((o₀ + 1 : ℕ) : ℝ)) -
      (aResel d_max qFn α γ lam w * pOrd i o₀ + β * (o₀ : ℝ))) :
    ∀ o : ℕ, 0 ≤ FResel d_max qFn α γ lam β w i o := by
  let c : ℝ := (if i + w + 2 = d_max then aResel d_max qFn α γ lam w - 1 else 0) -
    tResel d_max qFn γ lam w - β * (i : ℝ)
  have hrew : ∀ o : ℕ, FResel d_max qFn α γ lam β w i o =
      aResel d_max qFn α γ lam w * pOrd i o + β * (o : ℝ) + c := by
    intro o; dsimp only [FResel, c]; ring
  intro o
  rw [hrew o]
  exact local_nonneg_of_threshold_beta ha
    (fun o' ho' => by rw [← hrew o']; exact hsmall o' ho')
    (by rw [← hrew o₀]; exact hval) hdiff o

/-- **Unified Global-Reselection + Top-Cycle-Peeling Weighted-DAG Master Theorem:**
Simultaneously covers `d_max = 6` (with either 16:13 saddle-point KP law or 2:1 local-palette law)
and `d_max = 7` (with 2:1 local-palette law), yielding `(2 - lam) * |Q| ≤ |V|`. -/
private theorem global_reselection_weighted_dag_master {D : HoleRotation.Digraph V}
    (d : MinQKDecomp D) {d_max : ℕ} (hd : 6 ≤ d_max) (hΔ : ∀ v : V, D.inDeg v ≤ d_max)
    {qFn : ℕ → ℝ} (hq_nn : ∀ k, 0 ≤ qFn k)
    (hq_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → qFn k₂ ≤ qFn k₁)
    (hq_kp : ∀ U : Finset V, (∀ u ∈ U, D.inDegOn U u ≤ 3) →
      HasKPCoverProbFn D U (fun u => qFn (D.inDegOn U u)))
    {α γ lam β : ℝ} (hα1 : 1 ≤ α) (hαγ : α ≤ γ) (hlam : 0 ≤ lam)
    (htang : ∀ fa : ℕ, fa ≤ d_max →
      α * (fa : ℝ) - γ ≤ if d_max - 3 ≤ fa then (fa : ℝ) * qFn (d_max - fa) else 0)
    (hcyc_ok : ∀ L_O : ℕ, 3 ≤ L_O →
      (L_O : ℝ) * tPrice lam (d_max - 2) ≤
        ((1 + α + γ) / (1 + γ)) * ((((d_max - 2) - 1) * L_O - ((d_max - 2) - 2) : ℕ) : ℝ))
    (ha_mono : ∀ w₁ w₂ : ℕ, 2 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ d_max - 2 →
      aResel d_max qFn α γ lam w₁ ≤ aResel d_max qFn α γ lam w₂)
    (h2a : aResel d_max qFn α γ lam (d_max - 2) < 2 * aResel d_max qFn α γ lam 2)
    (hLocal : ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ d_max →
      0 ≤ FResel d_max qFn α γ lam β w i o) :
    (2 - lam) * (d.Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  let w_top : ℕ := d_max - 2
  have h1γ_pos : (0 : ℝ) < 1 + γ := by linarith
  have hcE_ge1 : (1 : ℝ) ≤ (α + γ) / (1 + γ) := by
    rw [one_le_div h1γ_pos]; linarith
  -- Step 1: Peel top-weight asymmetric cycles `orbits`, `Cyc`, `T_orbits`, and `H₀ = d.H \ Cyc`.
  obtain ⟨orbits, T_orbits, horbits_spec, horbits_disj, hTorb_sub_Cyc, hTorb_acyc,
      horbits_isol, hH₀_outQ, hO_glob, hO_loc⟩ :=
    extract_top_weight_orbits d (by omega) hΔ
  let Cyc : Finset V := orbits.biUnion id
  let Src : Finset V := d.H.filter (fun v => d.w v = d_max - 1)
  let H₀ : Finset V := (d.H \ Cyc) \ Src
  let T_pre : Finset V := T_orbits ∪ Src
  let V₁ : Finset V := d.F.filter (fun v => d.w v = 1)
  have horb_disj_raw : ∀ O₁ ∈ orbits, ∀ O₂ ∈ orbits, O₁ ≠ O₂ → Disjoint O₁ O₂ :=
    fun _ h1 _ h2 hne => horbits_disj h1 h2 hne
  have hCyc_sub_H : Cyc ⊆ d.H := Finset.biUnion_subset.mpr fun O hO => (horbits_spec O hO).1
  have hSrc_sub_H : Src ⊆ d.H := Finset.filter_subset _ d.H
  have hSrc_sub_F : Src ⊆ d.F := hSrc_sub_H.trans d.H_subset_F
  have hSrc_sub_T : Src ⊆ d.T := hSrc_sub_H.trans d.H_subset_T
  have hSrc_w : ∀ v ∈ Src, d.w v = d_max - 1 := fun v hv => (Finset.mem_filter.mp hv).2
  have hSrc_disj_Cyc : Disjoint Src Cyc := Finset.disjoint_left.mpr fun v hvS hvC => by
    rcases Finset.mem_biUnion.mp hvC with ⟨O, hO, hvO⟩
    have h1 := hSrc_w v hvS
    have h2 := (horbits_spec O hO).2.2 v hvO
    omega
  have hSrc_no_in : ∀ u ∈ Finset.univ \ d.Q, ∀ v ∈ Src, ¬ D.adj u v := fun u huNQ v hvS huv => by
    have hvHC : v ∈ d.H \ Cyc := Finset.mem_sdiff.mpr ⟨hSrc_sub_H hvS, Finset.disjoint_left.mp hSrc_disj_Cyc hvS⟩
    have hdeg := hH₀_outQ v hvHC
    have hw := hSrc_w v hvS
    have hpos : 1 ≤ D.inDegOn (Finset.univ \ d.Q) v :=
      Finset.card_pos.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huNQ, huv⟩⟩
    omega
  have hSrc_indep : D.IsIndep Src := fun u hu v hv huv =>
    hSrc_no_in u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hSrc_sub_F hu)⟩) v hv huv
  have hH₀_sub_HC : H₀ ⊆ d.H \ Cyc := Finset.sdiff_subset
  have hH₀_sub_H : H₀ ⊆ d.H := hH₀_sub_HC.trans Finset.sdiff_subset
  have hH₀_sub_F : H₀ ⊆ d.F := hH₀_sub_H.trans d.H_subset_F
  have hTorb_sub_F : T_orbits ⊆ d.F := hTorb_sub_Cyc.trans (hCyc_sub_H.trans d.H_subset_F)
  have hTpre_sub_F : T_pre ⊆ d.F := Finset.union_subset hTorb_sub_F hSrc_sub_F
  have hno_into_Cyc : ∀ u ∈ Finset.univ \ d.Q, u ∉ Cyc → ∀ v ∈ Cyc, ¬ D.adj u v := by
    intro u huNQ huNotC v hvC huv
    rcases Finset.mem_biUnion.mp hvC with ⟨O, hO, hvO⟩
    exact huNotC (Finset.mem_biUnion.mpr ⟨O, hO, horbits_isol O hO u huNQ v hvO huv⟩)
  have hTpre_acyc : D.asym.IsAcyclic T_pre := by
    intro v hv
    obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
    have hf_notSrc : ∀ i ≤ k, f i ∉ Src := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have hlast := hfstep (k - 1) (by omega)
        have hEq : f (k - 1 + 1) = f 0 := by rw [show k - 1 + 1 = k by omega, hfk, hf0]
        intro hf0S
        exact hSrc_no_in (f (k - 1))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp d.disjoint_F_Q (hTpre_sub_F hlast.1)⟩)
          (f 0) hf0S (hEq ▸ hlast.2.2.1)
      · have hprev := hfstep (i - 1) (by omega)
        have hEq : f (i - 1 + 1) = f i := by rw [show i - 1 + 1 = i by omega]
        intro hfiS
        exact hSrc_no_in (f (i - 1))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp d.disjoint_F_Q (hTpre_sub_F hprev.1)⟩)
          (f i) hfiS (hEq ▸ hprev.2.2.1)
    apply hTorb_acyc v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
    have hs := hfstep i hi
    exact ⟨(Finset.mem_union.mp hs.1).resolve_right (hf_notSrc i (by omega)),
      (Finset.mem_union.mp hs.2.1).resolve_right (hf_notSrc (i + 1) (by omega)), hs.2.2⟩
  have hH₀_w_le : ∀ v ∈ H₀, d.w v ≤ w_top := fun v hv => by
    have h1 := hH₀_outQ v (hH₀_sub_HC hv)
    have hne : d.w v ≠ d_max - 1 := fun h =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hH₀_sub_H hv, h⟩)
    omega
  have hH₀_w_ge2 : ∀ v ∈ H₀, 2 ≤ d.w v := fun v hv => (Finset.mem_filter.mp (hH₀_sub_H hv)).2
  let a : V → ℝ := fun v => aResel d_max qFn α γ lam (d.w v)
  have ha_ge1 : ∀ v ∈ H₀, 1 ≤ a v := fun v hv => by
    have hw2 : 2 ≤ d.w v := hH₀_w_ge2 v hv
    have hw2r : (2 : ℝ) ≤ (d.w v : ℝ) := by exact_mod_cast hw2
    have h1 : (0 : ℝ) ≤ ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : (0 : ℝ) ≤ b0Bonus d_max qFn γ (d.w v) := by
      dsimp only [b0Bonus]; split_ifs
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq_nn _)) (le_of_lt h1γ_pos)
      · exact le_rfl
    have h3 : (0 : ℝ) ≤ lam * (d.w v : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
    dsimp only [a, aResel]; linarith
  have ha_pos : ∀ v ∈ H₀, 0 < a v := fun v hv => by linarith [ha_ge1 v hv]
  have h2a_H₀ : ∀ u ∈ H₀, ∀ v ∈ H₀, ∀ z ∈ H₀, a z < a u + a v := fun u hu v hv z hz => by
    have hau := ha_mono 2 (d.w u) le_rfl (hH₀_w_ge2 u hu) (hH₀_w_le u hu)
    have hav := ha_mono 2 (d.w v) le_rfl (hH₀_w_ge2 v hv) (hH₀_w_le v hv)
    have haz := ha_mono (d.w z) w_top (hH₀_w_ge2 z hz) (hH₀_w_le z hz) le_rfl
    dsimp only [a]; linarith
  -- Step 2: Weighted max-DAG exchange on `H₀` with pre-target `T_pre = T_orbits ∪ Src`!
  have hH₀_asym_deg : ∀ v ∈ H₀, D.asym.inDegOn d.F v + d.w v + 1 ≤ d_max := fun v hv => by
    have h1 : D.asym.inDegOn d.F v ≤ D.inDegOn (Finset.univ \ d.Q) v := by
      refine Finset.card_le_card fun u hu => ?_
      rcases D.asym.mem_inNbrsOn.mp hu with ⟨huF, huv, _⟩
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q huF⟩, huv⟩
    have h2 := hH₀_outQ v (hH₀_sub_HC hv); omega
  have hno_H₀_Tpre : ∀ u ∈ H₀, ∀ v ∈ T_pre, ¬ D.asym.adj u v := fun u hu v hv huv => by
    have huNQ : u ∈ Finset.univ \ d.Q :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hH₀_sub_F hu)⟩
    rcases Finset.mem_union.mp hv with hvT | hvS
    · exact hno_into_Cyc u huNQ (Finset.mem_sdiff.mp (hH₀_sub_HC hu)).2 v (hTorb_sub_Cyc hvT) huv.1
    · exact hSrc_no_in u huNQ v hvS huv.1
  obtain ⟨K, R₀, b, hKH₀, _, hR₀_qk, hTpre_cov, hK_cov, hEq9, hM_deg, _, _, hEq10⟩ :=
    maximum_weight_target_exchange_with_pretarget D d.F H₀ T_pre
      hH₀_sub_F hTpre_sub_F hTpre_acyc hno_H₀_Tpre d_max d.w a ha_pos ha_ge1 h2a_H₀ hH₀_asym_deg
  have hTorb_cov : T_orbits ⊆ D.closedInOn d.F R₀ := Finset.subset_union_left.trans hTpre_cov
  have hSrc_cov : Src ⊆ D.closedInOn d.F R₀ := Finset.subset_union_right.trans hTpre_cov
  -- Step 3: Protected-image bound on `R₀` & global KP reselection on `Usamp = A_thresh ∪ H_samp`!
  obtain ⟨J, wit, hJ_sub, hwit_inj, hwit_spec, hEq3, hEq4⟩ :=
    protected_image_bound D d.hQ d.hQ_min d.hPQ d.hPA d.hpriv_inj
      (fun p hp => ⟨(d.hpriv_spec p hp).1, (d.hpriv_spec p hp).2.1⟩)
      (fun x hx => ⟨d.hex_adj x hx, d.hex_F x hx⟩) hR₀_qk
  let U₀ : Finset V := d.P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
  let Dis₀ : Finset V := d.A.filter (fun a => ∀ p ∈ d.P \ U₀, ¬ D.adj a p)
  let Bad : Finset V := Dis₀.filter (fun a => ∃ r ∈ R₀, D.adj a r)
  let Good : Finset V := Dis₀ \ Bad
  let W : Finset V := ((d.Z ∩ R₀) \ J).filter (fun r => ∃ a ∈ Good, D.adj r a)
  let g : V → V := fun x => if hx : x ∈ W then (Finset.mem_filter.mp hx).2.choose else x
  have hg_spec : ∀ x ∈ W, g x ∈ Good ∧ D.adj x (g x) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2.choose_spec
  let fa (a : V) : ℕ := (W.filter (fun x => g x = a)).card
  let A_thresh : Finset V := Good.filter (fun a => d_max - 3 ≤ fa a)
  let H_samp : Finset V := H₀.filter (fun v => d_max - 4 ≤ d.w v)
  let Usamp : Finset V := A_thresh ∪ H_samp
  have hsum_fa : ∑ a ∈ Good, fa a = W.card := by
    have hpart : Good.biUnion (fun a => W.filter (fun x => g x = a)) = W := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hxW, _⟩ => hxW, fun hxW => ⟨g x, (hg_spec x hxW).1, hxW, rfl⟩⟩
    have hd : Set.PairwiseDisjoint (↑Good : Set V) (fun a => W.filter (fun x => g x = a)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [fa]; rw [← Finset.card_biUnion hd, hpart]
  have hdisj_QA : Disjoint d.Q d.A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩
    exact d.hQ.2.1 q hqQ q' hq'Q hqq'
  have hW_disj_Usamp : Disjoint W Usamp := Finset.disjoint_left.mpr fun x hxW hxU => by
    have hxZ : x ∈ d.Z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
    have hxF : x ∈ d.F := (Finset.mem_sdiff.mp hxZ).1
    have hxNotT : x ∉ d.T := (Finset.mem_sdiff.mp hxZ).2
    rcases Finset.mem_union.mp hxU with hxA | hxH
    · have hxA' : x ∈ d.A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).1).1
      rcases (Finset.mem_filter.mp hxA').2 with ⟨q, hq, hxq⟩
      exact (Finset.mem_sdiff.mp hxF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, hxq⟩))
    · exact hxNotT (d.H_subset_T (hH₀_sub_H (Finset.mem_filter.mp hxH).1))
  have hUsamp_disj_Q : Disjoint Usamp d.Q := Finset.disjoint_left.mpr fun u huU huQ => by
    rcases Finset.mem_union.mp huU with huA | huH
    · exact Finset.disjoint_left.mp hdisj_QA huQ
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA).1).1).1
    · exact Finset.disjoint_left.mp d.disjoint_F_Q (hH₀_sub_F (Finset.mem_filter.mp huH).1) huQ
  have hUsamp_disj_Cyc : Disjoint Usamp Cyc := Finset.disjoint_left.mpr fun u huU huC => by
    have huF : u ∈ d.F := d.H_subset_F (hCyc_sub_H huC)
    rcases Finset.mem_union.mp huU with huA | huH
    · have huA' : u ∈ d.A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA).1).1).1
      rcases (Finset.mem_filter.mp huA').2 with ⟨q, hq, huq⟩
      exact (Finset.mem_sdiff.mp huF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, huq⟩))
    · exact (Finset.mem_sdiff.mp (hH₀_sub_HC (Finset.mem_filter.mp huH).1)).2 huC
  have hUsamp_in_A : ∀ a ∈ A_thresh, D.inDegOn Usamp a + fa a ≤ d_max := by
    intro a haA
    have hsub : D.inNbrsOn Usamp a ∪ W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_filter.mp h2 with ⟨huW, rfl⟩
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (hg_spec u huW).2⟩
    have hd' : Disjoint (D.inNbrsOn Usamp a) (W.filter (fun x => g x = a)) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.disjoint_left.mp hW_disj_Usamp (Finset.mem_filter.mp h2).1 (D.mem_inNbrsOn.mp h1).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd'] at hle
    have hΔa : (D.inNbrs a).card ≤ d_max := hΔ a
    unfold HoleRotation.Digraph.inDegOn; dsimp only [fa]; omega
  have hUsamp_in_H : ∀ v ∈ H_samp, D.inDegOn Usamp v + d.w v + 1 ≤ d_max := fun v hv => by
    have hsub_NQ : Usamp ⊆ Finset.univ \ d.Q := fun u hu =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q hu⟩
    have h1 := D.inDegOn_mono hsub_NQ v
    have h2 := hH₀_outQ v (hH₀_sub_HC (Finset.mem_filter.mp hv).1)
    omega
  have hUsamp_in3 : ∀ u ∈ Usamp, D.inDegOn Usamp u ≤ 3 := fun u hu => by
    rcases Finset.mem_union.mp hu with huA | huH
    · have h1 := hUsamp_in_A u huA; have h2 : d_max - 3 ≤ fa u := (Finset.mem_filter.mp huA).2; omega
    · have h1 := hUsamp_in_H u huH; have h2 : d_max - 4 ≤ d.w u := (Finset.mem_filter.mp huH).2; omega
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := hq_kp Usamp hUsamp_in3
  let KP : Finset (Finset V) := Usamp.powerset.filter D.IsKernelPerfect
  have hK_Tpre_kp : ∀ S ∈ KP, D.IsKernelPerfect (S ∪ T_pre) := fun S hS => by
    have hS_sub : S ⊆ Usamp := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS_kp : D.IsKernelPerfect S := (Finset.mem_filter.mp hS).2
    have hT_kp : D.IsKernelPerfect T_orbits := D.Richardson_asym_dag_kp T_orbits hTorb_acyc
    have hST_kp : D.IsKernelPerfect (S ∪ T_orbits) :=
      TotalBipartite.isKernelPerfect_union_of_no_arcs_into D hS_kp hT_kp fun u huS v hvT huv => by
        have huU : u ∈ Usamp := hS_sub huS
        have huNQ : u ∈ Finset.univ \ d.Q :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q huU⟩
        exact hno_into_Cyc u huNQ (Finset.disjoint_left.mp hUsamp_disj_Cyc huU) v (hTorb_sub_Cyc hvT) huv
    have hSrc_kp : D.IsKernelPerfect Src := by
      simpa using TotalBipartite.isKernelPerfect_of_bipartite D hSrc_indep
        (fun _ h => False.elim (Finset.notMem_empty _ h))
    have hEq : S ∪ T_pre = (S ∪ T_orbits) ∪ Src := by
      ext x; simp only [T_pre, Finset.mem_union]; tauto
    rw [hEq]
    refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D hST_kp hSrc_kp fun u hu v hvS huv => ?_
    have huNQ : u ∈ Finset.univ \ d.Q := by
      rcases Finset.mem_union.mp hu with huS | huT
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q (hS_sub huS)⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp d.disjoint_F_Q (hTorb_sub_F huT)⟩
    exact hSrc_no_in u huNQ v hvS huv
  let Qs (S : Finset V) : Finset V :=
    if hS : S ∈ KP then (target_lemma_global_kp D (S ∪ T_pre) (hK_Tpre_kp S hS)).choose else d.Q
  have hQs_spec : ∀ S ∈ KP, D.IsQuasiKernel 2 (Qs S) ∧ S ∪ T_pre ⊆ D.closedIn (Qs S) ∧
      Disjoint (Qs S) (D.inNbrsSet (S ∪ T_pre) \ (S ∪ T_pre)) := fun S hS => by
    simp only [Qs, hS, ↓reduceDIte]
    exact (target_lemma_global_kp D (S ∪ T_pre) (hK_Tpre_kp S hS)).choose_spec
  -- Partition `d.T = V₁ ⊔ H₀ ⊔ Cyc ⊔ Src` and allocate `J` by witness part `Jp`.
  let Jp (U : Finset V) : Finset V := J.filter (fun x => wit x ∈ U)
  have hV₁_sub_T : V₁ ⊆ d.T := fun v hv =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩
  have hH₀_sub_T : H₀ ⊆ d.T := hH₀_sub_H.trans d.H_subset_T
  have hCyc_sub_T : Cyc ⊆ d.T := hCyc_sub_H.trans d.H_subset_T
  have hd_V₁_H : Disjoint V₁ d.H := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_V₁_H₀ : Disjoint V₁ H₀ := hd_V₁_H.mono_right hH₀_sub_H
  have hd_V₁H₀_Cyc : Disjoint (V₁ ∪ H₀) Cyc :=
    Finset.disjoint_union_left.mpr ⟨hd_V₁_H.mono_right hCyc_sub_H,
      Finset.disjoint_left.mpr fun v hvH₀ hvC => (Finset.mem_sdiff.mp (hH₀_sub_HC hvH₀)).2 hvC⟩
  have hd_V₁H₀Cyc_Src : Disjoint (V₁ ∪ H₀ ∪ Cyc) Src :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd_V₁_H.mono_right hSrc_sub_H, Finset.disjoint_sdiff.symm⟩, hSrc_disj_Cyc.symm⟩
  have hT_eq : d.T = V₁ ∪ H₀ ∪ Cyc ∪ Src := by
    ext v; simp only [Finset.mem_union]
    constructor
    · intro hvT
      have hvF : v ∈ d.F := (Finset.mem_filter.mp hvT).1
      have hw1 : 0 < d.w v := (Finset.mem_filter.mp hvT).2
      by_cases hw2 : 2 ≤ d.w v
      · have hvH : v ∈ d.H := Finset.mem_filter.mpr ⟨hvF, hw2⟩
        by_cases hvS : v ∈ Src
        · exact Or.inr hvS
        · by_cases hvC : v ∈ Cyc
          · exact Or.inl (Or.inr hvC)
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvH, hvC⟩, hvS⟩)))
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvF, by omega⟩)))
    · rintro (((h1 | h2) | h3) | h4)
      · exact hV₁_sub_T h1
      · exact hH₀_sub_T h2
      · exact hCyc_sub_T h3
      · exact hSrc_sub_T h4
  have hJp_le : ∀ U : Finset V,
      (Jp U).card + (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card ≤ (U ∩ D.inNbrsOnSet d.F R₀).card := fun U => by
    have hsub : (Jp U).image wit ⊆ (U ∩ D.inNbrsOnSet d.F R₀) \ (U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxJ, hwxU⟩
      rcases Finset.mem_sdiff.mp (hwit_spec x hxJ).1 with ⟨hwI, hwNotIT⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwxU, (Finset.mem_inter.mp hwI).2⟩, fun h => hwNotIT ?_⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwI).1, (Finset.mem_inter.mp h).2⟩
    have hle := Finset.card_le_card hsub
    have hmono : U ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T) ⊆ U ∩ D.inNbrsOnSet d.F R₀ :=
      Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, r, hr, hzr⟩
        exact Finset.mem_filter.mpr ⟨hzF, r, (Finset.mem_inter.mp hr).1, hzr⟩
    rw [Finset.card_image_of_injOn (hwit_inj.mono (Finset.filter_subset _ J)),
      Finset.card_sdiff_of_subset hmono] at hle
    have hle2 := Finset.card_le_card hmono
    dsimp only [Jp]; omega
  -- Per-`S` deterministic global trim inequality `Eq.(B)`.
  have hperS : ∀ S ∈ KP,
      ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
      ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
      (((d_max - 2) * Src.card : ℕ) : ℝ) +
      ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
      ((W.filter (fun x => g x ∈ S)).card : ℝ) ≤ (d.y : ℝ) := by
    intro S hS
    obtain ⟨hQs_qk, hQs_cov, hQs_ext⟩ := hQs_spec S hS
    have htrim := d.global_trim hQs_qk
    have hSrc_covS : Src ⊆ D.closedIn (Qs S) :=
      (Finset.subset_union_right.trans Finset.subset_union_right).trans hQs_cov
    have hSrc_E : ∑ v ∈ Src ∩ D.closedIn (Qs S), (d.w v - 1) = (d_max - 2) * Src.card := by
      rw [Finset.inter_eq_left.mpr hSrc_covS,
        Finset.sum_congr rfl fun v hv => (show d.w v - 1 = d_max - 2 by rw [hSrc_w v hv]; omega),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hE_split : ∑ v ∈ d.T ∩ D.closedIn (Qs S), (d.w v - 1) =
        (∑ v ∈ H₀ ∩ D.closedIn (Qs S), (d.w v - 1)) +
        (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs S), (d.w v - 1)) +
        (d_max - 2) * Src.card := by
      have hV₁_z : ∑ v ∈ V₁ ∩ D.closedIn (Qs S), (d.w v - 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      have h1 : d.T ∩ D.closedIn (Qs S) = (V₁ ∩ D.closedIn (Qs S)) ∪ (H₀ ∩ D.closedIn (Qs S)) ∪ (Cyc ∩ D.closedIn (Qs S)) ∪ (Src ∩ D.closedIn (Qs S)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      have hbi : Cyc ∩ D.closedIn (Qs S) = orbits.biUnion (fun O => O ∩ D.closedIn (Qs S)) := by
        ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨O, hO, hzO⟩, hzS⟩ => ⟨O, hO, hzO, hzS⟩, fun ⟨O, hO, hzO, hzS⟩ => ⟨⟨O, hO, hzO⟩, hzS⟩⟩
      rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
        hV₁_z, zero_add, hSrc_E, hbi,
        Finset.sum_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
    have hτ_split : (d.T ∩ D.inNbrsSet (Qs S)).card =
        (V₁ ∩ D.inNbrsSet (Qs S)).card + (H₀ ∩ D.inNbrsSet (Qs S)).card +
        (∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs S)).card) + (Src ∩ D.inNbrsSet (Qs S)).card := by
      have h1 : d.T ∩ D.inNbrsSet (Qs S) = (V₁ ∩ D.inNbrsSet (Qs S)) ∪ (H₀ ∩ D.inNbrsSet (Qs S)) ∪ (Cyc ∩ D.inNbrsSet (Qs S)) ∪ (Src ∩ D.inNbrsSet (Qs S)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      have hbi : Cyc ∩ D.inNbrsSet (Qs S) = orbits.biUnion (fun O => O ∩ D.inNbrsSet (Qs S)) := by
        ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨O, hO, hzO⟩, hzS⟩ => ⟨O, hO, hzO, hzS⟩, fun ⟨O, hO, hzO, hzS⟩ => ⟨⟨O, hO, hzO⟩, hzS⟩⟩
      rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
        hbi,
        Finset.card_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
    have hHsamp_le : ∑ v ∈ S ∩ H_samp, (d.w v - 1) ≤ ∑ v ∈ H₀ ∩ D.closedIn (Qs S), (d.w v - 1) :=
      Finset.sum_le_sum_of_subset fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1,
          hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)⟩
    have hO_sum_le : ∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) ≤
        (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs S), (d.w v - 1)) +
        ∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs S)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun O hO =>
        hO_glob O hO (Qs S) hQs_qk.2.1 ((Finset.subset_union_left.trans Finset.subset_union_right).trans hQs_cov)
    have hJW_le : (Jp H₀).card + (Jp V₁).card + (W.filter (fun x => g x ∈ S)).card ≤
        (H₀ ∩ D.inNbrsSet (Qs S)).card + (V₁ ∩ D.inNbrsSet (Qs S)).card + (d.Z \ Qs S).card := by
      have hJH_Q : (Jp H₀ ∩ Qs S).card ≤ (H₀ ∩ D.inNbrsSet (Qs S)).card := by
        have hsub : (Jp H₀ ∩ Qs S).image wit ⊆ H₀ ∩ D.inNbrsSet (Qs S) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJ, hxQ⟩
          rcases Finset.mem_filter.mp hxJ with ⟨hxJ', hwx⟩
          exact Finset.mem_inter.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ').2⟩⟩⟩
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card hsub
      have hJV_Q : (Jp V₁ ∩ Qs S).card ≤ (V₁ ∩ D.inNbrsSet (Qs S)).card := by
        have hsub : (Jp V₁ ∩ Qs S).image wit ⊆ V₁ ∩ D.inNbrsSet (Qs S) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJ, hxQ⟩
          rcases Finset.mem_filter.mp hxJ with ⟨hxJ', hwx⟩
          exact Finset.mem_inter.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ').2⟩⟩⟩
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card hsub
      have hW_not_Q : W.filter (fun x => g x ∈ S) ⊆ d.Z \ Qs S := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxW, hgxS⟩
        have hxZ : x ∈ d.Z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
        refine Finset.mem_sdiff.mpr ⟨hxZ, fun hxQ => ?_⟩
        have hxNot : x ∉ S ∪ T_pre := fun hm => by
          rcases Finset.mem_union.mp hm with hxS | hxP
          · exact Finset.disjoint_left.mp hW_disj_Usamp hxW ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hxS)
          · rcases Finset.mem_union.mp hxP with hxT | hxSrc
            · exact (Finset.mem_sdiff.mp hxZ).2 (hCyc_sub_T (hTorb_sub_Cyc hxT))
            · exact (Finset.mem_sdiff.mp hxZ).2 (hSrc_sub_T hxSrc)
        have hxIS : x ∈ D.inNbrsSet (S ∪ T_pre) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨g x, Finset.mem_union_left _ hgxS, (hg_spec x hxW).2⟩⟩
        exact Finset.disjoint_left.mp hQs_ext hxQ (Finset.mem_sdiff.mpr ⟨hxIS, hxNot⟩)
      have hZ_sub : (Jp H₀ \ Qs S) ∪ (Jp V₁ \ Qs S) ∪ W.filter (fun x => g x ∈ S) ⊆ d.Z \ Qs S :=
        Finset.union_subset
          (Finset.union_subset
            (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)
            (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl))
          hW_not_Q
      have hd_HV : Disjoint (Jp H₀ \ Qs S) (Jp V₁ \ Qs S) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hd_V₁_H₀ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hd_JW : Disjoint ((Jp H₀ \ Qs S) ∪ (Jp V₁ \ Qs S)) (W.filter (fun x => g x ∈ S)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxNotJ : x ∉ J := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
          rcases Finset.mem_union.mp h1 with hH | hV
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).1
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hV).1).1
      have hZ_le := Finset.card_le_card hZ_sub
      rw [Finset.card_union_of_disjoint hd_JW, Finset.card_union_of_disjoint hd_HV] at hZ_le
      have hspH := Finset.card_sdiff_add_card_inter (Jp H₀) (Qs S)
      have hspV := Finset.card_sdiff_add_card_inter (Jp V₁) (Qs S)
      omega
    have hnat : (∑ v ∈ S ∩ H_samp, (d.w v - 1)) +
        (∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2))) +
        (d_max - 2) * Src.card +
        (Jp H₀).card + (Jp V₁).card + (W.filter (fun x => g x ∈ S)).card ≤ d.y := by omega
    exact_mod_cast hnat
  -- Average `hperS` over `μ` on `KP`!
  let prob (u : V) : ℝ := ∑ S ∈ KP, if u ∈ S then μ S else 0
  have havg_y :
      (∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v) +
      ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
      (((d_max - 2) * Src.card : ℕ) : ℝ) +
      ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
      (∑ a ∈ A_thresh, (fa a : ℝ) * prob a) ≤ (d.y : ℝ) := by
    have h1 : ∑ S ∈ KP, μ S *
        (((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
         ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
         (((d_max - 2) * Src.card : ℕ) : ℝ) +
         ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
         ((W.filter (fun x => g x ∈ S)).card : ℝ)) ≤ (d.y : ℝ) := by
      calc _ ≤ ∑ S ∈ KP, μ S * (d.y : ℝ) :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hperS S hS) (hμ_prob.1 S hS)
        _ = (∑ S ∈ KP, μ S) * (d.y : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (d.y : ℝ) := by rw [hμ_prob.2.2, one_mul]
    have hswap_H : ∑ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) =
        ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
      have hterm : ∀ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) =
          ∑ v ∈ H_samp, if v ∈ S then ((d.w v - 1 : ℕ) : ℝ) * μ S else 0 := fun S _ => by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
        have hf : H_samp.filter (fun v => v ∈ S) = S ∩ H_samp := by ext v; simp [and_comm]
        rw [hf]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [prob]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    have hswap_W : ∑ a ∈ A_thresh, (fa a : ℝ) * prob a ≤
        ∑ S ∈ KP, μ S * ((W.filter (fun x => g x ∈ S)).card : ℝ) := by
      have hle_S : ∀ S ∈ KP, (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) ≤
          ((W.filter (fun x => g x ∈ S)).card : ℝ) := fun S _ => by
        have hsub : (A_thresh.filter (fun a => a ∈ S)).biUnion (fun a => W.filter (fun x => g x = a)) ⊆
            W.filter (fun x => g x ∈ S) := fun x hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
          rcases Finset.mem_filter.mp hxa with ⟨hxW, rfl⟩
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp ha).2⟩
        have hd' : Set.PairwiseDisjoint (↑(A_thresh.filter (fun a => a ∈ S)) : Set V)
            (fun a => W.filter (fun x => g x = a)) := fun _ _ _ _ hne =>
          Finset.disjoint_left.mpr fun x h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_biUnion hd'] at hc
        rw [← Finset.sum_filter]; exact_mod_cast hc
      calc ∑ a ∈ A_thresh, (fa a : ℝ) * prob a
          = ∑ S ∈ KP, μ S * (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) := by
            have h1' : ∀ S ∈ KP, μ S * (∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) else 0) =
                ∑ a ∈ A_thresh, if a ∈ S then (fa a : ℝ) * μ S else 0 := fun S _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h1', Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [prob]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        _ ≤ ∑ S ∈ KP, μ S * ((W.filter (fun x => g x ∈ S)).card : ℝ) :=
            Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hle_S S hS) (hμ_prob.1 S hS)
    have hconst : ∑ S ∈ KP, μ S * (((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ)) =
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) := by
      rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hsplit : ∑ S ∈ KP, μ S *
        (((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ) +
         ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
         (((d_max - 2) * Src.card : ℕ) : ℝ) +
         ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
         ((W.filter (fun x => g x ∈ S)).card : ℝ)) =
        (∑ S ∈ KP, μ S * ((∑ v ∈ S ∩ H_samp, (d.w v - 1) : ℕ) : ℝ)) +
        (∑ S ∈ KP, μ S * (((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
          (((d_max - 2) * Src.card : ℕ) : ℝ) + ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ))) +
        (∑ S ∈ KP, μ S * ((W.filter (fun x => g x ∈ S)).card : ℝ)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hsplit, hswap_H, hconst] at h1
    linarith only [h1, hswap_W]
  -- Apply `htang` on `Good` and `hq_anti` on `H_samp`!
  have hGood_tang : α * (W.card : ℝ) - γ * (Good.card : ℝ) ≤ ∑ a ∈ A_thresh, (fa a : ℝ) * prob a := by
    have hpt : ∀ a ∈ Good, α * (fa a : ℝ) - γ ≤ if a ∈ A_thresh then (fa a : ℝ) * prob a else 0 := by
      intro a haGood
      have hfa_le : fa a ≤ d_max := by
        have hsub : W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun x hx =>
          D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ (hg_spec x (Finset.mem_filter.mp hx).1).2⟩
        exact (Finset.card_le_card hsub).trans (hΔ a)
      have ht := htang (fa a) hfa_le
      by_cases haT : a ∈ A_thresh
      · have hge : d_max - 3 ≤ fa a := (Finset.mem_filter.mp haT).2
        simp only [haT, ↓reduceIte]; simp only [hge, ↓reduceIte] at ht
        have hdeg : D.inDegOn Usamp a ≤ d_max - fa a := by have := hUsamp_in_A a haT; omega
        have hp : qFn (d_max - fa a) ≤ prob a :=
          (hq_anti hdeg).trans (hμ_cov a (Finset.mem_union_left _ haT))
        have hmul : (fa a : ℝ) * qFn (d_max - fa a) ≤ (fa a : ℝ) * prob a :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
        linarith
      · have hlt : ¬ d_max - 3 ≤ fa a := fun h => haT (Finset.mem_filter.mpr ⟨haGood, h⟩)
        simp only [haT, ↓reduceIte]; simp only [hlt, ↓reduceIte] at ht; exact ht
    have hsum := Finset.sum_le_sum hpt
    have hfilt : (∑ a ∈ Good, if a ∈ A_thresh then (fa a : ℝ) * prob a else 0) = ∑ a ∈ A_thresh, (fa a : ℝ) * prob a := by
      rw [← Finset.sum_filter]
      have hf : Good.filter (fun a => a ∈ A_thresh) = A_thresh := by
        ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1
      rw [hf]
    rw [hfilt] at hsum
    have hLHS : ∑ a ∈ Good, (α * (fa a : ℝ) - γ) = α * (W.card : ℝ) - γ * (Good.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum_fa,
        Finset.sum_const, nsmul_eq_mul, mul_comm (Good.card : ℝ)]
    linarith only [hsum, hLHS]
  have hH_bonus_low : (1 + γ) * ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) ≤
      ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * prob v := by
    have hrew : (1 + γ) * ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) =
        ∑ v ∈ H_samp, ((d.w v - 1 : ℕ) : ℝ) * qFn (d_max - 1 - d.w v) := by
      rw [Finset.mul_sum]
      trans (∑ v ∈ H₀, if d_max - 4 ≤ d.w v then ((d.w v - 1 : ℕ) : ℝ) * qFn (d_max - 1 - d.w v) else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [b0Bonus]; split_ifs
        · rw [mul_div_cancel₀ _ h1γ_pos.ne']
        · ring
      · rw [← Finset.sum_filter]
    rw [hrew]
    refine Finset.sum_le_sum fun v hv => ?_
    have hdeg : D.inDegOn Usamp v ≤ d_max - 1 - d.w v := by have := hUsamp_in_H v hv; omega
    have hp : qFn (d_max - 1 - d.w v) ≤ prob v :=
      (hq_anti hdeg).trans (hμ_cov v (Finset.mem_union_right _ hv))
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  -- Step 4: Combine `1 * Eq.(B) + α * Eq.(4) + γ * Eq.(3)` and split across `V₁, H₀, Cyc`!
  have hGood_card : Good.card + Bad.card = Dis₀.card := by
    have h := Finset.card_sdiff_add_card_inter Dis₀ Bad
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ Dis₀)] at h; exact h
  have hJ_split : J.card = (Jp V₁).card + (Jp H₀).card + (∑ O ∈ orbits, (Jp O).card) + (Jp Src).card := by
    have hJ_eq : J = Jp V₁ ∪ Jp H₀ ∪ Jp Cyc ∪ Jp Src := by
      ext x; simp only [Jp, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxJ
        have hwxT : wit x ∈ d.T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hwit_spec x hxJ).1).1).1
        rw [hT_eq] at hwxT
        rcases Finset.mem_union.mp hwxT with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inl (Or.inl (Or.inl ⟨hxJ, h1⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hxJ, h2⟩))
          · exact Or.inl (Or.inr ⟨hxJ, h3⟩)
        · exact Or.inr ⟨hxJ, h4⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (Jp V₁) (Jp H₀) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hd_V₁_H₀ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (Jp V₁ ∪ Jp H₀) (Jp Cyc) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with hV | hH
      · exact Finset.disjoint_left.mp hd_V₁H₀_Cyc (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2) (Finset.mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hd_V₁H₀_Cyc (Finset.mem_union_right _ (Finset.mem_filter.mp hH).2) (Finset.mem_filter.mp h2).2
    have hd3 : Disjoint (Jp V₁ ∪ Jp H₀ ∪ Jp Cyc) (Jp Src) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with h12 | hC
      · rcases Finset.mem_union.mp h12 with hV | hH
        · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2)) (Finset.mem_filter.mp h2).2
        · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hH).2)) (Finset.mem_filter.mp h2).2
      · exact Finset.disjoint_left.mp hd_V₁H₀Cyc_Src (Finset.mem_union_right _ (Finset.mem_filter.mp hC).2) (Finset.mem_filter.mp h2).2
    have hbi : Jp Cyc = orbits.biUnion Jp := by
      ext x; simp only [Jp, Cyc, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxJ, O, hO, hwx⟩ => ⟨O, hO, hxJ, hwx⟩, fun ⟨O, hO, hxJ, hwx⟩ => ⟨hxJ, O, hO, hwx⟩⟩
    have hdisj_Jp : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) Jp := fun O₁ hO₁ O₂ hO₂ hne =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp (horb_disj_raw O₁ hO₁ O₂ hO₂ hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hJ_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hbi, Finset.card_biUnion hdisj_Jp]
  have hE_split : d.E R₀ =
      (∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1)) +
      (d_max - 2) * Src.card := by
    have hV₁_z : ∑ v ∈ V₁ ∩ D.closedInOn d.F R₀, (d.w v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
    have hSrc_E : ∑ v ∈ Src ∩ D.closedInOn d.F R₀, (d.w v - 1) = (d_max - 2) * Src.card := by
      rw [Finset.inter_eq_left.mpr hSrc_cov,
        Finset.sum_congr rfl fun v hv => (show d.w v - 1 = d_max - 2 by rw [hSrc_w v hv]; omega),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 : d.D₀ R₀ = (V₁ ∩ D.closedInOn d.F R₀) ∪ (H₀ ∩ D.closedInOn d.F R₀) ∪ (Cyc ∩ D.closedInOn d.F R₀) ∪ (Src ∩ D.closedInOn d.F R₀) := by
      dsimp only [MinQKDecomp.D₀]; rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hbi : Cyc ∩ D.closedInOn d.F R₀ = orbits.biUnion (fun O => O ∩ D.closedInOn d.F R₀) := by
      ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨O, hO, hzO⟩, hzR⟩ => ⟨O, hO, hzO, hzR⟩, fun ⟨O, hO, hzO, hzR⟩ => ⟨⟨O, hO, hzO⟩, hzR⟩⟩
    dsimp only [MinQKDecomp.E]
    rw [h1, Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.sum_union (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
      hV₁_z, zero_add, hSrc_E, hbi,
      Finset.sum_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
  have hτ_split : d.τ R₀ =
      (V₁ ∩ D.inNbrsOnSet d.F R₀).card + (H₀ ∩ D.inNbrsOnSet d.F R₀).card +
      (∑ O ∈ orbits, (O ∩ D.inNbrsOnSet d.F R₀).card) + (Src ∩ D.inNbrsOnSet d.F R₀).card := by
    have h1 : d.T ∩ D.inNbrsOnSet d.F R₀ = (V₁ ∩ D.inNbrsOnSet d.F R₀) ∪ (H₀ ∩ D.inNbrsOnSet d.F R₀) ∪ (Cyc ∩ D.inNbrsOnSet d.F R₀) ∪ (Src ∩ D.inNbrsOnSet d.F R₀) := by
      rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hbi : Cyc ∩ D.inNbrsOnSet d.F R₀ = orbits.biUnion (fun O => O ∩ D.inNbrsOnSet d.F R₀) := by
      ext z; simp only [Cyc, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨O, hO, hzO⟩, hzR⟩ => ⟨O, hO, hzO, hzR⟩, fun ⟨O, hO, hzO, hzR⟩ => ⟨⟨O, hO, hzO⟩, hzR⟩⟩
    dsimp only [MinQKDecomp.τ]
    rw [h1, Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀Cyc_Src.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁H₀_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (hd_V₁_H₀.mono Finset.inter_subset_left Finset.inter_subset_left),
      hbi,
      Finset.card_biUnion fun O₁ hO₁ O₂ hO₂ hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (horb_disj_raw O₁ hO₁ O₂ hO₂ hne)]
  -- Per-orbit combined bound: `(1 + α + γ) * ((w_top - 1)*|O| - (w_top - 2)) ≤` orbit LHS!
  have hO_comb : ∀ O ∈ orbits,
      (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤
        (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) +
        (α + γ) * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
        α * ((Jp O).card : ℝ) := by
    intro O hO
    obtain ⟨hEO_ge, hcases⟩ := hO_loc O hO R₀ hR₀_qk.1 hR₀_qk.2.1 hTorb_cov
    have hJpO := hJp_le O
    have hO3 := (horbits_spec O hO).2.1
    have hOw := (horbits_spec O hO).2.2
    have hmul : (w_top - 1) * O.card = (w_top - 1) * (O.card - 1) + (w_top - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ O.card)]
    have hsub_nat : (w_top - 1) * O.card - (w_top - 2) = (w_top - 1) * (O.card - 1) + 1 := by omega
    have hτ_nn : (0 : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    rcases hcases with hfull | ⟨hτ1, hσ1⟩
    · have hE_eq : ∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) = (w_top - 1) * O.card := by
        rw [Finset.inter_eq_left.mpr hfull,
          Finset.sum_congr rfl fun v hv => by rw [hOw v hv],
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hle_E : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤
          ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by
        rw [hE_eq]; exact_mod_cast Nat.sub_le _ _
      have hJp_le_τ : ((Jp O).card : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
        exact_mod_cast (by omega : (Jp O).card ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
      nlinarith only [hle_E, hJp_le_τ, hτ_nn, hα1, hαγ]
    · by_cases hτ_eq1 : (O ∩ D.inNbrsOnSet d.F R₀).card = 1
      · have hσ_pos := hσ1 hτ_eq1
        have hJp0 : (Jp O).card = 0 := by omega
        have hE_r : (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) ≤
            ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEO_ge
        have hsub_r : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) =
            (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_nat
        rw [hτ_eq1, hJp0, hsub_r, Nat.cast_one, Nat.cast_zero]
        nlinarith only [hE_r, hα1, hαγ]
      · have hτ2 : (2 : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
        have hJp_le_τ : ((Jp O).card : ℝ) ≤ ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
          exact_mod_cast (by omega : (Jp O).card ≤ (O ∩ D.inNbrsOnSet d.F R₀).card)
        have hE_r : (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) ≤
            ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEO_ge
        have hsub_r : (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) =
            (((w_top - 1) * (O.card - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_nat
        rw [hsub_r]
        nlinarith only [hE_r, hτ2, hJp_le_τ, hα1, hαγ]
  -- Master combined budget bound divided by `(1 + γ)`:
  have hBudget :
      (∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
      ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
      ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
      ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
      (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) ≤ (d.y : ℝ) := by
    have hEq3_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) + (Dis₀.card : ℝ) + ((d.Z \ R₀).card : ℝ) ≤ (d.y : ℝ) := by
      exact_mod_cast hEq3
    have hEq4_r : (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) ≤ (J.card : ℝ) + ((d.Z \ R₀).card : ℝ) + (Bad.card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast hEq4
    have hG_r : (Good.card : ℝ) + (Bad.card : ℝ) = (Dis₀.card : ℝ) := by exact_mod_cast hGood_card
    have hcomb_raw :
        (1 + γ) * (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) +
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
        (((d_max - 2) * Src.card : ℕ) : ℝ) +
        ((Jp H₀).card : ℝ) + ((Jp V₁).card : ℝ) +
        (α + γ) * ((d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) - α * (J.card : ℝ) ≤ (1 + γ) * (d.y : ℝ) := by
      have hz_nn : (0 : ℝ) ≤ ((d.Z \ R₀).card : ℝ) := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [havg_y, hGood_tang, hH_bonus_low, hEq3_r, hEq4_r, hG_r, hα1, hαγ, hz_nn, hb_nn]
    have hEr : (d.E R₀ : ℝ) = ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
        (∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
        (((d_max - 2) * Src.card : ℕ) : ℝ) := by
      rw [hE_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hτr : (d.τ R₀ : ℝ) = ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) + ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
        (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) + ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      rw [hτ_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hJr : (J.card : ℝ) = ((Jp V₁).card : ℝ) + ((Jp H₀).card : ℝ) +
        (∑ O ∈ orbits, ((Jp O).card : ℝ)) + ((Jp Src).card : ℝ) := by
      rw [hJ_split]; simp only [Nat.cast_add, Nat.cast_sum]
    have hJpH_le : ((Jp H₀).card : ℝ) ≤ ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      have := hJp_le H₀; exact_mod_cast (by omega : (Jp H₀).card ≤ (H₀ ∩ D.inNbrsOnSet d.F R₀).card)
    have hJpV_le : ((Jp V₁).card : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      have := hJp_le V₁; exact_mod_cast (by omega : (Jp V₁).card ≤ (V₁ ∩ D.inNbrsOnSet d.F R₀).card)
    have hJpS_le : ((Jp Src).card : ℝ) ≤ ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      have := hJp_le Src; exact_mod_cast (by omega : (Jp Src).card ≤ (Src ∩ D.inNbrsOnSet d.F R₀).card)
    have hO_tot : ∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) ≤
        ((∑ O ∈ orbits, ((w_top - 1) * O.card - (w_top - 2)) : ℕ) : ℝ) +
        (α + γ) * ((∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
          (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ))) -
        α * (∑ O ∈ orbits, ((Jp O).card : ℝ)) := by
      have hsum := Finset.sum_le_sum hO_comb
      rw [Nat.cast_sum]
      have hrhs : ∑ O ∈ orbits,
          ((((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) +
            (α + γ) * (((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ)) -
            α * ((Jp O).card : ℝ)) =
          (∑ O ∈ orbits, (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
          (α + γ) * ((∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) +
            (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet d.F R₀).card : ℝ))) -
          α * (∑ O ∈ orbits, ((Jp O).card : ℝ)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hsum, hrhs]
    have hV₁_nn : (0 : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    have hSrc_τ_nn : (0 : ℝ) ≤ ((Src ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := Nat.cast_nonneg _
    have hscaled : (1 + γ) *
        ((∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
         ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
         ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
         ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
         (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v))) ≤ (1 + γ) * (d.y : ℝ) := by
      have hmul_O : (1 + γ) * ∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) =
          ∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun O _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hmul_S : (1 + γ) * (((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ)) =
          (1 + α + γ) * (((d_max - 2) * Src.card : ℕ) : ℝ) := by
        rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hmul_E : (1 + γ) * (((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ)) =
          (α + γ) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) := by
        rw [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne']
      have hdist : (1 + γ) *
          ((∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
           ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
           ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
           ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
           (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v))) =
          (∑ O ∈ orbits, (1 + α + γ) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ)) +
          (1 + α + γ) * (((d_max - 2) * Src.card : ℕ) : ℝ) +
          (α + γ) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
          (1 + γ) * ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) +
          (1 + γ) * (∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hmul_O, hmul_S, hmul_E]
      rw [hdist]
      rw [hEr, hτr, hJr] at hcomb_raw
      nlinarith only [hcomb_raw, hO_tot, hJpH_le, hJpV_le, hJpS_le, hα1, hαγ, h1γ_pos, hV₁_nn, hSrc_τ_nn]
    exact le_of_mul_le_mul_left hscaled h1γ_pos
  -- Step 5: Weighted-DAG lower bound on `H₀` (`∑_{v ∈ H₀} tResel ≤ c_E * E_{H₀} + τ_{H₀}`)!
  let M : Finset V := H₀ \ D.closedInOn d.F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet d.F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + d.w v + 2 = d_max)
  obtain ⟨N, hNM, hN_acyc, hN_exp⟩ := order_dag_expectation D M a
  have hExp_le_C : ∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) ≤ ∑ v ∈ C, a v :=
    hN_exp.trans (hEq9 N hNM hN_acyc)
  have hM_sum_nn : 0 ≤ ∑ v ∈ M, FResel d_max qFn α γ lam β (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) :=
    Finset.sum_nonneg fun v hvM =>
      hLocal (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v)
        (hH₀_w_ge2 v (Finset.mem_sdiff.mp hvM).1) (hM_deg v hvM)
  have hdeg_cancel : ∑ v ∈ M, β * ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      D.asym.sum_outDegOn_eq_sum_inDegOn M, sub_self, mul_zero]
  have htight_sum : ∑ v ∈ M, (if D.asym.inDegOn M v + d.w v + 2 = d_max then a v - 1 else 0) =
      ∑ v ∈ M_tight, (a v - 1) := by rw [← Finset.sum_filter]
  have hM_t_le : ∑ v ∈ M, tResel d_max qFn γ lam (d.w v) ≤ ∑ v ∈ C, a v + ∑ r ∈ R_K, (a r - 1) := by
    have hsplit : ∑ v ∈ M, FResel d_max qFn α γ lam β (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) =
        (∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v)) +
        (∑ v ∈ M, if D.asym.inDegOn M v + d.w v + 2 = d_max then a v - 1 else 0) -
        (∑ v ∈ M, tResel d_max qFn γ lam (d.w v)) +
        (∑ v ∈ M, β * ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ))) := by
      simp only [FResel, a, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hdeg_cancel, add_zero, htight_sum] at hM_sum_nn
    linarith only [hM_sum_nn, hExp_le_C, hEq10]
  let Hcov : Finset V := H₀ ∩ D.closedInOn d.F R₀
  let Hrem : Finset V := (H₀ \ K) ∩ D.closedInOn d.F R₀
  have hH₀_split : H₀ = Hcov ∪ M := by
    ext v; simp only [Hcov, M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd_Hcov_M : Disjoint Hcov M := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hHcov_split : Hcov = K ∪ Hrem := by
    ext v; simp only [Hcov, Hrem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hvH, hvB⟩ => if hvK : v ∈ K then Or.inl hvK else Or.inr ⟨⟨hvH, hvK⟩, hvB⟩,
      fun h => h.elim (fun hvK => ⟨hKH₀ hvK, hK_cov hvK⟩) (fun ⟨⟨hvH, _⟩, hvB⟩ => ⟨hvH, hvB⟩)⟩
  have hd_KHrem : Disjoint K Hrem := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 h1
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, hH₀_sub_F (hKH₀ hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hd_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_qk.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
  let pay (v : V) : ℝ :=
    ((α + γ) / (1 + γ)) * ((d.w v - 1 : ℕ) : ℝ) + (if v ∈ D.inNbrsOnSet d.F R₀ then 1 else 0)
  have hH₀_tRed_le : ∑ v ∈ H₀, tResel d_max qFn γ lam (d.w v) ≤ ∑ v ∈ Hcov, pay v := by
    have hpay_RK : ∀ v ∈ R_K, tResel d_max qFn γ lam (d.w v) + (a v - 1) ≤ pay v := fun v hv => by
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v (hKH₀ (Finset.mem_inter.mp hv).1); omega
      have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
      dsimp only [tResel, a, aResel, pay]; rw [hcast]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ) - 1) := by ring
      rw [heq]; split_ifs <;> linarith
    have hpay_C : ∀ v ∈ C, tResel d_max qFn γ lam (d.w v) + a v ≤ pay v := fun v hv => by
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v (hKH₀ (Finset.mem_inter.mp hv).1); omega
      have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
      have hvIn : v ∈ D.inNbrsOnSet d.F R₀ := (Finset.mem_inter.mp hv).2
      dsimp only [tResel, a, aResel, pay]; rw [hcast]; simp only [hvIn, ↓reduceIte]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) + 1 =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ)) := by ring
      linarith
    have hpay_rem : ∀ v ∈ Hrem, tResel d_max qFn γ lam (d.w v) ≤ pay v := fun v hv => by
      have hvH : v ∈ H₀ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
      have hw1 : 1 ≤ d.w v := by have := hH₀_w_ge2 v hvH; omega
      have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
      have ha1 := ha_ge1 v hvH
      dsimp only [tResel, a, aResel, pay] at ha1 ⊢; rw [hcast]
      have heq : ((α + γ) / (1 + γ)) * ((d.w v : ℝ) - 1) =
          (((d.w v : ℝ) - 1) - b0Bonus d_max qFn γ (d.w v) - lam * (d.w v : ℝ)) +
          (1 + ((α + γ) / (1 + γ) - 1) * ((d.w v : ℝ) - 1) + b0Bonus d_max qFn γ (d.w v) + lam * (d.w v : ℝ) - 1) := by ring
      rw [heq]; split_ifs <;> linarith
    rw [hH₀_split, Finset.sum_union hd_Hcov_M, hHcov_split, Finset.sum_union hd_KHrem,
      Finset.sum_union hd_KHrem, hK_split, Finset.sum_union hd_RKC, Finset.sum_union hd_RKC]
    have hRK : ∑ v ∈ R_K, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ R_K, (a v - 1) ≤ ∑ v ∈ R_K, pay v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_RK
    have hC : ∑ v ∈ C, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ C, a v ≤ ∑ v ∈ C, pay v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_C
    have hRem : ∑ v ∈ Hrem, tResel d_max qFn γ lam (d.w v) ≤ ∑ v ∈ Hrem, pay v := Finset.sum_le_sum hpay_rem
    linarith only [hM_t_le, hRK, hC, hRem]
  have hpay_eq : ∑ v ∈ Hcov, pay v ≤
      ((α + γ) / (1 + γ)) * ((∑ v ∈ H₀ ∩ D.closedInOn d.F R₀, (d.w v - 1) : ℕ) : ℝ) +
      ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
    have hsplit : ∑ v ∈ Hcov, pay v =
        ((α + γ) / (1 + γ)) * ((∑ v ∈ Hcov, (d.w v - 1) : ℕ) : ℝ) +
        ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) := by
      simp only [pay, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
    have hτ_le : ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) ≤
        ((H₀ ∩ D.inNbrsOnSet d.F R₀).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : Hcov.filter (fun v => v ∈ D.inNbrsOnSet d.F R₀) ⊆ H₀ ∩ D.inNbrsOnSet d.F R₀ := fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
      exact_mod_cast Finset.card_le_card hsub
    rw [hsplit]; linarith only [hτ_le]
  -- Step 6: Sum `tPrice` across `d.H = H₀ ⊔ Cyc ⊔ Src` and conclude `(2 - lam) * |Q| ≤ |V|`!
  have hH₀_tPrice : ∑ v ∈ H₀, tPrice lam (d.w v) =
      ∑ v ∈ H₀, tResel d_max qFn γ lam (d.w v) + ∑ v ∈ H₀, b0Bonus d_max qFn γ (d.w v) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by dsimp only [tPrice, tResel]; ring
  have hCyc_tPrice : ∑ v ∈ Cyc, tPrice lam (d.w v) ≤
      ∑ O ∈ orbits, ((1 + α + γ) / (1 + γ)) * (((w_top - 1) * O.card - (w_top - 2) : ℕ) : ℝ) := by
    rw [show Cyc = orbits.biUnion id from rfl, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_le_sum fun O hO => ?_
    have hO_eq : ∑ v ∈ O, tPrice lam (d.w v) = (O.card : ℝ) * tPrice lam w_top := by
      rw [Finset.sum_congr rfl fun v hv => by rw [(horbits_spec O hO).2.2 v hv],
        Finset.sum_const, nsmul_eq_mul]
    dsimp only [id]; rw [hO_eq]; exact hcyc_ok O.card (horbits_spec O hO).2.1
  have hSrc_tPrice : ∑ v ∈ Src, tPrice lam (d.w v) ≤
      ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) := by
    have hpt : ∀ v ∈ Src, tPrice lam (d.w v) ≤ ((1 + α + γ) / (1 + γ)) * ((d_max - 2 : ℕ) : ℝ) := fun v hv => by
      have hw := hSrc_w v hv
      have hcast1 : ((d_max - 1 : ℕ) : ℝ) - 1 = ((d_max - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d_max), Nat.cast_sub (by omega : 2 ≤ d_max)]; push_cast; ring
      have hrat : (1 : ℝ) ≤ (1 + α + γ) / (1 + γ) := by
        rw [le_div_iff₀ h1γ_pos]; linarith
      have hd2_nn : (0 : ℝ) ≤ ((d_max - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlam_nn : (0 : ℝ) ≤ lam * ((d_max - 1 : ℕ) : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
      dsimp only [tPrice]; rw [hw, hcast1]
      nlinarith only [hrat, hd2_nn, hlam_nn]
    calc ∑ v ∈ Src, tPrice lam (d.w v)
        ≤ ∑ _v ∈ Src, ((1 + α + γ) / (1 + γ)) * ((d_max - 2 : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = ((1 + α + γ) / (1 + γ)) * (((d_max - 2) * Src.card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
  have hH_t_le_y : ∑ v ∈ d.H, tPrice lam (d.w v) ≤ (d.y : ℝ) := by
    have hH_eq : d.H = H₀ ∪ Cyc ∪ Src := by
      ext v; simp only [H₀, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hv
        by_cases hs : v ∈ Src
        · exact Or.inr hs
        · by_cases hc : v ∈ Cyc
          · exact Or.inl (Or.inr hc)
          · exact Or.inl (Or.inl ⟨⟨hv, hc⟩, hs⟩)
      · rintro ((⟨⟨hv, _⟩, _⟩ | hc) | hs)
        · exact hv
        · exact hCyc_sub_H hc
        · exact hSrc_sub_H hs
    have hd_H₀_Cyc : Disjoint H₀ Cyc := Finset.disjoint_left.mpr fun v hvH₀ hvC =>
      (Finset.mem_sdiff.mp (hH₀_sub_HC hvH₀)).2 hvC
    have hd_H₀Cyc_Src : Disjoint (H₀ ∪ Cyc) Src :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff.symm, hSrc_disj_Cyc.symm⟩
    rw [hH_eq, Finset.sum_union hd_H₀Cyc_Src, Finset.sum_union hd_H₀_Cyc]
    linarith only [hH₀_tPrice, hH₀_tRed_le, hpay_eq, hCyc_tPrice, hSrc_tPrice, hBudget]
  have hH_t_ge : (d.L : ℝ) - lam * (d.Q.card : ℝ) ≤ ∑ v ∈ d.H, tPrice lam (d.w v) := by
    have hL_H : ∑ v ∈ d.H, ((d.w v : ℝ) - 1) = (d.L : ℝ) := by
      have hL_eq : d.L = ∑ v ∈ d.H, (d.w v - 1) := by
        symm
        refine Finset.sum_subset d.H_subset_T fun v hvT hvNotH => ?_
        have hlt2 : ¬ 2 ≤ d.w v := fun h2 => hvNotH (Finset.mem_filter.mpr ⟨d.T_subset_F hvT, h2⟩)
        have hw1 : 0 < d.w v := (Finset.mem_filter.mp hvT).2; omega
      rw [hL_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hvH => ?_
      have hw1 : 1 ≤ d.w v := by have := (Finset.mem_filter.mp hvH).2; omega
      rw [Nat.cast_sub hw1, Nat.cast_one]
    have hW_le_Q : ∑ v ∈ d.H, (d.w v : ℝ) ≤ (d.Q.card : ℝ) := by
      have h1 : ∑ v ∈ d.H, d.w v ≤ d.Q.card :=
        (Finset.sum_le_sum_of_subset d.H_subset_T).trans
          (d.sum_w_T.trans_le (Finset.card_le_card Finset.sdiff_subset))
      exact_mod_cast h1
    have hsplit : ∑ v ∈ d.H, tPrice lam (d.w v) =
        (∑ v ∈ d.H, ((d.w v : ℝ) - 1)) - lam * (∑ v ∈ d.H, (d.w v : ℝ)) := by
      simp only [tPrice, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hL_H]
    have hmul := mul_le_mul_of_nonneg_left hW_le_Q hlam
    linarith only [hmul]
  have hPartR : (Fintype.card V : ℝ) + (d.L : ℝ) = 2 * (d.Q.card : ℝ) + (d.y : ℝ) := by
    exact_mod_cast d.partition_eq
  linarith only [hH_t_ge, hH_t_le_y, hPartR]

/-! ### Exact Pointwise Local Price Tables for Theorems 3.1a, 3.1b, and 3.2 -/

private lemma FResel_d6_saddle :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 6 →
      0 ≤ FResel 6 kappaSaddleDeg 1 (318 / 145) (67 / 926) (1 / 8) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 4 := by omega
  interval_cases w
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
      (by intro o' h; omega)
      (by norm_num [FResel, aResel, tResel, b0Bonus, kappaSaddleDeg, pOrd])
      (by norm_num [aResel, b0Bonus, kappaSaddleDeg, pOrd]) o

private lemma FResel_d6_localPalette :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 6 →
      0 ≤ FResel 6 kappaLocalPaletteDeg 1 (20 / 9) (13 / 174) (1 / 8) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 4 := by omega
  interval_cases w
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
      (by intro o' h; omega)
      (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
      (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o

private lemma FResel_d7_localPalette :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 7 →
      0 ≤ FResel 7 kappaLocalPaletteDeg (11 / 10) (33 / 10) (1009 / 5040) (19 / 120) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 5 := by omega
  interval_cases w
  · have hi_le : i ≤ 3 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 1) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o'; norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; omega)
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
    · exact FResel_nonneg_of_threshold (o₀ := 2) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
        (by intro o' h; interval_cases o' <;> norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
        (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FResel_nonneg_of_threshold (o₀ := 0) (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
      (by intro o' h; omega)
      (by norm_num [FResel, aResel, tResel, b0Bonus, kappaLocalPaletteDeg, pOrd])
      (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg, pOrd]) o

/-- **Theorem 3.1a (`HoleRotation.Digraph` form — Unconditional `Δ⁻ ≤ 6 ⇒ 1785 q₂ ≤ 926 |V|`):**
Every finite sink-free loopless digraph `D` (arbitrary digons, unbounded out-degrees, zero
forbidden cycles) with `Δ⁻(D) ≤ 6` has a 2-QK `Q` with `1785 * Q.card ≤ 926 * Fintype.card V`
(strictly beating `10/19`, down to `926/1785 ≈ 0.51877`). -/
theorem deltaIn_le_six_q2_le_926_1785_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 1785 * Q.card ≤ 926 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := global_reselection_weighted_dag_master d (d_max := 6) (by omega) hΔ
    (qFn := kappaSaddleDeg)
    (fun k => by match k with | 0 => norm_num [kappaSaddleDeg] | 1 => norm_num [kappaSaddleDeg] | 2 => norm_num [kappaSaddleDeg] | _ + 3 => norm_num [kappaSaddleDeg])
    (fun h => kappaSaddleDeg_anti h)
    (fun U hU => inDegOn_le_three_kp_cover_saddle_16_13 D U hU)
    (α := 1) (γ := 318 / 145) (lam := 67 / 926) (β := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
    (fun fa hfa => by interval_cases fa <;> norm_num [kappaSaddleDeg])
    (fun L_O hL => by
      have hcast : ((3 * L_O - 2 : ℕ) : ℝ) = 3 * (L_O : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 3 * L_O)]; push_cast; ring
      have hLr : (3 : ℝ) ≤ (L_O : ℝ) := by exact_mod_cast hL
      dsimp only [tPrice]; rw [show 6 - 2 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, hcast]
      norm_num; linarith)
    (fun w₁ w₂ h1 h12 h2 => by
      have hw1_le : w₁ ≤ 4 := by omega
      have hw2_le : w₂ ≤ 4 := by omega
      interval_cases w₁ <;> interval_cases w₂ <;> first | omega | norm_num [aResel, b0Bonus, kappaSaddleDeg])
    (by norm_num [aResel, b0Bonus, kappaSaddleDeg])
    FResel_d6_saddle
  have hr : ((1785 * d.Q.card : ℕ) : ℝ) ≤ ((926 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Theorem 3.1a (`Coverage.Digraph` / `q₂` form — Unconditional `Δ⁻ ≤ 6 ⇒ 1785 q₂ ≤ 926 |V|`):** -/
theorem deltaIn_le_six_q2_le_926_1785 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    1785 * D.q2 ≤ 926 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_six_q2_le_926_1785_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Theorem 3.1b (`HoleRotation.Digraph` form — Off-the-Shelf `Δ⁻ ≤ 6 ⇒ 335 q₂ ≤ 174 |V|`):** -/
theorem deltaIn_le_six_q2_le_174_335_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 335 * Q.card ≤ 174 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := global_reselection_weighted_dag_master d (d_max := 6) (by omega) hΔ
    (qFn := kappaLocalPaletteDeg)
    (fun k => by match k with | 0 => norm_num [kappaLocalPaletteDeg] | 1 => norm_num [kappaLocalPaletteDeg] | 2 => norm_num [kappaLocalPaletteDeg] | _ + 3 => norm_num [kappaLocalPaletteDeg])
    (fun h => kappaLocalPaletteDeg_anti h)
    (fun U hU => inDegOn_le_three_kp_cover_seven_eighteenths D U hU)
    (α := 1) (γ := 20 / 9) (lam := 13 / 174) (β := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
    (fun fa hfa => by interval_cases fa <;> norm_num [kappaLocalPaletteDeg])
    (fun L_O hL => by
      have hcast : ((3 * L_O - 2 : ℕ) : ℝ) = 3 * (L_O : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 3 * L_O)]; push_cast; ring
      have hLr : (3 : ℝ) ≤ (L_O : ℝ) := by exact_mod_cast hL
      dsimp only [tPrice]; rw [show 6 - 2 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, hcast]
      norm_num; linarith)
    (fun w₁ w₂ h1 h12 h2 => by
      have hw1_le : w₁ ≤ 4 := by omega
      have hw2_le : w₂ ≤ 4 := by omega
      interval_cases w₁ <;> interval_cases w₂ <;> first | omega | norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
    (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
    FResel_d6_localPalette
  have hr : ((335 * d.Q.card : ℕ) : ℝ) ≤ ((174 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Theorem 3.1b (`Coverage.Digraph` / `q₂` form — `Δ⁻ ≤ 6 ⇒ 335 q₂ ≤ 174 |V|`):** -/
theorem deltaIn_le_six_q2_le_174_335 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    335 * D.q2 ≤ 174 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_six_q2_le_174_335_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Theorem 3.2 (`HoleRotation.Digraph` form — Unconditional `Δ⁻ ≤ 7 ⇒ 9071 q₂ ≤ 5040 |V|`):**
Every finite sink-free loopless digraph `D` (arbitrary digons, unbounded out-degrees, zero
forbidden cycles) with `Δ⁻(D) ≤ 7` has a 2-QK `Q` with `9071 * Q.card ≤ 5040 * Fintype.card V`
(strictly beating `9/16`, down to `5040/9071 ≈ 0.55562`). -/
theorem deltaIn_le_seven_q2_le_5040_9071_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 9071 * Q.card ≤ 5040 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := global_reselection_weighted_dag_master d (d_max := 7) (by omega) hΔ
    (qFn := kappaLocalPaletteDeg)
    (fun k => by match k with | 0 => norm_num [kappaLocalPaletteDeg] | 1 => norm_num [kappaLocalPaletteDeg] | 2 => norm_num [kappaLocalPaletteDeg] | _ + 3 => norm_num [kappaLocalPaletteDeg])
    (fun h => kappaLocalPaletteDeg_anti h)
    (fun U hU => inDegOn_le_three_kp_cover_seven_eighteenths D U hU)
    (α := 11 / 10) (γ := 33 / 10) (lam := 1009 / 5040) (β := 19 / 120)
    (by norm_num) (by norm_num) (by norm_num)
    (fun fa hfa => by interval_cases fa <;> norm_num [kappaLocalPaletteDeg])
    (fun L_O hL => by
      have hcast : ((4 * L_O - 3 : ℕ) : ℝ) = 4 * (L_O : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 4 * L_O)]; push_cast; ring
      have hLr : (3 : ℝ) ≤ (L_O : ℝ) := by exact_mod_cast hL
      dsimp only [tPrice]; rw [show 7 - 2 = 5 by rfl, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, hcast]
      norm_num; linarith)
    (fun w₁ w₂ h1 h12 h2 => by
      have hw1_le : w₁ ≤ 5 := by omega
      have hw2_le : w₂ ≤ 5 := by omega
      interval_cases w₁ <;> interval_cases w₂ <;> first | omega | norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
    (by norm_num [aResel, b0Bonus, kappaLocalPaletteDeg])
    FResel_d7_localPalette
  have hr : ((9071 * d.Q.card : ℕ) : ℝ) ≤ ((5040 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Theorem 3.2 (`Coverage.Digraph` / `q₂` form — Unconditional `Δ⁻ ≤ 7 ⇒ 9071 q₂ ≤ 5040 |V|`):** -/
theorem deltaIn_le_seven_q2_le_5040_9071 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 7) :
    9071 * D.q2 ≤ 5040 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 7 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_seven_q2_le_5040_9071_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end GlobalReselectionWeightedDAG

/-! ## Section 3: Theorem 3.3 — Zero-4CT 4-Layer Ordered Pair-Block KP Law on Planar Digraphs -/

section OrderedPairBlockPlanar

variable {V : Type*}

/-- Exact survival floor `pBlock9(d)` of the 4-layer ordered pair-block KP law on any two-fold
9-colored subdigraph `D[T]`: `(1, 223/378, 29/63, 5/12)` for `d = 0, 1, 2, ≥ 3`. -/
noncomputable def pBlock9 : ℕ → ℝ
  | 0 => 1
  | 1 => 223 / 378
  | 2 => 29 / 63
  | _ => 5 / 12

lemma pBlock9_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : pBlock9 d₂ ≤ pBlock9 d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold pBlock9; norm_num
  | 0, 2 => unfold pBlock9; norm_num
  | 0, _ + 3 => unfold pBlock9; norm_num
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold pBlock9; norm_num
  | 1, _ + 3 => unfold pBlock9; norm_num
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold pBlock9; norm_num
  | _ + 3, _ + 3 => exact le_rfl
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- Global convex tangent `69/126 - (11/252) * d ≤ pBlock9 d` for ALL `d : ℕ` (tight at `d = 2, 3`). -/
lemma pBlock9_ge_affine (d : ℕ) : (69 / 126 : ℝ) - (11 / 252 : ℝ) * (d : ℝ) ≤ pBlock9 d := by
  match d with
  | 0 => unfold pBlock9; norm_num
  | 1 => unfold pBlock9; norm_num
  | 2 => unfold pBlock9; norm_num
  | n + 3 =>
    unfold pBlock9
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast; linarith

/-- Block index `blk9 π c = (π.symm c).val / 2 ∈ {0, 1, 2, 3, 4}` for `π : Equiv.Perm (Fin 9)`. -/
def blk9 (π : Equiv.Perm (Fin 9)) (c : Fin 9) : ℕ :=
  (π.symm c).val / 2

/-- First-hit pair-block layer of vertex `v` under `π : Equiv.Perm (Fin 9)` and 2-fold 9-coloring `f`:
minimum of `blk9 π c` over `c ∈ f v` (or `4` if empty). -/
noncomputable def layer9 (π : Equiv.Perm (Fin 9)) (f : V → Finset (Fin 9)) (v : V) : ℕ :=
  if h : (f v).Nonempty then ((f v).image (blk9 π)).min' (h.image _) else 4

/-- Greedy 4-layer pair-block peeling union `K_0 = ∅`, `K_{t+1} = K_t ∪ {v ∈ V_t : N^-_T(v) ∩ K_t = ∅}`. -/
noncomputable def pairBlock9Union (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) : ℕ → Finset V
  | 0 => ∅
  | t + 1 =>
    let prev := pairBlock9Union D T f π t
    prev ∪ (T.filter (fun v => layer9 π f v = t)).filter (fun v => ∀ u ∈ prev, ¬ D.adj u v)

/-- Final 4-layer ordered pair-block KP set `pairBlock9Set = pairBlock9Union ... 4`. -/
noncomputable def pairBlock9Set (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) : Finset V :=
  pairBlock9Union D T f π 4

private lemma pairBlock9Union_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) :
    ∀ t, pairBlock9Union D T f π t ⊆ T
  | 0 => Finset.empty_subset _
  | t + 1 => Finset.union_subset (pairBlock9Union_subset D T f π t)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma pairBlock9Union_mono (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pairBlock9Union D T f π t₁ ⊆ pairBlock9Union D T f π t₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma pairBlock9Union_layer_lt (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) :
    ∀ (t : ℕ) {v : V}, v ∈ pairBlock9Union D T f π t → layer9 π f v < t
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | t + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (pairBlock9Union_layer_lt D T f π t hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

private lemma mem_pairBlock9Union_succ (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) (v : V) :
    v ∈ pairBlock9Union D T f π (t + 1) ↔
      v ∈ pairBlock9Union D T f π t ∨
      (v ∈ T ∧ layer9 π f v = t ∧ ∀ u ∈ pairBlock9Union D T f π t, ¬ D.adj u v) := by
  simp only [pairBlock9Union, Finset.mem_union, Finset.mem_filter, and_assoc]

private lemma pairBlock9Union_step_props (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9)) (π : Equiv.Perm (Fin 9)) (t : ℕ) :
    ∃ B : Finset V, pairBlock9Union D T f π (t + 1) = pairBlock9Union D T f π t ∪ B ∧
      B ⊆ T.filter (fun v => layer9 π f v = t) ∧
      ∀ u ∈ pairBlock9Union D T f π t, ∀ v ∈ B, ¬ D.adj u v :=
  ⟨_, rfl, Finset.filter_subset _ _, fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu⟩

private lemma isKernelPerfect_pairBlock9Set [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {f : V → Finset (Fin 9)}
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v))
    (π : Equiv.Perm (Fin 9)) :
    D.IsKernelPerfect (pairBlock9Set D T f π) := by
  have hcol_ind : ∀ c : Fin 9, D.IsIndep (T.filter (fun v => c ∈ f v)) := fun c u hu v hv huv =>
    Finset.disjoint_left.mp (hfadj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hlayer_kp : ∀ t < 4, D.IsKernelPerfect (T.filter (fun v => layer9 π f v = t)) := by
    intro t ht4
    let c₁ : Fin 9 := π ⟨2 * t, by omega⟩
    let c₂ : Fin 9 := π ⟨2 * t + 1, by omega⟩
    have hsub : T.filter (fun v => layer9 π f v = t) ⊆
        T.filter (fun v => c₁ ∈ f v) ∪ T.filter (fun v => c₂ ∈ f v) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvT, hlt⟩
      have hne : (f v).Nonempty := by
        by_contra hemp; simp only [layer9, hemp, ↓reduceDIte] at hlt; omega
      have hmin_eq : ((f v).image (blk9 π)).min' (hne.image _) = t := by
        simpa [layer9, hne] using hlt
      have hmem := Finset.min'_mem ((f v).image (blk9 π)) (hne.image _)
      rw [hmin_eq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨c, hcf, hdiv⟩
      unfold blk9 at hdiv
      rcases (show (π.symm c).val = 2 * t ∨ (π.symm c).val = 2 * t + 1 by omega) with h0 | h1
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
        have : c = c₁ := by
          have hs : π.symm c = ⟨2 * t, by omega⟩ := Fin.ext h0
          dsimp only [c₁]; rw [← hs, Equiv.apply_symm_apply]
        exact this ▸ hcf
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, ?_⟩)
        have : c = c₂ := by
          have hs : π.symm c = ⟨2 * t + 1, by omega⟩ := Fin.ext h1
          dsimp only [c₂]; rw [← hs, Equiv.apply_symm_apply]
        exact this ▸ hcf
    exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
  suffices ∀ t ≤ 4, D.IsKernelPerfect (pairBlock9Union D T f π t) from this 4 le_rfl
  intro t ht
  induction t with
  | zero =>
    intro U hU; simp only [pairBlock9Union] at hU; rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  | succ t ih =>
    obtain ⟨B, hEq, hBsub, hBno⟩ := pairBlock9Union_step_props D T f π t
    rw [hEq]
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
      (fun U hU => hlayer_kp t (by omega) U (hU.trans hBsub)) hBno

/-- Exact count of permutations `π : Equiv.Perm α` extending a fixed injection `e : ↥U ↪ α`:
equals `(Fintype.card α - U.card)!`. -/
private lemma card_perm_extending {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (e : ↥U ↪ α) :
    (Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = e x)).card =
      (Fintype.card α - U.card).factorial := by
  let im : Finset α := Finset.univ.image e
  have him_card : im.card = U.card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_coe]
  have hcard_c1 : Fintype.card {x : α // x ∉ U} = Fintype.card α - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard_c2 : Fintype.card {y : α // y ∉ im} = Fintype.card α - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, him_card]
  let S : Finset (Equiv.Perm α) := Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥U, π x.1 = e x)
  have hbij : Nonempty (↥S ≃ ({x : α // x ∉ U} ≃ {y : α // y ∉ im})) := by
    refine ⟨{
      toFun := fun ⟨π, hπ⟩ =>
        have hπ_ext : ∀ x : ↥U, π x.1 = e x := (Finset.mem_filter.mp hπ).2
        { toFun := fun ⟨x, hx⟩ => ⟨π x, fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
            exact hx ((π.injective (hu.symm.trans (hπ_ext u).symm)) ▸ u.2)⟩
          invFun := fun ⟨y, hy⟩ => ⟨π.symm y, fun hmem => by
            have hy_im : y ∈ im := Finset.mem_image.mpr ⟨⟨π.symm y, hmem⟩, Finset.mem_univ _,
              by rw [← hπ_ext ⟨π.symm y, hmem⟩, Equiv.apply_symm_apply]⟩
            exact hy hy_im⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
      invFun := fun σ =>
        let g : α → α := fun x => if hx : x ∈ U then e ⟨x, hx⟩ else (σ ⟨x, hx⟩).1
        have hg_inj : Function.Injective g := fun x₁ x₂ h => by
          dsimp only [g] at h
          split_ifs at h with h1 h2 h2
          · exact congrArg Subtype.val (e.injective h)
          · exfalso; exact (σ ⟨x₂, h2⟩).2 (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ (⟨x₁, h1⟩ : ↥U)))
          · exfalso; exact (σ ⟨x₁, h1⟩).2 (h.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ (⟨x₂, h2⟩ : ↥U)))
          · exact congrArg Subtype.val (σ.injective (Subtype.ext h))
        let π : Equiv.Perm α := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
        ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
          change g x.1 = e x; simp [g, x.2]⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext x
        have hπ_ext : ∀ u : ↥U, π u.1 = e u := (Finset.mem_filter.mp hπ).2
        change (if hx : x ∈ U then e ⟨x, hx⟩ else π x) = π x
        split_ifs with hx
        · exact (hπ_ext ⟨x, hx⟩).symm
        · rfl
      right_inv := fun σ => by
        ext ⟨x, hx⟩
        change (if hx' : x ∈ U then e ⟨x, hx'⟩ else (σ ⟨x, hx'⟩).1) = (σ ⟨x, hx⟩).1
        simp [hx] }⟩
  rcases hbij with ⟨eqv⟩
  have h1 : S.card = Fintype.card ({x : α // x ∉ U} ≃ {y : α // y ∉ im}) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr eqv
  have eqv_c : {x : α // x ∉ U} ≃ {y : α // y ∉ im} := Fintype.equivOfCardEq (hcard_c1.trans hcard_c2.symm)
  have h2 : Fintype.card ({x : α // x ∉ U} ≃ {y : α // y ∉ im}) =
      Fintype.card (Equiv.Perm {x : α // x ∉ U}) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eqv_c.symm)
  rw [h1, h2, Fintype.card_perm, hcard_c1]

/-- **Universal Pair-Target Permutation Count:**
For any disjoint `A, B ⊆ α` and nested target sets `R₁ ⊆ R₂ ⊆ univ`:
`#{π ∈ Perm α | (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂)} = |R₁|_↓(|A|) * (|R₂| - |A|)_↓(|B|) * (|α| - |A| - |B|)!`. -/
private lemma card_perm_maps_pair_into {α : Type*} [Fintype α] [DecidableEq α]
    {A B R₁ R₂ : Finset α} (hAB : Disjoint A B) (hR : R₁ ⊆ R₂) :
    (Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))).card =
    R₁.card.descFactorial A.card * (R₂.card - A.card).descFactorial B.card *
      (Fintype.card α - A.card - B.card).factorial := by
  let Ev := Finset.univ.filter (fun π : Equiv.Perm α => (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))
  let fibA (eA : ↥A ↪ ↥R₁) : Finset (Equiv.Perm α) :=
    Ev.filter (fun π => ∀ a : ↥A, π a.1 = (eA a).1)
  have hEv_bi : Ev = Finset.univ.biUnion fibA := by
    ext π
    simp only [Ev, fibA, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hA, hB⟩
      let eA : ↥A ↪ ↥R₁ := ⟨fun a => ⟨π a.1, hA a.1 a.2⟩,
        fun a₁ a₂ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩
      exact ⟨eA, ⟨hA, hB⟩, fun _ => rfl⟩
    · rintro ⟨_, hEv, _⟩; exact hEv
  have hdisjA : Set.PairwiseDisjoint (↑(Finset.univ : Finset (↥A ↪ ↥R₁)) : Set (↥A ↪ ↥R₁)) fibA := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    ext a
    exact (Finset.mem_filter.mp h1).2 a |>.symm.trans ((Finset.mem_filter.mp h2).2 a)
  have hfibA_card : ∀ eA : ↥A ↪ ↥R₁,
      (fibA eA).card = (R₂.card - A.card).descFactorial B.card * (Fintype.card α - A.card - B.card).factorial := by
    intro eA
    let imA : Finset α := Finset.univ.image (fun a : ↥A => (eA a).1)
    have himA_sub : imA ⊆ R₂ := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact hR (eA a).2
    have himA_card : imA.card = A.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => eA.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_coe]
    let R₂' : Finset α := R₂ \ imA
    have hR₂'_card : R₂'.card = R₂.card - A.card := by
      rw [Finset.card_sdiff_of_subset himA_sub, himA_card]
    let fibB (eB : ↥B ↪ ↥R₂') : Finset (Equiv.Perm α) :=
      Finset.univ.filter (fun π : Equiv.Perm α => (∀ a : ↥A, π a.1 = (eA a).1) ∧ (∀ b : ↥B, π b.1 = (eB b).1))
    have hfibA_bi : fibA eA = Finset.univ.biUnion fibB := by
      ext π
      simp only [fibA, Ev, fibB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hB⟩, hExtA⟩
        have hB' : ∀ b : ↥B, π b.1 ∈ R₂' := fun b =>
          Finset.mem_sdiff.mpr ⟨hB b.1 b.2, fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
            exact Finset.disjoint_left.mp hAB a.2 ((π.injective ((hExtA a).trans ha)).symm ▸ b.2)⟩
        let eB : ↥B ↪ ↥R₂' := ⟨fun b => ⟨π b.1, hB' b⟩,
          fun b₁ b₂ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩
        exact ⟨eB, hExtA, fun _ => rfl⟩
      · rintro ⟨eB, hExtA, hExtB⟩
        exact ⟨⟨fun a ha => by rw [hExtA ⟨a, ha⟩]; exact (eA ⟨a, ha⟩).2,
          fun b hb => by rw [hExtB ⟨b, hb⟩]; exact (Finset.mem_sdiff.mp (eB ⟨b, hb⟩).2).1⟩, hExtA⟩
    have hdisjB : Set.PairwiseDisjoint (↑(Finset.univ : Finset (↥B ↪ ↥R₂')) : Set (↥B ↪ ↥R₂')) fibB := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
      ext b
      exact (Finset.mem_filter.mp h1).2.2 b |>.symm.trans ((Finset.mem_filter.mp h2).2.2 b)
    have hfibB_card : ∀ eB : ↥B ↪ ↥R₂', (fibB eB).card = (Fintype.card α - A.card - B.card).factorial := by
      intro eB
      let eAB : ↥(A ∪ B) ↪ α :=
        ⟨fun x => if hx : x.1 ∈ A then (eA ⟨x.1, hx⟩).1
          else (eB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩).1,
         fun x₁ x₂ h => by
          dsimp only at h
          split_ifs at h with h1 h2 h2
          · have heq : (⟨x₁.1, h1⟩ : ↥A) = ⟨x₂.1, h2⟩ := eA.injective (Subtype.ext h)
            exact Subtype.ext (congrArg (Subtype.val : ↥A → α) heq)
          · exfalso
            have hm := (Finset.mem_sdiff.mp (eB ⟨x₂.1, (Finset.mem_union.mp x₂.2).resolve_left h2⟩).2).2
            exact hm (h ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₁.1, h1⟩ : ↥A)))
          · exfalso
            have hm := (Finset.mem_sdiff.mp (eB ⟨x₁.1, (Finset.mem_union.mp x₁.2).resolve_left h1⟩).2).2
            exact hm (h.symm ▸ Finset.mem_image_of_mem (fun a : ↥A => (eA a).1) (Finset.mem_univ (⟨x₂.1, h2⟩ : ↥A)))
          · have heq : (⟨x₁.1, (Finset.mem_union.mp x₁.2).resolve_left h1⟩ : ↥B) =
                ⟨x₂.1, (Finset.mem_union.mp x₂.2).resolve_left h2⟩ := eB.injective (Subtype.ext h)
            exact Subtype.ext (congrArg (Subtype.val : ↥B → α) heq)⟩
      have hEq_filt : fibB eB = Finset.univ.filter (fun π : Equiv.Perm α => ∀ x : ↥(A ∪ B), π x.1 = eAB x) := by
        ext π; simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hA, hB⟩ ⟨x, hx⟩
          change π x = if hxA : x ∈ A then (eA ⟨x, hxA⟩).1 else (eB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩).1
          by_cases hxA : x ∈ A
          · simp [hxA, hA ⟨x, hxA⟩]
          · simp [hxA, hB ⟨x, (Finset.mem_union.mp hx).resolve_left hxA⟩]
        · intro hall
          refine ⟨fun a => ?_, fun b => ?_⟩
          · have h := hall ⟨a.1, Finset.mem_union_left B a.2⟩
            change π a.1 = if hxA : a.1 ∈ A then (eA ⟨a.1, hxA⟩).1
              else (eB ⟨a.1, (Finset.mem_union.mp (Finset.mem_union_left B a.2)).resolve_left hxA⟩).1 at h
            simpa [a.2] using h
          · have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
            have h := hall ⟨b.1, Finset.mem_union_right A b.2⟩
            change π b.1 = if hxA : b.1 ∈ A then (eA ⟨b.1, hxA⟩).1
              else (eB ⟨b.1, (Finset.mem_union.mp (Finset.mem_union_right A b.2)).resolve_left hxA⟩).1 at h
            simpa [hbNotA] using h
      rw [hEq_filt, card_perm_extending (A ∪ B) eAB, Finset.card_union_of_disjoint hAB, Nat.sub_add_eq]
    rw [hfibA_bi, Finset.card_biUnion hdisjB, Finset.sum_congr rfl fun eB _ => hfibB_card eB,
      Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      hR₂'_card, smul_eq_mul]
  change Ev.card = _
  rw [hEv_bi, Finset.card_biUnion hdisjA, Finset.sum_congr rfl fun eA _ => hfibA_card eA,
    Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    smul_eq_mul, mul_assoc]

/-- Exact symmetry rewrite for `π.symm` via involution `Equiv.symm` on `Equiv.Perm α`. -/
private lemma card_perm_symm_maps_pair_into {α : Type*} [Fintype α] [DecidableEq α]
    {A B R₁ R₂ : Finset α} (hAB : Disjoint A B) (hR : R₁ ⊆ R₂) :
    (Finset.univ.filter (fun π : Equiv.Perm α =>
      (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))).card =
    R₁.card.descFactorial A.card * (R₂.card - A.card).descFactorial B.card *
      (Fintype.card α - A.card - B.card).factorial := by
  let S₁ := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  let S₂ := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ a ∈ A, π a ∈ R₁) ∧ (∀ b ∈ B, π b ∈ R₂))
  have himg : S₁.image Equiv.symm = S₂ := by
    ext σ; simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨π, hπ, heq⟩ => heq ▸ hπ,
      fun hσ => ⟨σ.symm, by simpa only [Equiv.symm_symm] using hσ, Equiv.symm_symm σ⟩⟩
  have hinj : Function.Injective (Equiv.symm : Equiv.Perm α → Equiv.Perm α) :=
    Equiv.symm_bijective.injective
  have hc : S₁.card = S₂.card := by rw [← himg, Finset.card_image_of_injective _ hinj]
  exact hc.trans (card_perm_maps_pair_into hAB hR)

/-- Polymorphic layer-winning count: permutations `π` sending `A ⊆ R₂`, `B ⊆ R₂`, and NOT `A ⊆ R₁`.
Abstracting over `α` and `[DecidablePred P]` avoids concrete `Fin 9` `whnf` reductions. -/
private lemma card_perm_symm_win_pair {α : Type*} [Fintype α] [DecidableEq α]
    {A B R₁ R₂ : Finset α} (hAB : Disjoint A B) (hR : R₁ ⊆ R₂)
    (P : Equiv.Perm α → Prop) [DecidablePred P]
    (hP : ∀ π, P π ↔ (∀ a ∈ A, π.symm a ∈ R₂) ∧ (∀ b ∈ B, π.symm b ∈ R₂) ∧ ¬ (∀ a ∈ A, π.symm a ∈ R₁)) :
    (Finset.univ.filter P).card =
      (R₂.card.descFactorial A.card - R₁.card.descFactorial A.card) *
        (R₂.card - A.card).descFactorial B.card * (Fintype.card α - A.card - B.card).factorial := by
  let All := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ a ∈ A, π.symm a ∈ R₂) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  let Skip := Finset.univ.filter (fun π : Equiv.Perm α =>
    (∀ a ∈ A, π.symm a ∈ R₁) ∧ (∀ b ∈ B, π.symm b ∈ R₂))
  have hSkip_sub : Skip ⊆ All := fun π hπ => by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => hR (h1 a ha), h2⟩
  have hEq : Finset.univ.filter P = All \ Skip := by
    ext π; simp only [All, Skip, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hP]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun ⟨h1', _⟩ => h3 h1'⟩,
      fun ⟨⟨h1, h2⟩, hn⟩ => ⟨h1, h2, fun h1' => hn ⟨h1', h2⟩⟩⟩
  have hAll_c := card_perm_symm_maps_pair_into hAB (Finset.Subset.refl R₂)
  have hSkip_c := card_perm_symm_maps_pair_into hAB hR
  rw [hEq, Finset.card_sdiff_of_subset hSkip_sub]
  change All.card - Skip.card = _
  rw [show All.card = _ from (congrArg Finset.card (by ext π; simp [All])).trans hAll_c,
    show Skip.card = _ from (congrArg Finset.card (by ext π; simp [Skip])).trans hSkip_c,
    ← Nat.sub_mul, ← Nat.sub_mul]

/-- **Theorem 3.3 (Part 1 — `twoFoldNine_orderedPairBlock_kp`):**
For ANY finite digraph `D` (arbitrary digons!) and subset `T` equipped with a two-fold 9-coloring
`f : V → Finset (Fin 9)`, the uniform ordered 4-pair block peeling law `pairBlock9Set` over
`Equiv.Perm (Fin 9)` certifies:
1. `HasKPCoverProbFn D T (fun v => pBlock9 (D.inDegOn T v))` with exact survival
   `(1, 223/378, 29/63, 5/12)` for `d = 0, 1, 2, ≥ 3`;
2. Global affine floor `∀ d : ℕ, 69/126 - (11/252) * d ≤ pBlock9 d`. -/
theorem twoFoldNine_orderedPairBlock_kp [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v)) :
    HasKPCoverProbFn D T (fun v => pBlock9 (D.inDegOn T v)) ∧
    (∀ d : ℕ, (69 / 126 : ℝ) - (11 / 252 : ℝ) * (d : ℝ) ≤ pBlock9 d) := by
  refine ⟨?_, pBlock9_ge_affine⟩
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let G (π : Equiv.Perm (Fin 9)) : Finset V := pairBlock9Set D T f π
  have hG_mem : ∀ π, G π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (pairBlock9Union_subset D T f π 4),
      isKernelPerfect_pairBlock9Set D T hfadj π⟩
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 9))).card = 362880 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  let μ : Finset V → ℝ := fun K =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => G π = K)).card : ℝ) / 362880
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have h1 : Finset.univ.filter (fun π => G π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hK (hG_mem π)
      simp [μ, h1]
    · have hsum : ∑ K ∈ KP, (Finset.univ.filter (fun π => G π = K)).card = 362880 := by
        rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hbi : KP.biUnion (fun K => Finset.univ.filter (fun π => G π = K)) = Finset.univ := by
          ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨G π, hG_mem π, rfl⟩
        rw [hbi, hcard_perm]
      dsimp only [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hsum]; norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  let Nv : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ G π)).card
  have hcov_eq : ∑ K ∈ KP, (if v ∈ K then μ K else 0) = (Nv : ℝ) / 362880 := by
    have hev : ∑ K ∈ KP.filter (fun K => v ∈ K), (Finset.univ.filter (fun π => G π = K)).card = Nv := by
      rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨K, ⟨_, hvK⟩, hGK⟩ => hGK ▸ hvK, fun hvG => ⟨G π, ⟨hG_mem π, hvG⟩, rfl⟩⟩
    rw [← Finset.sum_filter]; dsimp only [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hev]
  rw [hcov_eq]
  let A : Finset (Fin 9) := f v
  have hA2 : A.card = 2 := hf2 v hvT
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let B : Finset (Fin 9) := (D.inNbrsOn T v).biUnion f
  have hAB : Disjoint A B := Finset.disjoint_right.mpr fun c hcB hcA => by
    rcases Finset.mem_biUnion.mp hcB with ⟨u, hu, hcu⟩
    exact Finset.disjoint_left.mp (hfadj u (D.mem_inNbrsOn.mp hu).1 v hvT (D.mem_inNbrsOn.mp hu).2) hcu hcA
  have hB_le : B.card ≤ 2 * D.inDegOn T v := by
    calc B.card ≤ ∑ u ∈ D.inNbrsOn T v, (f u).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ D.inNbrsOn T v, 2 := Finset.sum_congr rfl fun u hu => hf2 u (D.mem_inNbrsOn.mp hu).1
      _ = 2 * D.inDegOn T v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  -- Layer-`t` winning event for any superset `B' ⊇ B` disjoint from `A` (`t ∈ {0, 1, 2, 3}`):
  let R (t : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => 2 * t ≤ i.val)
  have hR_sub : ∀ t : ℕ, R (t + 1) ⊆ R t := fun t i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hR_card : ∀ t ≤ 4, (R t).card = 9 - 2 * t := fun t ht => by
    interval_cases t <;> decide
  let Win (B' : Finset (Fin 9)) (t : ℕ) : Finset (Equiv.Perm (Fin 9)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin 9) =>
      (∀ c ∈ A, π.symm c ∈ R t) ∧ (∀ c ∈ B', π.symm c ∈ R t) ∧ ¬ (∀ c ∈ A, π.symm c ∈ R (t + 1)))
  have hWin_layer : ∀ {B' : Finset (Fin 9)} {t : ℕ} {π : Equiv.Perm (Fin 9)},
      π ∈ Win B' t → layer9 π f v = t := by
    intro B' t π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hAt, _, hnotA1⟩
    have hfv_ne : (f v).Nonempty := hA_ne
    simp only [layer9, hfv_ne, ↓reduceDIte]
    apply le_antisymm
    · push Not at hnotA1
      rcases hnotA1 with ⟨c, hcA, hcNot⟩
      have hlt : (π.symm c).val < 2 * (t + 1) := by
        have := (Finset.mem_filter.mp (hAt c hcA)).2
        by_contra hge; exact hcNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hblk_le : blk9 π c ≤ t := by unfold blk9; omega
      exact (Finset.min'_le ((f v).image (blk9 π)) _ (Finset.mem_image_of_mem (blk9 π) hcA)).trans hblk_le
    · refine Finset.le_min' ((f v).image (blk9 π)) _ _ fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨c, hcA, rfl⟩
      have := (Finset.mem_filter.mp (hAt c hcA)).2
      unfold blk9; omega
  have hWin_sub_G : ∀ {B' : Finset (Fin 9)} {t : ℕ}, B ⊆ B' → t < 4 →
      Win B' t ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ G π) := by
    intro B' t hBB' ht4 π hπ
    have hlay : layer9 π f v = t := hWin_layer hπ
    have hBt : ∀ c ∈ B', π.symm c ∈ R t := (Finset.mem_filter.mp hπ).2.2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
    apply pairBlock9Union_mono D T f π (show t + 1 ≤ 4 by omega)
    rw [mem_pairBlock9Union_succ]
    refine Or.inr ⟨hvT, hlay, fun u huPrev huv => ?_⟩
    have huT : u ∈ T := pairBlock9Union_subset D T f π t huPrev
    have hlay_u : layer9 π f u < t := pairBlock9Union_layer_lt D T f π t huPrev
    have hfu_ne : (f u).Nonempty := Finset.card_pos.mp (by rw [hf2 u huT]; omega)
    have hmin_mem := Finset.min'_mem ((f u).image (blk9 π)) (hfu_ne.image _)
    rcases Finset.mem_image.mp hmin_mem with ⟨c, hcu, hc_eq⟩
    have hcB' : c ∈ B' := hBB' (Finset.mem_biUnion.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, hcu⟩)
    have hc_ge : 2 * t ≤ (π.symm c).val := (Finset.mem_filter.mp (hBt c hcB')).2
    have hblk_ge : t ≤ blk9 π c := by unfold blk9; omega
    have hlay_eq : layer9 π f u = blk9 π c := by
      simp only [layer9, hfu_ne, ↓reduceDIte]; exact hc_eq.symm
    omega
  have hWin_disj : ∀ {B' : Finset (Fin 9)} {t₁ t₂ : ℕ}, t₁ ≠ t₂ → Disjoint (Win B' t₁) (Win B' t₂) :=
    fun hne => Finset.disjoint_left.mpr fun π h1 h2 => hne ((hWin_layer h1).symm.trans (hWin_layer h2))
  have hWin_card : ∀ {B' : Finset (Fin 9)} {t : ℕ}, Disjoint A B' → t ≤ 3 →
      (Win B' t).card =
        ((9 - 2 * t).descFactorial 2 - (7 - 2 * t).descFactorial 2) *
          (7 - 2 * t).descFactorial B'.card * (7 - B'.card).factorial := by
    intro B' t hAB' ht3
    have hc := card_perm_symm_win_pair hAB' (hR_sub t)
      (fun π : Equiv.Perm (Fin 9) =>
        (∀ c ∈ A, π.symm c ∈ R t) ∧ (∀ c ∈ B', π.symm c ∈ R t) ∧ ¬ (∀ c ∈ A, π.symm c ∈ R (t + 1)))
      (fun _ => Iff.rfl)
    rw [Fintype.card_fin, hA2, hR_card t (by omega), hR_card (t + 1) (by omega),
      show 9 - 2 * (t + 1) = 7 - 2 * t by omega,
      show 9 - 2 * t - 2 = 7 - 2 * t by omega,
      show 9 - 2 - B'.card = 7 - B'.card by omega] at hc
    exact hc
  -- Helper: enlarge `B` (disjoint from `A`, `|B| ≤ m ≤ 7`) to an exact `m`-element superset `B'` disjoint from `A`.
  have hex_sup : ∀ m : ℕ, B.card ≤ m → m ≤ 7 → ∃ B' : Finset (Fin 9), B ⊆ B' ∧ Disjoint A B' ∧ B'.card = m := by
    intro m hBm hm7
    have hB_sub_c : B ⊆ Finset.univ \ A := fun c hc =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, Finset.disjoint_right.mp hAB hc⟩
    have hc_card : ((Finset.univ \ A) \ B).card = 7 - B.card := by
      rw [Finset.card_sdiff_of_subset hB_sub_c, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, hA2]
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (by omega : m - B.card ≤ ((Finset.univ \ A) \ B).card)
    refine ⟨B ∪ E, Finset.subset_union_left, ?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr ⟨hAB, Finset.disjoint_right.mpr fun c hc =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hE_sub hc)).1).2⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_right.mpr fun c hc => (Finset.mem_sdiff.mp (hE_sub hc)).2),
        hE_card]; omega
  -- Case split on `d = D.inDegOn T v`: `0`, `1`, `2`, `≥ 3`!
  change pBlock9 (D.inDegOn T v) ≤ (Nv : ℝ) / 362880
  match hd : D.inDegOn T v with
  | 0 =>
    -- Every `π` places `v ∈ G π` (since `layer9 π f v ≤ 3` and `v` has no in-neighbors in `T`).
    have hall : Finset.univ.filter (fun π : Equiv.Perm (Fin 9) => v ∈ G π) = Finset.univ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hlay_le3 : layer9 π f v ≤ 3 := by
        have hfv_ne : (f v).Nonempty := hA_ne
        simp only [layer9, hfv_ne, ↓reduceDIte]
        obtain ⟨c₁, c₂, hne, hAeq⟩ := Finset.card_eq_two.mp hA2
        have hnot_both : ¬ ((π.symm c₁).val = 8 ∧ (π.symm c₂).val = 8) := fun ⟨h1, h2⟩ =>
          hne (π.symm.injective (Fin.ext (h1.trans h2.symm)))
        by_cases h1 : (π.symm c₁).val < 8
        · exact (Finset.min'_le ((f v).image (blk9 π)) _ (Finset.mem_image_of_mem (blk9 π)
            (hAeq ▸ Finset.mem_insert_self c₁ _))).trans (by change (π.symm c₁).val / 2 ≤ 3; omega)
        · have h2 : (π.symm c₂).val < 8 := by have := (π.symm c₁).isLt; have := (π.symm c₂).isLt; omega
          exact (Finset.min'_le ((f v).image (blk9 π)) _ (Finset.mem_image_of_mem (blk9 π)
            (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)))).trans
            (by change (π.symm c₂).val / 2 ≤ 3; omega)
      apply pairBlock9Union_mono D T f π (show layer9 π f v + 1 ≤ 4 by omega)
      rw [mem_pairBlock9Union_succ]
      refine Or.inr ⟨hvT, rfl, fun u hu huv => ?_⟩
      have huIn : u ∈ D.inNbrsOn T v := D.mem_inNbrsOn.mpr ⟨pairBlock9Union_subset D T f π _ hu, huv⟩
      have h0 : (D.inNbrsOn T v).card = 0 := hd
      exact absurd (Finset.card_pos.mpr ⟨u, huIn⟩) (by omega)
    have hNv : Nv = 362880 := by dsimp only [Nv]; rw [hall, hcard_perm]
    rw [hNv]; unfold pBlock9; norm_num
  | 1 =>
    -- `|B| ≤ 2`: sum disjoint layers `t = 0, 1, 2` ⇒ `Nv ≥ 214080` (`214080 / 362880 = 223 / 378`)!
    obtain ⟨B', hBB', hAB', hB'2⟩ := hex_sup 2 (by omega) (by omega)
    have hsub : Win B' 0 ∪ Win B' 1 ∪ Win B' 2 ⊆ Finset.univ.filter (fun π => v ∈ G π) :=
      Finset.union_subset (Finset.union_subset (hWin_sub_G hBB' (by omega)) (hWin_sub_G hBB' (by omega)))
        (hWin_sub_G hBB' (by omega))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hWin_disj (by decide), hWin_disj (by decide)⟩),
      Finset.card_union_of_disjoint (hWin_disj (by decide)),
      hWin_card hAB' (by omega), hWin_card hAB' (by omega), hWin_card hAB' (by omega), hB'2] at hle
    have h214080 : 214080 ≤ Nv := by
      have hcalc : ((9 - 2 * 0).descFactorial 2 - (7 - 2 * 0).descFactorial 2) * (7 - 2 * 0).descFactorial 2 * (7 - 2).factorial +
          ((9 - 2 * 1).descFactorial 2 - (7 - 2 * 1).descFactorial 2) * (7 - 2 * 1).descFactorial 2 * (7 - 2).factorial +
          ((9 - 2 * 2).descFactorial 2 - (7 - 2 * 2).descFactorial 2) * (7 - 2 * 2).descFactorial 2 * (7 - 2).factorial = 214080 := by
        decide
      exact hcalc ▸ hle
    have hNvr : (214080 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast h214080
    change (223 / 378 : ℝ) ≤ (Nv : ℝ) / 362880; linarith
  | 2 =>
    -- `|B| ≤ 4`: sum disjoint layers `t = 0, 1` ⇒ `Nv ≥ 167040` (`167040 / 362880 = 29 / 63`)!
    obtain ⟨B', hBB', hAB', hB'4⟩ := hex_sup 4 (by omega) (by omega)
    have hsub : Win B' 0 ∪ Win B' 1 ⊆ Finset.univ.filter (fun π => v ∈ G π) :=
      Finset.union_subset (hWin_sub_G hBB' (by omega)) (hWin_sub_G hBB' (by omega))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (hWin_disj (by decide)),
      hWin_card hAB' (by omega), hWin_card hAB' (by omega), hB'4] at hle
    have h167040 : 167040 ≤ Nv := by
      have hcalc : ((9 - 2 * 0).descFactorial 2 - (7 - 2 * 0).descFactorial 2) * (7 - 2 * 0).descFactorial 4 * (7 - 4).factorial +
          ((9 - 2 * 1).descFactorial 2 - (7 - 2 * 1).descFactorial 2) * (7 - 2 * 1).descFactorial 4 * (7 - 4).factorial = 167040 := by
        decide
      exact hcalc ▸ hle
    have hNvr : (167040 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast h167040
    change (29 / 63 : ℝ) ≤ (Nv : ℝ) / 362880; linarith
  | _ + 3 =>
    -- Layer `t = 0` alone (with `B' = ∅` since `R 0 = univ`!) gives `Nv ≥ 151200` (`151200 / 362880 = 5 / 12`)!
    have hsub : Win ∅ 0 ⊆ Finset.univ.filter (fun π => v ∈ G π) := by
      intro π hπ
      have hlay : layer9 π f v = 0 := hWin_layer hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
      apply pairBlock9Union_mono D T f π (show 1 ≤ 4 by omega)
      rw [mem_pairBlock9Union_succ]
      refine Or.inr ⟨hvT, hlay, fun u hu => False.elim (Finset.notMem_empty _ hu)⟩
    have hle := Finset.card_le_card hsub
    rw [hWin_card (Finset.disjoint_empty_right A) (by omega), Finset.card_empty] at hle
    have h151200 : 151200 ≤ Nv := by
      have hcalc : ((9 - 2 * 0).descFactorial 2 - (7 - 2 * 0).descFactorial 2) * (7 - 2 * 0).descFactorial 0 * (7 - 0).factorial = 151200 := by
        decide
      exact hcalc ▸ hle
    have hNvr : (151200 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast h151200
    change (5 / 12 : ℝ) ≤ (Nv : ℝ) / 362880; linarith

private theorem weighted_qk_of_hasQKLoadLe [Fintype V] (D : HoleRotation.Digraph V) {θ : ℝ}
    (h : HasQKLoadLe D θ) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v ∈ Q, w v ≤ θ * ∑ v : V, w v := by
  rcases h with ⟨μ, hprob, hmarg⟩
  exact BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw

private theorem twoFoldNine_deltaIn_le_three_hasQKLoadLe [Fintype V]
    (D : HoleRotation.Digraph V) (f : V → Finset (Fin 9))
    (hf2 : ∀ v : V, (f v).card = 2)
    (hfadj : ∀ u v : V, D.adj u v → Disjoint (f u) (f v))
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 3) :
    HasQKLoadLe D (34 / 63 : ℝ) := by
  have h1 : (34 / 63 : ℝ) = 1 - (29 / 63 : ℝ) := by norm_num
  rw [h1]
  refine kp_cover_exit_vQK_dist D hsf (by norm_num : (29 / 63 : ℝ) ≤ 1 / 2)
    (fun S hS ex hex => ?_)
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_in2 : ∀ y ∈ T, D.inDegOn T y ≤ 2 := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub_in : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huT
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
    have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub_in
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy := hΔ (ex s)
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔy
    unfold HoleRotation.Digraph.inNbrs at hcard
    unfold HoleRotation.Digraph.inDegOn; omega
  have hkp := (twoFoldNine_orderedPairBlock_kp D T f (fun v _ => hf2 v)
    (fun u _ v _ huv => hfadj u v huv)).1
  exact hasKPCoverProbFn_mono hkp fun y hy => pBlock9_anti (hT_in2 y hy)

private theorem twoFoldNine_deltaIn_le_two_indep_trace [Fintype V]
    (D : HoleRotation.Digraph V) (f : V → Finset (Fin 9))
    (hf2 : ∀ v : V, (f v).card = 2)
    (hfadj : ∀ u v : V, D.adj u v → Disjoint (f u) (f v))
    (hΔ : ∀ v : V, D.inDeg v ≤ 2)
    (S : Finset V) (hS : D.IsIndep S)
    (ex : V → V) (hex : ∀ v : V, D.adj v (ex v)) :
    HasKPCoverProb D (S.image ex) (223 / 378 : ℝ) ∧
    ∃ ν : Finset V → ℝ,
      HoleRotation.Digraph.IsProbDist (D.qkFinset 2) ν ∧
      ∀ s ∈ S, ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) ≤ 155 / 378 := by
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_in1 : ∀ y ∈ T, D.inDegOn T y ≤ 1 := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub_in : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huT
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
    have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub_in
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy := hΔ (ex s)
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔy
    unfold HoleRotation.Digraph.inNbrs at hcard
    unfold HoleRotation.Digraph.inDegOn; omega
  have hkpT : HasKPCoverProb D T (223 / 378 : ℝ) := by
    have hkp := (twoFoldNine_orderedPairBlock_kp D T f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj u v huv)).1
    exact hasKPCoverProbFn_mono hkp fun y hy => pBlock9_anti (hT_in1 y hy)
  refine ⟨hkpT, ?_⟩
  rcases hkpT with ⟨ρ, hρ_prob, hρ_cov⟩
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hex_Q : ∀ K : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      (K ∈ KP → Disjoint Q (D.inNbrsSet K \ K)) := fun K => by
    by_cases hK : K ∈ KP
    · obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma K (Finset.mem_filter.mp hK).2
      exact ⟨Q, hQ, fun _ => hdisj⟩
    · obtain ⟨Q, hQ, _⟩ := IndegreeFive.exists_min_qk D
      exact ⟨Q, hQ, fun h => False.elim (hK h)⟩
  choose Qof hQof_qk hQof_disj using hex_Q
  let ν : Finset V → ℝ := fun Q => ∑ K ∈ KP.filter (fun K => Qof K = Q), ρ K
  have hν_prob : HoleRotation.Digraph.IsProbDist (D.qkFinset 2) ν := by
    refine ⟨fun Q _ => Finset.sum_nonneg fun K hK => hρ_prob.1 K (Finset.filter_subset _ KP hK),
      fun Q hQ => ?_, ?_⟩
    · have hemp : KP.filter (fun K => Qof K = Q) = ∅ := by
        ext K; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hQ (D.mem_qkFinset.mpr (hEq ▸ hQof_qk K))
      simp [ν, hemp]
    · have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2) : Set (Finset V))
          (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
        Finset.disjoint_left.mpr fun K h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpart : (D.qkFinset 2).biUnion (fun Q => KP.filter (fun K => Qof K = Q)) = KP := by
        ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hK, _⟩ => hK, fun hK => ⟨Qof K, D.mem_qkFinset.mpr (hQof_qk K), hK, rfl⟩⟩
      rw [← Finset.sum_biUnion hdisj, hpart, hρ_prob.2.2]
  refine ⟨ν, hν_prob, fun s hsS => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
      ∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K := by
    rw [← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)) : Set (Finset V))
        (fun Q => KP.filter (fun K => Qof K = Q)) := fun Q₁ _ Q₂ _ hne =>
      Finset.disjoint_left.mpr fun K h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => KP.filter (fun K => Qof K = Q)) = KP.filter (fun K => s ∈ Qof K) := by
      ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hsQ⟩, hK, hEq⟩ => ⟨hK, hEq.symm ▸ hsQ⟩,
        fun ⟨hK, hsQ⟩ => ⟨Qof K, ⟨D.mem_qkFinset.mpr (hQof_qk K), hsQ⟩, hK, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj, hpart]
  have hdisj_K : Disjoint (KP.filter (fun K => s ∈ Qof K)) (KP.filter (fun K => ex s ∈ K)) := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hK, hsQ⟩
    have hexK : ex s ∈ K := (Finset.mem_filter.mp h2).2
    have hKT : K ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hs_notK : s ∉ K := fun h => Finset.disjoint_left.mp hdisj_ST hsS (hKT h)
    have hs_diff : s ∈ D.inNbrsSet K \ K :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hexK, hex s⟩⟩, hs_notK⟩
    exact Finset.disjoint_left.mp (hQof_disj K hK) hsQ hs_diff
  have hsum_le1 : (∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K) +
      (∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K) ≤ 1 := by
    rw [← Finset.sum_union hdisj_K, ← hρ_prob.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ KP) (Finset.filter_subset _ KP))
      (fun K hK _ => hρ_prob.1 K hK)
  have hcov_s : (223 / 378 : ℝ) ≤ ∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K := by
    rw [Finset.sum_filter]; exact hρ_cov (ex s) (Finset.mem_image_of_mem ex hsS)
  rw [hload_eq]; linarith

private theorem twoFoldNine_deltaIn_le_two_hasQKLoadLe [Fintype V]
    (D : HoleRotation.Digraph V) (f : V → Finset (Fin 9))
    (hf2 : ∀ v : V, (f v).card = 2)
    (hfadj : ∀ u v : V, D.adj u v → Disjoint (f u) (f v))
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 2) :
    HasQKLoadLe D (1 / 2 : ℝ) := by
  have h1 : (1 / 2 : ℝ) = 1 - (1 / 2 : ℝ) := by norm_num
  rw [h1]
  refine kp_cover_exit_vQK_dist D hsf le_rfl (fun S hS ex hex => ?_)
  have h223 := (twoFoldNine_deltaIn_le_two_indep_trace D f hf2 hfadj hΔ S hS ex hex).1
  exact hasKPCoverProbFn_mono h223 (fun _ _ => by norm_num)

/-- **Theorem 3.3 (Part 2 — Zero-4CT Planar `Δ⁻ ≤ 3 ⇒ v_QK ≤ 34/63 < 5/9 < 7/12`):**
For EVERY finite sink-free loopless digraph `G` (arbitrary digons!) with `Δ⁻(G) ≤ 3` whose
underlying simple graph embeds into a finite planar combinatorial map `M : PlanarDuality.CombMap Dart`
(ZERO Four-Color Theorem assumptions!):
1. `HasQKLoadLe (covToHR G) (34 / 63 : ℝ)` (strictly `< 5/9 < 7/12`),
2. `63 * G.q2 ≤ 34 * Fintype.card M.Vertex`,
3. Weighted QK bound: `∀ w ≥ 0, ∃ Q, (covToHR G).IsQuasiKernel 2 Q ∧ 63 * ∑ v ∈ Q, w v ≤ 34 * ∑ v, w v`,
4. `DPCG.vQK (covToDPCG G) 2 ≤ 34 / 63`. -/
theorem planar_deltaIn_le_three_vQK_le_34_63 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree) (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 3) :
    HasQKLoadLe (covToHR G) (34 / 63 : ℝ) ∧
    63 * G.q2 ≤ 34 * Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        63 * ∑ v ∈ Q, w v ≤ 34 * ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 34 / 63) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 3 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR G) (34 / 63 : ℝ) :=
    twoFoldNine_deltaIn_le_three_hasQKLoadLe (covToHR G) f hf2
      (fun u v huv => hfadj u v (hsub u v huv)) hsf hΔ_hr
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist G hload
    have hq63 : (63 * G.q2 : ℝ) ≤ (34 * Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hq63
  · intro w hw
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe (covToHR G) hload w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

/-- **Theorem 3.3 (Part 3a — Zero-4CT Planar `Δ⁻ ≤ 2` Independent-Set Exit Trace `≤ 155/378`):**
For EVERY finite sink-free loopless digraph `G` (arbitrary digons!) with `Δ⁻(G) ≤ 2` whose
underlying simple graph embeds into a finite planar combinatorial map `M`, and EVERY independent
set `S` with exit map `ex`:
1. The exit set `T = S.image ex` satisfies `HasKPCoverProb (covToHR G) T (223 / 378)`;
2. There exists a 2-QK probability distribution `ν` on `(covToHR G).qkFinset 2` assigning
   marginal load `≤ 155 / 378` to EVERY vertex `s ∈ S`.

*(Note on global `v_QK`: as certified by `oriented_C4_deltaIn_one_vQK_ge_half` below, the global
value `v_QK(D)` cannot be pushed below `1 / 2` even for oriented planar `Δ⁻ = 1` digraphs such
as the directed 4-cycle `C_4`; `155 / 378` is the exact independent-set trace bound, while
`1 / 2` is the sharp global `v_QK` bound proved in `planar_deltaIn_le_two_vQK_le_half`.)* -/
theorem planar_deltaIn_le_two_indep_trace_le_155_378 {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 2)
    (S : Finset M.Vertex) (hS : (covToHR G).IsIndep S)
    (ex : M.Vertex → M.Vertex) (hex : ∀ v : M.Vertex, (covToHR G).adj v (ex v)) :
    HasKPCoverProb (covToHR G) (S.image ex) (223 / 378 : ℝ) ∧
    ∃ ν : Finset M.Vertex → ℝ,
      HoleRotation.Digraph.IsProbDist ((covToHR G).qkFinset 2) ν ∧
      ∀ s ∈ S, ∑ Q ∈ (covToHR G).qkFinset 2, (if s ∈ Q then ν Q else 0) ≤ 155 / 378 := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 2 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨hkp, ν, hν_prob, hν_load⟩ :=
    twoFoldNine_deltaIn_le_two_indep_trace (covToHR G) f hf2
      (fun u v huv => hfadj u v (hsub u v huv)) hΔ_hr S hS ex hex
  have himg : @Finset.image M.Vertex M.Vertex (Classical.decEq M.Vertex) ex S = S.image ex := by
    ext x; simp only [Finset.mem_image]
  refine ⟨himg ▸ hkp, ν, hν_prob, fun s hs => ?_⟩
  have hle := hν_load s hs
  have heq : ∑ Q ∈ (covToHR G).qkFinset 2, (if s ∈ Q then ν Q else 0) =
      ∑ Q ∈ (covToHR G).qkFinset 2,
        (@ite ℝ (s ∈ Q) (@Finset.decidableMem M.Vertex (Classical.decEq M.Vertex) s Q) (ν Q) 0) :=
    Finset.sum_congr rfl fun Q _ => by by_cases h : s ∈ Q <;> simp [h]
  linarith

/-- **Theorem 3.3 (Part 3b — Sharp Zero-4CT Planar `Δ⁻ ≤ 2 ⇒ v_QK ≤ 1/2`):**
For EVERY finite sink-free loopless digraph `G` (arbitrary digons!) with `Δ⁻(G) ≤ 2` whose
underlying simple graph embeds into a finite planar combinatorial map `M` (ZERO 4CT!):
1. `HasQKLoadLe (covToHR G) (1 / 2 : ℝ)`,
2. `2 * G.q2 ≤ Fintype.card M.Vertex`,
3. Weighted QK bound: `∀ w ≥ 0, ∃ Q, (covToHR G).IsQuasiKernel 2 Q ∧ 2 * ∑ v ∈ Q, w v ≤ ∑ v, w v`,
4. `DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2`. -/
theorem planar_deltaIn_le_two_vQK_le_half {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v)
    (hsf : G.SinkFree) (hΔ : ∀ v : M.Vertex, (G.inN {v}).card ≤ 2) :
    HasQKLoadLe (covToHR G) (1 / 2 : ℝ) ∧
    2 * G.q2 ≤ Fintype.card M.Vertex ∧
    (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
      ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
        2 * ∑ v ∈ Q, w v ≤ ∑ v : M.Vertex, w v) ∧
    (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
      [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
      DPCG.vQK (covToDPCG G) 2 ≤ 1 / 2) := by
  obtain ⟨f, hf2, hfadj⟩ := planar_combMap_hasTwoFoldNineColoring M hP
  have hΔ_hr : ∀ v : M.Vertex, (covToHR G).inDeg v ≤ 2 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have hload : HasQKLoadLe (covToHR G) (1 / 2 : ℝ) :=
    twoFoldNine_deltaIn_le_two_hasQKLoadLe (covToHR G) f hf2
      (fun u v huv => hfadj u v (hsub u v huv)) hsf hΔ_hr
  refine ⟨hload, ?_, ?_, ?_⟩
  · have hq := q2_le_of_hr_probDist G hload
    have hq2 : (2 * G.q2 : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hq2
  · intro w hw
    obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe (covToHR G) hload w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

private lemma mem_right_of_mem_classical_inter {α : Type*} (U Q : Finset α) {x : α}
    (hx : x ∈ U ∩ Q) : x ∈ Q :=
  (Finset.mem_inter.mp hx).2

/-- **Sharpness Witness for `Δ⁻ ≤ 2` (`oriented_C4_deltaIn_one_vQK_ge_half`):**
The oriented directed 4-cycle `C_4` on `Fin 4` is sink-free, digon-free (oriented), planar, and
satisfies `Δ⁻(C_4) = 1 ≤ 2`, yet EVERY 2-QK has cardinality `≥ 2`, so `∀ θ, HasQKLoadLe C_4 θ → 1 / 2 ≤ θ`
(proving `v_QK ≤ 1 / 2` is globally exact at `Δ⁻ ≤ 2` and `155 / 378` holds strictly as the
independent-set trace bound, NOT globally). -/
theorem oriented_C4_deltaIn_one_vQK_ge_half :
    let C4 : HoleRotation.Digraph (Fin 4) :=
      { adj := fun u v => v.val = (u.val + 1) % 4
        loopless := fun u h => by have := u.isLt; omega }
    C4.IsSinkFree ∧
    (∀ u v : Fin 4, C4.adj u v → ¬ C4.adj v u) ∧
    (∀ v : Fin 4, C4.inDeg v = 1) ∧
    (∀ Q : Finset (Fin 4), C4.IsQuasiKernel 2 Q → 2 ≤ Q.card) ∧
    (∀ θ : ℝ, HasQKLoadLe C4 θ → (1 / 2 : ℝ) ≤ θ) := by
  let C4 : HoleRotation.Digraph (Fin 4) :=
    { adj := fun u v => v.val = (u.val + 1) % 4
      loopless := fun u h => by have := u.isLt; omega }
  have hsf : C4.IsSinkFree := fun u => ⟨⟨(u.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, rfl⟩
  have hori : ∀ u v : Fin 4, C4.adj u v → ¬ C4.adj v u := fun u v huv hvu => by
    have hu := u.isLt; have hv := v.isLt; dsimp only [C4] at huv hvu; omega
  have hin1 : ∀ v : Fin 4, C4.inDeg v = 1 := fun v => by
    have hEq : C4.inNbrs v = {⟨(v.val + 3) % 4, Nat.mod_lt _ (by decide)⟩} := by
      ext u; simp only [HoleRotation.Digraph.inNbrs, HoleRotation.Digraph.mem_inNbrsOn,
        Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, C4]
      have hu := u.isLt; have hv := v.isLt; omega
    unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn
    change (C4.inNbrs v).card = 1
    rw [hEq, Finset.card_singleton]
  have hqk2 : ∀ Q : Finset (Fin 4), C4.IsQuasiKernel 2 Q → 2 ≤ Q.card := by
    intro Q ⟨_, _, habs⟩
    by_contra hlt
    have hle1 : Q.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨a, hQa⟩
    let bad : Fin 4 := ⟨(a.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    have hmem := habs (Finset.mem_univ bad)
    dsimp only [HoleRotation.Digraph.iterClosedInOn] at hmem
    rw [C4.mem_closedInOn] at hmem
    rcases hmem.2 with h1 | ⟨w, hw1, hbw⟩
    · rcases (C4.mem_closedInOn.mp h1).2 with hbQ | ⟨q, hqQ, hbq⟩
      · have hval := congrArg Fin.val
          (Finset.mem_singleton.mp (hQa (mem_right_of_mem_classical_inter Finset.univ Q hbQ)))
        dsimp only [bad] at hval; have := a.isLt; omega
      · have hqa := Finset.mem_singleton.mp (hQa (mem_right_of_mem_classical_inter Finset.univ Q hqQ))
        rw [hqa] at hbq; dsimp only [C4, bad] at hbq; have := a.isLt; omega
    · rcases (C4.mem_closedInOn.mp hw1).2 with hwQ | ⟨q, hqQ, hwq⟩
      · have hwa := Finset.mem_singleton.mp (hQa (mem_right_of_mem_classical_inter Finset.univ Q hwQ))
        rw [hwa] at hbw; dsimp only [C4, bad] at hbw; have := a.isLt; omega
      · have hqa := Finset.mem_singleton.mp (hQa (mem_right_of_mem_classical_inter Finset.univ Q hqQ))
        rw [hqa] at hwq; dsimp only [C4, bad] at hbw hwq
        have ha := a.isLt; have hw := w.isLt; omega
  refine ⟨hsf, hori, hin1, hqk2, fun θ hload => ?_⟩
  obtain ⟨Q, hQ, hQw⟩ := weighted_qk_of_hasQKLoadLe C4 hload (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hQw
  have h2r : (2 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hqk2 Q hQ
  push_cast at hQw
  linarith

end OrderedPairBlockPlanar

end DATG.Targets.ES.UnconditionalSixReselection
