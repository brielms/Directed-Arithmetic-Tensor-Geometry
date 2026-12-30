/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.PotentialRoundingFortyTwo
import DATG.Targets.Tuza.FractionalAndTournamentGap
import DATG.Targets.Tuza.UndirectedFrontier
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.InterfaceCoupledNibble — Oriented Interface Coupled-Nibble Closure & Rounding Limits

Lean 4.35 certification of Carbon #9 Part II (Objective 2):

1. **Theorem 2.1 — Re-Optimized Residual, Reduced-Price Weighted Cover, & Small-`X` Capped Closure:**
   - `oriented_reoptimized_residual_tuza_42_25`
   - `oriented_reduced_price_weighted_cover`
   - `oriented_smallX_capped_closure`
2. **Theorem 2.2 — Interface Packing-Gain Closure & Hereditary Cap-3 Interface `< 2ν` Closure:**
   - `interfaceArcs`, `oriented_interface_packing_gain_closure`
   - `oriented_capThree_interface_tuza_below_two`
3. **Theorem 2.3 — Full Oriented `D_{5block}(q)` Zero-Parasitic-`C₃` & MOLS Degenerate-Dual Separation:**
   - `d5BlockDigraph`, `full_oriented_D5block_no_parasitic_C3`
   - `molsDigraph`, `mols_degenerate_dual_separation`
4. **Theorem 2.4 — Universal Mantel `3 / 2` Floor on All Finite-Alphabet Vertex-Labeling Schemes:**
   - `mantel_vertexLabeling_three_halves_floor`
5. **Theorem 2.5 — Simple-Undirected Non-Embeddability of Abstract `H₁₀`:**
   - `h10_no_simpleGraph_embedding`
-/

namespace DATG.Targets.Tuza.InterfaceCoupledNibble

open DATG.Core.HoleRotation
open DATG.Core.TotalUnimodularity
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open DATG.Targets.Tuza.CapThreeCoupledPivot
open DATG.Targets.Tuza.InactiveCenterCompression
open DATG.Targets.Tuza.FractionalAndTournamentGap
open DATG.Targets.Tuza.PotentialRoundingFortyTwo
open DATG.Targets.Tuza.UndirectedFrontier
open scoped BigOperators Classical

/-! ## Section 1: Theorem 2.1 — Re-Optimized Residual, Reduced-Price Cover, & Small-`X` Closure -/

section ReoptimizedAndSmallX

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Triangles of `F` surviving after deleting all arcs in `C`. -/
noncomputable def residualAfterCover (D : Digraph V) (F : Finset (DirTri D))
    (C : Finset (Arc D)) : Finset (DirTri D) :=
  F.filter fun T => Disjoint (triArcs D T) C

lemma mem_residualAfterCover {D : Digraph V} {F : Finset (DirTri D)} {C : Finset (Arc D)}
    {T : DirTri D} :
    T ∈ residualAfterCover D F C ↔ T ∈ F ∧ ∀ e ∈ C, ¬ triHasArc D T e := by
  simp only [residualAfterCover, Finset.mem_filter, Finset.disjoint_right, mem_triArcs]

omit [DecidableEq V] in
lemma tauStarSel_le_of_isFracCover {D : Digraph V} {F : Finset (DirTri D)} {x : Arc D → ℝ}
    (hx : IsFracCover (selectedMatrix D F) (fun _ => 1) x) :
    tauStarSel D F ≤ ∑ e : Arc D, x e := by
  have hbdd : BddBelow {v : ℝ | ∃ x' : Arc D → ℝ,
      IsFracCover (selectedMatrix D F) (fun _ => 1) x' ∧
      ∑ e : Arc D, ((1 : ℕ) : ℝ) * x' e = v} :=
    ⟨0, by rintro _ ⟨x', hx', rfl⟩; exact Finset.sum_nonneg fun e _ => by simpa using hx'.1 e⟩
  have hle := csInf_le hbdd ⟨x, hx, rfl⟩
  dsimp only [tauStarSel, tauStar]
  simpa using hle

omit [DecidableEq V] in
lemma tauStarSel_nonneg (D : Digraph V) (F : Finset (DirTri D)) : 0 ≤ tauStarSel D F := by
  have h := oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar D F
  have h0 : (0 : ℝ) ≤ (tauSel D F : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Theorem 2.1(1) — Re-Optimized Two-Stage Cover Bound (`42 / 25`):**
For every finite digraph `D`, every `F`, every `E ⊆ F`, and every cover `C_E` of `E`,
`25 * τ(F) ≤ 25 * |C_E| + 42 * τ*(F \ hit(C_E))` and
`τ(F) ≤ |C_E| + ⌊(42 / 25) * τ*(F \ hit(C_E))⌋`. -/
theorem oriented_reoptimized_residual_tuza_42_25 (D : Digraph V)
    (F E : Finset (DirTri D)) (_hEF : E ⊆ F)
    (C_E : Finset (Arc D)) (_hCE : IsTriCover D E C_E) :
    25 * (tauSel D F : ℝ) ≤
      25 * (C_E.card : ℝ) + 42 * tauStarSel D (residualAfterCover D F C_E) ∧
    tauSel D F ≤
      C_E.card + Nat.floor ((42 / 25 : ℝ) * tauStarSel D (residualAfterCover D F C_E)) := by
  let F_rem := residualAfterCover D F C_E
  obtain ⟨C_rem, hC_rem_cov, hC_rem_card⟩ := exists_min_triCover D F_rem
  have hcov : IsTriCover D F (C_E ∪ C_rem) := by
    intro T hTF
    by_cases hhit : ∃ e ∈ C_E, triHasArc D T e
    · obtain ⟨e, heC, heT⟩ := hhit
      exact ⟨e, Finset.mem_union_left _ heC, heT⟩
    · push Not at hhit
      have hTrem : T ∈ F_rem := mem_residualAfterCover.mpr ⟨hTF, hhit⟩
      obtain ⟨e, heC, heT⟩ := hC_rem_cov T hTrem
      exact ⟨e, Finset.mem_union_right _ heC, heT⟩
  have htau_le : tauSel D F ≤ C_E.card + tauSel D F_rem := by
    calc tauSel D F ≤ (C_E ∪ C_rem).card := tauSel_le_card hcov
      _ ≤ C_E.card + C_rem.card := Finset.card_union_le C_E C_rem
      _ = C_E.card + tauSel D F_rem := by rw [hC_rem_card]
  have h42 := oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar D F_rem
  have htau_leR : (tauSel D F : ℝ) ≤ (C_E.card : ℝ) + (tauSel D F_rem : ℝ) := by exact_mod_cast htau_le
  have hfloor : tauSel D F_rem ≤ Nat.floor ((42 / 25 : ℝ) * tauStarSel D F_rem) :=
    Nat.le_floor (by linarith)
  dsimp only [F_rem] at htau_le hfloor
  exact ⟨by linarith, by omega⟩

/-- **Theorem 2.1(2) — Reduced-Price Weighted Cover Bound:**
For any fractional cover `xtilde` of `F \ E`, letting `C_heavy := {e | 25 / 42 ≤ xtilde e}` and
`w_x e := max 0 (1 - (42 / 25) * xtilde e)`, every cover `C_E_plus` of
`residualAfterCover D E C_heavy` yields
`τ(F) ≤ ∑ e, min 1 ((42 / 25) * xtilde e) + ∑ e ∈ C_E_plus, w_x e`. -/
theorem oriented_reduced_price_weighted_cover (D : Digraph V)
    (F E : Finset (DirTri D)) (hEF : E ⊆ F)
    (xtilde : Arc D → ℝ)
    (hx_cov : IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) xtilde)
    (C_E_plus : Finset (Arc D))
    (hCE_plus : IsTriCover D (residualAfterCover D E
      (Finset.univ.filter fun e : Arc D => (25 / 42 : ℝ) ≤ xtilde e)) C_E_plus) :
    (tauSel D F : ℝ) ≤
      (∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e)) +
      ∑ e ∈ C_E_plus, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) := by
  let C_heavy : Finset (Arc D) := Finset.univ.filter fun e : Arc D => (25 / 42 : ℝ) ≤ xtilde e
  let C_E : Finset (Arc D) := C_heavy ∪ C_E_plus
  have hCE : IsTriCover D E C_E := by
    intro T hTE
    by_cases hhit : ∃ e ∈ C_heavy, triHasArc D T e
    · obtain ⟨e, heC, heT⟩ := hhit
      exact ⟨e, Finset.mem_union_left _ heC, heT⟩
    · push Not at hhit
      obtain ⟨e, heC, heT⟩ := hCE_plus T (mem_residualAfterCover.mpr ⟨hTE, hhit⟩)
      exact ⟨e, Finset.mem_union_right _ heC, heT⟩
  have hreopt := (oriented_reoptimized_residual_tuza_42_25 D F E hEF C_E hCE).1
  let F_rem := residualAfterCover D F C_E
  -- Restrict `xtilde` to `Arc D \ C_E`: it fractionally covers `F_rem ⊆ F \ E`.
  let x_rem : Arc D → ℝ := fun e => if e ∈ C_E then 0 else xtilde e
  have hx_rem_cov : IsFracCover (selectedMatrix D F_rem) (fun _ => 1) x_rem := by
    refine ⟨fun e => by dsimp only [x_rem]; split_ifs; exact le_rfl; exact hx_cov.1 e, fun t => ?_⟩
    obtain ⟨htF, ht_noCE⟩ := mem_residualAfterCover.mp t.2
    have ht_notE : t.1 ∉ E := fun hE => by
      obtain ⟨e, heC, heT⟩ := hCE t.1 hE
      exact ht_noCE e heC heT
    have ht_FE : t.1 ∈ F \ E := Finset.mem_sdiff.mpr ⟨htF, ht_notE⟩
    have hcov_t := hx_cov.2 ⟨t.1, ht_FE⟩
    have hsum_eq :
        ∑ e : Arc D, (selectedMatrix D F_rem t e : ℝ) * x_rem e =
        ∑ e : Arc D, (selectedMatrix D (F \ E) ⟨t.1, ht_FE⟩ e : ℝ) * xtilde e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [selectedMatrix, x_rem]
      by_cases heC : e ∈ C_E
      · have hnot : ¬ triHasArc D t.1 e := ht_noCE e heC
        have h0 : c3Matrix D t.1 e = 0 := by simp [c3Matrix, hnot]
        simp [heC, h0]
      · simp [heC]
    rw [hsum_eq]
    exact hcov_t
  have htauStar_le : tauStarSel D F_rem ≤ ∑ e : Arc D, x_rem e :=
    tauStarSel_le_of_isFracCover hx_rem_cov
  have hident :
      (C_E.card : ℝ) + (42 / 25 : ℝ) * (∑ e : Arc D, x_rem e) ≤
        (∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e)) +
        ∑ e ∈ C_E_plus, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) := by
    have hcard_sum : (C_E.card : ℝ) = ∑ e : Arc D, if e ∈ C_E then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcomb_eq :
        (C_E.card : ℝ) + (42 / 25 : ℝ) * (∑ e : Arc D, x_rem e) =
        ∑ e : Arc D, if e ∈ C_E then (1 : ℝ) else (42 / 25 : ℝ) * xtilde e := by
      rw [hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [x_rem]; split_ifs <;> ring
    have hrhs_eq :
        (∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e)) +
          ∑ e ∈ C_E_plus, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) =
        ∑ e : Arc D, (min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e) +
          if e ∈ C_E_plus then max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) else 0) := by
      have hplus : ∑ e ∈ C_E_plus, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) =
          ∑ e : Arc D, if e ∈ C_E_plus then max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hplus, ← Finset.sum_add_distrib]
    rw [hcomb_eq, hrhs_eq]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hhe : (25 / 42 : ℝ) ≤ xtilde e
    · have he_heavy : e ∈ C_heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhe⟩
      have he_CE : e ∈ C_E := Finset.mem_union_left _ he_heavy
      have hmin1 : min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e) = 1 := min_eq_left (by linarith)
      have hmax0 : max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) = 0 := max_eq_left (by linarith)
      simp [he_CE, hmin1, hmax0]
    · push Not at hhe
      have he_notHeavy : e ∉ C_heavy := fun hm => not_le.mpr hhe (Finset.mem_filter.mp hm).2
      have hmin2 : min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e) = (42 / 25 : ℝ) * xtilde e :=
        min_eq_right (by linarith)
      have hmax2 : max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) = 1 - (42 / 25 : ℝ) * xtilde e :=
        max_eq_right (by linarith)
      by_cases he_plus : e ∈ C_E_plus
      · have he_CE : e ∈ C_E := Finset.mem_union_right _ he_plus
        simp only [he_CE, he_plus, ↓reduceIte, hmin2, hmax2]
        linarith
      · have he_notCE : e ∉ C_E := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact he_notHeavy h1
          · exact he_plus h2
        simp only [he_notCE, he_plus, ↓reduceIte, hmin2, add_zero, le_refl]
  linarith

/-- **Theorem 2.1(3) — Small-`X` / High-`Z` Capped-LP Closure (`τ(F) ≤ (56 / 33) * X + τ(E)`):**
For any dual feasible `(x, z)` (`x ≥ 0, z ≥ 0`, `(∑_{e ∈ T} x_e) + z_T ≥ 1`) and
`E := {T ∈ F | z_T > 1 / 100}`, `τ(F) ≤ (56 / 33) * (∑ e, x e) + τ(E)`.
In particular, whenever `∑ e, x e ≤ (33 / 56) * ((2 - ε) * ν(F) - τ(E))`,
`τ(F) ≤ (2 - ε) * ν(F)` (closing Obstruction A at `61 / 33 * ν < 2 * ν`). -/
theorem oriented_smallX_capped_closure (D : Digraph V) (F : Finset (DirTri D))
    (x : Arc D → ℝ) (z : {t : DirTri D // t ∈ F} → ℝ)
    (hx_nn : ∀ e, 0 ≤ x e)
    (hdual : ∀ t : {t : DirTri D // t ∈ F},
      1 ≤ (∑ e : Arc D, (selectedMatrix D F t e : ℝ) * x e) + z t) :
    let E : Finset (DirTri D) :=
      F.filter fun T => ∃ hT : T ∈ F, (1 / 100 : ℝ) < z ⟨T, hT⟩
    (tauSel D F : ℝ) ≤ (56 / 33 : ℝ) * (∑ e : Arc D, x e) + (tauSel D E : ℝ) := by
  intro E
  have hEF : E ⊆ F := Finset.filter_subset _ _
  let xtilde : Arc D → ℝ := fun e => (100 / 99 : ℝ) * x e
  have hxtilde_cov : IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) xtilde := by
    refine ⟨fun e => mul_nonneg (by norm_num) (hx_nn e), fun t => ?_⟩
    have htF : t.1 ∈ F := (Finset.mem_sdiff.mp t.2).1
    have ht_notE : t.1 ∉ E := (Finset.mem_sdiff.mp t.2).2
    have hz_le : z ⟨t.1, htF⟩ ≤ (1 / 100 : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact ht_notE (Finset.mem_filter.mpr ⟨htF, htF, hgt⟩)
    have hd := hdual ⟨t.1, htF⟩
    have hsum_eq :
        ∑ e : Arc D, (selectedMatrix D (F \ E) t e : ℝ) * xtilde e =
        (100 / 99 : ℝ) * ∑ e : Arc D, (selectedMatrix D F ⟨t.1, htF⟩ e : ℝ) * x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [selectedMatrix, xtilde]; ring
    simp only [Nat.cast_one]
    rw [hsum_eq]
    linarith
  let C_heavy : Finset (Arc D) := Finset.univ.filter fun e : Arc D => (25 / 42 : ℝ) ≤ xtilde e
  obtain ⟨C_E, hC_E_cov, hC_E_card⟩ := exists_min_triCover D E
  have hCE_plus : IsTriCover D (residualAfterCover D E C_heavy) C_E :=
    fun T hT => hC_E_cov T (mem_residualAfterCover.mp hT).1
  have hred := oriented_reduced_price_weighted_cover D F E hEF xtilde hxtilde_cov C_E hCE_plus
  have hterm1 :
      ∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e) ≤
      (56 / 33 : ℝ) * ∑ e : Arc D, x e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    calc min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e)
        ≤ (42 / 25 : ℝ) * xtilde e := min_le_right _ _
      _ = (56 / 33 : ℝ) * x e := by dsimp only [xtilde]; ring
  have hterm2 :
      ∑ e ∈ C_E, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e) ≤ (tauSel D E : ℝ) := by
    rw [← hC_E_card]
    calc ∑ e ∈ C_E, max (0 : ℝ) (1 - (42 / 25 : ℝ) * xtilde e)
        ≤ ∑ _e ∈ C_E, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
            have hnn : 0 ≤ (42 / 25 : ℝ) * xtilde e :=
              mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hx_nn e))
            exact max_le (by norm_num) (by linarith)
      _ = (C_E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end ReoptimizedAndSmallX

/-! ## Section 2: Theorem 2.2 — Interface Packing-Gain & Hereditary Cap-3 Closure -/

section InterfacePackingGain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Interface arc set `R := A(E) ∩ A(F \ E)` shared between `E` and `F \ E`. -/
noncomputable def interfaceArcs (D : Digraph V) (F E : Finset (DirTri D)) : Finset (Arc D) :=
  usedArcs D E ∩ usedArcs D (F \ E)

/-- **Theorem 2.2(1) — Interface Packing-Gain Closure Theorem:**
For every finite digraph `D`, `F`, and `E ⊆ F`, letting `R := interfaceArcs D F E`,
`E' := residualAfterCover D E R`, and `F' := residualAfterCover D (F \ E) R`:
1. `E'` and `F'` are completely arc-disjoint (`Disjoint (usedArcs D E') (usedArcs D F')`);
2. `nuSel D E' + nuSel D F' ≤ nuSel D F` (non-negative interface packing gain `Δν(R)`);
3. `τ(F) ≤ |R| + τ(E') + (42 / 25) * τ*(F')`. -/
theorem oriented_interface_packing_gain_closure (D : Digraph V)
    (F E : Finset (DirTri D)) (hEF : E ⊆ F) :
    let R := interfaceArcs D F E
    let E' := residualAfterCover D E R
    let F' := residualAfterCover D (F \ E) R
    Disjoint (usedArcs D E') (usedArcs D F') ∧
    nuSel D E' + nuSel D F' ≤ nuSel D F ∧
    (tauSel D F : ℝ) ≤ (R.card : ℝ) + (tauSel D E' : ℝ) + (42 / 25 : ℝ) * tauStarSel D F' := by
  intro R E' F'
  have hdisj_used : Disjoint (usedArcs D E') (usedArcs D F') := by
    rw [Finset.disjoint_left]
    intro e heE' heF'
    obtain ⟨T₁, hT₁, heT₁⟩ := Finset.mem_biUnion.mp heE'
    obtain ⟨T₂, hT₂, heT₂⟩ := Finset.mem_biUnion.mp heF'
    obtain ⟨hT₁E, hT₁R⟩ := mem_residualAfterCover.mp hT₁
    obtain ⟨hT₂FE, _⟩ := mem_residualAfterCover.mp hT₂
    have heR : e ∈ R := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨T₁, hT₁E, heT₁⟩, Finset.mem_biUnion.mpr ⟨T₂, hT₂FE, heT₂⟩⟩
    exact hT₁R e heR (mem_triArcs.mp heT₁)
  have hnu_add : nuSel D E' + nuSel D F' ≤ nuSel D F := by
    obtain ⟨P₁, hP₁, hP₁c⟩ := exists_max_triPacking D E'
    obtain ⟨P₂, hP₂, hP₂c⟩ := exists_max_triPacking D F'
    have hdisj_tri : ∀ T₁ ∈ P₁, ∀ T₂ ∈ P₂, Disjoint (triArcs D T₁) (triArcs D T₂) := by
      intro T₁ h1 T₂ h2
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp hdisj_used
        (Finset.mem_biUnion.mpr ⟨T₁, hP₁.1 h1, he1⟩)
        (Finset.mem_biUnion.mpr ⟨T₂, hP₂.1 h2, he2⟩)
    have hdisjP : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun T h1 h2 => by
      obtain ⟨e, he⟩ := triArcs_nonempty T
      exact Finset.disjoint_left.mp (hdisj_tri T h1 T h2) he he
    have hpack : IsTriPacking D F (P₁ ∪ P₂) := by
      refine ⟨Finset.union_subset
        (hP₁.1.trans ((Finset.filter_subset _ _).trans hEF))
        (hP₂.1.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)),
        fun T₁ h1 T₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1' | h1' <;>
        rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hP₁.2 T₁ h1' T₂ h2' hne
      · exact hdisj_tri T₁ h1' T₂ h2'
      · exact (hdisj_tri T₂ h2' T₁ h1').symm
      · exact hP₂.2 T₁ h1' T₂ h2' hne
    have hle := card_le_nuSel hpack
    rw [Finset.card_union_of_disjoint hdisjP, hP₁c, hP₂c] at hle
    exact hle
  -- Interface-biased cover `C* := R ∪ C_E'` where `C_E' ⊆ usedArcs D E'` minimizes `|C_E'|`.
  obtain ⟨C₀, hC₀_cov, hC₀_card⟩ := exists_min_triCover D E'
  let C_E' : Finset (Arc D) := C₀ ∩ usedArcs D E'
  have hCE'_cov : IsTriCover D E' C_E' := fun T hT => by
    obtain ⟨e, heC, heT⟩ := hC₀_cov T hT
    exact ⟨e, Finset.mem_inter.mpr ⟨heC, Finset.mem_biUnion.mpr ⟨T, hT, mem_triArcs.mpr heT⟩⟩, heT⟩
  have hCE'_card : C_E'.card ≤ tauSel D E' :=
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hC₀_card)
  let Cstar : Finset (Arc D) := R ∪ C_E'
  have hCstar_cov : IsTriCover D E Cstar := by
    intro T hTE
    by_cases hhit : ∃ e ∈ R, triHasArc D T e
    · obtain ⟨e, heR, heT⟩ := hhit
      exact ⟨e, Finset.mem_union_left _ heR, heT⟩
    · push Not at hhit
      obtain ⟨e, heC, heT⟩ := hCE'_cov T (mem_residualAfterCover.mpr ⟨hTE, hhit⟩)
      exact ⟨e, Finset.mem_union_right _ heC, heT⟩
  have hrem_eq : residualAfterCover D F Cstar = F' := by
    ext T
    simp only [F', mem_residualAfterCover, Finset.mem_sdiff]
    constructor
    · rintro ⟨hTF, hno⟩
      have hnotE : T ∉ E := fun hTE => by
        obtain ⟨e, heC, heT⟩ := hCstar_cov T hTE
        exact hno e heC heT
      exact ⟨⟨hTF, hnotE⟩, fun e heR => hno e (Finset.mem_union_left _ heR)⟩
    · rintro ⟨⟨hTF, hnotE⟩, hnoR⟩
      refine ⟨hTF, fun e heC heT => ?_⟩
      rcases Finset.mem_union.mp heC with heR | heCE'
      · exact hnoR e heR heT
      · have heUsedE' : e ∈ usedArcs D E' := (Finset.mem_inter.mp heCE').2
        have heUsedF' : e ∈ usedArcs D F' :=
          Finset.mem_biUnion.mpr ⟨T, mem_residualAfterCover.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hTF, hnotE⟩, hnoR⟩, mem_triArcs.mpr heT⟩
        exact Finset.disjoint_left.mp hdisj_used heUsedE' heUsedF'
  have hreopt := (oriented_reoptimized_residual_tuza_42_25 D F E hEF Cstar hCstar_cov).1
  rw [hrem_eq] at hreopt
  have hCstar_card : (Cstar.card : ℝ) ≤ (R.card : ℝ) + (tauSel D E' : ℝ) := by
    have hnat : Cstar.card ≤ R.card + tauSel D E' :=
      (Finset.card_union_le R C_E').trans (Nat.add_le_add_left hCE'_card R.card)
    exact_mod_cast hnat
  exact ⟨hdisj_used, hnu_add, by linarith⟩

/-- **Theorem 2.2(2) — Hereditary Cap-3 / `(2 - η₀)` Interface Closure Below `2ν`:**
1. General hereditary closure: if `τ(E') ≤ (2 - η₀) * ν(E')` and `τ*(F') ≤ (100 / 99) * ν(F')`,
   setting `c_max := max (2 - η₀) (56 / 33)` gives
   `τ(F) ≤ c_max * ν(F) + (|R| - c_max * Δν(R))`.
2. Oriented cap-3 (`MultCap D E 3`) specialization using `oriented_multLeThree_sel_tuza_45_23`:
   if `τ*(F') ≤ (100 / 99) * ν(F')` and
   `|R| ≤ (45 / 23) * Δν(R) + (1 / 46) * ν(F)`, then `92 * τ(F) ≤ 183 * ν(F)` (`< 2ν`). -/
theorem oriented_capThree_interface_tuza_below_two (D : Digraph V) (hOr : D.IsOriented)
    (F E : Finset (DirTri D)) (hEF : E ⊆ F) :
    let R := interfaceArcs D F E
    let E' := residualAfterCover D E R
    let F' := residualAfterCover D (F \ E) R
    let dNu : ℕ := nuSel D F - (nuSel D E' + nuSel D F')
    (∀ η₀ : ℝ,
      (tauSel D E' : ℝ) ≤ (2 - η₀) * (nuSel D E' : ℝ) →
      tauStarSel D F' ≤ (100 / 99 : ℝ) * (nuSel D F' : ℝ) →
      let c_max : ℝ := max (2 - η₀) (56 / 33 : ℝ)
      (tauSel D F : ℝ) ≤ c_max * (nuSel D F : ℝ) + ((R.card : ℝ) - c_max * (dNu : ℝ))) ∧
    (MultCap D E 3 →
      tauStarSel D F' ≤ (100 / 99 : ℝ) * (nuSel D F' : ℝ) →
      (R.card : ℝ) ≤ (45 / 23 : ℝ) * (dNu : ℝ) + (1 / 46 : ℝ) * (nuSel D F : ℝ) →
      92 * tauSel D F ≤ 183 * nuSel D F) := by
  intro R E' F' dNu
  obtain ⟨_, hnu_add, hmain⟩ := oriented_interface_packing_gain_closure D F E hEF
  have hdNu_eq : (nuSel D E' : ℝ) + (nuSel D F' : ℝ) = (nuSel D F : ℝ) - (dNu : ℝ) := by
    have hnat : nuSel D E' + nuSel D F' + dNu = nuSel D F := by
      dsimp only [R, E', F', dNu] at hnu_add ⊢; omega
    have hR : (nuSel D E' : ℝ) + (nuSel D F' : ℝ) + (dNu : ℝ) = (nuSel D F : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hgen : ∀ η₀ : ℝ,
      (tauSel D E' : ℝ) ≤ (2 - η₀) * (nuSel D E' : ℝ) →
      tauStarSel D F' ≤ (100 / 99 : ℝ) * (nuSel D F' : ℝ) →
      let c_max : ℝ := max (2 - η₀) (56 / 33 : ℝ)
      (tauSel D F : ℝ) ≤ c_max * (nuSel D F : ℝ) + ((R.card : ℝ) - c_max * (dNu : ℝ)) := by
    intro η₀ hE' hF' c_max
    have hc1 : 2 - η₀ ≤ c_max := le_max_left _ _
    have hc2 : (56 / 33 : ℝ) ≤ c_max := le_max_right _ _
    have h1 : (tauSel D E' : ℝ) ≤ c_max * (nuSel D E' : ℝ) :=
      hE'.trans (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _))
    have h2 : (42 / 25 : ℝ) * tauStarSel D F' ≤ c_max * (nuSel D F' : ℝ) := by
      have h2a : (42 / 25 : ℝ) * tauStarSel D F' ≤ (56 / 33 : ℝ) * (nuSel D F' : ℝ) := by linarith
      exact h2a.trans (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _))
    have hsum : (tauSel D E' : ℝ) + (42 / 25 : ℝ) * tauStarSel D F' ≤
        c_max * ((nuSel D E' : ℝ) + (nuSel D F' : ℝ)) := by linarith
    rw [hdNu_eq] at hsum
    linarith
  refine ⟨hgen, fun hcap hF' hR_le => ?_⟩
  have hE'_cap : MultCap D E' 3 := multCap_subset (Finset.filter_subset _ _) hcap
  have h45 := oriented_multLeThree_sel_tuza_45_23 hOr hE'_cap
  have hE'_R : (tauSel D E' : ℝ) ≤ (2 - (1 / 23 : ℝ)) * (nuSel D E' : ℝ) := by
    have h45R : (23 : ℝ) * (tauSel D E' : ℝ) ≤ (45 : ℝ) * (nuSel D E' : ℝ) := by exact_mod_cast h45
    linarith
  have hstep := hgen (1 / 23 : ℝ) hE'_R hF'
  have hcmax_eq : max (2 - (1 / 23 : ℝ)) (56 / 33 : ℝ) = (45 / 23 : ℝ) := by norm_num
  rw [hcmax_eq] at hstep
  have hfinalR : (92 : ℝ) * (tauSel D F : ℝ) ≤ (183 : ℝ) * (nuSel D F : ℝ) := by linarith
  exact_mod_cast hfinalR

end InterfacePackingGain

/-! ## Section 3: Theorem 2.3 — Full Oriented `D_{5block}(q)` & MOLS Degenerate-Dual Separation -/

section D5BlockAndMOLS

/-- Vertex type of `D_{5block}(q)`: `q` copies of `I(5, 2)` (`inl (j, r)`) plus `5` private
`q`-sets `W_r` (`inr (r, a)`). -/
abbrev D5Vert (q : ℕ) : Type := (Fin q × Fin 5) ⊕ (Fin 5 × Fin q)

/-- Full oriented graph `D_{5block}(q)` (`q ≥ 2`): `q` copies of `I(5, 2)` with spoke steps `+2`
inside each copy and five complete directed tripartite blocks `B_r = C₃[q, q, q]` on
`(U_r, U_{r+1}, W_r)`. -/
def d5BlockDigraph (q : ℕ) : Digraph (D5Vert q) where
  adj u v :=
    match u, v with
    | Sum.inl (j, r), Sum.inl (j', r') =>
        (r.val + 1) % 5 = r'.val ∨ (j = j' ∧ (r.val + 2) % 5 = r'.val)
    | Sum.inl (_, r), Sum.inr (r', _) => (r'.val + 1) % 5 = r.val
    | Sum.inr (r, _), Sum.inl (_, r') => r = r'
    | Sum.inr _, Sum.inr _ => False
  loopless := fun u h => by
    rcases u with ⟨j, r⟩ | ⟨r, a⟩
    · dsimp only at h; rcases h with h1 | ⟨_, h2⟩ <;> omega
    · exact h

lemma d5BlockDigraph_isOriented (q : ℕ) : (d5BlockDigraph q).IsOriented := by
  intro u v huv hvu
  rcases u with ⟨j, r⟩ | ⟨r, a⟩ <;> rcases v with ⟨j', r'⟩ | ⟨r', a'⟩
  · dsimp only [d5BlockDigraph] at huv hvu
    rcases huv with h1 | ⟨_, h1⟩ <;> rcases hvu with h2 | ⟨_, h2⟩ <;> omega
  · dsimp only [d5BlockDigraph] at huv hvu; subst hvu; omega
  · dsimp only [d5BlockDigraph] at huv hvu; subst huv; omega
  · exact huv

/-- Predicate identifying the `5q` copy-internal `I(5, 2)` triangles of `D_{5block}(q)`. -/
def isD5CopyTri {q : ℕ} (T : DirTri (d5BlockDigraph q)) : Prop :=
  ∃ (j : Fin q) (r : Fin 5),
    T = mkTri (d5BlockDigraph q)
      (a := Sum.inl (j, r))
      (b := Sum.inl (j, ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
      (c := Sum.inl (j, ⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩))
      (Or.inl rfl)
      (Or.inr ⟨rfl, by dsimp only; omega⟩)
      (Or.inr ⟨rfl, by dsimp only; omega⟩)

/-- Predicate identifying the `5q³` tripartite block triangles of `D_{5block}(q)`. -/
def isD5BlockTri {q : ℕ} (T : DirTri (d5BlockDigraph q)) : Prop :=
  ∃ (r : Fin 5) (j j' a : Fin q),
    T = mkTri (d5BlockDigraph q)
      (a := Sum.inl (j, r))
      (b := Sum.inl (j', ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
      (c := Sum.inr (r, a))
      (Or.inl rfl) rfl rfl

private lemma fin5_step_sum_zero {r₁ r₂ r₃ : Fin 5}
    (h12 : (r₁.val + 1) % 5 = r₂.val ∨ (r₁.val + 2) % 5 = r₂.val)
    (h23 : (r₂.val + 1) % 5 = r₃.val ∨ (r₂.val + 2) % 5 = r₃.val)
    (h31 : (r₃.val + 1) % 5 = r₁.val ∨ (r₃.val + 2) % 5 = r₁.val) :
    ((r₁.val + 1) % 5 = r₂.val ∧ (r₂.val + 2) % 5 = r₃.val ∧ (r₃.val + 2) % 5 = r₁.val) ∨
    ((r₁.val + 2) % 5 = r₂.val ∧ (r₂.val + 1) % 5 = r₃.val ∧ (r₃.val + 2) % 5 = r₁.val) ∨
    ((r₁.val + 2) % 5 = r₂.val ∧ (r₂.val + 2) % 5 = r₃.val ∧ (r₃.val + 1) % 5 = r₁.val) := by
  rcases h12 with h1 | h1 <;> rcases h23 with h2 | h2 <;> rcases h31 with h3 | h3
  · omega
  · omega
  · omega
  · exact Or.inl ⟨h1, h2, h3⟩
  · omega
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · omega

private lemma mkTri_eq_of_cyclic {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} (T : DirTri D) {a b c : W}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a)
    (hrot : (T.1.1, T.1.2.1, T.1.2.2) = (a, b, c) ∨
            (T.1.1, T.1.2.1, T.1.2.2) = (b, c, a) ∨
            (T.1.1, T.1.2.1, T.1.2.2) = (c, a, b)) :
    T = mkTri D hab hbc hca := by
  have hne : (⟨(a, b), hab⟩ : Arc D) ≠ ⟨(b, c), hbc⟩ := by
    intro h
    have hab_eq : a = b := congrArg (fun e : Arc D => e.1.1) h
    exact D.loopless a (hab_eq ▸ hab)
  refine dirTri_unique_of_two_arcs_general hne ?_ ?_
    ((triHasArc_mkTri hab hbc hca _).mpr (Or.inl rfl))
    ((triHasArc_mkTri hab hbc hca _).mpr (Or.inr (Or.inl rfl)))
  · rcases hrot with h | h | h
    · have h1 : T.1.1 = a := congrArg Prod.fst h
      have h2 : T.1.2.1 = b := congrArg (fun x => x.2.1) h
      exact Or.inl (by simp [h1, h2])
    · have h1 : T.1.1 = b := congrArg Prod.fst h
      have h3 : T.1.2.2 = a := congrArg (fun x => x.2.2) h
      exact Or.inr (Or.inr (by simp [h3, h1]))
    · have h2 : T.1.2.1 = a := congrArg (fun x => x.2.1) h
      have h3 : T.1.2.2 = b := congrArg (fun x => x.2.2) h
      exact Or.inr (Or.inl (by simp [h2, h3]))
  · rcases hrot with h | h | h
    · have h2 : T.1.2.1 = b := congrArg (fun x => x.2.1) h
      have h3 : T.1.2.2 = c := congrArg (fun x => x.2.2) h
      exact Or.inr (Or.inl (by simp [h2, h3]))
    · have h1 : T.1.1 = b := congrArg Prod.fst h
      have h2 : T.1.2.1 = c := congrArg (fun x => x.2.1) h
      exact Or.inl (by simp [h1, h2])
    · have h1 : T.1.1 = c := congrArg Prod.fst h
      have h3 : T.1.2.2 = b := congrArg (fun x => x.2.2) h
      exact Or.inr (Or.inr (by simp [h3, h1]))

/-- **Theorem 2.3(1) — Full Oriented `D_{5block}(q)` Zero-Parasitic-`C₃` & Exact `ν = 5q²`:**
For every `q ≥ 2`, `d5BlockDigraph q` is oriented, EVERY directed triangle is either a copy
triangle (`isD5CopyTri`) or a block triangle (`isD5BlockTri`) (zero parasitic `C₃`s),
the exact full triangle count is `5 * q + 5 * q ^ 3`, and `nuC3 (d5BlockDigraph q) = 5 * q ^ 2`. -/
theorem full_oriented_D5block_no_parasitic_C3 {q : ℕ} (hq : 2 ≤ q) :
    (d5BlockDigraph q).IsOriented ∧
    (∀ T : DirTri (d5BlockDigraph q), isD5CopyTri T ∨ isD5BlockTri T) ∧
    Fintype.card (DirTri (d5BlockDigraph q)) = 5 * q + 5 * q ^ 3 ∧
    nuC3 (d5BlockDigraph q) = 5 * q ^ 2 := by
  let D := d5BlockDigraph q
  have hOr : D.IsOriented := d5BlockDigraph_isOriented q
  have hclass : ∀ T : DirTri D, isD5CopyTri T ∨ isD5BlockTri T := by
    intro T
    rcases hv1 : T.1.1 with ⟨j1, r1⟩ | ⟨r1, a1⟩ <;>
    rcases hv2 : T.1.2.1 with ⟨j2, r2⟩ | ⟨r2, a2⟩ <;>
    rcases hv3 : T.1.2.2 with ⟨j3, r3⟩ | ⟨r3, a3⟩
    · -- All three in `inl`: steps in `{+1, +2}` summing to `0 mod 5` => one `+1` and two `+2`s!
      have h12 : D.adj (Sum.inl (j1, r1)) (Sum.inl (j2, r2)) := hv1 ▸ hv2 ▸ T.2.1
      have h23 : D.adj (Sum.inl (j2, r2)) (Sum.inl (j3, r3)) := hv2 ▸ hv3 ▸ T.2.2.1
      have h31 : D.adj (Sum.inl (j3, r3)) (Sum.inl (j1, r1)) := hv3 ▸ hv1 ▸ T.2.2.2.1
      dsimp only [D, d5BlockDigraph] at h12 h23 h31
      have hs := fin5_step_sum_zero
        (h12.imp id And.right) (h23.imp id And.right) (h31.imp id And.right)
      left
      rcases hs with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
      · have hj23 : j2 = j3 := (h23.resolve_left (by omega)).1
        have hj31 : j3 = j1 := (h31.resolve_left (by omega)).1
        subst hj31; subst hj23
        refine ⟨j2, r1, mkTri_eq_of_cyclic T _ _ _ (Or.inl ?_)⟩
        have hr2 : r2 = ⟨(r1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext s1.symm
        have hr3 : r3 = ⟨(r1.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
        simp [hv1, hv2, hv3, hr2, hr3]
      · have hj12 : j1 = j2 := (h12.resolve_left (by omega)).1
        have hj31 : j3 = j1 := (h31.resolve_left (by omega)).1
        subst hj12; subst hj31
        refine ⟨j3, r2, mkTri_eq_of_cyclic T _ _ _ (Or.inr (Or.inr ?_))⟩
        have hr3 : r3 = ⟨(r2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext s2.symm
        have hr1 : r1 = ⟨(r2.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
        simp [hv1, hv2, hv3, hr3, hr1]
      · have hj12 : j1 = j2 := (h12.resolve_left (by omega)).1
        have hj23 : j2 = j3 := (h23.resolve_left (by omega)).1
        subst hj12; subst hj23
        refine ⟨j1, r3, mkTri_eq_of_cyclic T _ _ _ (Or.inr (Or.inl ?_))⟩
        have hr1 : r1 = ⟨(r3.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext s3.symm
        have hr2 : r2 = ⟨(r3.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
        simp [hv1, hv2, hv3, hr1, hr2]
    · -- `v3 = inr (r3, a3)`: `v3 → v1` forces `r3 = r1`, `v2 → v3` forces `r2 = r1 + 1`.
      have h23 : D.adj (Sum.inl (j2, r2)) (Sum.inr (r3, a3)) := hv2 ▸ hv3 ▸ T.2.2.1
      have h31 : D.adj (Sum.inr (r3, a3)) (Sum.inl (j1, r1)) := hv3 ▸ hv1 ▸ T.2.2.2.1
      dsimp only [D, d5BlockDigraph] at h23 h31
      subst h31
      right
      refine ⟨r3, j1, j2, a3, mkTri_eq_of_cyclic T _ _ _ (Or.inl ?_)⟩
      have hr2 : r2 = ⟨(r3.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext h23.symm
      simp [hv1, hv2, hv3, hr2]
    · -- `v2 = inr (r2, a2)`: `v2 → v3` forces `r2 = r3`, `v1 → v2` forces `r1 = r2 + 1`.
      have h12 : D.adj (Sum.inl (j1, r1)) (Sum.inr (r2, a2)) := hv1 ▸ hv2 ▸ T.2.1
      have h23 : D.adj (Sum.inr (r2, a2)) (Sum.inl (j3, r3)) := hv2 ▸ hv3 ▸ T.2.2.1
      dsimp only [D, d5BlockDigraph] at h12 h23
      subst h23
      right
      refine ⟨r2, j3, j1, a2, mkTri_eq_of_cyclic T _ _ _ (Or.inr (Or.inl ?_))⟩
      have hr1 : r1 = ⟨(r2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext h12.symm
      simp [hv1, hv2, hv3, hr1]
    · exact absurd (hv2 ▸ hv3 ▸ T.2.2.1) (by simp [D, d5BlockDigraph])
    · -- `v1 = inr (r1, a1)`: `v1 → v2` forces `r1 = r2`, `v3 → v1` forces `r3 = r1 + 1`.
      have h12 : D.adj (Sum.inr (r1, a1)) (Sum.inl (j2, r2)) := hv1 ▸ hv2 ▸ T.2.1
      have h31 : D.adj (Sum.inl (j3, r3)) (Sum.inr (r1, a1)) := hv3 ▸ hv1 ▸ T.2.2.2.1
      dsimp only [D, d5BlockDigraph] at h12 h31
      subst h12
      right
      refine ⟨r1, j2, j3, a1, mkTri_eq_of_cyclic T _ _ _ (Or.inr (Or.inr ?_))⟩
      have hr3 : r3 = ⟨(r1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext h31.symm
      simp [hv1, hv2, hv3, hr3]
    · exact absurd (hv3 ▸ hv1 ▸ T.2.2.2.1) (by simp [D, d5BlockDigraph])
    · exact absurd (hv1 ▸ hv2 ▸ T.2.1) (by simp [D, d5BlockDigraph])
    · exact absurd (hv1 ▸ hv2 ▸ T.2.1) (by simp [D, d5BlockDigraph])
  -- Bijection `(Fin q × Fin 5) ⊕ (Fin 5 × Fin q × Fin q × Fin q) → DirTri D` for exact count.
  let mkCopy : Fin q × Fin 5 → DirTri D := fun ⟨j, r⟩ =>
    mkTri D (a := Sum.inl (j, r))
      (b := Sum.inl (j, ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
      (c := Sum.inl (j, ⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩))
      (Or.inl rfl) (Or.inr ⟨rfl, by dsimp only; omega⟩) (Or.inr ⟨rfl, by dsimp only; omega⟩)
  let mkBlock : Fin 5 × Fin q × Fin q × Fin q → DirTri D := fun ⟨r, j, j', a⟩ =>
    mkTri D (a := Sum.inl (j, r))
      (b := Sum.inl (j', ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
      (c := Sum.inr (r, a)) (Or.inl rfl) rfl rfl
  have hcopy_inj : Function.Injective mkCopy := by
    intro ⟨j1, r1⟩ ⟨j2, r2⟩ heq
    have hrim : triHasArc D (mkCopy (j2, r2))
        ⟨(Sum.inl (j1, r1), Sum.inl (j1, ⟨(r1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)), Or.inl rfl⟩ := by
      rw [← heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
    rcases (triHasArc_mkTri _ _ _ _).mp hrim with h | h | h
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1.1 h.1.2
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      have hr1 : r1.val = (r2.val + 1) % 5 := congrArg Fin.val h.1.2
      have hr2 : (r1.val + 1) % 5 = (r2.val + 3) % 5 := congrArg Fin.val h.2.2
      omega
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      have hr1 : r1.val = (r2.val + 3) % 5 := congrArg Fin.val h.1.2
      have hr2 : (r1.val + 1) % 5 = r2.val := congrArg Fin.val h.2.2
      omega
  have hblock_inj : Function.Injective mkBlock := by
    intro ⟨r1, j1, j1', a1⟩ ⟨r2, j2, j2', a2⟩ heq
    have ha : triHasArc D (mkBlock (r2, j2, j2', a2))
        ⟨(Sum.inl (j1', ⟨(r1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩), Sum.inr (r1, a1)), rfl⟩ := by
      rw [← heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inl rfl))
    have hb : triHasArc D (mkBlock (r2, j2, j2', a2))
        ⟨(Sum.inr (r1, a1), Sum.inl (j1, r1)), rfl⟩ := by
      rw [← heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inr rfl))
    rcases (triHasArc_mkTri _ _ _ _).mp ha with h | h | h
    · simp at h
    · simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      rcases (triHasArc_mkTri _ _ _ _).mp hb with h' | h' | h'
      · simp at h'
      · simp at h'
      · simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ := h'
        obtain ⟨⟨rfl, _⟩, ⟨_, _⟩⟩ := h
        rfl
    · simp at h
  have hdisj_cb : ∀ x y, mkCopy x ≠ mkBlock y := by
    intro ⟨j, r⟩ ⟨r', j1, j2, a⟩ heq
    have ha : triHasArc D (mkCopy (j, r)) ⟨(Sum.inr (r', a), Sum.inl (j1, r')), rfl⟩ := by
      rw [heq]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inr (Or.inr rfl))
    rcases (triHasArc_mkTri _ _ _ _).mp ha with h | h | h <;> simp at h
  let fSum : (Fin q × Fin 5) ⊕ (Fin 5 × Fin q × Fin q × Fin q) → DirTri D
    | Sum.inl x => mkCopy x
    | Sum.inr y => mkBlock y
  have hfSum_bij : Function.Bijective fSum := by
    refine ⟨?_, ?_⟩
    · intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (hcopy_inj h)
      · exact (hdisj_cb _ _ h).elim
      · exact (hdisj_cb _ _ h.symm).elim
      · exact congrArg Sum.inr (hblock_inj h)
    · intro T
      rcases hclass T with ⟨j, r, hT⟩ | ⟨r, j, j', a, hT⟩
      · exact ⟨Sum.inl (j, r), hT.symm⟩
      · exact ⟨Sum.inr (r, j, j', a), hT.symm⟩
  have hcard : Fintype.card (DirTri D) = 5 * q + 5 * q ^ 3 := by
    rw [← Fintype.card_of_bijective hfSum_bij]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  -- Exact packing number `nuC3 D = 5 * q ^ 2`:
  -- Upper bound: the `5 * q ^ 2` rim arcs `U_r → U_{r+1}` cover EVERY triangle of `D`!
  let rimArcs : Finset (Arc D) := Finset.univ.filter fun e : Arc D =>
    ∃ (j j' : Fin q) (r : Fin 5),
      e.1 = (Sum.inl (j, r), Sum.inl (j', ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
  have hrim_card : rimArcs.card = 5 * q ^ 2 := by
    have hbij : (Finset.univ : Finset (Fin 5 × Fin q × Fin q)).card = rimArcs.card := by
      refine Finset.card_bij
        (fun x _ => (⟨(Sum.inl (x.2.1, x.1), Sum.inl (x.2.2, ⟨(x.1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)),
          Or.inl rfl⟩ : Arc D))
        (fun ⟨r, j, j'⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, j', r, rfl⟩)
        (fun ⟨r1, j1, j1'⟩ _ ⟨r2, j2, j2'⟩ _ heq => by
          have hv := congrArg Subtype.val heq
          simp only [Prod.mk.injEq, Sum.inl.injEq] at hv
          exact Prod.ext hv.1.2 (Prod.ext hv.1.1 hv.2.1))
        (fun e he => by
          obtain ⟨j, j', r, hs⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(r, j, j'), Finset.mem_univ _, Subtype.ext hs.symm⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hrim_cov : IsTriCover D Finset.univ rimArcs := by
    intro T _
    rcases hclass T with ⟨j, r, hT⟩ | ⟨r, j, j', a, hT⟩
    · refine ⟨⟨(Sum.inl (j, r), Sum.inl (j, ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)),
        Or.inl rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, j, r, rfl⟩, ?_⟩
      rw [hT]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
    · refine ⟨⟨(Sum.inl (j, r), Sum.inl (j', ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)),
        Or.inl rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, j', r, rfl⟩, ?_⟩
      rw [hT]; exact (triHasArc_mkTri _ _ _ _).mpr (Or.inl rfl)
  have hnu_le : nuC3 D ≤ 5 * q ^ 2 := by
    rw [← nuSel_univ_eq_nuC3, ← hrim_card]
    exact (FractionalAndTournamentGap.nuSel_le_tauSel D Finset.univ).trans (tauSel_le_card hrim_cov)
  -- Lower bound: Latin-square packing `mkBlock (r, j, j', (j + j') mod q)` of exact size `5 * q ^ 2`!
  let packMap : Fin 5 × Fin q × Fin q → DirTri D := fun ⟨r, j, j'⟩ =>
    mkBlock (r, j, j', ⟨(j.val + j'.val) % q, Nat.mod_lt _ (by omega)⟩)
  have hpack_disj : ∀ x₁ x₂ : Fin 5 × Fin q × Fin q, x₁ ≠ x₂ →
      Disjoint (triArcs D (packMap x₁)) (triArcs D (packMap x₂)) := by
    rintro ⟨r1, j1, j1'⟩ ⟨r2, j2, j2'⟩ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_triArcs] at he1 he2
    rcases (triHasArc_mkTri _ _ _ _).mp he1 with h1 | h1 | h1 <;>
    rcases (triHasArc_mkTri _ _ _ _).mp he2 with h2 | h2 | h2
    · have heq := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
      exact hne (Prod.ext heq.1.2 (Prod.ext heq.1.1 heq.2.1))
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq
      obtain ⟨⟨hj', _⟩, ⟨hr, hsum⟩⟩ := heq
      have hj1_eq : j1 = j2 := by
        apply Fin.ext
        have h1' : j1.val < q := j1.2
        have h2' : j2.val < q := j2.2
        rw [hj'] at hsum
        have hsub : (j1.val + j2'.val) % q = (j2.val + j2'.val) % q := hsum
        by_contra hne_j
        have hmod : ∀ a b c : ℕ, a < q → b < q → (a + c) % q = (b + c) % q → a = b := by
          intro a b c ha hb hmod
          have h1m : ((a + c) + (q - c % q)) % q = ((b + c) + (q - c % q)) % q := by
            rw [Nat.add_mod, hmod, ← Nat.add_mod]
          have hsimp : ∀ x : ℕ, x < q → ((x + c) + (q - c % q)) % q = x := by
            intro x hx
            have hc : c % q < q := Nat.mod_lt c (by omega)
            have hdiv : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
            have hrew : (x + c) + (q - c % q) = x + q * (c / q + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
          rw [hsimp a ha, hsimp b hb] at h1m
          exact h1m
        exact hne_j (hmod j1.val j2.val j2'.val h1' h2' hsub)
      exact hne (Prod.ext (Fin.ext hr) (Prod.ext hj1_eq (Fin.ext hj')))
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2; simp at heq
    · have heq := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq
      obtain ⟨⟨hr, hsum⟩, ⟨hj, _⟩⟩ := heq
      have hj'_eq : j1' = j2' := by
        apply Fin.ext
        have h1' : j1'.val < q := j1'.2
        have h2' : j2'.val < q := j2'.2
        rw [hj] at hsum
        have hmod : ∀ a b c : ℕ, a < q → b < q → (c + a) % q = (c + b) % q → a = b := by
          intro a b c ha hb hmod
          have h1m : ((c + a) + (q - c % q)) % q = ((c + b) + (q - c % q)) % q := by
            rw [Nat.add_mod, hmod, ← Nat.add_mod]
          have hsimp : ∀ x : ℕ, x < q → ((c + x) + (q - c % q)) % q = x := by
            intro x hx
            have hc : c % q < q := Nat.mod_lt c (by omega)
            have hdiv : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
            have hrew : (c + x) + (q - c % q) = x + q * (c / q + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
          rw [hsimp a ha, hsimp b hb] at h1m
          exact h1m
        exact hmod j1'.val j2'.val j2.val h1' h2' hsum
      exact hne (Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hj) hj'_eq))
  have hpack_inj : Function.Injective packMap := fun x₁ x₂ h => by
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (packMap x₁)
    exact Finset.disjoint_left.mp (hpack_disj x₁ x₂ hne) he (h ▸ he)
  let P : Finset (DirTri D) := Finset.univ.image packMap
  have hP_pack : IsTriPacking D Finset.univ P := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
    exact hpack_disj x₁ x₂ fun h => hne (congrArg packMap h)
  have hnu_ge : 5 * q ^ 2 ≤ nuC3 D := by
    rw [← nuSel_univ_eq_nuC3]
    have hcardP : P.card = 5 * q ^ 2 := by
      rw [Finset.card_image_of_injective _ hpack_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    rw [← hcardP]
    exact card_le_nuSel hP_pack
  exact ⟨hOr, hclass, hcard, le_antisymm hnu_le hnu_ge⟩

/-! ### MOLS Projective Blowup `F_MOLS(p)` — Obstruction C1 (Degenerate-Dual Separation) -/

/-- Vertex type of the MOLS blowup `F_MOLS(p)`: `U_0..U_4` (`inl (r, x)`) and `W_0..W_4`
(`inr (r, y)`), each indexed by `ZMod p`. -/
abbrev MOLSVert (p : ℕ) : Type := (Fin 5 × ZMod p) ⊕ (Fin 5 × ZMod p)

/-- Oriented host digraph for `F_MOLS(p)`: all rim steps `+1` and spoke steps `+2` on `U_0..U_4`,
plus five tripartite blocks `(U_r, U_{r+1}, W_r)`. -/
def molsDigraph (p : ℕ) : Digraph (MOLSVert p) where
  adj u v :=
    match u, v with
    | Sum.inl (r, _), Sum.inl (r', _) =>
        (r.val + 1) % 5 = r'.val ∨ (r.val + 2) % 5 = r'.val
    | Sum.inl (r, _), Sum.inr (r', _) => (r'.val + 1) % 5 = r.val
    | Sum.inr (r, _), Sum.inl (r', _) => r = r'
    | Sum.inr _, Sum.inr _ => False
  loopless := fun u h => by
    rcases u with ⟨r, _⟩ | ⟨r, _⟩
    · dsimp only at h; rcases h with h1 | h2 <;> omega
    · exact h

lemma molsDigraph_isOriented (p : ℕ) : (molsDigraph p).IsOriented := by
  intro u v huv hvu
  rcases u with ⟨r, _⟩ | ⟨r, _⟩ <;> rcases v with ⟨r', _⟩ | ⟨r', _⟩
  · dsimp only [molsDigraph] at huv hvu
    rcases huv with h1 | h1 <;> rcases hvu with h2 | h2 <;> omega
  · dsimp only [molsDigraph] at huv hvu; subst hvu; omega
  · dsimp only [molsDigraph] at huv hvu; subst huv; omega
  · exact huv

/-- MOLS affine coordinate `ψ_r(a, b)` for `r ∈ Fin 5`. -/
def molsCoord {p : ℕ} (a b : ZMod p) : Fin 5 → ZMod p
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => a + b
  | ⟨3, _⟩ => a + 2 * b
  | ⟨4, _⟩ => a + 3 * b

private lemma molsCoord_pair_inj {p : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    {r₁ r₂ : Fin 5} (hne : r₁ ≠ r₂) {a₁ b₁ a₂ b₂ : ZMod p}
    (h1 : molsCoord a₁ b₁ r₁ = molsCoord a₂ b₂ r₁)
    (h2 : molsCoord a₁ b₁ r₂ = molsCoord a₂ b₂ r₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  fin_cases r₁ <;> fin_cases r₂
  all_goals first
    | exact (hne rfl).elim
    | (simp only [molsCoord] at h1 h2; exact ⟨h1, h2⟩)
    | (simp only [molsCoord] at h1 h2; exact ⟨h2, h1⟩)
    | (simp only [molsCoord] at h1 h2
       have hb : b₁ = b₂ := by
         have hsub : (b₁ - b₂) * 1 = 0 ∨ (b₁ - b₂) * 2 = 0 ∨ (b₁ - b₂) * 3 = 0 := by
           try (left; linear_combination h1)
           try (left; linear_combination h2)
           try (left; linear_combination h2 - h1)
           try (left; linear_combination h1 - h2)
           try (right; left; linear_combination h2 - h1)
           try (right; left; linear_combination h1 - h2)
           try (right; right; linear_combination h2 - h1)
           try (right; right; linear_combination h1 - h2)
         rcases hsub with hs | hs | hs
         · exact sub_eq_zero.mp (by simpa using hs)
         · exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right h2ne)
         · exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right h3ne)
       have ha : a₁ = a₂ := by
         try exact h1
         try exact h2
         try (linear_combination h1 - hb)
         try (linear_combination h1 - 2 * hb)
         try (linear_combination h1 - 3 * hb)
         try (linear_combination h2 - hb)
         try (linear_combination h2 - 2 * hb)
         try (linear_combination h2 - 3 * hb)
       exact ⟨ha, hb⟩)

/-- Single `I(5, 2)` triangle inside copy `(a, b)` at rim step `r ∈ Fin 5`. -/
noncomputable def molsCopyTri (p : ℕ) [NeZero p] (a b : ZMod p) (r : Fin 5) :
    DirTri (molsDigraph p) :=
  let r1 : Fin 5 := ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
  let r3 : Fin 5 := ⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
  mkTri (molsDigraph p)
    (a := Sum.inl (r, molsCoord a b r))
    (b := Sum.inl (r1, molsCoord a b r1))
    (c := Sum.inl (r3, molsCoord a b r3))
    (Or.inl rfl) (Or.inr (by dsimp only [r1, r3]; omega)) (Or.inr (by dsimp only [r1, r3]; omega))

/-- Single tripartite block triangle in `B_r` on `(u_r, u_{r+1}, w_r)`. -/
noncomputable def molsBlockTri (p : ℕ) [NeZero p] (r : Fin 5) (x y z : ZMod p) :
    DirTri (molsDigraph p) :=
  let r1 : Fin 5 := ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
  mkTri (molsDigraph p)
    (a := Sum.inl (r, x)) (b := Sum.inl (r1, y)) (c := Sum.inr (r, z))
    (Or.inl rfl) rfl rfl

/-- The `p²` pairwise arc-disjoint copies of `I(5, 2)` in `F_MOLS(p)`. -/
noncomputable def molsEP (p : ℕ) [NeZero p] : Finset (DirTri (molsDigraph p)) :=
  Finset.univ.image fun t : ZMod p × ZMod p × Fin 5 => molsCopyTri p t.1 t.2.1 t.2.2

/-- The five tripartite blocks `B_0 ∪ ... ∪ B_4` in `F_MOLS(p)`. -/
noncomputable def molsBlocks (p : ℕ) [NeZero p] : Finset (DirTri (molsDigraph p)) :=
  Finset.univ.image fun t : Fin 5 × ZMod p × ZMod p × ZMod p =>
    molsBlockTri p t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The combined MOLS family `F_MOLS(p) := E_p ∪ B_0..B_4`. -/
noncomputable def molsFamily (p : ℕ) [NeZero p] : Finset (DirTri (molsDigraph p)) :=
  molsEP p ∪ molsBlocks p

private lemma triHasArc_molsCopyTri (p : ℕ) [NeZero p] (a b : ZMod p) (r : Fin 5)
    (e : Arc (molsDigraph p)) :
    triHasArc (molsDigraph p) (molsCopyTri p a b r) e ↔
      e.1 = (Sum.inl (r, molsCoord a b r),
             Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩,
               molsCoord a b ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
      e.1 = (Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩,
               molsCoord a b ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩),
             Sum.inl (⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩,
               molsCoord a b ⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
      e.1 = (Sum.inl (⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩,
               molsCoord a b ⟨(r.val + 3) % 5, Nat.mod_lt _ (by omega)⟩),
             Sum.inl (r, molsCoord a b r)) := by
  dsimp only [molsCopyTri]
  exact triHasArc_mkTri _ _ _ e

private lemma triHasArc_molsBlockTri (p : ℕ) [NeZero p] (r : Fin 5) (x y z : ZMod p)
    (e : Arc (molsDigraph p)) :
    triHasArc (molsDigraph p) (molsBlockTri p r x y z) e ↔
      e.1 = (Sum.inl (r, x), Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y)) ∨
      e.1 = (Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y), Sum.inr (r, z)) ∨
      e.1 = (Sum.inr (r, z), Sum.inl (r, x)) := by
  dsimp only [molsBlockTri]
  exact triHasArc_mkTri _ _ _ e

private lemma molsCopyTri_disj_ab (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (a₁ b₁ a₂ b₂ : ZMod p) (r₁ r₂ : Fin 5) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (triArcs (molsDigraph p) (molsCopyTri p a₁ b₁ r₁))
      (triArcs (molsDigraph p) (molsCopyTri p a₂ b₂ r₂)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_triArcs] at he1 he2
  rcases (triHasArc_molsCopyTri p a₁ b₁ r₁ e).mp he1 with h1 | h1 | h1 <;>
  rcases (triHasArc_molsCopyTri p a₂ b₂ r₂ e).mp he2 with h2 | h2 | h2
  all_goals
    have heq := h1.symm.trans h2
    simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
    obtain ⟨⟨hrA, hxA⟩, ⟨hrB, hxB⟩⟩ := heq
    rw [← hrA] at hxA
    rw [← hrB] at hxB
    obtain ⟨ha, hb⟩ := molsCoord_pair_inj hp5
      (by intro h; simp only [Fin.ext_iff] at h; omega) hxA hxB
    exact hne (Prod.ext ha hb)

private lemma molsCopyTri_inj (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    Function.Injective (fun t : ZMod p × ZMod p × Fin 5 => molsCopyTri p t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, b₁, r₁⟩ ⟨a₂, b₂, r₂⟩ heq
  dsimp only at heq
  by_cases hab : (a₁, b₁) = (a₂, b₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    let e_rim : Arc (molsDigraph p) :=
      ⟨(Sum.inl (r₁, molsCoord a₁ b₁ r₁),
        Sum.inl (⟨(r₁.val + 1) % 5, Nat.mod_lt _ (by omega)⟩,
          molsCoord a₁ b₁ ⟨(r₁.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)), Or.inl rfl⟩
    have hrim : triHasArc (molsDigraph p) (molsCopyTri p a₁ b₁ r₂) e_rim := by
      rw [← heq]; exact (triHasArc_molsCopyTri p a₁ b₁ r₁ e_rim).mpr (Or.inl rfl)
    rcases (triHasArc_molsCopyTri p a₁ b₁ r₂ e_rim).mp hrim with h | h | h
    · simp only [e_rim, Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext rfl (Prod.ext rfl h.1.1)
    · simp only [e_rim, Prod.mk.injEq, Sum.inl.injEq] at h
      have h1 : r₁.val = (r₂.val + 1) % 5 := congrArg Fin.val h.1.1
      have h2 : (r₁.val + 1) % 5 = (r₂.val + 3) % 5 := congrArg Fin.val h.2.1
      omega
    · simp only [e_rim, Prod.mk.injEq, Sum.inl.injEq] at h
      have h1 : r₁.val = (r₂.val + 3) % 5 := congrArg Fin.val h.1.1
      have h2 : (r₁.val + 1) % 5 = r₂.val := congrArg Fin.val h.2.1
      omega
  · exfalso
    obtain ⟨e, he⟩ := triArcs_nonempty (molsCopyTri p a₁ b₁ r₁)
    exact Finset.disjoint_left.mp (molsCopyTri_disj_ab p hp5 a₁ b₁ a₂ b₂ r₁ r₂ hab) he (heq ▸ he)

private lemma molsEP_tau_eq (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    tauSel (molsDigraph p) (molsEP p) = 3 * p ^ 2 := by
  let D := molsDigraph p
  let copyF (ab : ZMod p × ZMod p) : Finset (DirTri D) :=
    Finset.univ.image fun r : Fin 5 => molsCopyTri p ab.1 ab.2 r
  have hcopy_tau : ∀ ab : ZMod p × ZMod p, tauSel D (copyF ab) = 3 := by
    intro ⟨a, b⟩
    apply le_antisymm
    · let c01 : Arc D := ⟨(Sum.inl (0, molsCoord a b 0), Sum.inl (1, molsCoord a b 1)), Or.inl rfl⟩
      let c02 : Arc D := ⟨(Sum.inl (0, molsCoord a b 0), Sum.inl (2, molsCoord a b 2)), Or.inr rfl⟩
      let c41 : Arc D := ⟨(Sum.inl (4, molsCoord a b 4), Sum.inl (1, molsCoord a b 1)), Or.inr rfl⟩
      have hcov3 : IsTriCover D (copyF (a, b)) {c01, c02, c41} := by
        intro T hT
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hT
        fin_cases r
        · exact ⟨c01, by simp, (triHasArc_molsCopyTri p a b 0 c01).mpr (Or.inl rfl)⟩
        · exact ⟨c41, by simp, (triHasArc_molsCopyTri p a b 1 c41).mpr (Or.inr (Or.inr rfl))⟩
        · exact ⟨c02, by simp, (triHasArc_molsCopyTri p a b 2 c02).mpr (Or.inr (Or.inr rfl))⟩
        · exact ⟨c41, by simp, (triHasArc_molsCopyTri p a b 3 c41).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨c02, by simp, (triHasArc_molsCopyTri p a b 4 c02).mpr (Or.inr (Or.inl rfl))⟩
      exact (tauSel_le_card hcov3).trans (by
        calc ({c01, c02, c41} : Finset (Arc D)).card ≤ 1 + ({c02, c41} : Finset (Arc D)).card :=
              Finset.card_insert_le _ _
          _ ≤ 1 + (1 + ({c41} : Finset (Arc D)).card) := Nat.add_le_add_left (Finset.card_insert_le _ _) _
          _ = 3 := by simp)
    · obtain ⟨C, hC_cov, hC_card⟩ := exists_min_triCover D (copyF (a, b))
      rw [← hC_card]
      have hhit_le2 : ∀ e : Arc D,
          (Finset.univ.filter fun r : Fin 5 => triHasArc D (molsCopyTri p a b r) e).card ≤ 2 := by
        intro e
        have hsub : (Finset.univ.filter fun r : Fin 5 => triHasArc D (molsCopyTri p a b r) e) ⊆
            match e.1 with
            | (Sum.inl (r, _), Sum.inl (r', _)) =>
                if (r.val + 1) % 5 = r'.val then {r}
                else {⟨(r.val + 4) % 5, Nat.mod_lt _ (by omega)⟩,
                      ⟨(r.val + 2) % 5, Nat.mod_lt _ (by omega)⟩}
            | _ => ∅ := by
          intro r hr
          have hhas := (Finset.mem_filter.mp hr).2
          rcases (triHasArc_molsCopyTri p a b r e).mp hhas with h | h | h
          · rw [h]; simp only [↓reduceIte, Finset.mem_singleton]
          · rw [h]
            have hne : ((r.val + 1) % 5 + 1) % 5 ≠ (r.val + 3) % 5 := by omega
            simp only [hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            left; omega
          · rw [h]
            have hne : ((r.val + 3) % 5 + 1) % 5 ≠ r.val := by omega
            simp only [hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            right; omega
        refine (Finset.card_le_card hsub).trans ?_
        rcases e.1 with ⟨u, v⟩
        rcases u with ⟨r, _⟩ | _ <;> rcases v with ⟨r', _⟩ | _
        · dsimp only; split_ifs
          · simp
          · exact (Finset.card_insert_le _ _).trans (by simp)
        · simp
        · simp
        · simp
      have h5 : 5 ≤ ∑ e ∈ C,
          (Finset.univ.filter fun r : Fin 5 => triHasArc D (molsCopyTri p a b r) e).card := by
        have hcov5 : (Finset.univ : Finset (Fin 5)) ⊆
            C.biUnion fun e => Finset.univ.filter fun r : Fin 5 =>
              triHasArc D (molsCopyTri p a b r) e := by
          intro r _
          obtain ⟨e, heC, heT⟩ := hC_cov (molsCopyTri p a b r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩⟩
        calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
          _ ≤ (C.biUnion fun e => Finset.univ.filter fun r : Fin 5 =>
                triHasArc D (molsCopyTri p a b r) e).card := Finset.card_le_card hcov5
          _ ≤ ∑ e ∈ C, (Finset.univ.filter fun r : Fin 5 =>
                triHasArc D (molsCopyTri p a b r) e).card := Finset.card_biUnion_le
      have h2C : ∑ e ∈ C,
          (Finset.univ.filter fun r : Fin 5 => triHasArc D (molsCopyTri p a b r) e).card ≤
          2 * C.card := by
        calc _ ≤ ∑ _e ∈ C, 2 := Finset.sum_le_sum fun e _ => hhit_le2 e
          _ = 2 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
  have hE_biUnion : molsEP p = (Finset.univ : Finset (ZMod p × ZMod p)).biUnion copyF := by
    ext T
    simp only [molsEP, copyF, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Prod.exists]
  have htau_biUnion : ∀ S : Finset (ZMod p × ZMod p),
      tauSel D (S.biUnion copyF) = ∑ ab ∈ S, tauSel D (copyF ab) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert ab S hab ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hab]
      have hdisj : ∀ T₁ ∈ copyF ab, ∀ T₂ ∈ S.biUnion copyF,
          Disjoint (triArcs D T₁) (triArcs D T₂) := by
        intro T₁ hT₁ T₂ hT₂
        obtain ⟨ab', hab'S, hT₂'⟩ := Finset.mem_biUnion.mp hT₂
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hT₁
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hT₂'
        have hne : (ab.1, ab.2) ≠ (ab'.1, ab'.2) := fun h => by
          have hab_eq : ab = ab' := Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
          exact hab (hab_eq ▸ hab'S)
        exact molsCopyTri_disj_ab p hp5 ab.1 ab.2 ab'.1 ab'.2 r₁ r₂ hne
      have hadd := tauSel_union_eq_of_arcDisjoint (D := D) hdisj
      convert hadd.trans (by rw [ih])
  rw [hE_biUnion, htau_biUnion]
  simp only [hcopy_tau, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    smul_eq_mul]
  ring

private lemma molsBlocks_packing_exists (p : ℕ) [NeZero p] :
    ∃ P_B : Finset (DirTri (molsDigraph p)),
      IsTriPacking (molsDigraph p) (molsBlocks p) P_B ∧ P_B.card = 5 * p ^ 2 := by
  let D := molsDigraph p
  let packM : Fin 5 × ZMod p × ZMod p → DirTri D := fun ⟨r, x, y⟩ => molsBlockTri p r x y (x + y)
  have hpackM_disj : ∀ u₁ u₂ : Fin 5 × ZMod p × ZMod p, u₁ ≠ u₂ →
      Disjoint (triArcs D (packM u₁)) (triArcs D (packM u₂)) := by
    rintro ⟨r1, x1, y1⟩ ⟨r2, x2, y2⟩ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_triArcs] at he1 he2
    rcases (triHasArc_molsBlockTri p r1 x1 y1 (x1 + y1) e).mp he1 with h1 | h1 | h1 <;>
    rcases (triHasArc_molsBlockTri p r2 x2 y2 (x2 + y2) e).mp he2 with h2 | h2 | h2
    · have h := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact hne (Prod.ext h.1.1 (Prod.ext h.1.2 h.2.2))
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · have h := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      obtain ⟨⟨_, hy⟩, ⟨hr, hsum⟩⟩ := h
      have hx : x1 = x2 := by linear_combination hsum - hy
      exact hne (Prod.ext hr (Prod.ext hx hy))
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · have h := h1.symm.trans h2
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      obtain ⟨⟨hr, hsum⟩, ⟨_, hx⟩⟩ := h
      have hy : y1 = y2 := by linear_combination hsum - hx
      exact hne (Prod.ext hr (Prod.ext hx hy))
  have hpackM_inj : Function.Injective packM := fun u₁ u₂ h => by
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (packM u₁)
    exact Finset.disjoint_left.mp (hpackM_disj u₁ u₂ hne) he (h ▸ he)
  refine ⟨Finset.univ.image packM, ?_, ?_⟩
  · refine ⟨fun t ht => ?_, fun t₁ h1 t₂ h2 hne => ?_⟩
    · obtain ⟨⟨r, x, y⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (r, x, y, x + y))
    · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact hpackM_disj u₁ u₂ fun h => hne (congrArg packM h)
  · rw [Finset.card_image_of_injective _ hpackM_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring

private lemma molsBlocks_tauStar_ge (p : ℕ) [NeZero p] :
    (5 * p ^ 2 : ℝ) ≤ tauStarSel (molsDigraph p) (molsBlocks p) := by
  let D := molsDigraph p
  obtain ⟨P_B, hPB_packB, hPB_card⟩ := molsBlocks_packing_exists p
  rw [tauStarSel_eq_nuStarSel]
  let yPack : {t : DirTri D // t ∈ molsBlocks p} → ℝ := fun t => if t.1 ∈ P_B then 1 else 0
  have hy_pak : IsFracPacking (selectedMatrix D (molsBlocks p)) (fun _ => 1) yPack := by
    refine ⟨fun t => by dsimp only [yPack]; split_ifs <;> norm_num, fun e => ?_⟩
    have hcnt : (Finset.univ.filter fun t : {t : DirTri D // t ∈ molsBlocks p} =>
        triHasArc D t.1 e ∧ t.1 ∈ P_B).card ≤ 1 :=
      Finset.card_le_one.mpr fun t₁ h1 t₂ h2 => by
        by_contra hne
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact Finset.disjoint_left.mp
          (hPB_packB.2 t₁.1 h1'.2 t₂.1 h2'.2 fun h => hne (Subtype.ext h))
          (mem_triArcs.mpr h1'.1) (mem_triArcs.mpr h2'.1)
    have hsum : ∑ t : {t : DirTri D // t ∈ molsBlocks p},
        (selectedMatrix D (molsBlocks p) t e : ℝ) * yPack t =
        ((Finset.univ.filter fun t : {t : DirTri D // t ∈ molsBlocks p} =>
          triHasArc D t.1 e ∧ t.1 ∈ P_B).card : ℝ) := by
      have hcardR :
          ((Finset.univ.filter fun t : {t : DirTri D // t ∈ molsBlocks p} =>
            triHasArc D t.1 e ∧ t.1 ∈ P_B).card : ℝ) =
          ∑ t : {t : DirTri D // t ∈ molsBlocks p},
            if triHasArc D t.1 e ∧ t.1 ∈ P_B then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcardR]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : triHasArc D t.1 e <;> by_cases h2 : t.1 ∈ P_B <;>
        simp [selectedMatrix, c3Matrix, yPack, h1, h2]
    rw [hsum]; simp only [Nat.cast_one]; exact_mod_cast hcnt
  have hy_sum : ∑ t : {t : DirTri D // t ∈ molsBlocks p}, ((1 : ℕ) : ℝ) * yPack t =
      (5 * p ^ 2 : ℝ) := by
    simp only [Nat.cast_one, one_mul, yPack]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun t : {t : DirTri D // t ∈ molsBlocks p} =>
        t.1 ∈ P_B).card = P_B.card :=
      Finset.card_bij (fun t _ => t.1) (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, hPB_packB.1 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    rw [hcard, hPB_card]; push_cast; ring
  have hbdd : BddAbove {v : ℝ | ∃ y : {t : DirTri D // t ∈ molsBlocks p} → ℝ,
      IsFracPacking (selectedMatrix D (molsBlocks p)) (fun _ => 1) y ∧
      ∑ t : {t : DirTri D // t ∈ molsBlocks p}, ((1 : ℕ) : ℝ) * y t = v} :=
    ⟨∑ e : Arc D, ((1 : ℕ) : ℝ) * (1 : ℝ), by
      rintro _ ⟨y, hy, rfl⟩
      exact weak_packing_covering_le (by
        refine ⟨fun _ => zero_le_one, fun t => ?_⟩
        obtain ⟨e₀, he₀⟩ := c3Matrix_row_nonempty D t.1
        have hle := Finset.single_le_sum (f := fun e : Arc D => (selectedMatrix D _ t e : ℝ) * 1)
          (fun e _ => by rcases c3Matrix_zero_one D t.1 e with h | h <;> simp [selectedMatrix, h])
          (Finset.mem_univ e₀)
        simpa [selectedMatrix, he₀] using hle) hy⟩
  exact le_csSup hbdd ⟨yPack, hy_pak, hy_sum⟩

/-- **Theorem 2.3(2) — MOLS Projective Blowup `F_MOLS(p)` & Degenerate-Dual Separation:**
For every prime `p ≥ 5`:
1. The `p²` copies `I_{a,b}` are pairwise arc-disjoint (`(molsEP p).card = 5 * p ^ 2`),
   `nuSel = 5 * p ^ 2`, and `tauSel E_p = 3 * p ^ 2`.
2. There exists an optimal fractional cover `xtilde` of `F_MOLS(p) \ E_p = B_0..B_4` achieving
   `∑ e, xtilde e = tauStarSel (F_MOLS(p) \ E_p) = 5 * p ^ 2` while assigning `xtilde e = 0` to
   EVERY arc used by `E_p`, so Theorem 2.1(2)'s fixed-dual reduced-price bound evaluates to
   `(57 / 25) * nuSel > 2 * nuSel`.
3. By contrast, Theorem 2.2's interface cover `R = interfaceArcs` has `|R| = 5 * p ^ 2`,
   collapsing `|R| + τ(E') + (42 / 25) * τ*(F') = nuSel < 2 * nuSel`. -/
theorem mols_degenerate_dual_separation (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    let D := molsDigraph p
    let F := molsFamily p
    let E := molsEP p
    let R := interfaceArcs D F E
    D.IsOriented ∧
    E.card = 5 * p ^ 2 ∧
    nuSel D F = 5 * p ^ 2 ∧
    tauSel D E = 3 * p ^ 2 ∧
    tauStarSel D (F \ E) = (5 * p ^ 2 : ℝ) ∧
    (∃ xtilde : Arc D → ℝ,
      IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) xtilde ∧
      (∑ e : Arc D, xtilde e) = tauStarSel D (F \ E) ∧
      (∀ e ∈ usedArcs D E, xtilde e = 0) ∧
      (∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * xtilde e)) + (tauSel D E : ℝ) =
        (57 / 25 : ℝ) * (nuSel D F : ℝ)) ∧
    R.card = 5 * p ^ 2 ∧
    (R.card : ℝ) + (tauSel D (residualAfterCover D E R) : ℝ) +
      (42 / 25 : ℝ) * tauStarSel D (residualAfterCover D (F \ E) R) = (nuSel D F : ℝ) := by
  intro D F E R
  have hOr : D.IsOriented := molsDigraph_isOriented p
  have hE_card : E.card = 5 * p ^ 2 := by
    dsimp only [E, molsEP]
    rw [Finset.card_image_of_injective _ (molsCopyTri_inj p hp5), Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  have hdisj_EB : Disjoint E (molsBlocks p) := by
    rw [Finset.disjoint_left]
    intro T hTE hTB
    obtain ⟨⟨a, b, r⟩, _, rfl⟩ := Finset.mem_image.mp hTE
    obtain ⟨⟨r', x, y, z⟩, _, heq⟩ := Finset.mem_image.mp hTB
    dsimp only at heq
    have ha : triHasArc D (molsCopyTri p a b r) ⟨(Sum.inr (r', z), Sum.inl (r', x)), rfl⟩ := by
      rw [← heq]; exact (triHasArc_molsBlockTri p r' x y z _).mpr (Or.inr (Or.inr rfl))
    rcases (triHasArc_molsCopyTri p a b r _).mp ha with h | h | h <;> simp at h
  have hFE_eq : F \ E = molsBlocks p := by
    dsimp only [F, molsFamily]
    rw [Finset.union_sdiff_cancel_left hdisj_EB]
  let R_rim : Finset (Arc D) := Finset.univ.filter fun e : Arc D =>
    ∃ (r : Fin 5) (x y : ZMod p),
      e.1 = (Sum.inl (r, x), Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y))
  have hR_rim_card : R_rim.card = 5 * p ^ 2 := by
    have hbij : (Finset.univ : Finset (Fin 5 × ZMod p × ZMod p)).card = R_rim.card := by
      refine Finset.card_bij
        (fun t _ => (⟨(Sum.inl (t.1, t.2.1), Sum.inl (⟨(t.1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, t.2.2)),
          Or.inl rfl⟩ : Arc D))
        (fun ⟨r, x, y⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, x, y, rfl⟩)
        (fun ⟨r1, x1, y1⟩ _ ⟨r2, x2, y2⟩ _ heq => by
          have hv := congrArg Subtype.val heq
          simp only [Prod.mk.injEq, Sum.inl.injEq] at hv
          exact Prod.ext hv.1.1 (Prod.ext hv.1.2 hv.2.2))
        (fun e he => by
          obtain ⟨r, x, y, hs⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(r, x, y), Finset.mem_univ _, Subtype.ext hs.symm⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  have hR_rim_covF : IsTriCover D F R_rim := by
    intro T hTF
    rcases Finset.mem_union.mp hTF with hTE | hTB
    · obtain ⟨⟨a, b, r⟩, _, rfl⟩ := Finset.mem_image.mp hTE
      refine ⟨⟨(Sum.inl (r, molsCoord a b r),
        Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩,
          molsCoord a b ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)), Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, _, _, rfl⟩,
        (triHasArc_molsCopyTri p a b r _).mpr (Or.inl rfl)⟩
    · obtain ⟨⟨r, x, y, z⟩, _, rfl⟩ := Finset.mem_image.mp hTB
      refine ⟨⟨(Sum.inl (r, x), Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y)),
        Or.inl rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, x, y, rfl⟩,
        (triHasArc_molsBlockTri p r x y z _).mpr (Or.inl rfl)⟩
  have hR_eq : R = R_rim := by
    have hR_def : R = usedArcs D E ∩ usedArcs D (molsBlocks p) := by
      dsimp only [R, interfaceArcs]
      congr 1; congr 1
      convert hFE_eq
    rw [hR_def]
    ext e
    simp only [Finset.mem_inter, usedArcs, Finset.mem_biUnion, mem_triArcs, R_rim,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨T₁, hT₁, he1⟩, ⟨T₂, hT₂, he2⟩⟩
      obtain ⟨⟨r, x, y, z⟩, _, rfl⟩ := Finset.mem_image.mp hT₂
      rcases (triHasArc_molsBlockTri p r x y z e).mp he2 with h | h | h
      · exact ⟨r, x, y, h⟩
      · obtain ⟨⟨a, b, r'⟩, _, rfl⟩ := Finset.mem_image.mp hT₁
        rcases (triHasArc_molsCopyTri p a b r' e).mp he1 with h' | h' | h' <;>
          exact absurd (h'.symm.trans h) (by simp)
      · obtain ⟨⟨a, b, r'⟩, _, rfl⟩ := Finset.mem_image.mp hT₁
        rcases (triHasArc_molsCopyTri p a b r' e).mp he1 with h' | h' | h' <;>
          exact absurd (h'.symm.trans h) (by simp)
    · rintro ⟨r, x, y, he⟩
      let r1 : Fin 5 := ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let phi : ZMod p × ZMod p → ZMod p × ZMod p :=
        fun ⟨a, b⟩ => (molsCoord a b r, molsCoord a b r1)
      have hphi_inj : Function.Injective phi := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hne : r ≠ r1 := fun heq => by have := congrArg Fin.val heq; dsimp only [r1] at this; omega
        have ⟨ha, hb⟩ := molsCoord_pair_inj hp5 hne h1 h2
        exact Prod.ext ha hb
      obtain ⟨⟨a, b⟩, hab⟩ := (Finite.injective_iff_surjective.mp hphi_inj) (x, y)
      obtain ⟨hx, hy⟩ := Prod.mk.inj hab
      refine ⟨⟨molsCopyTri p a b r, Finset.mem_image_of_mem _ (Finset.mem_univ (a, b, r)),
        (triHasArc_molsCopyTri p a b r e).mpr (Or.inl (by rw [he, hx, hy]))⟩,
        ⟨molsBlockTri p r x y (0 : ZMod p),
          Finset.mem_image_of_mem _ (Finset.mem_univ (r, x, y, (0 : ZMod p))),
          (triHasArc_molsBlockTri p r x y (0 : ZMod p) e).mpr (Or.inl he)⟩⟩
  have hnuF : nuSel D F = 5 * p ^ 2 := by
    apply le_antisymm
    · rw [← hR_rim_card]
      exact (FractionalAndTournamentGap.nuSel_le_tauSel D F).trans (tauSel_le_card hR_rim_covF)
    · obtain ⟨P_B, hPB_packB, hPB_card⟩ := molsBlocks_packing_exists p
      rw [← hPB_card]
      exact card_le_nuSel ⟨hPB_packB.1.trans Finset.subset_union_right, hPB_packB.2⟩
  have htauE : tauSel D E = 3 * p ^ 2 := molsEP_tau_eq p hp5
  -- Fractional-uniform degenerate optimal dual `x_deg` (`1 / 2` on `U_{r+1} → W_r` and `W_r → U_r`,
  -- `0` on `E_p`), certifying `tauStarSel D (F \ E) = 5 * p ^ 2` AND `(57 / 25) * nuSel`!
  let W_arcs : Finset (Arc D) := Finset.univ.filter fun e : Arc D =>
    ∃ (r : Fin 5) (y z : ZMod p),
      e.1 = (Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y), Sum.inr (r, z))
  have hW_card : W_arcs.card = 5 * p ^ 2 := by
    have hbij : (Finset.univ : Finset (Fin 5 × ZMod p × ZMod p)).card = W_arcs.card := by
      refine Finset.card_bij
        (fun t _ => (⟨(Sum.inl (⟨(t.1.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, t.2.1),
          Sum.inr (t.1, t.2.2)), rfl⟩ : Arc D))
        (fun ⟨r, y, z⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, y, z, rfl⟩)
        (fun ⟨r1, y1, z1⟩ _ ⟨r2, y2, z2⟩ _ heq => by
          have hv := congrArg Subtype.val heq
          simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at hv
          exact Prod.ext hv.2.1 (Prod.ext hv.1.2 hv.2.2))
        (fun e he => by
          obtain ⟨r, y, z, hs⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(r, y, z), Finset.mem_univ _, Subtype.ext hs.symm⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  let W_in_arcs : Finset (Arc D) := Finset.univ.filter fun e : Arc D =>
    ∃ (r : Fin 5) (x z : ZMod p), e.1 = (Sum.inr (r, z), Sum.inl (r, x))
  have hWin_card : W_in_arcs.card = 5 * p ^ 2 := by
    have hbij : (Finset.univ : Finset (Fin 5 × ZMod p × ZMod p)).card = W_in_arcs.card := by
      refine Finset.card_bij
        (fun t _ => (⟨(Sum.inr (t.1, t.2.2), Sum.inl (t.1, t.2.1)), rfl⟩ : Arc D))
        (fun ⟨r, x, z⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, x, z, rfl⟩)
        (fun ⟨r1, x1, z1⟩ _ ⟨r2, x2, z2⟩ _ heq => by
          have hv := congrArg Subtype.val heq
          simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at hv
          exact Prod.ext hv.1.1 (Prod.ext hv.2.2 hv.1.2))
        (fun e he => by
          obtain ⟨r, x, z, hs⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(r, x, z), Finset.mem_univ _, Subtype.ext hs.symm⟩)
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  have hdisj_W : Disjoint W_arcs W_in_arcs := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, _, _, hs1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, _, _, hs2⟩ := (Finset.mem_filter.mp h2).2
    exact absurd (hs1.symm.trans hs2) (by simp)
  let x_deg : Arc D → ℝ := fun e => if e ∈ W_arcs ∪ W_in_arcs then (1 / 2 : ℝ) else 0
  have hx_deg_cov : IsFracCover (selectedMatrix D (F \ E)) (fun _ => 1) x_deg := by
    refine ⟨fun e => by dsimp only [x_deg]; split_ifs <;> norm_num, fun t => ?_⟩
    have htB : t.1 ∈ molsBlocks p := hFE_eq ▸ t.2
    obtain ⟨⟨r, x, y, z⟩, _, ht_eq⟩ := Finset.mem_image.mp htB
    let e₁ : Arc D := ⟨(Sum.inl (⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, y), Sum.inr (r, z)), rfl⟩
    let e₂ : Arc D := ⟨(Sum.inr (r, z), Sum.inl (r, x)), rfl⟩
    have he12 : e₁ ≠ e₂ := fun h => by have := congrArg (fun a : Arc D => a.1.1) h; simp [e₁, e₂] at this
    have he1W : e₁ ∈ W_arcs ∪ W_in_arcs :=
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, y, z, rfl⟩)
    have he2W : e₂ ∈ W_arcs ∪ W_in_arcs :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, x, z, rfl⟩)
    have he1T : triHasArc D t.1 e₁ := by
      rw [← ht_eq]; exact (triHasArc_molsBlockTri p r x y z e₁).mpr (Or.inr (Or.inl rfl))
    have he2T : triHasArc D t.1 e₂ := by
      rw [← ht_eq]; exact (triHasArc_molsBlockTri p r x y z e₂).mpr (Or.inr (Or.inr rfl))
    have hsub : ({e₁, e₂} : Finset (Arc D)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun e : Arc D => (selectedMatrix D (F \ E) t e : ℝ) * x_deg e)
      (fun e _ _ => mul_nonneg
        (by rcases c3Matrix_zero_one D t.1 e with h | h <;> simp [selectedMatrix, h])
        (by dsimp only [x_deg]; split_ifs <;> norm_num))
    rw [Finset.sum_pair he12] at hsum_le
    have hv1 : (selectedMatrix D (F \ E) t e₁ : ℝ) * x_deg e₁ = 1 / 2 := by
      simp only [selectedMatrix, c3Matrix, he1T, x_deg, he1W, ↓reduceIte]; norm_num
    have hv2 : (selectedMatrix D (F \ E) t e₂ : ℝ) * x_deg e₂ = 1 / 2 := by
      simp only [selectedMatrix, c3Matrix, he2T, x_deg, he2W, ↓reduceIte]; norm_num
    simp only [Nat.cast_one]
    linarith
  have hx_deg_sum : ∑ e : Arc D, x_deg e = (5 * p ^ 2 : ℝ) := by
    dsimp only [x_deg]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, Finset.card_union_of_disjoint hdisj_W, hW_card, hWin_card]
    push_cast; ring
  have htauStar_FE : tauStarSel D (F \ E) = (5 * p ^ 2 : ℝ) :=
    le_antisymm ((tauStarSel_le_of_isFracCover hx_deg_cov).trans (le_of_eq hx_deg_sum))
      (hFE_eq ▸ molsBlocks_tauStar_ge p)
  have hx_deg_zeroE : ∀ e ∈ usedArcs D E, x_deg e = 0 := by
    intro e heE
    obtain ⟨T, hTE, heT⟩ := Finset.mem_biUnion.mp heE
    obtain ⟨⟨a, b, r⟩, _, rfl⟩ := Finset.mem_image.mp hTE
    have hnot : e ∉ W_arcs ∪ W_in_arcs := by
      intro hU
      rcases Finset.mem_union.mp hU with hW | hW
      · obtain ⟨_, _, _, hs⟩ := (Finset.mem_filter.mp hW).2
        rcases (triHasArc_molsCopyTri p a b r e).mp (mem_triArcs.mp heT) with h | h | h <;>
          exact absurd (h.symm.trans hs) (by simp)
      · obtain ⟨_, _, _, hs⟩ := (Finset.mem_filter.mp hW).2
        rcases (triHasArc_molsCopyTri p a b r e).mp (mem_triArcs.mp heT) with h | h | h <;>
          exact absurd (h.symm.trans hs) (by simp)
    simp only [x_deg, hnot, ↓reduceIte]
  have hx_deg_red :
      (∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * x_deg e)) + (tauSel D E : ℝ) =
      (57 / 25 : ℝ) * (nuSel D F : ℝ) := by
    have hmin_eq : ∑ e : Arc D, min (1 : ℝ) ((42 / 25 : ℝ) * x_deg e) =
        (42 / 25 : ℝ) * ∑ e : Arc D, x_deg e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [x_deg]; split_ifs <;> norm_num
    rw [hmin_eq, hx_deg_sum, htauE, hnuF]
    push_cast; ring
  have hE'_emp : residualAfterCover D E R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTE, hnoR⟩ := mem_residualAfterCover.mp hT
    obtain ⟨e, heR, heT⟩ := hR_rim_covF T (Finset.mem_union_left _ hTE)
    exact hnoR e (hR_eq ▸ heR) heT
  have hF'_emp : residualAfterCover D (F \ E) R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTFE, hnoR⟩ := mem_residualAfterCover.mp hT
    obtain ⟨e, heR, heT⟩ := hR_rim_covF T (Finset.mem_sdiff.mp hTFE).1
    exact hnoR e (hR_eq ▸ heR) heT
  have htauStar_emp : tauStarSel D ∅ = 0 := by
    apply le_antisymm
    · have h0 := tauStarSel_le_of_isFracCover (D := D) (F := ∅) (x := fun _ => 0)
        ⟨fun _ => le_rfl, fun t => (Finset.notMem_empty _ t.2).elim⟩
      simpa using h0
    · exact tauStarSel_nonneg D ∅
  refine ⟨hOr, hE_card, hnuF, htauE, htauStar_FE,
    ⟨x_deg, hx_deg_cov, hx_deg_sum.trans htauStar_FE.symm, hx_deg_zeroE, hx_deg_red⟩,
    hR_eq ▸ hR_rim_card, ?_⟩
  rw [hE'_emp, hF'_emp, tauSel_empty, htauStar_emp, hR_eq, hR_rim_card, hnuF]
  push_cast; ring

end D5BlockAndMOLS

/-! ## Section 4: Theorem 2.4 — Universal Mantel `3 / 2` Floor on Vertex-Labeling Rounding -/

section MantelVertexLabelingFloor

/-- **Theorem 2.4 — Universal Mantel `3 / 2` Floor on Finite-Alphabet Vertex-Labeling Schemes:**
For ANY nonempty finite alphabet `Σ` (`K = |Σ|`) and ANY zero-defect `(0, 1/2, 1/2)` purchase
relation `S_half : Finset (Σ × Σ)` with `S(0) = ∅` (so `∀ i j k, (j, k) ∈ S_half ∨ (k, i) ∈ S_half`),
the unbought complement `Q := univ \ S_half` is loopless, contains no directed `2`-path, satisfies
`4 * |Q| ≤ K²` (and `4 * |Q| + 1 ≤ K²` for odd `K`), and therefore
`2 * p(1/2) ≥ 3 / 2` (strictly `≥ (3 * K² + 1) / (2 * K²)` for odd `K`). -/
theorem mantel_vertexLabeling_three_halves_floor {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    (hK : 0 < Fintype.card Alph)
    (S_half : Finset (Alph × Alph))
    (hcov : ∀ i j k : Alph, (j, k) ∈ S_half ∨ (k, i) ∈ S_half) :
    let K : ℕ := Fintype.card Alph
    let Q : Finset (Alph × Alph) := Finset.univ \ S_half
    let p_half : ℝ := (S_half.card : ℝ) / (K : ℝ) ^ 2
    (∀ x : Alph, (x, x) ∉ Q) ∧
    (∀ j k i : Alph, (j, k) ∈ Q → (k, i) ∈ Q → False) ∧
    4 * Q.card ≤ K ^ 2 ∧
    (Odd K → 4 * Q.card + 1 ≤ K ^ 2) ∧
    (3 / 2 : ℝ) ≤ 2 * p_half ∧
    (Odd K → (3 * (K : ℝ) ^ 2 + 1) / (2 * (K : ℝ) ^ 2) ≤ 2 * p_half) := by
  intro K Q p_half
  have hno2 : ∀ j k i : Alph, (j, k) ∈ Q → (k, i) ∈ Q → False := by
    intro j k i hjk hki
    have h1 : (j, k) ∉ S_half := (Finset.mem_sdiff.mp hjk).2
    have h2 : (k, i) ∉ S_half := (Finset.mem_sdiff.mp hki).2
    rcases hcov i j k with h | h
    · exact h1 h
    · exact h2 h
  have hloopless : ∀ x : Alph, (x, x) ∉ Q := fun x hx => hno2 x x x hx hx
  -- Partition `Alph` into sources `A := {j | ∃ k, (j, k) ∈ Q}` and `B := univ \ A`.
  let A : Finset Alph := Finset.univ.filter fun j : Alph => ∃ k : Alph, (j, k) ∈ Q
  let B : Finset Alph := Finset.univ \ A
  have hQ_sub : Q ⊆ A ×ˢ B := by
    intro p hp
    rcases p with ⟨j, k⟩
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hp⟩
    have hkB : k ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hkA => by
      obtain ⟨i, hki⟩ := (Finset.mem_filter.mp hkA).2
      exact hno2 j k i hp hki⟩
    exact Finset.mem_product.mpr ⟨hjA, hkB⟩
  have hQ_le_AB : Q.card ≤ A.card * B.card := by
    calc Q.card ≤ (A ×ˢ B).card := Finset.card_le_card hQ_sub
      _ = A.card * B.card := Finset.card_product A B
  have hAB_sum : A.card + B.card = K := by
    dsimp only [B, K]
    have hle : A.card ≤ Fintype.card Alph := Finset.card_le_univ A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  have h4Q_le : 4 * Q.card ≤ K ^ 2 := by
    have hAM : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
    rw [hAB_sum] at hAM
    omega
  have h4Q_odd : Odd K → 4 * Q.card + 1 ≤ K ^ 2 := by
    rintro ⟨m, hm⟩
    have hne : (A.card : ℤ) ≠ (B.card : ℤ) := by omega
    have hdiff_ge1 : (1 : ℤ) ≤ ((A.card : ℤ) - (B.card : ℤ)) ^ 2 := by
      have : (A.card : ℤ) - (B.card : ℤ) ≠ 0 := sub_ne_zero.mpr hne
      rcases lt_or_gt_of_ne this with hlt | hgt <;> nlinarith
    have hAM : 4 * (A.card * B.card) + 1 ≤ (A.card + B.card) ^ 2 := by
      zify; nlinarith
    rw [hAB_sum] at hAM
    omega
  have hS_eq : S_half.card + Q.card = K ^ 2 := by
    have htot : (Finset.univ : Finset (Alph × Alph)).card = K ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, sq]
    have hQ : Q.card = K ^ 2 - S_half.card := by
      dsimp only [Q]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_half), htot]
    have hle : S_half.card ≤ K ^ 2 := by
      rw [← htot]; exact Finset.card_le_univ S_half
    omega
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hK)
  have hS_R : (S_half.card : ℝ) + (Q.card : ℝ) = (K : ℝ) ^ 2 := by exact_mod_cast hS_eq
  have h4Q_R : 4 * (Q.card : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast h4Q_le
  have hfloor : (3 / 2 : ℝ) ≤ 2 * p_half := by
    dsimp only [p_half]
    rw [show (2 : ℝ) * ((S_half.card : ℝ) / (K : ℝ) ^ 2) = (2 * (S_half.card : ℝ)) / (K : ℝ) ^ 2 by ring]
    rw [le_div_iff₀ hK2_pos]
    linarith
  have hfloor_odd : Odd K → (3 * (K : ℝ) ^ 2 + 1) / (2 * (K : ℝ) ^ 2) ≤ 2 * p_half := by
    intro hodd
    have h4Q1_R : 4 * (Q.card : ℝ) + 1 ≤ (K : ℝ) ^ 2 := by exact_mod_cast h4Q_odd hodd
    have hK_ne : (K : ℝ) ≠ 0 := by positivity
    dsimp only [p_half]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ) ^ 2)]
    have hmul : 2 * ((S_half.card : ℝ) / (K : ℝ) ^ 2) * (2 * (K : ℝ) ^ 2) =
        4 * (S_half.card : ℝ) := by
      field_simp [hK_ne]; ring
    linarith
  exact ⟨hloopless, hno2, h4Q_le, h4Q_odd, hfloor, hfloor_odd⟩

end MantelVertexLabelingFloor

/-! ## Section 5: Theorem 2.5 — Simple-Undirected Non-Embeddability of Abstract `H₁₀` -/

section H10SimpleUndirectedNonEmbeddability

/-- **Theorem 2.5 — Simple-Undirected Non-Embeddability of `H₁₀`:**
The 10-row, 14-column cap-3 abstract linear triple system `h10Cols` (from
`PotentialRoundingFortyTwo`, where `τ*/ν = 4/3`) has ZERO injective column-to-edge maps
into the triangles of ANY simple undirected graph `G` (even allowing `K₄`s). -/
theorem h10_no_simpleGraph_embedding :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ¬ ∃ (fEdge : Fin 14 → Sym2 V) (fTri : Fin 10 → UndirTri G),
        Function.Injective fEdge ∧ Function.Injective fTri ∧
        (∀ c : Fin 14, fEdge c ∈ G.edgeFinset) ∧
        (∀ r : Fin 10, ∀ c : Fin 14, c ∈ h10Cols r ↔ fEdge c ∈ triEdges (fTri r)) := by
  intro V _ _ G ⟨fEdge, fTri, hfEdge_inj, _, _, hinc⟩
  have hmem : ∀ (r : Fin 10) (c : Fin 14), c ∈ h10Cols r → fEdge c ∈ triEdges (fTri r) :=
    fun r c hc => (hinc r c).mp hc
  have hneE : ∀ {c₁ c₂ : Fin 14}, c₁ ≠ c₂ → fEdge c₁ ≠ fEdge c₂ :=
    fun h heq => h (hfEdge_inj heq)
  -- Helper: from `s(u, v) = fEdge c` and `fEdge c ∈ triEdges T`, extract third vertex of `T`.
  -- Start with edge `0 = s(u, v)` shared by rows `0 = {0, 7, 10}`, `1 = {0, 1, 11}`, `5 = {0, 5, 6}`!
  have h0_in_0 : fEdge 0 ∈ triEdges (fTri 0) := hmem 0 0 (by decide)
  have h0_in_1 : fEdge 0 ∈ triEdges (fTri 1) := hmem 1 0 (by decide)
  have h0_in_5 : fEdge 0 ∈ triEdges (fTri 5) := hmem 5 0 (by decide)
  -- Canonical contradiction parameterized by ordered endpoints `(u, v)` of `fEdge 0` with `fEdge 10 = s(u, a)`.
  have hcanon : ∀ {u v a : V},
      fEdge 0 = s(u, v) → u ≠ v → u ≠ a → v ≠ a →
      (fTri 0).1 = {u, v, a} →
      fEdge 10 = s(u, a) → fEdge 7 = s(v, a) → False := by
    intro u v a h0_eq huv hua hva ht0 h10_eq h7_eq
    -- Extract third vertices `b` of `fTri 1` (`{0, 1, 11}`) and `c` of `fTri 5` (`{0, 5, 6}`).
    obtain ⟨b, _, hub, hvb, ht1, ht1e⟩ := undirTri_third_vertex (h0_eq ▸ h0_in_1)
    obtain ⟨c, _, huc, hvc, ht5, ht5e⟩ := undirTri_third_vertex (h0_eq ▸ h0_in_5)
    have h11_in : fEdge 11 ∈ triEdges (fTri 1) := hmem 1 11 (by decide)
    have h1_in : fEdge 1 ∈ triEdges (fTri 1) := hmem 1 1 (by decide)
    have h5_in : fEdge 5 ∈ triEdges (fTri 5) := hmem 5 5 (by decide)
    have h6_in : fEdge 6 ∈ triEdges (fTri 5) := hmem 5 6 (by decide)
    have h2_in_3 : fEdge 2 ∈ triEdges (fTri 3) := hmem 3 2 (by decide)
    have h9_in_3 : fEdge 9 ∈ triEdges (fTri 3) := hmem 3 9 (by decide)
    have h10_in_3 : fEdge 10 ∈ triEdges (fTri 3) := hmem 3 10 (by decide)
    have h2_in_4 : fEdge 2 ∈ triEdges (fTri 4) := hmem 4 2 (by decide)
    have h8_in_4 : fEdge 8 ∈ triEdges (fTri 4) := hmem 4 8 (by decide)
    have h11_in_4 : fEdge 11 ∈ triEdges (fTri 4) := hmem 4 11 (by decide)
    have h6_in_6 : fEdge 6 ∈ triEdges (fTri 6) := hmem 6 6 (by decide)
    have h8_in_6 : fEdge 8 ∈ triEdges (fTri 6) := hmem 6 8 (by decide)
    have hab : a ≠ b := by
      intro h; subst h
      have h10_t1 : fEdge 10 ∈ triEdges (fTri 1) := by rw [ht1e, h10_eq]; simp
      exact absurd ((hinc 1 10).mpr h10_t1) (by decide)
    have hac : a ≠ c := by
      intro h; subst h
      have h10_t5 : fEdge 10 ∈ triEdges (fTri 5) := by rw [ht5e, h10_eq]; simp
      exact absurd ((hinc 5 10).mpr h10_t5) (by decide)
    have hbc : b ≠ c := by
      intro h; subst h
      have h11_t5 : fEdge 11 ∈ triEdges (fTri 5) := by
        rw [ht1e] at h11_in; rw [ht5e]; exact h11_in
      exact absurd ((hinc 5 11).mpr h11_t5) (by decide)
    -- Third vertex `x` of `fTri 3 = {u, a, x}` (`10 = s(u, a)`, `{2, 9} = {s(u, x), s(a, x)}`)
    obtain ⟨x, _, hux, hax, ht3, ht3e⟩ := undirTri_third_vertex (h10_eq ▸ h10_in_3)
    have h2_or_3 : fEdge 2 = s(a, x) ∨ fEdge 2 = s(u, x) := by
      rw [ht3e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2_in_3
      exact h2_in_3.resolve_left (by rw [← h10_eq]; exact hneE (by decide))
    -- Classify `fEdge 11 ∈ {s(v, b), s(u, b)}`!
    have h11_or : fEdge 11 = s(v, b) ∨ fEdge 11 = s(u, b) := by
      rw [ht1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h11_in
      exact h11_in.resolve_left (by rw [← h0_eq]; exact hneE (by decide))
    have h6_or : fEdge 6 = s(v, c) ∨ fEdge 6 = s(u, c) := by
      rw [ht5e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h6_in
      exact h6_in.resolve_left (by rw [← h0_eq]; exact hneE (by decide))
    rcases h11_or with h11_vb | h11_ub
    · -- **Case B (`11 = s(v, b)`):** `1 = s(u, b)`, `T₄ = {v, b, y}`, `2 ∈ {s(b, y), s(v, y)}`.
      have h1_ub : fEdge 1 = s(u, b) := by
        rw [ht1e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h1_in
        rcases h1_in with h | h | h
        · exact absurd (h.trans h0_eq.symm) (hneE (by decide))
        · exact absurd (h.trans h11_vb.symm) (hneE (by decide))
        · exact h
      obtain ⟨y, _, hvy, hby, ht4, ht4e⟩ := undirTri_third_vertex (h11_vb ▸ h11_in_4)
      have h2_or_4 : fEdge 2 = s(b, y) ∨ fEdge 2 = s(v, y) := by
        rw [ht4e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2_in_4
        exact h2_in_4.resolve_left (by rw [← h11_vb]; exact hneE (by decide))
      rcases h2_or_3 with h2_ax | h2_ux <;> rcases h2_or_4 with h2_by | h2_vy
      · -- `s(a, x) = s(b, y)` => `x = b, y = a`, so `s(u, b) = fEdge 1 ∈ triEdges (fTri 3)`, impossible!
        rcases Sym2.eq_iff.mp (h2_ax.symm.trans h2_by) with ⟨hab', _⟩ | ⟨_, hxb⟩
        · exact hab hab'
        · subst hxb
          have h1_in_3 : fEdge 1 ∈ triEdges (fTri 3) := by rw [ht3e, h1_ub]; simp
          exact absurd ((hinc 3 1).mpr h1_in_3) (by decide)
      · -- `s(a, x) = s(v, y)` => `x = v`, so `0 = s(u, v) ∈ triEdges (fTri 3)`, impossible!
        rcases Sym2.eq_iff.mp (h2_ax.symm.trans h2_vy) with ⟨hav', _⟩ | ⟨_, hxv⟩
        · exact hva.symm hav'
        · subst hxv
          have h0_in_3 : fEdge 0 ∈ triEdges (fTri 3) := by rw [ht3e, h0_eq]; simp
          exact absurd ((hinc 3 0).mpr h0_in_3) (by decide)
      · -- `s(u, x) = s(b, y)` => `u = y`, so `0 = s(u, v) = s(v, y) ∈ triEdges (fTri 4)`, impossible!
        rcases Sym2.eq_iff.mp (h2_ux.symm.trans h2_by) with ⟨hub', _⟩ | ⟨huy', _⟩
        · exact hub hub'
        · subst huy'
          have h0_in_4 : fEdge 0 ∈ triEdges (fTri 4) := by rw [ht4e, h0_eq, Sym2.eq_swap]; simp
          exact absurd ((hinc 4 0).mpr h0_in_4) (by decide)
      · -- `s(u, x) = s(v, y)` => `x = v`, so `fEdge 2 = s(u, v) = fEdge 0`, impossible!
        rcases Sym2.eq_iff.mp (h2_ux.symm.trans h2_vy) with ⟨huv', _⟩ | ⟨_, hxv⟩
        · exact huv huv'
        · subst hxv
          exact hneE (by decide : (2 : Fin 14) ≠ 0) (h2_ux.trans h0_eq.symm)
    · -- **Case A (`11 = s(u, b)`):** `T₄ = {u, b, y}`, `2 ∈ {s(b, y), s(u, y)}`.
      obtain ⟨y, _, huy, hby, ht4, ht4e⟩ := undirTri_third_vertex (h11_ub ▸ h11_in_4)
      have h2_or_4 : fEdge 2 = s(b, y) ∨ fEdge 2 = s(u, y) := by
        rw [ht4e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2_in_4
        exact h2_in_4.resolve_left (by rw [← h11_ub]; exact hneE (by decide))
      rcases h2_or_3 with h2_ax | h2_ux <;> rcases h2_or_4 with h2_by | h2_uy
      · -- `s(a, x) = s(b, y)` => `x = b`, so `11 = s(u, b) ∈ triEdges (fTri 3)`, impossible!
        rcases Sym2.eq_iff.mp (h2_ax.symm.trans h2_by) with ⟨hab', _⟩ | ⟨_, hxb⟩
        · exact hab hab'
        · subst hxb
          have h11_in_3 : fEdge 11 ∈ triEdges (fTri 3) := by rw [ht3e, h11_ub]; simp
          exact absurd ((hinc 3 11).mpr h11_in_3) (by decide)
      · -- `s(a, x) = s(u, y)` => `x = u`, contradicts `hux`!
        rcases Sym2.eq_iff.mp (h2_ax.symm.trans h2_uy) with ⟨hau', _⟩ | ⟨_, hxu⟩
        · exact hua hau'.symm
        · exact hux hxu.symm
      · -- `s(u, x) = s(b, y)` => `u = y`, contradicts `huy`!
        rcases Sym2.eq_iff.mp (h2_ux.symm.trans h2_by) with ⟨hub', _⟩ | ⟨huy', _⟩
        · exact hub hub'
        · exact huy huy'
      · -- `s(u, x) = s(u, y)` => `x = y`, `2 = s(u, x)`, and `8 = s(b, x)`!
        have hxy : x = y := by
          rcases Sym2.eq_iff.mp (h2_ux.symm.trans h2_uy) with ⟨_, h⟩ | ⟨_, hxu⟩
          · exact h
          · exact (hux hxu.symm).elim
        subst hxy
        have h8_bx : fEdge 8 = s(b, x) := by
          rw [ht4e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h8_in_4
          rcases h8_in_4 with h | h | h
          · exact absurd (h.trans h11_ub.symm) (hneE (by decide))
          · exact h
          · exact absurd (h.trans h2_ux.symm) (hneE (by decide))
        -- Now row `6 = {6, 8, 12}` contains BOTH `8 = s(b, x)` and `6 ∈ {s(v, c), s(u, c)}`!
        -- Two distinct edges of triangle `fTri 6` MUST share a vertex!
        have hxv : x ≠ v := fun h => hneE (by decide : (2 : Fin 14) ≠ 0) (h2_ux.trans (h ▸ h0_eq.symm))
        have hxb : x ≠ b := hby.symm
        have hshare : ∀ {p q : V}, fEdge 6 = s(p, q) → (p = b ∨ p = x ∨ q = b ∨ q = x) := by
          intro p q h6_pq
          by_contra hno; push Not at hno
          have hsub4 : ({p, q, b, x} : Finset V) ⊆ (fTri 6).1 := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact (mem_triEdges_iff.mp (h6_pq ▸ h6_in_6)).2.1
            · exact (mem_triEdges_iff.mp (h6_pq ▸ h6_in_6)).2.2
            · exact (mem_triEdges_iff.mp (h8_bx ▸ h8_in_6)).2.1
            · exact (mem_triEdges_iff.mp (h8_bx ▸ h8_in_6)).2.2
          have hpq : p ≠ q := (mem_triEdges_iff.mp (h6_pq ▸ h6_in_6)).1
          have h4 : ({p, q, b, x} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq, hno.1, hno.2.1]),
              Finset.card_insert_of_notMem (by simp [hno.2.2.1, hno.2.2.2]),
              Finset.card_pair hxb.symm]
          have hle := Finset.card_le_card hsub4
          rw [h4, (fTri 6).2.1] at hle; omega
        have hxc : x = c := by
          rcases h6_or with h6_vc | h6_uc
          · rcases hshare h6_vc with h | h | h | h
            · exact (hvb h).elim
            · exact (hxv h.symm).elim
            · exact (hbc h.symm).elim
            · exact h.symm
          · rcases hshare h6_uc with h | h | h | h
            · exact (hub h).elim
            · exact (hux h).elim
            · exact (hbc h.symm).elim
            · exact h.symm
        subst hxc
        -- Now `2 = s(u, x) ∈ triEdges (fTri 5)`! Contradiction since `2 ∉ h10Cols 5 = {0, 5, 6}`!
        have h2_in_5 : fEdge 2 ∈ triEdges (fTri 5) := by rw [ht5e, h2_ux]; simp
        exact absurd ((hinc 5 2).mpr h2_in_5) (by decide)
  -- Dispatch on endpoints of `fEdge 0` and orientation of `fEdge 10` in `fTri 0`.
  generalize h0_ind : fEdge 0 = e0
  induction e0 using Sym2.ind with
  | h u v =>
  obtain ⟨a, huv, hua, hva, ht0, ht0e⟩ := undirTri_third_vertex (h0_ind ▸ h0_in_0)
  have h10_in_0 : fEdge 10 ∈ triEdges (fTri 0) := hmem 0 10 (by decide)
  have h7_in_0 : fEdge 7 ∈ triEdges (fTri 0) := hmem 0 7 (by decide)
  rw [ht0e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h10_in_0 h7_in_0
  rcases h10_in_0.resolve_left (by rw [← h0_ind]; exact hneE (by decide)) with h10_va | h10_ua
  · have h7_ua : fEdge 7 = s(u, a) := by
      rcases h7_in_0 with h | h | h
      · exact absurd (h.trans h0_ind.symm) (hneE (by decide))
      · exact absurd (h.trans h10_va.symm) (hneE (by decide))
      · exact h
    exact hcanon (h0_ind.trans Sym2.eq_swap) huv.symm hva hua
      (by rw [ht0]; ext w; simp; tauto) h10_va h7_ua
  · have h7_va : fEdge 7 = s(v, a) := by
      rcases h7_in_0 with h | h | h
      · exact absurd (h.trans h0_ind.symm) (hneE (by decide))
      · exact h
      · exact absurd (h.trans h10_ua.symm) (hneE (by decide))
    exact hcanon h0_ind huv hua hva ht0 h10_ua h7_va

end H10SimpleUndirectedNonEmbeddability

end DATG.Targets.Tuza.InterfaceCoupledNibble
