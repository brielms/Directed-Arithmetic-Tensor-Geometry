/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.GaloisResidual
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# DATG.Core.WeightedRectangles — Weighted-Rectangle Duality, Substitution Support Growth & Split-Orientation Dominance

Pure, maximum-generality tournament boundary duality, quantifier-swapped weighted-rectangle minimax,
exact substitution product laws, unbounded minimum-support constructions, and unconditional
split-orientation dominance / tight-vertex perturbation theorems for Directed Arithmetic Tensor
Geometry (DATG):

1. **Weighted Rectangles, Boundary Duality & King-Support Forcing (`Section 1`):**
   - Out- and in-boundaries `bPlus`, `bMinus`, complete shore orientation `ShoresDirected`, and
     two-step return intermediates `returnLink`.
   - Cut and boundary predicates `RespectsCuts` and `RespectsBoundary`, exact equivalence
     `respectsCuts_iff_boundary`, and positive-weight king-support forcing
     `respectsCuts_eq_zero_of_not_isOutKing`.
   - Explicit reflexive two-relation inequality interface `TwoRelationIneq`, oriented
     second-neighborhood extraction `exists_real_weighted_secondOutN_ge_inN_of_twoRelationIneq`,
     finite minimax + perturbation extraction `exists_respectsCuts_of_twoRelationIneq` of a single
     attachment-independent king-supported probability distribution, and split-attachment dominance
     `split_exists_dom_of_respectsCuts` without charging any `X → Y → X` paths.
2. **Exact Substitution Product Law & Unbounded Minimum-Support Obstruction (`Section 2`):**
   - Lexicographic tournament substitution `substTournament` and uniform product substitution
     `prodSubstTournament`, with exact block-factorization `respectsCuts_substitution_iff` and
     `respectsCuts_prodSubst_iff`.
   - Exact minimum-support multiplicativity `minSupport_product` and unit-weight transitive-clone
     equivalence `minSupport_unitWeight_transitiveBlowup`.
   - Explicit 6-vertex weighted tournament `obstruction6` (weights `(14, 9, 4, 3, 11, 4)`, exact
     minimum support `3`), yielding exact `3^k` minimum-support growth at order `6^k`
     (`iter_obstruction6_minSupport`) and at order `45^k` with unit weights
     (`iter_unitObstruction45_minSupport`).
3. **Unconditional Equilibrium Duality, Top-SCC Reduction, Small-Core Closures & Perturbation (`Section 3`):**
   - Zero-sum skew-symmetric equilibrium probability `IsEquilibriumProb`, unconditional existence
     `exists_equilibriumProb` via `DPCG.exists_saddle_point`, support kinghood
     `equilibriumProb_supp_isOutKing`, and quadratic-cancellation boundary duality
     `equilibrium_boundary_duality` (`RespectsCuts T p p`), yielding unconditional `(p, w_X)`-weighted
     split dominance `split_exists_dom_equilibrium`.
   - Initial strong-component extraction `exists_initial_scc_of_tournament`, universal weighted
     top-SCC reduction `split_topSCC_reduction`, and regular-initial-SCC split dominance
     `split_exists_dom_of_regular_topSCC`.
   - Unconditional small-support (`|supp(p)| ≤ 3`, including all `|S₁| ≤ 4`) and small-core
     (`|S₁| ≤ 5`) set-inclusion closures (`equilibrium_subset_bPlus_of_supp_card_le_three`,
     `equilibrium_subset_bPlus_of_card_le_five`, `split_exists_dom_of_topSCC_card_le_five`),
     paired with exact sharp obstructions `obstructionT6Sub` (order `6`, inclusion fails) and
     `obstructionT8Card` (order `8`, equilibrium cardinality lift fails while point mass at king
     `3` satisfies `RespectsCuts` for unit weights).
   - Universal tight-vertex second-witness perturbation `exists_second_dom_vertex_of_tight` via
     `GaloisResidual.exists_weighted_secondOutN_ge_outN`.
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Core.WeightedRectangles

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.DPCG

/-! ## Section 1: Weighted Rectangles, Boundary Duality, King-Support & Minimax Extraction -/

section WeightedRectanglesCore

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Tournament out-boundary `b^+(S) = N^+(S) \ S`. -/
noncomputable def bPlus (T : Digraph Y) (S : Finset Y) : Finset Y :=
  T.outN S \ S

/-- Tournament in-boundary `b^-(S) = N^-(S) \ S`. -/
noncomputable def bMinus (T : Digraph Y) (S : Finset Y) : Finset Y :=
  T.inN S \ S

/-- Complete shore orientation `U → H`: every vertex in `U` sends an arc to every vertex in `H`. -/
def ShoresDirected {V : Type*} (T : Digraph V) (U H : Finset V) : Prop :=
  ∀ u ∈ U, ∀ h ∈ H, T.adj u h

/-- Two-step return intermediates `L(U, H) = N^+(H) ∩ N^-(U)`. -/
noncomputable def returnLink (T : Digraph Y) (U H : Finset Y) : Finset Y :=
  Finset.univ.filter fun v => (∃ h ∈ H, T.adj h v) ∧ (∃ u ∈ U, T.adj v u)

/-- Cut-compatibility predicate for weight `w` and measure `p` on `T`:
every directed rectangle `U → H` with `w(U) > w(L(U, H))` satisfies `p(H) ≤ p(L(U, H))`. -/
def RespectsCuts (T : Digraph Y) (w p : Y → ℝ) : Prop :=
  ∀ U H : Finset Y,
    U.Nonempty → H.Nonempty → Disjoint U H → ShoresDirected T U H →
    (∑ y ∈ returnLink T U H, w y) < (∑ y ∈ U, w y) →
    (∑ y ∈ H, p y) ≤ (∑ y ∈ returnLink T U H, p y)

/-- Boundary-compatibility predicate for weight `w` and measure `p` on `T`:
every disjoint pair `(I, O)` with `w(I) > w(b^+(O))` satisfies `p(O) ≤ p(b^-(I))`. -/
def RespectsBoundary (T : Digraph Y) (w p : Y → ℝ) : Prop :=
  ∀ I O : Finset Y,
    Disjoint I O →
    (∑ y ∈ bPlus T O, w y) < (∑ y ∈ I, w y) →
    (∑ y ∈ O, p y) ≤ (∑ y ∈ bMinus T I, p y)

@[simp]
lemma mem_bPlus {T : Digraph Y} {S : Finset Y} {y : Y} :
    y ∈ bPlus T S ↔ y ∉ S ∧ ∃ x ∈ S, T.adj x y := by
  simp only [bPlus, Finset.mem_sdiff, Digraph.mem_outN]
  tauto

@[simp]
lemma mem_bMinus {T : Digraph Y} {S : Finset Y} {y : Y} :
    y ∈ bMinus T S ↔ y ∉ S ∧ ∃ x ∈ S, T.adj y x := by
  simp only [bMinus, Finset.mem_sdiff, Digraph.mem_inN]
  tauto

lemma bPlus_eq_outBoundary (T : Digraph Y) (S : Finset Y) :
    bPlus T S = outBoundary T S := by
  ext y
  simp [mem_bPlus, mem_outBoundary]

omit [DecidableEq Y] in
@[simp]
lemma mem_returnLink {T : Digraph Y} {U H : Finset Y} {v : Y} :
    v ∈ returnLink T U H ↔ (∃ h ∈ H, T.adj h v) ∧ (∃ u ∈ U, T.adj v u) := by
  simp [returnLink]

omit [DecidableEq Y] in
lemma disjoint_returnLink_left {T : Digraph Y} (hT : IsOriented T) {U H : Finset Y}
    (hdir : ShoresDirected T U H) : Disjoint U (returnLink T U H) := by
  rw [Finset.disjoint_left]
  intro u hu hL
  rcases (mem_returnLink.mp hL).1 with ⟨h, hh, hhu⟩
  exact hT u h (hdir u hu h hh) hhu

omit [DecidableEq Y] in
lemma disjoint_returnLink_right {T : Digraph Y} (hT : IsOriented T) {U H : Finset Y}
    (hdir : ShoresDirected T U H) : Disjoint H (returnLink T U H) := by
  rw [Finset.disjoint_left]
  intro h hh hL
  rcases (mem_returnLink.mp hL).2 with ⟨u, hu, hhu⟩
  exact hT u h (hdir u hu h hh) hhu

omit [Fintype Y] in
lemma sum_sdiff_sub_sum_sdiff {f : Y → ℝ} (A B : Finset Y) :
    (∑ y ∈ A \ B, f y) - (∑ y ∈ B \ A, f y) = (∑ y ∈ A, f y) - (∑ y ∈ B, f y) := by
  have hA : ∑ y ∈ A \ B, f y + ∑ y ∈ A ∩ B, f y = ∑ y ∈ A, f y := by
    rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  have hB : ∑ y ∈ B \ A, f y + ∑ y ∈ A ∩ B, f y = ∑ y ∈ B, f y := by
    rw [Finset.inter_comm, ← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  linarith

/-- Canonical boundary attachment `(I, O)` constructed from a directed rectangle `(U, H)`:
`I = Y \ (H ∪ N^+(H))` and `O = (H ∪ N^+(H)) \ L(U, H)`. -/
noncomputable def rectAttachI (T : Digraph Y) (H : Finset Y) : Finset Y :=
  Finset.univ \ (H ∪ T.outN H)

/-- Out-shore of the canonical boundary attachment associated to `(U, H)`. -/
noncomputable def rectAttachO (T : Digraph Y) (U H : Finset Y) : Finset Y :=
  (H ∪ T.outN H) \ returnLink T U H

lemma rectAttach_properties {T : Digraph Y} (hT : IsOriented T) {U H : Finset Y}
    (hdisj : Disjoint U H) (hdir : ShoresDirected T U H) :
    Disjoint (rectAttachI T H) (rectAttachO T U H) ∧
    U ⊆ rectAttachI T H ∧
    H ⊆ rectAttachO T U H ∧
    bPlus T (rectAttachO T U H) ⊆ (rectAttachI T H \ U) ∪ returnLink T U H ∧
    bMinus T (rectAttachI T H) ⊆ (rectAttachO T U H \ H) ∪ returnLink T U H ∧
    Disjoint (rectAttachI T H \ U) (returnLink T U H) ∧
    Disjoint (rectAttachO T U H \ H) (returnLink T U H) := by
  have hDisjIO : Disjoint (rectAttachI T H) (rectAttachO T U H) := by
    rw [Finset.disjoint_left]
    intro v hvI hvO
    exact (Finset.mem_sdiff.mp hvI).2 (Finset.mem_sdiff.mp hvO).1
  have hUI : U ⊆ rectAttachI T H := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with huH | huOut
    · exact Finset.disjoint_left.mp hdisj hu huH
    · rcases T.mem_outN.mp huOut with ⟨h, hh, hhu⟩
      exact hT u h (hdir u hu h hh) hhu
  have hHO : H ⊆ rectAttachO T U H := by
    intro h hh
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hh, ?_⟩
    exact Finset.disjoint_left.mp (disjoint_returnLink_right hT hdir) hh
  have hbPlusSub : bPlus T (rectAttachO T U H) ⊆ (rectAttachI T H \ U) ∪ returnLink T U H := by
    intro v hv
    rcases mem_bPlus.mp hv with ⟨hvNotO, o, hoO, hov⟩
    by_cases hvHU : v ∈ H ∪ T.outN H
    · refine Finset.mem_union_right _ ?_
      by_contra hvNotL
      exact hvNotO (Finset.mem_sdiff.mpr ⟨hvHU, hvNotL⟩)
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvHU⟩, ?_⟩)
      intro hvU
      rcases Finset.mem_sdiff.mp hoO with ⟨hoHU, hoNotL⟩
      rcases Finset.mem_union.mp hoHU with hoH | hoOut
      · exact hT v o (hdir v hvU o hoH) hov
      · rcases T.mem_outN.mp hoOut with ⟨h, hh, hho⟩
        exact hoNotL (mem_returnLink.mpr ⟨⟨h, hh, hho⟩, ⟨v, hvU, hov⟩⟩)
  have hbMinusSub : bMinus T (rectAttachI T H) ⊆ (rectAttachO T U H \ H) ∪ returnLink T U H := by
    intro v hv
    rcases mem_bMinus.mp hv with ⟨hvNotI, i, hiI, hvi⟩
    have hvHU : v ∈ H ∪ T.outN H := by
      by_contra hnot
      exact hvNotI (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    by_cases hvL : v ∈ returnLink T U H
    · exact Finset.mem_union_right _ hvL
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvHU, hvL⟩, ?_⟩)
      intro hvH
      exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_union_right _ (T.mem_outN.mpr ⟨v, hvH, hvi⟩))
  have hDisj1 : Disjoint (rectAttachI T H \ U) (returnLink T U H) := by
    rw [Finset.disjoint_left]
    intro v hvI hvL
    rcases (mem_returnLink.mp hvL).1 with ⟨h, hh, hhv⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvI).1).2
      (Finset.mem_union_right _ (T.mem_outN.mpr ⟨h, hh, hhv⟩))
  have hDisj2 : Disjoint (rectAttachO T U H \ H) (returnLink T U H) := by
    rw [Finset.disjoint_left]
    intro v hvO hvL
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvO).1).2 hvL
  exact ⟨hDisjIO, hUI, hHO, hbPlusSub, hbMinusSub, hDisj1, hDisj2⟩

lemma rectAttach_pointwise_le {T : Digraph Y} (hT : IsOriented T) {U H : Finset Y}
    (hdisj : Disjoint U H) (hdir : ShoresDirected T U H) (y : Y) :
    (if y ∈ bMinus T (rectAttachI T H) then (1 : ℝ) else 0) -
      (if y ∈ rectAttachO T U H then 1 else 0) ≤
    (if y ∈ returnLink T U H then (1 : ℝ) else 0) - (if y ∈ H then 1 else 0) := by
  obtain ⟨_, _, hHO, _, hbMinusSub, _, hDisj2⟩ := rectAttach_properties hT hdisj hdir
  by_cases hyH : y ∈ H
  · have hyO : y ∈ rectAttachO T U H := hHO hyH
    have hyNotL : y ∉ returnLink T U H :=
      Finset.disjoint_left.mp (disjoint_returnLink_right hT hdir) hyH
    have hyNotBm : y ∉ bMinus T (rectAttachI T H) := by
      intro hyBm
      rcases Finset.mem_union.mp (hbMinusSub hyBm) with hyOH | hyL
      · exact (Finset.mem_sdiff.mp hyOH).2 hyH
      · exact hyNotL hyL
    simp [hyH, hyO, hyNotL, hyNotBm]
  · by_cases hyL : y ∈ returnLink T U H
    · have hyNotO : y ∉ rectAttachO T U H := fun hyO => (Finset.mem_sdiff.mp hyO).2 hyL
      by_cases hyBm : y ∈ bMinus T (rectAttachI T H) <;> simp [hyH, hyL, hyNotO, hyBm]
    · by_cases hyO : y ∈ rectAttachO T U H
      · by_cases hyBm : y ∈ bMinus T (rectAttachI T H) <;> simp [hyH, hyL, hyO, hyBm]
      · have hyNotBm : y ∉ bMinus T (rectAttachI T H) := by
          intro hyBm
          rcases Finset.mem_union.mp (hbMinusSub hyBm) with hyOH | hyL'
          · exact hyO (Finset.mem_sdiff.mp hyOH).1
          · exact hyL hyL'
        simp [hyH, hyL, hyO, hyNotBm]

lemma rectAttach_weight_gap {T : Digraph Y} (hT : IsOriented T) {U H : Finset Y}
    (hdisj : Disjoint U H) (hdir : ShoresDirected T U H) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    (∑ y ∈ U, w y) - (∑ y ∈ returnLink T U H, w y) ≤
      (∑ y ∈ rectAttachI T H, w y) - (∑ y ∈ bPlus T (rectAttachO T U H), w y) := by
  obtain ⟨_, hUI, _, hbPlusSub, _, hDisj1, _⟩ := rectAttach_properties hT hdisj hdir
  have hI : ∑ y ∈ rectAttachI T H, w y =
      (∑ y ∈ rectAttachI T H \ U, w y) + (∑ y ∈ U, w y) := by
    rw [Finset.sum_sdiff hUI]
  have hbP : ∑ y ∈ bPlus T (rectAttachO T U H), w y ≤
      (∑ y ∈ rectAttachI T H \ U, w y) + (∑ y ∈ returnLink T U H, w y) := by
    calc ∑ y ∈ bPlus T (rectAttachO T U H), w y
        ≤ ∑ y ∈ (rectAttachI T H \ U) ∪ returnLink T U H, w y :=
          Finset.sum_le_sum_of_subset_of_nonneg hbPlusSub (fun y _ _ => hw y)
      _ = (∑ y ∈ rectAttachI T H \ U, w y) + (∑ y ∈ returnLink T U H, w y) :=
          Finset.sum_union hDisj1
  linarith

/-- **Weighted-Rectangle / Boundary Equivalence:** on any finite tournament with nonnegative
measures `w` and `p`, cut compatibility `RespectsCuts T w p` is equivalent to boundary
compatibility `RespectsBoundary T w p`. -/
theorem respectsCuts_iff_boundary {T : Digraph Y} (hT : IsTournament T) {w p : Y → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hp : ∀ y, 0 ≤ p y) :
    RespectsCuts T w p ↔ RespectsBoundary T w p := by
  constructor
  · intro hCuts I O hDisj hW
    by_contra hP
    push Not at hP
    let U : Finset Y := I \ bPlus T O
    let H : Finset Y := O \ bMinus T I
    have hW_diff : (∑ y ∈ bPlus T O \ I, w y) < (∑ y ∈ U, w y) := by
      have h := sum_sdiff_sub_sum_sdiff (f := w) I (bPlus T O)
      linarith
    have hP_diff : (∑ y ∈ bMinus T I \ O, p y) < (∑ y ∈ H, p y) := by
      have h := sum_sdiff_sub_sum_sdiff (f := p) O (bMinus T I)
      linarith
    have hUne : U.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hnn : 0 ≤ ∑ y ∈ bPlus T O \ I, w y := Finset.sum_nonneg fun y _ => hw y
      simp only [hE, Finset.sum_empty] at hW_diff
      linarith
    have hHne : H.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hnn : 0 ≤ ∑ y ∈ bMinus T I \ O, p y := Finset.sum_nonneg fun y _ => hp y
      simp only [hE, Finset.sum_empty] at hP_diff
      linarith
    have hDisjUH : Disjoint U H :=
      hDisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hUO : ∀ u ∈ U, ∀ o ∈ O, T.adj u o := by
      intro u hu o ho
      have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
      have huNotBp : u ∉ bPlus T O := (Finset.mem_sdiff.mp hu).2
      have huNotO : u ∉ O := Finset.disjoint_left.mp hDisj huI
      have hne : u ≠ o := fun heq => huNotO (heq ▸ ho)
      rcases hT.2 u o hne with huo | hou
      · exact huo
      · exact (huNotBp (mem_bPlus.mpr ⟨huNotO, o, ho, hou⟩)).elim
    have hdir : ShoresDirected T U H := fun u hu h hh => hUO u hu h (Finset.mem_sdiff.mp hh).1
    have hL_sub_bp : returnLink T U H ⊆ bPlus T O \ I := by
      intro v hv
      rcases mem_returnLink.mp hv with ⟨⟨h, hh, hhv⟩, ⟨u, hu, hvu⟩⟩
      have hvNotO : v ∉ O := fun hvO => hT.1 u v (hUO u hu v hvO) hvu
      have hvNotI : v ∉ I := by
        intro hvI
        have hhO : h ∈ O := (Finset.mem_sdiff.mp hh).1
        have hhNotI : h ∉ I := Finset.disjoint_right.mp hDisj hhO
        exact (Finset.mem_sdiff.mp hh).2 (mem_bMinus.mpr ⟨hhNotI, v, hvI, hhv⟩)
      exact Finset.mem_sdiff.mpr ⟨mem_bPlus.mpr ⟨hvNotO, h, (Finset.mem_sdiff.mp hh).1, hhv⟩, hvNotI⟩
    have hL_sub_bm : returnLink T U H ⊆ bMinus T I \ O := by
      intro v hv
      rcases mem_returnLink.mp hv with ⟨⟨h, hh, hhv⟩, ⟨u, hu, hvu⟩⟩
      have hvNotO : v ∉ O := fun hvO => hT.1 u v (hUO u hu v hvO) hvu
      have hvNotI : v ∉ I := by
        intro hvI
        have hhO : h ∈ O := (Finset.mem_sdiff.mp hh).1
        have hhNotI : h ∉ I := Finset.disjoint_right.mp hDisj hhO
        exact (Finset.mem_sdiff.mp hh).2 (mem_bMinus.mpr ⟨hhNotI, v, hvI, hhv⟩)
      exact Finset.mem_sdiff.mpr ⟨mem_bMinus.mpr ⟨hvNotI, u, (Finset.mem_sdiff.mp hu).1, hvu⟩, hvNotO⟩
    have hWL : ∑ y ∈ returnLink T U H, w y < ∑ y ∈ U, w y :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hL_sub_bp (fun y _ _ => hw y)) hW_diff
    have hPH : ∑ y ∈ H, p y ≤ ∑ y ∈ returnLink T U H, p y :=
      hCuts U H hUne hHne hDisjUH hdir hWL
    have hPL : ∑ y ∈ returnLink T U H, p y ≤ ∑ y ∈ bMinus T I \ O, p y :=
      Finset.sum_le_sum_of_subset_of_nonneg hL_sub_bm (fun y _ _ => hp y)
    linarith
  · intro hBnd U H _ _ hDisj hdir hW
    obtain ⟨hDisjIO, _, hHO, _, hbMinusSub, _, hDisj2⟩ := rectAttach_properties hT.1 hDisj hdir
    have hgap := rectAttach_weight_gap hT.1 hDisj hdir hw
    have hW' : ∑ y ∈ bPlus T (rectAttachO T U H), w y < ∑ y ∈ rectAttachI T H, w y := by linarith
    have hP' : ∑ y ∈ rectAttachO T U H, p y ≤ ∑ y ∈ bMinus T (rectAttachI T H), p y :=
      hBnd (rectAttachI T H) (rectAttachO T U H) hDisjIO hW'
    have hO_eq : ∑ y ∈ rectAttachO T U H, p y =
        (∑ y ∈ rectAttachO T U H \ H, p y) + (∑ y ∈ H, p y) := by
      rw [Finset.sum_sdiff hHO]
    have hBm_le : ∑ y ∈ bMinus T (rectAttachI T H), p y ≤
        (∑ y ∈ rectAttachO T U H \ H, p y) + (∑ y ∈ returnLink T U H, p y) := by
      calc ∑ y ∈ bMinus T (rectAttachI T H), p y
          ≤ ∑ y ∈ (rectAttachO T U H \ H) ∪ returnLink T U H, p y :=
            Finset.sum_le_sum_of_subset_of_nonneg hbMinusSub (fun y _ _ => hp y)
        _ = (∑ y ∈ rectAttachO T U H \ H, p y) + (∑ y ∈ returnLink T U H, p y) :=
            Finset.sum_union hDisj2
    linarith

/-- Out-king characterization in a tournament via two-step return paths from every in-neighbor. -/
lemma isOutKing_iff_forall_adj_two_step {T : Digraph Y} (hT : IsTournament T) (h : Y) :
    T.IsOutKing h ↔ ∀ u : Y, T.adj u h → ∃ v : Y, T.adj h v ∧ T.adj v u := by
  constructor
  · intro hking u huh
    have hmem : u ∈ T.op.closedIn (T.op.closedIn {h}) := by
      rw [hking.2]; exact Finset.mem_univ u
    rw [Digraph.mem_closedIn] at hmem
    rcases hmem with h1 | ⟨v, hv, hvu⟩
    · rw [Digraph.mem_closedIn] at h1
      rcases h1 with heq | hhu
      · rw [Finset.mem_singleton] at heq
        exact (T.loopless h (heq ▸ huh)).elim
      · rcases hhu with ⟨x, hx, hxu⟩
        rw [Finset.mem_singleton] at hx
        exact (hT.1 u h huh (hx ▸ hxu)).elim
    · rw [Digraph.mem_closedIn] at hv
      rcases hv with heq | ⟨x, hx, hxv⟩
      · rw [Finset.mem_singleton] at heq
        exact (hT.1 u h huh (heq ▸ hvu)).elim
      · rw [Finset.mem_singleton] at hx
        exact ⟨v, hx ▸ hxv, hvu⟩
  · intro hall
    refine ⟨T.op.isIndep_singleton h, ?_⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro u
    by_cases heq : u = h
    · subst heq
      exact T.op.subset_closedIn _ (T.op.subset_closedIn _ (Finset.mem_singleton_self u))
    · rcases hT.2 h u (Ne.symm heq) with hhu | huh
      · exact T.op.subset_closedIn _
          ((T.op.mem_closedIn).2 (Or.inr ⟨h, Finset.mem_singleton_self h, hhu⟩))
      · obtain ⟨v, hhv, hvu⟩ := hall u huh
        refine (T.op.mem_closedIn).2 (Or.inr ⟨v, ?_, hvu⟩)
        exact (T.op.mem_closedIn).2 (Or.inr ⟨h, Finset.mem_singleton_self h, hhv⟩)

/-- In a tournament, `h` is an out-king iff its second out-neighborhood equals its in-neighborhood. -/
lemma isOutKing_iff_secondOutN_eq_inN {T : Digraph Y} (hT : IsTournament T) (h : Y) :
    T.IsOutKing h ↔ secondOutN T h = T.inN {h} := by
  rw [isOutKing_iff_forall_adj_two_step hT]
  constructor
  · intro hall
    ext u
    simp only [mem_secondOutN, Digraph.mem_inN, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hne, hnot, _⟩
      exact (hT.2 h u (Ne.symm hne)).resolve_left hnot
    · intro huh
      exact ⟨fun heq => T.loopless h (heq ▸ huh), fun hhu => hT.1 u h huh hhu, hall u huh⟩
  · intro heq u huh
    have hu : u ∈ secondOutN T h := by
      rw [heq]
      exact T.mem_inN.mpr ⟨h, Finset.mem_singleton_self h, huh⟩
    exact (mem_secondOutN.mp hu).2.2

/-- **Positive-Weight King-Support Forcing:** if `w > 0` everywhere and `p ≥ 0` satisfies
`RespectsCuts T w p`, then every non-king vertex receives zero mass under `p`. -/
theorem respectsCuts_eq_zero_of_not_isOutKing {T : Digraph Y} (hT : IsTournament T)
    {w p : Y → ℝ} (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 ≤ p y)
    (hCuts : RespectsCuts T w p) {h : Y} (hnot : ¬ T.IsOutKing h) :
    p h = 0 := by
  rw [isOutKing_iff_forall_adj_two_step hT] at hnot
  push Not at hnot
  obtain ⟨u, huh, hno⟩ := hnot
  have hne : u ≠ h := fun heq => T.loopless h (heq ▸ huh)
  have hL_empty : returnLink T {u} {h} = ∅ := by
    ext v
    simp only [mem_returnLink, Finset.mem_singleton, exists_eq_left, Finset.notMem_empty,
      iff_false, not_and]
    exact fun hhv hvu => hno v hhv hvu
  have hdisj : Disjoint ({u} : Finset Y) {h} := Finset.disjoint_singleton.mpr hne
  have hdir : ShoresDirected T {u} {h} := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact huh
  have hW : ∑ y ∈ returnLink T {u} {h}, w y < ∑ y ∈ ({u} : Finset Y), w y := by
    rw [hL_empty, Finset.sum_empty, Finset.sum_singleton]
    exact hw u
  have hle := hCuts {u} {h} (Finset.singleton_nonempty u) (Finset.singleton_nonempty h) hdisj hdir hW
  rw [hL_empty, Finset.sum_empty, Finset.sum_singleton] at hle
  exact le_antisymm hle (hp h)

/-- Reflexive two-relation inequality oracle (explicit theorem hypothesis; zero axioms):
for any finite nonempty type `V`, reflexive relations `A, B` with `A ∩ Bᵀ ⊆ Δ`, and nonnegative
weight `w : V → ℝ`, some row `i` satisfies `w(A(i)) + w(B(i)) ≤ w((AB ∪ BA)(i)) + w(i)`. -/
def TwoRelationIneq.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (A B : V → V → Prop) (w : V → ℝ),
    (∀ v, 0 ≤ w v) →
    (∀ v, A v v) →
    (∀ v, B v v) →
    (∀ u v, A u v → B v u → u = v) →
    ∃ i : V,
      (∑ j ∈ Finset.univ.filter (fun j => A i j), w j) +
      (∑ j ∈ Finset.univ.filter (fun j => B i j), w j) ≤
      (∑ j ∈ Finset.univ.filter (fun j => (∃ k, A i k ∧ B k j) ∨ (∃ k, B i k ∧ A k j)), w j) +
        w i

/-- Extracting weighted second-neighborhood dominance over in-neighborhoods on any finite nonempty
oriented graph from the reflexive two-relation inequality oracle. -/
theorem exists_real_weighted_secondOutN_ge_inN_of_twoRelationIneq.{u}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (h2Rel : TwoRelationIneq.{u}) {D : Digraph V} (hD : IsOriented D)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  let A : V → V → Prop := fun i j => j = i ∨ D.adj j i
  let B : V → V → Prop := fun i j => ¬ D.adj i j ∧ ¬ ∃ k, D.adj i k ∧ D.adj k j
  have hA_refl : ∀ v, A v v := fun _ => Or.inl rfl
  have hB_refl : ∀ v, B v v := fun v =>
    ⟨D.loopless v, fun ⟨k, hvk, hkv⟩ => hD v k hvk hkv⟩
  have hCompat : ∀ u v, A u v → B v u → u = v := by
    intro u v hA hB
    rcases hA with rfl | hvu
    · rfl
    · exact (hB.1 hvu).elim
  obtain ⟨i, hi⟩ := h2Rel V A B w hw hA_refl hB_refl hCompat
  refine ⟨i, ?_⟩
  have hA_eq : ∀ {inst : DecidablePred (fun j => A i j)},
      @Finset.filter V (fun j => A i j) inst Finset.univ = insert i (D.inN {i}) := by
    intro _; ext j; simp [A, Digraph.mem_inN]
  have hi_not_in : i ∉ D.inN {i} := by
    simp [Digraph.mem_inN, D.loopless i]
  have hB_eq : ∀ {inst : DecidablePred (fun j => B i j)},
      @Finset.filter V (fun j => B i j) inst Finset.univ =
        Finset.univ \ (D.outN {i} ∪ secondOutN D i) := by
    intro _; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
      Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, mem_secondOutN, B]
    constructor
    · rintro ⟨hn1, hn2⟩
      rintro (h1 | ⟨_, _, h2⟩)
      · exact hn1 h1
      · exact hn2 h2
    · intro hnot
      refine ⟨fun h1 => hnot (Or.inl h1), fun ⟨k, hik, hkj⟩ => ?_⟩
      by_cases hji : j = i
      · subst hji
        exact hD j k hik hkj
      · exact hnot (Or.inr ⟨hji, fun h1 => hnot (Or.inl h1), ⟨k, hik, hkj⟩⟩)
  have hDisjOS : Disjoint (D.outN {i}) (secondOutN D i) := by
    rw [Finset.disjoint_left]
    intro j hjO hjS
    have hij : D.adj i j := by simpa [Digraph.mem_outN] using hjO
    exact (mem_secondOutN.mp hjS).2.1 hij
  have hsumB : (∑ j ∈ Finset.univ \ (D.outN {i} ∪ secondOutN D i), w j) +
      (∑ j ∈ D.outN {i}, w j) + (∑ j ∈ secondOutN D i, w j) = ∑ j : V, w j := by
    rw [add_assoc, ← Finset.sum_union hDisjOS]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hAB_sub : ∀ {inst : DecidablePred (fun j => (∃ k, A i k ∧ B k j) ∨ (∃ k, B i k ∧ A k j))},
      @Finset.filter V (fun j => (∃ k, A i k ∧ B k j) ∨ (∃ k, B i k ∧ A k j)) inst Finset.univ ⊆
        Finset.univ \ D.outN {i} := by
    intro _ j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjO => ?_⟩
    have hij : D.adj i j := by simpa [Digraph.mem_outN] using hjO
    rcases (Finset.mem_filter.mp hj).2 with ⟨k, hAik, hBkj⟩ | ⟨k, hBik, hAkj⟩
    · rcases hAik with rfl | hki
      · exact hBkj.1 hij
      · exact hBkj.2 ⟨i, hki, hij⟩
    · rcases hAkj with rfl | hjk
      · exact hBik.1 hij
      · exact hBik.2 ⟨j, hij, hjk⟩
  rw [hA_eq, Finset.sum_insert hi_not_in, hB_eq] at hi
  have hsumAB_le : ∀ {inst : DecidablePred (fun j => (∃ k, A i k ∧ B k j) ∨ (∃ k, B i k ∧ A k j))},
      (∑ j ∈ @Finset.filter V (fun j => (∃ k, A i k ∧ B k j) ∨ (∃ k, B i k ∧ A k j)) inst Finset.univ, w j) ≤
        (∑ j : V, w j) - (∑ j ∈ D.outN {i}, w j) := by
    intro inst
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (hAB_sub (inst := inst)) (fun j _ _ => hw j)
    have h2 : ∑ j ∈ Finset.univ \ D.outN {i}, w j + ∑ j ∈ D.outN {i}, w j = ∑ j : V, w j :=
      Finset.sum_sdiff (Finset.subset_univ _)
    linarith
  have hi' : (w i + ∑ j ∈ D.inN {i}, w j) +
      ∑ j ∈ Finset.univ \ (D.outN {i} ∪ secondOutN D i), w j ≤
      ((∑ j : V, w j) - (∑ j ∈ D.outN {i}, w j)) + w i :=
    le_trans hi (add_le_add hsumAB_le le_rfl)
  linarith

/-- Split oriented graph on `Y ⊕ X`: tournament `T` on `Y`, independent set `X`, and oriented
cross-arcs between `Y` and `X`. -/
def IsSplitOriented {Y X : Type*} (D : Digraph (Y ⊕ X)) (T : Digraph Y) : Prop :=
  IsOriented D ∧
  IsTournament T ∧
  (∀ y₁ y₂ : Y, D.adj (Sum.inl y₁) (Sum.inl y₂) ↔ T.adj y₁ y₂) ∧
  (∀ x₁ x₂ : X, ¬ D.adj (Sum.inr x₁) (Sum.inr x₂))

/-- Construct a split oriented graph on `Y ⊕ X` from a tournament `T` on `Y` and disjoint
attachment shores `I_x, O_x ⊆ Y` for each `x : X`. -/
def mkSplitDigraph {Y X : Type*} (T : Digraph Y) (I O : X → Finset Y) : Digraph (Y ⊕ X) where
  adj
    | Sum.inl y₁, Sum.inl y₂ => T.adj y₁ y₂
    | Sum.inl y, Sum.inr x => y ∈ I x
    | Sum.inr x, Sum.inl y => y ∈ O x
    | Sum.inr _, Sum.inr _ => False
  loopless
    | Sum.inl y => T.loopless y
    | Sum.inr _ => id

lemma isSplitOriented_mkSplitDigraph {Y X : Type*} {T : Digraph Y} (hT : IsTournament T)
    {I O : X → Finset Y} (hDisj : ∀ x, Disjoint (I x) (O x)) :
    IsSplitOriented (mkSplitDigraph T I O) T := by
  refine ⟨?_, hT, fun _ _ => Iff.rfl, fun _ _ => id⟩
  intro u v huv hvu
  cases u <;> cases v
  · exact hT.1 _ _ huv hvu
  · exact Finset.disjoint_left.mp (hDisj _) huv hvu
  · exact Finset.disjoint_left.mp (hDisj _) hvu huv
  · exact huv

section SplitNeighborhoods

variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- In-shore `I_x ⊆ Y` of an independent-side vertex `x : X` in a split digraph `D`. -/
noncomputable def splitInShore (D : Digraph (Y ⊕ X)) (x : X) : Finset Y :=
  Finset.univ.filter fun y => D.adj (Sum.inl y) (Sum.inr x)

/-- Out-shore `O_x ⊆ Y` of an independent-side vertex `x : X` in a split digraph `D`. -/
noncomputable def splitOutShore (D : Digraph (Y ⊕ X)) (x : X) : Finset Y :=
  Finset.univ.filter fun y => D.adj (Sum.inr x) (Sum.inl y)

omit [DecidableEq Y] [Fintype X] [DecidableEq X] in
@[simp]
lemma mem_splitInShore {D : Digraph (Y ⊕ X)} {x : X} {y : Y} :
    y ∈ splitInShore D x ↔ D.adj (Sum.inl y) (Sum.inr x) := by
  simp [splitInShore]

omit [DecidableEq Y] [Fintype X] [DecidableEq X] in
@[simp]
lemma mem_splitOutShore {D : Digraph (Y ⊕ X)} {x : X} {y : Y} :
    y ∈ splitOutShore D x ↔ D.adj (Sum.inr x) (Sum.inl y) := by
  simp [splitOutShore]

omit [DecidableEq Y] [Fintype X] [DecidableEq X] in
lemma splitInShore_disjoint_splitOutShore {D : Digraph (Y ⊕ X)} (hD : IsOriented D) (x : X) :
    Disjoint (splitInShore D x) (splitOutShore D x) := by
  rw [Finset.disjoint_left]
  intro y hyI hyO
  exact hD _ _ (mem_splitInShore.mp hyI) (mem_splitOutShore.mp hyO)

omit [DecidableEq Y] [DecidableEq X] in
lemma split_inN_inr_eq {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T) (x : X) :
    D.inN {Sum.inr x} = (splitInShore D x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v
  cases v with
  | inl y =>
    simp [Digraph.mem_inN, mem_splitInShore]
  | inr x' =>
    simp [Digraph.mem_inN, hS.2.2.2 x' x]

lemma split_bPlus_subset_secondOutN_inr {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) (x : X) :
    (bPlus T (splitOutShore D x)).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ secondOutN D (Sum.inr x) := by
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
  rcases mem_bPlus.mp hy with ⟨hyNotO, o, hoO, hoy⟩
  refine mem_secondOutN.mpr ⟨Sum.inl_ne_inr, ?_, Sum.inl o, ?_, ?_⟩
  · simpa [mem_splitOutShore] using hyNotO
  · exact mem_splitOutShore.mp hoO
  · exact (hS.2.2.1 o y).mpr hoy

lemma split_secondOutN_inr_inl_iff {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) (x : X) (y : Y) :
    Sum.inl y ∈ secondOutN D (Sum.inr x) ↔ y ∈ bPlus T (splitOutShore D x) := by
  simp only [mem_secondOutN, Sum.inl_ne_inr, ne_eq, not_false_eq_true, true_and, mem_bPlus,
    mem_splitOutShore]
  constructor
  · rintro ⟨hnot, u, hxu, huy⟩
    cases u with
    | inl o => exact ⟨hnot, o, hxu, (hS.2.2.1 o y).mp huy⟩
    | inr x' => exact (hS.2.2.2 x x' hxu).elim
  · rintro ⟨hnot, o, hxo, hoy⟩
    exact ⟨hnot, Sum.inl o, hxo, (hS.2.2.1 o y).mpr hoy⟩

lemma split_secondOutN_inl_inr_iff {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) (y : Y) (x : X) :
    Sum.inr x ∈ secondOutN D (Sum.inl y) ↔ y ∈ bMinus T (splitInShore D x) := by
  simp only [mem_secondOutN, Sum.inr_ne_inl, ne_eq, not_false_eq_true, true_and, mem_bMinus,
    mem_splitInShore]
  constructor
  · rintro ⟨hnot, u, hyu, hux⟩
    cases u with
    | inl z => exact ⟨hnot, z, hux, (hS.2.2.1 y z).mp hyu⟩
    | inr x' => exact (hS.2.2.2 x' x hux).elim
  · rintro ⟨hnot, z, hzx, hyz⟩
    exact ⟨hnot, Sum.inl z, (hS.2.2.1 y z).mpr hyz, hzx⟩

lemma split_secondOutN_inl_inl_subset_inN {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) (y z : Y)
    (hz : Sum.inl z ∈ secondOutN D (Sum.inl y)) : T.adj z y := by
  rcases mem_secondOutN.mp hz with ⟨hne, hnot, _⟩
  have hzy : y ≠ z := fun h => hne (congrArg Sum.inl h.symm)
  have hnotT : ¬ T.adj y z := fun hyz => hnot ((hS.2.2.1 y z).mpr hyz)
  exact (hS.2.1.2 y z hzy).resolve_left hnotT

/-- Core double-counting extraction for split oriented graphs: if a king-supported probability `p`
on `Y` satisfies `p(O_x) ≤ p(b^-(I_x))` for every `x : X`, then some out-king `y : Y` with
`p(y) > 0` dominates its in-neighborhood in `D` for arbitrary nonnegative weights `w`. -/
theorem exists_king_dom_of_forall_boundary_le [Nonempty Y]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p : Simplex Y} (hking : ∀ y, ¬ T.IsOutKing y → p y = 0)
    (hbnd : ∀ x : X,
      (∑ y ∈ splitOutShore D x, p y) ≤ (∑ y ∈ bMinus T (splitInShore D x), p y)) :
    ∃ y : Y, T.IsOutKing y ∧ 0 < p y ∧
      (∑ u ∈ D.inN {Sum.inl y}, w u) ≤ (∑ u ∈ secondOutN D (Sum.inl y), w u) := by
  let xIn : Y → Finset X := fun y => Finset.univ.filter fun x => D.adj (Sum.inr x) (Sum.inl y)
  let xSec : Y → Finset X := fun y => Finset.univ.filter fun x => y ∈ bMinus T (splitInShore D x)
  have hswapL : ∑ x : X, w (Sum.inr x) * (∑ y ∈ splitOutShore D x, p y) =
      ∑ y : Y, p y * (∑ x ∈ xIn y, w (Sum.inr x)) := by
    calc ∑ x : X, w (Sum.inr x) * (∑ y ∈ splitOutShore D x, p y)
        = ∑ x : X, ∑ y : Y, if D.adj (Sum.inr x) (Sum.inl y) then w (Sum.inr x) * p y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          rfl
      _ = ∑ y : Y, ∑ x : X, if D.adj (Sum.inr x) (Sum.inl y) then w (Sum.inr x) * p y else 0 :=
          Finset.sum_comm
      _ = ∑ y : Y, p y * (∑ x ∈ xIn y, w (Sum.inr x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by ring
  have hswapR : ∑ x : X, w (Sum.inr x) * (∑ y ∈ bMinus T (splitInShore D x), p y) =
      ∑ y : Y, p y * (∑ x ∈ xSec y, w (Sum.inr x)) := by
    calc ∑ x : X, w (Sum.inr x) * (∑ y ∈ bMinus T (splitInShore D x), p y)
        = ∑ x : X, ∑ y : Y,
            if y ∈ bMinus T (splitInShore D x) then w (Sum.inr x) * p y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          ext y
          simp
      _ = ∑ y : Y, ∑ x : X,
            if y ∈ bMinus T (splitInShore D x) then w (Sum.inr x) * p y else 0 :=
          Finset.sum_comm
      _ = ∑ y : Y, p y * (∑ x ∈ xSec y, w (Sum.inr x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by ring
  have htot : ∑ y : Y, p y * (∑ x ∈ xIn y, w (Sum.inr x)) ≤
      ∑ y : Y, p y * (∑ x ∈ xSec y, w (Sum.inr x)) := by
    rw [← hswapL, ← hswapR]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbnd x) (hw (Sum.inr x))
  have hex : ∃ y : Y, 0 < p y ∧ (∑ x ∈ xIn y, w (Sum.inr x)) ≤ (∑ x ∈ xSec y, w (Sum.inr x)) := by
    by_contra hno
    push Not at hno
    have hlt_all : ∀ y : Y, 0 < p y →
        p y * (∑ x ∈ xSec y, w (Sum.inr x)) < p y * (∑ x ∈ xIn y, w (Sum.inr x)) :=
      fun y hy => mul_lt_mul_of_pos_left (hno y hy) hy
    have hpos_ex : ∃ y₀ : Y, 0 < p y₀ := by
      by_contra h0
      push Not at h0
      have hzero : ∀ y : Y, p y = 0 := fun y => le_antisymm (h0 y) (p.nonneg y)
      have hsum : ∑ y : Y, p y = 0 := Finset.sum_eq_zero fun y _ => hzero y
      linarith [p.sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hpos_ex
    have hstrict : ∑ y : Y, p y * (∑ x ∈ xSec y, w (Sum.inr x)) <
        ∑ y : Y, p y * (∑ x ∈ xIn y, w (Sum.inr x)) := by
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨y₀, Finset.mem_univ y₀, hlt_all y₀ hy₀⟩
      rcases eq_or_lt_of_le (p.nonneg y) with hpy0 | hpypos
      · rw [← hpy0, zero_mul, zero_mul]
      · exact le_of_lt (hlt_all y hpypos)
    linarith
  obtain ⟨y, hypos, hXle⟩ := hex
  have hyKing : T.IsOutKing y := by
    by_contra hnot
    linarith [hking y hnot]
  refine ⟨y, hyKing, hypos, ?_⟩
  have hin_eq : D.inN {Sum.inl y} =
      (T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (xIn y).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v with
    | inl z =>
      simp [Digraph.mem_inN, hS.2.2.1 z y]
    | inr x =>
      simp [Digraph.mem_inN, xIn]
  have hdisj_in : Disjoint ((T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((xIn y).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨_, _, h⟩
    exact Sum.inr_ne_inl h
  have hsec_sub :
      (secondOutN T y).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (xSec y).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ secondOutN D (Sum.inl y) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_map.mp hv1 with ⟨z, hz, rfl⟩
      rcases mem_secondOutN.mp hz with ⟨hne, hnot, u, hyu, huz⟩
      refine mem_secondOutN.mpr ⟨fun h => hne (Sum.inl.inj h), ?_, Sum.inl u, ?_, ?_⟩
      · exact fun hadj => hnot ((hS.2.2.1 y z).mp hadj)
      · exact (hS.2.2.1 y u).mpr hyu
      · exact (hS.2.2.1 u z).mpr huz
    · rcases Finset.mem_map.mp hv2 with ⟨x, hx, rfl⟩
      exact (split_secondOutN_inl_inr_iff hS y x).mpr (Finset.mem_filter.mp hx).2
  have hdisj_sec : Disjoint ((secondOutN T y).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((xSec y).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨_, _, h⟩
    exact Sum.inr_ne_inl h
  have hT_eq : secondOutN T y = T.inN {y} := (isOutKing_iff_secondOutN_eq_inN hS.2.1 y).mp hyKing
  have hsum_in : ∑ u ∈ D.inN {Sum.inl y}, w u =
      (∑ z ∈ T.inN {y}, w (Sum.inl z)) + (∑ x ∈ xIn y, w (Sum.inr x)) := by
    rw [hin_eq, Finset.sum_union hdisj_in, Finset.sum_map, Finset.sum_map]
    rfl
  have hsum_sec : (∑ z ∈ T.inN {y}, w (Sum.inl z)) + (∑ x ∈ xSec y, w (Sum.inr x)) ≤
      ∑ u ∈ secondOutN D (Sum.inl y), w u := by
    calc (∑ z ∈ T.inN {y}, w (Sum.inl z)) + (∑ x ∈ xSec y, w (Sum.inr x))
        = (∑ z ∈ secondOutN T y, w (Sum.inl z)) + (∑ x ∈ xSec y, w (Sum.inr x)) := by
          rw [hT_eq]
      _ = ∑ u ∈ (secondOutN T y).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (xSec y).map ⟨Sum.inr, Sum.inr_injective⟩, w u := by
          rw [Finset.sum_union hdisj_sec, Finset.sum_map, Finset.sum_map]
          rfl
      _ ≤ ∑ u ∈ secondOutN D (Sum.inl y), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun u _ _ => hw u)
  linarith

/-- **Attachment-Independent Split Dominance Theorem:** if `p : Simplex Y` is king-supported and
satisfies `RespectsCuts T (w ∘ Sum.inl) p`, then EVERY split oriented graph `D` on `Y ⊕ X` with
arbitrary nonnegative `w` on `X` has either an `x : X` succeeding on `Y` alone (without charging
any `X → Y → X` path!) or an out-king `y : Y` dominating its in-neighborhood. -/
theorem split_exists_dom_of_respectsCuts [Nonempty Y]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p : Simplex Y} (hking : ∀ y, ¬ T.IsOutKing y → p y = 0)
    (hCuts : RespectsCuts T (fun y => w (Sum.inl y)) p) :
    (∃ x : X,
      (∑ u ∈ D.inN {Sum.inr x}, w u) ≤
        (∑ y ∈ bPlus T (splitOutShore D x), w (Sum.inl y))) ∨
    (∃ y : Y, T.IsOutKing y ∧
      (∑ u ∈ D.inN {Sum.inl y}, w u) ≤ (∑ u ∈ secondOutN D (Sum.inl y), w u)) := by
  by_cases hx : ∃ x : X,
      (∑ y ∈ splitInShore D x, w (Sum.inl y)) ≤ (∑ y ∈ bPlus T (splitOutShore D x), w (Sum.inl y))
  · left
    obtain ⟨x, hxle⟩ := hx
    refine ⟨x, ?_⟩
    rw [split_inN_inr_eq hS, Finset.sum_map]
    exact hxle
  · right
    push Not at hx
    have hBnd := (respectsCuts_iff_boundary hS.2.1 (fun y => hw (Sum.inl y)) p.nonneg).mp hCuts
    have hforall : ∀ x : X,
        (∑ y ∈ splitOutShore D x, p y) ≤ (∑ y ∈ bMinus T (splitInShore D x), p y) := fun x =>
      hBnd (splitInShore D x) (splitOutShore D x) (splitInShore_disjoint_splitOutShore hS.1 x) (hx x)
    obtain ⟨y, hyKing, _, hyDom⟩ := exists_king_dom_of_forall_boundary_le hS hw hking hforall
    exact ⟨y, hyKing, hyDom⟩

/-- Direct dominance vertex corollary of `split_exists_dom_of_respectsCuts`. -/
theorem split_exists_dom_vertex_of_respectsCuts [Nonempty Y]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v)
    {p : Simplex Y} (hking : ∀ y, ¬ T.IsOutKing y → p y = 0)
    (hCuts : RespectsCuts T (fun y => w (Sum.inl y)) p) :
    ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  rcases split_exists_dom_of_respectsCuts hS hw hking hCuts with ⟨x, hx⟩ | ⟨y, _, hy⟩
  · refine ⟨Sum.inr x, le_trans hx ?_⟩
    calc ∑ y ∈ bPlus T (splitOutShore D x), w (Sum.inl y)
        = ∑ u ∈ (bPlus T (splitOutShore D x)).map ⟨Sum.inl, Sum.inl_injective⟩, w u := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ u ∈ secondOutN D (Sum.inr x), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg (split_bPlus_subset_secondOutN_inr hS x)
            (fun u _ _ => hw u)
  · exact ⟨Sum.inl y, hy⟩

end SplitNeighborhoods

/-- Raw existence (before king-support perturbation): given `TwoRelationIneq`, every weighted
tournament `(T, w)` with `w ≥ 0` admits a probability distribution `p : Simplex Y` satisfying
`RespectsCuts T w p`. -/
private theorem exists_respectsCuts_raw_of_twoRelationIneq.{u}
    {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (h2Rel : TwoRelationIneq.{u}) {T : Digraph Y} (hT : IsTournament T)
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    ∃ p : Simplex Y, RespectsCuts T w p := by
  let Cuts : Finset (Finset Y × Finset Y) :=
    Finset.univ.filter fun c =>
      c.1.Nonempty ∧ c.2.Nonempty ∧ Disjoint c.1 c.2 ∧ ShoresDirected T c.1 c.2 ∧
      (∑ y ∈ returnLink T c.1 c.2, w y) < (∑ y ∈ c.1, w y)
  by_cases hCuts : Cuts.Nonempty
  · let R := {c : Finset Y × Finset Y // c ∈ Cuts}
    have : Nonempty R := ⟨⟨hCuts.choose, hCuts.choose_spec⟩⟩
    let M : R → Y → ℝ := fun r y =>
      (if y ∈ returnLink T r.1.1 r.1.2 then (1 : ℝ) else 0) -
      (if y ∈ r.1.2 then (1 : ℝ) else 0)
    have hmatVec : ∀ (p : Y → ℝ) (r : R),
        matVec M p r = (∑ y ∈ returnLink T r.1.1 r.1.2, p y) - (∑ y ∈ r.1.2, p y) := by
      intro p r
      simp only [matVec, M, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      congr 1 <;> rw [← Finset.sum_filter] <;> congr 1 <;> ext y <;> simp
    by_cases hval : 0 ≤ vPrimal M
    · obtain ⟨p, hp⟩ := exists_rowMin_eq_vPrimal M
      refine ⟨p, fun U H hUne hHne hDisj hdir hW => ?_⟩
      let r : R := ⟨(U, H), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hUne, hHne, hDisj, hdir, hW⟩⟩
      have hge : 0 ≤ matVec M p r := by
        have h1 : vPrimal M ≤ matVec M p r := by rw [← hp]; exact rowMin_le M p r
        linarith
      rw [hmatVec] at hge
      linarith
    · exfalso
      have hv_lt : vPrimal M < 0 := lt_of_not_ge hval
      obtain ⟨q, hq⟩ := exists_colMax_lt_of_vPrimal_lt M hv_lt
      let I_r : R → Finset Y := fun r => rectAttachI T r.1.2
      let O_r : R → Finset Y := fun r => rectAttachO T r.1.1 r.1.2
      have hR_spec : ∀ r : R,
          r.1.1.Nonempty ∧ r.1.2.Nonempty ∧ Disjoint r.1.1 r.1.2 ∧
          ShoresDirected T r.1.1 r.1.2 ∧
          (∑ y ∈ returnLink T r.1.1 r.1.2, w y) < (∑ y ∈ r.1.1, w y) :=
        fun r => (Finset.mem_filter.mp r.2).2
      have hDisj_r : ∀ r : R, Disjoint (I_r r) (O_r r) := fun r =>
        (rectAttach_properties hT.1 (hR_spec r).2.2.1 (hR_spec r).2.2.2.1).1
      let gap : R → ℝ := fun r =>
        (∑ y ∈ I_r r, w y) - (∑ y ∈ bPlus T (O_r r), w y)
      have hgap_pos : ∀ r : R, 0 < gap r := fun r => by
        have h1 := rectAttach_weight_gap hT.1 (hR_spec r).2.2.1 (hR_spec r).2.2.2.1 hw
        have h2 := (hR_spec r).2.2.2.2
        dsimp only [gap, I_r, O_r]
        linarith
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
      have hδ_pos : 0 < δ := by
        obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty gap
        dsimp only [δ]
        rw [hr₀]
        exact hgap_pos r₀
      let η : ℝ := δ / 2
      have hη_pos : 0 < η := half_pos hδ_pos
      have hη_lt : ∀ r : R, η < gap r := fun r => by
        have hle : δ ≤ gap r := Finset.inf'_le gap (Finset.mem_univ r)
        dsimp only [η]
        linarith
      let D : Digraph (Y ⊕ R) := mkSplitDigraph T I_r O_r
      have hSplit : IsSplitOriented D T := isSplitOriented_mkSplitDigraph hT hDisj_r
      let W : Y ⊕ R → ℝ := Sum.elim w (fun r => η * q r)
      have hW_nn : ∀ v, 0 ≤ W v := by
        intro v
        cases v with
        | inl y => exact hw y
        | inr r => exact mul_nonneg (le_of_lt hη_pos) (q.nonneg r)
      obtain ⟨v, hv⟩ := exists_real_weighted_secondOutN_ge_inN_of_twoRelationIneq h2Rel hSplit.1 hW_nn
      cases v with
      | inr r =>
        have hin : ∑ u ∈ D.inN {Sum.inr r}, W u = ∑ y ∈ I_r r, w y := by
          rw [split_inN_inr_eq hSplit r, Finset.sum_map]
          have hsh : splitInShore D r = I_r r := by ext y; simp [D, mkSplitDigraph, splitInShore]
          rw [hsh]
          rfl
        have hsec_sub : secondOutN D (Sum.inr r) ⊆
            (bPlus T (O_r r)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          intro u hu
          cases u with
          | inl y =>
            refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y, ?_, rfl⟩)
            have hsh : splitOutShore D r = O_r r := by
              ext z; simp [D, mkSplitDigraph, splitOutShore]
            rw [← hsh]
            exact (split_secondOutN_inr_inl_iff hSplit r y).mp hu
          | inr r' =>
            exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r', Finset.mem_univ r', rfl⟩)
        have hdisj_sr : Disjoint ((bPlus T (O_r r)).map ⟨Sum.inl, Sum.inl_injective⟩)
            ((Finset.univ : Finset R).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_map.mp hu1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hu2 with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        have hsec_le : ∑ u ∈ secondOutN D (Sum.inr r), W u ≤
            (∑ y ∈ bPlus T (O_r r), w y) + η := by
          calc ∑ u ∈ secondOutN D (Sum.inr r), W u
              ≤ ∑ u ∈ (bPlus T (O_r r)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩, W u :=
                Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun u _ _ => hW_nn u)
            _ = (∑ y ∈ bPlus T (O_r r), w y) + ∑ r' : R, η * q r' := by
                rw [Finset.sum_union hdisj_sr, Finset.sum_map, Finset.sum_map]
                rfl
            _ = (∑ y ∈ bPlus T (O_r r), w y) + η := by
                rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
        have hlt := hη_lt r
        dsimp only [gap] at hlt
        linarith
      | inl y =>
        let rIn : Finset R := Finset.univ.filter fun r => y ∈ O_r r
        let rSec : Finset R := Finset.univ.filter fun r => y ∈ bMinus T (I_r r)
        have hin_eq : D.inN {Sum.inl y} =
            (T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            rIn.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext u
          cases u with
          | inl z => simp [D, mkSplitDigraph, Digraph.mem_inN]
          | inr r => simp [D, mkSplitDigraph, Digraph.mem_inN, rIn]
        have hdisj_in : Disjoint ((T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩)
            (rIn.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_map.mp hu1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hu2 with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        have hsum_in : ∑ u ∈ D.inN {Sum.inl y}, W u =
            (∑ z ∈ T.inN {y}, w z) + (∑ r ∈ rIn, η * q r) := by
          rw [hin_eq, Finset.sum_union hdisj_in, Finset.sum_map, Finset.sum_map]
          rfl
        have hsec_sub : secondOutN D (Sum.inl y) ⊆
            (T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            rSec.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          intro u hu
          cases u with
          | inl z =>
            refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨z, ?_, rfl⟩)
            exact T.mem_inN.mpr ⟨y, Finset.mem_singleton_self y,
              split_secondOutN_inl_inl_subset_inN hSplit y z hu⟩
          | inr r =>
            refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r, ?_, rfl⟩)
            have hsh : splitInShore D r = I_r r := by
              ext z; simp [D, mkSplitDigraph, splitInShore]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              hsh ▸ (split_secondOutN_inl_inr_iff hSplit y r).mp hu⟩
        have hdisj_sec : Disjoint ((T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩)
            (rSec.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_map.mp hu1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hu2 with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        have hsum_sec : ∑ u ∈ secondOutN D (Sum.inl y), W u ≤
            (∑ z ∈ T.inN {y}, w z) + (∑ r ∈ rSec, η * q r) := by
          calc ∑ u ∈ secondOutN D (Sum.inl y), W u
              ≤ ∑ u ∈ (T.inN {y}).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                  rSec.map ⟨Sum.inr, Sum.inr_injective⟩, W u :=
                Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun u _ _ => hW_nn u)
            _ = (∑ z ∈ T.inN {y}, w z) + (∑ r ∈ rSec, η * q r) := by
                rw [Finset.sum_union hdisj_sec, Finset.sum_map, Finset.sum_map]
                rfl
        have hdiff_le : (∑ r ∈ rSec, η * q r) - (∑ r ∈ rIn, η * q r) ≤ η * matTVec M q y := by
          have h1 : (∑ r ∈ rSec, η * q r) - (∑ r ∈ rIn, η * q r) =
              η * ∑ r : R,
                ((if y ∈ bMinus T (I_r r) then (1 : ℝ) else 0) -
                  (if y ∈ O_r r then (1 : ℝ) else 0)) * q r := by
            rw [Finset.mul_sum]
            have hL : ∑ r ∈ rSec, η * q r =
                ∑ r : R, η * ((if y ∈ bMinus T (I_r r) then (1 : ℝ) else 0) * q r) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            have hR : ∑ r ∈ rIn, η * q r =
                ∑ r : R, η * ((if y ∈ O_r r then (1 : ℝ) else 0) * q r) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            rw [hL, hR, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hη_pos)
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_right
            (rectAttach_pointwise_le hT.1 (hR_spec r).2.2.1 (hR_spec r).2.2.2.1 y) (q.nonneg r)
        have hcol_neg : matTVec M q y < 0 := lt_of_le_of_lt (le_colMax M q y) hq
        have hηcol_neg : η * matTVec M q y < 0 := mul_neg_of_pos_of_neg hη_pos hcol_neg
        linarith
  · refine ⟨Simplex.uniform, fun U H hUne hHne hDisj hdir hW => ?_⟩
    exfalso
    exact hCuts ⟨(U, H), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hUne, hHne, hDisj, hdir, hW⟩⟩

/-- **Quantifier-Swapped Weighted-Rectangle Existence Theorem:** given the reflexive two-relation
inequality oracle `h2Rel`, for EVERY finite nonempty tournament `T` and EVERY nonnegative weight
`w : Y → ℝ`, there exists a single king-supported probability distribution `p : Simplex Y`
satisfying `RespectsCuts T w p` (and equivalently `RespectsBoundary T w p`) simultaneously for all
directed rectangles and all bipartite attachments. -/
theorem exists_respectsCuts_of_twoRelationIneq.{u}
    {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (h2Rel : TwoRelationIneq.{u}) {T : Digraph Y} (hT : IsTournament T)
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    ∃ p : Simplex Y, (∀ h, ¬ T.IsOutKing h → p h = 0) ∧ RespectsCuts T w p := by
  let Cuts : Finset (Finset Y × Finset Y) :=
    Finset.univ.filter fun c =>
      c.1.Nonempty ∧ c.2.Nonempty ∧ Disjoint c.1 c.2 ∧ ShoresDirected T c.1 c.2 ∧
      (∑ y ∈ returnLink T c.1 c.2, w y) < (∑ y ∈ c.1, w y)
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      ∀ c ∈ Cuts, ε * (Fintype.card Y : ℝ) <
        (∑ y ∈ c.1, w y) - (∑ y ∈ returnLink T c.1 c.2, w y) := by
    by_cases hCuts : Cuts.Nonempty
    · let gap : Finset Y × Finset Y → ℝ :=
        fun c => (∑ y ∈ c.1, w y) - (∑ y ∈ returnLink T c.1 c.2, w y)
      let δ : ℝ := Cuts.inf' hCuts gap
      have hδ_pos : 0 < δ := by
        obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_mem_eq_inf' hCuts gap
        dsimp only [δ]
        rw [hmin]
        exact sub_pos.mpr (Finset.mem_filter.mp hc₀).2.2.2.2.2
      have hcard_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      refine ⟨δ / (2 * (Fintype.card Y : ℝ)), by positivity, fun c hc => ?_⟩
      have hle : δ ≤ gap c := Finset.inf'_le gap hc
      have hmul : δ / (2 * (Fintype.card Y : ℝ)) * (Fintype.card Y : ℝ) = δ / 2 := by
        field_simp [ne_of_gt hcard_pos]
      rw [hmul]
      dsimp only [gap] at hle
      linarith
    · refine ⟨1, zero_lt_one, fun c hc => (hCuts ⟨c, hc⟩).elim⟩
  obtain ⟨ε, hε_pos, hε_lt⟩ := hex_eps
  let w' : Y → ℝ := fun y => w y + ε
  have hw'_pos : ∀ y, 0 < w' y := fun y => by dsimp only [w']; linarith [hw y]
  obtain ⟨p, hpCuts'⟩ := exists_respectsCuts_raw_of_twoRelationIneq h2Rel hT (fun y => le_of_lt (hw'_pos y))
  refine ⟨p, fun h hnot => respectsCuts_eq_zero_of_not_isOutKing hT hw'_pos p.nonneg hpCuts' hnot, ?_⟩
  intro U H hUne hHne hDisj hdir hW
  have hc_mem : (U, H) ∈ Cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUne, hHne, hDisj, hdir, hW⟩
  have hW' : ∑ y ∈ returnLink T U H, w' y < ∑ y ∈ U, w' y := by
    have hL : ∑ y ∈ returnLink T U H, w' y =
        (∑ y ∈ returnLink T U H, w y) + ε * ((returnLink T U H).card : ℝ) := by
      simp only [w', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hU : ∑ y ∈ U, w' y = (∑ y ∈ U, w y) + ε * (U.card : ℝ) := by
      simp only [w', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hLcard : ((returnLink T U H).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
      exact_mod_cast Finset.card_le_univ (returnLink T U H)
    have hUcard : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hεL : ε * ((returnLink T U H).card : ℝ) ≤ ε * (Fintype.card Y : ℝ) :=
      mul_le_mul_of_nonneg_left hLcard (le_of_lt hε_pos)
    have hgap := hε_lt (U, H) hc_mem
    nlinarith
  exact hpCuts' U H hUne hHne hDisj hdir hW'

/-- Quantifier-swapped split-orientation dominance directly from `TwoRelationIneq`:
no `X → Y → X` paths are ever charged. -/
theorem split_exists_dom_of_twoRelationIneq.{u}
    {Y X : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype X] [DecidableEq X]
    (h2Rel : TwoRelationIneq.{u}) {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ x : X,
      (∑ u ∈ D.inN {Sum.inr x}, w u) ≤
        (∑ y ∈ bPlus T (splitOutShore D x), w (Sum.inl y))) ∨
    (∃ y : Y, T.IsOutKing y ∧
      (∑ u ∈ D.inN {Sum.inl y}, w u) ≤ (∑ u ∈ secondOutN D (Sum.inl y), w u)) := by
  obtain ⟨p, hking, hCuts⟩ :=
    exists_respectsCuts_of_twoRelationIneq h2Rel hS.2.1 (fun y => hw (Sum.inl y))
  exact split_exists_dom_of_respectsCuts hS hw hking hCuts

end WeightedRectanglesCore

/-! ## Section 2: Exact Substitution Product Law & Unbounded Minimum-Support Obstruction -/

section SubstitutionAndSupport

/-- Heterogeneous lexicographic tournament substitution `B[F]`. -/
abbrev substTournament {ι : Type*} {α : ι → Type*} (B : Digraph ι) (F : ∀ i, Digraph (α i)) :
    Digraph (Σ i, α i) :=
  Digraph.lex B F

/-- Uniform product tournament substitution `B[F]` on `ι × β`. -/
abbrev prodSubstTournament {ι β : Type*} (B : Digraph ι) (F : Digraph β) : Digraph (ι × β) :=
  Digraph.prodLex B F

lemma substTournament_adj_same {ι : Type*} {α : ι → Type*} (B : Digraph ι) (F : ∀ i, Digraph (α i))
    (i : ι) (u v : α i) :
    (substTournament B F).adj ⟨i, u⟩ ⟨i, v⟩ ↔ (F i).adj u v := by
  simp [substTournament, Digraph.lex, B.loopless i]

lemma substTournament_adj_ne {ι : Type*} {α : ι → Type*} (B : Digraph ι) (F : ∀ i, Digraph (α i))
    {i j : ι} (hij : i ≠ j) (u : α i) (v : α j) :
    (substTournament B F).adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := by
  simp [substTournament, Digraph.lex, hij]

lemma isTournament_substTournament {ι : Type*} {α : ι → Type*}
    {B : Digraph ι} {F : ∀ i, Digraph (α i)}
    (hB : IsTournament B) (hF : ∀ i, IsTournament (F i)) :
    IsTournament (substTournament B F) := by
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h1 h2
    by_cases hij : i = j
    · subst hij
      exact (hF i).1 u v ((substTournament_adj_same B F i u v).mp h1)
        ((substTournament_adj_same B F i v u).mp h2)
    · exact hB.1 i j ((substTournament_adj_ne B F hij u v).mp h1)
        ((substTournament_adj_ne B F (Ne.symm hij) v u).mp h2)
  · rintro ⟨i, u⟩ ⟨j, v⟩ hne
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun h => hne (by rw [h])
      rcases (hF i).2 u v huv with h1 | h2
      · exact Or.inl ((substTournament_adj_same B F i u v).mpr h1)
      · exact Or.inr ((substTournament_adj_same B F i v u).mpr h2)
    · rcases hB.2 i j hij with h1 | h2
      · exact Or.inl ((substTournament_adj_ne B F hij u v).mpr h1)
      · exact Or.inr ((substTournament_adj_ne B F (Ne.symm hij) v u).mpr h2)

lemma isTournament_prodSubstTournament {ι β : Type*} {B : Digraph ι} {F : Digraph β}
    (hB : IsTournament B) (hF : IsTournament F) :
    IsTournament (prodSubstTournament B F) := by
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ (h1 | ⟨rfl, h1⟩) (h2 | ⟨heq, h2⟩)
    · exact hB.1 i j h1 h2
    · subst heq; exact B.loopless _ h1
    · exact B.loopless _ h2
    · exact hF.1 u v h1 h2
  · rintro ⟨i, u⟩ ⟨j, v⟩ hne
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun h => hne (by rw [h])
      rcases hF.2 u v huv with h1 | h2
      · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    · rcases hB.2 i j hij with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)

/-- Block total of a real-valued function on a sigma type `Σ i, α i`. -/
def blockSum {ι : Type*} {α : ι → Type*} [∀ i, Fintype (α i)]
    (f : (Σ i, α i) → ℝ) (i : ι) : ℝ :=
  ∑ u : α i, f ⟨i, u⟩

/-- Product weight on `ι × β`. -/
def prodWeight {ι β : Type*} (wB : ι → ℝ) (wF : β → ℝ) (x : ι × β) : ℝ :=
  wB x.1 * wF x.2

/-- Nonzero support finset of a real-valued measure. -/
noncomputable def measureSupp {Y : Type*} [Fintype Y] (p : Y → ℝ) : Finset Y :=
  Finset.univ.filter fun y => p y ≠ 0

@[simp]
lemma mem_measureSupp {Y : Type*} [Fintype Y] {p : Y → ℝ} {y : Y} :
    y ∈ measureSupp p ↔ p y ≠ 0 := by
  simp [measureSupp]

/-- Minimum support cardinality over all probability distributions satisfying `RespectsCuts T w`. -/
noncomputable def minSupport {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T : Digraph Y) (w : Y → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ p : Simplex Y, RespectsCuts T w p ∧ (measureSupp p).card = k}

lemma minSupport_le_of_respectsCuts {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w : Y → ℝ} {p : Simplex Y} (hp : RespectsCuts T w p) :
    minSupport T w ≤ (measureSupp p).card :=
  Nat.sInf_le ⟨p, hp, rfl⟩

lemma exists_minSupport_witness {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w : Y → ℝ} (hex : ∃ p : Simplex Y, RespectsCuts T w p) :
    ∃ p : Simplex Y, RespectsCuts T w p ∧ (measureSupp p).card = minSupport T w := by
  have hne : {k : ℕ | ∃ p : Simplex Y, RespectsCuts T w p ∧ (measureSupp p).card = k}.Nonempty := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨(measureSupp p).card, p, hp, rfl⟩
  exact Nat.sInf_mem hne

lemma respectsCuts_scale_weight {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w p : Y → ℝ} {c : ℝ} (hc : 0 < c) :
    RespectsCuts T (fun y => c * w y) p ↔ RespectsCuts T w p := by
  constructor <;> intro h U H hUne hHne hDisj hdir hW
  · apply h U H hUne hHne hDisj hdir
    simp only [← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left hW hc
  · apply h U H hUne hHne hDisj hdir
    simp only [← Finset.mul_sum] at hW
    exact lt_of_mul_lt_mul_left hW (le_of_lt hc)

lemma respectsCuts_scale_measure {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w p : Y → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : RespectsCuts T w p) :
    RespectsCuts T w (fun y => c * p y) := by
  intro U H hUne hHne hDisj hdir hW
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h U H hUne hHne hDisj hdir hW) hc

lemma respectsCuts_scale_measure_iff {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w p : Y → ℝ} {c : ℝ} (hc : 0 < c) :
    RespectsCuts T w (fun y => c * p y) ↔ RespectsCuts T w p := by
  constructor
  · intro h U H hUne hHne hDisj hdir hW
    have h1 := h U H hUne hHne hDisj hdir hW
    simp only [← Finset.mul_sum] at h1
    exact le_of_mul_le_mul_left h1 hc
  · exact respectsCuts_scale_measure (le_of_lt hc)

lemma minSupport_scale_weight {Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : Digraph Y} {w : Y → ℝ} {c : ℝ} (hc : 0 < c) :
    minSupport T (fun y => c * w y) = minSupport T w := by
  unfold minSupport
  congr 1
  ext k
  simp [respectsCuts_scale_weight hc]

/-- Equivalence invariance of `RespectsCuts` along `Digraph.comap`. -/
lemma respectsCuts_comap_iff {Y₁ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (T : Digraph Y₂) (e : Y₁ ≃ Y₂) (w p : Y₂ → ℝ) :
    RespectsCuts (T.comap e) (w ∘ e) (p ∘ e) ↔ RespectsCuts T w p := by
  have hlink : ∀ U H : Finset Y₁,
      (returnLink (T.comap e) U H).map e.toEmbedding =
        returnLink T (U.map e.toEmbedding) (H.map e.toEmbedding) := by
    intro U H
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_returnLink, Digraph.comap]
    constructor
    · rintro ⟨x, ⟨⟨h, hh, hhx⟩, ⟨u, hu, hxu⟩⟩, rfl⟩
      exact ⟨⟨e h, ⟨h, hh, rfl⟩, hhx⟩, ⟨e u, ⟨u, hu, rfl⟩, hxu⟩⟩
    · rintro ⟨⟨h', ⟨h, hh, rfl⟩, hhy⟩, ⟨u', ⟨u, hu, rfl⟩, hyu⟩⟩
      refine ⟨e.symm y, ⟨⟨h, hh, ?_⟩, ⟨u, hu, ?_⟩⟩, e.apply_symm_apply y⟩
      · simpa using hhy
      · simpa using hyu
  constructor
  · intro hC U H hUne hHne hDisj hdir hW
    let U₁ := U.map e.symm.toEmbedding
    let H₁ := H.map e.symm.toEmbedding
    have hU₁ : U₁.map e.toEmbedding = U := by
      ext y; simp [U₁]
    have hH₁ : H₁.map e.toEmbedding = H := by
      ext y; simp [H₁]
    have hL₁ : (returnLink (T.comap e) U₁ H₁).map e.toEmbedding = returnLink T U H := by
      rw [hlink, hU₁, hH₁]
    have hW₁ : ∑ x ∈ returnLink (T.comap e) U₁ H₁, w (e x) < ∑ x ∈ U₁, w (e x) := by
      have h1 : ∑ x ∈ returnLink (T.comap e) U₁ H₁, w (e x) = ∑ y ∈ returnLink T U H, w y := by
        conv_rhs => rw [← hL₁]
        rw [Finset.sum_map]; rfl
      have h2 : ∑ x ∈ U₁, w (e x) = ∑ y ∈ U, w y :=
        (Finset.sum_map U₁ e.toEmbedding w).symm.trans (by rw [hU₁])
      linarith
    have hdir₁ : ShoresDirected (T.comap e) U₁ H₁ := by
      intro u hu h hh
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hh with ⟨h', hh', rfl⟩
      simpa [Digraph.comap] using hdir u' hu' h' hh'
    have hdisj₁ : Disjoint U₁ H₁ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨h', hh', heq⟩
      have : u' = h' := (e.symm.injective heq).symm
      exact Finset.disjoint_left.mp hDisj hu' (this ▸ hh')
    have hP₁ := hC U₁ H₁ hUne.map hHne.map hdisj₁ hdir₁ hW₁
    dsimp only [Function.comp_apply] at hP₁
    have h1 : ∑ x ∈ H₁, p (e x) = ∑ y ∈ H, p y :=
      (Finset.sum_map H₁ e.toEmbedding p).symm.trans (by rw [hH₁])
    have h2 : ∑ x ∈ returnLink (T.comap e) U₁ H₁, p (e x) = ∑ y ∈ returnLink T U H, p y := by
      conv_rhs => rw [← hL₁]
      rw [Finset.sum_map]; rfl
    linarith
  · intro hC U H hUne hHne hDisj hdir hW
    let U₂ := U.map e.toEmbedding
    let H₂ := H.map e.toEmbedding
    have hL : (returnLink (T.comap e) U H).map e.toEmbedding = returnLink T U₂ H₂ := hlink U H
    have hW₂ : ∑ y ∈ returnLink T U₂ H₂, w y < ∑ y ∈ U₂, w y := by
      rw [← hL, Finset.sum_map, Finset.sum_map]
      exact hW
    have hdir₂ : ShoresDirected T U₂ H₂ := by
      intro u hu h hh
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hh with ⟨h', hh', rfl⟩
      exact hdir u' hu' h' hh'
    have hdisj₂ : Disjoint U₂ H₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_map.mp hy1 with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hy2 with ⟨h', hh', heq⟩
      exact Finset.disjoint_left.mp hDisj hu' ((e.injective heq).symm ▸ hh')
    have hP₂ := hC U₂ H₂ hUne.map hHne.map hdisj₂ hdir₂ hW₂
    rw [← hL, Finset.sum_map, Finset.sum_map] at hP₂
    exact hP₂

lemma minSupport_comap {Y₁ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (T : Digraph Y₂) (e : Y₁ ≃ Y₂) (w : Y₂ → ℝ) :
    minSupport (T.comap e) (w ∘ e) = minSupport T w := by
  unfold minSupport
  congr 1
  ext k
  constructor
  · rintro ⟨p₁, hp₁, hcard⟩
    let p₂ : Simplex Y₂ :=
      { toFun := fun y => p₁ (e.symm y)
        nonneg := fun y => p₁.nonneg (e.symm y)
        sum_eq_one := by
          rw [Equiv.sum_comp e.symm p₁]
          exact p₁.sum_eq_one }
    have hp₂_comp : (p₂ : Y₂ → ℝ) ∘ e = (p₁ : Y₁ → ℝ) := by
      funext x; simp [p₂]
    refine ⟨p₂, (respectsCuts_comap_iff T e w p₂).mp (by rwa [hp₂_comp]), ?_⟩
    rw [← hcard]
    refine Finset.card_nbij (fun y => e.symm y) ?_ ?_ ?_
    · intro y hy; simpa [measureSupp, p₂] using hy
    · intro a _ b _ h; exact e.symm.injective h
    · intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      simpa [measureSupp, p₂] using hx
  · rintro ⟨p₂, hp₂, hcard⟩
    let p₁ : Simplex Y₁ :=
      { toFun := fun x => p₂ (e x)
        nonneg := fun x => p₂.nonneg (e x)
        sum_eq_one := by
          rw [Equiv.sum_comp e p₂]
          exact p₂.sum_eq_one }
    refine ⟨p₁, (respectsCuts_comap_iff T e w p₂).mpr hp₂, ?_⟩
    rw [← hcard]
    refine Finset.card_nbij (fun x => e x) ?_ ?_ ?_
    · intro x hx; simpa [measureSupp, p₁] using hx
    · intro a _ b _ h; exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [measureSupp, p₁] using hy

/-- **Exact Substitution Product Law for Weighted Rectangles:** a nonnegative measure `p` satisfies
`RespectsCuts` on `substTournament B F` with weight `w` if and only if its block totals satisfy
`RespectsCuts` on the base tournament `B` with block weights AND every fiber restriction satisfies
`RespectsCuts` internally on `F i`. -/
theorem respectsCuts_substitution_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {B : Digraph ι} {F : ∀ i, Digraph (α i)}
    (hB : IsTournament B) (_hF : ∀ i, IsTournament (F i))
    {w p : (Σ i, α i) → ℝ} (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x) :
    RespectsCuts (substTournament B F) w p ↔
      RespectsCuts B (blockSum w) (blockSum p) ∧
      ∀ i : ι, RespectsCuts (F i) (fun u => w ⟨i, u⟩) (fun u => p ⟨i, u⟩) := by
  let S := substTournament B F
  have hSumFull : ∀ (f : (Σ i, α i) → ℝ) (A : Finset ι),
      ∑ x ∈ A.sigma (fun i => (Finset.univ : Finset (α i))), f x = ∑ i ∈ A, blockSum f i := by
    intro f A
    rw [Finset.sum_sigma]
    rfl
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · intro J K hJne hKne hDisj hdir hW
      let U : Finset (Σ i, α i) := J.sigma (fun _ => Finset.univ)
      let H : Finset (Σ i, α i) := K.sigma (fun _ => Finset.univ)
      have hUne : U.Nonempty := by
        obtain ⟨j, hj⟩ := hJne
        exact ⟨⟨j, Classical.arbitrary (α j)⟩, Finset.mem_sigma.mpr ⟨hj, Finset.mem_univ _⟩⟩
      have hHne : H.Nonempty := by
        obtain ⟨k, hk⟩ := hKne
        exact ⟨⟨k, Classical.arbitrary (α k)⟩, Finset.mem_sigma.mpr ⟨hk, Finset.mem_univ _⟩⟩
      have hDisjUH : Disjoint U H := by
        rw [Finset.disjoint_left]
        rintro ⟨i, u⟩ hu hh
        exact Finset.disjoint_left.mp hDisj (Finset.mem_sigma.mp hu).1 (Finset.mem_sigma.mp hh).1
      have hdirUH : ShoresDirected S U H := by
        rintro ⟨j, u⟩ hu ⟨k, v⟩ hh
        have hj := (Finset.mem_sigma.mp hu).1
        have hk := (Finset.mem_sigma.mp hh).1
        have hne : j ≠ k := fun heq => Finset.disjoint_left.mp hDisj hj (heq ▸ hk)
        exact (substTournament_adj_ne B F hne u v).mpr (hdir j hj k hk)
      have hL_eq : returnLink S U H = (returnLink B J K).sigma (fun _ => Finset.univ) := by
        ext ⟨m, z⟩
        simp only [mem_returnLink, Finset.mem_sigma, Finset.mem_univ, and_true, U, H]
        constructor
        · rintro ⟨⟨⟨k, v⟩, hk, hkm⟩, ⟨⟨j, u⟩, hj, hmj⟩⟩
          have hne_km : k ≠ m := by
            rintro rfl
            have hne_kj : k ≠ j := fun heq => Finset.disjoint_left.mp hDisj hj (heq ▸ hk)
            have hB_kj : B.adj k j := (substTournament_adj_ne B F hne_kj z u).mp hmj
            exact hB.1 j k (hdir j hj k hk) hB_kj
          have hne_mj : m ≠ j := by
            rintro rfl
            have hne_km' : k ≠ m := fun heq => Finset.disjoint_left.mp hDisj hj (heq ▸ hk)
            have hB_km : B.adj k m := (substTournament_adj_ne B F hne_km' v z).mp hkm
            exact hB.1 m k (hdir m hj k hk) hB_km
          exact ⟨⟨k, hk, (substTournament_adj_ne B F hne_km v z).mp hkm⟩,
            ⟨j, hj, (substTournament_adj_ne B F hne_mj z u).mp hmj⟩⟩
        · rintro ⟨⟨k, hk, hBkm⟩, ⟨j, hj, hBmj⟩⟩
          have hne_km : k ≠ m := fun heq => B.loopless k (heq ▸ hBkm)
          have hne_mj : m ≠ j := fun heq => B.loopless m (heq ▸ hBmj)
          exact ⟨⟨⟨k, Classical.arbitrary (α k)⟩, hk,
              (substTournament_adj_ne B F hne_km _ _).mpr hBkm⟩,
            ⟨⟨j, Classical.arbitrary (α j)⟩, hj,
              (substTournament_adj_ne B F hne_mj _ _).mpr hBmj⟩⟩
      have hW' : ∑ x ∈ returnLink S U H, w x < ∑ x ∈ U, w x := by
        rw [hL_eq, hSumFull, hSumFull]
        exact hW
      have hP' := hC U H hUne hHne hDisjUH hdirUH hW'
      rw [hL_eq, hSumFull, hSumFull] at hP'
      exact hP'
    · intro i Ui Hi hUne hHne hDisj hdir hW
      let emb : α i ↪ Σ j, α j := ⟨fun u => ⟨i, u⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
      let U : Finset (Σ j, α j) := Ui.map emb
      let H : Finset (Σ j, α j) := Hi.map emb
      have hL_eq : returnLink S U H = (returnLink (F i) Ui Hi).map emb := by
        ext ⟨m, z⟩
        simp only [mem_returnLink, Finset.mem_map, U, H, emb]
        constructor
        · rintro ⟨⟨⟨_, h⟩, ⟨h', hh', heqh⟩, hhz⟩, ⟨⟨_, u⟩, ⟨u', hu', hequ⟩, hzu⟩⟩
          have h1 : (⟨i, h'⟩ : Σ j, α j) = ⟨_, h⟩ := heqh
          have h2 : (⟨i, u'⟩ : Σ j, α j) = ⟨_, u⟩ := hequ
          rw [← h1] at hhz
          rw [← h2] at hzu
          have hmi : m = i := by
            by_contra hne
            have hBim : B.adj i m := (substTournament_adj_ne B F (Ne.symm hne) h' z).mp hhz
            have hBmi : B.adj m i := (substTournament_adj_ne B F hne z u').mp hzu
            exact hB.1 i m hBim hBmi
          subst hmi
          refine ⟨z, ⟨⟨h', hh', (substTournament_adj_same B F m h' z).mp hhz⟩,
            ⟨u', hu', (substTournament_adj_same B F m z u').mp hzu⟩⟩, rfl⟩
        · rintro ⟨z', ⟨⟨h, hh, hhz⟩, ⟨u, hu, hzu⟩⟩, heq⟩
          cases heq
          exact ⟨⟨⟨i, h⟩, ⟨h, hh, rfl⟩, (substTournament_adj_same B F i h z').mpr hhz⟩,
            ⟨⟨i, u⟩, ⟨u, hu, rfl⟩, (substTournament_adj_same B F i z' u).mpr hzu⟩⟩
      have hdirUH : ShoresDirected S U H := by
        intro x hx y hy
        rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨h, hh, rfl⟩
        exact (substTournament_adj_same B F i u h).mpr (hdir u hu h hh)
      have hW' : ∑ x ∈ returnLink S U H, w x < ∑ x ∈ U, w x := by
        rw [hL_eq, Finset.sum_map, Finset.sum_map]
        exact hW
      have hdisjUH : Disjoint U H := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨h, hh, heq⟩
        exact Finset.disjoint_left.mp hDisj hu ((emb.injective heq).symm ▸ hh)
      have hP' := hC U H hUne.map hHne.map hdisjUH hdirUH hW'
      rw [hL_eq, Finset.sum_map, Finset.sum_map] at hP'
      exact hP'
  · rintro ⟨hBase, hFiber⟩ U H hUne hHne hDisj hdir hW
    let J : Finset ι := U.image Sigma.fst
    let K : Finset ι := H.image Sigma.fst
    have hJne : J.Nonempty := hUne.image Sigma.fst
    have hKne : K.Nonempty := hHne.image Sigma.fst
    have hU_sub : U ⊆ J.sigma (fun _ => Finset.univ) := by
      rintro ⟨i, u⟩ hu
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨i, u⟩, hu, rfl⟩, Finset.mem_univ u⟩
    have hH_sub : H ⊆ K.sigma (fun _ => Finset.univ) := by
      rintro ⟨i, u⟩ hh
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨i, u⟩, hh, rfl⟩, Finset.mem_univ u⟩
    have hExt_dir : ∀ j ∈ J, ∀ k ∈ K, j ≠ k → B.adj j k := by
      intro j hj k hk hne
      rcases Finset.mem_image.mp hj with ⟨⟨j', u⟩, hu, rfl⟩
      rcases Finset.mem_image.mp hk with ⟨⟨k', v⟩, hv, rfl⟩
      exact (substTournament_adj_ne B F hne u v).mp (hdir ⟨j', u⟩ hu ⟨k', v⟩ hv)
    have hExt_link : ∀ (A₁ A₂ : Finset ι), A₁ ⊆ J → A₂ ⊆ K →
        (returnLink B A₁ A₂).sigma (fun _ => Finset.univ) ⊆ returnLink S U H := by
      rintro A₁ A₂ hA₁ hA₂ ⟨m, z⟩ hm
      rcases Finset.mem_sigma.mp hm with ⟨hmL, _⟩
      rcases mem_returnLink.mp hmL with ⟨⟨k, hk, hBkm⟩, ⟨j, hj, hBmj⟩⟩
      rcases Finset.mem_image.mp (hA₂ hk) with ⟨⟨k', v⟩, hv, rfl⟩
      rcases Finset.mem_image.mp (hA₁ hj) with ⟨⟨j', u⟩, hu, rfl⟩
      have hne_km : k' ≠ m := fun heq => B.loopless k' (heq ▸ hBkm)
      have hne_mj : m ≠ j' := fun heq => B.loopless m (heq ▸ hBmj)
      exact mem_returnLink.mpr
        ⟨⟨⟨k', v⟩, hv, (substTournament_adj_ne B F hne_km v z).mpr hBkm⟩,
         ⟨⟨j', u⟩, hu, (substTournament_adj_ne B F hne_mj z u).mpr hBmj⟩⟩
    by_cases hDisjJK : Disjoint J K
    · have hdirJK : ShoresDirected B J K := fun j hj k hk =>
        hExt_dir j hj k hk (fun heq => Finset.disjoint_left.mp hDisjJK hj (heq ▸ hk))
      have hLsub : (returnLink B J K).sigma (fun _ => Finset.univ) ⊆ returnLink S U H :=
        hExt_link J K Finset.Subset.rfl Finset.Subset.rfl
      have hW_base : ∑ i ∈ returnLink B J K, blockSum w i < ∑ i ∈ J, blockSum w i := by
        rw [← hSumFull, ← hSumFull]
        calc ∑ x ∈ (returnLink B J K).sigma (fun _ => Finset.univ), w x
            ≤ ∑ x ∈ returnLink S U H, w x :=
              Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun x _ _ => hw x)
          _ < ∑ x ∈ U, w x := hW
          _ ≤ ∑ x ∈ J.sigma (fun _ => Finset.univ), w x :=
              Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun x _ _ => hw x)
      have hP_base := hBase J K hJne hKne hDisjJK hdirJK hW_base
      calc ∑ x ∈ H, p x
          ≤ ∑ x ∈ K.sigma (fun _ => Finset.univ), p x :=
            Finset.sum_le_sum_of_subset_of_nonneg hH_sub (fun x _ _ => hp x)
        _ = ∑ i ∈ K, blockSum p i := hSumFull p K
        _ ≤ ∑ i ∈ returnLink B J K, blockSum p i := hP_base
        _ = ∑ x ∈ (returnLink B J K).sigma (fun _ => Finset.univ), p x := (hSumFull p _).symm
        _ ≤ ∑ x ∈ returnLink S U H, p x :=
            Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun x _ _ => hp x)
    · rw [Finset.not_disjoint_iff] at hDisjJK
      obtain ⟨i, hiJ, hiK⟩ := hDisjJK
      have hUnique : ∀ j, j ∈ J → j ∈ K → j = i := by
        intro j hjJ hjK
        by_contra hne
        exact hB.1 j i (hExt_dir j hjJ i hiK hne) (hExt_dir i hiJ j hjK (Ne.symm hne))
      let J₀ : Finset ι := J.erase i
      let K₀ : Finset ι := K.erase i
      have hDisjJ₀K : Disjoint J₀ K := by
        rw [Finset.disjoint_left]
        intro j hjJ₀ hjK
        exact (Finset.mem_erase.mp hjJ₀).1 (hUnique j (Finset.mem_erase.mp hjJ₀).2 hjK)
      have hDisjJK₀ : Disjoint J K₀ := by
        rw [Finset.disjoint_left]
        intro j hjJ hjK₀
        exact (Finset.mem_erase.mp hjK₀).1 (hUnique j hjJ (Finset.mem_erase.mp hjK₀).2)
      have hdirJ₀K : ShoresDirected B J₀ K := fun j hj k hk =>
        hExt_dir j (Finset.mem_erase.mp hj).2 k hk
          (fun heq => Finset.disjoint_left.mp hDisjJ₀K hj (heq ▸ hk))
      have hdirJK₀ : ShoresDirected B J K₀ := fun j hj k hk =>
        hExt_dir j hj k (Finset.mem_erase.mp hk).2
          (fun heq => Finset.disjoint_left.mp hDisjJK₀ hj (heq ▸ hk))
      let E₁ : Finset ι := returnLink B J₀ K
      let E₂ : Finset ι := returnLink B J K₀
      let E : Finset ι := E₁ ∪ E₂
      have hiNotE : i ∉ E := by
        intro hiE
        rcases Finset.mem_union.mp hiE with hi1 | hi2
        · exact Finset.disjoint_left.mp (disjoint_returnLink_right hB.1 hdirJ₀K) hiK hi1
        · exact Finset.disjoint_left.mp (disjoint_returnLink_left hB.1 hdirJK₀) hiJ hi2
      let emb : α i ↪ Σ j, α j := ⟨fun u => ⟨i, u⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
      let Ui : Finset (α i) := Finset.univ.filter fun u => (⟨i, u⟩ : Σ j, α j) ∈ U
      let Hi : Finset (α i) := Finset.univ.filter fun u => (⟨i, u⟩ : Σ j, α j) ∈ H
      have hUine : Ui.Nonempty := by
        rcases Finset.mem_image.mp hiJ with ⟨⟨i', u⟩, hu, heq⟩
        dsimp only at heq
        subst heq
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      have hHine : Hi.Nonempty := by
        rcases Finset.mem_image.mp hiK with ⟨⟨i', v⟩, hv, heq⟩
        dsimp only at heq
        subst heq
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      have hDisjUiHi : Disjoint Ui Hi := by
        rw [Finset.disjoint_left]
        intro u hu hh
        exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hh).2
      have hdirUiHi : ShoresDirected (F i) Ui Hi := by
        intro u hu h hh
        exact (substTournament_adj_same B F i u h).mp
          (hdir ⟨i, u⟩ (Finset.mem_filter.mp hu).2 ⟨i, h⟩ (Finset.mem_filter.mp hh).2)
      let Li : Finset (α i) := returnLink (F i) Ui Hi
      have hE_sub : E.sigma (fun _ => Finset.univ) ⊆ returnLink S U H := by
        intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hmE, hmem⟩
        rcases Finset.mem_union.mp hmE with hm1 | hm2
        · exact hExt_link J₀ K (Finset.erase_subset i J) Finset.Subset.rfl
            (Finset.mem_sigma.mpr ⟨hm1, hmem⟩)
        · exact hExt_link J K₀ Finset.Subset.rfl (Finset.erase_subset i K)
            (Finset.mem_sigma.mpr ⟨hm2, hmem⟩)
      have hLi_sub : Li.map emb ⊆ returnLink S U H := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
        rcases mem_returnLink.mp hz with ⟨⟨h, hh, hhz⟩, ⟨u, hu, hzu⟩⟩
        exact mem_returnLink.mpr
          ⟨⟨⟨i, h⟩, (Finset.mem_filter.mp hh).2, (substTournament_adj_same B F i h z).mpr hhz⟩,
           ⟨⟨i, u⟩, (Finset.mem_filter.mp hu).2, (substTournament_adj_same B F i z u).mpr hzu⟩⟩
      have hDisjELi : Disjoint (E.sigma (fun _ => Finset.univ)) (Li.map emb) := by
        rw [Finset.disjoint_left]
        intro x hxE hxL
        rcases Finset.mem_map.mp hxL with ⟨z, _, rfl⟩
        exact hiNotE (Finset.mem_sigma.mp hxE).1
      have hL_lb : ∀ (f : (Σ j, α j) → ℝ), (∀ x, 0 ≤ f x) →
          (∑ j ∈ E, blockSum f j) + (∑ u ∈ Li, f ⟨i, u⟩) ≤ ∑ x ∈ returnLink S U H, f x := by
        intro f hf
        calc (∑ j ∈ E, blockSum f j) + (∑ u ∈ Li, f ⟨i, u⟩)
            = (∑ x ∈ E.sigma (fun _ => Finset.univ), f x) + (∑ x ∈ Li.map emb, f x) := by
              rw [hSumFull, Finset.sum_map]; rfl
          _ = ∑ x ∈ E.sigma (fun _ => Finset.univ) ∪ Li.map emb, f x :=
              (Finset.sum_union hDisjELi).symm
          _ ≤ ∑ x ∈ returnLink S U H, f x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hE_sub hLi_sub)
                (fun x _ _ => hf x)
      have hU_ub : ∑ x ∈ U, w x ≤ (∑ j ∈ J₀, blockSum w j) + (∑ u ∈ Ui, w ⟨i, u⟩) := by
        have hsub : U ⊆ J₀.sigma (fun _ => Finset.univ) ∪ Ui.map emb := by
          rintro ⟨j, u⟩ hu
          by_cases hji : j = i
          · subst hji
            exact Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
                ⟨hji, Finset.mem_image.mpr ⟨⟨j, u⟩, hu, rfl⟩⟩, Finset.mem_univ u⟩)
        have hd : Disjoint (J₀.sigma (fun _ => Finset.univ)) (Ui.map emb) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_map.mp hx2 with ⟨_, _, rfl⟩
          exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hx1).1).1 rfl
        calc ∑ x ∈ U, w x
            ≤ ∑ x ∈ J₀.sigma (fun _ => Finset.univ) ∪ Ui.map emb, w x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
          _ = (∑ j ∈ J₀, blockSum w j) + (∑ u ∈ Ui, w ⟨i, u⟩) := by
              rw [Finset.sum_union hd, hSumFull, Finset.sum_map]; rfl
      have hH_ub : ∑ x ∈ H, p x ≤ (∑ j ∈ K₀, blockSum p j) + (∑ u ∈ Hi, p ⟨i, u⟩) := by
        have hsub : H ⊆ K₀.sigma (fun _ => Finset.univ) ∪ Hi.map emb := by
          rintro ⟨j, u⟩ hh
          by_cases hji : j = i
          · subst hji
            exact Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hh⟩, rfl⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
                ⟨hji, Finset.mem_image.mpr ⟨⟨j, u⟩, hh, rfl⟩⟩, Finset.mem_univ u⟩)
        have hd : Disjoint (K₀.sigma (fun _ => Finset.univ)) (Hi.map emb) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_map.mp hx2 with ⟨_, _, rfl⟩
          exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hx1).1).1 rfl
        calc ∑ x ∈ H, p x
            ≤ ∑ x ∈ K₀.sigma (fun _ => Finset.univ) ∪ Hi.map emb, p x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp x)
          _ = (∑ j ∈ K₀, blockSum p j) + (∑ u ∈ Hi, p ⟨i, u⟩) := by
              rw [Finset.sum_union hd, hSumFull, Finset.sum_map]; rfl
      have hblockW_nn : ∀ j, 0 ≤ blockSum w j := fun j => Finset.sum_nonneg fun u _ => hw ⟨j, u⟩
      have hblockP_nn : ∀ j, 0 ≤ blockSum p j := fun j => Finset.sum_nonneg fun u _ => hp ⟨j, u⟩
      by_cases hCase1 : (∑ j ∈ E, blockSum w j) < (∑ j ∈ J₀, blockSum w j)
      · have hJ₀ne : J₀.Nonempty := by
          by_contra hE0
          rw [Finset.not_nonempty_iff_eq_empty] at hE0
          have hnn : 0 ≤ ∑ j ∈ E, blockSum w j := Finset.sum_nonneg fun j _ => hblockW_nn j
          simp only [hE0, Finset.sum_empty] at hCase1
          linarith
        have hW1 : ∑ j ∈ E₁, blockSum w j < ∑ j ∈ J₀, blockSum w j :=
          lt_of_le_of_lt
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun j _ _ => hblockW_nn j))
            hCase1
        have hP1 := hBase J₀ K hJ₀ne hKne hDisjJ₀K hdirJ₀K hW1
        have hP_E : ∑ j ∈ E₁, blockSum p j ≤ ∑ j ∈ E, blockSum p j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun j _ _ => hblockP_nn j)
        have hLi_nn : 0 ≤ ∑ u ∈ Li, p ⟨i, u⟩ := Finset.sum_nonneg fun u _ => hp ⟨i, u⟩
        calc ∑ x ∈ H, p x
            ≤ ∑ x ∈ K.sigma (fun _ => Finset.univ), p x :=
              Finset.sum_le_sum_of_subset_of_nonneg hH_sub (fun x _ _ => hp x)
          _ = ∑ j ∈ K, blockSum p j := hSumFull p K
          _ ≤ ∑ j ∈ E, blockSum p j := le_trans hP1 hP_E
          _ ≤ (∑ j ∈ E, blockSum p j) + (∑ u ∈ Li, p ⟨i, u⟩) := by linarith
          _ ≤ ∑ x ∈ returnLink S U H, p x := hL_lb p hp
      · push Not at hCase1
        have hL_w := hL_lb w hw
        have hWi : ∑ u ∈ Li, w ⟨i, u⟩ < ∑ u ∈ Ui, w ⟨i, u⟩ := by linarith
        have hPi : ∑ u ∈ Hi, p ⟨i, u⟩ ≤ ∑ u ∈ Li, p ⟨i, u⟩ :=
          hFiber i Ui Hi hUine hHine hDisjUiHi hdirUiHi hWi
        have hP_K₀ : ∑ j ∈ K₀, blockSum p j ≤ ∑ j ∈ E, blockSum p j := by
          by_cases hK₀ne : K₀.Nonempty
          · have hWJ : ∑ j ∈ E₂, blockSum w j < ∑ j ∈ J, blockSum w j := by
              have hE2_le : ∑ j ∈ E₂, blockSum w j ≤ ∑ j ∈ E, blockSum w j :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                  (fun j _ _ => hblockW_nn j)
              have hLi_nn : 0 ≤ ∑ u ∈ Li, w ⟨i, u⟩ := Finset.sum_nonneg fun u _ => hw ⟨i, u⟩
              have hU_leJ : ∑ x ∈ U, w x ≤ ∑ j ∈ J, blockSum w j := by
                rw [← hSumFull]
                exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun x _ _ => hw x)
              linarith
            have hP2 := hBase J K₀ hJne hK₀ne hDisjJK₀ hdirJK₀ hWJ
            exact le_trans hP2
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                (fun j _ _ => hblockP_nn j))
          · rw [Finset.not_nonempty_iff_eq_empty] at hK₀ne
            rw [hK₀ne, Finset.sum_empty]
            exact Finset.sum_nonneg fun j _ => hblockP_nn j
        have hL_p := hL_lb p hp
        linarith

/-- Uniform product specialization of `respectsCuts_substitution_iff`. -/
theorem respectsCuts_prodSubst_iff {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {B : Digraph ι} {F : Digraph β} (hB : IsTournament B) (hF : IsTournament F)
    {w p : ι × β → ℝ} (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x) :
    RespectsCuts (prodSubstTournament B F) w p ↔
      RespectsCuts B (fun i => ∑ b : β, w (i, b)) (fun i => ∑ b : β, p (i, b)) ∧
      ∀ i : ι, RespectsCuts F (fun b => w (i, b)) (fun b => p (i, b)) := by
  let e : (Σ _ : ι, β) ≃ ι × β := Equiv.sigmaEquivProd ι β
  have hEq : substTournament B (fun _ : ι => F) = (prodSubstTournament B F).comap e := by
    ext ⟨i, u⟩ ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      simp [substTournament_adj_same, Digraph.comap, prodSubstTournament, Digraph.prodLex, e,
        B.loopless i]
    · simp [substTournament_adj_ne B _ hij, Digraph.comap, prodSubstTournament, Digraph.prodLex,
        e, hij]
  have hiff := respectsCuts_comap_iff (prodSubstTournament B F) e w p
  rw [← hEq] at hiff
  rw [← hiff]
  exact respectsCuts_substitution_iff hB (fun _ => hF) (fun x => hw (e x)) (fun x => hp (e x))

/-- **Exact Minimum-Support Product Law:** for tournaments `B, F`, strictly positive `wB`,
nonnegative `wF` with positive total weight, and feasible cut distributions on both factors,
`minSupport (B[F]) (wB ⊗ wF) = minSupport B wB * minSupport F wF`. -/
theorem minSupport_product {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {B : Digraph ι} {F : Digraph β} (hB : IsTournament B) (hF : IsTournament F)
    {wB : ι → ℝ} {wF : β → ℝ}
    (hwB : ∀ i, 0 < wB i) (hwF : ∀ b, 0 ≤ wF b) (hsumF : 0 < ∑ b : β, wF b)
    (hexB : ∃ pB : Simplex ι, RespectsCuts B wB pB)
    (hexF : ∃ pF : Simplex β, RespectsCuts F wF pF) :
    minSupport (prodSubstTournament B F) (prodWeight wB wF) =
      minSupport B wB * minSupport F wF := by
  have hwP : ∀ x : ι × β, 0 ≤ prodWeight wB wF x :=
    fun x => mul_nonneg (le_of_lt (hwB x.1)) (hwF x.2)
  have hblockW : (fun i : ι => ∑ b : β, prodWeight wB wF (i, b)) =
      fun i : ι => (∑ b : β, wF b) * wB i := by
    funext i
    simp only [prodWeight, ← Finset.mul_sum, mul_comm]
  apply le_antisymm
  · obtain ⟨pB, hpB, hcardB⟩ := exists_minSupport_witness hexB
    obtain ⟨pF, hpF, hcardF⟩ := exists_minSupport_witness hexF
    let p : Simplex (ι × β) :=
      { toFun := fun x => pB x.1 * pF x.2
        nonneg := fun x => mul_nonneg (pB.nonneg x.1) (pF.nonneg x.2)
        sum_eq_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, pF.sum_eq_one, mul_one]
          exact pB.sum_eq_one }
    have hp_cuts : RespectsCuts (prodSubstTournament B F) (prodWeight wB wF) p := by
      rw [respectsCuts_prodSubst_iff hB hF hwP p.nonneg, hblockW]
      refine ⟨?_, fun i => ?_⟩
      · have hbm : (fun i : ι => ∑ b : β, p (i, b)) = (pB : ι → ℝ) := by
          funext i
          simp only [p, ← Finset.mul_sum, pF.sum_eq_one, mul_one]
        change RespectsCuts B (fun i => (∑ b : β, wF b) * wB i) (fun i => ∑ b : β, p (i, b))
        rw [hbm, respectsCuts_scale_weight hsumF]
        exact hpB
      · change RespectsCuts F (fun b => wB i * wF b) (fun b => pB i * pF b)
        rw [respectsCuts_scale_weight (hwB i)]
        exact respectsCuts_scale_measure (pB.nonneg i) hpF
    have hsupp : measureSupp p = measureSupp pB ×ˢ measureSupp pF := by
      ext ⟨i, b⟩
      simp [measureSupp, p]
    calc minSupport (prodSubstTournament B F) (prodWeight wB wF)
        ≤ (measureSupp p).card := minSupport_le_of_respectsCuts hp_cuts
      _ = (measureSupp pB).card * (measureSupp pF).card := by rw [hsupp, Finset.card_product]
      _ = minSupport B wB * minSupport F wF := by rw [hcardB, hcardF]
  · have hexProd : ∃ p : Simplex (ι × β),
        RespectsCuts (prodSubstTournament B F) (prodWeight wB wF) p := by
      obtain ⟨pB, hpB⟩ := hexB
      obtain ⟨pF, hpF⟩ := hexF
      let p : Simplex (ι × β) :=
        { toFun := fun x => pB x.1 * pF x.2
          nonneg := fun x => mul_nonneg (pB.nonneg x.1) (pF.nonneg x.2)
          sum_eq_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, pF.sum_eq_one, mul_one]
            exact pB.sum_eq_one }
      refine ⟨p, (respectsCuts_prodSubst_iff hB hF hwP p.nonneg).mpr ⟨?_, fun i => ?_⟩⟩
      · rw [hblockW]
        have hbm : (fun i : ι => ∑ b : β, p (i, b)) = (pB : ι → ℝ) := by
          funext i; simp only [p, ← Finset.mul_sum, pF.sum_eq_one, mul_one]
        change RespectsCuts B (fun i => (∑ b : β, wF b) * wB i) (fun i => ∑ b : β, p (i, b))
        rw [hbm, respectsCuts_scale_weight hsumF]
        exact hpB
      · change RespectsCuts F (fun b => wB i * wF b) (fun b => pB i * pF b)
        rw [respectsCuts_scale_weight (hwB i)]
        exact respectsCuts_scale_measure (pB.nonneg i) hpF
    obtain ⟨p, hp, hcard⟩ := exists_minSupport_witness hexProd
    rw [← hcard]
    obtain ⟨hpB_raw, hpF_raw⟩ := (respectsCuts_prodSubst_iff hB hF hwP p.nonneg).mp hp
    let P : Simplex ι :=
      { toFun := fun i => ∑ b : β, p (i, b)
        nonneg := fun i => Finset.sum_nonneg fun b _ => p.nonneg (i, b)
        sum_eq_one := by rw [← Fintype.sum_prod_type]; exact p.sum_eq_one }
    have hPB : RespectsCuts B wB P := by
      rw [hblockW, respectsCuts_scale_weight hsumF] at hpB_raw
      exact hpB_raw
    have hcard_P : minSupport B wB ≤ (measureSupp P).card := minSupport_le_of_respectsCuts hPB
    have hfib_lb : ∀ i ∈ measureSupp P,
        minSupport F wF ≤ (Finset.univ.filter fun b : β => p (i, b) ≠ 0).card := by
      intro i hi
      have hPi_pos : 0 < P i :=
        lt_of_le_of_ne (P.nonneg i) (Ne.symm (mem_measureSupp.mp hi))
      let pi : Simplex β :=
        { toFun := fun b => (P i)⁻¹ * p (i, b)
          nonneg := fun b => mul_nonneg (inv_nonneg.mpr (le_of_lt hPi_pos)) (p.nonneg (i, b))
          sum_eq_one := by
            rw [← Finset.mul_sum]
            exact inv_mul_cancel₀ (ne_of_gt hPi_pos) }
      have hpi_cuts : RespectsCuts F wF pi := by
        have h1 := hpF_raw i
        change RespectsCuts F (fun b => wB i * wF b) (fun b => p (i, b)) at h1
        rw [respectsCuts_scale_weight (hwB i)] at h1
        exact respectsCuts_scale_measure (inv_nonneg.mpr (le_of_lt hPi_pos)) h1
      have hsupp_eq : measureSupp pi = Finset.univ.filter fun b : β => p (i, b) ≠ 0 := by
        ext b
        simp [measureSupp, pi, ne_of_gt hPi_pos]
      rw [← hsupp_eq]
      exact minSupport_le_of_respectsCuts hpi_cuts
    have hcard_eq : (measureSupp p).card =
        ∑ i ∈ measureSupp P, (Finset.univ.filter fun b : β => p (i, b) ≠ 0).card := by
      let embI : ι → β ↪ ι × β := fun i => ⟨fun b => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩
      have hbi : measureSupp p =
          (measureSupp P).biUnion fun i =>
            (Finset.univ.filter fun b : β => p (i, b) ≠ 0).map (embI i) := by
        ext ⟨i, b⟩
        simp only [mem_measureSupp, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, embI]
        constructor
        · intro hne
          refine ⟨i, ?_, b, hne, rfl⟩
          intro hzero
          have hpos : 0 < p (i, b) := lt_of_le_of_ne (p.nonneg (i, b)) (Ne.symm hne)
          have hle : p (i, b) ≤ P i :=
            Finset.single_le_sum (fun b' _ => p.nonneg (i, b')) (Finset.mem_univ b)
          linarith
        · rintro ⟨i', _, b', hb', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hb'
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_map _
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    calc minSupport B wB * minSupport F wF
        ≤ (measureSupp P).card * minSupport F wF := Nat.mul_le_mul_right _ hcard_P
      _ = ∑ _i ∈ measureSupp P, minSupport F wF := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ measureSupp P, (Finset.univ.filter fun b : β => p (i, b) ≠ 0).card :=
          Finset.sum_le_sum hfib_lb
      _ = (measureSupp p).card := hcard_eq.symm

/-- Transitive tournament on `Fin n` (`a → b` iff `a < b`). -/
def transTournament (n : ℕ) : Digraph (Fin n) where
  adj a b := a < b
  loopless a h := lt_irrefl a h

lemma isTournament_transTournament (n : ℕ) : IsTournament (transTournament n) := by
  refine ⟨fun a b hab hba => lt_asymm hab hba, fun a b hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma respectsCuts_transTournament_dirac_zero {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    RespectsCuts (transTournament n) w (Simplex.dirac ⟨0, hn⟩) := by
  intro U H hUne _ _ hdir _
  have h0notH : (⟨0, hn⟩ : Fin n) ∉ H := by
    intro h0H
    obtain ⟨u, hu⟩ := hUne
    exact Nat.not_lt_zero u.1 (hdir u hu ⟨0, hn⟩ h0H)
  have hsumH : ∑ y ∈ H, Simplex.dirac (⟨0, hn⟩ : Fin n) y = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : y ≠ ⟨0, hn⟩ := fun heq => h0notH (heq ▸ hy)
    simp [Simplex.dirac_apply, hne]
  rw [hsumH]
  exact Finset.sum_nonneg fun y _ => (Simplex.dirac ⟨0, hn⟩).nonneg y

/-- **Unit-Weight Transitive-Clone Equivalence:** replacing each vertex `i` of positive integer
weight `c i` by a transitive tournament of order `c i` yields a unit-weight tournament of order
`∑ i, c i` with the exact same minimum support as `(B, c)`. -/
theorem minSupport_unitWeight_transitiveBlowup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} (hB : IsTournament B)
    (c : ι → ℕ) (hc : ∀ i, 0 < c i)
    (hexB : ∃ pB : Simplex ι, RespectsCuts B (fun i => (c i : ℝ)) pB) :
    minSupport (substTournament B (fun i => transTournament (c i))) (fun _ => 1) =
      minSupport B (fun i => (c i : ℝ)) := by
  have : ∀ i, Nonempty (Fin (c i)) := fun i => ⟨⟨0, hc i⟩⟩
  let S := substTournament B (fun i => transTournament (c i))
  have hF : ∀ i, IsTournament (transTournament (c i)) := fun i => isTournament_transTournament (c i)
  have hblockW : blockSum (α := fun i => Fin (c i)) (fun _ => (1 : ℝ)) = fun i => (c i : ℝ) := by
    funext i
    simp [blockSum]
  have hite_sum : ∀ (f : ι → ℝ) (i : ι),
      ∑ u : Fin (c i), (if u = ⟨0, hc i⟩ then f i else 0) = f i := fun f i => by
    rw [Finset.sum_ite_eq']
    simp
  apply le_antisymm
  · obtain ⟨pB, hpB, hcardB⟩ := exists_minSupport_witness hexB
    let p : Simplex (Σ i : ι, Fin (c i)) :=
      { toFun := fun x => if x.2 = ⟨0, hc x.1⟩ then pB x.1 else 0
        nonneg := fun x => by split_ifs; exact pB.nonneg x.1; exact le_rfl
        sum_eq_one := by
          rw [Fintype.sum_sigma]
          simp_rw [hite_sum pB]
          exact pB.sum_eq_one }
    have hp_cuts : RespectsCuts S (fun _ => 1) p := by
      rw [respectsCuts_substitution_iff hB hF (fun _ => zero_le_one) p.nonneg, hblockW]
      refine ⟨?_, fun i => ?_⟩
      · have hbm : blockSum (p : (Σ i, Fin (c i)) → ℝ) = (pB : ι → ℝ) := by
          funext i
          exact hite_sum pB i
        rw [hbm]
        exact hpB
      · have hfib : (fun u : Fin (c i) => p ⟨i, u⟩) =
            fun u => pB i * Simplex.dirac (⟨0, hc i⟩ : Fin (c i)) u := by
          funext u
          simp only [p, Simplex.dirac_apply]
          split_ifs <;> ring
        change RespectsCuts (transTournament (c i)) (fun _ => 1) (fun u => p ⟨i, u⟩)
        rw [hfib]
        exact respectsCuts_scale_measure (pB.nonneg i) (respectsCuts_transTournament_dirac_zero (hc i) _)
    have hsupp_card : (measureSupp p).card = (measureSupp pB).card := by
      refine Finset.card_nbij (fun x => x.1) ?_ ?_ ?_
      · rintro ⟨i, u⟩ hx
        simp only [Finset.mem_coe, mem_measureSupp, p] at hx ⊢
        split_ifs at hx with hu
        · exact hx
        · exact (hx rfl).elim
      · rintro ⟨i₁, u₁⟩ h₁ ⟨i₂, u₂⟩ h₂ heq
        dsimp only at heq
        subst heq
        have hu1 : u₁ = ⟨0, hc i₁⟩ := by
          by_contra hne
          simp [measureSupp, p, hne] at h₁
        have hu2 : u₂ = ⟨0, hc i₁⟩ := by
          by_contra hne
          simp [measureSupp, p, hne] at h₂
        rw [hu1, hu2]
      · intro i hi
        refine ⟨⟨i, ⟨0, hc i⟩⟩, ?_, rfl⟩
        simpa [measureSupp, p] using hi
    calc minSupport S (fun _ => 1)
        ≤ (measureSupp p).card := minSupport_le_of_respectsCuts hp_cuts
      _ = minSupport B (fun i => (c i : ℝ)) := by rw [hsupp_card, hcardB]
  · have hexS : ∃ p : Simplex (Σ i : ι, Fin (c i)), RespectsCuts S (fun _ => 1) p := by
      obtain ⟨pB, hpB⟩ := hexB
      let p : Simplex (Σ i : ι, Fin (c i)) :=
        { toFun := fun x => if x.2 = ⟨0, hc x.1⟩ then pB x.1 else 0
          nonneg := fun x => by split_ifs; exact pB.nonneg x.1; exact le_rfl
          sum_eq_one := by
            rw [Fintype.sum_sigma]
            simp_rw [hite_sum pB]
            exact pB.sum_eq_one }
      refine ⟨p, (respectsCuts_substitution_iff hB hF (fun _ => zero_le_one) p.nonneg).mpr ⟨?_, fun i => ?_⟩⟩
      · rw [hblockW]
        have hbm : blockSum (p : (Σ i, Fin (c i)) → ℝ) = (pB : ι → ℝ) := by
          funext i; exact hite_sum pB i
        rw [hbm]
        exact hpB
      · have hfib : (fun u : Fin (c i) => p ⟨i, u⟩) =
            fun u => pB i * Simplex.dirac (⟨0, hc i⟩ : Fin (c i)) u := by
          funext u; simp only [p, Simplex.dirac_apply]; split_ifs <;> ring
        change RespectsCuts (transTournament (c i)) (fun _ => 1) (fun u => p ⟨i, u⟩)
        rw [hfib]
        exact respectsCuts_scale_measure (pB.nonneg i) (respectsCuts_transTournament_dirac_zero (hc i) _)
    obtain ⟨p, hp, hcard⟩ := exists_minSupport_witness hexS
    rw [← hcard]
    obtain ⟨hpB_raw, _⟩ := (respectsCuts_substitution_iff hB hF (fun _ => zero_le_one) p.nonneg).mp hp
    rw [hblockW] at hpB_raw
    let P : Simplex ι :=
      { toFun := blockSum (p : (Σ i, Fin (c i)) → ℝ)
        nonneg := fun i => Finset.sum_nonneg fun u _ => p.nonneg ⟨i, u⟩
        sum_eq_one := by
          unfold blockSum
          rw [← Fintype.sum_sigma]
          exact p.sum_eq_one }
    have hcardP : minSupport B (fun i => (c i : ℝ)) ≤ (measureSupp P).card :=
      minSupport_le_of_respectsCuts hpB_raw
    have himg : measureSupp P ⊆ (measureSupp p).image Sigma.fst := by
      intro i hi
      have hne : P i ≠ 0 := mem_measureSupp.mp hi
      change ∑ u : Fin (c i), p ⟨i, u⟩ ≠ 0 at hne
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact Finset.mem_image.mpr ⟨⟨i, u⟩, mem_measureSupp.mpr hu, rfl⟩
    exact le_trans hcardP (le_trans (Finset.card_le_card himg) Finset.card_image_le)

/-! ### Certified 6-Vertex Obstruction (`minSupport = 3`) & Exponential `3^k` Growth -/

/-- Adjacency predicate for the explicit 6-vertex tournament with out-rows `45, 03, 01, 025, 123, 124`. -/
def obs6Adj (i j : Fin 6) : Bool :=
  match i.1, j.1 with
  | 0, 4 | 0, 5 => true
  | 1, 0 | 1, 3 => true
  | 2, 0 | 2, 1 => true
  | 3, 0 | 3, 2 | 3, 5 => true
  | 4, 1 | 4, 2 | 4, 3 => true
  | 5, 1 | 5, 2 | 5, 4 => true
  | _, _ => false

/-- Explicit 6-vertex weighted obstruction tournament (out-rows `45, 03, 01, 025, 123, 124`). -/
def obstruction6 : Digraph (Fin 6) where
  adj i j := obs6Adj i j = true
  loopless := by decide

instance : DecidableRel obstruction6.adj := fun i j =>
  inferInstanceAs (Decidable (obs6Adj i j = true))

lemma isTournament_obstruction6 : IsTournament obstruction6 := by
  refine ⟨by unfold IsOriented; decide, by decide⟩

/-- Positive integer vertex weights `(14, 9, 4, 3, 11, 4)` (sum `45`) for `obstruction6`. -/
def obstruction6WeightNat : Fin 6 → ℕ
  | 0 => 14
  | 1 => 9
  | 2 => 4
  | 3 => 3
  | 4 => 11
  | 5 => 4

/-- Real-valued vertex weights `(14, 9, 4, 3, 11, 4)` for `obstruction6`. -/
def obstruction6Weight (i : Fin 6) : ℝ :=
  (obstruction6WeightNat i : ℝ)

lemma obstruction6Weight_pos (i : Fin 6) : 0 < obstruction6Weight i := by
  fin_cases i <;> norm_num [obstruction6Weight, obstruction6WeightNat]

lemma obstruction6WeightNat_pos (i : Fin 6) : 0 < obstruction6WeightNat i := by
  fin_cases i <;> decide

lemma sum_obstruction6WeightNat : ∑ i : Fin 6, obstruction6WeightNat i = 45 := by
  decide

/-- Uniform probability on `{0, 2, 5}` witnessing `minSupport ≤ 3` on `obstruction6`. -/
noncomputable def obstruction6Prob : Simplex (Fin 6) where
  toFun
    | 0 => (1 : ℝ) / 3
    | 2 => (1 : ℝ) / 3
    | 5 => (1 : ℝ) / 3
    | _ => 0
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_six]
    norm_num

lemma card_measureSupp_obstruction6Prob : (measureSupp obstruction6Prob).card = 3 := by
  have h : measureSupp obstruction6Prob = ({0, 2, 5} : Finset (Fin 6)) := by
    ext i
    fin_cases i <;> simp [measureSupp, obstruction6Prob]
  rw [h]
  decide

/-- Pure algebraic certification that `obstruction6Prob` (uniform on `{0, 2, 5}`) satisfies
`RespectsCuts` for `obstruction6Weight` across all directed rectangles. -/
theorem respectsCuts_obstruction6 :
    RespectsCuts obstruction6 obstruction6Weight obstruction6Prob := by
  intro U H hUne _ _ hdir hW
  have hsub_eq_sing : ∀ {S : Finset (Fin 6)} {a : Fin 6}, S.Nonempty → S ⊆ {a} → S = {a} :=
    fun hne hsub => Finset.Subset.antisymm hsub
      (let ⟨u, hu⟩ := hne; Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hu) ▸ hu))
  have hU_sub_of_0 : (0 : Fin 6) ∈ H → U ⊆ ({1, 2, 3} : Finset (Fin 6)) := by
    have hdec : ∀ u : Fin 6, obstruction6.adj u 0 → u ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
    exact fun h0 u hu => hdec u (hdir u hu 0 h0)
  have hU_sub_of_2 : (2 : Fin 6) ∈ H → U ⊆ ({3, 4, 5} : Finset (Fin 6)) := by
    have hdec : ∀ u : Fin 6, obstruction6.adj u 2 → u ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide
    exact fun h2 u hu => hdec u (hdir u hu 2 h2)
  have hU_sub_of_5 : (5 : Fin 6) ∈ H → U ⊆ ({0, 3} : Finset (Fin 6)) := by
    have hdec : ∀ u : Fin 6, obstruction6.adj u 5 → u ∈ ({0, 3} : Finset (Fin 6)) := by decide
    exact fun h5 u hu => hdec u (hdir u hu 5 h5)
  have hU_ne_3_of_0 : (0 : Fin 6) ∈ H → U ≠ ({3} : Finset (Fin 6)) := by
    intro h0 hU3
    have h4L : (4 : Fin 6) ∈ returnLink obstruction6 U H := by
      rw [hU3]
      exact mem_returnLink.mpr ⟨⟨0, h0, by decide⟩, ⟨3, Finset.mem_singleton_self 3, by decide⟩⟩
    have hle : obstruction6Weight 4 ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Weight y :=
      Finset.single_le_sum (fun y _ => le_of_lt (obstruction6Weight_pos y)) h4L
    rw [hU3] at hle
    rw [hU3, Finset.sum_singleton] at hW
    norm_num [obstruction6Weight, obstruction6WeightNat] at hle hW
    linarith
  have hU_ne_3_of_2 : (2 : Fin 6) ∈ H → U ≠ ({3} : Finset (Fin 6)) := by
    intro h2 hU3
    have h1L : (1 : Fin 6) ∈ returnLink obstruction6 U H := by
      rw [hU3]
      exact mem_returnLink.mpr ⟨⟨2, h2, by decide⟩, ⟨3, Finset.mem_singleton_self 3, by decide⟩⟩
    have hle : obstruction6Weight 1 ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Weight y :=
      Finset.single_le_sum (fun y _ => le_of_lt (obstruction6Weight_pos y)) h1L
    rw [hU3] at hle
    rw [hU3, Finset.sum_singleton] at hW
    norm_num [obstruction6Weight, obstruction6WeightNat] at hle hW
    linarith
  have hU_ne_3_of_5 : (5 : Fin 6) ∈ H → U ≠ ({3} : Finset (Fin 6)) := by
    intro h5 hU3
    have h1L : (1 : Fin 6) ∈ returnLink obstruction6 U H := by
      rw [hU3]
      exact mem_returnLink.mpr ⟨⟨5, h5, by decide⟩, ⟨3, Finset.mem_singleton_self 3, by decide⟩⟩
    have hle : obstruction6Weight 1 ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Weight y :=
      Finset.single_le_sum (fun y _ => le_of_lt (obstruction6Weight_pos y)) h1L
    rw [hU3] at hle
    rw [hU3, Finset.sum_singleton] at hW
    norm_num [obstruction6Weight, obstruction6WeightNat] at hle hW
    linarith
  have hNot02 : ¬ ((0 : Fin 6) ∈ H ∧ (2 : Fin 6) ∈ H) := by
    rintro ⟨h0, h2⟩
    refine hU_ne_3_of_0 h0 (hsub_eq_sing hUne fun u hu => ?_)
    have h1 := hU_sub_of_0 h0 hu
    have h2' := hU_sub_of_2 h2 hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2' ⊢
    rcases h1 with rfl | rfl | rfl
    · exfalso; revert h2'; decide
    · exfalso; revert h2'; decide
    · rfl
  have hNot05 : ¬ ((0 : Fin 6) ∈ H ∧ (5 : Fin 6) ∈ H) := by
    rintro ⟨h0, h5⟩
    refine hU_ne_3_of_0 h0 (hsub_eq_sing hUne fun u hu => ?_)
    have h1 := hU_sub_of_0 h0 hu
    have h2' := hU_sub_of_5 h5 hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2' ⊢
    rcases h1 with rfl | rfl | rfl
    · exfalso; revert h2'; decide
    · exfalso; revert h2'; decide
    · rfl
  have hNot25 : ¬ ((2 : Fin 6) ∈ H ∧ (5 : Fin 6) ∈ H) := by
    rintro ⟨h2, h5⟩
    refine hU_ne_3_of_2 h2 (hsub_eq_sing hUne fun u hu => ?_)
    have h1 := hU_sub_of_2 h2 hu
    have h2' := hU_sub_of_5 h5 hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2' ⊢
    rcases h1 with rfl | rfl | rfl
    · rfl
    · exfalso; revert h2'; decide
    · exfalso; revert h2'; decide
  have hSumH_eq : ∑ y ∈ H, obstruction6Prob y =
      (if (0 : Fin 6) ∈ H then (1 : ℝ) / 3 else 0) +
      (if (2 : Fin 6) ∈ H then (1 : ℝ) / 3 else 0) +
      (if (5 : Fin 6) ∈ H then (1 : ℝ) / 3 else 0) := by
    have : ∑ y ∈ H, obstruction6Prob y =
        ∑ y : Fin 6, if y ∈ H then obstruction6Prob y else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext y; simp
    rw [this, Fin.sum_univ_six]
    simp only [obstruction6Prob, ite_self, add_zero]
  rw [hSumH_eq]
  by_cases h0 : (0 : Fin 6) ∈ H
  · have h2 : (2 : Fin 6) ∉ H := fun h2 => hNot02 ⟨h0, h2⟩
    have h5 : (5 : Fin 6) ∉ H := fun h5 => hNot05 ⟨h0, h5⟩
    simp only [h0, h2, h5, ↓reduceIte, add_zero]
    have h5L : (5 : Fin 6) ∈ returnLink obstruction6 U H := by
      have h12 : (1 : Fin 6) ∈ U ∨ (2 : Fin 6) ∈ U := by
        by_contra hno
        push Not at hno
        refine hU_ne_3_of_0 h0 (hsub_eq_sing hUne fun u hu => ?_)
        have hsub := hU_sub_of_0 h0 hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
        rcases hsub with rfl | rfl | rfl
        · exact (hno.1 hu).elim
        · exact (hno.2 hu).elim
        · rfl
      rcases h12 with h1U | h2U
      · exact mem_returnLink.mpr ⟨⟨0, h0, by decide⟩, ⟨1, h1U, by decide⟩⟩
      · exact mem_returnLink.mpr ⟨⟨0, h0, by decide⟩, ⟨2, h2U, by decide⟩⟩
    calc (1 : ℝ) / 3 = obstruction6Prob 5 := rfl
      _ ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Prob y :=
          Finset.single_le_sum (fun y _ => obstruction6Prob.nonneg y) h5L
  · by_cases h2 : (2 : Fin 6) ∈ H
    · have h5 : (5 : Fin 6) ∉ H := fun h5 => hNot25 ⟨h2, h5⟩
      simp only [h0, h2, h5, ↓reduceIte, zero_add, add_zero]
      have h0L : (0 : Fin 6) ∈ returnLink obstruction6 U H := by
        have h45 : (4 : Fin 6) ∈ U ∨ (5 : Fin 6) ∈ U := by
          by_contra hno
          push Not at hno
          refine hU_ne_3_of_2 h2 (hsub_eq_sing hUne fun u hu => ?_)
          have hsub := hU_sub_of_2 h2 hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
          rcases hsub with rfl | rfl | rfl
          · rfl
          · exact (hno.1 hu).elim
          · exact (hno.2 hu).elim
        rcases h45 with h4U | h5U
        · exact mem_returnLink.mpr ⟨⟨2, h2, by decide⟩, ⟨4, h4U, by decide⟩⟩
        · exact mem_returnLink.mpr ⟨⟨2, h2, by decide⟩, ⟨5, h5U, by decide⟩⟩
      calc (1 : ℝ) / 3 = obstruction6Prob 0 := rfl
        _ ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Prob y :=
            Finset.single_le_sum (fun y _ => obstruction6Prob.nonneg y) h0L
    · by_cases h5 : (5 : Fin 6) ∈ H
      · simp only [h0, h2, h5, ↓reduceIte, zero_add]
        have h2L : (2 : Fin 6) ∈ returnLink obstruction6 U H := by
          have h0U : (0 : Fin 6) ∈ U := by
            by_contra hno
            refine hU_ne_3_of_5 h5 (hsub_eq_sing hUne fun u hu => ?_)
            have hsub := hU_sub_of_5 h5 hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
            rcases hsub with rfl | rfl
            · exact (hno hu).elim
            · rfl
          exact mem_returnLink.mpr ⟨⟨5, h5, by decide⟩, ⟨0, h0U, by decide⟩⟩
        calc (1 : ℝ) / 3 = obstruction6Prob 2 := rfl
          _ ≤ ∑ y ∈ returnLink obstruction6 U H, obstruction6Prob y :=
              Finset.single_le_sum (fun y _ => obstruction6Prob.nonneg y) h2L
      · simp only [h0, h2, h5, ↓reduceIte, add_zero]
        exact Finset.sum_nonneg fun y _ => obstruction6Prob.nonneg y

/-- Pure algebraic lower bound: EVERY feasible cut probability on `(obstruction6, obstruction6Weight)`
has support size at least `3` (certified by six explicit strict-gap rectangles). -/
theorem three_le_supp_obstruction6 {p : Simplex (Fin 6)}
    (hp : RespectsCuts obstruction6 obstruction6Weight p) :
    3 ≤ (measureSupp p).card := by
  have hL0 : returnLink obstruction6 ({1, 2, 3} : Finset (Fin 6)) {0} = {4, 5} := by
    ext v; simp only [mem_returnLink, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  have hL1 : returnLink obstruction6 ({2} : Finset (Fin 6)) {1} = {3} := by
    ext v; simp only [mem_returnLink, Finset.mem_singleton, exists_eq_left]; revert v; decide
  have hL2 : returnLink obstruction6 ({4, 5} : Finset (Fin 6)) {2} = {0} := by
    ext v; simp only [mem_returnLink, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  have hL3 : returnLink obstruction6 ({1} : Finset (Fin 6)) {3} = {2, 5} := by
    ext v; simp only [mem_returnLink, Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
    revert v; decide
  have hL4 : returnLink obstruction6 ({5} : Finset (Fin 6)) {4} = {3} := by
    ext v; simp only [mem_returnLink, Finset.mem_singleton, exists_eq_left]; revert v; decide
  have hL5 : returnLink obstruction6 ({0} : Finset (Fin 6)) {5} = {1, 2} := by
    ext v; simp only [mem_returnLink, Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
    revert v; decide
  have hC0 : p 0 ≤ p 4 + p 5 := by
    have h := hp {1, 2, 3} {0} ⟨1, by simp⟩ (Finset.singleton_nonempty _)
      (by rw [Finset.disjoint_left]; decide)
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL0]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL0] at h
    simpa using h
  have hC1 : p 1 ≤ p 3 := by
    have h := hp {2} {1} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (Finset.disjoint_singleton.mpr (by decide))
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL1]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL1] at h
    simpa using h
  have hC2 : p 2 ≤ p 0 := by
    have h := hp {4, 5} {2} ⟨4, by simp⟩ (Finset.singleton_nonempty _)
      (by rw [Finset.disjoint_left]; decide)
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL2]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL2] at h
    simpa using h
  have hC3 : p 3 ≤ p 2 + p 5 := by
    have h := hp {1} {3} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (Finset.disjoint_singleton.mpr (by decide))
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL3]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL3] at h
    simpa using h
  have hC4 : p 4 ≤ p 3 := by
    have h := hp {5} {4} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (Finset.disjoint_singleton.mpr (by decide))
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL4]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL4] at h
    simpa using h
  have hC5 : p 5 ≤ p 1 + p 2 := by
    have h := hp {0} {5} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (Finset.disjoint_singleton.mpr (by decide))
      (by intro u hu h hh; revert u hu h hh; decide)
      (by rw [hL5]; norm_num [obstruction6Weight, obstruction6WeightNat])
    rw [hL5] at h
    simpa using h
  have hsum : p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = 1 := by
    have hs := p.sum_eq_one
    rw [Fin.sum_univ_six] at hs
    linarith
  have hnn0 := p.nonneg 0; have hnn1 := p.nonneg 1; have hnn2 := p.nonneg 2
  have hnn3 := p.nonneg 3; have hnn4 := p.nonneg 4; have hnn5 := p.nonneg 5
  have htriple : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      p a ≠ 0 → p b ≠ 0 → p c ≠ 0 → 3 ≤ (measureSupp p).card := by
    intro a b c hab hac hbc ha hb hc
    have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ measureSupp p := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_measureSupp.mpr ha
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact mem_measureSupp.mpr hb
        · rw [Finset.mem_singleton.mp hx'']; exact mem_measureSupp.mpr hc
    have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    exact hcard3 ▸ Finset.card_le_card hsub
  by_cases hp0 : p 0 = 0
  · have hp2 : p 2 = 0 := le_antisymm (by linarith) hnn2
    have hp1_ne : p 1 ≠ 0 := by intro h1; linarith
    have hp3_ne : p 3 ≠ 0 := by intro h3; linarith
    have hp5_ne : p 5 ≠ 0 := by intro h5; linarith
    exact htriple 1 3 5 (by decide) (by decide) (by decide) hp1_ne hp3_ne hp5_ne
  · by_cases hp4 : p 4 = 0
    · have hp5_ne : p 5 ≠ 0 := by intro h5; linarith
      by_cases hp1 : p 1 = 0
      · have hp2_ne : p 2 ≠ 0 := by intro h2; linarith
        exact htriple 0 2 5 (by decide) (by decide) (by decide) hp0 hp2_ne hp5_ne
      · exact htriple 0 1 5 (by decide) (by decide) (by decide) hp0 hp1 hp5_ne
    · have hp3_ne : p 3 ≠ 0 := fun h3 => hp4 (le_antisymm (h3 ▸ hC4) hnn4)
      exact htriple 0 3 4 (by decide) (by decide) (by decide) hp0 hp3_ne hp4

/-- Exact minimum support of `(obstruction6, obstruction6Weight)` is `3`. -/
theorem minSupport_obstruction6 :
    minSupport obstruction6 obstruction6Weight = 3 := by
  apply le_antisymm
  · rw [← card_measureSupp_obstruction6Prob]
    exact minSupport_le_of_respectsCuts respectsCuts_obstruction6
  · obtain ⟨p, hp, hcard⟩ := exists_minSupport_witness ⟨obstruction6Prob, respectsCuts_obstruction6⟩
    rw [← hcard]
    exact three_le_supp_obstruction6 hp

/-- Iterated product vertex type `Y^k` (`Y^0 = PUnit`, `Y^{k+1} = Y × Y^k`). -/
def iterVert.{u} (Y : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => Y × iterVert Y k

instance iterVertFintype.{u} (Y : Type u) [Fintype Y] : ∀ k, Fintype (iterVert Y k)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | k + 1 => @instFintypeProd Y (iterVert Y k) _ (iterVertFintype Y k)

instance iterVertDecidableEq.{u} (Y : Type u) [DecidableEq Y] : ∀ k, DecidableEq (iterVert Y k)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | k + 1 => @instDecidableEqProd Y (iterVert Y k) _ (iterVertDecidableEq Y k)

instance iterVertNonempty.{u} (Y : Type u) [Nonempty Y] : ∀ k, Nonempty (iterVert Y k)
  | 0 => ⟨PUnit.unit⟩
  | k + 1 => @instNonemptyProd Y (iterVert Y k) _ (iterVertNonempty Y k)

/-- Iterated uniform lexicographic power `T^{⊗ k}` on `iterVert Y k`. -/
def iterTournament.{u} {Y : Type u} (T : Digraph Y) : (k : ℕ) → Digraph (iterVert Y k)
  | 0 => Digraph.empty PUnit.{u + 1}
  | k + 1 => prodSubstTournament T (iterTournament T k)

/-- Iterated product weight `w^{⊗ k}` on `iterVert Y k`. -/
def iterWeight.{u} {Y : Type u} (w : Y → ℝ) : (k : ℕ) → iterVert Y k → ℝ
  | 0 => fun _ => 1
  | k + 1 => prodWeight w (iterWeight w k)

lemma card_iterVert.{u} (Y : Type u) [Fintype Y] : ∀ k : ℕ,
    Fintype.card (iterVert Y k) = (Fintype.card Y) ^ k
  | 0 => by change Fintype.card PUnit.{u + 1} = 1; exact Fintype.card_punit
  | k + 1 => by
      change Fintype.card (Y × iterVert Y k) = (Fintype.card Y) ^ (k + 1)
      rw [Fintype.card_prod, card_iterVert Y k, pow_succ']

lemma isTournament_iterTournament.{u} {Y : Type u} {T : Digraph Y} (hT : IsTournament T) :
    ∀ k : ℕ, IsTournament (iterTournament T k)
  | 0 => ⟨fun _ _ h => h.elim, fun a b hne => by cases a; cases b; exact (hne rfl).elim⟩
  | k + 1 => isTournament_prodSubstTournament hT (isTournament_iterTournament hT k)

lemma iterWeight_pos.{u} {Y : Type u} {w : Y → ℝ} (hw : ∀ y, 0 < w y) :
    ∀ (k : ℕ) (x : iterVert Y k), 0 < iterWeight w k x
  | 0, _ => zero_lt_one
  | k + 1, x => mul_pos (hw x.1) (iterWeight_pos hw k x.2)

lemma iterWeight_ones.{u} {Y : Type u} :
    ∀ (k : ℕ) (x : iterVert Y k), iterWeight (fun _ : Y => (1 : ℝ)) k x = 1
  | 0, _ => rfl
  | k + 1, x => by simp [iterWeight, prodWeight, iterWeight_ones k x.2]

/-- General `m^k` minimum-support power law under iterated lexicographic substitution. -/
theorem iter_minSupport_eq_pow.{u} {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {T : Digraph Y} (hT : IsTournament T) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (hex : ∃ p : Simplex Y, RespectsCuts T w p) :
    ∀ k : ℕ,
      (∃ p : Simplex (iterVert Y k), RespectsCuts (iterTournament T k) (iterWeight w k) p) ∧
      minSupport (iterTournament T k) (iterWeight w k) = (minSupport T w) ^ k
  | 0 => by
      have hp0 : RespectsCuts (iterTournament T 0) (iterWeight w 0) Simplex.uniform := by
        intro U H hUne hHne hDisj _ _
        obtain ⟨u, hu⟩ := hUne
        obtain ⟨h, hh⟩ := hHne
        cases u; cases h
        exact (Finset.disjoint_left.mp hDisj hu hh).elim
      refine ⟨⟨Simplex.uniform, hp0⟩, ?_⟩
      apply le_antisymm
      · have hcard : (measureSupp (Simplex.uniform (α := iterVert Y 0))).card = 1 := by
          have h : measureSupp (Simplex.uniform (α := iterVert Y 0)) = Finset.univ := by
            ext x; simp [measureSupp]
          rw [h, Finset.card_univ]
          exact Fintype.card_punit
        calc minSupport (iterTournament T 0) (iterWeight w 0)
            ≤ (measureSupp (Simplex.uniform (α := iterVert Y 0))).card :=
              minSupport_le_of_respectsCuts hp0
          _ = 1 := hcard
          _ = (minSupport T w) ^ 0 := (pow_zero _).symm
      · obtain ⟨p, _, hcard⟩ := exists_minSupport_witness ⟨Simplex.uniform, hp0⟩
        rw [pow_zero, ← hcard]
        have hpos : (measureSupp p).Nonempty := by
          by_contra hE
          rw [Finset.not_nonempty_iff_eq_empty] at hE
          have hzero : ∀ x : iterVert Y 0, p x = 0 := fun x => by
            by_contra hne
            exact Finset.notMem_empty x (hE ▸ mem_measureSupp.mpr hne)
          have hs := p.sum_eq_one
          simp [hzero] at hs
        exact Finset.one_le_card.mpr hpos
  | k + 1 => by
      obtain ⟨hexk, hmink⟩ := iter_minSupport_eq_pow hT hw hex k
      have hsumk : 0 < ∑ x : iterVert Y k, iterWeight w k x :=
        Finset.sum_pos (fun x _ => iterWeight_pos hw k x) Finset.univ_nonempty
      have hex_succ : ∃ p : Simplex (iterVert Y (k + 1)),
          RespectsCuts (iterTournament T (k + 1)) (iterWeight w (k + 1)) p := by
        obtain ⟨pB, hpB⟩ := hex
        obtain ⟨pF, hpF⟩ := hexk
        let p : Simplex (Y × iterVert Y k) :=
          { toFun := fun x => pB x.1 * pF x.2
            nonneg := fun x => mul_nonneg (pB.nonneg x.1) (pF.nonneg x.2)
            sum_eq_one := by
              rw [Fintype.sum_prod_type]
              simp_rw [← Finset.mul_sum, pF.sum_eq_one, mul_one]
              exact pB.sum_eq_one }
        refine ⟨p, (respectsCuts_prodSubst_iff hT (isTournament_iterTournament hT k)
          (fun x => le_of_lt (iterWeight_pos hw (k + 1) x)) p.nonneg).mpr ⟨?_, fun i => ?_⟩⟩
        · have hbw : (fun i : Y => ∑ b : iterVert Y k, prodWeight w (iterWeight w k) (i, b)) =
              fun i => (∑ b : iterVert Y k, iterWeight w k b) * w i := by
            funext i
            simp only [prodWeight]
            rw [← Finset.mul_sum, mul_comm]
          have hbm : (fun i : Y => ∑ b : iterVert Y k, p (i, b)) = (pB : Y → ℝ) := by
            funext i; simp only [p, ← Finset.mul_sum, pF.sum_eq_one, mul_one]
          change RespectsCuts T (fun i => ∑ b, prodWeight w (iterWeight w k) (i, b))
            (fun i => ∑ b, p (i, b))
          rw [hbw, hbm, respectsCuts_scale_weight hsumk]
          exact hpB
        · change RespectsCuts (iterTournament T k) (fun b => w i * iterWeight w k b)
            (fun b => pB i * pF b)
          rw [respectsCuts_scale_weight (hw i)]
          exact respectsCuts_scale_measure (pB.nonneg i) hpF
      refine ⟨hex_succ, ?_⟩
      have hprod := minSupport_product hT (isTournament_iterTournament hT k) hw
        (fun x => le_of_lt (iterWeight_pos hw k x)) hsumk hex hexk
      exact hprod.trans (by rw [hmink, pow_succ'])

/-- **Exponential `3^k` Minimum-Support Growth Theorem at Order `6^k` (Weighted):**
for every `k : ℕ`, `iterTournament obstruction6 k` has exact order `6^k` and exact minimum
cut-feasible support `3^k`. -/
theorem iter_obstruction6_minSupport (k : ℕ) :
    Fintype.card (iterVert (Fin 6) k) = 6 ^ k ∧
    IsTournament (iterTournament obstruction6 k) ∧
    minSupport (iterTournament obstruction6 k) (iterWeight obstruction6Weight k) = 3 ^ k := by
  refine ⟨?_, isTournament_iterTournament isTournament_obstruction6 k, ?_⟩
  · rw [card_iterVert, Fintype.card_fin]
  · have h := (iter_minSupport_eq_pow isTournament_obstruction6 obstruction6Weight_pos
      ⟨obstruction6Prob, respectsCuts_obstruction6⟩ k).2
    rw [h, minSupport_obstruction6]

/-- Vertex type of the 45-vertex unit-weight transitive-clone blowup of `obstruction6`. -/
abbrev UnitObs45Vert : Type := Σ i : Fin 6, Fin (obstruction6WeightNat i)

/-- Explicit 45-vertex unit-weight tournament with exact minimum cut-feasible support `3`. -/
def unitObstruction45 : Digraph UnitObs45Vert :=
  substTournament obstruction6 (fun i => transTournament (obstruction6WeightNat i))

lemma card_unitObs45Vert : Fintype.card UnitObs45Vert = 45 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_obstruction6WeightNat

lemma isTournament_unitObstruction45 : IsTournament unitObstruction45 :=
  isTournament_substTournament isTournament_obstruction6
    (fun i => isTournament_transTournament (obstruction6WeightNat i))

theorem minSupport_unitObstruction45 :
    minSupport unitObstruction45 (fun _ => 1) = 3 := by
  have h := minSupport_unitWeight_transitiveBlowup isTournament_obstruction6
    obstruction6WeightNat obstruction6WeightNat_pos ⟨obstruction6Prob, respectsCuts_obstruction6⟩
  exact h.trans minSupport_obstruction6

/-- **Exponential `3^k` Minimum-Support Growth Theorem at Order `45^k` (Unit Weights):**
for every `k : ℕ`, `iterTournament unitObstruction45 k` has exact order `45^k` and exact minimum
cut-feasible support `3^k` under uniform unit vertex weights `w ≡ 1`. -/
theorem iter_unitObstruction45_minSupport (k : ℕ) :
    Fintype.card (iterVert UnitObs45Vert k) = 45 ^ k ∧
    IsTournament (iterTournament unitObstruction45 k) ∧
    minSupport (iterTournament unitObstruction45 k) (fun _ => 1) = 3 ^ k := by
  have : Nonempty UnitObs45Vert := ⟨⟨0, ⟨0, obstruction6WeightNat_pos 0⟩⟩⟩
  have hex45 : ∃ p : Simplex UnitObs45Vert, RespectsCuts unitObstruction45 (fun _ => 1) p := by
    have h45 := minSupport_unitObstruction45
    have hne : {m : ℕ | ∃ p : Simplex UnitObs45Vert,
        RespectsCuts unitObstruction45 (fun _ => 1) p ∧ (measureSupp p).card = m}.Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      unfold minSupport at h45
      rw [hE, Nat.sInf_empty] at h45
      omega
    obtain ⟨_, p, hp, _⟩ := hne
    exact ⟨p, hp⟩
  refine ⟨?_, isTournament_iterTournament isTournament_unitObstruction45 k, ?_⟩
  · rw [card_iterVert, card_unitObs45Vert]
  · have h := (iter_minSupport_eq_pow isTournament_unitObstruction45 (fun _ => zero_lt_one) hex45 k).2
    have hw_eq : iterWeight (fun _ : UnitObs45Vert => (1 : ℝ)) k = fun _ => 1 :=
      funext (iterWeight_ones k)
    rw [hw_eq, minSupport_unitObstruction45] at h
    exact h

end SubstitutionAndSupport

/-! ## Section 3: Unconditional Equilibrium Boundary Duality, Top-SCC Reduction, Small Cores & Perturbation -/

section EquilibriumAndSplit

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Zero-sum skew-symmetric equilibrium probability distribution on a tournament `T`:
`p(N^+(v)) ≤ p(N^-(v))` for every vertex `v`. -/
def IsEquilibriumProb (T : Digraph Y) (p : Simplex Y) : Prop :=
  ∀ v : Y, (∑ u ∈ T.outN {v}, p u) ≤ (∑ u ∈ T.inN {v}, p u)

omit [DecidableEq Y] in
/-- **Unconditional Existence of Equilibrium Strategy** on every finite nonempty oriented graph
(in particular every finite nonempty tournament) via `DATG.Core.DPCG.exists_saddle_point`. -/
theorem exists_equilibriumProb [Nonempty Y] {T : Digraph Y} (_hT : IsOriented T) :
    ∃ p : Simplex Y, IsEquilibriumProb T p := by
  let M : Y → Y → ℝ := fun v u =>
    (if T.adj u v then (1 : ℝ) else 0) - (if T.adj v u then (1 : ℝ) else 0)
  have hskew : ∀ v u, M u v = - M v u := by
    intro v u
    simp only [M]
    ring
  have hmatVec : ∀ (x : Y → ℝ) (v : Y),
      matVec M x v = (∑ u ∈ T.inN {v}, x u) - (∑ u ∈ T.outN {v}, x u) := by
    intro x v
    simp only [matVec, M, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1 <;> rw [← Finset.sum_filter] <;> congr 1 <;> ext u <;> simp [Digraph.mem_inN, Digraph.mem_outN]
  have hmatT : ∀ (y : Y → ℝ) (v : Y), matTVec M y v = - matVec M y v := by
    intro y v
    dsimp only [matTVec, matVec]
    have hterm : ∀ u : Y, M u v * y u = -(M v u * y u) := fun u => by rw [hskew v u, neg_mul]
    simp_rw [hterm, Finset.sum_neg_distrib]
  have hcolMax : ∀ y : Y → ℝ, colMax M y = - rowMin M y := by
    intro y
    apply le_antisymm
    · rw [colMax_le_iff]
      intro a
      rw [hmatT]
      exact neg_le_neg (rowMin_le M y a)
    · rw [neg_le]
      rw [le_rowMin_iff]
      intro a
      have h := le_colMax M y a
      rw [hmatT] at h
      linarith
  obtain ⟨x, y, hxy⟩ := exists_saddle_point M
  have hx_ge : 0 ≤ rowMin M x := by
    have hy_le : rowMin M y ≤ colMax M y := rowMin_le_colMax M y y
    rw [hcolMax] at hy_le hxy
    linarith
  refine ⟨x, fun v => ?_⟩
  have hv : 0 ≤ matVec M x v := le_trans hx_ge (rowMin_le M x v)
  rw [hmatVec] at hv
  linarith

omit [DecidableEq Y] in
/-- Complementary slackness on support: every `v` with `p v > 0` satisfies `p(N^+(v)) = p(N^-(v))`. -/
theorem equilibriumProb_eq_on_supp {T : Digraph Y} {p : Simplex Y}
    (hp : IsEquilibriumProb T p) {v : Y} (hv : 0 < p v) :
    (∑ u ∈ T.outN {v}, p u) = (∑ u ∈ T.inN {v}, p u) := by
  have hzero : ∑ a : Y, p a * ((∑ u ∈ T.inN {a}, p u) - (∑ u ∈ T.outN {a}, p u)) = 0 := by
    have h1 : ∑ a : Y, p a * (∑ u ∈ T.inN {a}, p u) =
        ∑ a : Y, ∑ u : Y, if T.adj u a then p a * p u else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext u; simp [Digraph.mem_inN]
    have h2 : ∑ a : Y, p a * (∑ u ∈ T.outN {a}, p u) =
        ∑ a : Y, ∑ u : Y, if T.adj a u then p a * p u else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext u; simp [Digraph.mem_outN]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
    rw [Finset.sum_comm (f := fun a u => if T.adj u a then p a * p u else 0)]
    have heq : (∑ u : Y, ∑ a : Y, if T.adj u a then p a * p u else 0) =
        (∑ a : Y, ∑ u : Y, if T.adj a u then p a * p u else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    linarith
  have hnn : ∀ a ∈ (Finset.univ : Finset Y),
      0 ≤ p a * ((∑ u ∈ T.inN {a}, p u) - (∑ u ∈ T.outN {a}, p u)) :=
    fun a _ => mul_nonneg (p.nonneg a) (sub_nonneg.mpr (hp a))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero v (Finset.mem_univ v)
  rcases mul_eq_zero.mp hterm with h0 | hdiff
  · linarith
  · linarith

lemma tournament_partition_sum {T : Digraph Y} (hT : IsTournament T) (f : Y → ℝ) (v : Y) :
    f v + (∑ u ∈ T.outN {v}, f u) + (∑ u ∈ T.inN {v}, f u) = ∑ u : Y, f u := by
  have hunion : insert v (T.outN {v} ∪ T.inN {v}) = Finset.univ := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, Digraph.mem_outN, Digraph.mem_inN,
      Finset.mem_singleton, exists_eq_left, Finset.mem_univ, iff_true]
    by_cases h : u = v
    · exact Or.inl h
    · exact Or.inr (hT.2 v u (Ne.symm h))
  have hv_not : v ∉ T.outN {v} ∪ T.inN {v} := by
    simp [Digraph.mem_outN, Digraph.mem_inN, T.loopless v]
  have hdisj : Disjoint (T.outN {v}) (T.inN {v}) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hT.1 v u (by simpa [Digraph.mem_outN] using hu1) (by simpa [Digraph.mem_inN] using hu2)
  rw [← hunion, Finset.sum_insert hv_not, Finset.sum_union hdisj, add_assoc]

lemma equilibriumProb_inN_ge_half {T : Digraph Y} (hT : IsTournament T) {p : Simplex Y}
    (hp : IsEquilibriumProb T p) (v : Y) :
    (1 - p v) / 2 ≤ ∑ u ∈ T.inN {v}, p u := by
  have hpart := tournament_partition_sum hT p v
  rw [p.sum_eq_one] at hpart
  linarith [hp v]

lemma equilibriumProb_outN_eq_half_of_pos {T : Digraph Y} (hT : IsTournament T) {p : Simplex Y}
    (hp : IsEquilibriumProb T p) {v : Y} (hv : 0 < p v) :
    ∑ u ∈ T.outN {v}, p u = (1 - p v) / 2 := by
  have hpart := tournament_partition_sum hT p v
  rw [p.sum_eq_one] at hpart
  linarith [equilibriumProb_eq_on_supp hp hv]

/-- **Support Kings Theorem:** every vertex in the support of an equilibrium probability on a
tournament `T` is an out-king of `T`. -/
theorem equilibriumProb_supp_isOutKing {T : Digraph Y} (hT : IsTournament T) {p : Simplex Y}
    (hp : IsEquilibriumProb T p) {v : Y} (hv : 0 < p v) :
    T.IsOutKing v := by
  rw [isOutKing_iff_forall_adj_two_step hT]
  intro w hwv
  by_contra hno
  push Not at hno
  have hsub_out : insert v (T.outN {v}) ⊆ T.outN {w} := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzO
    · exact T.mem_outN.mpr ⟨w, Finset.mem_singleton_self w, hwv⟩
    · have hvz : T.adj v z := by simpa [Digraph.mem_outN] using hzO
      have hne : w ≠ z := fun heq => hT.1 w v hwv (heq ▸ hvz)
      have hnot : ¬ T.adj z w := hno z hvz
      exact T.mem_outN.mpr ⟨w, Finset.mem_singleton_self w, (hT.2 w z hne).resolve_right hnot⟩
  have hsub_in : T.inN {w} ⊆ (T.inN {v}).erase w := by
    intro z hz
    have hzw : T.adj z w := by simpa [Digraph.mem_inN] using hz
    have hne : z ≠ w := fun heq => T.loopless w (heq ▸ hzw)
    have hzv : T.adj z v := by
      have hne' : z ≠ v := fun heq => hT.1 w v hwv (heq ▸ hzw)
      rcases hT.2 z v hne' with h1 | h2
      · exact h1
      · exact (hno z h2 hzw).elim
    exact Finset.mem_erase.mpr ⟨hne, T.mem_inN.mpr ⟨v, Finset.mem_singleton_self v, hzv⟩⟩
  have hv_not : v ∉ T.outN {v} := by simp [Digraph.mem_outN, T.loopless v]
  have hw_in : w ∈ T.inN {v} := T.mem_inN.mpr ⟨v, Finset.mem_singleton_self v, hwv⟩
  have h1 : p v + ∑ u ∈ T.outN {v}, p u ≤ ∑ u ∈ T.outN {w}, p u := by
    rw [← Finset.sum_insert hv_not]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_out (fun u _ _ => p.nonneg u)
  have h2 : ∑ u ∈ T.inN {w}, p u ≤ (∑ u ∈ T.inN {v}, p u) - p w := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_in (fun u _ _ => p.nonneg u)
    rw [Finset.sum_erase_eq_sub hw_in] at hle
    exact hle
  have heq := equilibriumProb_eq_on_supp hp hv
  have hpw := p.nonneg w
  linarith [hp w]

omit [Fintype Y] in
/-- Exact tournament quadratic pairing identity on any subset `S`:
`2 * ∑_{v ∈ S} f(v) * f(N^+(v) ∩ S) = (∑_{v ∈ S} f(v))^2 - ∑_{v ∈ S} f(v)^2`. -/
lemma tournament_quad_out_identity {T : Digraph Y} (hT : IsTournament T)
    (f : Y → ℝ) (S : Finset Y) :
    2 * ∑ v ∈ S, f v * (∑ u ∈ S.filter (fun u => T.adj v u), f u) =
      (∑ v ∈ S, f v) ^ 2 - ∑ v ∈ S, (f v) ^ 2 := by
  have hsq : (∑ v ∈ S, f v) ^ 2 = ∑ v ∈ S, ∑ u ∈ S, f v * f u := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
  have hsplit : ∀ v ∈ S, ∀ u ∈ S,
      f v * f u = (if u = v then f v * f u else 0) +
        (if T.adj v u then f v * f u else 0) + (if T.adj u v then f v * f u else 0) := by
    intro v _ u _
    by_cases huv : u = v
    · subst huv; simp [T.loopless u]
    · rcases hT.2 v u (Ne.symm huv) with hvu | huv'
      · have hnot : ¬ T.adj u v := hT.1 v u hvu
        simp [huv, hvu, hnot]
      · have hnot : ¬ T.adj v u := hT.1 u v huv'
        simp [huv, huv', hnot]
  have hsum : ∑ v ∈ S, ∑ u ∈ S, f v * f u =
      (∑ v ∈ S, (f v) ^ 2) +
      (∑ v ∈ S, ∑ u ∈ S, if T.adj v u then f v * f u else 0) +
      (∑ v ∈ S, ∑ u ∈ S, if T.adj u v then f v * f u else 0) := by
    calc ∑ v ∈ S, ∑ u ∈ S, f v * f u
        = ∑ v ∈ S, ∑ u ∈ S,
            ((if u = v then f v * f u else 0) + (if T.adj v u then f v * f u else 0) +
              (if T.adj u v then f v * f u else 0)) :=
          Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => hsplit v hv u hu
      _ = (∑ v ∈ S, ∑ u ∈ S, if u = v then f v * f u else 0) +
          (∑ v ∈ S, ∑ u ∈ S, if T.adj v u then f v * f u else 0) +
          (∑ v ∈ S, ∑ u ∈ S, if T.adj u v then f v * f u else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = _ := by
          congr 2
          refine Finset.sum_congr rfl fun v hv => ?_
          simp [hv, sq]
  have hsym : (∑ v ∈ S, ∑ u ∈ S, if T.adj u v then f v * f u else 0) =
      (∑ v ∈ S, ∑ u ∈ S, if T.adj v u then f v * f u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hfilt : ∑ v ∈ S, f v * (∑ u ∈ S.filter (fun u => T.adj v u), f u) =
      ∑ v ∈ S, ∑ u ∈ S, if T.adj v u then f v * f u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
  linarith

omit [Fintype Y] in
lemma tournament_quad_in_identity {T : Digraph Y} (hT : IsTournament T)
    (f : Y → ℝ) (S : Finset Y) :
    2 * ∑ u ∈ S, f u * (∑ v ∈ S.filter (fun v => T.adj v u), f v) =
      (∑ u ∈ S, f u) ^ 2 - ∑ u ∈ S, (f u) ^ 2 := by
  have h := tournament_quad_out_identity hT f S
  have hcomm : ∑ u ∈ S, f u * (∑ v ∈ S.filter (fun v => T.adj v u), f v) =
      ∑ v ∈ S, f v * (∑ u ∈ S.filter (fun u => T.adj v u), f u) := by
    have hL : ∑ u ∈ S, f u * (∑ v ∈ S.filter (fun v => T.adj v u), f v) =
        ∑ u ∈ S, ∑ v ∈ S, if T.adj v u then f u * f v else 0 := by
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
    have hR : ∑ v ∈ S, f v * (∑ u ∈ S.filter (fun u => T.adj v u), f u) =
        ∑ v ∈ S, ∑ u ∈ S, if T.adj v u then f v * f u else 0 := by
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  linarith

/-- **Quadratic-Cancellation Overlap Lower Bound:** core quantitative estimate behind
universal equilibrium tournament boundary duality. -/
theorem equilibrium_boundary_quadratic_lower {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) {I O : Finset Y} (hDisj : Disjoint I O)
    (hP : ∑ y ∈ bMinus T I, p y < ∑ y ∈ O, p y)
    (hI2_pos : 0 < ∑ y ∈ I \ bPlus T O, p y) :
    ((∑ y ∈ O \ bMinus T I, p y) + (∑ y ∈ I \ bPlus T O, p y)) / 2 ≤
      ∑ y ∈ (bPlus T O \ I) ∩ (bMinus T I \ O), p y := by
  let A := O ∩ bMinus T I
  let O₂ := O \ bMinus T I
  let B₂ := bMinus T I \ O
  let I₁ := I ∩ bPlus T O
  let I₂ := I \ bPlus T O
  let R₂ := bPlus T O \ I
  have hO₂_gt_B₂ : ∑ y ∈ B₂, p y < ∑ y ∈ O₂, p y := by
    have h := sum_sdiff_sub_sum_sdiff (f := p) O (bMinus T I)
    linarith
  have hO₂_pos : 0 < ∑ y ∈ O₂, p y :=
    lt_of_le_of_lt (Finset.sum_nonneg fun y _ => p.nonneg y) hO₂_gt_B₂
  -- Inequality (1) on `O₂`: `1/2 ≤ p(O₂)/2 + p(A) + p(R₂)`
  have h1 : (1 : ℝ) / 2 ≤ (∑ y ∈ O₂, p y) / 2 + (∑ y ∈ A, p y) + (∑ y ∈ R₂, p y) := by
    have hout_le : ∀ v ∈ O₂,
        ∑ u ∈ T.outN {v}, p u ≤
          (∑ u ∈ O₂.filter (fun u => T.adj v u), p u) + (∑ u ∈ A, p u) + (∑ u ∈ R₂, p u) := by
      intro v hv
      have hsub : T.outN {v} ⊆ O₂.filter (fun u => T.adj v u) ∪ A ∪ R₂ := by
        intro u hu
        have hvu : T.adj v u := by simpa [Digraph.mem_outN] using hu
        by_cases huO : u ∈ O
        · by_cases huBm : u ∈ bMinus T I
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huO, huBm⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huO, huBm⟩, hvu⟩))
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
          · exact mem_bPlus.mpr ⟨huO, v, (Finset.mem_sdiff.mp hv).1, hvu⟩
          · intro huI
            have hvNotI : v ∉ I := Finset.disjoint_right.mp hDisj (Finset.mem_sdiff.mp hv).1
            exact (Finset.mem_sdiff.mp hv).2 (mem_bMinus.mpr ⟨hvNotI, u, huI, hvu⟩)
      have hd1 : Disjoint (O₂.filter (fun u => T.adj v u)) A :=
        (Finset.disjoint_sdiff_inter O (bMinus T I)).mono_left (Finset.filter_subset _ _)
      have hd2 : Disjoint (O₂.filter (fun u => T.adj v u) ∪ A) R₂ := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huO : u ∈ O := by
          rcases Finset.mem_union.mp hu1 with h | h
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
          · exact (Finset.mem_inter.mp h).1
        exact (mem_bPlus.mp (Finset.mem_sdiff.mp hu2).1).1 huO
      calc ∑ u ∈ T.outN {v}, p u
          ≤ ∑ u ∈ O₂.filter (fun u => T.adj v u) ∪ A ∪ R₂, p u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => p.nonneg u)
        _ = (∑ u ∈ O₂.filter (fun u => T.adj v u), p u) + (∑ u ∈ A, p u) + (∑ u ∈ R₂, p u) := by
            rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hmul_sum : ∑ v ∈ O₂, p v * ((1 - p v) / 2) ≤
        (∑ v ∈ O₂, p v * (∑ u ∈ O₂.filter (fun u => T.adj v u), p u)) +
        (∑ v ∈ O₂, p v) * ((∑ u ∈ A, p u) + (∑ u ∈ R₂, p u)) := by
      calc ∑ v ∈ O₂, p v * ((1 - p v) / 2)
          = ∑ v ∈ O₂, p v * (∑ u ∈ T.outN {v}, p u) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rcases eq_or_lt_of_le (p.nonneg v) with hv0 | hvpos
            · rw [← hv0, zero_mul, zero_mul]
            · rw [equilibriumProb_outN_eq_half_of_pos hT hp hvpos]
        _ ≤ ∑ v ∈ O₂, p v * ((∑ u ∈ O₂.filter (fun u => T.adj v u), p u) +
              ((∑ u ∈ A, p u) + (∑ u ∈ R₂, p u))) := by
            refine Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (by linarith [hout_le v hv]) (p.nonneg v)
        _ = (∑ v ∈ O₂, p v * (∑ u ∈ O₂.filter (fun u => T.adj v u), p u)) +
            (∑ v ∈ O₂, p v) * ((∑ u ∈ A, p u) + (∑ u ∈ R₂, p u)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hL_eq : ∑ v ∈ O₂, p v * ((1 - p v) / 2) =
        ((∑ v ∈ O₂, p v) - ∑ v ∈ O₂, (p v) ^ 2) / 2 := by
      have : ∀ v : Y, p v * ((1 - p v) / 2) = p v / 2 - (p v) ^ 2 / 2 := fun v => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    have hquad := tournament_quad_out_identity hT p O₂
    have hscaled : (∑ v ∈ O₂, p v) * (1 / 2) ≤
        (∑ v ∈ O₂, p v) * ((∑ y ∈ O₂, p y) / 2 + (∑ y ∈ A, p y) + (∑ y ∈ R₂, p y)) := by
      nlinarith
    exact le_of_mul_le_mul_left hscaled hO₂_pos
  -- Inequality (2) on `I₂`: `1/2 ≤ p(I₂)/2 + p(I₁) + p(B₂)`
  have h2 : (1 : ℝ) / 2 ≤ (∑ y ∈ I₂, p y) / 2 + (∑ y ∈ I₁, p y) + (∑ y ∈ B₂, p y) := by
    have hin_le : ∀ u ∈ I₂,
        ∑ v ∈ T.inN {u}, p v ≤
          (∑ v ∈ I₂.filter (fun v => T.adj v u), p v) + (∑ v ∈ I₁, p v) + (∑ v ∈ B₂, p v) := by
      intro u hu
      have hsub : T.inN {u} ⊆ I₂.filter (fun v => T.adj v u) ∪ I₁ ∪ B₂ := by
        intro v hv
        have hvu : T.adj v u := by simpa [Digraph.mem_inN] using hv
        by_cases hvI : v ∈ I
        · by_cases hvBp : v ∈ bPlus T O
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvI, hvBp⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvI, hvBp⟩, hvu⟩))
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
          · exact mem_bMinus.mpr ⟨hvI, u, (Finset.mem_sdiff.mp hu).1, hvu⟩
          · intro hvO
            have huNotO : u ∉ O := Finset.disjoint_left.mp hDisj (Finset.mem_sdiff.mp hu).1
            exact (Finset.mem_sdiff.mp hu).2 (mem_bPlus.mpr ⟨huNotO, v, hvO, hvu⟩)
      have hd1 : Disjoint (I₂.filter (fun v => T.adj v u)) I₁ :=
        (Finset.disjoint_sdiff_inter I (bPlus T O)).mono_left (Finset.filter_subset _ _)
      have hd2 : Disjoint (I₂.filter (fun v => T.adj v u) ∪ I₁) B₂ := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hvI : v ∈ I := by
          rcases Finset.mem_union.mp hv1 with h | h
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
          · exact (Finset.mem_inter.mp h).1
        exact (mem_bMinus.mp (Finset.mem_sdiff.mp hv2).1).1 hvI
      calc ∑ v ∈ T.inN {u}, p v
          ≤ ∑ v ∈ I₂.filter (fun v => T.adj v u) ∪ I₁ ∪ B₂, p v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => p.nonneg v)
        _ = (∑ v ∈ I₂.filter (fun v => T.adj v u), p v) + (∑ v ∈ I₁, p v) + (∑ v ∈ B₂, p v) := by
            rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hmul_sum : ∑ u ∈ I₂, p u * ((1 - p u) / 2) ≤
        (∑ u ∈ I₂, p u * (∑ v ∈ I₂.filter (fun v => T.adj v u), p v)) +
        (∑ u ∈ I₂, p u) * ((∑ v ∈ I₁, p v) + (∑ v ∈ B₂, p v)) := by
      calc ∑ u ∈ I₂, p u * ((1 - p u) / 2)
          ≤ ∑ u ∈ I₂, p u * (∑ v ∈ T.inN {u}, p v) :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (equilibriumProb_inN_ge_half hT hp u) (p.nonneg u)
        _ ≤ ∑ u ∈ I₂, p u * ((∑ v ∈ I₂.filter (fun v => T.adj v u), p v) +
              ((∑ v ∈ I₁, p v) + (∑ v ∈ B₂, p v))) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (by linarith [hin_le u hu]) (p.nonneg u)
        _ = (∑ u ∈ I₂, p u * (∑ v ∈ I₂.filter (fun v => T.adj v u), p v)) +
            (∑ u ∈ I₂, p u) * ((∑ v ∈ I₁, p v) + (∑ v ∈ B₂, p v)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hL_eq : ∑ u ∈ I₂, p u * ((1 - p u) / 2) =
        ((∑ u ∈ I₂, p u) - ∑ u ∈ I₂, (p u) ^ 2) / 2 := by
      have : ∀ u : Y, p u * ((1 - p u) / 2) = p u / 2 - (p u) ^ 2 / 2 := fun u => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    have hquad := tournament_quad_in_identity hT p I₂
    have hscaled : (∑ u ∈ I₂, p u) * (1 / 2) ≤
        (∑ u ∈ I₂, p u) * ((∑ y ∈ I₂, p y) / 2 + (∑ y ∈ I₁, p y) + (∑ y ∈ B₂, p y)) := by
      nlinarith
    exact le_of_mul_le_mul_left hscaled hI2_pos
  -- Pairwise disjointness of `O`, `I`, and `R₂ ∪ B₂`
  have hDisj_O_RB : Disjoint O (R₂ ∪ B₂) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, Finset.disjoint_sdiff⟩
    rw [Finset.disjoint_left]
    intro y hyO hyR
    exact (mem_bPlus.mp (Finset.mem_sdiff.mp hyR).1).1 hyO
  have hDisj_I_RB : Disjoint I (R₂ ∪ B₂) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    rw [Finset.disjoint_left]
    intro y hyI hyB
    exact (mem_bMinus.mp (Finset.mem_sdiff.mp hyB).1).1 hyI
  have hDisj_OI_RB : Disjoint (O ∪ I) (R₂ ∪ B₂) :=
    Finset.disjoint_union_left.mpr ⟨hDisj_O_RB, hDisj_I_RB⟩
  have htot_le : (∑ y ∈ O, p y) + (∑ y ∈ I, p y) + (∑ y ∈ R₂ ∪ B₂, p y) ≤ 1 := by
    rw [← Finset.sum_union hDisj.symm, ← Finset.sum_union hDisj_OI_RB, ← p.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg p.nonneg
  have hO_part : ∑ y ∈ O₂, p y + ∑ y ∈ A, p y = ∑ y ∈ O, p y := by
    dsimp only [O₂, A]
    rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  have hI_part : ∑ y ∈ I₂, p y + ∑ y ∈ I₁, p y = ∑ y ∈ I, p y := by
    dsimp only [I₂, I₁]
    rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  have hRB_eq : ∑ y ∈ R₂ ∪ B₂, p y + ∑ y ∈ R₂ ∩ B₂, p y = ∑ y ∈ R₂, p y + ∑ y ∈ B₂, p y :=
    Finset.sum_union_inter
  linarith

/-- **Universal Equilibrium Tournament Boundary Duality:** for every finite tournament `T`,
equilibrium probability `p`, and disjoint subsets `I, O`, `p(O) > p(b^-(I)) → p(b^+(O)) ≥ p(I)`,
with strict inequality whenever `p(I \ b^+(O)) > 0`. -/
theorem equilibrium_boundary_duality_strict {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) {I O : Finset Y} (hDisj : Disjoint I O)
    (hP : ∑ y ∈ bMinus T I, p y < ∑ y ∈ O, p y)
    (hI2_pos : 0 < ∑ y ∈ I \ bPlus T O, p y) :
    ∑ y ∈ I, p y < ∑ y ∈ bPlus T O, p y := by
  have hO₂_gt_B₂ : ∑ y ∈ bMinus T I \ O, p y < ∑ y ∈ O \ bMinus T I, p y := by
    have h := sum_sdiff_sub_sum_sdiff (f := p) O (bMinus T I)
    linarith
  have hquad := equilibrium_boundary_quadratic_lower hT hp hDisj hP hI2_pos
  have hRB_le_B : ∑ y ∈ (bPlus T O \ I) ∩ (bMinus T I \ O), p y ≤ ∑ y ∈ bMinus T I \ O, p y :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun y _ _ => p.nonneg y)
  have hRB_le_R : ∑ y ∈ (bPlus T O \ I) ∩ (bMinus T I \ O), p y ≤ ∑ y ∈ bPlus T O \ I, p y :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun y _ _ => p.nonneg y)
  have hdiff := sum_sdiff_sub_sum_sdiff (f := p) (bPlus T O) I
  linarith

theorem equilibrium_boundary_duality {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) {I O : Finset Y} (hDisj : Disjoint I O)
    (hP : ∑ y ∈ bMinus T I, p y < ∑ y ∈ O, p y) :
    ∑ y ∈ I, p y ≤ ∑ y ∈ bPlus T O, p y := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun y (_ : y ∈ I \ bPlus T O) => p.nonneg y) with h0 | hpos
  · have hdiff := sum_sdiff_sub_sum_sdiff (f := p) (bPlus T O) I
    have hnn : 0 ≤ ∑ y ∈ bPlus T O \ I, p y := Finset.sum_nonneg fun y _ => p.nonneg y
    linarith
  · exact le_of_lt (equilibrium_boundary_duality_strict hT hp hDisj hP hpos)

/-- Every equilibrium probability `p` unconditionally satisfies `RespectsBoundary T p p` and
`RespectsCuts T p p`! -/
theorem respectsBoundary_equilibrium {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) :
    RespectsBoundary T p p := by
  intro I O hDisj hW
  by_contra hlt
  push Not at hlt
  linarith [equilibrium_boundary_duality hT hp hDisj hlt]

theorem respectsCuts_equilibrium {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) :
    RespectsCuts T p p :=
  (respectsCuts_iff_boundary hT p.nonneg p.nonneg).mpr (respectsBoundary_equilibrium hT hp)

/-- **Unconditional `(p_T, w_X)`-Weighted Split Dominance:** for EVERY finite nonempty split
oriented graph `D` on `Y ⊕ X`, equilibrium `p` of `T`, and arbitrary nonnegative `wX : X → ℝ`,
`D` contains a `(p, wX)`-dominating vertex (either an `x ∈ X` succeeding on `Y` alone or a king
`y ∈ Y`). -/
theorem split_exists_dom_equilibrium {X : Type*} [Fintype X] [DecidableEq X] [Nonempty Y]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) {wX : X → ℝ} (hwX : ∀ x, 0 ≤ wX x) :
    ∃ v : Y ⊕ X,
      (∑ u ∈ D.inN {v}, Sum.elim (p : Y → ℝ) wX u) ≤
        (∑ u ∈ secondOutN D v, Sum.elim (p : Y → ℝ) wX u) := by
  have hw : ∀ v : Y ⊕ X, 0 ≤ Sum.elim (p : Y → ℝ) wX v := by
    intro v; cases v with
    | inl y => exact p.nonneg y
    | inr x => exact hwX x
  have hking : ∀ y : Y, ¬ T.IsOutKing y → p y = 0 := fun y hnot => by
    by_contra hne
    have hpos : 0 < p y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hne)
    exact hnot (equilibriumProb_supp_isOutKing hS.2.1 hp hpos)
  exact split_exists_dom_vertex_of_respectsCuts hS hw hking (respectsCuts_equilibrium hS.2.1 hp)

/-! ### Top-SCC Extraction & Universal Top-SCC Reduction -/

/-- **Existence of the Initial Strong Component of a Tournament:** every finite nonempty tournament
`T` has a nonempty subset `S₁ ⊆ Y` that induces a strongly connected subtournament and beats every
vertex outside `S₁`. -/
theorem exists_initial_scc_of_tournament [Nonempty Y] {T : Digraph Y} (hT : IsTournament T) :
    ∃ S₁ : Finset Y, S₁.Nonempty ∧
      (T.induce S₁).IsStronglyConnected ∧
      ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v := by
  let inReach : Y → Finset Y := fun y => Finset.univ.filter fun u => T.Reaches u y
  obtain ⟨y₀, _, hy₀_min⟩ :=
    Finset.univ.exists_min_image (fun y => (inReach y).card) Finset.univ_nonempty
  let S₁ : Finset Y := inReach y₀
  have hS₁ne : S₁.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, Relation.ReflTransGen.refl⟩⟩
  have hDom : ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v := by
    intro u hu v hvNot
    have hne : u ≠ v := fun heq => hvNot (heq ▸ hu)
    rcases hT.2 u v hne with huv | hvu
    · exact huv
    · exfalso
      apply hvNot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        Relation.ReflTransGen.head hvu (Finset.mem_filter.mp hu).2⟩
  have hBackClosed : ∀ a b : Y, T.adj a b → b ∈ S₁ → a ∈ S₁ := by
    intro a b hab hb
    by_contra haNot
    exact hT.1 b a (hDom b hb a haNot) hab
  have hEq : ∀ u ∈ S₁, inReach u = S₁ := by
    intro u hu
    have hsub : inReach u ⊆ S₁ := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hu).2⟩
    have hcard_le : S₁.card ≤ (inReach u).card := hy₀_min u (Finset.mem_univ u)
    exact Finset.eq_of_subset_of_card_le hsub hcard_le
  have hSC : (T.induce S₁).IsStronglyConnected := by
    intro u v
    have hu_in : u.1 ∈ inReach v.1 := by rw [hEq v.1 v.2]; exact u.2
    have hreach : T.Reaches u.1 v.1 := (Finset.mem_filter.mp hu_in).2
    have hlift : ∀ a b : Y, T.Reaches a b → (hb : b ∈ S₁) →
        ∃ ha : a ∈ S₁, (T.induce S₁).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro hb; exact ⟨hb, Relation.ReflTransGen.refl⟩
      | @head x z hxz _ ih =>
        intro hb
        obtain ⟨hzS, hwalk⟩ := ih hb
        have hxS : x ∈ S₁ := hBackClosed x z hxz hzS
        exact ⟨hxS, Relation.ReflTransGen.head (show (T.induce S₁).adj ⟨x, hxS⟩ ⟨z, hzS⟩ from hxz) hwalk⟩
    obtain ⟨_, hwalk⟩ := hlift u.1 v.1 hreach v.2
    exact hwalk
  exact ⟨S₁, hS₁ne, hSC, hDom⟩

/-- Induced split restriction `D[S₁ ⊔ X₁]` on `↥S₁ ⊕ ↥X₁`. -/
def splitRestrict {X : Type*} (D : Digraph (Y ⊕ X)) (S₁ : Finset Y) (X₁ : Finset X) :
    Digraph (↥S₁ ⊕ ↥X₁) where
  adj u v := D.adj (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v)
  loopless u := D.loopless (Sum.map Subtype.val Subtype.val u)

omit [Fintype Y] [DecidableEq Y] in
lemma isSplitOriented_splitRestrict {X : Type*} {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) (S₁ : Finset Y) (X₁ : Finset X) :
    IsSplitOriented (splitRestrict D S₁ X₁) (T.induce S₁) := by
  refine ⟨fun u v h1 h2 => hS.1 _ _ h1 h2, ⟨fun u v h1 h2 => hS.2.1.1 u.1 v.1 h1 h2, ?_⟩,
    fun y₁ y₂ => hS.2.2.1 y₁.1 y₂.1, fun x₁ x₂ => hS.2.2.2 x₁.1 x₂.1⟩
  intro u v hne
  exact hS.2.1.2 u.1 v.1 (fun heq => hne (Subtype.ext heq))

/-- **Universal Weighted Top-SCC Reduction Theorem:** for any split oriented graph `D` on `Y ⊕ X`,
any dominating top block `S₁ ⊆ Y` (`∀ u ∈ S₁, ∀ v ∉ S₁, u → v`), and `X₁ = {x ∈ X : O_x ∩ S₁ ≠ ∅}`,
EVERY `w`-dominating vertex of `D[S₁ ⊔ X₁]` is a `w`-dominating vertex of the full graph `D`
for arbitrary nonnegative weights `w : Y ⊕ X → ℝ`. -/
theorem split_topSCC_reduction {X : Type*} [Fintype X] [DecidableEq X]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {S₁ : Finset Y} (hDom : ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    let X₁ : Finset X := Finset.univ.filter fun x => ∃ y ∈ S₁, D.adj (Sum.inr x) (Sum.inl y)
    let D₁ : Digraph (↥S₁ ⊕ ↥X₁) := splitRestrict D S₁ X₁
    let incl : ↥S₁ ⊕ ↥X₁ → Y ⊕ X := Sum.map Subtype.val Subtype.val
    ∀ v : ↥S₁ ⊕ ↥X₁,
      (∑ u ∈ D₁.inN {v}, w (incl u)) ≤ (∑ u ∈ secondOutN D₁ v, w (incl u)) →
      (∑ u ∈ D.inN {incl v}, w u) ≤ (∑ u ∈ secondOutN D (incl v), w u) := by
  intro X₁ D₁ incl v hvDom
  let emb : ↥S₁ ⊕ ↥X₁ ↪ Y ⊕ X :=
    ⟨incl, fun a b h => by
      cases a <;> cases b <;> simp only [incl, Sum.map] at h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩
  have hsec_lift : (secondOutN D₁ v).map emb ⊆ secondOutN D (incl v) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨z₁, hz₁, rfl⟩
    rcases mem_secondOutN.mp hz₁ with ⟨hne, hnot, u₁, hvu, huz⟩
    exact mem_secondOutN.mpr ⟨fun h => hne (emb.injective h), hnot, incl u₁, hvu, huz⟩
  cases v with
  | inl y =>
    have hin_eq : D.inN {incl (Sum.inl y)} = (D₁.inN {Sum.inl y}).map emb := by
      ext u
      simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, Finset.mem_map, emb]
      constructor
      · intro hu
        cases u with
        | inl z =>
          have hzS₁ : z ∈ S₁ := by
            by_contra hzNot
            exact hS.2.1.1 y.1 z (hDom y.1 y.2 z hzNot) ((hS.2.2.1 z y.1).mp hu)
          exact ⟨Sum.inl ⟨z, hzS₁⟩, hu, rfl⟩
        | inr x =>
          have hxX₁ : x ∈ X₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, y.1, y.2, hu⟩
          exact ⟨Sum.inr ⟨x, hxX₁⟩, hu, rfl⟩
      · rintro ⟨u₁, hu₁, rfl⟩
        exact hu₁
    calc ∑ u ∈ D.inN {incl (Sum.inl y)}, w u
        = ∑ u ∈ (D₁.inN {Sum.inl y}).map emb, w u := by rw [hin_eq]
      _ = ∑ u ∈ D₁.inN {Sum.inl y}, w (incl u) := Finset.sum_map _ _ _
      _ ≤ ∑ u ∈ secondOutN D₁ (Sum.inl y), w (incl u) := hvDom
      _ = ∑ u ∈ (secondOutN D₁ (Sum.inl y)).map emb, w u :=
          (Finset.sum_map (secondOutN D₁ (Sum.inl y)) emb w).symm
      _ ≤ ∑ u ∈ secondOutN D (incl (Sum.inl y)), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsec_lift (fun u _ _ => hw u)
  | inr x =>
    let Iout : Finset (Y ⊕ X) :=
      (Finset.univ.filter fun z : Y => z ∉ S₁ ∧ D.adj (Sum.inl z) (Sum.inr x.1)).map
        ⟨Sum.inl, Sum.inl_injective⟩
    have hin_eq : D.inN {incl (Sum.inr x)} = (D₁.inN {Sum.inr x}).map emb ∪ Iout := by
      ext u
      simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, Finset.mem_union,
        Finset.mem_map, emb, Function.Embedding.coeFn_mk, Iout, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hu
        cases u with
        | inl z =>
          by_cases hzS₁ : z ∈ S₁
          · exact Or.inl ⟨Sum.inl ⟨z, hzS₁⟩, hu, rfl⟩
          · exact Or.inr ⟨z, ⟨hzS₁, hu⟩, rfl⟩
        | inr x' =>
          exact (hS.2.2.2 x' x.1 hu).elim
      · rintro (⟨u₁, hu₁, rfl⟩ | ⟨z, ⟨_, hzx⟩, rfl⟩)
        · exact hu₁
        · exact hzx
    have hdisj_in : Disjoint ((D₁.inN {Sum.inr x}).map emb) Iout := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_map.mp hu1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_map.mp hu2 with ⟨z, hz, heq⟩
      cases u₁ with
      | inl y₁ =>
        have h1 : y₁.1 = z := Sum.inl.inj heq.symm
        exact (Finset.mem_filter.mp hz).2.1 (h1 ▸ y₁.2)
      | inr x₁ => exact Sum.inl_ne_inr heq
    have hdisj_sec : Disjoint ((secondOutN D₁ (Sum.inr x)).map emb) Iout := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_map.mp hu1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_map.mp hu2 with ⟨z, hz, heq⟩
      cases u₁ with
      | inl y₁ =>
        have h1 : y₁.1 = z := Sum.inl.inj heq.symm
        exact (Finset.mem_filter.mp hz).2.1 (h1 ▸ y₁.2)
      | inr x₁ => exact Sum.inl_ne_inr heq
    have hIout_sub : Iout ⊆ secondOutN D (incl (Sum.inr x)) := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨z, hz, rfl⟩
      obtain ⟨hzNot, hzx⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨y₁, hy₁S₁, hxy₁⟩ := (Finset.mem_filter.mp x.2).2
      refine mem_secondOutN.mpr ⟨Sum.inl_ne_inr, fun hxz => hS.1 _ _ hzx hxz,
        Sum.inl y₁, hxy₁, (hS.2.2.1 y₁ z).mpr (hDom y₁ hy₁S₁ z hzNot)⟩
    calc ∑ u ∈ D.inN {incl (Sum.inr x)}, w u
        = (∑ u ∈ (D₁.inN {Sum.inr x}).map emb, w u) + (∑ u ∈ Iout, w u) := by
          rw [hin_eq, Finset.sum_union hdisj_in]
      _ = (∑ u ∈ D₁.inN {Sum.inr x}, w (incl u)) + (∑ u ∈ Iout, w u) := by
          rw [Finset.sum_map]; rfl
      _ ≤ (∑ u ∈ secondOutN D₁ (Sum.inr x), w (incl u)) + (∑ u ∈ Iout, w u) := by
          linarith
      _ = ∑ u ∈ (secondOutN D₁ (Sum.inr x)).map emb ∪ Iout, w u := by
          rw [Finset.sum_union hdisj_sec, Finset.sum_map (secondOutN D₁ (Sum.inr x)) emb w]; rfl
      _ ≤ ∑ u ∈ secondOutN D (incl (Sum.inr x)), w u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsec_lift hIout_sub)
            (fun u _ _ => hw u)

omit [DecidableEq Y] in
/-- A regular tournament (`|N^+(v)| = |N^-(v)|` for every `v`) has uniform equilibrium probability. -/
theorem regular_tournament_uniform_equilibrium [Nonempty Y] {T : Digraph Y}
    (hreg : ∀ v : Y, (T.outN {v}).card = (T.inN {v}).card) :
    IsEquilibriumProb T Simplex.uniform := by
  intro v
  simp only [Simplex.uniform_apply, Finset.sum_const, nsmul_eq_mul, hreg v]
  exact le_rfl

/-- **Regular-Initial-SCC Arbitrary-`X`-Weighted Split Dominance:** if a split oriented graph `D`
has a dominating initial block `S₁ ⊆ Y` inducing a regular tournament, then for ANY weight `w ≥ 0`
that is constant on `S₁` (in particular unweighted `w ≡ 1` or `w|_Y ≡ 1` with arbitrary `w_X ≥ 0`),
`D` contains a `w`-dominating vertex. -/
theorem split_exists_dom_of_regular_topSCC {X : Type*} [Fintype X] [DecidableEq X]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {S₁ : Finset Y} (hS₁ne : S₁.Nonempty)
    (hDom : ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v)
    (hreg : ∀ v : ↥S₁, ((T.induce S₁).outN {v}).card = ((T.induce S₁).inN {v}).card)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v)
    {c : ℝ} (hconst : ∀ y ∈ S₁, w (Sum.inl y) = c) :
    ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  have : Nonempty ↥S₁ := ⟨⟨hS₁ne.choose, hS₁ne.choose_spec⟩⟩
  let X₁ : Finset X := Finset.univ.filter fun x => ∃ y ∈ S₁, D.adj (Sum.inr x) (Sum.inl y)
  let D₁ := splitRestrict D S₁ X₁
  let incl : ↥S₁ ⊕ ↥X₁ → Y ⊕ X := Sum.map Subtype.val Subtype.val
  have hS₁ : IsSplitOriented D₁ (T.induce S₁) := isSplitOriented_splitRestrict hS S₁ X₁
  have hcard_pos : (0 : ℝ) < (Fintype.card ↥S₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_nn : 0 ≤ c := by
    rw [← hconst hS₁ne.choose hS₁ne.choose_spec]
    exact hw (Sum.inl hS₁ne.choose)
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · -- If `c = 0`, pick any vertex `y₀ ∈ S₁` and apply `split_exists_dom_equilibrium` with `wX = w ∘ inr`
    -- Wait: with `w|_S₁ = 0`, any `x ∈ X₁` already has `w(I_x ∩ S₁) = 0`, or if `X₁ = ∅` any `y ∈ S₁` has `w(inN) = 0`!
    by_cases hX₁ : X₁.Nonempty
    · obtain ⟨x, hx⟩ := hX₁
      have hxDom : ∑ u ∈ D₁.inN {Sum.inr ⟨x, hx⟩}, w (incl u) ≤
          ∑ u ∈ secondOutN D₁ (Sum.inr ⟨x, hx⟩), w (incl u) := by
        have hzero : ∑ u ∈ D₁.inN {Sum.inr ⟨x, hx⟩}, w (incl u) = 0 := by
          rw [split_inN_inr_eq hS₁ ⟨x, hx⟩, Finset.sum_map]
          refine Finset.sum_eq_zero fun y _ => ?_
          change w (Sum.inl y.1) = 0
          rw [hconst y.1 y.2, ← hc0]
        rw [hzero]
        exact Finset.sum_nonneg fun u _ => hw (incl u)
      exact ⟨incl (Sum.inr ⟨x, hx⟩), split_topSCC_reduction hS hDom hw (Sum.inr ⟨x, hx⟩) hxDom⟩
    · let y₀ : ↥S₁ := ⟨hS₁ne.choose, hS₁ne.choose_spec⟩
      have hyDom : ∑ u ∈ D₁.inN {Sum.inl y₀}, w (incl u) ≤
          ∑ u ∈ secondOutN D₁ (Sum.inl y₀), w (incl u) := by
        have hzero : ∑ u ∈ D₁.inN {Sum.inl y₀}, w (incl u) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          cases u with
          | inl y => change w (Sum.inl y.1) = 0; rw [hconst y.1 y.2, ← hc0]
          | inr x => exact (hX₁ ⟨x.1, x.2⟩).elim
        rw [hzero]
        exact Finset.sum_nonneg fun u _ => hw (incl u)
      exact ⟨incl (Sum.inl y₀), split_topSCC_reduction hS hDom hw (Sum.inl y₀) hyDom⟩
  · let scale : ℝ := (c * (Fintype.card ↥S₁ : ℝ))⁻¹
    have hscale_pos : 0 < scale := inv_pos.mpr (mul_pos hc_pos hcard_pos)
    let wX₁ : ↥X₁ → ℝ := fun x => scale * w (Sum.inr x.1)
    have hwX₁ : ∀ x, 0 ≤ wX₁ x := fun x => mul_nonneg (le_of_lt hscale_pos) (hw (Sum.inr x.1))
    obtain ⟨v, hv⟩ := split_exists_dom_equilibrium hS₁ (regular_tournament_uniform_equilibrium hreg) hwX₁
    have hw_eq : ∀ u : ↥S₁ ⊕ ↥X₁,
        Sum.elim (Simplex.uniform (α := ↥S₁) : ↥S₁ → ℝ) wX₁ u = scale * w (incl u) := by
      intro u
      cases u with
      | inl y =>
        simp only [Sum.elim_inl, Simplex.uniform_apply, incl, Sum.map_inl, hconst y.1 y.2, scale]
        field_simp [ne_of_gt hc_pos, ne_of_gt hcard_pos]
      | inr x => rfl
    simp_rw [hw_eq, ← Finset.mul_sum] at hv
    have hv' := le_of_mul_le_mul_left hv hscale_pos
    exact ⟨incl v, split_topSCC_reduction hS hDom hw v hv'⟩

/-! ### Small-Support (`|supp| ≤ 3`) and Small-Core (`|S₁| ≤ 5`) Unconditional Set-Inclusion Closures -/

lemma equilibrium_supp_card_ne_two {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) :
    (measureSupp p).card ≠ 2 := by
  intro hcard
  rw [Finset.card_eq_two] at hcard
  obtain ⟨a, b, hab, hsupp⟩ := hcard
  have ha_pos : 0 < p a := lt_of_le_of_ne (p.nonneg a) (Ne.symm (mem_measureSupp.mp (hsupp ▸ by simp)))
  have hb_pos : 0 < p b := lt_of_le_of_ne (p.nonneg b) (Ne.symm (mem_measureSupp.mp (hsupp ▸ by simp)))
  have hzero : ∀ u : Y, u ≠ a → u ≠ b → p u = 0 := by
    intro u hua hub
    by_contra hne
    have hmem : u ∈ ({a, b} : Finset Y) := hsupp ▸ mem_measureSupp.mpr hne
    simp [hua, hub] at hmem
  have hsum_out : ∀ x y : Y, T.adj x y → x ∈ ({a, b} : Finset Y) → y ∈ ({a, b} : Finset Y) →
      False := by
    intro x y hxy hx hy
    have hx_pos : 0 < p x := by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_pos
      · rw [Finset.mem_singleton.mp hx']; exact hb_pos
    have hy_pos : 0 < p y := by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ha_pos
      · rw [Finset.mem_singleton.mp hy']; exact hb_pos
    have hne : x ≠ y := fun h => T.loopless x (h ▸ hxy)
    have hpair : ({a, b} : Finset Y) = {x, y} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    have hin0 : ∑ u ∈ T.inN {x}, p u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hux : T.adj u x := by simpa [Digraph.mem_inN] using hu
      have hux_ne : u ≠ x := fun h => T.loopless x (h ▸ hux)
      have huy_ne : u ≠ y := fun h => hT.1 x y hxy (h ▸ hux)
      by_contra hne0
      have hmem : u ∈ ({x, y} : Finset Y) := hpair ▸ hsupp ▸ mem_measureSupp.mpr hne0
      simp [hux_ne, huy_ne] at hmem
    have hout_ge : p y ≤ ∑ u ∈ T.outN {x}, p u :=
      Finset.single_le_sum (fun u _ => p.nonneg u) (T.mem_outN.mpr ⟨x, Finset.mem_singleton_self x, hxy⟩)
    linarith [equilibriumProb_eq_on_supp hp hx_pos]
  rcases hT.2 a b hab with h | h
  · exact hsum_out a b h (by simp) (by simp)
  · exact hsum_out b a h (by simp) (by simp)

lemma equilibrium_supp_card_ne_four {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) :
    (measureSupp p).card ≠ 4 := by
  intro hcard
  let K := measureSupp p
  have hK_pos : ∀ v ∈ K, 0 < p v := fun v hv =>
    lt_of_le_of_ne (p.nonneg v) (Ne.symm (mem_measureSupp.mp hv))
  have hK_out_eq_in : ∀ v ∈ K,
      ∑ u ∈ K.filter (fun u => T.adj v u), p u = ∑ u ∈ K.filter (fun u => T.adj u v), p u := by
    intro v hv
    have h1 : ∑ u ∈ T.outN {v}, p u = ∑ u ∈ K.filter (fun u => T.adj v u), p u := by
      rw [← Finset.sum_filter_of_ne (p := fun u => p u ≠ 0) (fun _ _ h => h)]
      congr 1; ext u; simp [K, Digraph.mem_outN, and_comm]
    have h2 : ∑ u ∈ T.inN {v}, p u = ∑ u ∈ K.filter (fun u => T.adj u v), p u := by
      rw [← Finset.sum_filter_of_ne (p := fun u => p u ≠ 0) (fun _ _ h => h)]
      congr 1; ext u; simp [K, Digraph.mem_inN, and_comm]
    rw [← h1, ← h2]
    exact equilibriumProb_eq_on_supp hp (hK_pos v hv)
  -- Every vertex in `K` has out-degree at least `1` inside `K`
  have hd_ge_one : ∀ v ∈ K, 1 ≤ (K.filter (fun u => T.adj v u)).card := by
    intro v hv
    by_contra h0
    have hE : K.filter (fun u => T.adj v u) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsum0 : ∑ u ∈ K.filter (fun u => T.adj u v), p u = 0 := by
      rw [← hK_out_eq_in v hv, hE, Finset.sum_empty]
    have hKv : (K.erase v).Nonempty := by
      have : (K.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, hcard]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hKv
    have hwK : w ∈ K := (Finset.mem_erase.mp hw).2
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwv : T.adj w v := by
      rcases hT.2 v w (Ne.symm hne) with hvw | hwv
      · exfalso
        have : w ∈ K.filter (fun u => T.adj v u) := Finset.mem_filter.mpr ⟨hwK, hvw⟩
        rw [hE] at this; exact Finset.notMem_empty w this
      · exact hwv
    have hle : p w ≤ ∑ u ∈ K.filter (fun u => T.adj u v), p u :=
      Finset.single_le_sum (fun u _ => p.nonneg u) (Finset.mem_filter.mpr ⟨hwK, hwv⟩)
    linarith [hK_pos w hwK]
  -- Sum of internal out-degrees in a 4-tournament is `6`, so some `x ∈ K` has out-degree `1`
  have hsum_deg : ∑ v ∈ K, (K.filter (fun u => T.adj v u)).card = 6 := by
    have htot : (∑ v ∈ K, (K.filter (fun u => T.adj v u)).card) +
        (∑ v ∈ K, (K.filter (fun u => T.adj u v)).card) = 12 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ v ∈ K, (K.filter (fun u => T.adj v u)).card +
          (K.filter (fun u => T.adj u v)).card = 3 := by
        intro v hv
        have hun : K.filter (fun u => T.adj v u) ∪ K.filter (fun u => T.adj u v) = K.erase v := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨huK, hvu⟩ | ⟨huK, huv⟩)
            · exact ⟨fun h => T.loopless v (h ▸ hvu), huK⟩
            · exact ⟨fun h => T.loopless v (h ▸ huv), huK⟩
          · rintro ⟨hne, huK⟩
            rcases hT.2 v u (Ne.symm hne) with h1 | h2
            · exact Or.inl ⟨huK, h1⟩
            · exact Or.inr ⟨huK, h2⟩
        have hdj : Disjoint (K.filter (fun u => T.adj v u)) (K.filter (fun u => T.adj u v)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact hT.1 v u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
        rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_erase_of_mem hv, hcard]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]; rfl
    have hsym : ∑ v ∈ K, (K.filter (fun u => T.adj v u)).card =
        ∑ v ∈ K, (K.filter (fun u => T.adj u v)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hex_x : ∃ x ∈ K, (K.filter (fun u => T.adj x u)).card = 1 := by
    by_contra hno
    push Not at hno
    have hge2 : ∀ v ∈ K, 2 ≤ (K.filter (fun u => T.adj v u)).card := fun v hv => by
      have h1 := hd_ge_one v hv
      have hne := hno v hv
      omega
    have hle : 8 ≤ ∑ v ∈ K, (K.filter (fun u => T.adj v u)).card := by
      calc 8 = ∑ _v ∈ K, 2 := by rw [Finset.sum_const, hcard]; rfl
        _ ≤ ∑ v ∈ K, (K.filter (fun u => T.adj v u)).card := Finset.sum_le_sum hge2
    omega
  obtain ⟨x, hxK, hx1⟩ := hex_x
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hx1
  have huMem : u ∈ K.filter (fun w => T.adj x w) := huEq ▸ Finset.mem_singleton_self u
  have huK : u ∈ K := (Finset.mem_filter.mp huMem).1
  have hxu : T.adj x u := (Finset.mem_filter.mp huMem).2
  have hxu_ne : u ≠ x := fun h => T.loopless x (h ▸ hxu)
  have hrem_card : ((K.erase x).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxu_ne, huK⟩),
      Finset.card_erase_of_mem hxK, hcard]
  obtain ⟨v₀, y₀, hvy_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hord : ∃ v y : Y, v ≠ y ∧ ((K.erase x).erase u) = {v, y} ∧ T.adj v y := by
    rcases hT.2 v₀ y₀ hvy_ne with h | h
    · exact ⟨v₀, y₀, hvy_ne, hrem_eq, h⟩
    · exact ⟨y₀, v₀, Ne.symm hvy_ne, by rw [hrem_eq, Finset.pair_comm], h⟩
  obtain ⟨v, y, hvy_ne, hrem, hvy⟩ := hord
  have hv_mem : v ∈ (K.erase x).erase u := hrem ▸ by simp
  have hy_mem : y ∈ (K.erase x).erase u := hrem ▸ by simp
  have hvK : v ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).2
  have hyK : y ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).2
  have hvu_ne : v ≠ u := (Finset.mem_erase.mp hv_mem).1
  have hvx_ne : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
  have hyu_ne : y ≠ u := (Finset.mem_erase.mp hy_mem).1
  have hyx_ne : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
  have hK_eq : K = {x, u, v, y} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hzx : z = x
    · subst hzx; simp [hxK]
    · by_cases hzu : z = u
      · subst hzu; simp [huK]
      · have : z ∈ (K.erase x).erase u ↔ z ∈ ({v, y} : Finset Y) := by rw [hrem]
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this
        tauto
  have hvx : T.adj v x := by
    rcases hT.2 x v (Ne.symm hvx_ne) with hxv | hvx
    · have : v ∈ ({u} : Finset Y) := huEq ▸ Finset.mem_filter.mpr ⟨hvK, hxv⟩
      exact (hvu_ne (Finset.mem_singleton.mp this)).elim
    · exact hvx
  have hyx : T.adj y x := by
    rcases hT.2 x y (Ne.symm hyx_ne) with hxy | hyx
    · have : y ∈ ({u} : Finset Y) := huEq ▸ Finset.mem_filter.mpr ⟨hyK, hxy⟩
      exact (hyu_ne (Finset.mem_singleton.mp this)).elim
    · exact hyx
  -- Equation at `x`: `p u = p v + p y`
  have heq_x : p u = p v + p y := by
    have hin_x : K.filter (fun w => T.adj w x) = {v, y} := by
      ext w
      rw [hK_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hwx⟩
        · exact (T.loopless w hwx).elim
        · exact (hT.1 x w hxu hwx).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvx⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyx⟩
    have h := hK_out_eq_in x hxK
    rw [huEq, hin_x, Finset.sum_singleton, Finset.sum_pair hvy_ne] at h
    exact h
  have hpx := hK_pos x hxK; have hpu := hK_pos u huK
  have hpv := hK_pos v hvK; have hpy := hK_pos y hyK
  -- Case split on `u → y` vs `y → u`
  rcases hT.2 u y (Ne.symm hyu_ne) with huy | hyu
  · -- Equation at `y`: `p x = p u + p v`
    have hout_y : K.filter (fun w => T.adj y w) = {x} := by
      ext w; rw [hK_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hyw⟩
        rcases hw with h | h | h | h
        · exact h
        · rw [h] at hyw; exact (hT.1 u y huy hyw).elim
        · rw [h] at hyw; exact (hT.1 v y hvy hyw).elim
        · rw [h] at hyw; exact (T.loopless y hyw).elim
      · rintro rfl; exact ⟨Or.inl rfl, hyx⟩
    have hin_y : K.filter (fun w => T.adj w y) = {u, v} := by
      ext w; rw [hK_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwy⟩
        rcases hw with h | h | h | h
        · rw [h] at hwy; exact (hT.1 y x hyx hwy).elim
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hwy; exact (T.loopless y hwy).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), huy⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvy⟩
    have heq_y : p x = p u + p v := by
      have h := hK_out_eq_in y hyK
      rw [hout_y, hin_y, Finset.sum_singleton, Finset.sum_pair (Ne.symm hvu_ne)] at h
      exact h
    rcases hT.2 u v (Ne.symm hvu_ne) with huv | hvu
    · have hout_u : K.filter (fun w => T.adj u w) = {v, y} := by
        ext w; rw [hK_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, huw⟩
          rcases hw with h | h | h | h
          · rw [h] at huw; exact (hT.1 x u hxu huw).elim
          · rw [h] at huw; exact (T.loopless u huw).elim
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), huv⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huy⟩
      have hin_u : K.filter (fun w => T.adj w u) = {x} := by
        ext w; rw [hK_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, hwu⟩
          rcases hw with h | h | h | h
          · exact h
          · rw [h] at hwu; exact (T.loopless u hwu).elim
          · rw [h] at hwu; exact (hT.1 u v huv hwu).elim
          · rw [h] at hwu; exact (hT.1 u y huy hwu).elim
        · rintro rfl; exact ⟨Or.inl rfl, hxu⟩
      have heq_u : p v + p y = p x := by
        have h := hK_out_eq_in u huK
        rw [hout_u, hin_u, Finset.sum_pair hvy_ne, Finset.sum_singleton] at h
        exact h
      linarith
    · have hin_v : K.filter (fun w => T.adj w v) = ∅ := by
        ext w; rw [hK_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        intro hw hwv
        rcases hw with h | h | h | h
        · rw [h] at hwv; exact hT.1 v x hvx hwv
        · rw [h] at hwv; exact hT.1 v u hvu hwv
        · rw [h] at hwv; exact T.loopless v hwv
        · rw [h] at hwv; exact hT.1 v y hvy hwv
      have hv_eq := hK_out_eq_in v hvK
      rw [hin_v, Finset.sum_empty] at hv_eq
      have hle : p x ≤ ∑ w ∈ K.filter (fun w => T.adj v w), p w :=
        Finset.single_le_sum (fun w _ => p.nonneg w) (Finset.mem_filter.mpr ⟨hxK, hvx⟩)
      linarith
  · -- `y → u`: equation at `y` gives `p x + p u = p v`, contradicting `p u = p v + p y`
    have hout_y : K.filter (fun w => T.adj y w) = {x, u} := by
      ext w; rw [hK_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hyw⟩
        rcases hw with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hyw; exact (hT.1 v y hvy hyw).elim
        · rw [h] at hyw; exact (T.loopless y hyw).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hyx⟩
        · exact ⟨Or.inr (Or.inl rfl), hyu⟩
    have hin_y : K.filter (fun w => T.adj w y) = {v} := by
      ext w; rw [hK_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwy⟩
        rcases hw with h | h | h | h
        · rw [h] at hwy; exact (hT.1 y x hyx hwy).elim
        · rw [h] at hwy; exact (hT.1 y u hyu hwy).elim
        · exact h
        · rw [h] at hwy; exact (T.loopless y hwy).elim
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvy⟩
    have heq_y : p x + p u = p v := by
      have h := hK_out_eq_in y hyK
      rw [hout_y, hin_y, Finset.sum_pair (Ne.symm hxu_ne), Finset.sum_singleton] at h
      exact h
    linarith

/-- **Unconditional Small-Support Set-Inclusion Theorem (`|supp(p)| ≤ 3`):**
if an equilibrium probability `p` on a tournament `T` has support size at most `3`, then for every
disjoint `(I, O)`, `p(O) > p(b^-(I)) → I ⊆ b^+(O)`. -/
theorem equilibrium_subset_bPlus_of_supp_card_le_three {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y} (hp : IsEquilibriumProb T p) (hsupp : (measureSupp p).card ≤ 3)
    {I O : Finset Y} (hDisj : Disjoint I O)
    (hP : ∑ y ∈ bMinus T I, p y < ∑ y ∈ O, p y) :
    I ⊆ bPlus T O := by
  let K := measureSupp p
  have hKne : K.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have h0 : ∀ y, p y = 0 := fun y => by
      by_contra hne
      exact Finset.notMem_empty y (hE ▸ mem_measureSupp.mpr hne)
    have hs := p.sum_eq_one
    simp [h0] at hs
  have hcard_ge1 : 1 ≤ K.card := Finset.one_le_card.mpr hKne
  have hcard_le3 : K.card ≤ 3 := hsupp
  have hne2 : K.card ≠ 2 := equilibrium_supp_card_ne_two hT hp
  have hcases : K.card = 1 ∨ K.card = 3 := by omega
  rcases hcases with hcard1 | hcard3
  · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp0 : ∀ y : Y, y ≠ y₀ → p y = 0 := fun y hne => by
      by_contra hne0
      have : y ∈ ({y₀} : Finset Y) := hy₀_eq ▸ mem_measureSupp.mpr hne0
      exact hne (Finset.mem_singleton.mp this)
    have hpy₀ : p y₀ = 1 := by
      have hs := p.sum_eq_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)] at hs
      have hrest : ∑ x ∈ Finset.univ.erase y₀, p x = 0 :=
        Finset.sum_eq_zero fun x hx => hp0 x (Finset.mem_erase.mp hx).1
      linarith
    have hsource : ∀ u : Y, u ≠ y₀ → T.adj y₀ u := by
      intro u hne
      rcases hT.2 y₀ u (Ne.symm hne) with h1 | h2
      · exact h1
      · exfalso
        have hout_ge : p y₀ ≤ ∑ z ∈ T.outN {u}, p z :=
          Finset.single_le_sum (fun z _ => p.nonneg z)
            (T.mem_outN.mpr ⟨u, Finset.mem_singleton_self u, h2⟩)
        have hin0 : ∑ z ∈ T.inN {u}, p z = 0 := by
          refine Finset.sum_eq_zero fun z hz => hp0 z ?_
          intro hzy
          rw [hzy] at hz
          exact hT.1 u y₀ h2 (by simpa [Digraph.mem_inN] using hz)
        linarith [hp u]
    have hy₀O : y₀ ∈ O := by
      by_contra hnotO
      have hO0 : ∑ y ∈ O, p y = 0 :=
        Finset.sum_eq_zero fun y hy => hp0 y (fun h => hnotO (h ▸ hy))
      have hnn : 0 ≤ ∑ y ∈ bMinus T I, p y := Finset.sum_nonneg fun y _ => p.nonneg y
      linarith
    intro u huI
    have huNotO : u ∉ O := Finset.disjoint_left.mp hDisj huI
    have hne : u ≠ y₀ := fun h => huNotO (h ▸ hy₀O)
    exact mem_bPlus.mpr ⟨huNotO, y₀, hy₀O, hsource u hne⟩
  · -- `|K| = 3`: `K = {a, b, c}` is a directed 3-cycle with `p|_K ≡ 1/3`
    obtain ⟨a, b, c, hab, hac, hbc, hK_eq⟩ := Finset.card_eq_three.mp hcard3
    have hK_pos : ∀ v ∈ K, 0 < p v := fun v hv =>
      lt_of_le_of_ne (p.nonneg v) (Ne.symm (mem_measureSupp.mp hv))
    have hsum_K : ∀ S : Finset Y, ∑ y ∈ S, p y = ∑ y ∈ S ∩ K, p y := fun S => by
      rw [← Finset.sum_filter_of_ne (p := fun y => p y ≠ 0) (fun _ _ h => h)]
      congr 1; ext y; simp [K]
    have hK_deg : ∀ v ∈ K,
        ∑ u ∈ K.filter (fun u => T.adj v u), p u = ∑ u ∈ K.filter (fun u => T.adj u v), p u := by
      intro v hv
      have h1 : ∑ u ∈ T.outN {v}, p u = ∑ u ∈ K.filter (fun u => T.adj v u), p u := by
        rw [hsum_K]; congr 1; ext u; simp [Digraph.mem_outN, and_comm]
      have h2 : ∑ u ∈ T.inN {v}, p u = ∑ u ∈ K.filter (fun u => T.adj u v), p u := by
        rw [hsum_K]; congr 1; ext u; simp [Digraph.mem_inN, and_comm]
      rw [← h1, ← h2]
      exact equilibriumProb_eq_on_supp hp (hK_pos v hv)
    -- Every `v ∈ K` beats exact 1 vertex in `K` and loses to exact 1 vertex in `K`, and all 3 weights equal `1/3`
    have haK : a ∈ K := hK_eq ▸ by simp
    have hbK : b ∈ K := hK_eq ▸ by simp
    have hcK : c ∈ K := hK_eq ▸ by simp
    have hpa := hK_pos a haK; have hpb := hK_pos b hbK; have hpc := hK_pos c hcK
    have hK_one_out : ∀ v ∈ K, (K.filter (fun u => T.adj v u)).card = 1 ∧
        (K.filter (fun u => T.adj u v)).card = 1 := by
      intro v hv
      have hun : K.filter (fun u => T.adj v u) ∪ K.filter (fun u => T.adj u v) = K.erase v := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨huK, hvu⟩ | ⟨huK, huv⟩)
          · exact ⟨fun h => T.loopless v (h ▸ hvu), huK⟩
          · exact ⟨fun h => T.loopless v (h ▸ huv), huK⟩
        · rintro ⟨hne, huK⟩
          rcases hT.2 v u (Ne.symm hne) with h1 | h2
          · exact Or.inl ⟨huK, h1⟩
          · exact Or.inr ⟨huK, h2⟩
      have hdj : Disjoint (K.filter (fun u => T.adj v u)) (K.filter (fun u => T.adj u v)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hT.1 v u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
      have hsum2 : (K.filter (fun u => T.adj v u)).card + (K.filter (fun u => T.adj u v)).card = 2 := by
        rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_erase_of_mem hv, hcard3]
      have hne0_out : (K.filter (fun u => T.adj v u)).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        have hEq := hK_deg v hv
        rw [hE, Finset.sum_empty] at hEq
        have hin2 : (K.filter (fun u => T.adj u v)).card = 2 := by
          rw [hE, Finset.card_empty] at hsum2; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (fun u => T.adj u v)).card)
        have hle := Finset.single_le_sum (fun z _ => p.nonneg z) hu
        linarith [hK_pos u (Finset.mem_filter.mp hu).1]
      have hne0_in : (K.filter (fun u => T.adj u v)).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        have hEq := hK_deg v hv
        rw [hE, Finset.sum_empty] at hEq
        obtain ⟨u, hu⟩ := hne0_out
        have hle := Finset.single_le_sum (fun z _ => p.nonneg z) hu
        linarith [hK_pos u (Finset.mem_filter.mp hu).1]
      have h1 := Finset.one_le_card.mpr hne0_out
      have h2 := Finset.one_le_card.mpr hne0_in
      omega
    have hp_const : ∀ v ∈ K, p v = (1 : ℝ) / 3 := by
      have hp_eq_pair : ∀ v ∈ K, ∀ u ∈ K, ∀ w ∈ K, T.adj v u → T.adj w v → p u = p w := by
        intro v hv u hu w hw hvu hwv
        have h1 : K.filter (fun z => T.adj v z) = {u} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hK_one_out v hv).1
          have huM : u ∈ ({z} : Finset Y) := hz ▸ Finset.mem_filter.mpr ⟨hu, hvu⟩
          rw [← Finset.mem_singleton.mp huM] at hz; exact hz
        have h2 : K.filter (fun z => T.adj z v) = {w} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hK_one_out v hv).2
          have hwM : w ∈ ({z} : Finset Y) := hz ▸ Finset.mem_filter.mpr ⟨hw, hwv⟩
          rw [← Finset.mem_singleton.mp hwM] at hz; exact hz
        have hdeg := hK_deg v hv
        rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton] at hdeg
        exact hdeg
      have heq_ab : p a = p b ∧ p b = p c := by
        rcases hT.2 a b hab with h1 | h1
        · -- `a → b`; since `a` has out-deg 1 in `K`, `c → a`, and since `b` has in-deg 1, `b → c`
          have hca : T.adj c a := by
            rcases hT.2 a c hac with hac' | hca'
            · exfalso
              have hsub : ({b, c} : Finset Y) ⊆ K.filter (fun z => T.adj a z) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨hbK, h1⟩
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hcK, hac'⟩
              have hc2 := Finset.card_le_card hsub
              rw [Finset.card_pair hbc, (hK_one_out a haK).1] at hc2
              omega
            · exact hca'
          have hbc' : T.adj b c := by
            rcases hT.2 b c hbc with hbc' | hcb'
            · exact hbc'
            · exfalso
              have hsub : ({a, c} : Finset Y) ⊆ K.filter (fun z => T.adj z b) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨haK, h1⟩
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hcK, hcb'⟩
              have hc2 := Finset.card_le_card hsub
              rw [Finset.card_pair hac, (hK_one_out b hbK).2] at hc2
              omega
          exact ⟨hp_eq_pair c hcK a haK b hbK hca hbc',
            hp_eq_pair a haK b hbK c hcK h1 hca⟩
        · have hac' : T.adj a c := by
            rcases hT.2 a c hac with hac' | hca'
            · exact hac'
            · exfalso
              have hsub : ({b, c} : Finset Y) ⊆ K.filter (fun z => T.adj z a) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨hbK, h1⟩
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hcK, hca'⟩
              have hc2 := Finset.card_le_card hsub
              rw [Finset.card_pair hbc, (hK_one_out a haK).2] at hc2
              omega
          have hcb' : T.adj c b := by
            rcases hT.2 c b (Ne.symm hbc) with hcb' | hbc'
            · exact hcb'
            · exfalso
              have hsub : ({a, c} : Finset Y) ⊆ K.filter (fun z => T.adj b z) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨haK, h1⟩
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hcK, hbc'⟩
              have hc2 := Finset.card_le_card hsub
              rw [Finset.card_pair hac, (hK_one_out b hbK).1] at hc2
              omega
          exact ⟨(hp_eq_pair c hcK b hbK a haK hcb' hac').symm,
            (hp_eq_pair a haK c hcK b hbK hac' h1).symm⟩
      have htot : p a + p b + p c = 1 := by
        have hs : ∑ y ∈ K, p y = 1 := by
          have := hsum_K Finset.univ
          rw [Finset.univ_inter, p.sum_eq_one] at this
          exact this.symm
        rw [hK_eq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs
        linarith
      intro v hv
      rw [hK_eq] at hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · linarith
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · linarith
        · rw [Finset.mem_singleton.mp hv'']; linarith
    have hsum_card : ∀ S : Finset Y, ∑ y ∈ S, p y = ((S ∩ K).card : ℝ) / 3 := fun S => by
      rw [hsum_K]
      calc ∑ y ∈ S ∩ K, p y = ∑ _y ∈ S ∩ K, ((1 : ℝ) / 3) :=
            Finset.sum_congr rfl fun y hy => hp_const y (Finset.mem_inter.mp hy).2
        _ = ((S ∩ K).card : ℝ) / 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_lt : (bMinus T I ∩ K).card < (O ∩ K).card := by
      rw [hsum_card, hsum_card] at hP
      have hreal : ((bMinus T I ∩ K).card : ℝ) < ((O ∩ K).card : ℝ) := by linarith
      exact_mod_cast hreal
    -- Every vertex `u : Y` beats at most `1` vertex of `K`
    have hout_le1 : ∀ u : Y, (K.filter (fun v => T.adj u v)).card ≤ 1 := by
      intro u
      by_cases huK : u ∈ K
      · exact le_of_eq (hK_one_out u huK).1
      · have hle := hp u
        rw [hsum_card, hsum_card] at hle
        have h1 : (T.outN {u} ∩ K).card ≤ (T.inN {u} ∩ K).card := by
          have : ((T.outN {u} ∩ K).card : ℝ) ≤ ((T.inN {u} ∩ K).card : ℝ) := by linarith
          exact_mod_cast this
        have h2 : (T.outN {u} ∩ K).card + (T.inN {u} ∩ K).card = 3 := by
          have hun : (T.outN {u} ∩ K) ∪ (T.inN {u} ∩ K) = K := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Digraph.mem_outN, Digraph.mem_inN,
              Finset.mem_singleton, exists_eq_left]
            constructor
            · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
            · intro hz
              have hne : u ≠ z := fun h => huK (h ▸ hz)
              rcases hT.2 u z hne with h | h
              · exact Or.inl ⟨h, hz⟩
              · exact Or.inr ⟨h, hz⟩
          have hdj : Disjoint (T.outN {u} ∩ K) (T.inN {u} ∩ K) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact hT.1 u z (by simpa [Digraph.mem_outN] using (Finset.mem_inter.mp hz1).1)
              (by simpa [Digraph.mem_inN] using (Finset.mem_inter.mp hz2).1)
          rw [← Finset.card_union_of_disjoint hdj, hun, hcard3]
        have heq : K.filter (fun v => T.adj u v) = T.outN {u} ∩ K := by
          ext z; simp [Digraph.mem_outN, and_comm]
        rw [heq]
        omega
    -- Now prove `I ⊆ bPlus T O` by contradiction
    intro u huI
    by_contra huNotBp
    have huBeatsO : ∀ o ∈ O, T.adj u o := by
      intro o ho
      have huNotO : u ∉ O := Finset.disjoint_left.mp hDisj huI
      have hne : u ≠ o := fun h => huNotO (h ▸ ho)
      rcases hT.2 u o hne with h1 | h2
      · exact h1
      · exact (huNotBp (mem_bPlus.mpr ⟨huNotO, o, ho, h2⟩)).elim
    have hOK_sub : O ∩ K ⊆ K.filter (fun v => T.adj u v) := fun o ho =>
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ho).2, huBeatsO o (Finset.mem_inter.mp ho).1⟩
    have hOK_le1 : (O ∩ K).card ≤ 1 := le_trans (Finset.card_le_card hOK_sub) (hout_le1 u)
    have hOK_eq1 : (O ∩ K).card = 1 := by omega
    have hBmK_eq0 : bMinus T I ∩ K = ∅ := Finset.card_eq_zero.mp (by omega)
    have hin_sub_I : K.filter (fun v => T.adj v u) ⊆ I ∩ K := by
      intro v hv
      have hvK : v ∈ K := (Finset.mem_filter.mp hv).1
      have hvu : T.adj v u := (Finset.mem_filter.mp hv).2
      refine Finset.mem_inter.mpr ⟨?_, hvK⟩
      by_contra hvNotI
      have hvBm : v ∈ bMinus T I ∩ K :=
        Finset.mem_inter.mpr ⟨mem_bMinus.mpr ⟨hvNotI, u, huI, hvu⟩, hvK⟩
      rw [hBmK_eq0] at hvBm
      exact Finset.notMem_empty v hvBm
    have hIK_ge2 : 2 ≤ (I ∩ K).card := by
      by_cases huK : u ∈ K
      · have hin1 := (hK_one_out u huK).2
        have hu_not_in : u ∉ K.filter (fun v => T.adj v u) := by
          simp [T.loopless u]
        have hsub : insert u (K.filter (fun v => T.adj v u)) ⊆ I ∩ K :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨huI, huK⟩, hin_sub_I⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_not_in, hin1] at hc
        exact hc
      · have htot : (K.filter (fun v => T.adj u v)).card +
            (K.filter (fun v => T.adj v u)).card = 3 := by
          have hun : K.filter (fun v => T.adj u v) ∪ K.filter (fun v => T.adj v u) = K := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
            · intro hv
              rcases hT.2 u v (fun h => huK (h ▸ hv)) with h1 | h2
              · exact Or.inl ⟨hv, h1⟩
              · exact Or.inr ⟨hv, h2⟩
          have hdj : Disjoint (K.filter (fun v => T.adj u v)) (K.filter (fun v => T.adj v u)) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact hT.1 u v (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
          rw [← Finset.card_union_of_disjoint hdj, hun, hcard3]
        have hin_ge2 : 2 ≤ (K.filter (fun v => T.adj v u)).card := by
          have := hout_le1 u; omega
        exact le_trans hin_ge2 (Finset.card_le_card hin_sub_I)
    -- Now `O ∩ K = {o}` and `(I ∩ K) ⊔ {o} = K`, so `o`'s out-neighbor in `K` lies in `I`, contradiction!
    obtain ⟨o, hoEq⟩ := Finset.card_eq_one.mp hOK_eq1
    have hoOK : o ∈ O ∩ K := hoEq ▸ Finset.mem_singleton_self o
    have hoO : o ∈ O := (Finset.mem_inter.mp hoOK).1
    have hoK : o ∈ K := (Finset.mem_inter.mp hoOK).2
    have hdj_IOK : Disjoint (I ∩ K) (O ∩ K) := hDisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hun_K : (I ∩ K) ∪ (O ∩ K) = K := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      · rw [Finset.card_union_of_disjoint hdj_IOK, hOK_eq1, hcard3]; omega
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp (hK_one_out o hoK).1
    have hvMem : v ∈ K.filter (fun z => T.adj o z) := hvEq ▸ Finset.mem_singleton_self v
    have hvK : v ∈ K := (Finset.mem_filter.mp hvMem).1
    have hov : T.adj o v := (Finset.mem_filter.mp hvMem).2
    have hvNotO : v ∉ O ∩ K := by
      rw [hoEq, Finset.mem_singleton]
      exact fun h => T.loopless o (h ▸ hov)
    have hvIK : v ∈ I ∩ K := by
      have : v ∈ (I ∩ K) ∪ (O ∩ K) := hun_K.symm ▸ hvK
      exact (Finset.mem_union.mp this).resolve_right hvNotO
    have hoNotI : o ∉ I := Finset.disjoint_right.mp hDisj hoO
    have hoBm : o ∈ bMinus T I ∩ K :=
      Finset.mem_inter.mpr ⟨mem_bMinus.mpr ⟨hoNotI, v, (Finset.mem_inter.mp hvIK).1, hov⟩, hoK⟩
    rw [hBmK_eq0] at hoBm
    exact Finset.notMem_empty o hoBm

private lemma regular_five_equilibrium_const {T : Digraph Y} (hT : IsTournament T)
    (hY5 : Fintype.card Y = 5) {p : Simplex Y} (hp : IsEquilibriumProb T p)
    (hpos : ∀ v : Y, 0 < p v) (hreg : ∀ v : Y, (T.outN {v}).card = 2) :
    ∀ t : Y, p t = (1 : ℝ) / 5 := by
  have : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  let u₀ : Y := Classical.arbitrary Y
  have hin2 : ∀ v : Y, (T.inN {v}).card = 2 := by
    intro v
    have hun : T.outN {v} ∪ T.inN {v} = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_union, Digraph.mem_outN, Digraph.mem_inN, Finset.mem_singleton,
        exists_eq_left, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (h | h) <;> exact fun heq => T.loopless v (heq ▸ h)
      · intro hne; exact hT.2 v w (Ne.symm hne)
    have hdj : Disjoint (T.outN {v}) (T.inN {v}) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hT.1 v w (by simpa [Digraph.mem_outN] using hw1)
        (by simpa [Digraph.mem_inN] using hw2)
    have h4 : (T.outN {v}).card + (T.inN {v}).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hY5]
    have := hreg v; omega
  obtain ⟨x₀, y₀, hxy_ne, hout_v⟩ := Finset.card_eq_two.mp (hreg u₀)
  have hord1 : ∃ x y : Y, x ≠ y ∧ T.outN {u₀} = {x, y} ∧ T.adj x y := by
    rcases hT.2 x₀ y₀ hxy_ne with h | h
    · exact ⟨x₀, y₀, hxy_ne, hout_v, h⟩
    · exact ⟨y₀, x₀, Ne.symm hxy_ne, by rw [hout_v, Finset.pair_comm], h⟩
  obtain ⟨x, y, hxy_ne, hout_u₀, hxy⟩ := hord1
  obtain ⟨z₀, w₀, hzw_ne, hin_v⟩ := Finset.card_eq_two.mp (hin2 u₀)
  have hord2 : ∃ z w : Y, z ≠ w ∧ T.inN {u₀} = {z, w} ∧ T.adj z w := by
    rcases hT.2 z₀ w₀ hzw_ne with h | h
    · exact ⟨z₀, w₀, hzw_ne, hin_v, h⟩
    · exact ⟨w₀, z₀, Ne.symm hzw_ne, by rw [hin_v, Finset.pair_comm], h⟩
  obtain ⟨z, w, hzw_ne, hin_u₀, hzw⟩ := hord2
  have hux : T.adj u₀ x := by simpa [Digraph.mem_outN] using (hout_u₀ ▸ by simp : x ∈ T.outN {u₀})
  have huy : T.adj u₀ y := by simpa [Digraph.mem_outN] using (hout_u₀ ▸ by simp : y ∈ T.outN {u₀})
  have hzu : T.adj z u₀ := by simpa [Digraph.mem_inN] using (hin_u₀ ▸ by simp : z ∈ T.inN {u₀})
  have hwu : T.adj w u₀ := by simpa [Digraph.mem_inN] using (hin_u₀ ▸ by simp : w ∈ T.inN {u₀})
  have hne_ux : u₀ ≠ x := fun h => T.loopless u₀ (h ▸ hux)
  have hne_uy : u₀ ≠ y := fun h => T.loopless u₀ (h ▸ huy)
  have hne_uz : u₀ ≠ z := fun h => T.loopless u₀ (h ▸ hzu)
  have hne_uw : u₀ ≠ w := fun h => T.loopless u₀ (h ▸ hwu)
  have hne_xz : x ≠ z := fun h => hT.1 u₀ x hux (h ▸ hzu)
  have hne_xw : x ≠ w := fun h => hT.1 u₀ x hux (h ▸ hwu)
  have hne_yz : y ≠ z := fun h => hT.1 u₀ y huy (h ▸ hzu)
  have hne_yw : y ≠ w := fun h => hT.1 u₀ y huy (h ▸ hwu)
  have huniv5 : (Finset.univ : Finset Y) = {u₀, x, y, z, w} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases htu : t = u₀
    · exact Or.inl htu
    · rcases hT.2 u₀ t (Ne.symm htu) with h1 | h2
      · have ht : t ∈ ({x, y} : Finset Y) := hout_u₀ ▸ T.mem_outN.mpr ⟨u₀, Finset.mem_singleton_self _, h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; tauto
      · have ht : t ∈ ({z, w} : Finset Y) := hin_u₀ ▸ T.mem_inN.mpr ⟨u₀, Finset.mem_singleton_self _, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; tauto
  have hin_y : T.inN {y} = {u₀, x} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_inN.mpr ⟨y, Finset.mem_singleton_self _, huy⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_inN.mpr ⟨y, Finset.mem_singleton_self _, hxy⟩
    · rw [hin2 y, Finset.card_pair hne_ux]
  have hyz : T.adj y z := by
    rcases hT.2 y z hne_yz with h | h
    · exact h
    · have : z ∈ ({u₀, x} : Finset Y) := hin_y ▸ T.mem_inN.mpr ⟨y, Finset.mem_singleton_self _, h⟩
      simp [hne_uz.symm, hne_xz.symm] at this
  have hyw : T.adj y w := by
    rcases hT.2 y w hne_yw with h | h
    · exact h
    · have : w ∈ ({u₀, x} : Finset Y) := hin_y ▸ T.mem_inN.mpr ⟨y, Finset.mem_singleton_self _, h⟩
      simp [hne_uw.symm, hne_xw.symm] at this
  have hout_y : T.outN {y} = {z, w} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_outN.mpr ⟨y, Finset.mem_singleton_self _, hyz⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_outN.mpr ⟨y, Finset.mem_singleton_self _, hyw⟩
    · rw [hreg y, Finset.card_pair hzw_ne]
  have hin_w : T.inN {w} = {y, z} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_inN.mpr ⟨w, Finset.mem_singleton_self _, hyw⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_inN.mpr ⟨w, Finset.mem_singleton_self _, hzw⟩
    · rw [hin2 w, Finset.card_pair hne_yz]
  have hwx : T.adj w x := by
    rcases hT.2 w x hne_xw.symm with h | h
    · exact h
    · have : x ∈ ({y, z} : Finset Y) := hin_w ▸ T.mem_inN.mpr ⟨w, Finset.mem_singleton_self _, h⟩
      simp [hxy_ne, hne_xz] at this
  have hout_w : T.outN {w} = {u₀, x} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_outN.mpr ⟨w, Finset.mem_singleton_self _, hwu⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_outN.mpr ⟨w, Finset.mem_singleton_self _, hwx⟩
    · rw [hreg w, Finset.card_pair hne_ux]
  have hin_x : T.inN {x} = {u₀, w} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_inN.mpr ⟨x, Finset.mem_singleton_self _, hux⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_inN.mpr ⟨x, Finset.mem_singleton_self _, hwx⟩
    · rw [hin2 x, Finset.card_pair hne_uw]
  have hxz : T.adj x z := by
    rcases hT.2 x z hne_xz with h | h
    · exact h
    · have : z ∈ ({u₀, w} : Finset Y) := hin_x ▸ T.mem_inN.mpr ⟨x, Finset.mem_singleton_self _, h⟩
      simp [hne_uz.symm, hzw_ne] at this
  have hout_x : T.outN {x} = {y, z} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_outN.mpr ⟨x, Finset.mem_singleton_self _, hxy⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_outN.mpr ⟨x, Finset.mem_singleton_self _, hxz⟩
    · rw [hreg x, Finset.card_pair hne_yz]
  have hin_z : T.inN {z} = {x, y} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_inN.mpr ⟨z, Finset.mem_singleton_self _, hxz⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_inN.mpr ⟨z, Finset.mem_singleton_self _, hyz⟩
    · rw [hin2 z, Finset.card_pair hxy_ne]
  have hout_z : T.outN {z} = {u₀, w} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact T.mem_outN.mpr ⟨z, Finset.mem_singleton_self _, hzu⟩
      · rw [Finset.mem_singleton.mp ht']; exact T.mem_outN.mpr ⟨z, Finset.mem_singleton_self _, hzw⟩
    · rw [hreg z, Finset.card_pair hne_uw]
  have eq1 : p x + p y = p z + p w := by
    have h := equilibriumProb_eq_on_supp hp (hpos u₀)
    rw [hout_u₀, hin_u₀, Finset.sum_pair hxy_ne, Finset.sum_pair hzw_ne] at h; exact h
  have eq2 : p y + p z = p u₀ + p w := by
    have h := equilibriumProb_eq_on_supp hp (hpos x)
    rw [hout_x, hin_x, Finset.sum_pair hne_yz, Finset.sum_pair hne_uw] at h; exact h
  have eq3 : p z + p w = p u₀ + p x := by
    have h := equilibriumProb_eq_on_supp hp (hpos y)
    rw [hout_y, hin_y, Finset.sum_pair hzw_ne, Finset.sum_pair hne_ux] at h; exact h
  have eq4 : p u₀ + p w = p x + p y := by
    have h := equilibriumProb_eq_on_supp hp (hpos z)
    rw [hout_z, hin_z, Finset.sum_pair hne_uw, Finset.sum_pair hxy_ne] at h; exact h
  have eq5 : p u₀ + p x = p y + p z := by
    have h := equilibriumProb_eq_on_supp hp (hpos w)
    rw [hout_w, hin_w, Finset.sum_pair hne_ux, Finset.sum_pair hne_yz] at h; exact h
  have htot : p u₀ + p x + p y + p z + p w = 1 := by
    have hs := p.sum_eq_one
    rw [huniv5,
      Finset.sum_insert (by simp [hne_ux, hne_uy, hne_uz, hne_uw]),
      Finset.sum_insert (by simp [hxy_ne, hne_xz, hne_xw]),
      Finset.sum_insert (by simp [hne_yz, hne_yw]),
      Finset.sum_pair hzw_ne] at hs
    linarith
  intro t
  have ht : t ∈ ({u₀, x, y, z, w} : Finset Y) := huniv5 ▸ Finset.mem_univ t
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> linarith

private lemma nonregular_five_equilibrium_structure {T : Digraph Y} (hT : IsTournament T)
    (hY5 : Fintype.card Y = 5) {p : Simplex Y} (hp : IsEquilibriumProb T p)
    (hpos : ∀ v : Y, 0 < p v)
    (hd_bounds : ∀ v : Y, 1 ≤ (T.outN {v}).card ∧ (T.outN {v}).card ≤ 3)
    (hsum_deg : ∑ v : Y, (T.outN {v}).card = 10)
    (hnonreg : ¬ ∀ v : Y, (T.outN {v}).card = 2) :
    ∃ a b : Y, a ≠ b ∧ T.adj b a ∧ p a = (1 : ℝ) / 3 ∧ p b = (1 : ℝ) / 3 ∧
      (∀ t ∈ (Finset.univ.erase b).erase a, T.adj a t) ∧
      (∀ t ∈ (Finset.univ.erase b).erase a, T.adj t b) ∧
      (∀ t ∈ (Finset.univ.erase b).erase a, p t = (1 : ℝ) / 9) ∧
      (∀ t ∈ (Finset.univ.erase b).erase a,
        (((Finset.univ.erase b).erase a).filter (fun z => T.adj t z)).card = 1 ∧
        (((Finset.univ.erase b).erase a).filter (fun z => T.adj z t)).card = 1) := by
  have hex_b : ∃ b : Y, (T.outN {b}).card = 1 := by
    by_contra hno
    push Not at hno
    have hge2 : ∀ v : Y, 2 ≤ (T.outN {v}).card := fun v => by
      have := (hd_bounds v).1; have := hno v; omega
    push Not at hnonreg
    obtain ⟨v₀, hv₀⟩ := hnonreg
    have hgt2 : 2 < (T.outN {v₀}).card := by have := hge2 v₀; omega
    have hlt : 10 < ∑ v : Y, (T.outN {v}).card := by
      calc 10 = ∑ _v : Y, 2 := by rw [Finset.sum_const, Finset.card_univ, hY5]; rfl
        _ < ∑ v : Y, (T.outN {v}).card :=
          Finset.sum_lt_sum (fun v _ => hge2 v) ⟨v₀, Finset.mem_univ v₀, hgt2⟩
    omega
  obtain ⟨b, hb1⟩ := hex_b
  obtain ⟨a, ha_out⟩ := Finset.card_eq_one.mp hb1
  have hba : T.adj b a := by
    simpa [Digraph.mem_outN] using (ha_out ▸ Finset.mem_singleton_self a : a ∈ T.outN {b})
  have hab_ne : a ≠ b := fun h => T.loopless b (h ▸ hba)
  let C : Finset Y := (Finset.univ.erase b).erase a
  have hC_card : C.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hY5]
  have hin_b : T.inN {b} = C := by
    ext t
    simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, C, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · intro htb
      exact ⟨fun h => hT.1 b a hba (h ▸ htb), fun h => T.loopless b (h ▸ htb)⟩
    · rintro ⟨hta, htb⟩
      rcases hT.2 b t (Ne.symm htb) with hbt | htb'
      · have : t ∈ ({a} : Finset Y) := ha_out ▸ T.mem_outN.mpr ⟨b, Finset.mem_singleton_self _, hbt⟩
        exact (hta (Finset.mem_singleton.mp this)).elim
      · exact htb'
  have hC_beats_b : ∀ t ∈ C, T.adj t b := fun t ht => by
    simpa [Digraph.mem_inN] using (hin_b.symm ▸ ht : t ∈ T.inN {b})
  have heq_b : p a = ∑ t ∈ C, p t := by
    have h := equilibriumProb_eq_on_supp hp (hpos b)
    rw [ha_out, hin_b, Finset.sum_singleton] at h; exact h
  have ha_beats_C : ∀ t ∈ C, T.adj a t := by
    intro t ht
    have hta_ne : t ≠ a := (Finset.mem_erase.mp ht).1
    have htb : T.adj t b := hC_beats_b t ht
    rcases hT.2 a t (Ne.symm hta_ne) with hat | hta
    · exact hat
    · exfalso
      have hout_sub : ({a, b} : Finset Y) ⊆ T.outN {t} := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact T.mem_outN.mpr ⟨t, Finset.mem_singleton_self _, hta⟩
        · rw [Finset.mem_singleton.mp hz']; exact T.mem_outN.mpr ⟨t, Finset.mem_singleton_self _, htb⟩
      have hin_sub : T.inN {t} ⊆ C.erase t := by
        intro z hz
        have hzt : T.adj z t := by simpa [Digraph.mem_inN] using hz
        refine Finset.mem_erase.mpr ⟨fun h => T.loopless t (h ▸ hzt),
          Finset.mem_erase.mpr ⟨fun h => hT.1 t a hta (h ▸ hzt),
          Finset.mem_erase.mpr ⟨fun h => hT.1 t b htb (h ▸ hzt), Finset.mem_univ z⟩⟩⟩
      have h1 : p a + p b ≤ ∑ z ∈ T.outN {t}, p z := by
        rw [← Finset.sum_pair hab_ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg hout_sub (fun z _ _ => p.nonneg z)
      have h2 : ∑ z ∈ T.inN {t}, p z ≤ (∑ z ∈ C, p z) - p t := by
        have := Finset.sum_le_sum_of_subset_of_nonneg hin_sub (fun z _ _ => p.nonneg z)
        rwa [Finset.sum_erase_eq_sub ht] at this
      linarith [equilibriumProb_eq_on_supp hp (hpos t), hpos b, hpos t]
  have hout_a : T.outN {a} = C := by
    ext t
    simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
    constructor
    · intro hat
      exact Finset.mem_erase.mpr ⟨fun h => T.loopless a (h ▸ hat),
        Finset.mem_erase.mpr ⟨fun h => hT.1 b a hba (h ▸ hat), Finset.mem_univ t⟩⟩
    · exact ha_beats_C t
  have hin_a : T.inN {a} = {b} := by
    ext t
    simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left]
    constructor
    · intro hta
      by_contra htb
      have htC : t ∈ C := Finset.mem_erase.mpr
        ⟨fun h => T.loopless a (h ▸ hta), Finset.mem_erase.mpr ⟨htb, Finset.mem_univ t⟩⟩
      exact hT.1 a t (ha_beats_C t htC) hta
    · rintro rfl; exact hba
  have hpb_eq_pa : p b = p a := by
    have h := equilibriumProb_eq_on_supp hp (hpos a)
    rw [hout_a, hin_a, Finset.sum_singleton] at h; linarith
  have hC_bal : ∀ t ∈ C,
      ∑ z ∈ C.filter (fun z => T.adj t z), p z = ∑ z ∈ C.filter (fun z => T.adj z t), p z := by
    intro t ht
    have htb : T.adj t b := hC_beats_b t ht
    have hat : T.adj a t := ha_beats_C t ht
    have hout_t : T.outN {t} = insert b (C.filter (fun z => T.adj t z)) := by
      ext z
      simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, Finset.mem_insert,
        Finset.mem_filter]
      constructor
      · intro htz
        by_cases hzb : z = b
        · exact Or.inl hzb
        · refine Or.inr ⟨Finset.mem_erase.mpr ⟨fun h => hT.1 a t hat (h ▸ htz),
            Finset.mem_erase.mpr ⟨hzb, Finset.mem_univ z⟩⟩, htz⟩
      · rintro (rfl | ⟨_, htz⟩)
        · exact htb
        · exact htz
    have hin_t : T.inN {t} = insert a (C.filter (fun z => T.adj z t)) := by
      ext z
      simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, Finset.mem_insert,
        Finset.mem_filter]
      constructor
      · intro hzt
        by_cases hza : z = a
        · exact Or.inl hza
        · refine Or.inr ⟨Finset.mem_erase.mpr ⟨hza,
            Finset.mem_erase.mpr ⟨fun h => hT.1 t b htb (h ▸ hzt), Finset.mem_univ z⟩⟩, hzt⟩
      · rintro (rfl | ⟨_, hzt⟩)
        · exact hat
        · exact hzt
    have hb_not : b ∉ C.filter (fun z => T.adj t z) := by simp [C]
    have ha_not : a ∉ C.filter (fun z => T.adj z t) := by simp [C]
    have heq := equilibriumProb_eq_on_supp hp (hpos t)
    rw [hout_t, hin_t, Finset.sum_insert hb_not, Finset.sum_insert ha_not] at heq
    linarith
  have hC_deg1 : ∀ t ∈ C,
      (C.filter (fun z => T.adj t z)).card = 1 ∧ (C.filter (fun z => T.adj z t)).card = 1 := by
    intro t ht
    have hun : C.filter (fun z => T.adj t z) ∪ C.filter (fun z => T.adj z t) = C.erase t := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩) <;> exact ⟨fun heq => T.loopless t (heq ▸ h), hz⟩
      · rintro ⟨hne, hz⟩
        rcases hT.2 t z (Ne.symm hne) with h1 | h2
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h2⟩
    have hdj : Disjoint (C.filter (fun z => T.adj t z)) (C.filter (fun z => T.adj z t)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2; exact hT.1 t z (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h2 : (C.filter (fun z => T.adj t z)).card + (C.filter (fun z => T.adj z t)).card = 2 := by
      rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_erase_of_mem ht, hC_card]
    have ho_ne : (C.filter (fun z => T.adj t z)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hbal := hC_bal t ht
      rw [hE, Finset.sum_empty] at hbal
      have hi2 : (C.filter (fun z => T.adj z t)).card = 2 := by rw [hE, Finset.card_empty] at h2; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter (fun z => T.adj z t)).card)
      linarith [Finset.single_le_sum (fun w _ => p.nonneg w) hz, hpos z]
    have hi_ne : (C.filter (fun z => T.adj z t)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hbal := hC_bal t ht
      rw [hE, Finset.sum_empty] at hbal
      obtain ⟨z, hz⟩ := ho_ne
      linarith [Finset.single_le_sum (fun w _ => p.nonneg w) hz, hpos z]
    have h1' := Finset.one_le_card.mpr ho_ne
    have h2' := Finset.one_le_card.mpr hi_ne
    omega
  have hC_p : ∀ t ∈ C, p t = (1 : ℝ) / 9 := by
    obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, hC_eq⟩ := Finset.card_eq_three.mp hC_card
    have hxC : x ∈ C := hC_eq ▸ by simp
    have hyC : y ∈ C := hC_eq ▸ by simp
    have hzC : z ∈ C := hC_eq ▸ by simp
    have hbal_eq : ∀ t ∈ C, ∀ u ∈ C, ∀ w ∈ C, T.adj t u → T.adj w t → p u = p w := by
      intro t ht u hu w hw htu hwt
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp (hC_deg1 t ht).1
      obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (hC_deg1 t ht).2
      have hu_eq : u = u' := Finset.mem_singleton.mp (hu' ▸ Finset.mem_filter.mpr ⟨hu, htu⟩)
      have hw_eq : w = w' := Finset.mem_singleton.mp (hw' ▸ Finset.mem_filter.mpr ⟨hw, hwt⟩)
      have h := hC_bal t ht
      rw [hu', hw', Finset.sum_singleton, Finset.sum_singleton, ← hu_eq, ← hw_eq] at h
      exact h
    have hpeq : p x = p y ∧ p y = p z := by
      rcases hT.2 x y hxy_ne with h1 | h1
      · have hzx : T.adj z x := by
          rcases hT.2 x z hxz_ne with hxz | hzx
          · exfalso
            have hsub : ({y, z} : Finset Y) ⊆ C.filter (fun w => T.adj x w) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_filter.mpr ⟨hyC, h1⟩
              · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hzC, hxz⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hyz_ne, (hC_deg1 x hxC).1] at hc; omega
          · exact hzx
        have hyz : T.adj y z := by
          rcases hT.2 y z hyz_ne with hyz | hzy
          · exact hyz
          · exfalso
            have hsub : ({x, z} : Finset Y) ⊆ C.filter (fun w => T.adj w y) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_filter.mpr ⟨hxC, h1⟩
              · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hzC, hzy⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hxz_ne, (hC_deg1 y hyC).2] at hc; omega
        exact ⟨hbal_eq z hzC x hxC y hyC hzx hyz, hbal_eq x hxC y hyC z hzC h1 hzx⟩
      · have hxz : T.adj x z := by
          rcases hT.2 x z hxz_ne with hxz | hzx
          · exact hxz
          · exfalso
            have hsub : ({y, z} : Finset Y) ⊆ C.filter (fun w => T.adj w x) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_filter.mpr ⟨hyC, h1⟩
              · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hzC, hzx⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hyz_ne, (hC_deg1 x hxC).2] at hc; omega
        have hzy : T.adj z y := by
          rcases hT.2 z y (Ne.symm hyz_ne) with hzy | hyz
          · exact hzy
          · exfalso
            have hsub : ({x, z} : Finset Y) ⊆ C.filter (fun w => T.adj y w) := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_filter.mpr ⟨hxC, h1⟩
              · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hzC, hyz⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hxz_ne, (hC_deg1 y hyC).1] at hc; omega
        exact ⟨(hbal_eq z hzC y hyC x hxC hzy hxz).symm, (hbal_eq x hxC z hzC y hyC hxz h1).symm⟩
    have htot : p a + p b + (∑ t ∈ C, p t) = 1 := by
      have hs := p.sum_eq_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩)] at hs
      linarith
    have hCsum : ∑ t ∈ C, p t = p x + p y + p z := by
      rw [hC_eq, Finset.sum_insert (by simp [hxy_ne, hxz_ne]), Finset.sum_pair hyz_ne]; ring
    intro t ht
    rw [hC_eq] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · linarith
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · linarith
      · rw [Finset.mem_singleton.mp ht'']; linarith
  have hpa_val : p a = (1 : ℝ) / 3 := by
    have hCs : ∑ t ∈ C, p t = (1 : ℝ) / 3 := by
      calc ∑ t ∈ C, p t = ∑ _t ∈ C, ((1 : ℝ) / 9) := Finset.sum_congr rfl hC_p
        _ = (1 : ℝ) / 3 := by rw [Finset.sum_const, hC_card, nsmul_eq_mul]; norm_num
    linarith
  exact ⟨a, b, hab_ne, hba, hpa_val, by linarith, ha_beats_C, hC_beats_b, hC_p, hC_deg1⟩

/-- **Unconditional Small-Core Set-Inclusion Theorem (`|Y| ≤ 5`):**
pure algebraic proof that EVERY tournament on at most `5` vertices satisfies
`p(O) > p(b^-(I)) → I ⊆ b^+(O)` for any equilibrium probability `p`. -/
theorem equilibrium_subset_bPlus_of_card_le_five {T : Digraph Y} (hT : IsTournament T)
    (hcard : Fintype.card Y ≤ 5) {p : Simplex Y} (hp : IsEquilibriumProb T p)
    {I O : Finset Y} (hDisj : Disjoint I O)
    (hP : ∑ y ∈ bMinus T I, p y < ∑ y ∈ O, p y) :
    I ⊆ bPlus T O := by
  by_cases hsupp3 : (measureSupp p).card ≤ 3
  · exact equilibrium_subset_bPlus_of_supp_card_le_three hT hp hsupp3 hDisj hP
  · have hle5 : (measureSupp p).card ≤ 5 := le_trans (Finset.card_le_univ _) hcard
    have hne4 : (measureSupp p).card ≠ 4 := equilibrium_supp_card_ne_four hT hp
    have hsupp5 : (measureSupp p).card = 5 := by omega
    have hY5 : Fintype.card Y = 5 := by
      have := Finset.card_le_univ (measureSupp p); omega
    have hsupp_univ : measureSupp p = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hsupp5, hY5])
    have hpos : ∀ v : Y, 0 < p v := fun v => by
      have hne : p v ≠ 0 := mem_measureSupp.mp (hsupp_univ.symm ▸ Finset.mem_univ v)
      exact lt_of_le_of_ne (p.nonneg v) (Ne.symm hne)
    intro u₀ hu₀I
    by_contra hu₀NotBp
    let O₂ := O \ bMinus T I
    let B₂ := bMinus T I \ O
    let I₂ := I \ bPlus T O
    have hI₂ne : I₂.Nonempty := ⟨u₀, Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩⟩
    have hI₂_pos : 0 < ∑ y ∈ I₂, p y := Finset.sum_pos (fun y _ => hpos y) hI₂ne
    have hO₂_gt_B₂ : ∑ y ∈ B₂, p y < ∑ y ∈ O₂, p y := by
      have h := sum_sdiff_sub_sum_sdiff (f := p) O (bMinus T I)
      linarith
    have hquad := equilibrium_boundary_quadratic_lower hT hp hDisj hP hI₂_pos
    have hRB_le_B : ∑ y ∈ (bPlus T O \ I) ∩ B₂, p y ≤ ∑ y ∈ B₂, p y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun y _ _ => p.nonneg y)
    have hI₂_lt_B₂ : ∑ y ∈ I₂, p y < ∑ y ∈ B₂, p y := by linarith
    have hd_IO : Disjoint I₂ O₂ := hDisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hd_OB : Disjoint O₂ B₂ := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
    have hd_IB : Disjoint I₂ B₂ := by
      rw [Finset.disjoint_left]
      intro v hvI hvB
      exact (mem_bMinus.mp (Finset.mem_sdiff.mp hvB).1).1 (Finset.mem_sdiff.mp hvI).1
    have hI₂_beats_O : ∀ v ∈ I₂, ∀ o ∈ O, T.adj v o := by
      intro v hv o ho
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      have hvNotO : v ∉ O := Finset.disjoint_left.mp hDisj hvI
      have hne : v ≠ o := fun h => hvNotO (h ▸ ho)
      rcases hT.2 v o hne with h1 | h2
      · exact h1
      · exact ((Finset.mem_sdiff.mp hv).2 (mem_bPlus.mpr ⟨hvNotO, o, ho, h2⟩)).elim
    have hO_le_half : ∀ v ∈ I₂, ∑ y ∈ O, p y ≤ (1 - p v) / 2 := by
      intro v hv
      have hsub : O ⊆ T.outN {v} := fun o ho =>
        T.mem_outN.mpr ⟨v, Finset.mem_singleton_self v, hI₂_beats_O v hv o ho⟩
      calc ∑ y ∈ O, p y ≤ ∑ y ∈ T.outN {v}, p y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => p.nonneg y)
        _ = (1 - p v) / 2 := equilibriumProb_outN_eq_half_of_pos hT hp (hpos v)
    have hdeg_sum4 : ∀ v : Y, (T.outN {v}).card + (T.inN {v}).card = 4 := by
      intro v
      have hun : T.outN {v} ∪ T.inN {v} = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_union, Digraph.mem_outN, Digraph.mem_inN, Finset.mem_singleton,
          exists_eq_left, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (h | h) <;> exact fun heq => T.loopless v (heq ▸ h)
        · intro hne; exact hT.2 v w (Ne.symm hne)
      have hdj : Disjoint (T.outN {v}) (T.inN {v}) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact hT.1 v w (by simpa [Digraph.mem_outN] using hw1)
          (by simpa [Digraph.mem_inN] using hw2)
      rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hY5]
    have hd_bounds : ∀ v : Y, 1 ≤ (T.outN {v}).card ∧ (T.outN {v}).card ≤ 3 := by
      intro v
      have hsum4 := hdeg_sum4 v
      have hout_pos : 0 < (T.outN {v}).card := by
        by_contra h0
        have hE : T.outN {v} = ∅ := Finset.card_eq_zero.mp (by omega)
        have heq := equilibriumProb_eq_on_supp hp (hpos v)
        rw [hE, Finset.sum_empty] at heq
        have hin4 : (T.inN {v}).card = 4 := by rw [hE, Finset.card_empty] at hsum4; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T.inN {v}).card)
        linarith [Finset.single_le_sum (fun z _ => p.nonneg z) hw, hpos w]
      have hin_pos : 0 < (T.inN {v}).card := by
        by_contra h0
        have hE : T.inN {v} = ∅ := Finset.card_eq_zero.mp (by omega)
        have heq := equilibriumProb_eq_on_supp hp (hpos v)
        rw [hE, Finset.sum_empty] at heq
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hout_pos
        linarith [Finset.single_le_sum (fun z _ => p.nonneg z) hw, hpos w]
      omega
    have hsum_deg : ∑ v : Y, (T.outN {v}).card = 10 := by
      have htot : (∑ v : Y, (T.outN {v}).card) + (∑ v : Y, (T.inN {v}).card) = 20 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hdeg_sum4, Finset.sum_const, Finset.card_univ, hY5]; rfl
      have hsym : ∑ v : Y, (T.outN {v}).card = ∑ v : Y, (T.inN {v}).card := by
        have h1 : ∀ v : Y, (T.outN {v}).card = ∑ w : Y, if T.adj v w then 1 else 0 := fun v => by
          rw [← Finset.card_filter]; congr 1; ext w; simp [Digraph.mem_outN]
        have h2 : ∀ v : Y, (T.inN {v}).card = ∑ w : Y, if T.adj w v then 1 else 0 := fun v => by
          rw [← Finset.card_filter]; congr 1; ext w; simp [Digraph.mem_inN]
        simp_rw [h1, h2]
        exact Finset.sum_comm
      omega
    by_cases hreg : ∀ v : Y, (T.outN {v}).card = 2
    · have hp_unif := regular_five_equilibrium_const hT hY5 hp hpos hreg
      have hcard_sum : ∀ S : Finset Y, ∑ t ∈ S, p t = (S.card : ℝ) / 5 := fun S => by
        calc ∑ t ∈ S, p t = ∑ _t ∈ S, ((1 : ℝ) / 5) := Finset.sum_congr rfl fun t _ => hp_unif t
          _ = (S.card : ℝ) / 5 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_sum, hcard_sum] at hI₂_lt_B₂ hO₂_gt_B₂
      have hc1 : I₂.card < B₂.card := by exact_mod_cast (by linarith : (I₂.card : ℝ) < (B₂.card : ℝ))
      have hc2 : B₂.card < O₂.card := by exact_mod_cast (by linarith : (B₂.card : ℝ) < (O₂.card : ℝ))
      have hc0 : 1 ≤ I₂.card := Finset.one_le_card.mpr hI₂ne
      have hcard_le : I₂.card + B₂.card + O₂.card ≤ 5 := by
        have hd1 : Disjoint (I₂ ∪ B₂) O₂ := Finset.disjoint_union_left.mpr ⟨hd_IO, hd_OB.symm⟩
        rw [← Finset.card_union_of_disjoint hd_IB, ← Finset.card_union_of_disjoint hd1, ← hY5]
        exact Finset.card_le_univ _
      omega
    · obtain ⟨a, b, _, hba, hpa_val, hpb_val, ha_beats_C, _, hC_p, hC_deg1⟩ :=
        nonregular_five_equilibrium_structure hT hY5 hp hpos hd_bounds hsum_deg hreg
      let C : Finset Y := (Finset.univ.erase b).erase a
      have ha_not_I₂ : a ∉ I₂ := by
        intro haI₂
        have h1 : p a ≤ ∑ t ∈ I₂, p t := Finset.single_le_sum (fun t _ => p.nonneg t) haI₂
        have h2 : ∑ t ∈ O₂, p t ≤ ∑ t ∈ O, p t :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun t _ _ => p.nonneg t)
        have h3 := hO_le_half a haI₂
        linarith
      have hb_not_I₂ : b ∉ I₂ := by
        intro hbI₂
        have h1 : p b ≤ ∑ t ∈ I₂, p t := Finset.single_le_sum (fun t _ => p.nonneg t) hbI₂
        have h2 : ∑ t ∈ O₂, p t ≤ ∑ t ∈ O, p t :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun t _ _ => p.nonneg t)
        have h3 := hO_le_half b hbI₂
        linarith
      have hu₀C : u₀ ∈ C := Finset.mem_erase.mpr
        ⟨fun h => ha_not_I₂ (h ▸ Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩),
         Finset.mem_erase.mpr ⟨fun h => hb_not_I₂ (h ▸ Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩),
         Finset.mem_univ u₀⟩⟩
      obtain ⟨us, hus_eq⟩ := Finset.card_eq_one.mp (hC_deg1 u₀ hu₀C).1
      obtain ⟨up, hup_eq⟩ := Finset.card_eq_one.mp (hC_deg1 u₀ hu₀C).2
      have husC : us ∈ C := (Finset.mem_filter.mp (hus_eq ▸ Finset.mem_singleton_self us)).1
      have hu_us : T.adj u₀ us := (Finset.mem_filter.mp (hus_eq ▸ Finset.mem_singleton_self us)).2
      have hupM : up ∈ C.filter (fun z => T.adj z u₀) := hup_eq ▸ Finset.mem_singleton_self up
      have hupC : up ∈ C := (Finset.mem_filter.mp hupM).1
      have hup_u : T.adj up u₀ := (Finset.mem_filter.mp hupM).2
      have hus_up_ne : us ≠ up := fun h => hT.1 u₀ us hu_us (h ▸ hup_u)
      have hus_up : T.adj us up := by
        rcases hT.2 us up hus_up_ne with h | h
        · exact h
        · exfalso
          have hsub : ({u₀, us} : Finset Y) ⊆ C.filter (fun w => T.adj up w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨hu₀C, hup_u⟩
            · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨husC, h⟩
          have hc := Finset.card_le_card hsub
          have hne : u₀ ≠ us := fun h' => T.loopless u₀ (h' ▸ hu_us)
          rw [Finset.card_pair hne, (hC_deg1 up hupC).1] at hc; omega
      have ha_not_O : a ∉ O := fun haO =>
        hT.1 a u₀ (ha_beats_C u₀ hu₀C) (hI₂_beats_O u₀ (Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩) a haO)
      have hup_not_O : up ∉ O := fun hupO =>
        hT.1 up u₀ hup_u (hI₂_beats_O u₀ (Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩) up hupO)
      have hO₂_sub : O₂ ⊆ {b, us} := by
        intro t ht
        have htO : t ∈ O := (Finset.mem_sdiff.mp ht).1
        have htu : T.adj u₀ t := hI₂_beats_O u₀ (Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩) t htO
        by_cases htb : t = b
        · simp [htb]
        · have htC : t ∈ C := Finset.mem_erase.mpr
            ⟨fun h => ha_not_O (h ▸ htO), Finset.mem_erase.mpr ⟨htb, Finset.mem_univ t⟩⟩
          have htus : t ∈ ({us} : Finset Y) := hus_eq ▸ Finset.mem_filter.mpr ⟨htC, htu⟩
          rw [Finset.mem_singleton.mp htus]; simp
      have hb_O₂ : b ∈ O₂ := by
        by_contra hbNot
        have hsub : O₂ ⊆ {us} := fun t ht => by
          rcases Finset.mem_insert.mp (hO₂_sub ht) with rfl | ht'
          · exact (hbNot ht).elim
          · exact ht'
        have hle1 : ∑ t ∈ O₂, p t ≤ p us := by
          rw [← Finset.sum_singleton (f := p) us]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => p.nonneg t)
        have hle2 : p u₀ ≤ ∑ t ∈ I₂, p t :=
          Finset.single_le_sum (fun t _ => p.nonneg t) (Finset.mem_sdiff.mpr ⟨hu₀I, hu₀NotBp⟩)
        rw [hC_p us husC] at hle1
        rw [hC_p u₀ hu₀C] at hle2
        linarith
      have ha_not_I : a ∉ I := by
        intro haI
        have hbNotI : b ∉ I := Finset.disjoint_right.mp hDisj (Finset.mem_sdiff.mp hb_O₂).1
        exact (Finset.mem_sdiff.mp hb_O₂).2 (mem_bMinus.mpr ⟨hbNotI, a, haI, hba⟩)
      have ha_B₂ : a ∈ B₂ :=
        Finset.mem_sdiff.mpr ⟨mem_bMinus.mpr ⟨ha_not_I, u₀, hu₀I, ha_beats_C u₀ hu₀C⟩, ha_not_O⟩
      have hus_O₂ : us ∈ O₂ := by
        by_contra husNot
        have hsub : O₂ ⊆ {b} := fun t ht => by
          rcases Finset.mem_insert.mp (hO₂_sub ht) with rfl | ht'
          · exact Finset.mem_singleton_self _
          · exact (husNot (Finset.mem_singleton.mp ht' ▸ ht)).elim
        have hleO : ∑ t ∈ O₂, p t ≤ p b := by
          rw [← Finset.sum_singleton (f := p) b]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => p.nonneg t)
        have hleB : p a ≤ ∑ t ∈ B₂, p t := Finset.single_le_sum (fun t _ => p.nonneg t) ha_B₂
        linarith
      have hup_not_I : up ∉ I := by
        intro hupI
        have husNotI : us ∉ I := Finset.disjoint_right.mp hDisj (Finset.mem_sdiff.mp hus_O₂).1
        exact (Finset.mem_sdiff.mp hus_O₂).2 (mem_bMinus.mpr ⟨husNotI, up, hupI, hus_up⟩)
      have hup_B₂ : up ∈ B₂ :=
        Finset.mem_sdiff.mpr ⟨mem_bMinus.mpr ⟨hup_not_I, u₀, hu₀I, hup_u⟩, hup_not_O⟩
      have ha_up_ne : a ≠ up := (Finset.mem_erase.mp hupC).1.symm
      have hB₂_ge : p a + p up ≤ ∑ t ∈ B₂, p t := by
        rw [← Finset.sum_pair ha_up_ne]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => p.nonneg t)
        intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ha_B₂
        · rw [Finset.mem_singleton.mp ht']; exact hup_B₂
      have hb_us_ne : b ≠ us := (Finset.mem_erase.mp (Finset.mem_erase.mp husC).2).1.symm
      have hO₂_le : ∑ t ∈ O₂, p t ≤ p b + p us := by
        rw [← Finset.sum_pair hb_us_ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg hO₂_sub (fun t _ _ => p.nonneg t)
      rw [hC_p up hupC] at hB₂_ge
      rw [hC_p us husC] at hO₂_le
      linarith

/-- Whenever `p(O) > p(b^-(I)) → I ⊆ b^+(O)` holds, `p` satisfies `RespectsCuts T w p` for EVERY
nonnegative weight `w : Y → ℝ` simultaneously! -/
theorem respectsCuts_of_subset_bPlus {T : Digraph Y} (hT : IsTournament T)
    {p : Simplex Y}
    (hInc : ∀ I O : Finset Y, Disjoint I O →
      (∑ y ∈ bMinus T I, p y) < (∑ y ∈ O, p y) → I ⊆ bPlus T O)
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    RespectsCuts T w p := by
  rw [respectsCuts_iff_boundary hT hw p.nonneg]
  intro I O hDisj hW
  by_contra hlt
  push Not at hlt
  have hsub := hInc I O hDisj hlt
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw y)
  linarith

/-- **Unconditional Arbitrary-Real-Weighted Split Dominance for Small-Support Top SCC (`|supp| ≤ 3`):**
covers every split oriented graph whose initial strong component `S₁` admits an equilibrium
probability of support at most `3` (including all `|S₁| ≤ 4`), for arbitrary `w : Y ⊕ X → ℝ≥0`. -/
theorem split_exists_dom_of_topSCC_supp_le_three {X : Type*} [Fintype X] [DecidableEq X]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {S₁ : Finset Y} (hS₁ne : S₁.Nonempty)
    (hDom : ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v)
    {p : Simplex ↥S₁} (hp : IsEquilibriumProb (T.induce S₁) p)
    (hsupp : (measureSupp p).card ≤ 3)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  have : Nonempty ↥S₁ := ⟨⟨hS₁ne.choose, hS₁ne.choose_spec⟩⟩
  let X₁ : Finset X := Finset.univ.filter fun x => ∃ y ∈ S₁, D.adj (Sum.inr x) (Sum.inl y)
  let D₁ := splitRestrict D S₁ X₁
  let incl : ↥S₁ ⊕ ↥X₁ → Y ⊕ X := Sum.map Subtype.val Subtype.val
  have hS₁ := isSplitOriented_splitRestrict hS S₁ X₁
  have hCuts : RespectsCuts (T.induce S₁) (fun y => w (incl (Sum.inl y))) p :=
    respectsCuts_of_subset_bPlus hS₁.2.1
      (fun I O hD hP => equilibrium_subset_bPlus_of_supp_card_le_three hS₁.2.1 hp hsupp hD hP)
      (fun y => hw (incl (Sum.inl y)))
  have hking : ∀ y : ↥S₁, ¬ (T.induce S₁).IsOutKing y → p y = 0 := fun y hnot => by
    by_contra hne
    exact hnot (equilibriumProb_supp_isOutKing hS₁.2.1 hp
      (lt_of_le_of_ne (p.nonneg y) (Ne.symm hne)))
  obtain ⟨v, hv⟩ := split_exists_dom_vertex_of_respectsCuts hS₁ (fun u => hw (incl u)) hking hCuts
  exact ⟨incl v, split_topSCC_reduction hS hDom hw v hv⟩

/-- **Unconditional Arbitrary-Real-Weighted Split Dominance for Small Top SCC (`|S₁| ≤ 5`):**
closes EVERY finite nonempty split oriented graph whose initial strong component `S₁` has at most
`5` vertices (in particular every split oriented graph with `|Y| ≤ 5`) for arbitrary nonnegative
real weights `w : Y ⊕ X → ℝ`. -/
theorem split_exists_dom_of_topSCC_card_le_five {X : Type*} [Fintype X] [DecidableEq X]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    {S₁ : Finset Y} (hS₁ne : S₁.Nonempty) (hS₁card : S₁.card ≤ 5)
    (hDom : ∀ u ∈ S₁, ∀ v : Y, v ∉ S₁ → T.adj u v)
    {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  have : Nonempty ↥S₁ := ⟨⟨hS₁ne.choose, hS₁ne.choose_spec⟩⟩
  let X₁ : Finset X := Finset.univ.filter fun x => ∃ y ∈ S₁, D.adj (Sum.inr x) (Sum.inl y)
  let D₁ := splitRestrict D S₁ X₁
  let incl : ↥S₁ ⊕ ↥X₁ → Y ⊕ X := Sum.map Subtype.val Subtype.val
  have hS₁ := isSplitOriented_splitRestrict hS S₁ X₁
  obtain ⟨p, hp⟩ := exists_equilibriumProb hS₁.2.1.1
  have hcard' : Fintype.card ↥S₁ ≤ 5 := by simpa [Fintype.card_coe] using hS₁card
  have hCuts : RespectsCuts (T.induce S₁) (fun y => w (incl (Sum.inl y))) p :=
    respectsCuts_of_subset_bPlus hS₁.2.1
      (fun I O hD hP => equilibrium_subset_bPlus_of_card_le_five hS₁.2.1 hcard' hp hD hP)
      (fun y => hw (incl (Sum.inl y)))
  have hking : ∀ y : ↥S₁, ¬ (T.induce S₁).IsOutKing y → p y = 0 := fun y hnot => by
    by_contra hne
    exact hnot (equilibriumProb_supp_isOutKing hS₁.2.1 hp
      (lt_of_le_of_ne (p.nonneg y) (Ne.symm hne)))
  obtain ⟨v, hv⟩ := split_exists_dom_vertex_of_respectsCuts hS₁ (fun u => hw (incl u)) hking hCuts
  exact ⟨incl v, split_topSCC_reduction hS hDom hw v hv⟩

/-- Immediate corollary: every split oriented graph with `|Y| ≤ 5` (arbitrary `|X|`) satisfies
arbitrary nonnegative real-weighted second-neighborhood dominance. -/
theorem split_exists_dom_of_core_card_le_five {X : Type*} [Fintype X] [DecidableEq X] [Nonempty Y]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y} (hS : IsSplitOriented D T)
    (hcard : Fintype.card Y ≤ 5) {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : Y ⊕ X, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ secondOutN D v, w u) := by
  obtain ⟨S₁, hS₁ne, _, hDom⟩ := exists_initial_scc_of_tournament hS.2.1
  exact split_exists_dom_of_topSCC_card_le_five hS hS₁ne
    (le_trans (Finset.card_le_univ S₁) hcard) hDom hw

/-! ### Exact Sharpness Obstructions at Order 6 (`T_6^sub`) and Order 8 (`T_8^card`) -/

/-- Adjacency for `obstructionT6Sub`: 5-vertex core `0 → {1,2,3} → 4 → 0`, `1 → 2 → 3 → 1`,
plus vertex `5` with `5 → {0, 1}` and `{2, 3, 4} → 5`. -/
def t6SubAdj (i j : Fin 6) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 2 | 1, 4 => true
  | 2, 3 | 2, 4 | 2, 5 => true
  | 3, 1 | 3, 4 | 3, 5 => true
  | 4, 0 | 4, 5 => true
  | 5, 0 | 5, 1 => true
  | _, _ => false

/-- Sharp order-6 tournament witnessing failure of universal set inclusion `I ⊆ b^+(O)`. -/
def obstructionT6Sub : Digraph (Fin 6) where
  adj i j := t6SubAdj i j = true
  loopless := by decide

instance : DecidableRel obstructionT6Sub.adj := fun i j =>
  inferInstanceAs (Decidable (t6SubAdj i j = true))

lemma isTournament_obstructionT6Sub : IsTournament obstructionT6Sub := by
  refine ⟨by unfold IsOriented; decide, by decide⟩

/-- Unique equilibrium probability `(1/3, 1/9, 1/9, 1/9, 1/3, 0)` on `obstructionT6Sub`. -/
noncomputable def t6SubEquilibrium : Simplex (Fin 6) where
  toFun
    | 0 => (1 : ℝ) / 3
    | 1 => (1 : ℝ) / 9
    | 2 => (1 : ℝ) / 9
    | 3 => (1 : ℝ) / 9
    | 4 => (1 : ℝ) / 3
    | 5 => 0
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_six]; norm_num

lemma isEquilibriumProb_obstructionT6Sub :
    IsEquilibriumProb obstructionT6Sub t6SubEquilibrium := by
  intro v
  have h1 : ∀ u : Fin 6, ∑ z ∈ obstructionT6Sub.outN {u}, t6SubEquilibrium z =
      ∑ z : Fin 6, if t6SubAdj u z = true then t6SubEquilibrium z else 0 := fun u => by
    rw [← Finset.sum_filter]; congr 1; ext z; simp [obstructionT6Sub, Digraph.mem_outN]
  have h2 : ∀ u : Fin 6, ∑ z ∈ obstructionT6Sub.inN {u}, t6SubEquilibrium z =
      ∑ z : Fin 6, if t6SubAdj z u = true then t6SubEquilibrium z else 0 := fun u => by
    rw [← Finset.sum_filter]; congr 1; ext z; simp [obstructionT6Sub, Digraph.mem_inN]
  rw [h1, h2, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases v <;> (simp [t6SubAdj, t6SubEquilibrium]; norm_num)

/-- **Sharpness at Order 6:** on `obstructionT6Sub`, `I = {4, 5}` and `O = {0, 1}` are disjoint
with `p(O) = 4/9 > 3/9 = p(b^-(I))`, yet `5 ∈ I \ b^+(O)` (so set inclusion fails at `|Y| = 6`). -/
theorem obstructionT6Sub_inclusion_fails :
    let I : Finset (Fin 6) := {4, 5}
    let O : Finset (Fin 6) := {0, 1}
    Disjoint I O ∧
    (∑ y ∈ bMinus obstructionT6Sub I, t6SubEquilibrium y) <
      (∑ y ∈ O, t6SubEquilibrium y) ∧
    ¬ (I ⊆ bPlus obstructionT6Sub O) := by
  intro I O
  have hbm : bMinus obstructionT6Sub I = {1, 2, 3} := by
    ext v; simp only [mem_bMinus, I, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  have hbp : bPlus obstructionT6Sub O = {2, 3, 4} := by
    ext v; simp only [mem_bPlus, O, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  refine ⟨by rw [Finset.disjoint_left]; decide, ?_, ?_⟩
  · rw [hbm]
    norm_num [O, t6SubEquilibrium]
  · rw [hbp]
    intro hsub
    have h5 : (5 : Fin 6) ∈ ({2, 3, 4} : Finset (Fin 6)) := hsub (by simp [I])
    simp at h5

/-- Adjacency for `obstructionT8Card`: 5-vertex core `0 → {1,2,3} → 4 → 0`, `1 → 2 → 3 → 1`,
plus 3-cycle `{5, 6, 7}` (`5 → 6 → 7 → 5`) with `{5, 6, 7} → {0, 1}` and `{2, 3, 4} → {5, 6, 7}`. -/
def t8CardAdj (i j : Fin 8) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 2 | 1, 4 => true
  | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 => true
  | 3, 1 | 3, 4 | 3, 5 | 3, 6 | 3, 7 => true
  | 4, 0 | 4, 5 | 4, 6 | 4, 7 => true
  | 5, 0 | 5, 1 | 5, 6 => true
  | 6, 0 | 6, 1 | 6, 7 => true
  | 7, 0 | 7, 1 | 7, 5 => true
  | _, _ => false

/-- Sharp order-8 tournament refuting the weight-independent equilibrium cardinality lift. -/
def obstructionT8Card : Digraph (Fin 8) where
  adj i j := t8CardAdj i j = true
  loopless := by decide

instance : DecidableRel obstructionT8Card.adj := fun i j =>
  inferInstanceAs (Decidable (t8CardAdj i j = true))

lemma isTournament_obstructionT8Card : IsTournament obstructionT8Card := by
  refine ⟨by unfold IsOriented; decide, by decide⟩

/-- Unique equilibrium probability `(1/3, 1/9, 1/9, 1/9, 1/3, 0, 0, 0)` on `obstructionT8Card`. -/
noncomputable def t8CardEquilibrium : Simplex (Fin 8) where
  toFun
    | 0 => (1 : ℝ) / 3
    | 1 => (1 : ℝ) / 9
    | 2 => (1 : ℝ) / 9
    | 3 => (1 : ℝ) / 9
    | 4 => (1 : ℝ) / 3
    | 5 => 0
    | 6 => 0
    | 7 => 0
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_eight]; norm_num

lemma isEquilibriumProb_obstructionT8Card :
    IsEquilibriumProb obstructionT8Card t8CardEquilibrium := by
  intro v
  have h1 : ∀ u : Fin 8, ∑ z ∈ obstructionT8Card.outN {u}, t8CardEquilibrium z =
      ∑ z : Fin 8, if t8CardAdj u z = true then t8CardEquilibrium z else 0 := fun u => by
    rw [← Finset.sum_filter]; congr 1; ext z; simp [obstructionT8Card, Digraph.mem_outN]
  have h2 : ∀ u : Fin 8, ∑ z ∈ obstructionT8Card.inN {u}, t8CardEquilibrium z =
      ∑ z : Fin 8, if t8CardAdj z u = true then t8CardEquilibrium z else 0 := fun u => by
    rw [← Finset.sum_filter]; congr 1; ext z; simp [obstructionT8Card, Digraph.mem_inN]
  rw [h1, h2, Fin.sum_univ_eight, Fin.sum_univ_eight]
  fin_cases v <;> (simp [t8CardAdj, t8CardEquilibrium]; norm_num)

/-- Uniqueness of the equilibrium probability on `obstructionT8Card` via skew-bilinear pairing. -/
theorem obstructionT8Card_equilibrium_unique {q : Simplex (Fin 8)}
    (hq : IsEquilibriumProb obstructionT8Card q) :
    q = t8CardEquilibrium := by
  let p := t8CardEquilibrium
  have hpair : ∑ u : Fin 8, q u * ((∑ v ∈ obstructionT8Card.inN {u}, p v) -
        (∑ v ∈ obstructionT8Card.outN {u}, p v)) +
      ∑ u : Fin 8, p u * ((∑ v ∈ obstructionT8Card.inN {u}, q v) -
        (∑ v ∈ obstructionT8Card.outN {u}, q v)) = 0 := by
    have hrewrite : ∀ (a b : Fin 8 → ℝ),
        ∑ u : Fin 8, a u * ((∑ v ∈ obstructionT8Card.inN {u}, b v) -
          (∑ v ∈ obstructionT8Card.outN {u}, b v)) =
        (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj v u then a u * b v else 0) -
        (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj u v then a u * b v else 0) := by
      intro a b
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext v; simp [Digraph.mem_inN]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext v; simp [Digraph.mem_outN]
    rw [hrewrite q p, hrewrite p q]
    have hs1 : (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj v u then q u * p v else 0) =
        (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj u v then p u * q v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hs2 : (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj u v then q u * p v else 0) =
        (∑ u : Fin 8, ∑ v : Fin 8, if obstructionT8Card.adj v u then p u * q v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    linarith
  have h1_nn : 0 ≤ ∑ u : Fin 8, q u * ((∑ v ∈ obstructionT8Card.inN {u}, p v) -
      (∑ v ∈ obstructionT8Card.outN {u}, p v)) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (q.nonneg u)
      (sub_nonneg.mpr (isEquilibriumProb_obstructionT8Card u))
  have h2_nn : 0 ≤ ∑ u : Fin 8, p u * ((∑ v ∈ obstructionT8Card.inN {u}, q v) -
      (∑ v ∈ obstructionT8Card.outN {u}, q v)) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg u) (sub_nonneg.mpr (hq u))
  have h1_eq0 : ∑ u : Fin 8, q u * ((∑ v ∈ obstructionT8Card.inN {u}, p v) -
      (∑ v ∈ obstructionT8Card.outN {u}, p v)) = 0 := by linarith
  have h2_eq0 : ∑ u : Fin 8, p u * ((∑ v ∈ obstructionT8Card.inN {u}, q v) -
      (∑ v ∈ obstructionT8Card.outN {u}, q v)) = 0 := by linarith
  have h1_term : ∀ u : Fin 8, q u * ((∑ v ∈ obstructionT8Card.inN {u}, p v) -
      (∑ v ∈ obstructionT8Card.outN {u}, p v)) = 0 := fun u =>
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (q.nonneg a) (sub_nonneg.mpr (isEquilibriumProb_obstructionT8Card a))).mp
      h1_eq0 u (Finset.mem_univ u)
  have h2_term : ∀ u : Fin 8, p u * ((∑ v ∈ obstructionT8Card.inN {u}, q v) -
      (∑ v ∈ obstructionT8Card.outN {u}, q v)) = 0 := fun u =>
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (p.nonneg a) (sub_nonneg.mpr (hq a))).mp h2_eq0 u (Finset.mem_univ u)
  have hp_diff : ∀ u : Fin 8, (∑ v ∈ obstructionT8Card.inN {u}, p v) -
      (∑ v ∈ obstructionT8Card.outN {u}, p v) =
      (∑ v : Fin 8, if t8CardAdj v u = true then p v else 0) -
      (∑ v : Fin 8, if t8CardAdj u v = true then p v else 0) := fun u => by
    congr 1 <;> rw [← Finset.sum_filter] <;> congr 1 <;> ext v <;>
      simp [obstructionT8Card, Digraph.mem_inN, Digraph.mem_outN]
  have hq5 : q 5 = 0 := by
    have h := h1_term 5
    rw [hp_diff 5, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium] at h
    rcases h with h0 | hbad
    · exact h0
    · norm_num at hbad
  have hq6 : q 6 = 0 := by
    have h := h1_term 6
    rw [hp_diff 6, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium] at h
    rcases h with h0 | hbad
    · exact h0
    · norm_num at hbad
  have hq7 : q 7 = 0 := by
    have h := h1_term 7
    rw [hp_diff 7, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium] at h
    rcases h with h0 | hbad
    · exact h0
    · norm_num at hbad
  have hq_diff : ∀ u : Fin 8, (∑ v ∈ obstructionT8Card.inN {u}, q v) -
      (∑ v ∈ obstructionT8Card.outN {u}, q v) =
      (∑ v : Fin 8, if t8CardAdj v u = true then q v else 0) -
      (∑ v : Fin 8, if t8CardAdj u v = true then q v else 0) := fun u => by
    congr 1 <;> rw [← Finset.sum_filter] <;> congr 1 <;> ext v <;>
      simp [obstructionT8Card, Digraph.mem_inN, Digraph.mem_outN]
  have heq0 : q 4 - (q 1 + q 2 + q 3) = 0 := by
    have h := h2_term 0; rw [hq_diff 0, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium, hq5, hq6, hq7] at h; linarith
  have heq1 : q 0 + q 3 - (q 2 + q 4) = 0 := by
    have h := h2_term 1; rw [hq_diff 1, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium, hq5, hq6, hq7] at h; linarith
  have heq2 : q 0 + q 1 - (q 3 + q 4) = 0 := by
    have h := h2_term 2; rw [hq_diff 2, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium, hq5, hq6, hq7] at h; linarith
  have heq3 : q 0 + q 2 - (q 1 + q 4) = 0 := by
    have h := h2_term 3; rw [hq_diff 3, Fin.sum_univ_eight, Fin.sum_univ_eight] at h
    simp [p, t8CardAdj, t8CardEquilibrium, hq5, hq6, hq7] at h; linarith
  have hsum : q 0 + q 1 + q 2 + q 3 + q 4 = 1 := by
    have hs := q.sum_eq_one
    rw [Fin.sum_univ_eight, hq5, hq6, hq7] at hs
    linarith
  have hq0 : q 0 = (1 : ℝ) / 3 := by linarith
  have hq1 : q 1 = (1 : ℝ) / 9 := by linarith
  have hq2 : q 2 = (1 : ℝ) / 9 := by linarith
  have hq3 : q 3 = (1 : ℝ) / 9 := by linarith
  have hq4 : q 4 = (1 : ℝ) / 3 := by linarith
  ext i
  fin_cases i
  · exact hq0
  · exact hq1
  · exact hq2
  · exact hq3
  · exact hq4
  · exact hq5
  · exact hq6
  · exact hq7

/-- **Sharpness at Order 8:** on `obstructionT8Card`, the unique equilibrium `p` fails the
unit-weight cardinality lift (`p(O) = 4/9 > 3/9 = p(b^-(I))` while `|b^+(O)| = 3 < 4 = |I|`),
refuting weight-independent equilibrium compatibility. -/
theorem obstructionT8Card_card_lift_fails :
    let I : Finset (Fin 8) := {4, 5, 6, 7}
    let O : Finset (Fin 8) := {0, 1}
    Disjoint I O ∧
    (∑ y ∈ bMinus obstructionT8Card I, t8CardEquilibrium y) <
      (∑ y ∈ O, t8CardEquilibrium y) ∧
    (bPlus obstructionT8Card O).card < I.card ∧
    ¬ RespectsBoundary obstructionT8Card (fun _ => 1) t8CardEquilibrium := by
  intro I O
  have hbm : bMinus obstructionT8Card I = {1, 2, 3} := by
    ext v; simp only [mem_bMinus, I, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  have hbp : bPlus obstructionT8Card O = {2, 3, 4} := by
    ext v; simp only [mem_bPlus, O, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]; revert v; decide
  have hdisj : Disjoint I O := by
    rw [Finset.disjoint_left]; decide
  have hP : ∑ y ∈ bMinus obstructionT8Card I, t8CardEquilibrium y <
      ∑ y ∈ O, t8CardEquilibrium y := by
    rw [hbm]; norm_num [O, t8CardEquilibrium]
  have hcard : (bPlus obstructionT8Card O).card < I.card := by
    rw [hbp]; decide
  refine ⟨hdisj, hP, hcard, fun hBnd => ?_⟩
  have hW : ∑ _y ∈ bPlus obstructionT8Card O, (1 : ℝ) < ∑ _y ∈ I, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  linarith [hBnd I O hdisj hW]

/-- Positive quantifier-swapped contrast on `obstructionT8Card`: vertex `3` is an out-king and the
point mass `Simplex.dirac 3` satisfies `RespectsCuts` for uniform unit weights `w ≡ 1`! -/
theorem isOutKing_obstructionT8Card_three :
    obstructionT8Card.IsOutKing (3 : Fin 8) := by
  rw [isOutKing_iff_forall_adj_two_step isTournament_obstructionT8Card]
  intro u hu
  fin_cases u
  · exact ⟨4, by decide, by decide⟩
  · simp [obstructionT8Card, t8CardAdj] at hu
  · exact ⟨1, by decide, by decide⟩
  · simp [obstructionT8Card, t8CardAdj] at hu
  · simp [obstructionT8Card, t8CardAdj] at hu
  · simp [obstructionT8Card, t8CardAdj] at hu
  · simp [obstructionT8Card, t8CardAdj] at hu
  · simp [obstructionT8Card, t8CardAdj] at hu

theorem respectsCuts_obstructionT8Card_unit_dirac_three :
    RespectsCuts obstructionT8Card (fun _ => 1) (Simplex.dirac (3 : Fin 8)) := by
  intro U H hUne _ _ hdir hW
  by_cases h3H : (3 : Fin 8) ∈ H
  · exfalso
    have hU_sub : U ⊆ ({0, 2} : Finset (Fin 8)) := by
      intro u hu
      have hadj := hdir u hu 3 h3H
      fin_cases u <;> simp [obstructionT8Card, t8CardAdj] at hadj ⊢
    have hWcard : (returnLink obstructionT8Card U H).card < U.card := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hW
      exact_mod_cast hW
    by_cases h0U : (0 : Fin 8) ∈ U
    · have h4567 : ({4, 5, 6, 7} : Finset (Fin 8)) ⊆ returnLink obstructionT8Card U H := by
        intro v hv
        fin_cases v <;> simp at hv
        · exact mem_returnLink.mpr ⟨⟨3, h3H, by decide⟩, ⟨0, h0U, by decide⟩⟩
        · exact mem_returnLink.mpr ⟨⟨3, h3H, by decide⟩, ⟨0, h0U, by decide⟩⟩
        · exact mem_returnLink.mpr ⟨⟨3, h3H, by decide⟩, ⟨0, h0U, by decide⟩⟩
        · exact mem_returnLink.mpr ⟨⟨3, h3H, by decide⟩, ⟨0, h0U, by decide⟩⟩
      have hLge : 4 ≤ (returnLink obstructionT8Card U H).card := by
        have h := Finset.card_le_card h4567
        have hc : ({4, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
        omega
      have hUle : U.card ≤ 2 := by
        have h := Finset.card_le_card hU_sub
        have hc : ({0, 2} : Finset (Fin 8)).card = 2 := by decide
        omega
      omega
    · have hU_eq2 : U = {2} := by
        apply Finset.Subset.antisymm
        · intro u hu
          have h1 := hU_sub hu
          fin_cases u <;> (simp at h1 h0U hu ⊢; try tauto)
        · obtain ⟨u, hu⟩ := hUne
          have h1 := hU_sub hu
          have hu2 : u = 2 := by fin_cases u <;> (simp at h1 h0U hu ⊢; try tauto)
          exact Finset.singleton_subset_iff.mpr (hu2 ▸ hu)
      have h1L : (1 : Fin 8) ∈ returnLink obstructionT8Card U H := by
        rw [hU_eq2]
        exact mem_returnLink.mpr ⟨⟨3, h3H, by decide⟩, ⟨2, Finset.mem_singleton_self 2, by decide⟩⟩
      have hLge : 1 ≤ (returnLink obstructionT8Card U H).card := Finset.one_le_card.mpr ⟨1, h1L⟩
      rw [hU_eq2] at hLge
      rw [hU_eq2, Finset.card_singleton] at hWcard
      omega
  · have hsum0 : ∑ y ∈ H, Simplex.dirac (3 : Fin 8) y = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y ≠ 3 := fun h => h3H (h ▸ hy)
      simp [Simplex.dirac_apply, hne]
    rw [hsum0]
    exact Finset.sum_nonneg fun y _ => (Simplex.dirac (3 : Fin 8)).nonneg y

end EquilibriumAndSplit

/-! ### Universal Tight-Vertex Second-Witness Perturbation Lemma -/

section TightVertexPerturbation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Universal Tight-Vertex Second-Witness Perturbation Theorem:**
in any finite sink-free oriented graph `D` with integer vertex weight `w : V → ℕ`, if `v₁` is a
tight second-neighbor-dominating vertex (`w(N^{++}(v₁)) = w(N^+(v₁))`), then `D` contains a
SECOND distinct vertex `v₂ ≠ v₁` satisfying `w(N^+(v₂)) ≤ w(N^{++}(v₂))`. -/
theorem exists_second_dom_vertex_of_tight {D : Digraph V} (hD : IsOriented D) (hSF : D.SinkFree)
    (w : V → ℕ) {v₁ : V} (htight : ∑ y ∈ secondOutN D v₁, w y = ∑ y ∈ D.outN {v₁}, w y) :
    ∃ v₂ : V, v₂ ≠ v₁ ∧ ∑ y ∈ D.outN {v₂}, w y ≤ ∑ y ∈ secondOutN D v₂, w y := by
  have : Nonempty V := ⟨v₁⟩
  obtain ⟨u₀, hu₀⟩ := hSF v₁
  let w' : V → ℕ := fun x => if x = u₀ then 2 * w x + 1 else 2 * w x
  have hsum_w' : ∀ S : Finset V,
      ∑ y ∈ S, w' y = 2 * (∑ y ∈ S, w y) + if u₀ ∈ S then 1 else 0 := by
    intro S
    have hsplit : ∀ y : V, w' y = 2 * w y + if y = u₀ then 1 else 0 := fun y => by
      dsimp only [w']; split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hmem : u₀ ∈ S
    · simp [hmem]
    · simp [hmem]
  obtain ⟨v₂, hv₂⟩ := exists_weighted_secondOutN_ge_outN hD w'
  refine ⟨v₂, ?_, ?_⟩
  · intro hv_eq
    rw [hv_eq] at hv₂
    have hu₀_in : u₀ ∈ D.outN {v₁} := D.mem_outN.mpr ⟨v₁, Finset.mem_singleton_self v₁, hu₀⟩
    have hu₀_not : u₀ ∉ secondOutN D v₁ := fun h => (mem_secondOutN.mp h).2.1 hu₀
    rw [hsum_w', hsum_w'] at hv₂
    simp only [hu₀_in, hu₀_not, ↓reduceIte, add_zero] at hv₂
    omega
  · rw [hsum_w', hsum_w'] at hv₂
    split_ifs at hv₂ <;> omega

/-- Unweighted specialization of `exists_second_dom_vertex_of_tight`:
every sink-free oriented graph with a tight vertex `|N^{++}(v₁)| = |N^+(v₁)|` has a second
distinct vertex `v₂ ≠ v₁` with `|N^+(v₂)| ≤ |N^{++}(v₂)|`. -/
theorem exists_second_dom_vertex_of_tight_unweighted {D : Digraph V} (hD : IsOriented D)
    (hSF : D.SinkFree) {v₁ : V} (htight : (secondOutN D v₁).card = (D.outN {v₁}).card) :
    ∃ v₂ : V, v₂ ≠ v₁ ∧ (D.outN {v₂}).card ≤ (secondOutN D v₂).card := by
  have h := exists_second_dom_vertex_of_tight hD hSF (fun _ => 1) (by simpa using htight)
  simpa using h

end TightVertexPerturbation

end DATG.Core.WeightedRectangles
