/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.ES
import DATG.Targets.ES.AsymmetricIndegreeEight
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.RenormalizationClosures
import DATG.Targets.NL.PartialFourTrees
import DATG.Targets.NL.ThreeColorPlanar
import DATG.Core.SpectralGap
import DATG.Core.SpectralPerron
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Core.EntropicLLL
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# DATG.Targets.ES.ClosuresAndPaper2Complete — Complete Paper 2 Certification, Instant `NL ⇒ ES-QK` Closures, Spectral Regular `ES-QK`, & Helium B5 Corollary 2.1

Machine-checked Lean 4.35 certification closing the remaining prose/exact-rational entries of
Paper 2 (`erdos_szekely`) together with all instant `NL ⇒ ES-QK` closures, spectral regular
`ES-QK`, and Helium B5 Corollary 2.1:

1. **Block 1 — Paper 2 Theorem 3.3 (Line-Digraph Functoriality, Kautz `K(d, k)`, Anti-Automorphic
   Two-Sided QK, & All-Prime-Power Singer `Sin(q)`):**
   - `lineDigraph_cov_mono`, `lineDigraph_halfCov_mono`, `kautz_halfCov_ge_half`.
   - `antiAutomorphic_twoSidedQK_halfCov_ge_half` (plus abelian/normal Cayley, diameter-`≤ 2`, and
     dense vertex-transitive corollaries).
   - `exists_oriented_singer_shift`, `singer_isStrong`, `singer_isPrime`, `singer_not_isRound`,
     `singer_q2_ge_two`, `singer_halfCov_ge_half`, `singer_vecChiF_gt_half_sqrt`,
     `exists_singerDiffSet_prime_power` (Singer's 1938 theorem for every prime power `q = p^r ≥ 2`),
     and `singer_prime_power_complete`.
2. **Block 2 — Paper 2 Theorem 2.3(2)–(3) & Strict-Positivity Rigidity:**
   - `strictPos_cov_gap_ge`, `sinkFree_with_kernel_strict_halfCov_of_pos`,
     `haqt_with_digon_strict_halfCov_of_pos`, `semicomplete_halfCov_equality_rigidity`.
   - `snc_witness_separation_C3`.
   - `minimal_halfCov_counterexample_anatomy` and `no_oriented_halfCov_counterexample_le_four`.
3. **Block 3 — All 5 Instant `NL ⇒ ES-QK` Closures + Spectral Regular `ES-QK` (Digons Allowed):**
   - `threeColorPlanar_noBichromC4_es_qk_exact`, `partialTwoTree_es_qk_two_thirds`,
     `partialFourTree_es_qk_four_sevenths`, `threeColorPlanar_es_qk_seven_twelfths`,
     `madLeFive_es_qk_coverage`, `fourCol_noBichromC4_es_qk_coverage`, and
     `spectral_regular_es_qk_bound`.
4. **Block 4 — Helium B5 Corollary 2.1 Structural Floors:**
   - `deltaIn_six_asym_le_five_structural_floors`.
5. **Block 5 — Paper 2 100% Coupled-Polytope Closure, `T₅*` Witness Separation, Statement Exports,
   Singer Independent-Set Bound, Equivariant Minimax, & Shearer/LLL `ES-QK`:**
   - `paper2_affine_coupled_polytope_master`, `paper2_prodLex_coupled_polytope_master`,
     `paper2_dirCycle_blowup_es_qk_master`, `iterC3Blowup_vecChiF_eq`.
   - `haqt_full_vs_half_witness_separation` on `T₅* = C₃[1, C₃, 1]` at `(35, 32, 11, 11, 11) / 100`.
   - `minimal_halfCov_counterexample_anatomy_of_weight`,
     `minimal_halfCov_counterexample_anatomy_for_given_weight`,
     `orientedC3_exact_invariants_and_limit`, `tournament_lex_maximizer_weighted_absorbing_king`,
     `haqt_lex_maximizer_half_king`.
   - `singer_indep_sqrt_bound`, `singer_qk_sqrt_bound`,
     `singer_prime_power_complete_with_sqrt_indep_bound`.
   - `vertexTransitive_gammaCov_eq_max_closedIn_ratio`,
     `vertexTransitive_gammaHalfCov_eq_max_halfCard_ratio`, `es_qk_of_vertexTransitive_uniform`,
     `es_qk_of_abelianCayley_uniform`, `colTransitive_qkCov_eq_kappa`.
   - `es_qk_of_shearer_acyclic_kColoring`, `es_qk_of_shearer_acyclic_twoColoring`,
     `es_qk_of_symmetric_lll_acyclic_kColoring`, `es_qk_of_symmetric_lll_acyclic_twoColoring`,
     `es_qk_of_symmetric_lll_exp_acyclic_twoColoring`,
     `es_qk_of_symmetric_lll_exp_qFree_twoColoring`.
-/

namespace DATG.Targets.ES.ClosuresAndPaper2Complete

open DATG.Core
open DATG.Core.Bridges
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.SpectralPerron
open DATG.Core.SpectralGap
open DATG.Targets.ES
open DATG.Targets.ES.AsymmetricIndegreeEight
open DATG.Targets.ES.IndegreeFive
open scoped Matrix
open DATG.Targets.ES.RenormalizationClosures
open DATG.Targets.NL.PartialFourTrees
open DATG.Targets.NL.ThreeColorPlanar
open scoped BigOperators Classical

/-! ==========================================================================
## Block 1: Paper 2 Theorem 3.3 — Line Digraphs, Kautz `K(d, k)`,
Anti-Automorphic Two-Sided QKs, & All-Prime-Power Singer `Sin(q)`
========================================================================== -/

section LineDigraphAndKautz

variable {V : Type*}

/-- Vertex type of the line digraph `L⃗(G₀)`: directed arcs of `G₀`. -/
abbrev LineVertex (G₀ : Coverage.Digraph V) : Type _ :=
  {e : V × V // G₀.adj e.1 e.2}

/-- **Line digraph `L⃗(G₀)`**: vertices are arcs `(u → v)` of `G₀`, with arc
`(u → v) ⇒ (v → w)` whenever the head of the first equals the tail of the second. -/
def lineDigraph (G₀ : Coverage.Digraph V) : Coverage.Digraph (LineVertex G₀) where
  adj e₁ e₂ := e₁.1.2 = e₂.1.1
  loopless e h := G₀.loopless e.1.1 (h ▸ e.2)

private lemma lineDigraph_lift_props [Fintype V] [DecidableEq V]
    (G₀ : Coverage.Digraph V) {S : Finset V} (hS : G₀.IsQuasiKernel S) :
    let Q_S : Finset (LineVertex G₀) := Finset.univ.filter (fun e => e.1.2 ∈ S)
    (lineDigraph G₀).IsQuasiKernel Q_S ∧
    (∀ e : LineVertex G₀, e ∈ (lineDigraph G₀).inN Q_S ↔ e.1.2 ∈ G₀.inN S) ∧
    (∀ e : LineVertex G₀, e ∈ (lineDigraph G₀).closedIn Q_S ↔ e.1.2 ∈ G₀.closedIn S) := by
  intro Q_S
  have hQ_ind : (lineDigraph G₀).IsIndep Q_S := by
    intro e₁ he₁ e₂ he₂ hadj
    have h1 : e₁.1.2 ∈ S := (Finset.mem_filter.mp he₁).2
    have h2 : e₂.1.2 ∈ S := (Finset.mem_filter.mp he₂).2
    have hhead : e₂.1.1 ∈ S := hadj ▸ h1
    exact hS.1 e₂.1.1 hhead e₂.1.2 h2 e₂.2
  have hin_iff : ∀ e : LineVertex G₀, e ∈ (lineDigraph G₀).inN Q_S ↔ e.1.2 ∈ G₀.inN S := by
    intro e
    simp only [Coverage.Digraph.mem_inN, lineDigraph, Q_S, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨e', he'S, hlink⟩
      exact ⟨e'.1.2, he'S, hlink ▸ e'.2⟩
    · rintro ⟨s, hsS, hadj⟩
      exact ⟨⟨(e.1.2, s), hadj⟩, hsS, rfl⟩
  have hcl_iff : ∀ e : LineVertex G₀,
      e ∈ (lineDigraph G₀).closedIn Q_S ↔ e.1.2 ∈ G₀.closedIn S := by
    intro e
    simp only [Coverage.Digraph.closedIn, Finset.mem_union,
      Q_S, Finset.mem_filter, Finset.mem_univ, true_and, hin_iff e]
  have hQ_abs : (lineDigraph G₀).closedIn ((lineDigraph G₀).closedIn Q_S) = Finset.univ := by
    ext e
    refine ⟨fun _ => Finset.mem_univ e, fun _ => ?_⟩
    have hy2 : e.1.2 ∈ G₀.closedIn (G₀.closedIn S) := by rw [hS.2]; exact Finset.mem_univ _
    rcases (G₀.mem_closedIn).mp hy2 with hy1 | ⟨z, hz1, hyz⟩
    · exact (lineDigraph G₀).subset_closedIn _ ((hcl_iff e).mpr hy1)
    · refine ((lineDigraph G₀).mem_closedIn).mpr (Or.inr ⟨⟨(e.1.2, z), hyz⟩, ?_, rfl⟩)
      exact (hcl_iff ⟨(e.1.2, z), hyz⟩).mpr hz1
  exact ⟨⟨hQ_ind, hQ_abs⟩, hin_iff, hcl_iff⟩

/-- **Paper 2 Theorem 3.3(1) (Full-Ball Line-Digraph Functoriality):**
For every finite loopless digraph `G₀`, `HasCovGe G₀ θ → HasCovGe (lineDigraph G₀) θ`. -/
theorem lineDigraph_cov_mono [Fintype V] [DecidableEq V]
    (G₀ : Coverage.Digraph V) {θ : ℝ} (hθ : G₀.HasCovGe θ) :
    (lineDigraph G₀).HasCovGe θ := by
  intro f hf
  let g : V → ℝ := fun y => ∑ e ∈ Finset.univ.filter (fun e : LineVertex G₀ => e.1.2 = y), f e
  have hg_nn : ∀ y : V, 0 ≤ g y := fun y => Finset.sum_nonneg fun e _ => hf e
  obtain ⟨S, hS, hScov⟩ := hθ g hg_nn
  let Q_S : Finset (LineVertex G₀) := Finset.univ.filter (fun e => e.1.2 ∈ S)
  obtain ⟨hQ_qk, _, hcl_iff⟩ := lineDigraph_lift_props G₀ hS
  refine ⟨Q_S, hQ_qk, ?_⟩
  have hsum_tot : ∑ e : LineVertex G₀, f e = ∑ y : V, g y := by
    dsimp only [g]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun e : LineVertex G₀ => e.1.2) (f := f) (fun _ _ => Finset.mem_univ _)).symm
  have hsum_cl : ∑ e ∈ (lineDigraph G₀).closedIn Q_S, f e = ∑ y ∈ G₀.closedIn S, g y := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (lineDigraph G₀).closedIn Q_S) (t := G₀.closedIn S)
      (g := fun e : LineVertex G₀ => e.1.2) (f := f) (fun e he => (hcl_iff e).mp he)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    dsimp only [g]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨(hcl_iff e).mpr (he ▸ hy), he⟩⟩
  rw [hsum_tot, hsum_cl]
  exact hScov

/-- **Paper 2 Theorem 3.3(1) (Half-Credit Line-Digraph Functoriality):**
For every finite loopless digraph `G₀`, `HasHalfCovGe G₀ θ → HasHalfCovGe (lineDigraph G₀) θ`,
and when `L⃗(G₀)` is nonempty, `G₀.gammaHalfCov ≤ (lineDigraph G₀).gammaHalfCov`. -/
theorem lineDigraph_halfCov_mono [Fintype V] [DecidableEq V]
    (G₀ : Coverage.Digraph V) {θ : ℝ} (hθ : G₀.HasHalfCovGe θ) :
    (lineDigraph G₀).HasHalfCovGe θ := by
  intro f hf
  let g : V → ℝ := fun y => ∑ e ∈ Finset.univ.filter (fun e : LineVertex G₀ => e.1.2 = y), f e
  have hg_nn : ∀ y : V, 0 ≤ g y := fun y => Finset.sum_nonneg fun e _ => hf e
  obtain ⟨S, hS, hScov⟩ := hθ g hg_nn
  let Q_S : Finset (LineVertex G₀) := Finset.univ.filter (fun e => e.1.2 ∈ S)
  obtain ⟨hQ_qk, hin_iff, _⟩ := lineDigraph_lift_props G₀ hS
  refine ⟨Q_S, hQ_qk, ?_⟩
  have hsum_tot : ∑ e : LineVertex G₀, f e = ∑ y : V, g y := by
    dsimp only [g]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun e : LineVertex G₀ => e.1.2) (f := f) (fun _ _ => Finset.mem_univ _)).symm
  have hsum_Q : ∑ e ∈ Q_S, f e = ∑ y ∈ S, g y := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Q_S) (t := S) (g := fun e : LineVertex G₀ => e.1.2) (f := f)
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    dsimp only [g]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Q_S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨he ▸ hy, he⟩⟩
  have hsum_in : ∑ e ∈ (lineDigraph G₀).inN Q_S, f e = ∑ y ∈ G₀.inN S, g y := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (lineDigraph G₀).inN Q_S) (t := G₀.inN S)
      (g := fun e : LineVertex G₀ => e.1.2) (f := f) (fun e he => (hin_iff e).mp he)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    dsimp only [g]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨(hin_iff e).mpr (he ▸ hy), he⟩⟩
  rw [Coverage.Digraph.halfWeight, hsum_tot, hsum_Q, hsum_in]
  exact hScov

/-- Real-invariant form of line-digraph monotonicity for `gammaHalfCov` and `gammaCov`. -/
theorem lineDigraph_gammaHalfCov_le [Fintype V] [DecidableEq V]
    (G₀ : Coverage.Digraph V) [Nonempty (LineVertex G₀)] :
    G₀.gammaHalfCov ≤ (lineDigraph G₀).gammaHalfCov ∧
    G₀.gammaCov ≤ (lineDigraph G₀).gammaCov := by
  have hVne : Nonempty V := ⟨(Classical.arbitrary (LineVertex G₀)).1.1⟩
  refine ⟨?_, ?_⟩
  · exact ((lineDigraph G₀).hasHalfCovGe_iff_le_gammaHalfCov G₀.gammaHalfCov).mp
      (lineDigraph_halfCov_mono G₀ ((G₀.hasHalfCovGe_iff_le_gammaHalfCov G₀.gammaHalfCov).mpr le_rfl))
  · exact ((lineDigraph G₀).hasCovGe_iff_le_gammaCov G₀.gammaCov).mp
      (lineDigraph_cov_mono G₀ ((G₀.hasCovGe_iff_le_gammaCov G₀.gammaCov).mpr le_rfl))

/-- Complete bidirected digraph `K_m^↔` on `Fin m`. -/
def completeDigraph (m : ℕ) : Coverage.Digraph (Fin m) where
  adj u v := u ≠ v
  loopless _ h := h rfl

lemma completeDigraph_hasHalfCovGe (d : ℕ) :
    (completeDigraph (d + 1)).HasHalfCovGe ((2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1))) := by
  intro f _
  let D := completeDigraph (d + 1)
  have hking : ∀ v : Fin (d + 1), D.IsKernel {v} := fun v => by
    refine ⟨D.isIndep_singleton v, ?_⟩
    ext u
    simp only [Finset.mem_univ, iff_true, Coverage.Digraph.mem_closedIn, Finset.mem_singleton,
      exists_eq_left, D, completeDigraph]
    exact em (u = v)
  have hhw : ∀ v : Fin (d + 1), D.halfWeight f {v} = (∑ u : Fin (d + 1), f u) - (1 / 2 : ℝ) * f v := by
    intro v
    have hin : D.inN {v} = Finset.univ.erase v := by
      ext u; simp [D, completeDigraph, Coverage.Digraph.mem_inN]
    rw [Coverage.Digraph.halfWeight, hin, Finset.sum_singleton]
    have hadd := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
    linarith
  obtain ⟨v₀, _, hv₀_max⟩ := (Finset.univ : Finset (Fin (d + 1))).exists_max_image
    (fun v => D.halfWeight f {v}) Finset.univ_nonempty
  refine ⟨{v₀}, D.isQuasiKernel_of_isKernel (hking v₀), ?_⟩
  have hsum : ∑ v : Fin (d + 1), D.halfWeight f {v} =
      (((d : ℝ) + 1) - 1 / 2) * ∑ u : Fin (d + 1), f u := by
    simp_rw [hhw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have hle : ∑ v : Fin (d + 1), D.halfWeight f {v} ≤ ((d : ℝ) + 1) * D.halfWeight f {v₀} := by
    calc ∑ v : Fin (d + 1), D.halfWeight f {v}
        ≤ ∑ _v : Fin (d + 1), D.halfWeight f {v₀} :=
          Finset.sum_le_sum fun v _ => hv₀_max v (Finset.mem_univ v)
      _ = ((d : ℝ) + 1) * D.halfWeight f {v₀} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + 1))]
  linarith

/-- Vertex type of the classical Kautz digraph `K(d, k)`: words of length `k` over `Fin (d + 1)`
with no two consecutive equal letters. -/
abbrev KautzVertex (d k : ℕ) : Type :=
  {w : Fin k → Fin (d + 1) // ∀ (i : ℕ) (h : i + 1 < k), w ⟨i, by omega⟩ ≠ w ⟨i + 1, h⟩}

/-- **Kautz digraph `K(d, k)`** (`d ≥ 1, k ≥ 1`): shift arcs `w₁ → w₂` whenever
`w₁(i + 1) = w₂(i)` for all `i + 1 < k` (and `w₁ ≠ w₂`). -/
def kautzDigraph (d k : ℕ) : Coverage.Digraph (KautzVertex d k) where
  adj u v := u ≠ v ∧ ∀ (i : ℕ) (h : i + 1 < k), u.1 ⟨i + 1, h⟩ = v.1 ⟨i, by omega⟩
  loopless _ h := h.1 rfl

lemma kautzVertex_nonempty {d k : ℕ} (hd : 1 ≤ d) : Nonempty (KautzVertex d k) := by
  refine ⟨⟨fun i => if i.val % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun i hi h => ?_⟩⟩
  have hval := congrArg Fin.val h
  by_cases hev : i % 2 = 0
  · have hodd : (i + 1) % 2 ≠ 0 := by omega
    simp [hev, hodd] at hval
  · have hev' : (i + 1) % 2 = 0 := by omega
    simp [hev, hev'] at hval

/-- Base isomorphism `K(d, 1) ≅ K_{d+1}^↔`. -/
def kautzOneEquivComplete (d : ℕ) : KautzVertex d 1 ≃ Fin (d + 1) where
  toFun w := w.1 ⟨0, by omega⟩
  invFun a := ⟨fun _ => a, fun i h => by omega⟩
  left_inv w := by
    apply Subtype.ext; funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi]
  right_inv _ := rfl

lemma kautzDigraph_one_eq_comap (d : ℕ) :
    kautzDigraph d 1 = (completeDigraph (d + 1)).comap (kautzOneEquivComplete d) := by
  apply Coverage.Digraph.ext
  intro u v
  simp only [kautzDigraph, Coverage.Digraph.comap, completeDigraph, kautzOneEquivComplete,
    Equiv.coe_fn_mk]
  constructor
  · rintro ⟨hne, _⟩ heq
    apply hne; apply Subtype.ext; funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi]; exact heq
  · intro hne
    exact ⟨fun h => hne (congrArg (fun x : KautzVertex d 1 => x.1 ⟨0, by omega⟩) h),
      fun i h => by omega⟩

/-- Inductive line-digraph isomorphism `K(d, k + 1) ≃ L⃗(K(d, k))` for every `k ≥ 1`. -/
def kautzSuccEquivLine (d k : ℕ) (hk : 1 ≤ k) :
    KautzVertex d (k + 1) ≃ LineVertex (kautzDigraph d k) where
  toFun w :=
    let u : KautzVertex d k :=
      ⟨fun i => w.1 ⟨i.val, by omega⟩, fun i h => w.2 i (by omega)⟩
    let v : KautzVertex d k :=
      ⟨fun i => w.1 ⟨i.val + 1, by omega⟩, fun i h => w.2 (i + 1) (by omega)⟩
    ⟨(u, v), ⟨fun huv => by
      have h0 := congrArg (fun x : KautzVertex d k => x.1 ⟨0, by omega⟩) huv
      exact w.2 0 (by omega) h0,
      fun i h => rfl⟩⟩
  invFun e :=
    ⟨fun i => if h0 : i.val = 0 then e.1.1.1 ⟨0, by omega⟩ else e.1.2.1 ⟨i.val - 1, by omega⟩,
      fun i h => by
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          by_cases hk1 : k = 1
          · subst hk1
            intro heq
            apply e.2.1; apply Subtype.ext; funext j
            have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hj]; exact heq
          · have hshift := e.2.2 0 (by omega)
            rw [← hshift]
            exact e.1.1.2 0 (by omega)
        · have hi1 : i + 1 ≠ 0 := by omega
          simp only [hi0, hi1, ↓reduceDIte]
          have hsub : i - 1 + 1 = i := by omega
          have := e.1.2.2 (i - 1) (by omega)
          simpa [hsub] using this⟩
  left_inv w := by
    apply Subtype.ext; funext i
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      exact congrArg w.1 (Fin.ext hi0.symm)
    · simp only [hi0, ↓reduceDIte]
      exact congrArg w.1 (Fin.ext (by simp; omega))
  right_inv e := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; funext i
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        exact congrArg e.1.1.1 (Fin.ext hi0.symm)
      · simp only [hi0, ↓reduceDIte]
        have hshift := e.2.2 (i.val - 1) (by omega)
        have hsub : i.val - 1 + 1 = i.val := by omega
        have h1 : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext hsub
        rw [← hshift, h1]
    · apply Subtype.ext; funext i
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]

lemma kautzDigraph_succ_iso_lineDigraph (d k : ℕ) (hk : 1 ≤ k) :
    kautzDigraph d (k + 1) = (lineDigraph (kautzDigraph d k)).comap (kautzSuccEquivLine d k hk) := by
  apply Coverage.Digraph.ext
  intro w₁ w₂
  simp only [kautzDigraph, Coverage.Digraph.comap, lineDigraph, kautzSuccEquivLine]
  constructor
  · rintro ⟨_, hshift⟩
    apply Subtype.ext; funext i
    exact hshift i.val (by omega)
  · intro heq
    have hshift : ∀ (i : ℕ) (h : i + 1 < k + 1), w₁.1 ⟨i + 1, h⟩ = w₂.1 ⟨i, by omega⟩ :=
      fun i h => congrArg (fun x : KautzVertex d k => x.1 ⟨i, by omega⟩) heq
    refine ⟨fun hw => ?_, hshift⟩
    have h0 := hshift 0 (by omega)
    rw [hw] at h0
    exact w₂.2 0 (by omega) h0.symm

/-- **Paper 2 Theorem 3.3(1) — Unconditional Kautz Digraph Renormalization Closure:**
Every Kautz digraph `K(d, k)` (`d ≥ 2, k ≥ 1`) satisfies
`HasHalfCovGe (K(d, k)) ((2d + 1) / (2(d + 1)))` and strictly `1 / 2 < γ_cov^(1/2)(K(d, k))`. -/
theorem kautz_halfCov_ge_half (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (kautzDigraph d k).HasHalfCovGe ((2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1))) ∧
    (1 / 2 : ℝ) < (2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1)) ∧
    (1 / 2 : ℝ) < (kautzDigraph d k).gammaHalfCov := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      (kautzDigraph d m).HasHalfCovGe ((2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [kautzDigraph_one_eq_comap]
        exact ((completeDigraph (d + 1)).comap_hasHalfCovGe (kautzOneEquivComplete d)).mpr
          (completeDigraph_hasHalfCovGe d)
      | succ m' =>
        have hstep := ih (by omega)
        rw [kautzDigraph_succ_iso_lineDigraph d (m' + 1) (by omega)]
        exact ((lineDigraph (kautzDigraph d (m' + 1))).comap_hasHalfCovGe
          (kautzSuccEquivLine d (m' + 1) (by omega))).mpr
          (lineDigraph_halfCov_mono (kautzDigraph d (m' + 1)) hstep)
  have hcov := hmain k hk
  have hgt : (1 / 2 : ℝ) < (2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1)) := by
    have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    rw [lt_div_iff₀ hd_pos]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : Nonempty (KautzVertex d k) := kautzVertex_nonempty (by omega)
  have hgam : (2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1)) ≤ (kautzDigraph d k).gammaHalfCov :=
    ((kautzDigraph d k).hasHalfCovGe_iff_le_gammaHalfCov _).mp hcov
  exact ⟨hcov, hgt, lt_of_lt_of_le hgt hgam⟩

end LineDigraphAndKautz

/-! ### Anti-Automorphic Vertex-Transitive Two-Sided QK Closure (Paper 2 Thm 3.3 / Neon #9 Thm 1.3(2)) -/

section AntiAutomorphicTwoSidedQK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Digraph automorphism predicate. -/
def IsDigraphAut (D : Coverage.Digraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ u v : V, D.adj (σ u) (σ v) ↔ D.adj u v

/-- Digraph anti-automorphism predicate (`σ : D ≃ D.op`). -/
def IsDigraphAntiAut (D : Coverage.Digraph V) (ι : Equiv.Perm V) : Prop :=
  ∀ u v : V, D.adj (ι u) (ι v) ↔ D.adj v u

/-- Vertex-transitivity of a digraph `D`. -/
def IsVertexTransitive (D : Coverage.Digraph V) : Prop :=
  ∀ x y : V, ∃ σ : Equiv.Perm V, IsDigraphAut D σ ∧ σ x = y

/-- Finite automorphism type of `D`. -/
abbrev DigraphAut (D : Coverage.Digraph V) : Type _ :=
  {σ : Equiv.Perm V // IsDigraphAut D σ}

omit [Fintype V] [DecidableEq V] in
private lemma aut_comap_eq (D : Coverage.Digraph V) (σ : DigraphAut D) :
    D.comap σ.1 = D := by
  apply Coverage.Digraph.ext; intro u v; exact σ.2 u v

omit [DecidableEq V] in
private lemma aut_inN_map (D : Coverage.Digraph V) (σ : DigraphAut D) (Q : Finset V) :
    D.inN (Q.map σ.1.toEmbedding) = (D.inN Q).map σ.1.toEmbedding := by
  have h := D.comap_inN_map σ.1 Q
  rw [aut_comap_eq D σ] at h
  exact h.symm

private lemma aut_isQuasiKernel_map (D : Coverage.Digraph V) (σ : DigraphAut D)
    {Q : Finset V} (hQ : D.IsQuasiKernel Q) :
    D.IsQuasiKernel (Q.map σ.1.toEmbedding) := by
  have h := (D.comap_isQuasiKernel σ.1 (Q := Q)).mp
  rw [aut_comap_eq D σ] at h
  exact h hQ

/-- Double-counting orbit-averaging identity on vertex-transitive digraphs:
for any `S : Finset V`, every vertex lies in the exact same number of `Aut(D)`-translates of `S`. -/
private lemma vertexTransitive_aut_count_const [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) (S : Finset V) (v : V) :
    Fintype.card V * (Finset.univ.filter (fun σ : DigraphAut D => v ∈ S.map σ.1.toEmbedding)).card =
      Fintype.card (DigraphAut D) * S.card := by
  let cnt (w : V) : ℕ := (Finset.univ.filter (fun σ : DigraphAut D => w ∈ S.map σ.1.toEmbedding)).card
  have hconst : ∀ w : V, cnt w = cnt v := by
    intro w
    obtain ⟨τ, hτ_aut, hτ_vw⟩ := hvt v w
    let τ_aut : DigraphAut D := ⟨τ, hτ_aut⟩
    let φ : DigraphAut D → DigraphAut D := fun σ =>
      ⟨τ * σ.1, fun a b => (hτ_aut _ _).trans (σ.2 a b)⟩
    have hφ_inj : Function.Injective φ := by
      intro σ₁ σ₂ h
      apply Subtype.ext
      have hmul : τ * σ₁.1 = τ * σ₂.1 := congrArg Subtype.val h
      exact mul_left_cancel hmul
    have hφ_map : (Finset.univ.filter (fun σ : DigraphAut D => v ∈ S.map σ.1.toEmbedding)).image φ =
        Finset.univ.filter (fun σ : DigraphAut D => w ∈ S.map σ.1.toEmbedding) := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨σ₀, ⟨x, hxS, hxv⟩, rfl⟩
        exact ⟨x, hxS, by change τ (σ₀.1 x) = w; rw [hxv, hτ_vw]⟩
      · rintro ⟨x, hxS, hxw⟩
        have hτinv_aut : IsDigraphAut D τ.symm := fun a b => by
          have := (hτ_aut (τ.symm a) (τ.symm b)).symm
          simpa using this
        refine ⟨⟨τ.symm * σ.1, fun a b => (hτinv_aut _ _).trans (σ.2 a b)⟩,
          ⟨x, hxS, by change τ.symm (σ.1 x) = v; rw [hxw, ← hτ_vw, Equiv.symm_apply_apply]⟩, ?_⟩
        apply Subtype.ext; ext y; simp [φ]
    dsimp only [cnt]
    rw [← hφ_map, Finset.card_image_of_injective _ hφ_inj]
  have hsum_dbl : ∑ w : V, cnt w = Fintype.card (DigraphAut D) * S.card := by
    have h1 : ∀ w : V, cnt w = ∑ σ : DigraphAut D, if w ∈ S.map σ.1.toEmbedding then 1 else 0 :=
      fun w => by simp [cnt]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ σ : DigraphAut D,
        (∑ w : V, if w ∈ S.map σ.1.toEmbedding then 1 else 0) = S.card := fun σ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        show Finset.univ.filter (fun w => w ∈ S.map σ.1.toEmbedding) = S.map σ.1.toEmbedding by
          ext w; simp, Finset.card_map]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hsum_dbl]
  have hconst_sum : ∑ w : V, cnt w = Fintype.card V * cnt v := by
    rw [Finset.sum_congr rfl fun w _ => hconst w, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hconst_sum.symm

/-- **Vertex-Transitive Single-QK Averaging Floor:**
If `D` is vertex-transitive and `Q ∈ QK(D)`, then
`HasHalfCovGe D ((|I_D(Q)| + (1/2) * |Q|) / |V|)`. -/
theorem vertexTransitive_halfCov_of_single [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) {Q : Finset V} (hQ : D.IsQuasiKernel Q) :
    D.HasHalfCovGe (((D.inN Q).card + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ)) := by
  intro f hf
  have hAut_ne : Nonempty (DigraphAut D) := ⟨⟨1, fun _ _ => Iff.rfl⟩⟩
  have hAut_pos : (0 : ℝ) < (Fintype.card (DigraphAut D) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_aut : ∑ σ : DigraphAut D, D.halfWeight f (Q.map σ.1.toEmbedding) =
      ((Fintype.card (DigraphAut D) : ℝ) *
        (((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ)) *
        ∑ v : V, f v := by
    have hterm : ∀ σ : DigraphAut D,
        D.halfWeight f (Q.map σ.1.toEmbedding) =
          (∑ v : V, if v ∈ (D.inN Q).map σ.1.toEmbedding then f v else 0) +
          (1 / 2 : ℝ) * ∑ v : V, if v ∈ Q.map σ.1.toEmbedding then f v else 0 := fun σ => by
      rw [Coverage.Digraph.halfWeight, aut_inN_map D σ Q,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsw1 : (∑ σ : DigraphAut D, ∑ v : V, if v ∈ (D.inN Q).map σ.1.toEmbedding then f v else 0) =
        ∑ v : V, ∑ σ : DigraphAut D, if v ∈ (D.inN Q).map σ.1.toEmbedding then f v else 0 :=
      Finset.sum_comm
    have hsw2 : (∑ σ : DigraphAut D, ∑ v : V, if v ∈ Q.map σ.1.toEmbedding then f v else 0) =
        ∑ v : V, ∑ σ : DigraphAut D, if v ∈ Q.map σ.1.toEmbedding then f v else 0 :=
      Finset.sum_comm
    rw [hsw1, hsw2]
    have hcount_in : ∀ v : V,
        (∑ σ : DigraphAut D, if v ∈ (D.inN Q).map σ.1.toEmbedding then f v else 0) =
          ((Fintype.card (DigraphAut D) : ℝ) * ((D.inN Q).card : ℝ) / (Fintype.card V : ℝ)) * f v := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := vertexTransitive_aut_count_const D hvt (D.inN Q) v
      have hcr : (Fintype.card V : ℝ) *
          ((Finset.univ.filter (fun σ : DigraphAut D => v ∈ (D.inN Q).map σ.1.toEmbedding)).card : ℝ) =
          (Fintype.card (DigraphAut D) : ℝ) * ((D.inN Q).card : ℝ) := by exact_mod_cast hc
      have hdiv : ((Finset.univ.filter (fun σ : DigraphAut D =>
            v ∈ (D.inN Q).map σ.1.toEmbedding)).card : ℝ) =
          (Fintype.card (DigraphAut D) : ℝ) * ((D.inN Q).card : ℝ) / (Fintype.card V : ℝ) := by
        rw [eq_div_iff (ne_of_gt hV_pos), mul_comm]; exact hcr
      rw [hdiv]
    have hcount_Q : ∀ v : V,
        (∑ σ : DigraphAut D, if v ∈ Q.map σ.1.toEmbedding then f v else 0) =
          ((Fintype.card (DigraphAut D) : ℝ) * (Q.card : ℝ) / (Fintype.card V : ℝ)) * f v := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := vertexTransitive_aut_count_const D hvt Q v
      have hcr : (Fintype.card V : ℝ) *
          ((Finset.univ.filter (fun σ : DigraphAut D => v ∈ Q.map σ.1.toEmbedding)).card : ℝ) =
          (Fintype.card (DigraphAut D) : ℝ) * (Q.card : ℝ) := by exact_mod_cast hc
      have hdiv : ((Finset.univ.filter (fun σ : DigraphAut D =>
            v ∈ Q.map σ.1.toEmbedding)).card : ℝ) =
          (Fintype.card (DigraphAut D) : ℝ) * (Q.card : ℝ) / (Fintype.card V : ℝ) := by
        rw [eq_div_iff (ne_of_gt hV_pos), mul_comm]; exact hcr
      rw [hdiv]
    simp_rw [hcount_in, hcount_Q, ← Finset.mul_sum]
    ring
  obtain ⟨σ₀, _, hσ₀_max⟩ := (Finset.univ : Finset (DigraphAut D)).exists_max_image
    (fun σ => D.halfWeight f (Q.map σ.1.toEmbedding)) Finset.univ_nonempty
  refine ⟨Q.map σ₀.1.toEmbedding, aut_isQuasiKernel_map D σ₀ hQ, ?_⟩
  have hle : ∑ σ : DigraphAut D, D.halfWeight f (Q.map σ.1.toEmbedding) ≤
      (Fintype.card (DigraphAut D) : ℝ) * D.halfWeight f (Q.map σ₀.1.toEmbedding) := by
    calc ∑ σ : DigraphAut D, D.halfWeight f (Q.map σ.1.toEmbedding)
        ≤ ∑ _σ : DigraphAut D, D.halfWeight f (Q.map σ₀.1.toEmbedding) :=
          Finset.sum_le_sum fun σ _ => hσ₀_max σ (Finset.mem_univ σ)
      _ = (Fintype.card (DigraphAut D) : ℝ) * D.halfWeight f (Q.map σ₀.1.toEmbedding) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_aut] at hle
  have hmul : (Fintype.card (DigraphAut D) : ℝ) *
      ((((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v) ≤
      (Fintype.card (DigraphAut D) : ℝ) * D.halfWeight f (Q.map σ₀.1.toEmbedding) := by
    have heq : (Fintype.card (DigraphAut D) : ℝ) *
        ((((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v) =
        ((Fintype.card (DigraphAut D) : ℝ) *
          (((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ)) * ∑ v : V, f v := by
      ring
    linarith
  exact le_of_mul_le_mul_left hmul hAut_pos

/-- **Vertex-Transitive Pair-QK Averaging Floor:**
If `D` is vertex-transitive and `Q₁, Q₂ ∈ QK(D)`, then
`HasHalfCovGe D ((h(Q₁) + h(Q₂)) / (2 * |V|))`. -/
theorem vertexTransitive_halfCov_of_pair [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) {Q₁ Q₂ : Finset V}
    (hQ₁ : D.IsQuasiKernel Q₁) (hQ₂ : D.IsQuasiKernel Q₂) :
    D.HasHalfCovGe
      ((((D.inN Q₁).card + (1 / 2 : ℝ) * (Q₁.card : ℝ)) +
        ((D.inN Q₂).card + (1 / 2 : ℝ) * (Q₂.card : ℝ))) / (2 * (Fintype.card V : ℝ))) := by
  intro f hf
  obtain ⟨R₁, hR₁, hcov₁⟩ := vertexTransitive_halfCov_of_single D hvt hQ₁ f hf
  obtain ⟨R₂, hR₂, hcov₂⟩ := vertexTransitive_halfCov_of_single D hvt hQ₂ f hf
  by_cases hle : D.halfWeight f R₁ ≤ D.halfWeight f R₂
  · refine ⟨R₂, hR₂, ?_⟩
    have havg : ((((D.inN Q₁).card : ℝ) + (1 / 2 : ℝ) * (Q₁.card : ℝ)) +
          (((D.inN Q₂).card : ℝ) + (1 / 2 : ℝ) * (Q₂.card : ℝ))) / (2 * (Fintype.card V : ℝ)) *
          ∑ v : V, f v =
        (1 / 2 : ℝ) *
          ((((D.inN Q₁).card : ℝ) + (1 / 2 : ℝ) * (Q₁.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v +
           (((D.inN Q₂).card : ℝ) + (1 / 2 : ℝ) * (Q₂.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v) := by
      ring
    linarith
  · refine ⟨R₁, hR₁, ?_⟩
    have havg : ((((D.inN Q₁).card : ℝ) + (1 / 2 : ℝ) * (Q₁.card : ℝ)) +
          (((D.inN Q₂).card : ℝ) + (1 / 2 : ℝ) * (Q₂.card : ℝ))) / (2 * (Fintype.card V : ℝ)) *
          ∑ v : V, f v =
        (1 / 2 : ℝ) *
          ((((D.inN Q₁).card : ℝ) + (1 / 2 : ℝ) * (Q₁.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v +
           (((D.inN Q₂).card : ℝ) + (1 / 2 : ℝ) * (Q₂.card : ℝ)) / (Fintype.card V : ℝ) * ∑ v : V, f v) := by
      ring
    linarith

/-- Extending any independent set `Q` to an inclusion-maximal independent set `Q̂ ⊇ Q`. -/
lemma exists_maximal_indep_superset (D : Coverage.Digraph V) {Q : Finset V} (hQ : D.IsIndep Q) :
    ∃ Q' : Finset V, Q ⊆ Q' ∧ D.IsIndep Q' ∧
      ∀ v : V, v ∈ Q' ∨ v ∈ D.inN Q' ∨ v ∈ D.outN Q' := by
  let cands : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun S => Q ⊆ S ∧ D.IsIndep S)
  have hQ_mem : Q ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ Q), Finset.Subset.rfl, hQ⟩
  obtain ⟨Q', hQ'_mem, hQ'_max⟩ := cands.exists_max_image Finset.card ⟨Q, hQ_mem⟩
  rcases (Finset.mem_filter.mp hQ'_mem).2 with ⟨hQQ', hQ'_ind⟩
  refine ⟨Q', hQQ', hQ'_ind, fun v => ?_⟩
  by_cases hv : v ∈ Q'
  · exact Or.inl hv
  · by_contra hno
    push Not at hno
    rcases hno with ⟨_, hnotin, hnotout⟩
    have hins_ind : D.IsIndep (insert v Q') := by
      intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact D.loopless _ hadj
      · exact hnotin ((D.mem_inN).mpr ⟨y, hy', hadj⟩)
      · exact hnotout ((D.mem_outN).mpr ⟨x, hx', hadj⟩)
      · exact hQ'_ind x hx' y hy' hadj
    have hins_mem : insert v Q' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hQQ'.trans (Finset.subset_insert v Q'),
        hins_ind⟩
    have hle := hQ'_max (insert v Q') hins_mem
    rw [Finset.card_insert_of_notMem hv] at hle
    omega

/-- **Paper 2 Theorem 3.3 / Neon #9 Theorem 1.3(2) — Anti-Automorphic Vertex-Transitive
Two-Sided QK Renormalization Closure:**
Every finite vertex-transitive digraph `D` admitting an anti-automorphism `ι : D ≃ D.op` and a
two-sided quasi-kernel `Q ∈ QK(D) ∩ QK(D.op)` satisfies `HasHalfCovGe D (1 / 2)` and
`(1 / 2 : ℝ) ≤ D.gammaHalfCov`. -/
theorem antiAutomorphic_twoSidedQK_halfCov_ge_half [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D)
    (ι : Equiv.Perm V) (hι : IsDigraphAntiAut D ι)
    {Q : Finset V} (hQ : D.IsQuasiKernel Q) (hQ_op : D.op.IsQuasiKernel Q) :
    D.HasHalfCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaHalfCov := by
  obtain ⟨Q', hQQ', hQ'_ind, hQ'_max⟩ := exists_maximal_indep_superset D hQ.1
  have hQ'_qk : D.IsQuasiKernel Q' := ⟨hQ'_ind, by
    apply Finset.eq_univ_iff_forall.mpr; intro v
    have hv : v ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ v
    exact D.closedIn_mono (D.closedIn_mono hQQ') hv⟩
  have hQ'_op_qk : D.op.IsQuasiKernel Q' := ⟨fun u hu v hv hadj => hQ'_ind v hv u hu hadj, by
    apply Finset.eq_univ_iff_forall.mpr; intro v
    have hv : v ∈ D.op.closedIn (D.op.closedIn Q) := by rw [hQ_op.2]; exact Finset.mem_univ v
    exact D.op.closedIn_mono (D.op.closedIn_mono hQQ') hv⟩
  have hcomap_op : D.comap ι = D.op := by
    apply Coverage.Digraph.ext; intro u v; exact hι u v
  let Q₂ : Finset V := Q'.map ι.toEmbedding
  have hQ₂_qk : D.IsQuasiKernel Q₂ := by
    have h := (D.comap_isQuasiKernel ι (Q := Q')).mp
    rw [hcomap_op] at h
    exact h hQ'_op_qk
  have hQ₂_card : Q₂.card = Q'.card := Finset.card_map _
  have hQ₂_in : (D.inN Q₂).card = (D.outN Q').card := by
    have h := D.comap_inN_map ι Q'
    rw [hcomap_op] at h
    have hin_op : D.op.inN Q' = D.outN Q' := by
      ext u; simp [Coverage.Digraph.mem_inN, Coverage.Digraph.mem_outN, Coverage.Digraph.op]
    rw [← h, Finset.card_map, hin_op]
  have hcov_sum : Fintype.card V ≤ (D.inN Q').card + (D.outN Q').card + Q'.card := by
    have huniv : Finset.univ ⊆ (D.inN Q' ∪ D.outN Q') ∪ Q' := fun v _ => by
      rcases hQ'_max v with h | h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ ((D.inN Q' ∪ D.outN Q') ∪ Q').card := Finset.card_le_card huniv
      _ ≤ (D.inN Q' ∪ D.outN Q').card + Q'.card := Finset.card_union_le _ _
      _ ≤ (D.inN Q').card + (D.outN Q').card + Q'.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hpair := vertexTransitive_halfCov_of_pair D hvt hQ'_qk hQ₂_qk
  have hge_half : (1 / 2 : ℝ) ≤
      ((((D.inN Q').card : ℝ) + (1 / 2 : ℝ) * (Q'.card : ℝ)) +
        (((D.inN Q₂).card : ℝ) + (1 / 2 : ℝ) * (Q₂.card : ℝ))) / (2 * (Fintype.card V : ℝ)) := by
    rw [hQ₂_in, hQ₂_card]
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card V : ℝ))]
    have hcov_r : (Fintype.card V : ℝ) ≤
        ((D.inN Q').card : ℝ) + ((D.outN Q').card : ℝ) + (Q'.card : ℝ) := by
      exact_mod_cast hcov_sum
    linarith
  have hhalf := D.hasHalfCovGe_mono hpair hge_half
  exact ⟨hhalf, (D.hasHalfCovGe_iff_le_gammaHalfCov (1 / 2 : ℝ)).mp hhalf⟩

/-- Abelian Cayley digraph `Cay(G, S)` with `adj x y ↔ y - x ∈ S`. -/
def abelianCayley {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (h0 : (0 : G) ∉ S) :
    Coverage.Digraph G where
  adj x y := y - x ∈ S
  loopless x h := h0 (by simpa using h)

lemma abelianCayley_isVertexTransitive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) : IsVertexTransitive (abelianCayley S h0) := by
  intro x y
  refine ⟨Equiv.addRight (y - x), fun u v => ?_, by simp⟩
  simp [abelianCayley, add_sub_add_right_eq_sub]

lemma abelianCayley_neg_isAntiAut {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) : IsDigraphAntiAut (abelianCayley S h0) (Equiv.neg G) := by
  intro u v
  simp only [abelianCayley, Equiv.neg_apply]
  have h : -v - -u = u - v := by abel
  rw [h]

/-- Corollary: Every abelian Cayley digraph with a two-sided QK satisfies `HasHalfCovGe (1 / 2)`. -/
theorem abelianCayley_twoSidedQK_halfCov_ge_half {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) (h0 : (0 : G) ∉ S) {Q : Finset G}
    (hQ : (abelianCayley S h0).IsQuasiKernel Q) (hQ_op : (abelianCayley S h0).op.IsQuasiKernel Q) :
    (abelianCayley S h0).HasHalfCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (abelianCayley S h0).gammaHalfCov :=
  antiAutomorphic_twoSidedQK_halfCov_ge_half (abelianCayley S h0)
    (abelianCayley_isVertexTransitive S h0) (Equiv.neg G) (abelianCayley_neg_isAntiAut S h0)
    hQ hQ_op

/-- Corollary: Every dense `d`-regular vertex-transitive digraph (`2 * d + 1 ≥ n`) satisfies
`HasHalfCovGe (1 / 2)`. -/
theorem vertexTransitive_dense_halfCov_ge_half [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) {d : ℕ} (hin : ∀ v : V, (D.inN {v}).card = d)
    (hdense : Fintype.card V ≤ 2 * d + 1) :
    D.HasHalfCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaHalfCov := by
  obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
  obtain ⟨x, hxQ⟩ := D.nonempty_of_isQuasiKernel hQ
  have h1 : 1 ≤ Q.card := Finset.card_pos.mpr ⟨x, hxQ⟩
  have h2 : d ≤ (D.inN Q).card := by
    rw [← hin x]
    exact Finset.card_le_card (D.inN_mono (Finset.singleton_subset_iff.mpr hxQ))
  have hsingle := vertexTransitive_halfCov_of_single D hvt hQ
  have hge : (1 / 2 : ℝ) ≤ (((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) / (Fintype.card V : ℝ) := by
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hV_pos]
    have h1r : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast h1
    have h2r : (d : ℝ) ≤ ((D.inN Q).card : ℝ) := by exact_mod_cast h2
    have h3r : (Fintype.card V : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hdense
    linarith
  have hhalf := D.hasHalfCovGe_mono hsingle hge
  exact ⟨hhalf, (D.hasHalfCovGe_iff_le_gammaHalfCov (1 / 2 : ℝ)).mp hhalf⟩

end AntiAutomorphicTwoSidedQK

/-! ### All-Prime-Power Singer Projective-Plane Oriented Digraphs `Sin(q)` (Paper 2 Thm 3.3(2)) -/

section SingerDigraphs

/-- A **Singer planar difference set** of order `q ≥ 2` in `ZMod (q^2 + q + 1)`:
`|S| = q + 1`, and every nonzero residue has a unique representation `a - b` with `a, b ∈ S`. -/
def IsSingerDiffSet (q : ℕ) (S : Finset (ZMod (q ^ 2 + q + 1))) : Prop :=
  2 ≤ q ∧
  S.card = q + 1 ∧
  ∀ d : ZMod (q ^ 2 + q + 1), d ≠ 0 →
    ∃! p : ZMod (q ^ 2 + q + 1) × ZMod (q ^ 2 + q + 1),
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 - p.2 = d

/-- An **oriented Singer difference set**: `IsSingerDiffSet q S`, `0 ∉ S`, and `S ∩ (-S) = ∅`. -/
def IsOrientedSingerDiffSet (q : ℕ) (S : Finset (ZMod (q ^ 2 + q + 1))) : Prop :=
  IsSingerDiffSet q S ∧ (0 : ZMod (q ^ 2 + q + 1)) ∉ S ∧ ∀ s ∈ S, -s ∉ S

/-- The **Singer projective-plane oriented digraph** `Sin(q) = Cay(ZMod (q^2 + q + 1), S')`. -/
def singerDigraph {q : ℕ} (S' : Finset (ZMod (q ^ 2 + q + 1)))
    (h0 : (0 : ZMod (q ^ 2 + q + 1)) ∉ S') : Coverage.Digraph (ZMod (q ^ 2 + q + 1)) :=
  abelianCayley S' h0

private lemma singer_n_pos (q : ℕ) : 0 < q ^ 2 + q + 1 := by positivity

private lemma singer_n_odd (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  have hev : Even (q ^ 2 + q) := by
    rw [show q ^ 2 + q = q * (q + 1) by ring]
    exact Nat.even_mul_succ_self q
  rcases hev with ⟨m, hm⟩
  exact ⟨m, by omega⟩

private lemma singer_shift_preserves {q : ℕ} {S : Finset (ZMod (q ^ 2 + q + 1))}
    (hS : IsSingerDiffSet q S) (c : ZMod (q ^ 2 + q + 1)) :
    IsSingerDiffSet q (S.image (· + c)) := by
  rcases hS with ⟨hq, hcard, huniq⟩
  refine ⟨hq, ?_, fun d hd => ?_⟩
  · rw [Finset.card_image_of_injective S (fun _ _ h => add_right_cancel h), hcard]
  · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hrest⟩ := huniq d hd
    refine ⟨(a + c, b + c), ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb,
      by rw [add_sub_add_right_eq_sub, hab]⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hb', hab'⟩
    rcases Finset.mem_image.mp ha' with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b₀, hb₀, rfl⟩
    rw [add_sub_add_right_eq_sub] at hab'
    have heq := hrest (a₀, b₀) ⟨ha₀, hb₀, hab'⟩
    have hae : a₀ = a := congrArg Prod.fst heq
    have hbe : b₀ = b := congrArg Prod.snd heq
    rw [hae, hbe]

private lemma singer_sidon {q : ℕ} {S : Finset (ZMod (q ^ 2 + q + 1))}
    (hS : IsSingerDiffSet q S) {a b c d : ZMod (q ^ 2 + q + 1)}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · left; exact ⟨hac, add_left_cancel (hac ▸ heq)⟩
  · right
    have hsub : a - c ≠ 0 := sub_ne_zero.mpr hac
    have hdiff : d - b = a - c := by
      have := congrArg (fun x => x - c - b) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
    obtain ⟨_, _, huniq⟩ := hS
    obtain ⟨p, _, hp⟩ := huniq (a - c) hsub
    have h1 := hp (a, c) ⟨ha, hc, rfl⟩
    have h2 := hp (d, b) ⟨hd, hb, hdiff⟩
    have hpair : (a, c) = (d, b) := h1.trans h2.symm
    exact ⟨congrArg Prod.fst hpair, (congrArg Prod.snd hpair).symm⟩

private lemma singer_sumset_card_le {q : ℕ} {S : Finset (ZMod (q ^ 2 + q + 1))}
    (hS : IsSingerDiffSet q S) :
    2 * ((S ×ˢ S).image (fun p => p.1 + p.2)).card ≤ (q + 1) * (q + 2) := by
  let diag : Finset (ZMod (q ^ 2 + q + 1)) := S.image (fun a => a + a)
  let off : Finset (ZMod (q ^ 2 + q + 1)) := S.offDiag.image (fun p => p.1 + p.2)
  have hsub : (S ×ˢ S).image (fun p => p.1 + p.2) ⊆ diag ∪ off := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    by_cases h : a = b
    · subst h; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, h⟩, rfl⟩)
  have hdiag : diag.card ≤ q + 1 := Finset.card_image_le.trans hS.2.1.le
  -- Every element `x ∈ off` has at least `2` preimages `(a, b)` and `(b, a)` in `S.offDiag`.
  have hoff : 2 * off.card ≤ S.offDiag.card := by
    let fib (x : ZMod (q ^ 2 + q + 1)) : Finset (ZMod (q ^ 2 + q + 1) × ZMod (q ^ 2 + q + 1)) :=
      S.offDiag.filter (fun p => p.1 + p.2 = x)
    have hdisj : Set.PairwiseDisjoint (↑off : Set (ZMod (q ^ 2 + q + 1))) fib := fun x _ y _ hxy =>
      Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hxy ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hge2 : ∀ x ∈ off, 2 ≤ (fib x).card := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_offDiag.mp hab with ⟨ha, hb, hne⟩
      have hp1 : (a, b) ∈ fib (a + b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩
      have hp2 : (b, a) ∈ fib (a + b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩, add_comm b a⟩
      have hpair_ne : (a, b) ≠ (b, a) := fun h => hne (congrArg Prod.fst h)
      have hsub2 : ({(a, b), (b, a)} : Finset _) ⊆ fib (a + b) := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hp1
        · rw [Finset.mem_singleton.mp hp']; exact hp2
      calc 2 = ({(a, b), (b, a)} : Finset _).card := (Finset.card_pair hpair_ne).symm
        _ ≤ (fib (a + b)).card := Finset.card_le_card hsub2
    calc 2 * off.card = ∑ _x ∈ off, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ off, (fib x).card := Finset.sum_le_sum hge2
      _ = (off.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.offDiag.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hoff_card : S.offDiag.card = (q + 1) * q := by
    rw [Finset.offDiag_card, hS.2.1]
    have hmul : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
    omega
  have hle_u : ((S ×ˢ S).image (fun p => p.1 + p.2)).card ≤ diag.card + off.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le diag off)
  nlinarith

/-- **Oriented Shift Existence (Paper 2 Thm 3.3(2) / Neon #9 Thm 1.3(3)):**
Every Singer planar difference set `S` of order `q ≥ 2` admits at least `q * (q - 1) / 2 ≥ 1`
shifts `c` making `S + c` an oriented Singer difference set (`0 ∉ S + c` and `(S + c) ∩ -(S + c) = ∅`). -/
theorem exists_oriented_singer_shift {q : ℕ} {S : Finset (ZMod (q ^ 2 + q + 1))}
    (hS : IsSingerDiffSet q S) :
    ∃ c : ZMod (q ^ 2 + q + 1), IsOrientedSingerDiffSet q (S.image (· + c)) := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let n := q ^ 2 + q + 1
  let sumSet : Finset (ZMod n) := (S ×ˢ S).image (fun p => p.1 + p.2)
  have hcard_lt : sumSet.card < Fintype.card (ZMod n) := by
    have hle : 2 * sumSet.card ≤ (q + 1) * (q + 2) := singer_sumset_card_le hS
    have hcardZ : Fintype.card (ZMod n) = n := ZMod.card n
    have hq2 := hS.1
    rw [hcardZ]
    have h2 : (q + 1) * (q + 2) < 2 * n := by dsimp only [n]; nlinarith
    omega
  have hex_miss : ∃ y : ZMod n, y ∉ sumSet := by
    by_contra hall; push Not at hall
    have heq : sumSet = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hcard_lt
    exact lt_irrefl _ hcard_lt
  obtain ⟨y, hy_miss⟩ := hex_miss
  have hcop : Nat.Coprime 2 n := by
    obtain ⟨m, hm⟩ := singer_n_odd q
    change Nat.Coprime 2 (q ^ 2 + q + 1)
    rw [hm, Nat.coprime_two_left]
    exact ⟨m, rfl⟩
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  let c : ZMod n := -(u2⁻¹ : (ZMod n)ˣ) * y
  have h2c : -(2 * c) = y := by
    have hu2 : (u2 : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    dsimp only [c]
    calc -(2 * (-(u2⁻¹ : (ZMod n)ˣ) * y))
        = ((u2 : ZMod n) * (u2⁻¹ : (ZMod n)ˣ)) * y := by rw [hu2]; ring
      _ = 1 * y := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = y := one_mul y
  refine ⟨c, singer_shift_preserves hS c, ?_, ?_⟩
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨a, haS, hac⟩
    apply hy_miss
    refine Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨haS, haS⟩, ?_⟩
    rw [← h2c]
    have h1 : a = -c := eq_neg_of_add_eq_zero_left hac
    rw [h1]; ring
  · intro x hx hnegx
    rcases Finset.mem_image.mp hx with ⟨a, haS, rfl⟩
    rcases Finset.mem_image.mp hnegx with ⟨b, hbS, hbc⟩
    apply hy_miss
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haS, hbS⟩, ?_⟩
    rw [← h2c]
    have h1 : a + c + (b + c) = 0 := by rw [hbc]; ring
    have h2 : a + b + 2 * c = 0 := by
      calc a + b + 2 * c = a + c + (b + c) := by ring
        _ = 0 := h1
    exact eq_neg_of_add_eq_zero_left h2

section SingerProperties

variable {q : ℕ} {S' : Finset (ZMod (q ^ 2 + q + 1))}

private lemma singer_outN_eq (hS' : IsOrientedSingerDiffSet q S') (x : ZMod (q ^ 2 + q + 1)) :
    (singerDigraph S' hS'.2.1).outN {x} = S'.image (fun s => x + s) := by
  ext y
  simp only [Coverage.Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, Finset.mem_image,
    singerDigraph, abelianCayley]
  constructor
  · intro hy; exact ⟨y - x, hy, add_sub_cancel x y⟩
  · rintro ⟨s, hs, rfl⟩; simpa using hs

private lemma singer_inN_eq (hS' : IsOrientedSingerDiffSet q S') (x : ZMod (q ^ 2 + q + 1)) :
    (singerDigraph S' hS'.2.1).inN {x} = S'.image (fun s => x - s) := by
  ext y
  simp only [Coverage.Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, Finset.mem_image,
    singerDigraph, abelianCayley]
  constructor
  · intro hy; exact ⟨x - y, hy, sub_sub_cancel x y⟩
  · rintro ⟨s, hs, rfl⟩; simpa using hs

lemma singer_outDeg (hS' : IsOrientedSingerDiffSet q S') (x : ZMod (q ^ 2 + q + 1)) :
    ((singerDigraph S' hS'.2.1).outN {x}).card = q + 1 := by
  rw [singer_outN_eq hS' x, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  exact hS'.1.2.1

lemma singer_inDeg (hS' : IsOrientedSingerDiffSet q S') (x : ZMod (q ^ 2 + q + 1)) :
    ((singerDigraph S' hS'.2.1).inN {x}).card = q + 1 := by
  rw [singer_inN_eq hS' x, Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)]
  exact hS'.1.2.1

lemma singer_isOriented (hS' : IsOrientedSingerDiffSet q S') :
    IsOriented (singerDigraph S' hS'.2.1) := by
  intro u v huv hvu
  have hneg : -(v - u) = u - v := by abel
  exact hS'.2.2 (v - u) huv (hneg ▸ hvu)

lemma singer_inter_outN_card (hS' : IsOrientedSingerDiffSet q S')
    {x y : ZMod (q ^ 2 + q + 1)} (hxy : x ≠ y) :
    ((singerDigraph S' hS'.2.1).outN {x} ∩ (singerDigraph S' hS'.2.1).outN {y}).card = 1 := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := hS'.1.2.2 (y - x) (sub_ne_zero.mpr hxy.symm)
  have heq : (singerDigraph S' hS'.2.1).outN {x} ∩ (singerDigraph S' hS'.2.1).outN {y} = {x + a} := by
    ext z
    simp only [Finset.mem_inter, Coverage.Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
      singerDigraph, abelianCayley]
    constructor
    · rintro ⟨hzx, hzy⟩
      have hdiff : (z - x) - (z - y) = y - x := by abel
      have hp := huniq (z - x, z - y) ⟨hzx, hzy, hdiff⟩
      have hae : z - x = a := congrArg Prod.fst hp
      exact eq_add_of_sub_eq' hae
    · rintro rfl
      refine ⟨by simpa using ha, ?_⟩
      have h1 : x + a - y = b := by
        have := congrArg (fun t => t + b - (y - x)) hab
        calc x + a - y = a - (y - x) := by abel
          _ = a - (a - b) := by rw [hab]
          _ = b := by abel
      rw [h1]; exact hb
  rw [heq, Finset.card_singleton]

lemma singer_inter_inN_card (hS' : IsOrientedSingerDiffSet q S')
    {x y : ZMod (q ^ 2 + q + 1)} (hxy : x ≠ y) :
    ((singerDigraph S' hS'.2.1).inN {x} ∩ (singerDigraph S' hS'.2.1).inN {y}).card = 1 := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := hS'.1.2.2 (x - y) (sub_ne_zero.mpr hxy)
  have heq : (singerDigraph S' hS'.2.1).inN {x} ∩ (singerDigraph S' hS'.2.1).inN {y} = {x - a} := by
    ext z
    simp only [Finset.mem_inter, Coverage.Digraph.mem_inN, Finset.mem_singleton, exists_eq_left,
      singerDigraph, abelianCayley]
    constructor
    · rintro ⟨hxz, hyz⟩
      have hdiff : (x - z) - (y - z) = x - y := by abel
      have hp := huniq (x - z, y - z) ⟨hxz, hyz, hdiff⟩
      have hae : x - z = a := congrArg Prod.fst hp
      calc z = x - (x - z) := by abel
        _ = x - a := by rw [hae]
    · rintro rfl
      refine ⟨by simpa using ha, ?_⟩
      have h1 : y - (x - a) = b := by
        calc y - (x - a) = a - (x - y) := by abel
          _ = a - (a - b) := by rw [hab]
          _ = b := by abel
      rw [h1]; exact hb
  rw [heq, Finset.card_singleton]

/-- **Strong connectivity of `Sin(q)`** (Paper 2 Thm 3.3(2)). -/
theorem singer_isStrong (hS' : IsOrientedSingerDiffSet q S') :
    (singerDigraph S' hS'.2.1).IsStronglyConnected := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let D := singerDigraph S' hS'.2.1
  have hstep_pos : ∀ (x s : ZMod (q ^ 2 + q + 1)), s ∈ S' → D.Reaches x (x + s) :=
    fun x s hs => Relation.ReflTransGen.single (by simp [D, singerDigraph, abelianCayley, hs])
  have hstep_neg : ∀ (x s : ZMod (q ^ 2 + q + 1)), s ∈ S' → D.Reaches x (x - s) := by
    intro x s hs
    have hiter : ∀ k : ℕ, D.Reaches x (x + (k : ZMod (q ^ 2 + q + 1)) * s) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        have h1 : x + ((k + 1 : ℕ) : ZMod (q ^ 2 + q + 1)) * s =
            (x + (k : ZMod (q ^ 2 + q + 1)) * s) + s := by push_cast; ring
        rw [h1]
        exact Relation.ReflTransGen.trans ih (hstep_pos _ s hs)
    have hreach := hiter (q ^ 2 + q)
    have hcast : ((q ^ 2 + q : ℕ) : ZMod (q ^ 2 + q + 1)) = -1 := by
      have h0 : ((q ^ 2 + q : ℕ) : ZMod (q ^ 2 + q + 1)) + 1 = 0 := by
        have hz : ((q ^ 2 + q + 1 : ℕ) : ZMod (q ^ 2 + q + 1)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_add, Nat.cast_one] at hz
        exact hz
      exact eq_neg_of_add_eq_zero_left h0
    rw [hcast] at hreach
    simpa [sub_eq_add_neg] using hreach
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact Relation.ReflTransGen.refl
  · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hS'.1.2.2 (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
    have hy : y = (x + a) - b := by
      calc y = x + (y - x) := by abel
        _ = x + (a - b) := by rw [hab]
        _ = (x + a) - b := by abel
    rw [hy]
    exact Relation.ReflTransGen.trans (hstep_pos x a ha) (hstep_neg (x + a) b hb)

/-- **Module-primality of `Sin(q)`** (Paper 2 Thm 3.3(2)). -/
theorem singer_isPrime (hS' : IsOrientedSingerDiffSet q S') :
    (singerDigraph S' hS'.2.1).IsPrime := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let D := singerDigraph S' hS'.2.1
  have hstrong := singer_isStrong hS'
  have hori := singer_isOriented hS'
  intro M ⟨hMod, hM2, hMlt⟩
  obtain ⟨x, hxM, y, hyM, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  -- `O(x) \ M = O(y) \ M ⊆ O(x) ∩ O(y)` has card ≤ 1, so `|O(x) ∩ M| ≥ q`.
  have hout_sdiff : (D.outN {x} \ M).card ≤ 1 := by
    have hsub : D.outN {x} \ M ⊆ D.outN {x} ∩ D.outN {y} := fun z hz => by
      rcases Finset.mem_sdiff.mp hz with ⟨hzx, hzM⟩
      have hxz : D.adj x z := by simpa [Coverage.Digraph.mem_outN] using hzx
      have hyz : D.adj y z := (hMod x hxM y hyM z hzM).1.mp hxz
      exact Finset.mem_inter.mpr ⟨hzx, (D.mem_outN).mpr ⟨y, Finset.mem_singleton_self y, hyz⟩⟩
    exact (Finset.card_le_card hsub).trans (singer_inter_outN_card hS' hxy).le
  have hin_sdiff : (D.inN {x} \ M).card ≤ 1 := by
    have hsub : D.inN {x} \ M ⊆ D.inN {x} ∩ D.inN {y} := fun z hz => by
      rcases Finset.mem_sdiff.mp hz with ⟨hzx, hzM⟩
      have hzx' : D.adj z x := by simpa [Coverage.Digraph.mem_inN] using hzx
      have hzy' : D.adj z y := (hMod x hxM y hyM z hzM).2.mp hzx'
      exact Finset.mem_inter.mpr ⟨hzx, (D.mem_inN).mpr ⟨y, Finset.mem_singleton_self y, hzy'⟩⟩
    exact (Finset.card_le_card hsub).trans (singer_inter_inN_card hS' hxy).le
  have hout_M : q ≤ (D.outN {x} ∩ M).card := by
    have h1 := Finset.card_sdiff_add_card_inter (D.outN {x}) M
    have h2 : (D.outN {x}).card = q + 1 := singer_outDeg hS' x
    omega
  have hin_M : q ≤ (D.inN {x} ∩ M).card := by
    have h1 := Finset.card_sdiff_add_card_inter (D.inN {x}) M
    have h2 : (D.inN {x}).card = q + 1 := singer_inDeg hS' x
    omega
  have hdisj_oi : Disjoint (D.outN {x} ∩ M) (D.inN {x} ∩ M) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      have hxz : D.adj x z := by simpa [Coverage.Digraph.mem_outN] using (Finset.mem_inter.mp h1).1
      have hzx : D.adj z x := by simpa [Coverage.Digraph.mem_inN] using (Finset.mem_inter.mp h2).1
      exact hori x z hxz hzx
  have hx_not_oi : x ∉ (D.outN {x} ∩ M) ∪ (D.inN {x} ∩ M) := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact D.loopless x (by simpa [Coverage.Digraph.mem_outN] using (Finset.mem_inter.mp h1).1)
    · exact D.loopless x (by simpa [Coverage.Digraph.mem_inN] using (Finset.mem_inter.mp h2).1)
  have hM_ge : 2 * q + 1 ≤ M.card := by
    have hsub : insert x ((D.outN {x} ∩ M) ∪ (D.inN {x} ∩ M)) ⊆ M :=
      Finset.insert_subset_iff.mpr ⟨hxM, Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_not_oi, Finset.card_union_of_disjoint hdisj_oi] at hcard
    omega
  -- By strong connectivity and `|M| < n`, some `z ∉ M` has an arc from some `m ∈ M`.
  have hex_out : ∃ m ∈ M, ∃ z : ZMod (q ^ 2 + q + 1), z ∉ M ∧ D.adj m z := by
    have hex_notM : ∃ w : ZMod (q ^ 2 + q + 1), w ∉ M := by
      by_contra hall; push Not at hall
      have heq : M = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ] at hMlt; exact lt_irrefl _ hMlt
    obtain ⟨w, hwNotM⟩ := hex_notM
    have hreach : Relation.ReflTransGen D.adj x w := hstrong x w
    -- Walk from `x ∈ M` to `w ∉ M` must cross out of `M`.
    have hcross : ∀ {a b : ZMod (q ^ 2 + q + 1)}, Relation.ReflTransGen D.adj a b →
        a ∈ M → b ∉ M → ∃ m ∈ M, ∃ z, z ∉ M ∧ D.adj m z := by
      intro a b hr
      induction hr with
      | refl => intro ha hna; exact False.elim (hna ha)
      | @tail c d _ hcd ih =>
        intro ha hnd
        by_cases hc : c ∈ M
        · exact ⟨c, hc, d, hnd, hcd⟩
        · exact ih ha hc
    exact hcross hreach hxM hwNotM
  obtain ⟨m, hmM, z, hzNotM, hmz⟩ := hex_out
  have hM_sub : M ⊆ D.inN {z} := fun u huM =>
    (D.mem_inN).mpr ⟨z, Finset.mem_singleton_self z, (hMod m hmM u huM z hzNotM).1.mp hmz⟩
  have hM_le : M.card ≤ q + 1 := (Finset.card_le_card hM_sub).trans (singer_inDeg hS' z).le
  have hq2 := hS'.1.1
  omega

/-- **Non-roundness of `Sin(q)`** under ANY vertex labeling `e : Fin n ≃ ZMod n` (Paper 2 Thm 3.3(2)). -/
theorem singer_not_isRound (hS' : IsOrientedSingerDiffSet q S')
    (e : Fin (q ^ 2 + q + 1) ≃ ZMod (q ^ 2 + q + 1)) :
    ¬ ((singerDigraph S' hS'.2.1).comap e).IsRound := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let n := q ^ 2 + q + 1
  let D := singerDigraph S' hS'.2.1
  let Dr := D.comap e
  rintro ⟨dOut, dIn, hdOut, hdIn, hOut, hIn⟩
  -- Pull back `0` to `x₀ := e.symm 0`; in a round digraph, `W = univ \ B({x₀})` is a DAG!
  let x₀ : Fin n := e.symm 0
  let W : Finset (Fin n) := Finset.univ \ Dr.closedIn {x₀}
  have hW_ne : W.Nonempty := by
    have hcl_card : (Dr.closedIn {x₀}).card = q + 2 := by
      have hdisj := Dr.disjoint_inN_of_isIndep (Dr.isIndep_singleton x₀)
      rw [Coverage.Digraph.closedIn, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      have hin_map := D.comap_inN_map e {x₀}
      have hcard_in : (Dr.inN {x₀}).card = (D.inN {0}).card := by
        have h1 : (Dr.inN {x₀}).card = ((Dr.inN {x₀}).map e.toEmbedding).card :=
          (Finset.card_map _).symm
        rw [h1, hin_map]
        have h2 : ({x₀} : Finset (Fin n)).map e.toEmbedding = {0} := by
          ext z; simp [x₀]
        rw [h2]
      rw [hcard_in, singer_inDeg hS' 0]
      omega
    have hW_card : W.card = n - (q + 2) := by
      dsimp only [W]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcl_card]
    have hq2 := hS'.1.1
    have hq_lt : q + 2 < q ^ 2 + q + 1 := by nlinarith
    have hpos : 0 < W.card := by rw [hW_card]; dsimp only [n]; omega
    exact Finset.card_pos.mp hpos
  let rank : Fin n → ℕ := fun y => (y.val + n - x₀.val) % n
  have hmod_dist : ∀ {a b : ℕ}, a < n → b < n →
      (b + n - a) % n = if a ≤ b then b - a else b + n - a := fun {a b} ha hb => by
    split_ifs with h
    · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hdag : ∀ y ∈ W, ∀ z ∈ W, Dr.adj y z → rank y < rank z := by
    intro y hyW z hzW hyz
    have hy_not : y ∉ Dr.closedIn {x₀} := (Finset.mem_sdiff.mp hyW).2
    have hz_not : z ∉ Dr.closedIn {x₀} := (Finset.mem_sdiff.mp hzW).2
    have hyx : y.val ≠ x₀.val := fun h => hy_not (Dr.subset_closedIn _ (Finset.mem_singleton.mpr (Fin.ext h)))
    have hzx : z.val ≠ x₀.val := fun h => hz_not (Dr.subset_closedIn _ (Finset.mem_singleton.mpr (Fin.ext h)))
    have hyz_ne : y.val ≠ z.val := fun h => Dr.loopless y (Fin.ext h ▸ hyz)
    have hnyx : ¬ Dr.adj y x₀ := fun h =>
      hy_not ((Dr.mem_closedIn).mpr (Or.inr ⟨x₀, Finset.mem_singleton_self x₀, h⟩))
    have hry := hmod_dist x₀.isLt y.isLt
    have hrz := hmod_dist x₀.isLt z.isLt
    have hdyz := hmod_dist y.isLt z.isLt
    have hdyx := hmod_dist y.isLt x₀.isLt
    have hyz_out : 1 ≤ (z.val + n - y.val) % n ∧ (z.val + n - y.val) % n ≤ dOut y :=
      (hOut y z).mp hyz
    rw [hdyz] at hyz_out
    by_contra hnotlt
    have hyx_out : 1 ≤ (x₀.val + n - y.val) % n ∧ (x₀.val + n - y.val) % n ≤ dOut y := by
      dsimp only [rank] at hnotlt
      rw [hdyx]
      split_ifs at hry hrz hyz_out ⊢ <;> omega
    exact hnyx ((hOut y x₀).mpr hyx_out)
  obtain ⟨u₀, hu₀W, hu₀max⟩ := W.exists_max_image rank hW_ne
  let u : ZMod n := e u₀
  have hu_notB : u ∉ D.closedIn {0} := by
    intro huB
    apply (Finset.mem_sdiff.mp hu₀W).2
    have hmap := D.comap_closedIn_map e {x₀}
    have h1 : ({x₀} : Finset (Fin n)).map e.toEmbedding = {0} := by ext z; simp [x₀]
    rw [h1] at hmap
    rw [← hmap] at huB
    rcases Finset.mem_map.mp huB with ⟨v, hv, hvu⟩
    exact (e.injective hvu) ▸ hv
  have hO_sub_I : D.outN {u} ⊆ D.inN {0} := by
    intro v hv
    have huv : D.adj u v := by simpa [Coverage.Digraph.mem_outN] using hv
    have hv0 : v ≠ 0 := fun h => hu_notB ((D.mem_closedIn).mpr (Or.inr ⟨0, Finset.mem_singleton_self 0, h ▸ huv⟩))
    let v₀ : Fin n := e.symm v
    have huv₀ : Dr.adj u₀ v₀ := by simpa [Dr, Coverage.Digraph.comap, u, v₀] using huv
    have hv₀_notW : v₀ ∉ W := fun hv₀W => by
      have hlt := hdag u₀ hu₀W v₀ hv₀W huv₀
      have hle := hu₀max v₀ hv₀W
      omega
    have hv₀_B : v₀ ∈ Dr.closedIn {x₀} := by
      by_contra hnb; exact hv₀_notW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hnb⟩)
    rcases (Dr.mem_closedIn).mp hv₀_B with hvx | ⟨w, hw, hvw⟩
    · rw [Finset.mem_singleton.mp hvx] at hv₀_B
      exact False.elim (hv0 (by simpa [v₀, x₀] using congrArg e (Finset.mem_singleton.mp hvx)))
    · rw [Finset.mem_singleton.mp hw] at hvw
      exact (D.mem_inN).mpr ⟨0, Finset.mem_singleton_self 0, by simpa [Dr, Coverage.Digraph.comap, v₀, x₀] using hvw⟩
  have hO_eq_I : D.outN {u} = D.inN {0} :=
    Finset.eq_of_subset_of_card_le hO_sub_I (by rw [singer_outDeg hS' u, singer_inDeg hS' 0])
  -- Hence `s ↦ -u - s` is an involution on `S'`.
  have hinv_mem : ∀ s ∈ S', -u - s ∈ S' := by
    intro s hs
    have hmem : u + s ∈ D.outN {u} := by rw [singer_outN_eq hS' u]; exact Finset.mem_image_of_mem _ hs
    rw [hO_eq_I, singer_inN_eq hS' 0] at hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, htu⟩
    have hteq : t = -u - s := by
      have : 0 - t = u + s := htu
      calc t = -(0 - t) := by abel
        _ = -(u + s) := by rw [this]
        _ = -u - s := by abel
    exact hteq ▸ ht
  -- Find unique fixed point `s*` of `s ↦ -u - s` via oddness of `n`.
  have hcop : Nat.Coprime 2 n := by
    obtain ⟨m, hm⟩ := singer_n_odd q
    change Nat.Coprime 2 (q ^ 2 + q + 1)
    rw [hm, Nat.coprime_two_left]; exact ⟨m, rfl⟩
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  let sstar : ZMod n := (u2⁻¹ : (ZMod n)ˣ) * (-u)
  have h2sstar : sstar + sstar = -u := by
    have hu2 : (u2 : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    dsimp only [sstar]
    calc (u2⁻¹ : (ZMod n)ˣ) * (-u) + (u2⁻¹ : (ZMod n)ˣ) * (-u)
        = ((u2 : ZMod n) * (u2⁻¹ : (ZMod n)ˣ)) * (-u) := by rw [hu2]; ring
      _ = 1 * (-u) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = -u := one_mul (-u)
  have hfix : ∀ s : ZMod n, -u - s = s ↔ s = sstar := fun s => by
    constructor
    · intro h
      have h2 : s + s = sstar + sstar := by
        rw [h2sstar]; exact eq_sub_iff_add_eq.mp h.symm
      have h2' : (u2 : ZMod n) * s = (u2 : ZMod n) * sstar := by
        rw [ZMod.coe_unitOfCoprime 2 hcop]; linear_combination h2
      have h3 := congrArg (((u2⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h2'
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h3
    · rintro rfl; rw [← h2sstar]; abel
  have hS'_card : S'.card = q + 1 := hS'.1.2.1
  have hq2 : 2 ≤ q := hS'.1.1
  by_cases hss : sstar ∈ S'
  · have hex1 : (S'.erase sstar).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hss]; omega)
    obtain ⟨s₁, hs₁⟩ := hex1
    have hs₁_ne : s₁ ≠ sstar := (Finset.mem_erase.mp hs₁).1
    have hs₁S : s₁ ∈ S' := (Finset.mem_erase.mp hs₁).2
    have hdiff : s₁ - sstar = sstar - (-u - s₁) := by rw [← h2sstar]; abel
    obtain ⟨p, _, huniq⟩ := hS'.1.2.2 (s₁ - sstar) (sub_ne_zero.mpr hs₁_ne)
    have h1 := huniq (s₁, sstar) ⟨hs₁S, hss, rfl⟩
    have h2 := huniq (sstar, -u - s₁) ⟨hss, hinv_mem s₁ hs₁S, hdiff.symm⟩
    exact hs₁_ne (congrArg Prod.fst (h1.trans h2.symm))
  · have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₁, hs₁S⟩ := hS'_ne
    have hfs₁S : -u - s₁ ∈ S' := hinv_mem s₁ hs₁S
    have hne1 : s₁ ≠ -u - s₁ := fun h => hss ((hfix s₁).mp h.symm ▸ hs₁S)
    have hrem_ne : ((S'.erase s₁).erase (-u - s₁)).Nonempty := by
      have hcard_er : ((S'.erase s₁).erase (-u - s₁)).card = S'.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne1.symm, hfs₁S⟩),
          Finset.card_erase_of_mem hs₁S]
        omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨s₂, hs₂⟩ := hrem_ne
    have hs₂_ne_f1 : s₂ ≠ -u - s₁ := (Finset.mem_erase.mp hs₂).1
    have hs₂_ne_1 : s₂ ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₂).2).1
    have hs₂S : s₂ ∈ S' := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₂).2).2
    have hdiff : s₁ - s₂ = (-u - s₂) - (-u - s₁) := by abel
    obtain ⟨p, _, huniq⟩ := hS'.1.2.2 (s₁ - s₂) (sub_ne_zero.mpr hs₂_ne_1.symm)
    have h1 := huniq (s₁, s₂) ⟨hs₁S, hs₂S, rfl⟩
    have h2 := huniq (-u - s₂, -u - s₁) ⟨hinv_mem s₂ hs₂S, hfs₁S, hdiff.symm⟩
    have heq1 : s₁ = -u - s₂ := congrArg Prod.fst (h1.trans h2.symm)
    apply hs₂_ne_f1
    calc s₂ = -u - (-u - s₂) := by abel
      _ = -u - s₁ := by rw [← heq1]

/-- **Non-king property `q₂(Sin(q)) ≥ 2` for all `q ≥ 3`** (Paper 2 Thm 3.3(2)). -/
theorem singer_q2_ge_two (hS' : IsOrientedSingerDiffSet q S') (hq3 : 3 ≤ q) :
    2 ≤ (singerDigraph S' hS'.2.1).q2 := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let n := q ^ 2 + q + 1
  let D := singerDigraph S' hS'.2.1
  obtain ⟨Q, hQ, hQ_card⟩ := D.exists_isQuasiKernel_card_eq_q2
  rw [← hQ_card]
  have hQ_ne : Q.Nonempty := D.nonempty_of_isQuasiKernel hQ
  by_contra hlt
  have hQ1 : Q.card = 1 := by have := hQ_ne.card_pos; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hQ1
  -- Translate `{x}` to `{0}` by vertex-transitivity!
  have h0_qk : D.IsQuasiKernel {0} := by
    let σ : Equiv.Perm (ZMod n) := Equiv.addRight (-x)
    have hσ_aut : IsDigraphAut D σ := fun u v => by
      simp [D, singerDigraph, abelianCayley, σ, add_sub_add_right_eq_sub]
    have h := aut_isQuasiKernel_map D ⟨σ, hσ_aut⟩ hQ
    have hmap : ({x} : Finset (ZMod n)).map σ.toEmbedding = {0} := by
      ext z; simp [σ]
    rwa [hmap] at h
  -- Compute `|B²({0})|` via `S' ∪ (S' + S')`: `z ∈ B²({0}) ↔ -z ∈ {0} ∪ S' ∪ (S' + S')`!
  let sumSet : Finset (ZMod n) := (S' ×ˢ S').image (fun p => p.1 + p.2)
  have hB2_card : (D.closedIn (D.closedIn {0})).card ≤
      1 + S'.card + sumSet.card - (S' ∩ sumSet).card := by
    have hsub : (D.closedIn (D.closedIn {0})).image Neg.neg ⊆ insert 0 (S' ∪ sumSet) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases (D.mem_closedIn).mp hz with hz1 | ⟨y, hy1, hzy⟩
      · rcases (D.mem_closedIn).mp hz1 with hz0 | ⟨u, hu0, hzu⟩
        · rw [Finset.mem_singleton.mp hz0]; simp
        · rw [Finset.mem_singleton.mp hu0] at hzu
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa [D, singerDigraph, abelianCayley] using hzu))
      · rcases (D.mem_closedIn).mp hy1 with hy0 | ⟨u, hu0, hyu⟩
        · rw [Finset.mem_singleton.mp hy0] at hzy
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa [D, singerDigraph, abelianCayley] using hzy))
        · rw [Finset.mem_singleton.mp hu0] at hyu
          have hs1 : y - z ∈ S' := hzy
          have hs2 : -y ∈ S' := by simpa [D, singerDigraph, abelianCayley] using hyu
          refine Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(y - z, -y), Finset.mem_product.mpr ⟨hs1, hs2⟩, by ring⟩))
    have h0_not : (0 : ZMod n) ∉ S' ∪ sumSet := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hS'.2.1 h1
      · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, h0⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact hS'.2.2 a ha (eq_neg_of_add_eq_zero_right h0 ▸ hb)
    have h1 : (D.closedIn (D.closedIn {0})).card ≤ (insert (0 : ZMod n) (S' ∪ sumSet)).card := by
      rw [← Finset.card_image_of_injective _ neg_injective]
      exact Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0_not] at h1
    have h2 := Finset.card_union_add_card_inter S' sumSet
    omega
  -- Map `b ∈ S'` to the unique `c ∈ S'` with `∃ a ∈ S', c - a = b` (so `a + b = c ∈ S' ∩ sumSet`).
  have hex_c : ∀ b ∈ S', ∃ c ∈ S' ∩ sumSet, ∃ a ∈ S', a + b = c := by
    intro b hb
    have hb0 : b ≠ 0 := fun h => hS'.2.1 (h ▸ hb)
    obtain ⟨⟨c, a⟩, ⟨hc, ha, hca⟩, _⟩ := hS'.1.2.2 b hb0
    have habc : a + b = c := by rw [← hca]; abel
    exact ⟨c, Finset.mem_inter.mpr ⟨hc, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, habc⟩⟩,
      a, ha, habc⟩
  let φ (b : ZMod n) : ZMod n := if hb : b ∈ S' then (hex_c b hb).choose else 0
  have hφ_mem : ∀ b ∈ S', φ b ∈ S' ∩ sumSet ∧ ∃ a ∈ S', a + b = φ b := fun b hb => by
    simp only [φ, hb, ↓reduceDIte]; exact (hex_c b hb).choose_spec
  have hfib_le2 : ∀ c ∈ S' ∩ sumSet, (S'.filter (fun b => φ b = c)).card ≤ 2 := by
    intro c hc
    by_cases hne : (S'.filter (fun b => φ b = c)).Nonempty
    · obtain ⟨b₁, hb₁⟩ := hne
      have hb₁S : b₁ ∈ S' := (Finset.mem_filter.mp hb₁).1
      have hφb₁ : φ b₁ = c := (Finset.mem_filter.mp hb₁).2
      obtain ⟨a₁, ha₁S, ha₁b₁⟩ := (hφ_mem b₁ hb₁S).2
      rw [hφb₁] at ha₁b₁
      have hsub : S'.filter (fun b => φ b = c) ⊆ ({b₁, a₁} : Finset (ZMod n)) := by
        intro b₂ hb₂
        have hb₂S : b₂ ∈ S' := (Finset.mem_filter.mp hb₂).1
        have hφb₂ : φ b₂ = c := (Finset.mem_filter.mp hb₂).2
        obtain ⟨a₂, ha₂S, ha₂b₂⟩ := (hφ_mem b₂ hb₂S).2
        rw [hφb₂] at ha₂b₂
        rcases singer_sidon hS'.1 ha₂S hb₂S ha₁S hb₁S (ha₂b₂.trans ha₁b₁.symm) with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have h2inter_ge : S'.card ≤ 2 * (S' ∩ sumSet).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := S') (t := S' ∩ sumSet) (f := φ)
      (fun b hb => (hφ_mem b hb).1)
    calc S'.card = ∑ c ∈ S' ∩ sumSet, (S'.filter (fun b => φ b = c)).card := hpart
      _ ≤ ∑ _c ∈ S' ∩ sumSet, 2 := Finset.sum_le_sum hfib_le2
      _ = 2 * (S' ∩ sumSet).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB2_eq_n : (D.closedIn (D.closedIn {0})).card = n := by
    rw [h0_qk.2, Finset.card_univ, ZMod.card n]
  have hsum_le : 2 * sumSet.card ≤ (q + 1) * (q + 2) := singer_sumset_card_le hS'.1
  have hS'_card : S'.card = q + 1 := hS'.1.2.1
  by_cases hq4 : 4 ≤ q
  · dsimp only [n] at hB2_eq_n
    have h1 : 2 * (S' ∩ sumSet).card + 2 * (q ^ 2 + q + 1) ≤ 2 * (1 + S'.card + sumSet.card) := by omega
    nlinarith
  · have hq_eq3 : q = 3 := by omega
    -- At `q = 3` (`n = 13`, `|S'| = 4`, `|sumSet| ≤ 10`), `|S' ∩ sumSet| ≥ 3`!
    have hinter_ge3 : 3 ≤ (S' ∩ sumSet).card := by
      by_contra hlt3
      have hinter_eq2 : (S' ∩ sumSet).card = 2 := by omega
      obtain ⟨c₁, c₂, hc12, hEq2⟩ := Finset.card_eq_two.mp hinter_eq2
      have hpart := Finset.card_eq_sum_card_fiberwise (s := S') (t := S' ∩ sumSet) (f := φ)
        (fun b hb => (hφ_mem b hb).1)
      rw [hEq2, Finset.sum_pair hc12] at hpart
      have hf1_le : (S'.filter (fun b => φ b = c₁)).card ≤ 2 :=
        hfib_le2 c₁ (hEq2 ▸ Finset.mem_insert_self c₁ {c₂})
      have hf2_le : (S'.filter (fun b => φ b = c₂)).card ≤ 2 :=
        hfib_le2 c₂ (hEq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))
      have hf1_eq2 : (S'.filter (fun b => φ b = c₁)).card = 2 := by omega
      have hf2_eq2 : (S'.filter (fun b => φ b = c₂)).card = 2 := by omega
      obtain ⟨a₁, b₁, hab1, hF1⟩ := Finset.card_eq_two.mp hf1_eq2
      obtain ⟨a₂, b₂, hab2, hF2⟩ := Finset.card_eq_two.mp hf2_eq2
      have hsum_pair : ∀ (x y c : ZMod n), x ≠ y →
          S'.filter (fun b => φ b = c) = {x, y} → x + y = c := by
        intro x y c hxy hF
        have hxF : x ∈ S'.filter (fun b => φ b = c) := hF ▸ Finset.mem_insert_self x {y}
        have hyF : y ∈ S'.filter (fun b => φ b = c) :=
          hF ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        have hxS : x ∈ S' := (Finset.mem_filter.mp hxF).1
        have hφx : φ x = c := (Finset.mem_filter.mp hxF).2
        have hyS : y ∈ S' := (Finset.mem_filter.mp hyF).1
        have hφy : φ y = c := (Finset.mem_filter.mp hyF).2
        obtain ⟨u, huS, hux⟩ := (hφ_mem x hxS).2
        obtain ⟨v, hvS, hvy⟩ := (hφ_mem y hyS).2
        rw [hφx] at hux; rw [hφy] at hvy
        rcases singer_sidon hS'.1 huS hxS hvS hyS (hux.trans hvy.symm) with ⟨_, hxy'⟩ | ⟨_, hxu⟩
        · exact False.elim (hxy hxy')
        · rw [← hxu] at hvy; exact hvy
      have h1_sum : a₁ + b₁ = c₁ := hsum_pair a₁ b₁ c₁ hab1 hF1
      have h2_sum : a₂ + b₂ = c₂ := hsum_pair a₂ b₂ c₂ hab2 hF2
      have ha1S : a₁ ∈ S' := (Finset.mem_filter.mp (hF1 ▸ Finset.mem_insert_self a₁ {b₁})).1
      have hb1S : b₁ ∈ S' := (Finset.mem_filter.mp (hF1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))).1
      have ha2S : a₂ ∈ S' := (Finset.mem_filter.mp (hF2 ▸ Finset.mem_insert_self a₂ {b₂})).1
      have hb2S : b₂ ∈ S' := (Finset.mem_filter.mp (hF2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).1
      have hc1S : c₁ ∈ S' := (Finset.mem_inter.mp (hEq2 ▸ Finset.mem_insert_self c₁ {c₂})).1
      have hc2S : c₂ ∈ S' := (Finset.mem_inter.mp (hEq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).1
      have hφ_cases : ∀ x ∈ S', x ∈ ({a₁, b₁} : Finset (ZMod n)) ∨ x ∈ ({a₂, b₂} : Finset (ZMod n)) := by
        intro x hx
        have hmem := (hφ_mem x hx).1
        rw [hEq2] at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · left; rw [← hF1]; exact Finset.mem_filter.mpr ⟨hx, h1⟩
        · right; rw [← hF2]; exact Finset.mem_filter.mpr ⟨hx, Finset.mem_singleton.mp h2⟩
      have hc1_ne_a1 : c₁ ≠ a₁ := fun h => hS'.2.1 (by
        have h0 : b₁ = 0 := by rw [h] at h1_sum; simpa using h1_sum
        exact h0 ▸ hb1S)
      have hc1_ne_b1 : c₁ ≠ b₁ := fun h => hS'.2.1 (by
        have h0 : a₁ = 0 := by rw [h] at h1_sum; simpa using h1_sum
        exact h0 ▸ ha1S)
      have hc2_ne_a2 : c₂ ≠ a₂ := fun h => hS'.2.1 (by
        have h0 : b₂ = 0 := by rw [h] at h2_sum; simpa using h2_sum
        exact h0 ▸ hb2S)
      have hc2_ne_b2 : c₂ ≠ b₂ := fun h => hS'.2.1 (by
        have h0 : a₂ = 0 := by rw [h] at h2_sum; simpa using h2_sum
        exact h0 ▸ ha2S)
      have hc1_in2 : c₁ = a₂ ∨ c₁ = b₂ := by
        rcases hφ_cases c₁ hc1S with h1 | h2
        · simp [hc1_ne_a1, hc1_ne_b1] at h1
        · simpa using h2
      have hc2_in1 : c₂ = a₁ ∨ c₂ = b₁ := by
        rcases hφ_cases c₂ hc2S with h1 | h2
        · simpa using h1
        · simp [hc2_ne_a2, hc2_ne_b2] at h2
      rcases hc1_in2 with rfl | rfl <;> rcases hc2_in1 with rfl | rfl
      · exact hS'.2.2 b₁ hb1S (show -b₁ ∈ S' by
          have : -b₁ = b₂ := by linear_combination -(h1_sum + h2_sum)
          rw [this]; exact hb2S)
      · exact hS'.2.2 a₁ ha1S (show -a₁ ∈ S' by
          have : -a₁ = b₂ := by linear_combination -(h1_sum + h2_sum)
          rw [this]; exact hb2S)
      · exact hS'.2.2 b₁ hb1S (show -b₁ ∈ S' by
          have : -b₁ = a₂ := by linear_combination -(h1_sum + h2_sum)
          rw [this]; exact ha2S)
      · exact hS'.2.2 a₁ ha1S (show -a₁ ∈ S' by
          have : -a₁ = a₂ := by linear_combination -(h1_sum + h2_sum)
          rw [this]; exact ha2S)
    have hn13 : n = 13 := by dsimp only [n]; rw [hq_eq3]; norm_num
    have hsum10 : sumSet.card ≤ 10 := by nlinarith
    omega

/-- **Bonferroni union lower bound** for families with pairwise intersection `≤ 1`:
for any `T ⊆ V` of size `m ≤ d` where every `|I(x)| = d` and `|I(x) ∩ I(y)| ≤ 1` (`x ≠ y`),
`2 * |I(T)| ≥ 2 * d * m - m * (m - 1)`. -/
private lemma bonferroni_inN_lower {W : Type*} [Fintype W] [DecidableEq W]
    (D : Coverage.Digraph W) {d : ℕ}
    (hdeg : ∀ x : W, (D.inN {x}).card = d)
    (hinter : ∀ x y : W, x ≠ y → (D.inN {x} ∩ D.inN {y}).card ≤ 1)
    (T : Finset W) (hTd : T.card ≤ d) :
    2 * d * T.card ≤ 2 * (D.inN T).card + T.card * (T.card - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hcard_ins : (insert x T).card = T.card + 1 := Finset.card_insert_of_notMem hx
    have hih := ih (by omega)
    have hin_union : D.inN (insert x T) = D.inN {x} ∪ D.inN T := by
      ext u; simp [Coverage.Digraph.mem_inN]
    have hinter_le : (D.inN {x} ∩ D.inN T).card ≤ T.card := by
      have hsub : D.inN {x} ∩ D.inN T ⊆ T.biUnion (fun y => D.inN {x} ∩ D.inN {y}) := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hux, huT⟩
        rcases (D.mem_inN).mp huT with ⟨y, hyT, huy⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyT, Finset.mem_inter.mpr
          ⟨hux, (D.mem_inN).mpr ⟨y, Finset.mem_singleton_self y, huy⟩⟩⟩
      calc (D.inN {x} ∩ D.inN T).card
          ≤ (T.biUnion (fun y => D.inN {x} ∩ D.inN {y})).card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ T, (D.inN {x} ∩ D.inN {y}).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ T, 1 := Finset.sum_le_sum fun y hy => hinter x y (fun h => hx (h ▸ hy))
        _ = T.card := by simp
    have hcu := Finset.card_union_add_card_inter (D.inN {x}) (D.inN T)
    rw [← hin_union, hdeg x] at hcu
    rw [hcard_ins]
    have hsub1 : (T.card + 1) * T.card = T.card * (T.card - 1) + 2 * T.card := by
      cases hc : T.card with
      | zero => simp
      | succ m =>
        have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [this]; ring
    have hsub2 : T.card + 1 - 1 = T.card := by omega
    rw [hsub2, hsub1]
    nlinarith

/-- **Paper 2 Theorem 3.3(2) — Unconditional Singer Projective-Plane Renormalization Closure:**
Every oriented Singer digraph `Sin(q)` satisfies `HasHalfCovGe (1 / 2)` and
`(1 / 2 : ℝ) ≤ (Sin(q)).gammaHalfCov` unconditionally! -/
theorem singer_halfCov_ge_half (hS' : IsOrientedSingerDiffSet q S') :
    (singerDigraph S' hS'.2.1).HasHalfCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (singerDigraph S' hS'.2.1).gammaHalfCov := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let D := singerDigraph S' hS'.2.1
  obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
  obtain ⟨Q, hQ₀Q, hQ_ind, hQ_max⟩ := exists_maximal_indep_superset D hQ₀.1
  have hQ_qk : D.IsQuasiKernel Q := ⟨hQ_ind, by
    apply Finset.eq_univ_iff_forall.mpr; intro v
    exact D.closedIn_mono (D.closedIn_mono hQ₀Q) (by rw [hQ₀.2]; exact Finset.mem_univ v)⟩
  by_cases hbig : q + 1 ≤ Q.card
  · -- Large QK (`|Q| ≥ q + 1`): Bonferroni on a `(q + 1)`-subset gives `h(Q) > n / 2`!
    obtain ⟨Q', hQ'Q, hQ'_card⟩ := Finset.exists_subset_card_eq hbig
    have hbonf := bonferroni_inN_lower D (singer_inDeg hS')
      (fun x y hxy => (singer_inter_inN_card hS' hxy).le) Q' (hQ'_card.le)
    rw [hQ'_card] at hbonf
    have hin_ge : (D.inN Q').card ≤ (D.inN Q).card := Finset.card_le_card (D.inN_mono hQ'Q)
    have hsingle := vertexTransitive_halfCov_of_single D
      (abelianCayley_isVertexTransitive S' hS'.2.1) hQ_qk
    have hge_half : (1 / 2 : ℝ) ≤
        (((D.inN Q).card : ℝ) + (1 / 2 : ℝ) * (Q.card : ℝ)) /
          (Fintype.card (ZMod (q ^ 2 + q + 1)) : ℝ) := by
      have hcardZ : Fintype.card (ZMod (q ^ 2 + q + 1)) = q ^ 2 + q + 1 := ZMod.card _
      rw [hcardZ]
      have hpos : (0 : ℝ) < ((q ^ 2 + q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (singer_n_pos q)
      rw [le_div_iff₀ hpos]
      have hnat : q ^ 2 + q + 1 ≤ 2 * (D.inN Q).card + Q.card := by
        have hsub : q + 1 - 1 = q := by omega
        rw [hsub] at hbonf
        have hq2 := hS'.1.1
        nlinarith
      have hr : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 2 * ((D.inN Q).card : ℝ) + (Q.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hhalf := D.hasHalfCovGe_mono hsingle hge_half
    exact ⟨hhalf, (D.hasHalfCovGe_iff_le_gammaHalfCov (1 / 2 : ℝ)).mp hhalf⟩
  · -- Small QK (`|Q| ≤ q`): `Q` is automatically a TWO-SIDED QK (`Q ∈ QK(D.op)`)!
    have hQ_le_q : Q.card ≤ q := by omega
    have hQ_op_qk : D.op.IsQuasiKernel Q := by
      refine ⟨fun u hu v hv hadj => hQ_ind v hv u hu hadj, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      by_contra hv_not2
      have hv_not1 : v ∉ D.op.closedIn Q := fun h => hv_not2 (D.op.subset_closedIn _ h)
      have hv_notQ : v ∉ Q := fun h => hv_not1 (D.op.subset_closedIn Q h)
      -- Every `w ∈ D.inN {v}` cannot be in `Q` or `D.outN Q`, so by maximality `w ∈ D.inN Q`!
      have hin_sub : D.inN {v} ⊆ Q.biUnion (fun y => D.inN {v} ∩ D.inN {y}) := by
        intro w hw
        have hwv : D.adj w v := by simpa [Coverage.Digraph.mem_inN] using hw
        have hw_notQ : w ∉ Q := fun hwQ =>
          hv_not1 ((D.op.mem_closedIn).mpr (Or.inr ⟨w, hwQ, hwv⟩))
        have hw_notOut : w ∉ D.outN Q := fun hwOut => by
          rcases (D.mem_outN).mp hwOut with ⟨y, hyQ, hyw⟩
          exact hv_not2 ((D.op.mem_closedIn).mpr
            (Or.inr ⟨w, (D.op.mem_closedIn).mpr (Or.inr ⟨y, hyQ, hyw⟩), hwv⟩))
        have hw_inQ : w ∈ D.inN Q := by
          rcases hQ_max w with h | h | h
          · exact False.elim (hw_notQ h)
          · exact h
          · exact False.elim (hw_notOut h)
        rcases (D.mem_inN).mp hw_inQ with ⟨y, hyQ, hwy⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyQ, Finset.mem_inter.mpr
          ⟨hw, (D.mem_inN).mpr ⟨y, Finset.mem_singleton_self y, hwy⟩⟩⟩
      have hcard_le : (D.inN {v}).card ≤ Q.card := by
        calc (D.inN {v}).card
            ≤ (Q.biUnion (fun y => D.inN {v} ∩ D.inN {y})).card := Finset.card_le_card hin_sub
          _ ≤ ∑ y ∈ Q, (D.inN {v} ∩ D.inN {y}).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Q, 1 := Finset.sum_le_sum fun y hy =>
                (singer_inter_inN_card hS' (fun h => hv_notQ (by rw [h]; exact hy))).le
          _ = Q.card := by simp
      rw [singer_inDeg hS' v] at hcard_le
      omega
    exact abelianCayley_twoSidedQK_halfCov_ge_half S' hS'.2.1 hQ_qk hQ_op_qk

/-- Exact second singular value bound `σ₂(A_{Sin(q)}, q + 1) ≤ √q` via `Aᵀ A = q I + J`. -/
lemma singer_secondSingularVal_le_sqrt (hS' : IsOrientedSingerDiffSet q S') :
    secondSingularVal (adjMatrix (singerDigraph S' hS'.2.1)) ((q + 1 : ℕ) : ℝ) ≤
      Real.sqrt (q : ℝ) := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let n := q ^ 2 + q + 1
  let D := singerDigraph S' hS'.2.1
  let A : Matrix (ZMod n) (ZMod n) ℝ := adjMatrix D
  let d : ℝ := ((q + 1 : ℕ) : ℝ)
  let B : Matrix (ZMod n) (ZMod n) ℝ := deflate A (oneVec (ZMod n)) d
  have hAtA : ∀ u v : ZMod n, (Aᵀ * A) u v = (if u = v then (q : ℝ) else 0) + 1 := by
    intro u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, adjMatrix]
    have hprod : ∀ w : ZMod n,
        (if D.adj w u then (1 : ℝ) else 0) * (if D.adj w v then 1 else 0) =
          if w ∈ D.inN {u} ∩ D.inN {v} then 1 else 0 := fun w => by
      simp only [Finset.mem_inter, Coverage.Digraph.mem_inN, Finset.mem_singleton, exists_eq_left]
      by_cases h1 : D.adj w u <;> by_cases h2 : D.adj w v <;> simp [h1, h2]
    simp_rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hf : Finset.univ.filter (fun w => w ∈ D.inN {u} ∩ D.inN {v}) = D.inN {u} ∩ D.inN {v} := by
      ext w; simp
    rw [hf]
    by_cases huv : u = v
    · subst huv
      rw [Finset.inter_self, singer_inDeg hS' u]
      simp
    · rw [singer_inter_inN_card hS' huv]
      simp [huv]
  have hrow : ∀ i : ZMod n, ∑ j : ZMod n, A i j = d := fun i => by
    rw [adjMatrix_row_sum, singer_outDeg hS' i]
  have hcol : ∀ j : ZMod n, ∑ i : ZMod n, A i j = d := fun j => by
    rw [adjMatrix_col_sum, singer_inDeg hS' j]
  have hnr : (Fintype.card (ZMod n) : ℝ) = (n : ℝ) := by rw [ZMod.card n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (singer_n_pos q)
  -- Show `x ⬝ᵥ ((Bᵀ * B) *ᵥ x) ≤ q * (x ⬝ᵥ x)` for all `x`!
  have hmax_le : maxEig (isHermitian_transpose_mul_self B) ≤ (q : ℝ) := by
    rw [maxEig_le_iff]
    intro x
    have hBx : x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
    have hB_eq : B = A - (d / (n : ℝ)) • allOnesMat (ZMod n) := by
      simpa [B, hnr] using deflate_oneVec_eq A d
    have hJx : allOnesMat (ZMod n) *ᵥ x = (∑ v : ZMod n, x v) • oneVec (ZMod n) := by
      ext i; simp [Matrix.mulVec, dotProduct, allOnesMat, oneVec]
    have hAt1 : Aᵀ *ᵥ oneVec (ZMod n) = d • oneVec (ZMod n) := by
      ext i; simp [Matrix.mulVec, dotProduct, oneVec, hcol i]
    have h1Ax : oneVec (ZMod n) ⬝ᵥ (A *ᵥ x) = d * ∑ v : ZMod n, x v := by
      rw [dotProduct_mulVec_transpose, hAt1, smul_dotProduct, oneVec_dotProduct, smul_eq_mul]
    have hAx_sq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = (q : ℝ) * (x ⬝ᵥ x) + (∑ v : ZMod n, x v) ^ 2 := by
      have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
        symm
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, hAtA, add_mul, Finset.sum_add_distrib, one_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add,
        ← Finset.sum_mul, sq]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hBx, hB_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, hJx, smul_smul,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_comm (A *ᵥ x) (oneVec (ZMod n)), h1Ax,
      oneVec_dotProduct_self, hnr, hAx_sq]
    simp only [smul_eq_mul]
    have hcoeff : (1 : ℝ) - (d / (n : ℝ)) * d = -((q : ℝ) / (n : ℝ)) := by
      dsimp only [d, n]
      push_cast
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (q : ℝ) ^ 2 + (q : ℝ) + 1)]
      ring
    have halg : (q : ℝ) * (x ⬝ᵥ x) + (∑ v : ZMod n, x v) ^ 2 -
        d / (n : ℝ) * (∑ v : ZMod n, x v) * (d * ∑ v : ZMod n, x v) -
        (d / (n : ℝ) * (∑ v : ZMod n, x v) * (d * ∑ v : ZMod n, x v) -
          d / (n : ℝ) * (∑ v : ZMod n, x v) * (d / (n : ℝ) * (∑ v : ZMod n, x v) * (n : ℝ))) =
        (q : ℝ) * (x ⬝ᵥ x) + (1 - (d / (n : ℝ)) * d) * (∑ v : ZMod n, x v) ^ 2 := by
      field_simp [ne_of_gt hn_pos]
      ring
    rw [halg, hcoeff]
    have hnonneg : 0 ≤ (q : ℝ) / (n : ℝ) * (∑ v : ZMod n, x v) ^ 2 := by positivity
    linarith
  change Real.sqrt (maxEig (isHermitian_transpose_mul_self B)) ≤ Real.sqrt (q : ℝ)
  exact Real.sqrt_le_sqrt hmax_le

/-- Topological-order halving of any acyclic set `A`: splits `A = A₁ ⊔ A₂` with
`|A₁| = |A| / 2`, `|A₂| = |A| - |A| / 2`, and zero arcs from `A₂` to `A₁`. -/
private lemma acyclic_split_zero_arcs {W : Type*} [Fintype W] [DecidableEq W]
    (D : Coverage.Digraph W) {U : Finset W} (hU : (covToHR D).IsAcyclic U) :
    ∃ A₁ A₂ : Finset W, A₁ ⊆ U ∧ A₂ ⊆ U ∧ Disjoint A₁ A₂ ∧
      A₁.card = U.card / 2 ∧ A₂.card = U.card - U.card / 2 ∧
      arcCount D A₂ A₁ = 0 := by
  -- Prove by induction on `k ≤ U.card` that there exists a sink-closed prefix `A₁ ⊆ U` of size `k`
  -- with zero arcs from `U \ A₁` into `A₁` (wait: zero arcs from `A₁` out, or zero arcs from `U \ A₁` in!).
  -- Actually: inductively peel a sink of `D[U \ A₁]` (no out-arcs to `U \ A₁`), put it in `A₂`!
  -- Wait: if `s` is a sink of `R` (no arcs `s → R`), then adding `s` to `A₂` preserves zero arcs `A₂ → R \ {s}`!
  have hpeel : ∀ k : ℕ, k ≤ U.card →
      ∃ A₂ : Finset W, A₂ ⊆ U ∧ A₂.card = k ∧
        ∀ x ∈ A₂, ∀ y ∈ U \ A₂, ¬ D.adj x y := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, Finset.empty_subset U, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨A₂, hA₂U, hA₂c, hno⟩ := ih (by omega)
      let R : Finset W := U \ A₂
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hA₂U, hA₂c]; omega)
      -- Every nonempty acyclic set `R` has a sink `s ∈ R` (no out-neighbor in `R`)!
      have hex_sink : ∃ s ∈ R, ∀ y ∈ R, ¬ D.adj s y := by
        obtain ⟨s, hsR, hsink⟩ := (covToHR D).exists_sink_of_isAcyclic hR_ne (hU.mono Finset.sdiff_subset)
        exact ⟨s, hsR, hsink⟩
      obtain ⟨s, hsR, hsink⟩ := hex_sink
      have hsNotA₂ : s ∉ A₂ := (Finset.mem_sdiff.mp hsR).2
      refine ⟨insert s A₂, Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hsR).1, hA₂U⟩,
        by rw [Finset.card_insert_of_notMem hsNotA₂, hA₂c], fun x hx y hy hadj => ?_⟩
      have hyR : y ∈ R := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hy).1, fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.mp hx with rfl | hxA₂
      · exact hsink y hyR hadj
      · exact hno x hxA₂ y hyR hadj
  obtain ⟨A₂, hA₂U, hA₂c, hno⟩ := hpeel (U.card - U.card / 2) (Nat.sub_le _ _)
  let A₁ : Finset W := U \ A₂
  refine ⟨A₁, A₂, Finset.sdiff_subset, hA₂U, disjoint_sdiff_self_left, ?_, hA₂c, ?_⟩
  · rw [Finset.card_sdiff_of_subset hA₂U, hA₂c]; omega
  · unfold arcCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp2, hp1⟩
    exact hno p.1 hp2 p.2 hp1

/-- **Paper 2 Theorem 3.3(2) — Unbounded Separation `vecChiF(Sin(q)) > √q / 2`:**
Every fractional acyclic cover of `Sin(q)` of weight `θ` obeys `Real.sqrt q / 2 < θ`
(proving `vecChiF(Sin(q)) → ∞` while `γ_cov^(1/2)(Sin(q)) ≥ 1 / 2`!). -/
theorem singer_vecChiF_gt_half_sqrt (hS' : IsOrientedSingerDiffSet q S') {θ : ℝ}
    (hcov : (covToHR (singerDigraph S' hS'.2.1)).HasFracAcyclicCover θ) :
    Real.sqrt (q : ℝ) / 2 < θ := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let n := q ^ 2 + q + 1
  let D := singerDigraph S' hS'.2.1
  have hσ := singer_secondSingularVal_le_sqrt hS'
  have hcard_acyc : ∀ U : Finset (ZMod n), (covToHR D).IsAcyclic U →
      (U.card : ℝ) ≤ 2 * (n : ℝ) * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) + 1 := by
    intro U hU
    obtain ⟨A₁, A₂, _, _, _, hA₁c, hA₂c, hzero⟩ := acyclic_split_zero_arcs D hU
    have hmix := directed_spectral_no_arcs_bound D (singer_outDeg hS') (singer_inDeg hS') hzero
    have hcardZ : Fintype.card (ZMod n) = n := ZMod.card n
    rw [hcardZ] at hmix
    set s : ℝ := (A₂.card : ℝ)
    set t : ℝ := (A₁.card : ℝ)
    have hsn : s ≤ (n : ℝ) := by
      have hle : A₂.card ≤ n := by rw [← hcardZ]; exact Finset.card_le_univ A₂
      dsimp only [s]; exact_mod_cast hle
    have htn : t ≤ (n : ℝ) := by
      have hle : A₁.card ≤ n := by rw [← hcardZ]; exact Finset.card_le_univ A₁
      dsimp only [t]; exact_mod_cast hle
    have hσ_sq : (secondSingularVal (adjMatrix D) ((q + 1 : ℕ) : ℝ)) ^ 2 ≤ (q : ℝ) := by
      have h1 : (secondSingularVal (adjMatrix D) ((q + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.sqrt (q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (secondSingularVal_nonneg _ _) hσ 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg q)] at h1
    have hprod_le : ((q + 1 : ℕ) : ℝ) ^ 2 * (s * t) ≤ (q : ℝ) * (n : ℝ) ^ 2 := by
      have h1 : (secondSingularVal (adjMatrix D) ((q + 1 : ℕ) : ℝ)) ^ 2 *
          ((n : ℝ) - s) * ((n : ℝ) - t) ≤ (q : ℝ) * (n : ℝ) ^ 2 := by
        have hns : 0 ≤ (n : ℝ) - s := sub_nonneg.mpr hsn
        have hnt : 0 ≤ (n : ℝ) - t := sub_nonneg.mpr htn
        have hmul1 : ((n : ℝ) - s) * ((n : ℝ) - t) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) A₂.card])
            (by linarith [Nat.cast_nonneg (α := ℝ) A₁.card]) hnt (Nat.cast_nonneg n)
        nlinarith [sq_nonneg (secondSingularVal (adjMatrix D) ((q + 1 : ℕ) : ℝ))]
      nlinarith
    have hsqrt_st : Real.sqrt (s * t) ≤ (n : ℝ) * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) := by
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hq1_pos]
      have hsq : (Real.sqrt (s * t) * ((q : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by dsimp only [s, t]; positivity),
          Real.sq_sqrt (Nat.cast_nonneg q)]
        push_cast at hprod_le
        linarith
      have hnn1 : 0 ≤ Real.sqrt (s * t) * ((q : ℝ) + 1) := by positivity
      have hnn2 : 0 ≤ (n : ℝ) * Real.sqrt (q : ℝ) := by positivity
      nlinarith
    -- `U.card = A₁.card + A₂.card ≤ 2 * √(A₁.card * A₂.card) + 1` since `|A₂.card - A₁.card| ≤ 1`!
    have hdiff : A₂.card ≤ A₁.card + 1 := by omega
    have hsumU : (U.card : ℝ) = t + s := by
      have h1 : U.card = A₁.card + A₂.card := by omega
      dsimp only [s, t]; exact_mod_cast h1
    have hts : t + s ≤ 2 * Real.sqrt (s * t) + 1 := by
      have h1 : t ≤ s := by dsimp only [s, t]; exact_mod_cast (show A₁.card ≤ A₂.card by omega)
      have h2 : s ≤ t + 1 := by dsimp only [s, t]; exact_mod_cast hdiff
      have hsq : (2 * t) ^ 2 ≤ (2 * Real.sqrt (s * t)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by dsimp only [s, t]; positivity)]
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        nlinarith
      have h2t_le : 2 * t ≤ 2 * Real.sqrt (s * t) := by
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        nlinarith [Real.sqrt_nonneg (s * t)]
      linarith
    have hmul2 : 2 * ((n : ℝ) * Real.sqrt (q : ℝ) / ((q : ℝ) + 1)) =
        2 * (n : ℝ) * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) := by ring
    linarith
  -- Double-count the fractional acyclic cover `x`!
  rcases hcov with ⟨_, x, hx_nn, hx_acyc, hx_sum, hx_cov⟩
  set M : ℝ := 2 * (n : ℝ) * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) + 1
  have hM_pos : 0 < M := by positivity
  have hsum_v : (n : ℝ) ≤ M * θ := by
    have h1 : (n : ℝ) ≤ ∑ v : ZMod n, ∑ U ∈ Finset.univ.filter (fun U : Finset (ZMod n) => v ∈ U), x U := by
      calc (n : ℝ) = ∑ _v : ZMod n, (1 : ℝ) := by simp [ZMod.card n]
        _ ≤ ∑ v : ZMod n, ∑ U ∈ Finset.univ.filter (fun U : Finset (ZMod n) => v ∈ U), x U :=
            Finset.sum_le_sum fun v _ => by convert hx_cov v
    have h2 : (∑ v : ZMod n, ∑ U ∈ Finset.univ.filter (fun U : Finset (ZMod n) => v ∈ U), x U) =
        ∑ U : Finset (ZMod n), (U.card : ℝ) * x U := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        show Finset.univ.filter (fun v => v ∈ U) = U by ext v; simp]
    have h3 : ∑ U : Finset (ZMod n), (U.card : ℝ) * x U ≤ ∑ U : Finset (ZMod n), M * x U := by
      refine Finset.sum_le_sum fun U _ => ?_
      rcases eq_or_lt_of_le (hx_nn U) with h0 | hpos
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_right (hcard_acyc U (hx_acyc U hpos)) (le_of_lt hpos)
    rw [← Finset.mul_sum] at h3
    have h4 : M * ∑ U : Finset (ZMod n), x U ≤ M * θ :=
      mul_le_mul_of_nonneg_left hx_sum (le_of_lt hM_pos)
    linarith
  -- Show `(Real.sqrt q / 2) * M < n`, hence `Real.sqrt q / 2 < θ`!
  have hstrict : (Real.sqrt (q : ℝ) / 2) * M < (n : ℝ) := by
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hmul : (Real.sqrt (q : ℝ) / 2) * M =
        (n : ℝ) * (q : ℝ) / ((q : ℝ) + 1) + Real.sqrt (q : ℝ) / 2 := by
      dsimp only [M]
      rw [mul_add, mul_one]
      have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg q)
      field_simp [ne_of_gt hq1_pos]
      nlinarith [hsq]
    rw [hmul]
    -- Need `n * q / (q + 1) + √q / 2 < n ↔ √q * (q + 1) < 2 * n`.
    have hsqrt_lt : Real.sqrt (q : ℝ) * ((q : ℝ) + 1) < 2 * (n : ℝ) := by
      have hsq : (Real.sqrt (q : ℝ) * ((q : ℝ) + 1)) ^ 2 < (2 * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
        dsimp only [n]
        push_cast
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hS'.1.1
        nlinarith
      nlinarith [Real.sqrt_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) n]
    rw [← sub_pos]
    have hrew : (n : ℝ) - ((n : ℝ) * (q : ℝ) / ((q : ℝ) + 1) + Real.sqrt (q : ℝ) / 2) =
        (2 * (n : ℝ) - Real.sqrt (q : ℝ) * ((q : ℝ) + 1)) / (2 * ((q : ℝ) + 1)) := by
      field_simp [ne_of_gt hq1_pos]
      ring
    rw [hrew]
    exact div_pos (by linarith) (by positivity)
  nlinarith

end SingerProperties

/-- **Singer's Theorem (1938) for ALL Prime Powers `q = p ^ r ≥ 2`:**
For every prime `p` and every `r ≥ 1` (`q = p ^ r`), there exists a Singer planar difference set
`S ⊆ ZMod (q^2 + q + 1)` of size `q + 1`! Constructed from `K = GaloisField p (3 * r)` and its
fixed subfield `F = {x ∈ K | x^q = x}` of order `q`, using any `2`-dimensional `F`-hyperplane
`H ⊂ K` and a cyclic generator `g` of `Kˣ`. -/
theorem exists_singerDiffSet_prime_power (p r : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) :
    ∃ S : Finset (ZMod ((p ^ r) ^ 2 + (p ^ r) + 1)), IsSingerDiffSet (p ^ r) S := by
  set q : ℕ := p ^ r
  set n : ℕ := q ^ 2 + q + 1
  have hq2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := hp.out.two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨ne_of_gt hn_pos⟩
  have h3r_ne : 3 * r ≠ 0 := by omega
  let K := GaloisField p (3 * r)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (3 * r) h3r_ne]
    dsimp only [q]; rw [← pow_mul, mul_comm]
  have hcardK_units : Fintype.card Kˣ = (q - 1) * n := by
    have hu := Fintype.card_units (α := K)
    rw [hcardK] at hu
    have hq3_ge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    have hfac : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
      zify [show 1 ≤ q by omega, hq3_ge]
      ring
    rw [hu, hfac]
  -- Define the subfield `F = {x : K | x ^ q = x}` of order `q`.
  let F : Subfield K :=
    { carrier := {x : K | x ^ q = x}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, mul_pow] at *; rw [ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [show q = p ^ r from rfl, add_pow_char_pow, ha, hb]
      zero_mem' := by simp [zero_pow (by positivity : q ≠ 0)]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        by_cases hp2 : p = 2
        · have : CharP K 2 := hp2 ▸ (inferInstance : CharP K p)
          have hneg : -a = a := CharTwo.neg_eq a
          rw [hneg, ha]
        · have hodd_p : Odd p := hp.out.odd_of_ne_two hp2
          have hodd_q : Odd q := hodd_p.pow
          rw [hodd_q.neg_pow, ha]
      inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq, inv_pow] at *; rw [ha] }
  let : Fintype F := Fintype.ofFinite F
  -- Pick a cyclic generator `g` of `Kˣ` of order `(q - 1) * n`.
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (q - 1) * n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card, hcardK_units]
  -- Bijection `Φ : ZMod n × Fin (q - 1) → Kˣ`, `(a, t) ↦ g ^ (a.val + t.val * n)`.
  let Φ : ZMod n × Fin (q - 1) → Kˣ := fun p => g ^ (p.1.val + p.2.val * n)
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ heq
    have hlt1 : a₁.val + t₁.val * n < orderOf g := by
      rw [hord_g]
      have ha1 : a₁.val < n := ZMod.val_lt a₁
      have ht1 : t₁.val + 1 ≤ q - 1 := t₁.isLt
      nlinarith
    have hlt2 : a₂.val + t₂.val * n < orderOf g := by
      rw [hord_g]
      have ha2 : a₂.val < n := ZMod.val_lt a₂
      have ht2 : t₂.val + 1 ≤ q - 1 := t₂.isLt
      nlinarith
    have hmod := pow_eq_pow_iff_modEq.mp heq
    have hval : a₁.val + t₁.val * n = a₂.val + t₂.val * n := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact hmod
    have ha_eq : a₁.val = a₂.val := by
      have h1 := congrArg (· % n) hval
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ZMod.val_lt a₁), Nat.mod_eq_of_lt (ZMod.val_lt a₂)] at h1
      exact h1
    have ht_eq : t₁.val = t₂.val := by nlinarith
    exact Prod.ext ((ZMod.val_injective n) ha_eq) (Fin.ext ht_eq)
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hΦ_inj, by rw [Fintype.card_prod, ZMod.card n, Fintype.card_fin, hcardK_units, mul_comm]⟩
  -- Characterize `F`: `((Φ (a, t) : Kˣ) : K) ∈ F ↔ a = 0`!
  have hΦ_mem_F : ∀ (a : ZMod n) (t : Fin (q - 1)), ((Φ (a, t) : Kˣ) : K) ∈ F ↔ a = 0 := by
    intro a t
    have hmem_iff : ((Φ (a, t) : Kˣ) : K) ∈ F ↔ (Φ (a, t)) ^ (q - 1) = 1 := by
      change ((Φ (a, t) : Kˣ) : K) ^ q = ((Φ (a, t) : Kˣ) : K) ↔ (Φ (a, t)) ^ (q - 1) = 1
      constructor
      · intro h
        apply Units.ext
        push_cast
        have hmul : ((Φ (a, t) : Kˣ) : K) ^ (q - 1) * ((Φ (a, t) : Kˣ) : K) =
            1 * ((Φ (a, t) : Kˣ) : K) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), h, one_mul]
        exact mul_right_cancel₀ (Φ (a, t)).ne_zero hmul
      · intro h
        have h1 : ((Φ (a, t) : Kˣ) : K) ^ (q - 1) = 1 := by
          have := congrArg Units.val h; simpa using this
        calc ((Φ (a, t) : Kˣ) : K) ^ q
            = ((Φ (a, t) : Kˣ) : K) ^ (q - 1) * ((Φ (a, t) : Kˣ) : K) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
          _ = ((Φ (a, t) : Kˣ) : K) := by rw [h1, one_mul]
    rw [hmem_iff]
    dsimp only [Φ]
    rw [← pow_mul, orderOf_dvd_iff_pow_eq_one.symm, hord_g]
    have hcancel : (q - 1) * n ∣ (a.val + t.val * n) * (q - 1) ↔ n ∣ a.val := by
      rw [mul_comm (a.val + t.val * n) (q - 1), Nat.mul_dvd_mul_iff_left (by omega : 0 < q - 1)]
      exact Nat.dvd_add_left (dvd_mul_left n t.val)
    rw [hcancel]
    constructor
    · intro hdvd
      have ha_lt : a.val < n := ZMod.val_lt a
      have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd ha_lt
      exact (ZMod.val_eq_zero a).mp ha0
    · rintro rfl; simp
  -- Compute `Fintype.card F = q` and `Module.finrank F K = 3`!
  have hcardF : Fintype.card F = q := by
    let eU : {x : F // x ≠ 0} ≃ {u : Kˣ // (u : K) ∈ F} :=
      { toFun := fun x => ⟨Units.mk0 x.1.1 (fun h => x.2 (Subtype.ext h)), x.1.2⟩
        invFun := fun u => ⟨⟨u.1.1, u.2⟩, fun h => u.1.ne_zero (congrArg Subtype.val h)⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun u => by ext; rfl }
    have hcard_nz : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {x : F // x = 0} = 1 from Fintype.card_subtype_eq 0]
    have hcard_u : Fintype.card {u : Kˣ // (u : K) ∈ F} = q - 1 := by
      let eP : Fin (q - 1) ≃ {u : Kˣ // (u : K) ∈ F} :=
        { toFun := fun t => ⟨Φ (0, t), (hΦ_mem_F 0 t).mpr rfl⟩
          invFun := fun u => (Equiv.ofBijective Φ hΦ_bij |>.symm u.1).2
          left_inv := fun t => by
            have := (Equiv.ofBijective Φ hΦ_bij).symm_apply_apply (0, t)
            exact congrArg Prod.snd this
          right_inv := fun u => by
            apply Subtype.ext
            set p := (Equiv.ofBijective Φ hΦ_bij).symm u.1
            have hp : Φ p = u.1 := (Equiv.ofBijective Φ hΦ_bij).apply_symm_apply u.1
            have ha0 : p.1 = 0 := (hΦ_mem_F p.1 p.2).mp (hp.symm ▸ u.2)
            change Φ (0, p.2) = u.1
            rw [← ha0]; exact hp }
      rw [← Fintype.card_congr eP, Fintype.card_fin]
    have h1 : Fintype.card F - 1 = q - 1 := by
      rw [← hcard_nz, Fintype.card_congr eU, hcard_u]
    have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  have hfinrankK : Module.finrank F K = 3 := by
    have hpow := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [hcardK, hcardF] at hpow
    exact (Nat.pow_right_injective (by omega : 1 < q) hpow.symm)
  -- Pick a 2-dimensional `F`-hyperplane `H ⊂ K` via a basis of `K` over `F`!
  let b : Module.Basis (Fin 3) F K := Module.finBasisOfFinrankEq F K hfinrankK
  let H : Submodule F K := LinearMap.ker (b.coord 0)
  have hfinrankH : Module.finrank F H = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (b.coord 0)
    have hrange : LinearMap.range (b.coord 0) = ⊤ := by
      rw [eq_top_iff]; intro c _
      exact ⟨c • b 0, by simp⟩
    have htop : Module.finrank F (⊤ : Submodule F F) = 1 := by
      rw [finrank_top, Module.finrank_self]
    rw [hrange, htop, hfinrankK] at hrn
    dsimp only [H]
    omega
  -- Key invariance: `((g ^ (a.val + t.val * n)) : K) ∈ H` depends ONLY on `a : ZMod n`!
  have hgn_in_F : ∀ (t : Fin (q - 1)), ((g ^ (t.val * n) : Kˣ) : K) ∈ F := fun t => by
    have h := (hΦ_mem_F 0 t).mpr rfl
    simpa [Φ] using h
  have hΦ_H_iff : ∀ (a : ZMod n) (t : Fin (q - 1)),
      ((Φ (a, t) : Kˣ) : K) ∈ H ↔ ((g ^ a.val : Kˣ) : K) ∈ H := by
    intro a t
    have hmul : ((Φ (a, t) : Kˣ) : K) =
        ((g ^ (t.val * n) : Kˣ) : K) * ((g ^ a.val : Kˣ) : K) := by
      dsimp only [Φ]; rw [pow_add, mul_comm (g ^ a.val)]; push_cast; rfl
    let cF : F := ⟨((g ^ (t.val * n) : Kˣ) : K), hgn_in_F t⟩
    have hcF_ne : cF ≠ 0 := fun h => (g ^ (t.val * n)).ne_zero (congrArg Subtype.val h)
    rw [hmul]
    change cF • ((g ^ a.val : Kˣ) : K) ∈ H ↔ ((g ^ a.val : Kˣ) : K) ∈ H
    constructor
    · intro h
      have h1 := H.smul_mem cF⁻¹ h
      rwa [inv_smul_smul₀ hcF_ne] at h1
    · exact H.smul_mem cF
  -- Define `S = {a : ZMod n | (g ^ a.val : K) ∈ H}`!
  let S : Finset (ZMod n) := Finset.univ.filter (fun a : ZMod n => ((g ^ a.val : Kˣ) : K) ∈ H)
  -- Helper: for any `F`-submodule `M ≤ K`, `|{a : ZMod n | g^a ∈ M}| * (q - 1) = q ^ (finrank F M) - 1`.
  have hsubmod_count : ∀ (M : Submodule F K),
      (Finset.univ.filter (fun a : ZMod n => ((g ^ a.val : Kˣ) : K) ∈ M)).card * (q - 1) =
        q ^ (Module.finrank F M) - 1 := by
    intro M
    let : Fintype M := Fintype.ofFinite M
    have hM_inv : ∀ (a : ZMod n) (t : Fin (q - 1)),
        ((Φ (a, t) : Kˣ) : K) ∈ M ↔ ((g ^ a.val : Kˣ) : K) ∈ M := by
      intro a t
      have hmul : ((Φ (a, t) : Kˣ) : K) =
          ((g ^ (t.val * n) : Kˣ) : K) * ((g ^ a.val : Kˣ) : K) := by
        dsimp only [Φ]; rw [pow_add, mul_comm (g ^ a.val)]; push_cast; rfl
      let cF : F := ⟨((g ^ (t.val * n) : Kˣ) : K), hgn_in_F t⟩
      have hcF_ne : cF ≠ 0 := fun h => (g ^ (t.val * n)).ne_zero (congrArg Subtype.val h)
      rw [hmul]
      change cF • ((g ^ a.val : Kˣ) : K) ∈ M ↔ ((g ^ a.val : Kˣ) : K) ∈ M
      exact ⟨fun h => by have := M.smul_mem cF⁻¹ h; rwa [inv_smul_smul₀ hcF_ne] at this,
        M.smul_mem cF⟩
    let S_M : Finset (ZMod n) := Finset.univ.filter (fun a : ZMod n => ((g ^ a.val : Kˣ) : K) ∈ M)
    let eM1 : {x : M // x ≠ 0} ≃ {u : Kˣ // (u : K) ∈ M} :=
      { toFun := fun x => ⟨Units.mk0 x.1.1 (fun h => x.2 (Subtype.ext h)), x.1.2⟩
        invFun := fun u => ⟨⟨u.1.1, u.2⟩, fun h => u.1.ne_zero (congrArg Subtype.val h)⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun u => by ext; rfl }
    let eM2 : {a : ZMod n // a ∈ S_M} × Fin (q - 1) ≃ {u : Kˣ // (u : K) ∈ M} :=
      { toFun := fun p => ⟨Φ (p.1.1, p.2), (hM_inv p.1.1 p.2).mpr (Finset.mem_filter.mp p.1.2).2⟩
        invFun := fun u =>
          let p := (Equiv.ofBijective Φ hΦ_bij).symm u.1
          have hp : Φ p = u.1 := (Equiv.ofBijective Φ hΦ_bij).apply_symm_apply u.1
          (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM_inv p.1 p.2).mp (hp.symm ▸ u.2)⟩⟩, p.2)
        left_inv := fun ⟨⟨a, ha⟩, t⟩ => by
          dsimp only
          have h : (Equiv.ofBijective Φ hΦ_bij).symm (Φ (a, t)) = (a, t) :=
            (Equiv.ofBijective Φ hΦ_bij).symm_apply_apply (a, t)
          rw [Prod.mk.injEq]
          exact ⟨Subtype.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩
        right_inv := fun u => by
          apply Subtype.ext
          exact (Equiv.ofBijective Φ hΦ_bij).apply_symm_apply u.1 }
    have hcardM : Fintype.card M = q ^ (Module.finrank F M) := by
      rw [Module.card_eq_pow_finrank (K := F) (V := M), hcardF]
    have hcard_nz : Fintype.card {x : M // x ≠ 0} = q ^ (Module.finrank F M) - 1 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {x : M // x = 0} = 1 from Fintype.card_subtype_eq 0, hcardM]
    have hcard_prod : Fintype.card ({a : ZMod n // a ∈ S_M} × Fin (q - 1)) = S_M.card * (q - 1) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    rw [← hcard_prod, Fintype.card_congr eM2, ← Fintype.card_congr eM1, hcard_nz]
  -- (1) `S.card = q + 1`:
  have hS_card : S.card = q + 1 := by
    have h := hsubmod_count H
    rw [hfinrankH] at h
    have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfac] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) h
  -- (2) Unique difference representation for every `d ≠ 0`:
  refine ⟨S, hq2, hS_card, fun d hd => ?_⟩
  let gd : K := ((g ^ d.val : Kˣ) : K)
  let mulGd : K ≃ₗ[F] K :=
    { toFun := fun x => gd * x
      map_add' := fun x y => mul_add gd x y
      map_smul' := fun c x => by
        change gd * ((c : K) * x) = (c : K) * (gd * x); ring
      invFun := fun x => gd⁻¹ * x
      left_inv := fun x => inv_mul_cancel_left₀ (g ^ d.val).ne_zero x
      right_inv := fun x => mul_inv_cancel_left₀ (g ^ d.val).ne_zero x }
  let H' : Submodule F K := H.comap mulGd.toLinearMap
  have hfinrankH' : Module.finrank F H' = 2 := by
    have heq : H' = H.map mulGd.symm.toLinearMap := by
      ext x
      simp only [H', Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun hx => ⟨mulGd x, hx, mulGd.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ => by rw [← hyx, mulGd.apply_symm_apply]; exact hy⟩
    rw [heq, LinearEquiv.finrank_map_eq, hfinrankH]
  -- Prove `H' ≠ H`: otherwise the multiplier ring `A = {y : K | ∀ x ∈ H, y * x ∈ H}` is a subfield
  -- strictly between `F` and `K`, impossible since `[K : F] = 3` is prime!
  have hH_ne : H' ≠ H := by
    intro heq
    have hgd_stab : ∀ x ∈ H, gd * x ∈ H := fun x hx => by
      have hx' : x ∈ H' := heq.symm ▸ hx
      exact hx'
    let A : Subfield K :=
      { carrier := {y : K | ∀ x ∈ H, y * x ∈ H}
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ x hx => by
          rw [mul_assoc]; exact hy₁ _ (hy₂ x hx)
        one_mem' := fun x hx => by simpa using hx
        add_mem' := fun {y₁ y₂} hy₁ hy₂ x hx => by
          rw [add_mul]; exact H.add_mem (hy₁ x hx) (hy₂ x hx)
        zero_mem' := fun x _ => by simp
        neg_mem' := fun {y} hy x hx => by
          rw [neg_mul]; exact H.neg_mem (hy x hx)
        inv_mem' := fun {y} hy => by
          by_cases hy0 : y = 0
          · subst hy0; intro x _; simp
          · intro x hx
            -- `z ↦ y * z` is an injective map `H → H`, hence surjective since `H` is finite!
            let : Fintype H := Fintype.ofFinite H
            let f_y : H → H := fun z => ⟨y * z.1, hy z.1 z.2⟩
            have hfy_inj : Function.Injective f_y := fun z₁ z₂ h =>
              Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val h))
            obtain ⟨z, hz⟩ := Finite.injective_iff_surjective.mp hfy_inj ⟨x, hx⟩
            have hzx : y * z.1 = x := congrArg Subtype.val hz
            have hinv : y⁻¹ * x = z.1 := by rw [← hzx, inv_mul_cancel_left₀ hy0]
            rw [hinv]; exact z.2 }
    let : Fintype A := Fintype.ofFinite A
    have hF_le_A : ∀ c : F, (c : K) ∈ A := fun c x hx => H.smul_mem c hx
    -- `A` is an `F`-submodule of `K` with `finrank F A ≤ 2` (embeds into `H` via `y ↦ y * b 1`).
    let A_mod : Submodule F K :=
      { carrier := (A : Set K)
        add_mem' := A.add_mem'
        zero_mem' := A.zero_mem'
        smul_mem' := fun c {y} hy => A.mul_mem' (hF_le_A c) hy }
    have hcardA_le : Fintype.card A ≤ q ^ 2 := by
      have hb1_mem : b 1 ∈ H := by simp [H, LinearMap.mem_ker]
      have hb1_ne : b 1 ≠ 0 := b.ne_zero 1
      let : Fintype H := Fintype.ofFinite H
      have hinj : Function.Injective (fun y : A => (⟨y.1 * b 1, by
          have hy := y.2 (b 1) hb1_mem; exact hy⟩ : H)) := fun y₁ y₂ h =>
        Subtype.ext (mul_right_cancel₀ hb1_ne (congrArg Subtype.val h))
      calc Fintype.card A ≤ Fintype.card H := Fintype.card_le_of_injective _ hinj
        _ = q ^ 2 := by rw [Module.card_eq_pow_finrank (K := F) (V := H), hcardF, hfinrankH]
    -- `|A| = q ^ dA` and `q ^ 3 = |K| = |A| ^ dAK = q ^ (dA * dAK)`, so `dA ∣ 3` and `dA ≤ 2` ⇒ `dA = 1`!
    let : Fintype A_mod := Fintype.ofFinite A_mod
    have hcardA_eq : Fintype.card A = q ^ (Module.finrank F A_mod) := by
      have heq_t : Fintype.card A = Fintype.card A_mod :=
        Fintype.card_congr (Equiv.refl _)
      rw [heq_t, Module.card_eq_pow_finrank (K := F) (V := A_mod), hcardF]
    have hpowK : q ^ 3 = (Fintype.card A) ^ (Module.finrank A K) := by
      rw [← hcardK]; exact Module.card_eq_pow_finrank (K := A) (V := K)
    rw [hcardA_eq, ← pow_mul q (Module.finrank F A_mod)] at hpowK
    have hmul3 : Module.finrank F A_mod * Module.finrank A K = 3 :=
      (Nat.pow_right_injective (by omega : 1 < q) hpowK).symm
    have hdA_le2 : Module.finrank F A_mod ≤ 2 := by
      rw [hcardA_eq] at hcardA_le
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hcardA_le
    have hdA_eq1 : Module.finrank F A_mod = 1 := by
      have hdvd : Module.finrank F A_mod ∣ 3 := ⟨Module.finrank A K, hmul3.symm⟩
      have hpos : 1 ≤ Module.finrank F A_mod := by
        by_contra h0; have : Module.finrank F A_mod = 0 := by omega
        rw [this, zero_mul] at hmul3; omega
      have hne2 : Module.finrank F A_mod ≠ 2 := fun h2 => by rw [h2] at hmul3; omega
      omega
    have hcardA_q : Fintype.card A = q := by rw [hcardA_eq, hdA_eq1, pow_one]
    -- Since `F ⊆ A` and `|F| = q = |A|`, `A = F`, hence `gd ∈ F`!
    have hgd_in_F : gd ∈ F := by
      let emb : F → A := fun c => ⟨c.1, hF_le_A c⟩
      have hemb_inj : Function.Injective emb := fun c₁ c₂ h =>
        Subtype.ext (congrArg (fun a : A => a.1) h)
      have hemb_surj : Function.Surjective emb :=
        (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, by rw [hcardF, hcardA_q]⟩ |>.2
      obtain ⟨c, hc⟩ := hemb_surj ⟨gd, hgd_stab⟩
      have hce : (c : K) = gd := congrArg Subtype.val hc
      exact hce ▸ c.2
    have hgd_zero : d = 0 := (hΦ_mem_F d ⟨0, by omega⟩).mp (by simpa [Φ, gd] using hgd_in_F)
    exact hd hgd_zero
  -- By Grassmann dimension formula, `finrank F (H ⊓ H') = 1`!
  have hfinrank_inf : Module.finrank F (H ⊓ H' : Submodule F K) = 1 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H H'
    have hsup_le : Module.finrank F (H ⊔ H' : Submodule F K) ≤ 3 :=
      (Submodule.finrank_le (H ⊔ H')).trans hfinrankK.le
    have hinf_lt : Module.finrank F (H ⊓ H' : Submodule F K) < 2 := by
      by_contra hge
      have hinf_eq : Module.finrank F (H ⊓ H' : Submodule F K) = 2 := by
        have hle := Submodule.finrank_mono (inf_le_left : H ⊓ H' ≤ H)
        omega
      have hEq1 : H ⊓ H' = H := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have hEq2 : H ⊓ H' = H' := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact hH_ne (hEq2.symm.trans hEq1)
    omega
  -- Hence `|{b : ZMod n | g^b ∈ H ⊓ H'}| = 1`, giving the unique `(b + d, b) ∈ S × S`!
  have hM_card : (Finset.univ.filter (fun b : ZMod n =>
      ((g ^ b.val : Kˣ) : K) ∈ (H ⊓ H' : Submodule F K))).card = 1 := by
    have h := hsubmod_count (H ⊓ H')
    rw [hfinrank_inf, pow_one] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (by simpa using h)
  -- Identify `g ^ b ∈ H ⊓ H'` with `b ∈ S ∧ b + d ∈ S`!
  have hmem_inf_iff : ∀ b : ZMod n,
      ((g ^ b.val : Kˣ) : K) ∈ (H ⊓ H' : Submodule F K) ↔ b ∈ S ∧ b + d ∈ S := by
    intro b
    simp only [Submodule.mem_inf, S, Finset.mem_filter, Finset.mem_univ, true_and, H',
      Submodule.mem_comap]
    refine and_congr Iff.rfl ?_
    change gd * ((g ^ b.val : Kˣ) : K) ∈ H ↔ ((g ^ (b + d).val : Kˣ) : K) ∈ H
    have hsum_mod : (b + d).val = (b.val + d.val) % n := ZMod.val_add b d
    have hdiv_mod := Nat.div_add_mod (b.val + d.val) n
    -- Handle `b.val + d.val = (b + d).val + k * n` for ANY `k : ℕ` using `(g ^ n : K) ∈ F`:
    -- since `(g ^ n) ^ (q - 1) = g ^ ((q - 1) * n) = 1`, `(g ^ n : K) ∈ F` holds for ALL `q ≥ 2`!
    have hgn1 : ((g ^ n : Kˣ) : K) ∈ F := by
      change ((g ^ n : Kˣ) : K) ^ q = ((g ^ n : Kˣ) : K)
      have h1 : (g ^ n) ^ (q - 1) = 1 := by
        rw [← pow_mul, mul_comm n (q - 1), ← hord_g, pow_orderOf_eq_one]
      have h1K : ((g ^ n : Kˣ) : K) ^ (q - 1) = 1 := by
        have := congrArg Units.val h1; simpa using this
      calc ((g ^ n : Kˣ) : K) ^ q
          = ((g ^ n : Kˣ) : K) ^ (q - 1) * ((g ^ n : Kˣ) : K) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = ((g ^ n : Kˣ) : K) := by rw [h1K, one_mul]
    let k := (b.val + d.val) / n
    have hgnk : ((g ^ (k * n) : Kˣ) : K) ∈ F := by
      have : ((g ^ (k * n) : Kˣ) : K) = (((g ^ n : Kˣ) : K)) ^ k := by
        rw [mul_comm k n, pow_mul]; push_cast; rfl
      rw [this]; exact F.pow_mem hgn1 k
    let cF : F := ⟨((g ^ (k * n) : Kˣ) : K), hgnk⟩
    have hcF_ne : cF ≠ 0 := fun h => (g ^ (k * n)).ne_zero (congrArg Subtype.val h)
    have hmul : gd * ((g ^ b.val : Kˣ) : K) = cF • ((g ^ (b + d).val : Kˣ) : K) := by
      change ((g ^ d.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K) =
        ((g ^ (k * n) : Kˣ) : K) * ((g ^ (b + d).val : Kˣ) : K)
      have hexp : d.val + b.val = k * n + (b + d).val := by
        rw [hsum_mod]; dsimp only [k]; linarith [hdiv_mod, mul_comm n ((b.val + d.val) / n)]
      have hg_eq : g ^ d.val * g ^ b.val = g ^ (k * n) * g ^ (b + d).val := by
        rw [← pow_add, ← pow_add, hexp]
      have := congrArg Units.val hg_eq
      simpa using this
    rw [hmul]
    exact ⟨fun h => by have := H.smul_mem cF⁻¹ h; rwa [inv_smul_smul₀ hcF_ne] at this,
      H.smul_mem cF⟩
  obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hM_card
  have hb₀_in : b₀ ∈ Finset.univ.filter (fun b : ZMod n =>
      ((g ^ b.val : Kˣ) : K) ∈ (H ⊓ H' : Submodule F K)) := by
    rw [hb₀_eq]; exact Finset.mem_singleton_self b₀
  have hb₀_mem : b₀ ∈ S ∧ b₀ + d ∈ S := (hmem_inf_iff b₀).mp (Finset.mem_filter.mp hb₀_in).2
  refine ⟨(b₀ + d, b₀), ⟨hb₀_mem.2, hb₀_mem.1, by ring⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  have ha_eq : a = b + d := eq_add_of_sub_eq' hab
  have hb_in : b ∈ Finset.univ.filter (fun b : ZMod n =>
      ((g ^ b.val : Kˣ) : K) ∈ (H ⊓ H' : Submodule F K)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hmem_inf_iff b).mpr ⟨hb, ha_eq ▸ ha⟩⟩
  rw [hb₀_eq, Finset.mem_singleton] at hb_in
  subst hb_in; rw [ha_eq]

/-- **Paper 2 Theorem 3.3(2) — Complete All-Prime-Power Singer Projective-Plane Theorem:**
For every prime power `q = p ^ r ≥ 2`, there exists an oriented Singer projective-plane Cayley
digraph `Sin(q) = Cay(ZMod (q^2 + q + 1), S')` which is simultaneously oriented, doubly
`(q + 1)`-regular, strongly connected, module-prime, non-round (under every vertex ordering),
has `q₂ ≥ 2` (for `q ≥ 3`), satisfies `HasHalfCovGe (1 / 2)` (`γ_cov^(1/2) ≥ 1 / 2`), and
satisfies `vecChiF(Sin(q)) > √q / 2`! -/
theorem singer_prime_power_complete (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    let q := p ^ r
    ∃ (S' : Finset (ZMod (q ^ 2 + q + 1))) (hS' : IsOrientedSingerDiffSet q S'),
      let D := singerDigraph S' hS'.2.1
      IsOriented D ∧
      (∀ x, (D.outN {x}).card = q + 1) ∧
      (∀ x, (D.inN {x}).card = q + 1) ∧
      D.IsStronglyConnected ∧
      D.IsPrime ∧
      (∀ e : Fin (q ^ 2 + q + 1) ≃ ZMod (q ^ 2 + q + 1), ¬ (D.comap e).IsRound) ∧
      (3 ≤ q → 2 ≤ D.q2) ∧
      D.HasHalfCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ D.gammaHalfCov ∧
      (∀ θ : ℝ, (covToHR D).HasFracAcyclicCover θ → Real.sqrt (q : ℝ) / 2 < θ) := by
  intro q
  obtain ⟨S, hS⟩ := exists_singerDiffSet_prime_power p r hr
  obtain ⟨c, hS'⟩ := exists_oriented_singer_shift hS
  exact ⟨S.image (· + c), hS', singer_isOriented hS', singer_outDeg hS', singer_inDeg hS',
    singer_isStrong hS', singer_isPrime hS', singer_not_isRound hS',
    fun hq3 => singer_q2_ge_two hS' hq3,
    (singer_halfCov_ge_half hS').1, (singer_halfCov_ge_half hS').2,
    fun _ hcov => singer_vecChiF_gt_half_sqrt hS' hcov⟩

end SingerDigraphs

/-! ============================================================================
## BLOCK 2: Paper 2 Theorem 2.3(2)–(3) — Strict-Positivity Rigidity,
SNC-Witness Separation, & Minimal-Failure Collatz–Wielandt Anatomy
============================================================================ -/

section StrictPositivityAndRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Paper 2 Theorem 2.3(2) / Neon #5 Theorem 2.5(1) — Impossibility of Disjoint-Cover 2-QKs:**
If `Q₁, Q₂ ∈ QK(D)` have disjoint closed in-neighborhoods, then `Q₁ ∪ Q₂` is independent and
`B(Q₁ ∪ Q₂) = B(Q₁) ∪ B(Q₂)`. In particular, `B(Q₁) ⊔ B(Q₂) = V` forces `Q₁ ∪ Q₂` to be a kernel. -/
theorem disjoint_cover_two_qk_isKernel (D : Coverage.Digraph V) {Q₁ Q₂ : Finset V}
    (hQ₁ : D.IsQuasiKernel Q₁) (hQ₂ : D.IsQuasiKernel Q₂)
    (hdisj : Disjoint (D.closedIn Q₁) (D.closedIn Q₂)) :
    D.IsIndep (Q₁ ∪ Q₂) ∧
    D.closedIn (Q₁ ∪ Q₂) = D.closedIn Q₁ ∪ D.closedIn Q₂ ∧
    (D.closedIn Q₁ ∪ D.closedIn Q₂ = Finset.univ → D.IsKernel (Q₁ ∪ Q₂)) := by
  have hind : D.IsIndep (Q₁ ∪ Q₂) := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hQ₁.1 u hu1 v hv1 hadj
    · exact Finset.disjoint_left.mp hdisj (D.subset_closedIn Q₁ hu1)
        ((D.mem_closedIn).mpr (Or.inr ⟨v, hv2, hadj⟩))
    · exact Finset.disjoint_left.mp hdisj
        ((D.mem_closedIn).mpr (Or.inr ⟨v, hv1, hadj⟩)) (D.subset_closedIn Q₂ hu2)
    · exact hQ₂.1 u hu2 v hv2 hadj
  have hcl : D.closedIn (Q₁ ∪ Q₂) = D.closedIn Q₁ ∪ D.closedIn Q₂ := by
    ext u
    simp only [Coverage.Digraph.mem_closedIn, Finset.mem_union]
    constructor
    · rintro ((h1 | h2) | ⟨x, hx1 | hx2, hux⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inr ⟨x, hx1, hux⟩)
      · exact Or.inr (Or.inr ⟨x, hx2, hux⟩)
    · rintro ((h1 | ⟨x, hx1, hux⟩) | (h2 | ⟨x, hx2, hux⟩))
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨x, Or.inl hx1, hux⟩
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨x, Or.inr hx2, hux⟩
  exact ⟨hind, hcl, fun huniv => ⟨hind, hcl.trans huniv⟩⟩

/-- **Paper 2 Theorem 2.3(2) / Neon #5 Theorem 2.5(2) — Strict-Positivity Coverage Gap:**
For every nonempty finite loopless digraph `D` and every vertex weight `f : V → ℝ` bounded below
by `f_min ≥ 0`, there exists a quasi-kernel `Q` achieving
`f(B_D(Q)) ≥ γ_cov^(1/2)(D) * f(V) + (1 / 2) * f_min * q_2(D)`. -/
theorem strictPos_cov_gap_ge [Nonempty V] (D : Coverage.Digraph V)
    (f : V → ℝ) {f_min : ℝ} (hf_min_nn : 0 ≤ f_min) (hf_min : ∀ v : V, f_min ≤ f v) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧
      D.gammaHalfCov * (∑ v : V, f v) + (1 / 2 : ℝ) * f_min * (D.q2 : ℝ) ≤
        ∑ v ∈ D.closedIn Q, f v := by
  have hf_nn : ∀ v : V, 0 ≤ f v := fun v => hf_min_nn.trans (hf_min v)
  have hhalf : D.HasHalfCovGe D.gammaHalfCov :=
    (D.hasHalfCovGe_iff_le_gammaHalfCov D.gammaHalfCov).mpr le_rfl
  obtain ⟨Q, hQ, hQcov⟩ := hhalf f hf_nn
  refine ⟨Q, hQ, ?_⟩
  have hsplit : ∑ v ∈ D.closedIn Q, f v = D.halfWeight f Q + (1 / 2 : ℝ) * ∑ v ∈ Q, f v := by
    rw [D.sum_closedIn_of_isIndep hQ.1, Coverage.Digraph.halfWeight]
    ring
  have hfQ_ge : (Q.card : ℝ) * f_min ≤ ∑ v ∈ Q, f v := by
    calc (Q.card : ℝ) * f_min = ∑ _v ∈ Q, f_min := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Q, f v := Finset.sum_le_sum fun v _ => hf_min v
  have hq2_le : (D.q2 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast D.q2_le_of_isQuasiKernel hQ
  have hmul_le : f_min * (D.q2 : ℝ) ≤ f_min * (Q.card : ℝ) :=
    mul_le_mul_of_nonneg_left hq2_le hf_min_nn
  linarith

/-- Simplex & strict-inequality corollary of `strictPos_cov_gap_ge`: for every strictly positive
probability weight `f ∈ Δ(V)` (`f v ≥ f_min > 0`, `∑ f = 1`),
`∃ Q ∈ QK(D), γ_cov^(1/2)(D) + (1 / 2) * f_min * q_2(D) ≤ f(B(Q))` and strictly
`γ_cov^(1/2)(D) < f(B(Q))`. -/
theorem strictPos_cov_gap_ge_simplex [Nonempty V] (D : Coverage.Digraph V)
    (f : V → ℝ) {f_min : ℝ} (hf_min_pos : 0 < f_min) (hf_min : ∀ v : V, f_min ≤ f v)
    (hsum : ∑ v : V, f v = 1) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧
      D.gammaHalfCov + (1 / 2 : ℝ) * f_min * (D.q2 : ℝ) ≤ ∑ v ∈ D.closedIn Q, f v ∧
      D.gammaHalfCov < ∑ v ∈ D.closedIn Q, f v := by
  obtain ⟨Q, hQ, hcov⟩ := strictPos_cov_gap_ge D f (le_of_lt hf_min_pos) hf_min
  rw [hsum, mul_one] at hcov
  have hq2_pos : (0 : ℝ) < (D.q2 : ℝ) := by
    obtain ⟨Q₀, hQ₀, hQ₀c⟩ := D.exists_isQuasiKernel_card_eq_q2
    have hpos : 0 < D.q2 := by rw [← hQ₀c]; exact (D.nonempty_of_isQuasiKernel hQ₀).card_pos
    exact_mod_cast hpos
  have hgap_pos : 0 < (1 / 2 : ℝ) * f_min * (D.q2 : ℝ) := by positivity
  exact ⟨Q, hQ, hcov, by linarith⟩

/-- Uniform-weight corollary of `strictPos_cov_gap_ge`:
`∃ Q ∈ QK(D), γ_cov^(1/2)(D) + q_2(D) / (2 * |V|) ≤ |B_D(Q)| / |V|`. -/
theorem uniform_cov_gap_ge [Nonempty V] (D : Coverage.Digraph V) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧
      D.gammaHalfCov + (D.q2 : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
        ((D.closedIn Q).card : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨Q, hQ, hcov⟩ := strictPos_cov_gap_ge D (fun _ => (1 : ℝ) / (Fintype.card V : ℝ))
    (by positivity) (fun _ => le_rfl)
  refine ⟨Q, hQ, ?_⟩
  have hsum1 : ∑ _v : V, (1 : ℝ) / (Fintype.card V : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hn_pos]
  have hsumQ : ∑ _v ∈ D.closedIn Q, (1 : ℝ) / (Fintype.card V : ℝ) =
      ((D.closedIn Q).card : ℝ) / (Fintype.card V : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum1, mul_one, hsumQ] at hcov
  have halg : (1 / 2 : ℝ) * (1 / (Fintype.card V : ℝ)) * (D.q2 : ℝ) =
      (D.q2 : ℝ) / (2 * (Fintype.card V : ℝ)) := by ring
  linarith

/-- Every digraph admitting a kernel satisfies `HasHalfCovGe (1 / 2)` (for any `f ≥ 0`). -/
lemma halfWeight_ge_half_of_isKernel (D : Coverage.Digraph V) {K : Finset V}
    (hK : D.IsKernel K) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) :
    (1 / 2 : ℝ) * (∑ v : V, f v) ≤ D.halfWeight f K := by
  have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
    rw [← D.sum_closedIn_of_isIndep hK.1, hK.2]
  have hnn : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
  rw [Coverage.Digraph.halfWeight]
  linarith

/-- **Paper 2 Theorem 2.3(2) / Neon #5 Theorem 2.5(3a) — Kernel Strict Positivity:**
No nonempty sink-free digraph with a kernel `K` attains `h_f(K) ≤ (1 / 2) * f(V)` for any
strictly positive `f > 0`. -/
theorem sinkFree_with_kernel_strict_halfCov_of_pos [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {K : Finset V} (hK : D.IsKernel K) {f : V → ℝ} (hf : ∀ v : V, 0 < f v) :
    (1 / 2 : ℝ) * (∑ v : V, f v) < D.halfWeight f K := by
  have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
    rw [← D.sum_closedIn_of_isIndep hK.1, hK.2]
  have hK_ne : K.Nonempty := D.nonempty_of_isQuasiKernel (D.isQuasiKernel_of_isKernel hK)
  obtain ⟨k, hkK⟩ := hK_ne
  obtain ⟨u, hku⟩ := hsf k
  have hu_notK : u ∉ K := fun huK => hK.1 k hkK u huK hku
  have hu_inK : u ∈ D.inN K := by
    have hucl : u ∈ D.closedIn K := by rw [hK.2]; exact Finset.mem_univ u
    rcases (D.mem_closedIn).mp hucl with h | ⟨x, hx, hux⟩
    · exact False.elim (hu_notK h)
    · exact (D.mem_inN).mpr ⟨x, hx, hux⟩
  have hin_pos : 0 < ∑ v ∈ D.inN K, f v :=
    Finset.sum_pos' (fun v _ => le_of_lt (hf v)) ⟨u, hu_inK, hf u⟩
  rw [Coverage.Digraph.halfWeight]
  linarith

/-- Helper: lexicographic maximizer on a nonempty finite set. -/
private lemma exists_lex_max_real_nat {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) (h : α → ℕ) :
    ∃ v ∈ s, ∀ w ∈ s, g w < g v ∨ (g w = g v ∧ h w ≤ h v) := by
  obtain ⟨v₁, hv₁, hmax₁⟩ := s.exists_max_image g hs
  let top : Finset α := s.filter fun w => g w = g v₁
  have htop_ne : top.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁, rfl⟩⟩
  obtain ⟨v, hv_top, hmax₂⟩ := top.exists_max_image h htop_ne
  have hv_s : v ∈ s := (Finset.mem_filter.mp hv_top).1
  have hgv : g v = g v₁ := (Finset.mem_filter.mp hv_top).2
  refine ⟨v, hv_s, fun w hw => ?_⟩
  rcases lt_or_eq_of_le (hmax₁ w hw) with hlt | heq
  · exact Or.inl (hgv.symm ▸ hlt)
  · exact Or.inr ⟨heq.trans hgv.symm, hmax₂ w (Finset.mem_filter.mpr ⟨hw, heq⟩)⟩

/-- Core single-step HAQT absorption lemma: if `v` maximizes `(deltaHalf univ f v, |B(v)|)`
lexicographically in an HAQT digraph `D`, then every `w ∈ asymOutOn univ v` reaches `v` in
`≤ 2` steps. -/
private lemma haqt_lex_max_asymOut_in_twoBall (D : Coverage.Digraph V) (hHAQT : D.IsHAQT)
    {f : V → ℝ} (hf : ∀ u : V, 0 ≤ f u) {v : V}
    (hlex : ∀ w : V, D.deltaHalf Finset.univ f w < D.deltaHalf Finset.univ f v ∨
      (D.deltaHalf Finset.univ f w = D.deltaHalf Finset.univ f v ∧
        (D.closedInPtOn Finset.univ w).card ≤ (D.closedInPtOn Finset.univ v).card))
    {w : V} (hw : w ∈ D.asymOutOn Finset.univ v) :
    w ∈ D.closedIn (D.closedIn {v}) := by
  by_contra hnot2
  rcases Finset.mem_filter.mp hw with ⟨_, hvw, hnwv⟩
  have hno2 : ∀ u : V, D.adj w u → ¬ D.adj u v := fun u hwu huv =>
    hnot2 ((D.mem_closedIn).mpr
      (Or.inr ⟨u, (D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, huv⟩), hwu⟩))
  have hBv_sub_Iw : D.closedInPtOn Finset.univ v ⊆ D.inOn Finset.univ w := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, rfl | huv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvw⟩
    · have huw_ne : u ≠ w := fun h => hnwv (h ▸ huv)
      rcases hHAQT u v w huv hvw huw_ne hnwv with huw | hwu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩
      · exact False.elim (hno2 u hwu huv)
  have hIw_sub_Bw : D.inOn Finset.univ w ⊆ D.closedInPtOn Finset.univ w := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Finset.mem_filter.mp hu).2⟩
  have hIv_sub_Bv : D.inOn Finset.univ v ⊆ D.closedInPtOn Finset.univ v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Finset.mem_filter.mp hu).2⟩
  have hcard_lt : (D.closedInPtOn Finset.univ v).card < (D.closedInPtOn Finset.univ w).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hBv_sub_Iw.trans hIw_sub_Bw, fun heq => ?_⟩
    have hw_in : w ∈ D.closedInPtOn Finset.univ w := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl rfl⟩
    exact D.loopless w (Finset.mem_filter.mp (hBv_sub_Iw (heq ▸ hw_in))).2
  have hao_sub : D.asymOutOn Finset.univ w ⊆ D.asymOutOn Finset.univ v := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, hwz, hnzw⟩
    have hvz_ne : v ≠ z := fun h => hnzw (h ▸ hvw)
    rcases hHAQT v w z hvw hwz hvz_ne hnzw with hvz | hzv
    · by_cases hzv' : D.adj z v
      · have hzIw := hBv_sub_Iw (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inr hzv'⟩)
        exact False.elim (hnzw (Finset.mem_filter.mp hzIw).2)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz, hzv'⟩
    · have hzIw := hBv_sub_Iw (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inr hzv⟩)
      exact False.elim (hnzw (Finset.mem_filter.mp hzIw).2)
  have hsum_in_le : ∑ u ∈ D.inOn Finset.univ v, f u ≤ ∑ u ∈ D.inOn Finset.univ w, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg (hIv_sub_Bv.trans hBv_sub_Iw) fun u _ _ => hf u
  have hsum_ao_le : ∑ u ∈ D.asymOutOn Finset.univ w, f u ≤ ∑ u ∈ D.asymOutOn Finset.univ v, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg hao_sub fun u _ _ => hf u
  have hdh_le : D.deltaHalf Finset.univ f v ≤ D.deltaHalf Finset.univ f w := by
    rw [Coverage.Digraph.deltaHalf, Coverage.Digraph.deltaHalf]; linarith
  rcases hlex w with hlt | ⟨_, hle⟩
  · linarith
  · omega

/-- **Paper 2 Theorem 2.3(2) / Neon #5 Theorem 2.5(3b) — HAQT Digon Exclusion:**
Every HAQT digraph containing at least one digon `a ↔ b` satisfies strict inequality
`(1 / 2) * f(V) < h_f(Q)` for some QK `Q` under EVERY strictly positive weight `f > 0`. -/
theorem haqt_with_digon_strict_halfCov_of_pos (D : Coverage.Digraph V)
    (hHAQT : D.IsHAQT) (hdig : ∃ a b : V, D.adj a b ∧ D.adj b a)
    {f : V → ℝ} (hf : ∀ v : V, 0 < f v) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ (1 / 2 : ℝ) * (∑ v : V, f v) < D.halfWeight f Q := by
  obtain ⟨a, b, hab, hba⟩ := hdig
  have : Nonempty V := ⟨a⟩
  have hf_nn : ∀ v : V, 0 ≤ f v := fun v => le_of_lt (hf v)
  obtain ⟨v, _, hlex⟩ := exists_lex_max_real_nat (Finset.univ : Finset V) Finset.univ_nonempty
    (fun w => D.deltaHalf Finset.univ f w) (fun w => (D.closedInPtOn Finset.univ w).card)
  have hmax : ∀ w : V, D.deltaHalf Finset.univ f w ≤ D.deltaHalf Finset.univ f v := fun w => by
    rcases hlex w (Finset.mem_univ w) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hdelta_pos : 0 < D.deltaHalf Finset.univ f v := by
    have hsum_pos : 0 < ∑ u : V, f u * D.deltaHalf Finset.univ f u := by
      rw [D.sum_mul_deltaHalf_eq_digons]
      refine mul_pos (by norm_num) ?_
      refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun w _ => by
        split_ifs
        · exact mul_nonneg (hf_nn u) (hf_nn w)
        · exact le_rfl) ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun w _ => by
        split_ifs
        · exact mul_nonneg (hf_nn a) (hf_nn w)
        · exact le_rfl) ⟨b, Finset.mem_univ b, by simp [hab, hba, mul_pos (hf a) (hf b)]⟩⟩
    have hsum_le : ∑ u : V, f u * D.deltaHalf Finset.univ f u ≤
        (∑ u : V, f u) * D.deltaHalf Finset.univ f v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmax u) (hf_nn u)
    have htot_pos : 0 < ∑ u : V, f u :=
      Finset.sum_pos (fun u _ => hf u) Finset.univ_nonempty
    nlinarith
  let Nv : Finset V := D.closedUndirOn Finset.univ v
  let U' : Finset V := Finset.univ \ Nv
  have hU'_haqt : (D.induce U').IsHAQT := fun x y z hxy hyz hxz hzy =>
    hHAQT x.1 y.1 z.1 hxy hyz (fun h => hxz (Subtype.ext h)) hzy
  obtain ⟨S', hS'_qk, hS'_cov⟩ :=
    (D.hasHalfCovGe_induce_iff).mp ((D.induce U').haqt_greedy_king_halfCov hU'_haqt) f hf_nn
  let S : Finset V := insert v S'
  have hv_Nv : v ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩
  have hv_notS' : v ∉ S' := fun hv' => (Finset.mem_sdiff.mp (hS'_qk.1 hv')).2 hv_Nv
  have hS_ind : D.IsIndep S := by
    intro x hx y hy hadj
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact D.loopless _ hadj
    · exact (Finset.mem_sdiff.mp (hS'_qk.1 hy')).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr (Or.inr hadj)⟩)
    · exact (Finset.mem_sdiff.mp (hS'_qk.1 hx')).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inr (Or.inl hadj)⟩)
    · exact hS'_qk.2.1 x hx' y hy' hadj
  have hS_qk : D.IsQuasiKernel S := by
    refine ⟨hS_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    by_cases huU' : u ∈ U'
    · have huR := hS'_qk.2.2 huU'
      rw [Coverage.Digraph.mem_closedInOn] at huR
      rcases huR.1 with h1 | ⟨y, hy, huy⟩
      · rw [Coverage.Digraph.mem_closedInOn] at h1
        exact D.subset_closedIn _ (D.closedIn_mono (Finset.subset_insert v S') ((D.mem_closedIn).mpr h1.1))
      · rw [Coverage.Digraph.mem_closedInOn] at hy
        exact (D.mem_closedIn).mpr
          (Or.inr ⟨y, D.closedIn_mono (Finset.subset_insert v S') ((D.mem_closedIn).mpr hy.1), huy⟩)
    · have huNv : u ∈ Nv := by
        by_contra hnot; exact huU' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
      rcases (Finset.mem_filter.mp huNv).2 with rfl | hin | hout
      · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_insert_self u S'))
      · exact D.subset_closedIn _ ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_insert_self v S', hin⟩))
      · by_cases hback : D.adj u v
        · exact D.subset_closedIn _ ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_insert_self v S', hback⟩))
        · have hu2 := haqt_lex_max_asymOut_in_twoBall D hHAQT hf_nn
            (fun w => hlex w (Finset.mem_univ w))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hout, hback⟩)
          exact D.closedIn_mono (D.closedIn_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v S'))) hu2
  refine ⟨S, hS_qk, ?_⟩
  have hpart : ∑ u : V, f u = (∑ u ∈ Nv, f u) + ∑ u ∈ U', f u := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Nv)]
  have hin_disj : Disjoint (D.inOn Finset.univ v) (D.inN S' ∩ U') :=
    Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Or.inl (Finset.mem_filter.mp h1).2)⟩)
  have hin_sub : D.inOn Finset.univ v ∪ (D.inN S' ∩ U') ⊆ D.inN S := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (D.mem_inN).mpr ⟨v, Finset.mem_insert_self v S', (Finset.mem_filter.mp h1).2⟩
    · exact D.inN_mono (Finset.subset_insert v S') (Finset.mem_inter.mp h2).1
  have hsum_in : (∑ u ∈ D.inOn Finset.univ v, f u) + (∑ u ∈ D.inN S' ∩ U', f u) ≤ ∑ u ∈ D.inN S, f u := by
    rw [← Finset.sum_union hin_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hin_sub fun u _ _ => hf_nn u
  have hsum_S : ∑ u ∈ S, f u = f v + ∑ u ∈ S', f u := Finset.sum_insert hv_notS'
  have hstep_v := D.inOn_add_half_eq Finset.univ f (Finset.mem_univ v)
  rw [Coverage.Digraph.halfWeight, hsum_S, hpart]
  linarith

/-- **Paper 2 Theorem 2.3(2) / Neon #5 Theorem 2.5(3c) — Semicomplete Positive-Equality Rigidity:**
For every nonempty finite semicomplete digraph `D` and every strictly positive vertex weight `f > 0`,
all quasi-kernels of `D` satisfy `h_f(Q) ≤ (1 / 2) * f(V)` if and only if `D` is an **odd-order
oriented tournament** whose skew-symmetric adjacency matrix `S = A_D - A_Dᵀ` satisfies `S *ᵥ f = 0`
(equivalently, `f` is a full-support bipartisan equilibrium of `D`). -/
theorem semicomplete_halfCov_equality_rigidity [Nonempty V] (D : Coverage.Digraph V)
    (hSemi : D.IsSemicomplete) {f : V → ℝ} (hf : ∀ v : V, 0 < f v) :
    (∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q ≤ (1 / 2 : ℝ) * ∑ v : V, f v) ↔
      D.IsTournament ∧ Odd (Fintype.card V) ∧ (adjMatrix D - (adjMatrix D)ᵀ) *ᵥ f = 0 := by
  have hf_nn : ∀ v : V, 0 ≤ f v := fun v => le_of_lt (hf v)
  constructor
  · intro hall
    -- Step 1: `D` has no digons (by HAQT digon exclusion), hence `D` is a tournament.
    have hnodig : ∀ u v : V, ¬ (D.adj u v ∧ D.adj v u) := fun u v hdig => by
      obtain ⟨Q, hQ, hgt⟩ := haqt_with_digon_strict_halfCov_of_pos D
        hSemi.isQuasiTransitive.isHAQT ⟨u, v, hdig⟩ hf
      linarith [hall Q hQ]
    have hTour : D.IsTournament := fun u v huv => by
      rcases hSemi u v huv with h1 | h2
      · exact Or.inl ⟨h1, fun h2 => hnodig u v ⟨h1, h2⟩⟩
      · exact Or.inr ⟨h2, fun h1 => hnodig u v ⟨h1, h2⟩⟩
    -- Step 2: The lex-maximizer `v₀` of `(deltaHalf, |B|)` is a king (`{v₀} ∈ QK`), so `deltaHalf ≤ 0` everywhere.
    obtain ⟨v₀, _, hlex⟩ := exists_lex_max_real_nat (Finset.univ : Finset V) Finset.univ_nonempty
      (fun w => D.deltaHalf Finset.univ f w) (fun w => (D.closedInPtOn Finset.univ w).card)
    have hv₀_king : D.IsQuasiKernel {v₀} := by
      refine ⟨D.isIndep_singleton v₀, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
      by_cases huv : u = v₀
      · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_singleton.mpr huv))
      · rcases hTour u v₀ huv with ⟨hu0, _⟩ | ⟨h0u, hnu0⟩
        · exact D.subset_closedIn _ ((D.mem_closedIn).mpr (Or.inr ⟨v₀, Finset.mem_singleton_self v₀, hu0⟩))
        · exact haqt_lex_max_asymOut_in_twoBall D hSemi.isQuasiTransitive.isHAQT hf_nn
            (fun w => hlex w (Finset.mem_univ w))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0u, hnu0⟩)
    have hcu_univ : D.closedUndirOn Finset.univ v₀ = Finset.univ := by
      ext u; simp only [Coverage.Digraph.closedUndirOn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : u = v₀
      · exact Or.inl h
      · exact Or.inr (hSemi u v₀ h)
    have hin_eq : D.inOn Finset.univ v₀ = D.inN {v₀} := by
      ext u; simp [Coverage.Digraph.inOn, Coverage.Digraph.mem_inN]
    have hdh_v₀_le : D.deltaHalf Finset.univ f v₀ ≤ 0 := by
      have h1 := D.inOn_add_half_eq Finset.univ f (Finset.mem_univ v₀)
      rw [hcu_univ, hin_eq] at h1
      have h2 := hall {v₀} hv₀_king
      rw [Coverage.Digraph.halfWeight, Finset.sum_singleton] at h2
      linarith
    have hdh_le : ∀ w : V, D.deltaHalf Finset.univ f w ≤ 0 := fun w => by
      rcases hlex w (Finset.mem_univ w) with hlt | ⟨heq, _⟩ <;> linarith
    have hsum_dh_zero : ∑ w : V, f w * D.deltaHalf Finset.univ f w = 0 := by
      rw [D.sum_mul_deltaHalf_eq_digons]
      have h0 : ∑ w : V, ∑ u : V, (if D.adj u w ∧ D.adj w u then f w * f u else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun u _ => by simp [hnodig u w]
      rw [h0, mul_zero]
    have hdh_zero : ∀ w : V, D.deltaHalf Finset.univ f w = 0 := by
      intro w
      have hneg_zero : ∑ u : V, (-(f u * D.deltaHalf Finset.univ f u)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_dh_zero, neg_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
        have := mul_nonpos_of_nonneg_of_nonpos (hf_nn u) (hdh_le u); linarith).mp hneg_zero w (Finset.mem_univ w)
      have hmul0 : f w * D.deltaHalf Finset.univ f w = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (hf w))
    -- Step 3: `deltaHalf = 0` on a tournament is `(A - Aᵀ) *ᵥ f = 0`.
    have hSf : (adjMatrix D - (adjMatrix D)ᵀ) *ᵥ f = 0 := by
      ext v
      have h1 := hdh_zero v
      rw [Coverage.Digraph.deltaHalf] at h1
      have hin : D.inOn Finset.univ v = Finset.univ.filter (fun u => D.adj u v) := by
        ext u; simp [Coverage.Digraph.inOn]
      have hout : D.asymOutOn Finset.univ v = Finset.univ.filter (fun u => D.adj v u) := by
        ext u; simp only [Coverage.Digraph.asymOutOn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun hback => hnodig v u ⟨h, hback⟩⟩⟩
      rw [hin, hout, Finset.sum_filter, Finset.sum_filter] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, adjMatrix,
        Pi.zero_apply]
      have hrew : ∑ u : V, ((if D.adj v u then (1 : ℝ) else 0) - (if D.adj u v then 1 else 0)) * f u =
          (∑ u : V, if D.adj v u then f u else 0) - (∑ u : V, if D.adj u v then f u else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [hrew]; linarith
    -- Step 4: Mod-2 involutivity `(J - I)^2 = I` forces `Odd (Fintype.card V)`!
    have hOdd : Odd (Fintype.card V) := by
      rw [← Nat.not_even_iff_odd]
      intro hEven
      let S : Matrix V V ℤ := fun u v => if D.adj u v then 1 else if D.adj v u then -1 else 0
      have hSR : (Int.castRingHom ℝ).mapMatrix S = adjMatrix D - (adjMatrix D)ᵀ := by
        ext u v
        change ((S u v : ℤ) : ℝ) = (adjMatrix D - (adjMatrix D)ᵀ) u v
        simp only [S, Matrix.sub_apply, Matrix.transpose_apply, adjMatrix]
        by_cases h1 : D.adj u v
        · have h2 : ¬ D.adj v u := fun h => hnodig u v ⟨h1, h⟩
          simp [h1, h2]
        · by_cases h2 : D.adj v u <;> simp [h1, h2]
      have hdetR : ((Int.castRingHom ℝ).mapMatrix S).det = 0 := by
        by_contra hne
        let M : Matrix V V ℝ := (Int.castRingHom ℝ).mapMatrix S
        have hMf : M *ᵥ f = 0 := by dsimp only [M]; rw [hSR]; exact hSf
        have hscal : M.det • f = 0 := by
          calc M.det • f = (M.det • (1 : Matrix V V ℝ)) *ᵥ f := by
                rw [Matrix.smul_mulVec, Matrix.one_mulVec]
            _ = (M.adjugate * M) *ᵥ f := by rw [Matrix.adjugate_mul]
            _ = M.adjugate *ᵥ (M *ᵥ f) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hMf, Matrix.mulVec_zero]
        have hv0 := congrFun hscal v₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv0
        exact (mul_eq_zero.mp hv0).elim hne (ne_of_gt (hf v₀))
      have hdetZ : S.det = 0 := by
        rw [← RingHom.map_det] at hdetR
        exact Int.cast_eq_zero.mp hdetR
      let S₂ : Matrix V V (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix S
      have hdet2 : S₂.det = 0 := by
        dsimp only [S₂]; rw [← RingHom.map_det, hdetZ, map_zero]
      have hS₂_val : ∀ u v : V, S₂ u v = if u = v then 0 else 1 := fun u v => by
        change ((S u v : ℤ) : ZMod 2) = if u = v then 0 else 1
        simp only [S]
        by_cases huv : u = v
        · subst huv; simp [D.loopless u]
        · rcases hTour u v huv with ⟨h1, _⟩ | ⟨h2, h1⟩
          · simp [huv, h1]
          · have hneg1 : (-1 : ZMod 2) = 1 := by decide
            simp [huv, h1, h2, hneg1]
      have hS₂_sq : S₂ * S₂ = 1 := by
        rcases hEven with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by have := Fintype.card_pos (α := V); omega
        ext u v
        simp only [Matrix.mul_apply, hS₂_val, Matrix.one_apply]
        by_cases huv : u = v
        · subst huv
          have hterm : ∀ w : V,
              (if u = w then (0 : ZMod 2) else 1) * (if w = u then 0 else 1) =
                if w ∈ Finset.univ.erase u then 1 else 0 := fun w => by
            by_cases hwu : w = u
            · subst hwu; simp
            · simp [hwu, Ne.symm hwu]
          simp_rw [hterm, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
            show Finset.univ.filter (fun w => w ∈ Finset.univ.erase u) = Finset.univ.erase u by
              ext w; simp,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm, ↓reduceIte]
          have hodd : m + m - 1 = 2 * (m - 1) + 1 := by omega
          rw [hodd]; push_cast
          have h20 : (2 : ZMod 2) = 0 := by decide
          rw [h20, zero_mul, zero_add]
        · have hterm : ∀ w : V,
              (if u = w then (0 : ZMod 2) else 1) * (if w = v then 0 else 1) =
                if w ∈ (Finset.univ.erase u).erase v then 1 else 0 := fun w => by
            by_cases hwu : w = u
            · subst hwu; simp
            · by_cases hwv : w = v
              · subst hwv; simp
              · simp [hwu, hwv, Ne.symm hwu]
          simp_rw [hterm, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
            show Finset.univ.filter (fun w => w ∈ (Finset.univ.erase u).erase v) =
              (Finset.univ.erase u).erase v by ext w; simp,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm, huv, ↓reduceIte]
          have hev : m + m - 1 - 1 = 2 * (m - 1) := by omega
          rw [hev]; push_cast
          have h20 : (2 : ZMod 2) = 0 := by decide
          rw [h20, zero_mul]
      have h01 : (0 : ZMod 2) = 1 := by
        calc (0 : ZMod 2) = S₂.det * S₂.det := by rw [hdet2, mul_zero]
          _ = (S₂ * S₂).det := (Matrix.det_mul S₂ S₂).symm
          _ = (1 : Matrix V V (ZMod 2)).det := by rw [hS₂_sq]
          _ = 1 := Matrix.det_one
      exact (by decide : (0 : ZMod 2) ≠ 1) h01
    exact ⟨hTour, hOdd, hSf⟩
  · rintro ⟨hTour, _, hSf⟩ Q hQ
    have hQne : Q.Nonempty := D.nonempty_of_isQuasiKernel hQ
    have hQ1 : Q.card = 1 := le_antisymm (D.semicomplete_indep_card_le_one hSemi hQ.1) hQne.card_pos
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hQ1
    have hv0 := congrFun hSf v
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, adjMatrix,
      Pi.zero_apply] at hv0
    have hbal : (∑ u ∈ D.outN {v}, f u) = ∑ u ∈ D.inN {v}, f u := by
      have hout : D.outN {v} = Finset.univ.filter (fun u => D.adj v u) := by
        ext u; simp [Coverage.Digraph.mem_outN]
      have hin : D.inN {v} = Finset.univ.filter (fun u => D.adj u v) := by
        ext u; simp [Coverage.Digraph.mem_inN]
      rw [hout, hin, Finset.sum_filter, Finset.sum_filter]
      have hrew : ∑ u : V, ((if D.adj v u then (1 : ℝ) else 0) - (if D.adj u v then 1 else 0)) * f u =
          (∑ u : V, if D.adj v u then f u else 0) - (∑ u : V, if D.adj u v then f u else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [hrew] at hv0; linarith
    have hpart : ∑ u : V, f u = f v + (∑ u ∈ D.inN {v}, f u) + ∑ u ∈ D.outN {v}, f u := by
      have hunion : Finset.univ = insert v (D.inN {v} ∪ D.outN {v}) := by
        ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Coverage.Digraph.mem_inN, Coverage.Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
          true_iff]
        by_cases h : u = v
        · exact Or.inl h
        · rcases hTour u v h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      have hdisj : Disjoint (D.inN {v}) (D.outN {v}) := Finset.disjoint_left.mpr fun u h1 h2 => by
        have hu1 : D.adj u v := by simpa [Coverage.Digraph.mem_inN] using h1
        have hu2 : D.adj v u := by simpa [Coverage.Digraph.mem_outN] using h2
        have hne : u ≠ v := fun h => D.loopless v (h ▸ hu1)
        rcases hTour u v hne with ⟨_, hna⟩ | ⟨_, hnb⟩
        · exact hna hu2
        · exact hnb hu1
      have hv_not : v ∉ D.inN {v} ∪ D.outN {v} := by
        simp [Coverage.Digraph.mem_inN, Coverage.Digraph.mem_outN, D.loopless v]
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hv_not, Finset.sum_union hdisj]; ring
    rw [Coverage.Digraph.halfWeight, Finset.sum_singleton]
    linarith

/-- Oriented directed `3`-cycle `C₃` (`0 → 1 → 2 → 0`) on `Fin 3`. -/
def orientedC3 : Coverage.Digraph (Fin 3) where
  adj u v := (u.val + 1) % 3 = v.val
  loopless v h := by omega

/-- **Paper 2 Theorem 2.3(2) / SNC-Witness Separation (`snc_witness_separation_C3`):**
On oriented `C₃` (`0 → 1 → 2 → 0`) — which is oriented, strong, prime, and satisfies
`HasHalfCovGe (1 / 2)` — for every `M > 1`, the strictly positive probability weight
`f = (M^2, 1, M) / (M^2 + M + 1)` makes vertex `2` the **unique** weighted SNC witness of `C₃.op`
(`f(O_op(v)) ≤ f(O_op^2(v)) ↔ v = 2`), yet the sole quasi-kernel of `C₃` containing `2` is `{2}`
with `h_f({2}) = (1 + M / 2) / (M^2 + M + 1) < 1 / 2` (tending to `0` as `M → ∞`), whereas
`{1}` achieves `h_f({1}) = (M^2 + 1 / 2) / (M^2 + M + 1) > 1 / 2`! -/
theorem snc_witness_separation_C3 (M : ℝ) (hM : 1 < M) :
    let Z : ℝ := M ^ 2 + M + 1
    let f : Fin 3 → ℝ := fun i => if i = 0 then M ^ 2 / Z else if i = 1 then 1 / Z else M / Z
    IsOriented orientedC3 ∧
    orientedC3.IsStronglyConnected ∧
    orientedC3.IsPrime ∧
    orientedC3.HasHalfCovGe (1 / 2 : ℝ) ∧
    (∀ v : Fin 3, 0 < f v) ∧
    (∑ v : Fin 3, f v = 1) ∧
    (∀ v : Fin 3,
      ((∑ u ∈ orientedC3.op.outN {v}, f u) ≤ ∑ u ∈ orientedC3.op.outN (orientedC3.op.outN {v}), f u) ↔
        v = 2) ∧
    (∀ Q : Finset (Fin 3), orientedC3.IsQuasiKernel Q → (2 : Fin 3) ∈ Q → Q = {2}) ∧
    orientedC3.halfWeight f {2} = (1 + M / 2) / Z ∧
    orientedC3.halfWeight f {2} < 1 / 2 ∧
    orientedC3.IsQuasiKernel {1} ∧
    (1 / 2 : ℝ) < orientedC3.halfWeight f {1} := by
  intro Z f
  have hZ_pos : 0 < Z := by dsimp only [Z]; nlinarith
  have hTour : orientedC3.IsTournament := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [orientedC3]
  have hOri : IsOriented orientedC3 := fun u v huv hvu => by
    fin_cases u <;> fin_cases v <;> simp_all [orientedC3]
  have hStrong : orientedC3.IsStronglyConnected := by
    have h01 : orientedC3.adj 0 1 := by simp [orientedC3]
    have h12 : orientedC3.adj 1 2 := by simp [orientedC3]
    have h20 : orientedC3.adj 2 0 := by simp [orientedC3]
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single h01
    · exact .trans (.single h01) (.single h12)
    · exact .trans (.single h12) (.single h20)
    · exact .refl
    · exact .single h12
    · exact .single h20
    · exact .trans (.single h20) (.single h01)
    · exact .refl
  have hPrime : orientedC3.IsPrime := by
    intro Mset ⟨hMod, hM2, hMlt⟩
    have hM_card : Mset.card = 2 := by rw [Fintype.card_fin] at hMlt; omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hM_card
    have hex_c : ∃ c : Fin 3, c ∉ ({a, b} : Finset (Fin 3)) := by
      by_contra hall; push Not at hall
      have : ({a, b} : Finset (Fin 3)) = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ, Fintype.card_fin] at hMlt; omega
    obtain ⟨c, hc⟩ := hex_c
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have heq := (hMod a (Finset.mem_insert_self a {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) c hc).1
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [orientedC3]
  have hHalf : orientedC3.HasHalfCovGe (1 / 2 : ℝ) :=
    orientedC3.haqt_greedy_king_halfCov hTour.isSemicomplete.isQuasiTransitive.isHAQT
  have hf_pos : ∀ v : Fin 3, 0 < f v := fun v => by
    fin_cases v <;> dsimp only [f] <;> simp <;> positivity
  have hf_sum : ∑ v : Fin 3, f v = 1 := by
    rw [Fin.sum_univ_three]
    dsimp only [f]
    simp only [↓reduceIte, Fin.reduceEq]
    dsimp only [Z]
    field_simp [ne_of_gt hZ_pos]
    ring
  have hin0 : orientedC3.inN {0} = {2} := by ext u; fin_cases u <;> simp [Coverage.Digraph.mem_inN, orientedC3]
  have hin1 : orientedC3.inN {1} = {0} := by ext u; fin_cases u <;> simp [Coverage.Digraph.mem_inN, orientedC3]
  have hin2 : orientedC3.inN {2} = {1} := by ext u; fin_cases u <;> simp [Coverage.Digraph.mem_inN, orientedC3]
  have hop_out : ∀ v : Fin 3, orientedC3.op.outN {v} = orientedC3.inN {v} := fun v => by
    ext u; simp [Coverage.Digraph.mem_outN, Coverage.Digraph.mem_inN, Coverage.Digraph.op]
  have hsnc : ∀ v : Fin 3,
      ((∑ u ∈ orientedC3.op.outN {v}, f u) ≤ ∑ u ∈ orientedC3.op.outN (orientedC3.op.outN {v}), f u) ↔
        v = 2 := by
    intro v
    fin_cases v
    · simp only [Fin.zero_eta, hop_out, hin0, hin2, Finset.sum_singleton, Fin.reduceEq, iff_false]
      dsimp only [f]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [not_le]; exact div_lt_div_of_pos_right hM hZ_pos
    · simp only [Fin.mk_one, hop_out, hin1, hin0, Finset.sum_singleton, Fin.reduceEq, iff_false]
      dsimp only [f]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [not_le]; exact div_lt_div_of_pos_right (by nlinarith) hZ_pos
    · simp only [Fin.reduceFinMk, hop_out, hin2, hin1, Finset.sum_singleton, iff_true]
      dsimp only [f]; simp only [Fin.reduceEq, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hZ_pos)
  have hsole : ∀ Q : Finset (Fin 3), orientedC3.IsQuasiKernel Q → (2 : Fin 3) ∈ Q → Q = {2} := by
    intro Q hQ h2Q
    have hQ1 : Q.card ≤ 1 := orientedC3.semicomplete_indep_card_le_one hTour.isSemicomplete hQ.1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hQ1 (Finset.card_pos.mpr ⟨2, h2Q⟩))
    rw [Finset.mem_singleton.mp h2Q]
  have hhw2 : orientedC3.halfWeight f {2} = (1 + M / 2) / Z := by
    rw [Coverage.Digraph.halfWeight, hin2, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [f]; simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hhw2_lt : orientedC3.halfWeight f {2} < 1 / 2 := by
    rw [hhw2, div_lt_iff₀ hZ_pos]; dsimp only [Z]; nlinarith
  have h1_qk : orientedC3.IsQuasiKernel {1} := by
    refine ⟨orientedC3.isIndep_singleton 1, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    fin_cases u
    · exact orientedC3.subset_closedIn _ ((orientedC3.mem_closedIn).mpr (Or.inr ⟨1, Finset.mem_singleton_self 1, by simp [orientedC3]⟩))
    · exact orientedC3.subset_closedIn _ (orientedC3.subset_closedIn _ (Finset.mem_singleton_self 1))
    · exact (orientedC3.mem_closedIn).mpr (Or.inr ⟨0, (orientedC3.mem_closedIn).mpr (Or.inr ⟨1, Finset.mem_singleton_self 1, by simp [orientedC3]⟩), by simp [orientedC3]⟩)
  have hhw1_gt : (1 / 2 : ℝ) < orientedC3.halfWeight f {1} := by
    rw [Coverage.Digraph.halfWeight, hin1, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [f]; simp only [Fin.reduceEq, ↓reduceIte]
    have hrew : M ^ 2 / Z + 1 / 2 * (1 / Z) = (M ^ 2 + 1 / 2) / Z := by ring
    rw [hrew, lt_div_iff₀ hZ_pos]; dsimp only [Z]; nlinarith
  exact ⟨hOri, hStrong, hPrime, hHalf, hf_pos, hf_sum, hsnc, hsole, hhw2, hhw2_lt, h1_qk, hhw1_gt⟩

/-- **Paper 2 Theorem 2.3(3) / Neon #9 Theorem 1.4 — Minimal-Failure Collatz–Wielandt Anatomy:**
Every minimum-order counterexample `D` to `HasHalfCovGe (1 / 2)` is strongly connected,
module-prime, kernel-free, of order `≥ 2`, has `(asymCov D).SinkFree` (`δ⁺(D_asym) ≥ 1`),
satisfies `1 < perronRoot (adjMatrix D)`, has acyclic in-degree-`1` locus `D[V_{1⁻}]`, and admits
a normalized adversarial weight `f ∈ Δ(V)` satisfying the strict entrywise Collatz–Wielandt
inequality `f v < ((adjMatrix D)ᵀ *ᵥ f) v` (equivalently `f v < ∑ u ∈ D.inN {v}, f u`) for every
`v : V`! -/
theorem minimal_halfCov_counterexample_anatomy [Nonempty V] (D : Coverage.Digraph V)
    (hfail : ¬ D.HasHalfCovGe (1 / 2 : ℝ))
    (hmin : ∀ (m : ℕ), m < Fintype.card V → ∀ (G : Coverage.Digraph (Fin m)),
      G.HasHalfCovGe (1 / 2 : ℝ)) :
    D.IsStronglyConnected ∧
    D.IsPrime ∧
    (∀ K : Finset V, ¬ D.IsKernel K) ∧
    2 ≤ Fintype.card V ∧
    (asymCov D).SinkFree ∧
    1 < perronRoot (adjMatrix D) ∧
    (covToHR D).IsAcyclic (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) ∧
    ∃ f : V → ℝ,
      (∀ v : V, 0 ≤ f v) ∧
      (∑ v : V, f v = 1) ∧
      (∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q < 1 / 2) ∧
      (∀ v : V, f v < ((adjMatrix D)ᵀ *ᵥ f) v) := by
  -- Helper: every strictly smaller induced subdigraph satisfies `HasHalfCovGe (1 / 2)`.
  have hind_half : ∀ W : Finset V, W.card < Fintype.card V → (D.induce W).HasHalfCovGe (1 / 2 : ℝ) := by
    intro W hWlt
    let eW : Fin W.card ≃ {v : V // v ∈ W} := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    exact ((D.induce W).comap_hasHalfCovGe eW).mp (hmin W.card hWlt ((D.induce W).comap eW))
  -- (1) Strong connectivity:
  have hStrong : D.IsStronglyConnected := by
    by_contra hnot
    obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hnot
    have hC_half : (D.induce C).HasHalfCovGe (1 / 2 : ℝ) := hind_half C hClt
    have hR_half : ∀ X : Finset V, X ⊆ Finset.univ \ C → (D.induce X).HasHalfCovGe (1 / 2 : ℝ) := by
      intro X hX
      have hXlt : X.card < Fintype.card V := by
        have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ] at hle
        have hpos : 0 < C.card := hCne.card_pos
        omega
      exact hind_half X hXlt
    exact hfail (D.outClosed_condensation_halfCov hCout (by norm_num) hC_half hR_half)
  -- (2) Module-primality (universe-polymorphic lexicographic quotient):
  have hPrime : D.IsPrime := by
    intro M ⟨hMod, hM2, hMlt⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    let ι := Option {w : V // w ∉ M}
    let α : ι → Type _ := fun i => match i with
      | none => {u : V // u ∈ M}
      | some _ => {v : V // v = u₀}
    let : ∀ i : ι, Fintype (α i) := fun i => match i with
      | none => inferInstanceAs (Fintype {u : V // u ∈ M})
      | some _ => inferInstanceAs (Fintype {v : V // v = u₀})
    let : ∀ i : ι, DecidableEq (α i) := fun i => match i with
      | none => inferInstanceAs (DecidableEq {u : V // u ∈ M})
      | some _ => inferInstanceAs (DecidableEq {v : V // v = u₀})
    have : ∀ i : ι, Nonempty (α i) := fun i => by
      cases i with
      | none => exact ⟨⟨u₀, hu₀⟩⟩
      | some _ => exact ⟨⟨u₀, rfl⟩⟩
    let B : Coverage.Digraph ι :=
      { adj := fun i j => match i, j with
          | none, none => False
          | none, some w => D.adj u₀ w.1
          | some w, none => D.adj w.1 u₀
          | some w₁, some w₂ => D.adj w₁.1 w₂.1
        loopless := fun i => by cases i with | none => exact id | some w => exact D.loopless w.1 }
    let H : ∀ i : ι, Coverage.Digraph (α i) := fun i => match i with
      | none => D.induce M
      | some _ => Coverage.Digraph.empty {v : V // v = u₀}
    let e : (Σ i : ι, α i) ≃ V :=
      { toFun := fun x => match x with | ⟨none, u⟩ => u.1 | ⟨some w, _⟩ => w.1
        invFun := fun v => if hv : v ∈ M then ⟨none, ⟨v, hv⟩⟩ else ⟨some ⟨v, hv⟩, ⟨u₀, rfl⟩⟩
        left_inv := fun ⟨i, a⟩ => by
          cases i with
          | none => simp [a.2]
          | some w =>
            rcases a with ⟨v, rfl⟩
            simp [w.2]
        right_inv := fun v => by by_cases hv : v ∈ M <;> simp [hv] }
    have hcomap : B.lex H = D.comap e := by
      apply Coverage.Digraph.ext
      rintro ⟨i, a⟩ ⟨j, b⟩
      cases i with
      | none =>
        cases j with
        | none => simp [Coverage.Digraph.lex, Coverage.Digraph.comap, B, H, Coverage.Digraph.induce, e]
        | some w =>
          dsimp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, e]
          exact ⟨fun h => h.elim (fun h1 => (hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.mp h1) (fun ⟨heq, _⟩ => by cases heq),
            fun h => Or.inl ((hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.mpr h)⟩
      | some w₁ =>
        cases j with
        | none =>
          dsimp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, e]
          exact ⟨fun h => h.elim (fun h1 => (hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.mp h1) (fun ⟨heq, _⟩ => by cases heq),
            fun h => Or.inl ((hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.mpr h)⟩
        | some w₂ =>
          rcases a with ⟨va, rfl⟩; rcases b with ⟨vb, rfl⟩
          simp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, H, Coverage.Digraph.empty, e]
          exact ⟨fun h => h.elim id (fun ⟨_, h⟩ => h.elim), Or.inl⟩
    have hι_lt : Fintype.card ι < Fintype.card V := by
      have hnotM : Fintype.card {w : V // w ∉ M} = Fintype.card V - M.card := by
        rw [Fintype.card_subtype, show Finset.univ.filter (fun w : V => w ∉ M) = Finset.univ \ M by
          ext w; simp, Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
      rw [show Fintype.card ι = Fintype.card {w : V // w ∉ M} + 1 from Fintype.card_option, hnotM]
      omega
    have hB_half : B.HasHalfCovGe (1 / 2 : ℝ) := by
      let eB : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      exact (B.comap_hasHalfCovGe eB).mp (hmin (Fintype.card ι) hι_lt (B.comap eB))
    have hH_half : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ) := fun i => by
      cases i with
      | none => exact hind_half M hMlt
      | some w =>
        have h1lt : Fintype.card (α (some w)) < Fintype.card V := by
          have : Fintype.card (α (some w)) = 1 := Fintype.card_subtype_eq u₀
          omega
        let e1 : Fin (Fintype.card (α (some w))) ≃ α (some w) := (Fintype.equivFin _).symm
        exact ((H (some w)).comap_hasHalfCovGe e1).mp (hmin _ h1lt ((H (some w)).comap e1))
    have hlex_half := Coverage.Digraph.lex_hasHalfCovGe_half B H hB_half hH_half
    rw [hcomap] at hlex_half
    exact hfail ((D.comap_hasHalfCovGe e).mp hlex_half)
  -- (3) Kernel-freeness:
  have hKerFree : ∀ K : Finset V, ¬ D.IsKernel K := fun K hK =>
    hfail fun f hf => ⟨K, D.isQuasiKernel_of_isKernel hK, halfWeight_ge_half_of_isKernel D hK hf⟩
  -- (4) Order `≥ 2`:
  have hCard2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have h1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact hKerFree {v₀} ⟨D.isIndep_singleton v₀, by ext u; simp [Subsingleton.elim u v₀]⟩
  -- (5) Extract normalized adversarial weight `f ∈ Δ(V)`:
  have hex_f : ∃ f : V → ℝ, (∀ v : V, 0 ≤ f v) ∧ (∑ v : V, f v = 1) ∧
      ∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q < 1 / 2 := by
    rw [Coverage.Digraph.HasHalfCovGe] at hfail
    push Not at hfail
    obtain ⟨g, hg_nn, hg_lt⟩ := hfail
    have hS_pos : 0 < ∑ v : V, g v := by
      have hnn : 0 ≤ ∑ v : V, g v := Finset.sum_nonneg fun v _ => hg_nn v
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
        have hlt0 := hg_lt Q₀ hQ₀
        rw [← h0, mul_zero, Coverage.Digraph.halfWeight] at hlt0
        have h1 : 0 ≤ ∑ v ∈ D.inN Q₀, g v := Finset.sum_nonneg fun v _ => hg_nn v
        have h2 : 0 ≤ ∑ v ∈ Q₀, g v := Finset.sum_nonneg fun v _ => hg_nn v
        linarith
      · exact hpos
    let S : ℝ := ∑ v : V, g v
    let f : V → ℝ := fun v => g v / S
    refine ⟨f, fun v => div_nonneg (hg_nn v) (le_of_lt hS_pos),
      by dsimp only [f]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hS_pos), fun Q hQ => ?_⟩
    have hhw : D.halfWeight f Q = D.halfWeight g Q / S := by
      simp only [Coverage.Digraph.halfWeight, f, ← Finset.sum_div]; ring
    rw [hhw, div_lt_iff₀ hS_pos]
    linarith [hg_lt Q hQ]
  obtain ⟨f, hf_nn, hf_sum, hf_lt⟩ := hex_f
  -- (6) Singleton expansion: for every `v`, `v` has an asymmetric out-arc AND `f v < ∑ u ∈ D.inN {v}, f u`!
  have hExpand : ∀ v : V, (∃ r : V, D.adj v r ∧ ¬ D.adj r v) ∧ f v < ∑ u ∈ D.inN {v}, f u := by
    intro v
    let W : Finset V := Finset.univ \ D.closedIn {v}
    have hW_lt : W.card < Fintype.card V := by
      have hsub : W ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ W, fun heq =>
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ v)).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))⟩
      simpa using Finset.card_lt_card hsub
    obtain ⟨R, hR_qk, hR_cov⟩ := (D.hasHalfCovGe_induce_iff).mp (hind_half W hW_lt) f hf_nn
    have hv_inR : v ∈ D.inN R := by
      by_contra hv_notR
      let Q : Finset V := insert v R
      have hv_not_memR : v ∉ R := fun hvR =>
        (Finset.mem_sdiff.mp (hR_qk.1 hvR)).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))
      have hQ_ind : D.IsIndep Q := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with hxv | hxR <;> rcases Finset.mem_insert.mp hy with hyv | hyR
        · exact D.loopless _ (hxv ▸ hyv ▸ hadj)
        · exact hv_notR ((D.mem_inN).mpr ⟨y, hyR, hxv ▸ hadj⟩)
        · exact (Finset.mem_sdiff.mp (hR_qk.1 hxR)).2
            ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, hyv ▸ hadj⟩))
        · exact hR_qk.2.1 x hxR y hyR hadj
      have hQ_qk : D.IsQuasiKernel Q := by
        refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
        by_cases huB : u ∈ D.closedIn {v}
        · exact D.subset_closedIn _ (D.closedIn_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v R)) huB)
        · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
          have hu2 := hR_qk.2.2 huW
          rw [Coverage.Digraph.mem_closedInOn] at hu2
          rcases hu2.1 with h1 | ⟨y, hy, huy⟩
          · rw [Coverage.Digraph.mem_closedInOn] at h1
            exact D.subset_closedIn _ (D.closedIn_mono (Finset.subset_insert v R) ((D.mem_closedIn).mpr h1.1))
          · rw [Coverage.Digraph.mem_closedInOn] at hy
            exact (D.mem_closedIn).mpr (Or.inr ⟨y, D.closedIn_mono (Finset.subset_insert v R) ((D.mem_closedIn).mpr hy.1), huy⟩)
      have hdisj_in : Disjoint (D.inN R ∩ W) (D.inN {v}) := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (D.inN_subset_closedIn {v} h2)
      have hsub_in : (D.inN R ∩ W) ∪ D.inN {v} ⊆ D.inN Q := Finset.union_subset
        (Finset.inter_subset_left.trans (D.inN_mono (Finset.subset_insert v R)))
        (D.inN_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v R)))
      have hsum_in : (∑ u ∈ D.inN R ∩ W, f u) + ∑ u ∈ D.inN {v}, f u ≤ ∑ u ∈ D.inN Q, f u := by
        rw [← Finset.sum_union hdisj_in]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => hf_nn u
      have hsum_Q : ∑ u ∈ Q, f u = f v + ∑ u ∈ R, f u := Finset.sum_insert hv_not_memR
      have hpart : ∑ u ∈ W, f u + (f v + ∑ u ∈ D.inN {v}, f u) = 1 := by
        have h1 : ∑ u ∈ D.closedIn {v}, f u = f v + ∑ u ∈ D.inN {v}, f u := by
          rw [D.sum_closedIn_of_isIndep (D.isIndep_singleton v), Finset.sum_singleton]
        have h2 : ∑ u ∈ D.closedIn {v}, f u + ∑ u ∈ W, f u = ∑ u : V, f u := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        linarith
      have hin_nn : 0 ≤ ∑ u ∈ D.inN {v}, f u := Finset.sum_nonneg fun u _ => hf_nn u
      have hQ_lt := hf_lt Q hQ_qk
      rw [Coverage.Digraph.halfWeight, hsum_Q] at hQ_lt
      linarith
    -- Since `v ∈ D.inN R` and `R ⊆ W = univ \ B({v})`, `v` has an asymmetric out-arc into `R`!
    rcases (D.mem_inN).mp hv_inR with ⟨r, hrR, hvr⟩
    have hnr : ¬ D.adj r v := fun hrv =>
      (Finset.mem_sdiff.mp (hR_qk.1 hrR)).2 ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, hrv⟩))
    -- Moreover, `R` ITSELF is already a global QK of `D`!
    have hR_global : D.IsQuasiKernel R := by
      refine ⟨hR_qk.2.1, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
      by_cases huB : u ∈ D.closedIn {v}
      · rcases (D.mem_closedIn).mp huB with huv | ⟨w, hw, huw⟩
        · rw [Finset.mem_singleton.mp huv]
          exact D.subset_closedIn _ (D.inN_subset_closedIn R hv_inR)
        · rw [Finset.mem_singleton.mp hw] at huw
          exact (D.mem_closedIn).mpr (Or.inr ⟨v, D.inN_subset_closedIn R hv_inR, huw⟩)
      · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
        have hu2 := hR_qk.2.2 huW
        rw [Coverage.Digraph.mem_closedInOn] at hu2
        rcases hu2.1 with h1 | ⟨y, hy, huy⟩
        · rw [Coverage.Digraph.mem_closedInOn] at h1
          exact D.subset_closedIn _ ((D.mem_closedIn).mpr h1.1)
        · rw [Coverage.Digraph.mem_closedInOn] at hy
          exact (D.mem_closedIn).mpr (Or.inr ⟨y, (D.mem_closedIn).mpr hy.1, huy⟩)
    have hv_not_inW : v ∉ D.inN R ∩ W := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))
    have hsub_inR : insert v (D.inN R ∩ W) ⊆ D.inN R :=
      Finset.insert_subset_iff.mpr ⟨hv_inR, Finset.inter_subset_left⟩
    have hsum_inR : f v + ∑ u ∈ D.inN R ∩ W, f u ≤ ∑ u ∈ D.inN R, f u := by
      rw [← Finset.sum_insert hv_not_inW]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_inR fun u _ _ => hf_nn u
    have hpart : ∑ u ∈ W, f u + (f v + ∑ u ∈ D.inN {v}, f u) = 1 := by
      have h1 : ∑ u ∈ D.closedIn {v}, f u = f v + ∑ u ∈ D.inN {v}, f u := by
        rw [D.sum_closedIn_of_isIndep (D.isIndep_singleton v), Finset.sum_singleton]
      have h2 : ∑ u ∈ D.closedIn {v}, f u + ∑ u ∈ W, f u = ∑ u : V, f u := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      linarith
    have hR_lt := hf_lt R hR_global
    rw [Coverage.Digraph.halfWeight] at hR_lt
    exact ⟨⟨r, hvr, hnr⟩, by linarith⟩
  have hAsymSF : (asymCov D).SinkFree := fun v => (hExpand v).1
  have hCW : ∀ v : V, f v < ((adjMatrix D)ᵀ *ᵥ f) v := fun v => by
    have hsum_eq : ((adjMatrix D)ᵀ *ᵥ f) v = ∑ u ∈ D.inN {v}, f u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjMatrix]
      have hin : D.inN {v} = Finset.univ.filter (fun u => D.adj u v) := by
        ext u; simp [Coverage.Digraph.mem_inN]
      rw [hin, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hsum_eq]; exact (hExpand v).2
  have hPerron : 1 < perronRoot (adjMatrix D) := by
    have hIrr : IsIrreducible (adjMatrix D) :=
      (isStronglyConnected_iff_isIrreducible_adjMatrix D hCard2).mp hStrong
    have hf_pos : ∃ v : V, 0 < f v := by
      by_contra hno; push Not at hno
      have h0 : ∑ v : V, f v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hno v) (hf_nn v)
      linarith
    exact one_lt_perronRoot_of_strict_transpose_growth hIrr hf_nn hf_pos hCW
  have hV1_acyc : (covToHR D).IsAcyclic (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) := by
    let V1 : Finset V := Finset.univ.filter fun v : V => (D.inN {v}).card = 1
    have hstep_dec : ∀ {a b : V}, (covToHR D).stepIn V1 a b → f b < f a := by
      rintro a b ⟨_, hb1, hab⟩
      have hcard1 : (D.inN {b}).card = 1 := (Finset.mem_filter.mp hb1).2
      have ha_in : a ∈ D.inN {b} := (D.mem_inN).mpr ⟨b, Finset.mem_singleton_self b, hab⟩
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have hau : a = u := Finset.mem_singleton.mp (hu_eq ▸ ha_in)
      have hlt := (hExpand b).2
      rw [hu_eq, Finset.sum_singleton, ← hau] at hlt
      exact hlt
    have htrans_dec : ∀ {a b : V}, Relation.TransGen ((covToHR D).stepIn V1) a b → f b < f a := by
      intro a b h
      induction h with
      | single hab => exact hstep_dec hab
      | tail _ hbc ih => exact (hstep_dec hbc).trans ih
    intro v hv
    exact lt_irrefl (f v) (htrans_dec hv)
  exact ⟨hStrong, hPrime, hKerFree, hCard2, hAsymSF, hPerron, hV1_acyc, f, hf_nn, hf_sum, hf_lt, hCW⟩

/-- Every oriented, strongly connected, module-prime, kernel-free digraph of order `4`
is a tournament. -/
private lemma oriented_strong_prime_kernelFree_four_isTournament {W : Type*} [Fintype W] [DecidableEq W]
    (D : Coverage.Digraph W) (hcard : Fintype.card W = 4)
    (hOri : IsOriented D) (hStrong : D.IsStronglyConnected) (hPrime : D.IsPrime)
    (hnoK : ∀ K : Finset W, ¬ D.IsKernel K) : D.IsTournament := by
  have hsf : D.SinkFree := fun v => by
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) v
    cases hStrong v w using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim (hvw rfl)
    | head hadj _ => exact ⟨_, hadj⟩
  have hsrcFree : ∀ v : W, ∃ u : W, D.adj u v := fun v => by
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) v
    cases hStrong w v with
    | refl => exact False.elim (hvw rfl)
    | tail _ hadj => exact ⟨_, hadj⟩
  -- Prove every distinct pair `a ≠ b` is adjacent!
  intro a b hab
  by_contra hnone
  have hnab : ¬ D.adj a b := fun h => hnone (Or.inl ⟨h, fun h2 => hOri a b h h2⟩)
  have hnba : ¬ D.adj b a := fun h => hnone (Or.inr ⟨h, fun h2 => hOri b a h h2⟩)
  let R : Finset W := Finset.univ \ {a, b}
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_pair hab]
  obtain ⟨c₀, d₀, hcd₀, hR_eq⟩ := Finset.card_eq_two.mp hR_card
  have hmem_all : ∀ x : W, x = a ∨ x = b ∨ x = c₀ ∨ x = d₀ := fun x => by
    by_cases hxa : x = a; · exact Or.inl hxa
    by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
    have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxa, hxb]⟩
    rw [hR_eq] at hxR
    rcases Finset.mem_insert.mp hxR with rfl | h2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h2)))
  have hnot_ab : ∀ z : W, z ∈ R → z ≠ a ∧ z ≠ b := fun z hz => by
    have := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hc₀_ne : c₀ ≠ a ∧ c₀ ≠ b := hnot_ab c₀ (hR_eq ▸ Finset.mem_insert_self c₀ {d₀})
  have hd₀_ne : d₀ ≠ a ∧ d₀ ≠ b := hnot_ab d₀ (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₀))
  -- `c₀` and `d₀` must be adjacent; otherwise `{a, b}` not a kernel gives a sink!
  have hcd_adj : D.adj c₀ d₀ ∨ D.adj d₀ c₀ := by
    by_contra hncd; push Not at hncd
    have hab_ind : D.IsIndep ({a, b} : Finset W) := by
      intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact D.loopless _ hadj
      · rw [Finset.mem_singleton.mp hy1] at hadj; exact hnab hadj
      · rw [Finset.mem_singleton.mp hx1] at hadj; exact hnba hadj
      · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1] at hadj; exact D.loopless _ hadj
    have hnotK := hnoK {a, b}
    have hex_miss : ∃ x : W, x ∉ D.closedIn ({a, b} : Finset W) := by
      by_contra hall; push Not at hall
      exact hnotK ⟨hab_ind, Finset.eq_univ_iff_forall.mpr hall⟩
    obtain ⟨x, hx⟩ := hex_miss
    have hxa : x ≠ a := fun h => hx (D.subset_closedIn _ (by simp [h]))
    have hxb : x ≠ b := fun h => hx (D.subset_closedIn _ (by simp [h]))
    have hnxa : ¬ D.adj x a := fun h => hx ((D.mem_closedIn).mpr (Or.inr ⟨a, by simp, h⟩))
    have hnxb : ¬ D.adj x b := fun h => hx ((D.mem_closedIn).mpr (Or.inr ⟨b, by simp, h⟩))
    obtain ⟨y, hxy⟩ := hsf x
    rcases hmem_all x with rfl | rfl | rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
    · rcases hmem_all y with rfl | rfl | rfl | rfl
      · exact hnxa hxy
      · exact hnxb hxy
      · exact D.loopless _ hxy
      · exact hncd.1 hxy
    · rcases hmem_all y with rfl | rfl | rfl | rfl
      · exact hnxa hxy
      · exact hnxb hxy
      · exact hncd.2 hxy
      · exact D.loopless _ hxy
  -- WLOG orient `c → d`!
  have horient_elim : ∀ (c d : W), c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      (∀ x : W, x = a ∨ x = b ∨ x = c ∨ x = d) → D.adj c d → False := by
    intro c d hcd hca hcb hda hdb hall hcd_a
    have hndc : ¬ D.adj d c := fun h => hOri c d hcd_a h
    have hab_ind : D.IsIndep ({a, b} : Finset W) := by
      intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact D.loopless _ hadj
      · rw [Finset.mem_singleton.mp hy1] at hadj; exact hnab hadj
      · rw [Finset.mem_singleton.mp hx1] at hadj; exact hnba hadj
      · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1] at hadj; exact D.loopless _ hadj
    have hex_miss : ∃ x : W, x ∉ D.closedIn ({a, b} : Finset W) := by
      by_contra h1; push Not at h1
      exact hnoK {a, b} ⟨hab_ind, Finset.eq_univ_iff_forall.mpr h1⟩
    obtain ⟨x, hx⟩ := hex_miss
    have hxa : x ≠ a := fun h => hx (D.subset_closedIn _ (by simp [h]))
    have hxb : x ≠ b := fun h => hx (D.subset_closedIn _ (by simp [h]))
    have hnxa : ¬ D.adj x a := fun h => hx ((D.mem_closedIn).mpr (Or.inr ⟨a, by simp, h⟩))
    have hnxb : ¬ D.adj x b := fun h => hx ((D.mem_closedIn).mpr (Or.inr ⟨b, by simp, h⟩))
    have hxc : x = c := by
      rcases hall x with rfl | rfl | rfl | rfl
      · exact False.elim (hxa rfl)
      · exact False.elim (hxb rfl)
      · rfl
      · obtain ⟨y, hdy⟩ := hsf x
        rcases hall y with rfl | rfl | rfl | rfl
        · exact False.elim (hnxa hdy)
        · exact False.elim (hnxb hdy)
        · exact False.elim (hndc hdy)
        · exact False.elim (D.loopless _ hdy)
    subst x
    -- Now `¬ c → a` and `¬ c → b`! Since `c` has an in-neighbor, `a → c ∨ b → c`.
    have hinc : D.adj a c ∨ D.adj b c := by
      obtain ⟨u, huc⟩ := hsrcFree c
      rcases hall u with rfl | rfl | rfl | rfl
      · exact Or.inl huc
      · exact Or.inr huc
      · exact False.elim (D.loopless _ huc)
      · exact False.elim (hndc huc)
    have hsub_single : ∀ (u v : W), u ≠ v → (∀ z : W, z = u ∨ z = v ∨ z = c ∨ z = d) →
        ¬ D.adj u v → ¬ D.adj v u → ¬ D.adj c u → ¬ D.adj c v →
        D.adj u c → ¬ D.adj v c → False := by
      intro u v huv hall' hnuv hnvu hncu hncv huc hnvc
      have hvc_ind : D.IsIndep ({v, c} : Finset W) := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact D.loopless _ hadj
        · rw [Finset.mem_singleton.mp hy1] at hadj; exact hnvc hadj
        · rw [Finset.mem_singleton.mp hx1] at hadj; exact hncv hadj
        · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1] at hadj; exact D.loopless _ hadj
      have hdv : D.adj d v := by
        obtain ⟨w, hwv⟩ := hsrcFree v
        rcases hall' w with rfl | rfl | rfl | rfl
        · exact False.elim (hnuv hwv)
        · exact False.elim (D.loopless _ hwv)
        · exact False.elim (hncv hwv)
        · exact hwv
      apply hnoK {v, c}
      refine ⟨hvc_ind, Finset.eq_univ_iff_forall.mpr fun z => ?_⟩
      rcases hall' z with rfl | rfl | rfl | rfl
      · exact (D.mem_closedIn).mpr (Or.inr ⟨c, by simp, huc⟩)
      · exact D.subset_closedIn _ (by simp)
      · exact D.subset_closedIn _ (by simp)
      · exact (D.mem_closedIn).mpr (Or.inr ⟨v, by simp, hdv⟩)
    by_cases hac : D.adj a c
    · by_cases hbc : D.adj b c
      · -- Subcase A: `a → c` and `b → c`. Both `a` and `b` need in-neighbors, forcing `d → a` and `d → b`,
        -- which makes `{a, b}` a proper nontrivial module!
        have hda_a : D.adj d a := by
          obtain ⟨u, hua⟩ := hsrcFree a
          rcases hall u with rfl | rfl | rfl | rfl
          · exact False.elim (D.loopless _ hua)
          · exact False.elim (hnba hua)
          · exact False.elim (hnxa hua)
          · exact hua
        have hdb_a : D.adj d b := by
          obtain ⟨u, hub⟩ := hsrcFree b
          rcases hall u with rfl | rfl | rfl | rfl
          · exact False.elim (hnab hub)
          · exact False.elim (D.loopless _ hub)
          · exact False.elim (hnxb hub)
          · exact hub
        have hnad : ¬ D.adj a d := fun h => hOri d a hda_a h
        have hnbd : ¬ D.adj b d := fun h => hOri d b hdb_a h
        apply hPrime {a, b}
        refine ⟨fun u hu v hv w hw => ?_, by rw [Finset.card_pair hab],
          by rw [Finset.card_pair hab, hcard]; omega⟩
        have hwcd : w = c ∨ w = d := by
          rcases hall w with rfl | rfl | rfl | rfl
          · exact False.elim (hw (by simp))
          · exact False.elim (hw (by simp))
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact ⟨Iff.rfl, Iff.rfl⟩
        · rw [Finset.mem_singleton.mp hv1]
          rcases hwcd with rfl | rfl
          · exact ⟨by simp [hac, hbc], by simp [hnxa, hnxb]⟩
          · exact ⟨by simp [hnad, hnbd], by simp [hda_a, hdb_a]⟩
        · rw [Finset.mem_singleton.mp hu1]
          rcases hwcd with rfl | rfl
          · exact ⟨by simp [hac, hbc], by simp [hnxa, hnxb]⟩
          · exact ⟨by simp [hnad, hnbd], by simp [hda_a, hdb_a]⟩
        · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1]; exact ⟨Iff.rfl, Iff.rfl⟩
      · exact hsub_single a b hab hall hnab hnba hnxa hnxb hac hbc
    · have hbc : D.adj b c := hinc.resolve_left hac
      exact hsub_single b a hab.symm
        (fun z => by rcases hall z with rfl | rfl | rfl | rfl <;> tauto)
        hnba hnab hnxb hnxa hbc hac
  rcases hcd_adj with h1 | h2
  · exact horient_elim c₀ d₀ hcd₀ hc₀_ne.1 hc₀_ne.2 hd₀_ne.1 hd₀_ne.2 hmem_all h1
  · exact horient_elim d₀ c₀ hcd₀.symm hd₀_ne.1 hd₀_ne.2 hc₀_ne.1 hc₀_ne.2
      (fun x => by rcases hmem_all x with rfl | rfl | rfl | rfl <;> tauto) h2

/-- **Paper 2 Theorem 2.3(3) / Neon #9 Theorem 1.4(3) — Analytical Oriented Order Floor `|V| ≥ 5`:**
(1) Every oriented, strongly connected, module-prime, kernel-free digraph of order `4` is a
    tournament (hence HAQT, with `HasHalfCovGe (1 / 2)`).
(2) Every oriented digraph of order `≤ 4` satisfies `HasHalfCovGe (1 / 2)` unconditionally.
(3) Every oriented digraph failing `HasHalfCovGe (1 / 2)` has order `≥ 5`! -/
theorem no_oriented_halfCov_counterexample_le_four :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (D : Coverage.Digraph V),
      Fintype.card V = 4 → IsOriented D → D.IsStronglyConnected → D.IsPrime →
      (∀ K : Finset V, ¬ D.IsKernel K) → D.IsTournament) ∧
    (∀ (n : ℕ), n ≤ 4 → ∀ (D : Coverage.Digraph (Fin n)),
      IsOriented D → D.HasHalfCovGe (1 / 2 : ℝ)) := by
  refine ⟨fun V _ _ D => oriented_strong_prime_kernelFree_four_isTournament D, ?_⟩
  -- Part (2): Strong induction on `n ≤ 4` for all oriented digraphs!
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn4 D hOri
    by_cases h0 : n = 0
    · subst h0
      intro f _
      exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => Fin.elim0 v⟩,
        by simp [Coverage.Digraph.halfWeight, Coverage.Digraph.inN]⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    by_cases hKer : ∃ K : Finset (Fin n), D.IsKernel K
    · obtain ⟨K, hK⟩ := hKer
      exact fun f hf => ⟨K, D.isQuasiKernel_of_isKernel hK, halfWeight_ge_half_of_isKernel D hK hf⟩
    push Not at hKer
    by_cases hStrong : D.IsStronglyConnected
    · by_cases hPrime : D.IsPrime
      · -- Strong, prime, kernel-free oriented digraph of order `n ∈ {1, 2, 3, 4}`!
        have hTour : D.IsTournament := by
          by_cases hn1 : n = 1
          · subst hn1; intro u v huv; exact False.elim (huv (Subsingleton.elim u v))
          by_cases hn2 : n = 2
          · subst hn2
            have h01 : D.adj 0 1 ∨ D.adj 1 0 := by
              by_contra hno; push Not at hno
              exact hKer Finset.univ ⟨fun u _ v _ hadj => by
                fin_cases u <;> fin_cases v <;> simp_all [D.loopless], by ext u; simp [Coverage.Digraph.mem_closedIn]⟩
            rcases h01 with h1 | h2
            · exact False.elim (hKer {1} ⟨D.isIndep_singleton 1, Finset.eq_univ_iff_forall.mpr fun u => by
                fin_cases u
                · exact (D.mem_closedIn).mpr (Or.inr ⟨1, Finset.mem_singleton_self 1, h1⟩)
                · exact D.subset_closedIn _ (Finset.mem_singleton_self 1)⟩)
            · exact False.elim (hKer {0} ⟨D.isIndep_singleton 0, Finset.eq_univ_iff_forall.mpr fun u => by
                fin_cases u
                · exact D.subset_closedIn _ (Finset.mem_singleton_self 0)
                · exact (D.mem_closedIn).mpr (Or.inr ⟨0, Finset.mem_singleton_self 0, h2⟩)⟩)
          by_cases hn3 : n = 3
          · subst hn3
            intro a b hab
            by_contra hnone
            have hnab : ¬ D.adj a b := fun h => hnone (Or.inl ⟨h, fun h2 => hOri a b h h2⟩)
            have hnba : ¬ D.adj b a := fun h => hnone (Or.inr ⟨h, fun h2 => hOri b a h h2⟩)
            have hc_card : (Finset.univ \ ({a, b} : Finset (Fin 3))).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_pair hab]
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc_card
            have hsf3 : ∃ y : Fin 3, D.adj c y := by
              obtain ⟨w, hcw⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) c
              cases hStrong c w using Relation.ReflTransGen.head_induction_on with
              | refl => exact False.elim (hcw rfl)
              | head hadj _ => exact ⟨_, hadj⟩
            obtain ⟨y, hcy⟩ := hsf3
            have hy_ab : y = a ∨ y = b := by
              by_contra hnot; push Not at hnot
              have hyR : y ∈ Finset.univ \ ({a, b} : Finset (Fin 3)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hnot.1, hnot.2]⟩
              rw [hc_eq, Finset.mem_singleton] at hyR
              exact D.loopless c (hyR ▸ hcy)
            apply hKer {a, b}
            refine ⟨fun x hx z hz hadj => ?_, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
            · rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact D.loopless _ hadj
              · rw [Finset.mem_singleton.mp hz1] at hadj; exact hnab hadj
              · rw [Finset.mem_singleton.mp hx1] at hadj; exact hnba hadj
              · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hz1] at hadj; exact D.loopless _ hadj
            · by_cases hua : u = a; · exact D.subset_closedIn _ (by simp [hua])
              by_cases hub : u = b; · exact D.subset_closedIn _ (by simp [hub])
              have huR : u ∈ Finset.univ \ ({a, b} : Finset (Fin 3)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hua, hub]⟩
              rw [hc_eq, Finset.mem_singleton] at huR; subst huR
              rcases hy_ab with hya | hyb
              · exact (D.mem_closedIn).mpr (Or.inr ⟨a, by simp, hya ▸ hcy⟩)
              · exact (D.mem_closedIn).mpr (Or.inr ⟨b, by simp, hyb ▸ hcy⟩)
          · have hn_eq4 : n = 4 := by omega
            exact oriented_strong_prime_kernelFree_four_isTournament D
              (by rw [Fintype.card_fin, hn_eq4]) hOri hStrong hPrime hKer
        exact D.haqt_greedy_king_halfCov hTour.isSemicomplete.isQuasiTransitive.isHAQT
      · -- Not prime: lexicographic quotient & fiber are both oriented of order `< n`!
        rw [Coverage.Digraph.IsPrime] at hPrime; push Not at hPrime
        obtain ⟨M, hMod, hM2, hMlt⟩ := hPrime
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        let ι := Option {w : Fin n // w ∉ M}
        let α : ι → Type := fun i => match i with | none => {u : Fin n // u ∈ M} | some _ => PUnit
        let : ∀ i : ι, Fintype (α i) := fun i => match i with
          | none => inferInstanceAs (Fintype {u : Fin n // u ∈ M})
          | some _ => inferInstanceAs (Fintype PUnit)
        let : ∀ i : ι, DecidableEq (α i) := fun i => match i with
          | none => inferInstanceAs (DecidableEq {u : Fin n // u ∈ M})
          | some _ => inferInstanceAs (DecidableEq PUnit)
        have : ∀ i : ι, Nonempty (α i) := fun i => by
          cases i with | none => exact ⟨⟨u₀, hu₀⟩⟩ | some _ => exact ⟨PUnit.unit⟩
        let B : Coverage.Digraph ι :=
          { adj := fun i j => match i, j with
              | none, none => False
              | none, some w => D.adj u₀ w.1
              | some w, none => D.adj w.1 u₀
              | some w₁, some w₂ => D.adj w₁.1 w₂.1
            loopless := fun i => by cases i with | none => exact id | some w => exact D.loopless w.1 }
        let H : ∀ i : ι, Coverage.Digraph (α i) := fun i => match i with
          | none => D.induce M
          | some _ => Coverage.Digraph.empty PUnit
        let e : (Σ i : ι, α i) ≃ Fin n :=
          { toFun := fun x => match x with | ⟨none, u⟩ => u.1 | ⟨some w, _⟩ => w.1
            invFun := fun v => if hv : v ∈ M then ⟨none, ⟨v, hv⟩⟩ else ⟨some ⟨v, hv⟩, PUnit.unit⟩
            left_inv := fun ⟨i, a⟩ => by
              cases i with | none => simp [a.2] | some w => cases a; simp [w.2]
            right_inv := fun v => by by_cases hv : v ∈ M <;> simp [hv] }
        have hcomap : B.lex H = D.comap e := by
          apply Coverage.Digraph.ext; rintro ⟨i, a⟩ ⟨j, b⟩
          cases i with
          | none => cases j with
            | none => simp [Coverage.Digraph.lex, Coverage.Digraph.comap, B, H, Coverage.Digraph.induce, e]
            | some w =>
              dsimp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, e]
              exact ⟨fun h => h.elim (fun h1 => (hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.mp h1) (fun ⟨heq, _⟩ => by cases heq),
                fun h => Or.inl ((hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.mpr h)⟩
          | some w₁ => cases j with
            | none =>
              dsimp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, e]
              exact ⟨fun h => h.elim (fun h1 => (hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.mp h1) (fun ⟨heq, _⟩ => by cases heq),
                fun h => Or.inl ((hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.mpr h)⟩
            | some w₂ =>
              cases a; cases b
              simp only [Coverage.Digraph.lex, Coverage.Digraph.comap, B, H, Coverage.Digraph.empty, e]
              exact ⟨fun h => h.elim id (fun ⟨_, h⟩ => h.elim), Or.inl⟩
        have hB_ori : IsOriented B := by
          rintro (w₁ | w₁) (w₂ | w₂) h1 h2
          · exact h1
          · exact hOri u₀ w₂.1 h1 h2
          · exact hOri w₁.1 u₀ h1 h2
          · exact hOri w₁.1 w₂.1 h1 h2
        have hι_lt : Fintype.card ι < n := by
          have hnotM : Fintype.card {w : Fin n // w ∉ M} = n - M.card := by
            rw [Fintype.card_subtype, show Finset.univ.filter (fun w : Fin n => w ∉ M) = Finset.univ \ M by
              ext w; simp, Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
          rw [show Fintype.card ι = Fintype.card {w : Fin n // w ∉ M} + 1 from Fintype.card_option, hnotM]
          rw [Fintype.card_fin] at hMlt; omega
        have hB_half : B.HasHalfCovGe (1 / 2 : ℝ) := by
          let eB : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
          exact (B.comap_hasHalfCovGe eB).mp
            (ih (Fintype.card ι) hι_lt (by omega) (B.comap eB) (fun x y h1 h2 => hB_ori _ _ h1 h2))
        have hH_half : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ) := fun i => by
          cases i with
          | none =>
            have hMlt' : M.card < n := by simpa using hMlt
            let eM : Fin M.card ≃ {u : Fin n // u ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
            exact ((D.induce M).comap_hasHalfCovGe eM).mp
              (ih M.card hMlt' (by omega) ((D.induce M).comap eM) (fun x y h1 h2 => hOri _ _ h1 h2))
          | some w =>
            intro f hf
            refine ⟨Finset.univ, ⟨fun _ _ _ _ h => h.elim, ?_⟩, ?_⟩
            · ext x; simp [Coverage.Digraph.mem_closedIn, H, Coverage.Digraph.empty]
            · have hin0 : (H (some w)).inN Finset.univ = ∅ := by
                ext v; simp [Coverage.Digraph.mem_inN, H, Coverage.Digraph.empty]
              rw [Coverage.Digraph.halfWeight, hin0, Finset.sum_empty, zero_add]
        have hlex := Coverage.Digraph.lex_hasHalfCovGe_half B H hB_half hH_half
        rw [hcomap] at hlex
        exact (D.comap_hasHalfCovGe e).mp hlex
    · -- Not strongly connected: out-closed condensation on oriented subdigraphs `< n`!
      obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hStrong
      have hClt' : C.card < n := by simpa using hClt
      have hC_half : (D.induce C).HasHalfCovGe (1 / 2 : ℝ) := by
        let eC : Fin C.card ≃ {v : Fin n // v ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
        exact ((D.induce C).comap_hasHalfCovGe eC).mp
          (ih C.card hClt' (by omega) ((D.induce C).comap eC) (fun x y h1 h2 => hOri _ _ h1 h2))
      have hR_half : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C → (D.induce X).HasHalfCovGe (1 / 2 : ℝ) := by
        intro X hX
        have hXlt : X.card < n := by
          have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin] at hle
          have := hCne.card_pos; omega
        let eX : Fin X.card ≃ {v : Fin n // v ∈ X} := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
        exact ((D.induce X).comap_hasHalfCovGe eX).mp
          (ih X.card hXlt (by omega) ((D.induce X).comap eX) (fun x y h1 h2 => hOri _ _ h1 h2))
      exact D.outClosed_condensation_halfCov hCout (by norm_num) hC_half hR_half

end StrictPositivityAndRigidity

/-! ============================================================================
## BLOCK 3: All 5 Instant `NL ⇒ ES-QK` Closures + Spectral Regular `ES-QK`
(Digons Allowed, Unbounded Degrees!)
============================================================================ -/

section InstantNLToESQKAndSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master `NL ⇒ ES-QK` Unified Transfer Lemma:**
On any finite nonempty sink-free digraph `D : HoleRotation.Digraph V` (digons allowed, unbounded
degrees), a fractional acyclic cover `D.asym.HasFracAcyclicCover θ` simultaneously yields:
1. `(hrToCov D).HasCovGe (1 / θ)`,
2. `1 / θ ≤ (hrToCov D).gammaCov`,
3. `1 / θ ≤ DPCG.gammaCov (hrToDPCG D) 2`,
4. `DPCG.vQK (hrToDPCG D) 2 ≤ max (1 / 2) (1 - 1 / θ)`,
5. `((hrToCov D).q2 : ℝ) ≤ max (1 / 2) (1 - 1 / θ) * (Fintype.card V : ℝ)`. -/
theorem hasFracAcyclicCover_es_qk_master [Nonempty V] (D : HoleRotation.Digraph V)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree) {θ : ℝ} (hcov : D.asym.HasFracAcyclicCover θ) :
    (hrToCov D).HasCovGe (1 / θ) ∧
    1 / θ ≤ (hrToCov D).gammaCov ∧
    1 / θ ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 1 / θ) ∧
    ((hrToCov D).q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 1 / θ) * (Fintype.card V : ℝ) := by
  have hθ_pos : 0 < θ := hcov.1
  -- (1) Weighted coverage `HasCovGe (1 / θ)`:
  have hHasCov : (hrToCov D).HasCovGe (1 / θ) := by
    intro f hf
    obtain ⟨Q, hQ, hle⟩ := D.nl_to_es_qk_coverage_bridge hcov f hf
    refine ⟨Q, (hrToCov_isQuasiKernel_iff D Q).mpr hQ, ?_⟩
    rw [hrToCov_closedIn_eq D Q, one_div_mul_eq_div, div_le_iff₀ hθ_pos]
    linarith
  -- (2) `1 / θ ≤ (hrToCov D).gammaCov`:
  have hGamCov : 1 / θ ≤ (hrToCov D).gammaCov :=
    ((hrToCov D).hasCovGe_iff_le_gammaCov (1 / θ)).mp hHasCov
  -- (3) `1 / θ ≤ DPCG.gammaCov (hrToDPCG D) 2`:
  have hGamDPCG : 1 / θ ≤ DPCG.gammaCov (hrToDPCG D) 2 :=
    (hasCovGe_iff_le_dpcg_gammaCov (hrToDPCG D) (1 / θ)).mp hHasCov
  -- (4) `DPCG.vQK (hrToDPCG D) 2 ≤ max (1 / 2) (1 - 1 / θ)`:
  obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
  have hbij_sum : ∀ g : Finset V → ℝ,
      ∑ Q : DPCG.QKSet (hrToDPCG D) 2, g Q.1 = ∑ Q ∈ D.qkFinset 2, g Q := by
    intro g
    have himg : (Finset.univ : Finset (DPCG.QKSet (hrToDPCG D) 2)).image Subtype.val =
        D.qkFinset 2 := by
      ext Q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, HoleRotation.Digraph.mem_qkFinset]
      exact ⟨fun ⟨Q', hQ'⟩ => hQ' ▸ (dpcgToHR_isQuasiKernel_iff (hrToDPCG D) 2 Q'.1).mpr Q'.2,
        fun hQ => ⟨⟨Q, (dpcgToHR_isQuasiKernel_iff (hrToDPCG D) 2 Q).mp hQ⟩, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  have hVQK : DPCG.vQK (hrToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 1 / θ) := by
    let y : DPCG.Simplex (DPCG.QKSet (hrToDPCG D) 2) :=
      { toFun := fun Q => μ Q.1
        nonneg := fun Q => hprob.1 Q.1 ((HoleRotation.Digraph.mem_qkFinset).mpr
          ((dpcgToHR_isQuasiKernel_iff (hrToDPCG D) 2 Q.1).mpr Q.2))
        sum_eq_one := by rw [hbij_sum μ]; exact hprob.2.2 }
    refine (DPCG.vDual_le_colMax (DPCG.qkMemMatrix (hrToDPCG D) 2) y).trans ?_
    rw [DPCG.colMax_le_iff]
    intro v
    have hcol : DPCG.matTVec (DPCG.qkMemMatrix (hrToDPCG D) 2) y v =
        ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) := by
      unfold DPCG.matTVec DPCG.qkMemMatrix
      rw [← hbij_sum (fun Q => if v ∈ Q then μ Q else 0)]
      refine Finset.sum_congr rfl fun Q _ => ?_
      change (if v ∈ Q.1 then (1 : ℝ) else 0) * μ Q.1 = if v ∈ Q.1 then μ Q.1 else 0
      split_ifs <;> ring
    rw [hcol]
    convert hload v
  -- (5) `q₂(D) ≤ max (1 / 2) (1 - 1 / θ) * |V|`:
  have hQ2 : ((hrToCov D).q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 1 / θ) * (Fintype.card V : ℝ) := by
    have hexp : ∑ Q ∈ D.qkFinset 2, μ Q * (Q.card : ℝ) ≤
        max (1 / 2 : ℝ) (1 - 1 / θ) * (Fintype.card V : ℝ) := by
      have hswap : ∑ Q ∈ D.qkFinset 2, μ Q * (Q.card : ℝ) =
          ∑ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) := by
        have h1 : ∀ Q ∈ D.qkFinset 2, μ Q * (Q.card : ℝ) = ∑ v : V, if v ∈ Q then μ Q else 0 := by
          intro Q _
          rw [← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ Q) = Q by ext v; simp,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      rw [hswap]
      calc ∑ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0)
          ≤ ∑ _v : V, max (1 / 2 : ℝ) (1 - 1 / θ) :=
            Finset.sum_le_sum fun v _ => by convert hload v
        _ = max (1 / 2 : ℝ) (1 - 1 / θ) * (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hmin_le : ((hrToCov D).q2 : ℝ) ≤ ∑ Q ∈ D.qkFinset 2, μ Q * (Q.card : ℝ) := by
      calc ((hrToCov D).q2 : ℝ)
          = ∑ Q ∈ D.qkFinset 2, μ Q * ((hrToCov D).q2 : ℝ) := by
            rw [← Finset.sum_mul, hprob.2.2, one_mul]
        _ ≤ ∑ Q ∈ D.qkFinset 2, μ Q * (Q.card : ℝ) := by
            refine Finset.sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left ?_ (hprob.1 Q hQ)
            exact_mod_cast (hrToCov D).q2_le_of_isQuasiKernel
              ((hrToCov_isQuasiKernel_iff D Q).mpr ((HoleRotation.Digraph.mem_qkFinset).mp hQ))
    exact hmin_le.trans hexp
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩

/-- **Instant `NL ⇒ ES-QK` Closure #1 (`3`-Colorable Simple Planar, No Bichromatic `C₄`, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part is a
properly `3`-colorable simple planar oriented combinatorial map with no bichromatic directed `C₄`
satisfies exact `ES-QK`:
`2 * q₂(D) ≤ |V|`, `v_QK(D) ≤ 1 / 2`, `HasCovGe (1 / 2)`, `γ_cov(D) ≥ 1 / 2`! -/
theorem threeColorPlanar_noBichromC4_es_qk_exact {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : DATG.Core.PlanarDuality.OrientedCombMap Dart) [Nonempty M.Vertex]
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₁ u₂ →
      (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₂ u₃ →
      (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₃ u₄ →
      (DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄))
    (D : HoleRotation.Digraph M.Vertex)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (hasym : D.asym = DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS) :
    2 * (hrToCov D).q2 ≤ Fintype.card M.Vertex ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 := by
  have hcov : D.asym.HasFracAcyclicCover 2 := by
    rw [hasym]
    exact (DATG.Targets.NL.ThreeColorPlanar.threeColorable_planar_noBichromC4_vecChiF_le_two
      M hconn hP hS col hprop hnoC4).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 2 * (hrToCov D).q2 ≤ Fintype.card M.Vertex := by
    have hr : (2 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hQ2_nat, hVQK, hHasCov, hGamCov, hGamDPCG⟩

/-- **Instant `NL ⇒ ES-QK` Closure #2 (Partial `2`-Tree Asymmetric Core, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part `D.asym` is
a partial `2`-tree satisfies `γ_cov(D) ≥ 2 / 3`, `v_QK(D) ≤ 1 / 2`, and `2 * q₂(D) ≤ |V|`! -/
theorem partialTwoTree_es_qk_two_thirds [Nonempty V] (D : HoleRotation.Digraph V)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (h2 : DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying D.asym) 2) :
    (hrToCov D).HasCovGe (2 / 3 : ℝ) ∧
    (2 / 3 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (2 / 3 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V := by
  have hcov : D.asym.HasFracAcyclicCover (3 / 2 : ℝ) :=
    (DATG.Targets.NL.PartialFourTrees.partialTwoTree_vecChiF_le_three_halves D.asym_isOriented h2).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hinv : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (3 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hinv] at hHasCov hGamCov hGamDPCG
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 2 * (hrToCov D).q2 ≤ Fintype.card V := by
    have hr : (2 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat⟩

/-- **Instant `NL ⇒ ES-QK` Closure #3 (Partial `4`-Tree Asymmetric Core, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part `D.asym` is
a partial `4`-tree satisfies `γ_cov(D) ≥ 3 / 7`, `v_QK(D) ≤ 4 / 7`, and `7 * q₂(D) ≤ 4 * |V|`! -/
theorem partialFourTree_es_qk_four_sevenths [Nonempty V] (D : HoleRotation.Digraph V)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (h4 : DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying D.asym) 4) :
    (hrToCov D).HasCovGe (3 / 7 : ℝ) ∧
    (3 / 7 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (3 / 7 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (4 / 7 : ℝ) ∧
    7 * (hrToCov D).q2 ≤ 4 * Fintype.card V := by
  have hcov : D.asym.HasFracAcyclicCover (7 / 3 : ℝ) :=
    (DATG.Targets.NL.PartialFourTrees.partialFourTree_vecChiF_le_seven_thirds D.asym_isOriented h4).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hinv : (1 : ℝ) / (7 / 3 : ℝ) = 3 / 7 := by norm_num
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (7 / 3 : ℝ)) = 4 / 7 := by norm_num
  rw [hinv] at hHasCov hGamCov hGamDPCG
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 7 * (hrToCov D).q2 ≤ 4 * Fintype.card V := by
    have hr : (7 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (4 : ℝ) * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat⟩

/-- **Instant `NL ⇒ ES-QK` Closure #4 (`3`-Colorable Simple Planar Asymmetric Core, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part is a
properly `3`-colorable simple planar oriented combinatorial map satisfies
`γ_cov(D) ≥ 5 / 12`, `v_QK(D) ≤ 7 / 12`, and `12 * q₂(D) ≤ 7 * |V|`! -/
theorem threeColorPlanar_es_qk_seven_twelfths {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : DATG.Core.PlanarDuality.OrientedCombMap Dart) [Nonempty M.Vertex]
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (D : HoleRotation.Digraph M.Vertex)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (hasym : D.asym = DATG.Targets.NL.ThreeColorPlanar.toDigraph M hS) :
    (hrToCov D).HasCovGe (5 / 12 : ℝ) ∧
    (5 / 12 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (5 / 12 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (7 / 12 : ℝ) ∧
    12 * (hrToCov D).q2 ≤ 7 * Fintype.card M.Vertex := by
  have hcov : D.asym.HasFracAcyclicCover (12 / 5 : ℝ) := by
    rw [hasym]
    exact (DATG.Targets.NL.ThreeColorPlanar.threeColorable_planar_vecChiF_le_twelve_fifths
      M hconn hP hS col hprop).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hinv : (1 : ℝ) / (12 / 5 : ℝ) = 5 / 12 := by norm_num
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (12 / 5 : ℝ)) = 7 / 12 := by norm_num
  rw [hinv] at hHasCov hGamCov hGamDPCG
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 12 * (hrToCov D).q2 ≤ 7 * Fintype.card M.Vertex := by
    have hr : (12 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (7 : ℝ) * (Fintype.card M.Vertex : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat⟩

/-- **Instant `NL ⇒ ES-QK` Closure #5a (`MAD ≤ 5` Crossing-Edge 5-Acyclic Partition, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part `D.asym`
admits a `5`-coloring whose `2`-color unions are acyclic and whose crossing graph has `MAD ≤ 5`
satisfies `γ_cov(D) ≥ 17 / 42`, `v_QK(D) ≤ 25 / 42`, and `42 * q₂(D) ≤ 25 * |V|`! -/
theorem madLeFive_es_qk_coverage [Nonempty V] (D : HoleRotation.Digraph V)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.asym.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)))
    (hmad : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if (D.asym.adj u v ∨ D.asym.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
        5 * (S.card : ℝ)) :
    (hrToCov D).HasCovGe (17 / 42 : ℝ) ∧
    (17 / 42 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (17 / 42 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (25 / 42 : ℝ) ∧
    42 * (hrToCov D).q2 ≤ 25 * Fintype.card V := by
  have hcov : D.asym.HasFracAcyclicCover (42 / 17 : ℝ) :=
    (DATG.Targets.NL.PartialFourTrees.mad_le_five_42_17 D.asym_isOriented c hacyc hmad).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hinv : (1 : ℝ) / (42 / 17 : ℝ) = 17 / 42 := by norm_num
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (42 / 17 : ℝ)) = 25 / 42 := by norm_num
  rw [hinv] at hHasCov hGamCov hGamDPCG
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 42 * (hrToCov D).q2 ≤ 25 * Fintype.card V := by
    have hr : (42 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (25 : ℝ) * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat⟩

/-- **Instant `NL ⇒ ES-QK` Closure #5b (`4`-Color No-Bichromatic-`C₄`, Digons Allowed):**
Every sink-free digraph `D` (digons allowed, unbounded degrees) whose asymmetric part satisfies the
`4`-color no-bichromatic-`C₄` planar cycle-packing criterion satisfies
`γ_cov(D) ≥ 5 / 12`, `v_QK(D) ≤ 7 / 12`, and `12 * q₂(D) ≤ 7 * |V|`! -/
theorem fourCol_noBichromC4_es_qk_coverage [Nonempty V] (D : HoleRotation.Digraph V)
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)]
    (hsf : D.IsSinkFree)
    (c : V → Fin 4)
    (hproper : ∀ u v : V, D.asym.adj u v → c u ≠ c v)
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : V,
      D.asym.adj u₁ u₂ → D.asym.adj u₂ u₃ → D.asym.adj u₃ u₄ → D.asym.adj u₄ u₁ →
      ¬ (c u₁ = c u₃ ∧ c u₂ = c u₄))
    (hplanar : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if D.asym.adj u v ∨ D.asym.adj v u then (1 : ℝ) else 0) ≤
        6 * (S.card : ℝ))
    (hdual : ∀ i j : Fin 4, i < j → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∑ v : V, w v = 1) →
      DATG.Targets.NL.PartialFourTrees.HasCyclePackingDualityOn D.asym
        (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)) w) :
    (hrToCov D).HasCovGe (5 / 12 : ℝ) ∧
    (5 / 12 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (5 / 12 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (7 / 12 : ℝ) ∧
    12 * (hrToCov D).q2 ≤ 7 * Fintype.card V := by
  have hcov : D.asym.HasFracAcyclicCover (12 / 5 : ℝ) :=
    (DATG.Targets.NL.PartialFourTrees.fourCol_noBichromC4_12_5 D.asym_isOriented
      c hproper hnoC4 hplanar hdual).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ := hasFracAcyclicCover_es_qk_master D hsf hcov
  have hinv : (1 : ℝ) / (12 / 5 : ℝ) = 5 / 12 := by norm_num
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (12 / 5 : ℝ)) = 7 / 12 := by norm_num
  rw [hinv] at hHasCov hGamCov hGamDPCG
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 12 * (hrToCov D).q2 ≤ 7 * Fintype.card V := by
    have hr : (12 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (7 : ℝ) * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat⟩

/-- **Spectral Regular `ES-QK` Bound (Digons Allowed, Unbounded Degrees):**
Every nonempty `d`-regular digraph `D` (`d ≥ 1`, digons allowed!) obeys:
1. For EVERY quasi-kernel `Q` of `D`, `|Q| ≤ |V| * σ₂ / (d + σ₂)`;
2. `q₂(D) ≤ |V| * σ₂ / (d + σ₂)`;
3. Whenever `σ₂ < d`, strictly `2 * q₂(D) < |V|` (and in fact `2 * |Q| < |V|` for every QK `Q`)! -/
theorem spectral_regular_es_qk_bound [Nonempty V] (D : Coverage.Digraph V)
    {d : ℕ} (hd : 1 ≤ d)
    (hout : ∀ v : V, (D.outN {v}).card = d)
    (hin : ∀ v : V, (D.inN {v}).card = d) :
    let σ₂ := secondSingularVal (adjMatrix D) (d : ℝ)
    (∀ Q : Finset V, D.IsQuasiKernel Q →
      (Q.card : ℝ) ≤ (Fintype.card V : ℝ) * σ₂ / ((d : ℝ) + σ₂)) ∧
    ((D.q2 : ℝ) ≤ (Fintype.card V : ℝ) * σ₂ / ((d : ℝ) + σ₂)) ∧
    (σ₂ < (d : ℝ) → 2 * D.q2 < Fintype.card V ∧ ∀ Q : Finset V, D.IsQuasiKernel Q → 2 * Q.card < Fintype.card V) := by
  intro σ₂
  have hd_pos : 0 < d := by omega
  have hQ_all : ∀ Q : Finset V, D.IsQuasiKernel Q →
      (Q.card : ℝ) ≤ (Fintype.card V : ℝ) * σ₂ / ((d : ℝ) + σ₂) := fun Q hQ =>
    directed_spectral_indep_bound D hd_pos hout hin hQ.1
  obtain ⟨Q₀, hQ₀, hQ₀c⟩ := D.exists_isQuasiKernel_card_eq_q2
  have hq2_le : (D.q2 : ℝ) ≤ (Fintype.card V : ℝ) * σ₂ / ((d : ℝ) + σ₂) := by
    rw [← hQ₀c]; exact hQ_all Q₀ hQ₀
  refine ⟨hQ_all, hq2_le, fun hlt => ?_⟩
  have hden_pos : (0 : ℝ) < (d : ℝ) + σ₂ := by
    have := secondSingularVal_nonneg (adjMatrix D) (d : ℝ)
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfrac_lt : (Fintype.card V : ℝ) * σ₂ / ((d : ℝ) + σ₂) < (Fintype.card V : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h2Q : ∀ Q : Finset V, D.IsQuasiKernel Q → 2 * Q.card < Fintype.card V := fun Q hQ => by
    have h1 := (hQ_all Q hQ).trans_lt hfrac_lt
    have hr : (2 : ℝ) * (Q.card : ℝ) < (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hQ₀c ▸ h2Q Q₀ hQ₀, h2Q⟩

end InstantNLToESQKAndSpectral

/-! ==========================================================================
## Block 4: Helium B5 Corollary 2.1 — Complete Structural Floors for
`Δ⁻ ≤ 6, Δ⁻_asym ≤ 5` Counterexamples (`δ ≥ 5`, `|Z| ≥ 36`, `y ≥ 41`,
`L ≥ 42`, `¬ NoAsymC3Five`, & `t_miss ≥ δ + u + 1 ≥ 7`)
========================================================================== -/

section HeliumB5Corollary21

variable {V : Type*} [Fintype V]

private lemma perm_exists_period_b4 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact heq

private lemma perm_iter_symm_b4 {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period_b4 σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) * 1 := (mul_one _).symm
      _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by
    apply σ.injective.iterate m
    rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

private lemma transGen_of_trans_reflTrans_b4 {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

omit [Fintype V] in
private lemma isAcyclic_union_of_no_back_arcs_b4 (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := by
      intro t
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
          · have hlt' := Nat.mod_lt (i₀ + t) hk
            have hlast' : (i₀ + t) % k + 1 = k := by omega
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

omit [Fintype V] in
private lemma heavy_two_color_target_b4 (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
    (Hv V₂ W V₄ : Finset V)
    (hV₂_sub : V₂ ⊆ Hv) (hW_sub : W ⊆ Hv) (hV₄_sub : V₄ ⊆ Hv)
    (hdisj_V₂W : Disjoint V₂ W) (hdisj_V₂V₄ : Disjoint V₂ V₄) (hdisj_WV₄ : Disjoint W V₄)
    (hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2)
    (hW_in : ∀ v ∈ W, H.inDegOn Hv v ≤ 1)
    (hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0)
    (hW_acyc : H.IsAcyclic W) :
    ∃ R B : Finset V,
      R ⊆ V₂ ∧ B ⊆ V₂ ∧
      H.IsAcyclic B ∧
      H.IsAcyclic (R ∪ W ∪ V₄) ∧
      (∀ S : Finset V, S ⊆ V₂ ∪ W ∪ V₄ → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card) ∧
      4 * (V₂ \ (R ∪ B)).card ≤ W.card := by
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hH'_sub_Hv : H' ⊆ Hv := Finset.union_subset (Finset.union_subset hV₂_sub hW_sub) hV₄_sub
  have hW_unique_in : ∀ w' ∈ W, ∀ u₁ ∈ H', ∀ u₂ ∈ H', H.adj u₁ w' → H.adj u₂ w' → u₁ = u₂ := by
    intro w' hw u₁ hu₁ u₂ hu₂ h1 h2
    by_contra hne
    have hcard : 2 ≤ H.inDegOn Hv w' := by
      have hsub : ({u₁, u₂} : Finset V) ⊆ H.inNbrsOn Hv w' := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₁, h1⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₂, h2⟩
      calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv w' := Finset.card_le_card hsub
    have := hW_in w' hw; omega
  let WReachFrom (u x : V) : Prop :=
    u ∈ V₂ ∧ x ∈ W ∧ ∃ x₀ ∈ W, H.adj u x₀ ∧ Relation.ReflTransGen (H.stepIn W) x₀ x
  have hWReach_uniq : ∀ {x u₁ u₂ : V}, WReachFrom u₁ x → WReachFrom u₂ x → u₁ = u₂ := by
    have haux : ∀ {x₁ x₂ u₁ u₂ : V}, u₁ ∈ V₂ → u₂ ∈ V₂ → x₁ ∈ W → x₂ ∈ W →
        H.adj u₁ x₁ → H.adj u₂ x₂ →
        ∀ {x : V}, Relation.ReflTransGen (H.stepIn W) x₁ x →
        Relation.ReflTransGen (H.stepIn W) x₂ x → u₁ = u₂ := by
      intro x₁ x₂ u₁ u₂ hu₁ hu₂ hx₁ hx₂ h1 h2 x hr1
      induction hr1 with
      | refl =>
        intro hr2
        cases hr2 with
        | refl =>
          exact hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂)) h1 h2
        | @tail c _ _ hcb =>
          have hEq := hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1)) h1 hcb.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₁ (hEq ▸ hcb.1))
      | @tail a b _ hab ih =>
        intro hr2
        cases hr2 with
        | refl =>
          have hEq := hW_unique_in x₂ hab.2.1 u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂))
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1)) h2 hab.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₂ (hEq ▸ hab.1))
        | @tail c _ hrc hcb =>
          have hac : a = c := hW_unique_in b hab.2.1
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1))
            hab.2.2 hcb.2.2
          exact ih (hac ▸ hrc)
    rintro x u₁ u₂ ⟨hu₁, _, x₁, hx₁, h1, hr1⟩ ⟨hu₂, _, x₂, hx₂, h2, hr2⟩
    exact haux hu₁ hu₂ hx₁ hx₂ h1 h2 hr1 hr2
  let α := {v : V // v ∈ V₂}
  let G : LoopDigraph α :=
    { adj := fun u v => H.adj u.1 v.1 ∨ ∃ x ∈ W, H.adj x v.1 ∧ WReachFrom u.1 x }
  let Gb : HoleRotation.Digraph α :=
    { adj := fun u v => H.adj u.1 v.1
      loopless := fun u => H.loopless u.1 }
  have hGb_ori : Gb.IsOriented := fun u v huv hvu => hH_ori u.1 v.1 huv hvu
  have hG_inDeg : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    let psi (x : V) : Option α :=
      if hx2 : x ∈ V₂ then some ⟨x, hx2⟩
      else if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose
      else none
    have hsub : (G.inNbrsOn Finset.univ v).image (some : α → Option α) ⊆
        (H.inNbrsOn H' v.1).image psi := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
      rcases (G.mem_inNbrsOn.mp hu).2 with hdir | ⟨x, hxW, hxv, hreach⟩
      · refine Finset.mem_image.mpr ⟨u.1, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_left W u.2), hdir⟩, by simp [psi, u.2]⟩
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]
        exact congrArg some (Subtype.ext (hWReach_uniq hex.choose_spec hreach))
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card :=
          (Finset.card_image_of_injective _ (Option.some_injective α)).symm
      _ ≤ ((H.inNbrsOn H' v.1).image psi).card := Finset.card_le_card hsub
      _ ≤ (H.inNbrsOn H' v.1).card := Finset.card_image_le
      _ ≤ H.inDegOn Hv v.1 := Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub_Hv)
      _ ≤ 2 := hV₂_in v.1 v.2
  have hG_loops_le : 2 * G.loops.card ≤ W.card := by
    let fib (v : α) : Finset V := W.filter (fun x => WReachFrom v.1 x)
    have hdisj : Set.PairwiseDisjoint (↑G.loops : Set α) fib := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := by
      intro v hv
      rcases G.mem_loops.mp hv with hself | ⟨x₁, hx₁W, hx₁v, hreach⟩
      · exact False.elim (H.loopless v.1 hself)
      · rcases hreach with ⟨hv2, _, x₀, hx₀W, hvx₀, hpath⟩
        have hne01 : x₀ ≠ x₁ := by rintro rfl; exact hH_ori v.1 x₀ hvx₀ hx₁v
        have hsub : ({x₀, x₁} : Finset V) ⊆ fib v := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨hx₀W, hv2, hx₀W, z, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
          · rw [Finset.mem_singleton.mp hz1]
            exact Finset.mem_filter.mpr ⟨hx₁W, hv2, hx₁W, x₀, hx₀W, hvx₀, hpath⟩
        calc 2 = ({x₀, x₁} : Finset V).card := (Finset.card_pair hne01).symm
          _ ≤ (fib v).card := Finset.card_le_card hsub
    calc 2 * G.loops.card
        = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hR_card : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
  have hmem_Rα : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := fun ha haR => by
    rcases Finset.mem_image.mp haR with ⟨u, hu, heq⟩
    have : u = ⟨_, ha⟩ := Subtype.ext heq; exact this ▸ hu
  have hmem_Bα : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := fun ha haB => by
    rcases Finset.mem_image.mp haB with ⟨u, hu, heq⟩
    have : u = ⟨_, ha⟩ := Subtype.ext heq; exact this ▸ hu
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy =>
        intro ha hb; exact Relation.TransGen.single ⟨hmem_Bα ha hxy.1, hmem_Bα hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb
        have hy2 : y ∈ V₂ := hB_sub_V₂ hyz.1
        exact Relation.TransGen.tail (ih ha hy2) ⟨hmem_Bα hy2 hyz.1, hmem_Bα hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hB_sub_V₂ hvB⟩ (hlift hv (hB_sub_V₂ hvB) (hB_sub_V₂ hvB))
  let K' : Finset V := R ∪ W ∪ V₄
  have hK'_acyc : H.IsAcyclic K' := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      have hex_R : ∃ i < k, f i ∈ R := by
        by_contra hnone; push Not at hnone
        apply hW_acyc v
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
        have h1 := (Finset.mem_union.mp (hstep i hi).1).resolve_left (hnone i hi)
        have h2 := (Finset.mem_union.mp (hstep i hi).2.1).resolve_left (by
          by_cases hlt : i + 1 < k
          · exact hnone (i + 1) hlt
          · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hnone 0 hk)
        exact ⟨h1, h2, (hstep i hi).2.2⟩
      rcases hex_R with ⟨i₀, hi₀, hfi₀⟩
      let fp : ℕ → V := fun t => f ((i₀ + t) % k)
      have hfp_step : ∀ t, H.stepIn (R ∪ W) (fp t) (fp (t + 1)) := by
        intro t
        have hs := hstep ((i₀ + t) % k) (Nat.mod_lt _ hk)
        by_cases hlast : (i₀ + t) % k + 1 < k
        · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
            rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
            conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simpa only [fp, hmod] using hs
        · have hlt := Nat.mod_lt (i₀ + t) hk
          have hlast' : (i₀ + t) % k + 1 = k := by omega
          have hmod : (i₀ + (t + 1)) % k = 0 := by
            have hdm := Nat.div_add_mod (i₀ + t) k
            have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          rw [hlast', hfk, ← hf0] at hs
          simpa only [fp, hmod] using hs
      have hfp0 : fp 0 ∈ R := by simpa [fp, Nat.mod_eq_of_lt hi₀] using hfi₀
      have hfpk : fp k = fp 0 := by simp [fp, Nat.add_mod_right]
      have hproj : ∀ (d a : ℕ), 0 < d → fp a ∈ R → fp (a + d) ∈ R →
          ∀ (ha : fp a ∈ V₂) (hb : fp (a + d) ∈ V₂),
            Relation.TransGen (G.stepIn Rα) ⟨fp a, ha⟩ ⟨fp (a + d), hb⟩ := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro a hd hfa hfb ha hb
          by_cases hmid : ∃ m, 0 < m ∧ m < d ∧ fp (a + m) ∈ R
          · rcases hmid with ⟨m, hm0, hmd, hfm⟩
            have h1 := ih m hmd a hm0 hfa hfm ha (hR_sub_V₂ hfm)
            have heq_idx : a + m + (d - m) = a + d := by omega
            have h2 := ih (d - m) (by omega) (a + m) (by omega) hfm
              (heq_idx ▸ hfb) (hR_sub_V₂ hfm) (heq_idx ▸ hb)
            have h2_eq : (⟨fp (a + m + (d - m)), heq_idx ▸ hb⟩ : α) = ⟨fp (a + d), hb⟩ :=
              Subtype.ext (congrArg fp heq_idx)
            exact h1.trans (h2_eq ▸ h2)
          · push Not at hmid
            refine Relation.TransGen.single ⟨hmem_Rα ha hfa, hmem_Rα hb hfb, ?_⟩
            by_cases hd1 : d = 1
            · subst hd1; exact Or.inl (hfp_step a).2.2
            · right
              have hW_int : ∀ m, 0 < m → m < d → fp (a + m) ∈ W := fun m hm0 hmd =>
                (Finset.mem_union.mp (hfp_step (a + m)).1).resolve_left (hmid m hm0 hmd)
              have hpath : ∀ m, 1 ≤ m → m < d →
                  Relation.ReflTransGen (H.stepIn W) (fp (a + 1)) (fp (a + m)) := by
                intro m hm1 hmd
                induction m with
                | zero => omega
                | succ m ihm =>
                  by_cases hm0 : m = 0
                  · subst hm0; exact Relation.ReflTransGen.refl
                  · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                      ⟨hW_int m (by omega) (by omega), hW_int (m + 1) (by omega) hmd,
                        by simpa [Nat.add_assoc] using (hfp_step (a + m)).2.2⟩
              refine ⟨fp (a + (d - 1)), hW_int (d - 1) (by omega) (by omega),
                by simpa [show a + (d - 1) + 1 = a + d by omega] using (hfp_step (a + (d - 1))).2.2,
                ha, hW_int (d - 1) (by omega) (by omega), fp (a + 1), hW_int 1 (by omega) (by omega),
                (hfp_step a).2.2, hpath (d - 1) (by omega) (by omega)⟩
      have hfpk_R : fp (0 + k) ∈ R := by simpa [hfpk] using hfp0
      have hcyc_Rα := hproj k 0 hk hfp0 hfpk_R (hR_sub_V₂ hfp0) (hR_sub_V₂ hfpk_R)
      have hsub_eq : (⟨fp (0 + k), hR_sub_V₂ hfpk_R⟩ : α) = ⟨fp 0, hR_sub_V₂ hfp0⟩ :=
        Subtype.ext (by simpa using hfpk)
      exact hRα_acyc ⟨fp 0, hR_sub_V₂ hfp0⟩ (hsub_eq ▸ hcyc_Rα)
    have hV₄_acyc : H.IsAcyclic V₄ := H.isAcyclic_of_isIndep fun u hu v hv hadj => by
      have h0 := hV₄_in v hv
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, hadj⟩⟩
      omega
    rw [show K' = V₄ ∪ (R ∪ W) from Finset.union_comm _ _]
    refine isAcyclic_union_of_no_back_arcs_b4 H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hbR | hbW
      · exact hV₂_sub (hR_sub_V₂ hbR)
      · exact hW_sub hbW
    have h0 := hV₄_in a ha
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ K'.card := by
    intro S hSH' hS_acyc
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : V → Option α := fun x =>
        if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose else none
      have hsub : Del.image (some : α → Option α) ⊆ Wmiss.image f := fun o ho => by
        rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨x, hxW, hreach⟩
        refine Finset.mem_image.mpr ⟨x, hxW, ?_⟩
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [f, hex, ↓reduceDIte]
        exact congrArg some (Subtype.ext (hWReach_uniq hex.choose_spec hreach))
      rw [← Finset.card_image_of_injective Del (Option.some_injective α)]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hlift_step : ∀ {a b : α}, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        have haS : a.1 ∈ S := (Finset.mem_filter.mp hab.1).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp hab.1).2.2
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hab.2.1).2.1
        rcases hab.2.2 with hdir | ⟨x, hxW, hxb, hreach⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · rcases hreach with ⟨ha2, _, x₀, hx₀W, hax₀, hpath⟩
          have hinS : ∀ z ∈ W, Relation.ReflTransGen (H.stepIn W) x₀ z → z ∈ S := by
            intro z hzW hrz
            by_contra hzNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, z,
              Finset.mem_sdiff.mpr ⟨hzW, hzNotS⟩, ha2, hzW, x₀, hx₀W, hax₀, hrz⟩)
          have hlift_path : ∀ z, Relation.ReflTransGen (H.stepIn W) x₀ z →
              Relation.ReflTransGen (H.stepIn S) x₀ z := by
            intro z hrz
            induction hrz with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨hinS p hpq.1 hrp, hinS q hpq.2.1 (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          have h1 : Relation.TransGen (H.stepIn S) a.1 x₀ :=
            Relation.TransGen.single ⟨haS, hinS x₀ hx₀W Relation.ReflTransGen.refl, hax₀⟩
          exact Relation.TransGen.tail (transGen_of_trans_reflTrans_b4 h1 (hlift_path x hpath))
            ⟨hinS x hxW hpath, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b →
          Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        induction hab with
        | single h => exact hlift_step h
        | tail _ hbc ih => exact ih.trans (hlift_step hbc)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ Rα.card := hRα_max RS hRS_acyc
    have hK'_card : K'.card = Rα.card + W.card + V₄.card := by
      have hdisj_RW : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hdisj_RW_V₄ : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hdisj_RW_V₄, Finset.card_union_of_disjoint hdisj_RW, hR_card]
    have hS_V₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (Finset.card_union_le RS Del)
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₄).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₄) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hzS
          rcases Finset.mem_union.mp (hSH' hzS) with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨hzS, h2⟩)
            · exact Or.inl (Or.inr ⟨hzS, hW⟩)
          · exact Or.inr ⟨hzS, h4⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint (S ∩ V₂) (S ∩ W) :=
        hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((S ∩ V₂) ∪ (S ∩ W)) (S ∩ V₄) := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono Finset.inter_subset_right Finset.inter_subset_right,
          hdisj_WV₄.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hW_split : (S ∩ W).card + Wmiss.card = W.card := by
      have h := Finset.card_sdiff_add_card_inter W S
      rw [Finset.inter_comm] at h; dsimp only [Wmiss]; omega
    have hSV₄_le : (S ∩ V₄).card ≤ V₄.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hholes_card : (V₂ \ (R ∪ B)).card ≤ (Finset.univ \ (Rα ∪ Bα)).card := by
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hv2, hvNotRB⟩
      refine Finset.mem_image.mpr ⟨⟨v, hv2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvα => ?_⟩, rfl⟩
      rcases Finset.mem_union.mp hvα with hR | hB
      · exact hvNotRB (Finset.mem_union_left B (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hR, rfl⟩))
      · exact hvNotRB (Finset.mem_union_right R (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hB, rfl⟩))
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2h_le' : 2 * (Finset.univ \ (Rα ∪ Bα)).card ≤ G.loops.card := by convert h2h_le
  have h4h : 4 * (V₂ \ (R ∪ B)).card ≤ W.card := calc
    4 * (V₂ \ (R ∪ B)).card ≤ 4 * (Finset.univ \ (Rα ∪ Bα)).card := Nat.mul_le_mul_left 4 hholes_card
    _ = 2 * (2 * (Finset.univ \ (Rα ∪ Bα)).card) := by ring
    _ ≤ 2 * G.loops.card := Nat.mul_le_mul_left 2 h2h_le'
    _ ≤ W.card := hG_loops_le
  exact ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4h⟩

/-- **Helium B5 Corollary 2.1 — Complete Structural Floors for `Δ⁻ ≤ 6, Δ⁻_asym ≤ 5` Counterexamples:**
Let `D : HoleRotation.Digraph V` be a finite loopless sink-free digraph (digons allowed, out-degree
unbounded) with `Δ⁻(D) ≤ 6` and `Δ⁻_asym(D) ≤ 5`, and let `Q` be a minimum-cardinality `2`-QK of `D`
violating Erdős–Székely (`Fintype.card V < 2 * Q.card`). Then:
1. `¬ NoAsymC3Five (hrToCov D)`: `D.asym` MUST contain a pure directed `C₃` on `d⁻_asym = 5` vertices.
2. In the sharpened minimum-QK pruning decomposition `(P, ex, R₀, u)` with `A = I_D(Q)`,
   `F = V \ B_D(Q)`, `X = Q \ P`, `w(v) = |ex⁻¹(v)|`, `T = {v ∈ F | w(v) > 0}`, `Z = F \ T`,
   `δ = |A| - |P|`, `y = |Z| + δ`, `L = ∑_{v ∈ T} (w(v) - 1)`, `D₀ = T ∩ B_F(R₀)`,
   `E = ∑_{v ∈ D₀} (w(v) - 1)`, `τ = |T ∩ I_F(R₀)|`, `σ = |T ∩ I_F(R₀ ∩ T)|`,
   `H' = V₂ ∪ W ∪ V₄`, and pure `V₃`-cycle orbits `orbits`:
   - `5 * (2 * Q.card - Fintype.card V) ≤ δ` and **`5 ≤ δ`** (so `δ ≤ 4` closes unconditionally!),
   - **`1 ≤ E`** and **`1 ≤ u`**,
   - **`5 * δ + 6 * u + 5 ≤ Z.card`**, forcing **`36 ≤ Z.card`**, **`41 ≤ y`**, and **`42 ≤ L`**
     (matching Barrier A's exact tight floor `(δ, u, |Z|, y, L) = (5, 1, 36, 41, 42)`!),
   - Every orbit `O ∈ orbits` is a pure directed cycle of `D.asym` inside `V₃` with `3 ≤ O.card`
     and `∀ v ∈ O, D.asym.inDeg v = 5`,
   - **Pure-triangle floor (Helium B5 Cor. 2.1(2)):** If `H' = ∅` and every pure `V₃`-orbit has
     length `3`, letting `orbits_miss := orbits.filter (fun O => ¬ O ⊆ D₀)` be the pure
     `V₃`-triangles missing a vertex under `R₀`, we have
     **`δ + u + 1 ≤ orbits_miss.card`** and **`7 ≤ orbits_miss.card`**! -/
theorem deltaIn_six_asym_le_five_structural_floors (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 5)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hce : Fintype.card V < 2 * Q.card) :
    ¬ NoAsymC3Five (hrToCov D) ∧
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (ex : V → V),
      P ⊆ Q ∧ P.card ≤ A.card ∧
      (let X := Q \ P
       let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
       let T := F.filter (fun v => 0 < w v)
       let Z := F \ T
       let δ := A.card - P.card
       let y := Z.card + δ
       let L := ∑ v ∈ T, (w v - 1)
       let V₂ := F.filter (fun v => w v = 2)
       let V₃ := F.filter (fun v => w v = 3)
       let V₄ := F.filter (fun v => w v = 4)
       let Cyc := V₃.filter (fun v => Relation.TransGen (D.asym.stepIn V₃) v v)
       let W := V₃ \ Cyc
       let H' := V₂ ∪ W ∪ V₄
       Fintype.card V + L = 2 * Q.card + y ∧
       5 * (2 * Q.card - Fintype.card V) ≤ δ ∧
       5 ≤ δ ∧
       ∃ (R₀ : Finset V) (u : ℕ) (orbits : Finset (Finset V)),
         D.IsQuasiKernelOn F 2 R₀ ∧
         Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
         orbits.biUnion id = Cyc ∧
         (∀ O ∈ orbits, 3 ≤ O.card ∧ ∀ v ∈ O, D.asym.inDeg v = 5) ∧
         (let D₀ := T ∩ D.closedInOn F R₀
          let E := ∑ v ∈ D₀, (w v - 1)
          let τ := (T ∩ D.inNbrsOnSet F R₀).card
          let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
          let orbits_miss := orbits.filter (fun O => ¬ O ⊆ D₀)
          5 * L ≤ 6 * E + 5 * τ + σ ∧
          6 * E + 5 * τ + σ ≤ 5 * y + δ ∧
          E + τ + u ≤ Z.card ∧
          1 ≤ E ∧
          1 ≤ u ∧
          5 * δ + 6 * u + 5 ≤ Z.card ∧
          36 ≤ Z.card ∧
          41 ≤ y ∧
          42 ≤ L ∧
          (H' = ∅ → (∀ O ∈ orbits, O.card = 3) →
            δ + u + 1 ≤ orbits_miss.card ∧ 7 ≤ orbits_miss.card))) := by
  -- Part (1): `D` MUST contain a pure asymmetric `C₃` on `d⁻_asym = 5` vertices.
  have hnotC3 : ¬ NoAsymC3Five (hrToCov D) := by
    intro hC3
    have hsf_cov : (hrToCov D).SinkFree := fun v => hsf v
    have hΔ_cov : ∀ v : V, ((hrToCov D).inN {v}).card ≤ 6 := fun v => by
      have heq : (hrToCov D).inN {v} = D.inNbrs v := by
        ext u; simp [Coverage.Digraph.mem_inN, hrToCov, HoleRotation.Digraph.inNbrs,
          HoleRotation.Digraph.mem_inNbrsOn]
      rw [heq]; exact hΔ v
    have hΔa_cov : ∀ v : V, ((asymCov (hrToCov D)).inN {v}).card ≤ 5 := fun v => by
      have heq : (asymCov (hrToCov D)).inN {v} = D.asym.inNbrs v := by
        ext u; simp [Coverage.Digraph.mem_inN, asymCov, hrToCov, HoleRotation.Digraph.inNbrs,
          HoleRotation.Digraph.mem_inNbrsOn, HoleRotation.Digraph.asym]
      rw [heq]; exact hΔa v
    obtain ⟨Q', hQ'_cov, hQ'_card⟩ :=
      deltaIn_le_six_asym_le_five_noAsymC3_q2_le_half (hrToCov D) hsf_cov hΔ_cov hΔa_cov hC3
    have hle := hQ_min Q' ((hrToCov_isQuasiKernel_iff D Q').mp hQ'_cov)
    omega
  refine ⟨hnotC3, ?_⟩
  intro A F
  obtain ⟨P, ex, hPQ, hP_le_A, _, hEq1, _, hAsymDegBound, hPrune⟩ :=
    min_qk_sharpened_pruning_engine D (d := 6) (by omega) hsf hΔ hQ hQ_min
  let X : Finset V := Q \ P
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let Hv : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₂ : Finset V := F.filter (fun v => w v = 2)
  let V₃ : Finset V := F.filter (fun v => w v = 3)
  let V₄ : Finset V := F.filter (fun v => w v = 4)
  have hHv_part : Hv = V₂ ∪ V₃ ∪ V₄ := by
    ext v
    simp only [Hv, V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvF, hw2⟩
      have hdeg : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := hAsymDegBound v hvF hw2
      have h5 : D.asym.inDeg v ≤ 5 := hΔa v
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hvF, h⟩)
      · exact Or.inl (Or.inr ⟨hvF, h⟩)
      · exact Or.inr ⟨hvF, h⟩
    · rintro ((⟨hvF, h⟩ | ⟨hvF, h⟩) | ⟨hvF, h⟩) <;> exact ⟨hvF, by omega⟩
  have hHin_le : ∀ v ∈ Hv, H.inDegOn Hv v + w v ≤ 4 := by
    intro v hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
    have hw2 : 2 ≤ w v := (Finset.mem_filter.mp hv).2
    have h1 : D.asym.inDegOn Hv v ≤ D.asym.inDegOn F v :=
      D.asym.inDegOn_mono (Finset.filter_subset _ F) v
    have h2 : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := hAsymDegBound v hvF hw2
    have h5 : D.asym.inDeg v ≤ 5 := hΔa v
    change D.asym.inDegOn Hv v + w v ≤ 4
    omega
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn Hv v ≤ 1 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_right _ hv)
    have := (Finset.mem_filter.mp hv).2; omega
  let Cyc : Finset V := V₃.filter (fun v => Relation.TransGen (H.stepIn V₃) v v)
  let W : Finset V := V₃ \ Cyc
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hCyc_sub_V₃ : Cyc ⊆ V₃ := Finset.filter_subset _ V₃
  have hCyc_sub_Hv : Cyc ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (hCyc_sub_V₃ hv))
  have hH'_sub_Hv : H' ⊆ Hv := fun v hv => by
    rw [hHv_part]
    rcases Finset.mem_union.mp hv with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ h2)
      · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hW).1)
    · exact Finset.mem_union_right _ h4
  have hCyc_unique_in : ∀ v ∈ Cyc, ∃! u : V, u ∈ Hv ∧ H.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV₃, hcyc⟩
    have hex_u : ∃ u ∈ V₃, H.adj u v := by
      cases hcyc with
      | single h => exact ⟨v, hvV₃, h.2.2⟩
      | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    have huHv : u ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ huV₃)
    refine ⟨u, ⟨huHv, huv⟩, fun u' ⟨hu'Hv, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn Hv v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn Hv v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'Hv, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨huHv, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_deg5 : ∀ v ∈ Cyc, H.inDeg v = 5 := by
    intro v hv
    have hvV₃ : v ∈ V₃ := hCyc_sub_V₃ hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hvV₃).1
    have hwv : w v = 3 := (Finset.mem_filter.mp hvV₃).2
    obtain ⟨u, ⟨huHv, huv⟩, _⟩ := hCyc_unique_in v hv
    have h1 : 1 ≤ D.asym.inDegOn F v := Finset.card_pos.mpr
      ⟨u, D.asym.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp huHv).1, huv⟩⟩
    have h2 : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v :=
      hAsymDegBound v hvF (show 2 ≤ w v by rw [hwv]; decide)
    have h5 : D.asym.inDeg v ≤ 5 := hΔa v
    change D.asym.inDeg v = 5
    omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Hv, H.adj u v → u ∈ Cyc := by
    intro v hv u huHv huv
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv =>
        exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    exact ((huniq.2 u ⟨huHv, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_Hv hwCyc, hwv⟩).symm) ▸ hwCyc
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_unique_in v.1 v.2).choose,
      hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_unique_in v.1 v.2).choose_spec.1.1
        (hCyc_unique_in v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_unique_in v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predCyc := by
    intro u
    have hcyc := (Finset.mem_filter.mp u.2).2
    have hex_out : ∃ v ∈ Cyc, H.adj u.1 v := by
      obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
      have h1 : H.stepIn V₃ u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
      have hf1_cyc : Relation.TransGen (H.stepIn V₃) (f 1) (f 1) := by
        by_cases hk1 : k = 1
        · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
        · have hback : Relation.TransGen (H.stepIn V₃) (f 1) u.1 := by
            rw [HoleRotation.Digraph.transGen_iff_exists_walk]
            refine ⟨k - 1, fun i => f (i + 1), by omega, rfl, ?_, fun i hi => hfstep (i + 1) (by omega)⟩
            dsimp only; rw [show k - 1 + 1 = k by omega, hfk]
          exact Relation.TransGen.tail hback h1
      exact ⟨f 1, Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩, h1.2.2⟩
    rcases hex_out with ⟨v, hvCyc, huv⟩
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_unique_in v hvCyc).choose_spec.2 u.1 ⟨hCyc_sub_Hv u.2, huv⟩).symm)⟩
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
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := by
    intro v₁ v₂
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm_b4 succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm_b4 succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv,
      fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h =>
      hH_ori v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]
          exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have horbits_deg5 : ∀ O ∈ orbits, ∀ v ∈ O, D.asym.inDeg v = 5 := fun O hO v hv => by
    rcases Finset.mem_image.mp hO with ⟨u, _, rfl⟩
    exact hCyc_deg5 v (horb_sub_Cyc u hv)
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  have hReps_inter : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  have hW_acyc : H.IsAcyclic W := by
    intro v hv
    have hvW : v ∈ W := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W) a b → Relation.TransGen (H.stepIn V₃) a b := by
      intro a b h
      induction h with
      | single hxy =>
        exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
      | tail _ hbc ih =>
        exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hlift hv⟩)
  have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  obtain ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4h_le_W⟩ :=
    heavy_two_color_target_b4 H hH_ori Hv V₂ W V₄
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hv).1))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_right _ hv)
      hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄ hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW_acyc
  let h : ℕ := (V₂ \ (R ∪ B)).card
  let K' : Finset V := R ∪ W ∪ V₄
  let K : Finset V := K' ∪ (Cyc \ Reps)
  have hK'_sub_H' : K' ⊆ H' := fun v hv => by
    rcases Finset.mem_union.mp hv with h1 | h4
    · rcases Finset.mem_union.mp h1 with hR | hW
      · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
      · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
    · exact Finset.mem_union_right _ h4
  have hK_sub_Hv : K ⊆ Hv := fun v hv => by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hH'_sub_Hv (hK'_sub_H' hv1)
    · exact hCyc_sub_Hv (Finset.mem_sdiff.mp hv2).1
  have hK_sub_F : K ⊆ F := fun v hv => (Finset.mem_filter.mp (hK_sub_Hv hv)).1
  have hK_acyc : H.IsAcyclic K := by
    have hCyc_no_reps_acyc : H.IsAcyclic (Cyc \ Reps) := by
      intro v hv
      have hvC : v ∈ Cyc :=
        (Finset.mem_sdiff.mp (by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1)).1
      have hpred_closed : ∀ (x : {z // z ∈ Cyc}),
          Relation.TransGen (H.stepIn (Cyc \ Reps)) x.1 x.1 →
          Relation.TransGen (H.stepIn (Cyc \ Reps)) (predEquiv x).1 (predEquiv x).1 := by
        intro x hx; cases hx with
        | single h => exact False.elim (H.loopless _ h.2.2)
        | @tail y _ hxy hyx =>
          have hy_eq : y = (predEquiv x).1 :=
            (hCyc_unique_in x.1 x.2).choose_spec.2 y ⟨hCyc_sub_Hv (Finset.mem_sdiff.mp hyx.1).1, hyx.2.2⟩
          exact hy_eq ▸ Relation.TransGen.head hyx hxy
      have hback : ∀ n : ℕ, ((predEquiv^[n]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := by
        have hcyc_n : ∀ n : ℕ, Relation.TransGen (H.stepIn (Cyc \ Reps))
            ((predEquiv^[n]) ⟨v, hvC⟩).1 ((predEquiv^[n]) ⟨v, hvC⟩).1 := fun n => by
          induction n with
          | zero => exact hv
          | succ n ih => rw [Function.iterate_succ_apply']; exact hpred_closed _ ih
        intro n; cases hcyc_n n with | single h => exact h.1 | tail _ h => exact h.2.1
      have horb_mem : orb ⟨v, hvC⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      rcases (Finset.mem_filter.mp (hrep_mem (orb ⟨v, hvC⟩) horb_mem)).2 with ⟨_, k, hk⟩
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm_b4 succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      rw [Equiv.symm_symm predEquiv, hk] at hbwd; rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs_b4 H hCyc_no_reps_acyc hK'_acyc fun b hb a ha hadj => ?_
    have hbH' : b ∈ H' := hK'_sub_H' hb
    have hbCyc : b ∈ Cyc := hCyc_pred_in_Cyc a (Finset.mem_sdiff.mp ha).1 b (hH'_sub_Hv hbH') hadj
    rcases Finset.mem_union.mp hbH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hbCyc
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
  obtain ⟨R₀, hR₀, hK_cov⟩ := target_lemma_on_asym_acyclic D F K hK_sub_F hK_acyc
  let D₀ : Finset V := T ∩ D.closedInOn F R₀
  let E : ℕ := ∑ v ∈ D₀, (w v - 1)
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  let τ : ℕ := I_R₀.card
  let σ : ℕ := I_R₀T.card
  let M : Finset V := H' \ D.closedInOn F R₀
  have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
  have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvH', hvNotB⟩
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact h2
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))))
    · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h4)))
  have hEq9 : M.card ≤ (K' ∩ I_R₀).card + h := by
    let U_test : Finset V := (K' ∩ R₀) ∪ (M ∩ B)
    have hU_sub_H' : U_test ⊆ H' := Finset.union_subset
      (Finset.inter_subset_left.trans hK'_sub_H') (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hU_acyc : H.IsAcyclic U_test :=
      isAcyclic_union_of_no_back_arcs_b4 H
        (H.isAcyclic_of_isIndep fun a ha b hb hadj =>
          hR₀.2.1 a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1)
        (hB_acyc.mono Finset.inter_subset_right)
        (fun b hb a ha hadj => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
          (D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hM_sub_V₂ (Finset.mem_inter.mp hb).1)).1,
            Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩⟩))
    have hU_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀.1 (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hU_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hU_disj]; exact hK'_max U_test hU_sub_H' hU_acyc
    have hK'_T : K' ⊆ T := fun v hv => by
      have hvHv : v ∈ Hv := hH'_sub_Hv (hK'_sub_H' hv)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
    have hK'_split : K'.card = (K' ∩ R₀).card + (K' ∩ I_R₀).card := by
      have hunion : K' = (K' ∩ R₀) ∪ (K' ∩ I_R₀) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, I_R₀, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        exact ⟨fun hvK' => by
            rcases (D.mem_closedInOn.mp (hK'_cov hvK')).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
            · exact Or.inl ⟨hvK', hvR₀⟩
            · exact Or.inr ⟨hvK', hK'_T hvK', (Finset.mem_filter.mp (hK'_T hvK')).1, r, hrR₀, hvr⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (K' ∩ R₀) (K' ∩ I_R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hM_sdiff_le : (M \ B).card ≤ h := Finset.card_le_card fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
      refine Finset.mem_sdiff.mpr ⟨hM_sub_V₂ hvM, fun hvRB => ?_⟩
      rcases Finset.mem_union.mp hvRB with hvR | hvB
      · exact (Finset.mem_sdiff.mp hvM).2 (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_left W hvR)))
      · exact hvNotB hvB
    have hM_split := Finset.card_sdiff_add_card_inter M B
    omega
  have hH'_disj_Cyc : Disjoint H' Cyc := Finset.disjoint_left.mpr fun v hvH' hvC => by
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hvC
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
  have horbit_EO : ∀ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1) = 2 * (O ∩ D₀).card := fun O hO => by
    have hO_Cyc : O ⊆ Cyc := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hterm : ∀ v ∈ O ∩ D₀, w v - 1 = 2 := fun v hv => by
      have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ (Finset.mem_inter.mp hv).1)).2
      change (X.filter (fun x => ex x = v)).card = 3 at hwv
      change (X.filter (fun x => ex x = v)).card - 1 = 2
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have horbit_miss_props : ∀ O ∈ orbits, ¬ O ⊆ D₀ →
      (O ∩ D₀).card = O.card - 1 ∧
      1 ≤ (O ∩ I_R₀).card ∧
      (1 ≤ (O ∩ I_R₀T).card ∨ 2 ≤ (O ∩ I_R₀).card) := by
    intro O hO hnotfull
    have hO_Cyc : O ⊆ Cyc := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hO_T : O ⊆ T := fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hO_V₃ hv)).1, by have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega⟩
    let x₀ := rep O hO
    have hx₀_O : x₀ ∈ O := hrep_mem O hO
    have hrest_D₀ : O.erase x₀ ⊆ D₀ := fun v hv => by
      have hvO : v ∈ O := (Finset.mem_erase.mp hv).2
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (by rw [← hReps_inter O hO]; exact Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr
        ⟨hO_T hvO, hK_cov (Finset.mem_union_right K' (Finset.mem_sdiff.mpr ⟨hO_Cyc hvO, hvNotRep⟩))⟩
    have hx₀_notD₀ : x₀ ∉ D₀ := fun hx₀D₀ => hnotfull fun v hv => by
      by_cases hvx : v = x₀; · exact hvx ▸ hx₀D₀
      · exact hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hv⟩)
    have hOD₀_card : (O ∩ D₀).card = O.card - 1 := by
      have hEq : O ∩ D₀ = O.erase x₀ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hvO, hvD₀⟩ => ⟨fun h => hx₀_notD₀ (h ▸ hvD₀), hvO⟩,
          fun ⟨hvx, hvO⟩ => ⟨hvO, hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hvO⟩)⟩⟩
      rw [hEq, Finset.card_erase_of_mem hx₀_O]
    let x₀' : {z // z ∈ Cyc} := ⟨x₀, hO_Cyc hx₀_O⟩
    let x₁' := succCyc x₀'; let x₂' := succCyc x₁'
    have hx₁_O : x₁'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₀' hx₀_O
    have hx₂_O : x₂'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₁' hx₁_O
    have h01 : x₀ ≠ x₁'.1 := fun h => H.loopless x₀ (by have := hsucc_adj x₀'; rwa [← h] at this)
    have h12 : x₁'.1 ≠ x₂'.1 := fun h => H.loopless x₁'.1 (by have := hsucc_adj x₁'; rwa [← h] at this)
    have h02 : x₀ ≠ x₂'.1 := fun h => hH_ori x₀ x₁'.1 (hsucc_adj x₀') (by have := hsucc_adj x₁'; rwa [← h] at this)
    have hx₁_D₀ : x₁'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h01.symm, hx₁_O⟩)
    have hx₂_D₀ : x₂'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h02.symm, hx₂_O⟩)
    have hx₁_notR₀ : x₁'.1 ∉ R₀ := fun hx₁R₀ =>
      hx₀_notD₀ (Finset.mem_inter.mpr ⟨hO_T hx₀_O,
        D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₀_O)).1, Or.inr ⟨x₁'.1, hx₁R₀, (hsucc_adj x₀').1⟩⟩⟩)
    have hx₁_IR₀ : x₁'.1 ∈ O ∩ I_R₀ := by
      rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₁_D₀).2).2 with h | ⟨r, hr, hxr⟩
      · exact False.elim (hx₁_notR₀ h)
      · exact Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr ⟨hO_T hx₁_O,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1, r, hr, hxr⟩⟩⟩
    have hτ1 : 1 ≤ (O ∩ I_R₀).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀⟩
    refine ⟨hOD₀_card, hτ1, ?_⟩
    by_cases hx₂R₀ : x₂'.1 ∈ R₀
    · left
      exact Finset.card_pos.mpr ⟨x₁'.1, Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr
        ⟨hO_T hx₁_O, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1,
          x₂'.1, Finset.mem_inter.mpr ⟨hx₂R₀, hO_T hx₂_O⟩, (hsucc_adj x₁').1⟩⟩⟩⟩
    · right
      have hx₂_IR₀ : x₂'.1 ∈ O ∩ I_R₀ := by
        rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₂_D₀).2).2 with h | ⟨r, hr, hxr⟩
        · exact False.elim (hx₂R₀ h)
        · exact Finset.mem_inter.mpr ⟨hx₂_O, Finset.mem_inter.mpr ⟨hO_T hx₂_O,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₂_O)).1, r, hr, hxr⟩⟩⟩
      have hsub : ({x₁'.1, x₂'.1} : Finset V) ⊆ O ∩ I_R₀ := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hx₁_IR₀
        · rw [Finset.mem_singleton.mp hz1]; exact hx₂_IR₀
      exact (Finset.card_pair h12).symm ▸ Finset.card_le_card hsub
  have horbit_credit : ∀ O ∈ orbits,
      5 * (2 * O.card) ≤
        6 * (∑ v ∈ O ∩ D₀, (w v - 1)) + 5 * (O ∩ I_R₀).card + (O ∩ I_R₀T).card := by
    intro O hO
    have hEO := horbit_EO O hO
    have hO_card3 : 3 ≤ O.card := horbits_card3 O hO
    by_cases hfull : O ⊆ D₀
    · rw [Finset.inter_eq_left.mpr hfull] at hEO ⊢; rw [hEO]; omega
    · obtain ⟨hOD₀_card, hτ1, hσ_or_τ2⟩ := horbit_miss_props O hO hfull
      rw [hEO, hOD₀_card]
      rcases hσ_or_τ2 with hσ1 | hτ2 <;> omega
  have hH'_credit : 5 * (∑ v ∈ H', (w v - 1)) ≤
      6 * (∑ v ∈ H' ∩ D₀, (w v - 1)) + 5 * (H' ∩ I_R₀).card := by
    have hw2_sub : ∀ v ∈ V₂, w v - 1 = 1 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hwW_sub : ∀ v ∈ W, w v - 1 = 2 := fun v hv => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
    have hw4_sub : ∀ v ∈ V₄, w v - 1 = 3 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hL_H' : ∑ v ∈ H', (w v - 1) = V₂.card + 2 * W.card + 3 * V₄.card := by
      have hd2' : Disjoint (V₂ ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄, hdisj_WV₄⟩
      rw [Finset.sum_union hd2', Finset.sum_union hdisj_V₂W,
        Finset.sum_congr rfl hw2_sub, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [mul_comm]
    have hE_H' : ∑ v ∈ H' ∩ D₀, (w v - 1) = (V₂.card - M.card) + 2 * W.card + 3 * V₄.card := by
      have hH'_T : H' ⊆ T := fun v hv => by
        have hvHv := hH'_sub_Hv hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
      have hEq : H' ∩ D₀ = (V₂ \ M) ∪ W ∪ V₄ := by
        ext v; simp only [D₀, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvH', _, hvB⟩
          rcases Finset.mem_union.mp hvH' with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨h2, fun h => h.2 hvB⟩)
            · exact Or.inl (Or.inr hW)
          · exact Or.inr h4
        · rintro ((⟨h2, hNotM⟩ | hW) | h4)
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_left W h2)
            exact ⟨hvH', hH'_T hvH', by by_contra hnb; exact hNotM ⟨hvH', hnb⟩⟩
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))⟩
          · have hvH' : v ∈ H' := Finset.mem_union_right _ h4
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_right _ h4)⟩
      have hd1 : Disjoint (V₂ \ M) W := hdisj_V₂W.mono_left Finset.sdiff_subset
      have hd2' : Disjoint ((V₂ \ M) ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left Finset.sdiff_subset, hdisj_WV₄⟩
      rw [hEq, Finset.sum_union hd2', Finset.sum_union hd1,
        Finset.sum_congr rfl (fun v hv => hw2_sub v (Finset.mem_sdiff.mp hv).1),
        Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [Finset.card_sdiff_of_subset hM_sub_V₂, mul_comm]
    have hτ_H' : (K' ∩ I_R₀).card ≤ (H' ∩ I_R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hK'_sub_H')
    have hM_le_V₂ : M.card ≤ V₂.card := Finset.card_le_card hM_sub_V₂
    rw [hL_H', hE_H']
    omega
  have hHv_eq : Hv = H' ∪ Cyc := by
    ext v; simp only [hHv_part, H', W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h2 | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h2))
      · by_cases hc : v ∈ Cyc
        · exact Or.inr hc
        · exact Or.inl (Or.inl (Or.inr ⟨h3, hc⟩))
      · exact Or.inl (Or.inr h4)
    · rintro (((h2 | ⟨h3, _⟩) | h4) | hc)
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4
      · exact Or.inl (Or.inr (hCyc_sub_V₃ hc))
  have hL_Hv : L = ∑ v ∈ Hv, (w v - 1) := by
    symm
    refine Finset.sum_subset (fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
      (fun v hvT hvNotHv => ?_)
    have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNotHv (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvT).1, h2⟩)
    have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2; omega
  have hL_eq : L = (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 2 * O.card := by
    rw [hL_Hv, hHv_eq, Finset.sum_union hH'_disj_Cyc]
    congr 1; rw [← horbits_biUnion, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO_V₃ : O ⊆ V₃ := (by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v : O ⊆ Cyc).trans hCyc_sub_V₃
    have hterm : ∀ v ∈ O, w v - 1 = 2 := fun v hv => by
      have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ hv)).2
      change (X.filter (fun x => ex x = v)).card = 3 at hwv
      change (X.filter (fun x => ex x = v)).card - 1 = 2
      omega
    simp only [id_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_ge : (∑ v ∈ H' ∩ D₀, (w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1) ≤ E := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ D₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ D₀) (orbits.biUnion (fun O => O ∩ D₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.sum_biUnion hdisj_O, ← Finset.sum_union hdisj_HC]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hτ_ge : (H' ∩ I_R₀).card + ∑ O ∈ orbits, (O ∩ I_R₀).card ≤ τ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ I_R₀) (orbits.biUnion (fun O => O ∩ I_R₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.card_biUnion hdisj_O, ← Finset.card_union_of_disjoint hdisj_HC]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hσ_ge : ∑ O ∈ orbits, (O ∩ I_R₀T).card ≤ σ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀T) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj_O]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  let EO := ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1)
  let τO := ∑ O ∈ orbits, (O ∩ I_R₀).card
  let σO := ∑ O ∈ orbits, (O ∩ I_R₀T).card
  have horbits_sum : ∑ O ∈ orbits, 5 * (2 * O.card) ≤ 6 * EO + 5 * τO + σO := by
    calc ∑ O ∈ orbits, 5 * (2 * O.card)
        ≤ ∑ O ∈ orbits, (6 * (∑ v ∈ O ∩ D₀, (w v - 1)) + 5 * (O ∩ I_R₀).card + (O ∩ I_R₀T).card) :=
          Finset.sum_le_sum horbit_credit
      _ = 6 * EO + 5 * τO + σO := by
            simp only [EO, τO, σO, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5L_le : 5 * L ≤ 6 * E + 5 * τ + σ := by
    have h5L_eq : 5 * L = 5 * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 5 * (2 * O.card) := by
      rw [hL_eq, mul_add]; congr 1; exact Finset.mul_sum _ _ _
    have h1 : 6 * ((∑ v ∈ H' ∩ D₀, (w v - 1)) + EO) ≤ 6 * E := Nat.mul_le_mul_left 6 hE_ge
    have h2 : 5 * ((H' ∩ I_R₀).card + τO) ≤ 5 * τ := Nat.mul_le_mul_left 5 hτ_ge
    rw [mul_add] at h1 h2
    calc 5 * L
        = 5 * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 5 * (2 * O.card) := h5L_eq
      _ ≤ (6 * (∑ v ∈ H' ∩ D₀, (w v - 1)) + 5 * (H' ∩ I_R₀).card) +
          (6 * EO + 5 * τO + σO) := Nat.add_le_add hH'_credit horbits_sum
      _ = (6 * (∑ v ∈ H' ∩ D₀, (w v - 1)) + 6 * EO) +
          (5 * (H' ∩ I_R₀).card + 5 * τO) + σO := by ring
      _ ≤ 6 * E + 5 * τ + σ := Nat.add_le_add (Nat.add_le_add h1 h2) hσ_ge
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hUnweak1, _⟩, u, hu_pos, hu_Z, _⟩ := hPrune R₀ hR₀
  have hEq1' : Fintype.card V + L = 2 * Q.card + y := hEq1
  have hy_def : y = Z.card + δ := rfl
  have hUnweak1' : 6 * E + 5 * τ + σ ≤ 5 * y + δ := hUnweak1
  have hu_pos' : 0 < E → 1 ≤ u := hu_pos
  have hu_Z' : E + τ + u ≤ Z.card := hu_Z
  have hE_pos : 1 ≤ E := by
    by_contra hE0; push Not at hE0
    have hE_zero : E = 0 := by omega
    have hK_sub_D₀ : K ⊆ D₀ := fun v hv => Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hK_sub_Hv hv)).1,
        by have := (Finset.mem_filter.mp (hK_sub_Hv hv)).2; omega⟩, hK_cov hv⟩
    have hK_card_le : K.card ≤ E := by
      calc K.card = ∑ _v ∈ K, 1 := by simp
        _ ≤ ∑ v ∈ K, (w v - 1) := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp (hK_sub_Hv hv)).2; omega
        _ ≤ ∑ v ∈ D₀, (w v - 1) := Finset.sum_le_sum_of_subset hK_sub_D₀
    have hK_empty : K = ∅ := Finset.card_eq_zero.mp (by omega)
    have hK'_empty : K' = ∅ := Finset.subset_empty.mp (Finset.subset_union_left.trans hK_empty.subset)
    have hCR_empty : Cyc \ Reps = ∅ := Finset.subset_empty.mp (Finset.subset_union_right.trans hK_empty.subset)
    have hR_empty : R = ∅ := Finset.subset_empty.mp
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans hK'_empty.subset)
    have hW_empty : W = ∅ := Finset.subset_empty.mp
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans hK'_empty.subset)
    have hV₄_empty : V₄ = ∅ := Finset.subset_empty.mp (Finset.subset_union_right.trans hK'_empty.subset)
    have hV₂_sub_B : V₂ ⊆ B := by
      have hh0 : (V₂ \ (R ∪ B)).card = 0 := by rw [hW_empty, Finset.card_empty] at h4h_le_W; omega
      have hdiff0 : V₂ \ (R ∪ B) = ∅ := Finset.card_eq_zero.mp hh0
      intro v hv
      have hvRB : v ∈ R ∪ B := by
        by_contra hnot; exact Finset.notMem_empty v (hdiff0 ▸ Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      rw [hR_empty, Finset.empty_union] at hvRB; exact hvRB
    have hB_le : B.card ≤ K'.card := hK'_max B
      (fun v hv => Finset.mem_union_left V₄ (Finset.mem_union_left W (hB_sub_V₂ hv))) hB_acyc
    have hV₂_empty : V₂ = ∅ := Finset.card_eq_zero.mp (by
      have := Finset.card_le_card hV₂_sub_B; rw [hK'_empty, Finset.card_empty] at hB_le; omega)
    have hCyc_empty : Cyc = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hO : orb ⟨v, hv⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      have h3 := horbits_card3 (orb ⟨v, hv⟩) hO
      have hinter : (orb ⟨v, hv⟩ ∩ Reps).card = 1 := by rw [hReps_inter _ hO, Finset.card_singleton]
      have hsplit := Finset.card_sdiff_add_card_inter (orb ⟨v, hv⟩) Reps
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (orb ⟨v, hv⟩ \ Reps).card)
      have hzC : z ∈ Cyc \ Reps := Finset.mem_sdiff.mpr
        ⟨horb_sub_Cyc ⟨v, hv⟩ (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
      rw [hCR_empty] at hzC; exact Finset.notMem_empty z hzC
    have hHv_empty : Hv = ∅ := by simp [hHv_eq, H', hV₂_empty, hW_empty, hV₄_empty, hCyc_empty]
    rw [hHv_empty, Finset.sum_empty] at hL_Hv
    linarith only [hEq1', hL_Hv, hce]
  have hu_ge1 : 1 ≤ u := hu_pos' (by linarith only [hE_pos])
  have hσ_le_τ : σ ≤ τ := by
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_inter.mp hv with ⟨hvT, hvIn⟩
    rcases Finset.mem_filter.mp hvIn with ⟨hvF, r, hr, hvr⟩
    exact Finset.mem_inter.mpr ⟨hvT, Finset.mem_filter.mpr ⟨hvF, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
  have hgap : (2 * Q.card - Fintype.card V) + Fintype.card V = 2 * Q.card :=
    Nat.sub_add_cancel (le_of_lt hce)
  have hδ_gap : 5 * (2 * Q.card - Fintype.card V) ≤ δ := by
    linarith only [hEq1', hgap, h5L_le, hUnweak1']
  have hδ5 : 5 ≤ δ := by linarith only [hEq1', hce, h5L_le, hUnweak1']
  have hZ_formula : 5 * δ + 6 * u + 5 ≤ Z.card := by
    linarith only [hEq1', hce, hy_def, h5L_le, hu_Z', hσ_le_τ]
  have hZ36 : 36 ≤ Z.card := by linarith only [hZ_formula, hδ5, hu_ge1]
  have hy41 : 41 ≤ y := by linarith only [hy_def, hZ36, hδ5]
  have hL42 : 42 ≤ L := by linarith only [hEq1', hce, hy41]
  refine ⟨P, ex, hPQ, hP_le_A, hEq1', hδ_gap, hδ5, R₀, u, orbits, hR₀, horbits_disj,
    horbits_biUnion, fun O hO => ⟨horbits_card3 O hO, horbits_deg5 O hO⟩,
    h5L_le, hUnweak1', hu_Z', hE_pos, hu_ge1, hZ_formula, hZ36, hy41, hL42, ?_⟩
  -- Pure-triangle floor (`H' = ∅` and all pure `V₃`-orbits have size `3`):
  intro hH'_empty hO3
  have hH'_empty' : H' = ∅ := hH'_empty
  let orbits_full := orbits.filter (fun O => O ⊆ D₀)
  let orbits_miss := orbits.filter (fun O => ¬ O ⊆ D₀)
  have horb_union : orbits = orbits_full ∪ orbits_miss := by
    ext O; simp only [orbits_full, orbits_miss, Finset.mem_union, Finset.mem_filter]
    by_cases hsub : O ⊆ D₀ <;> simp [hsub]
  have hdisj_fm : Disjoint orbits_full orbits_miss :=
    Finset.disjoint_left.mpr fun O h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have horb_part : orbits_full.card + orbits_miss.card = orbits.card := by
    rw [← Finset.card_union_of_disjoint hdisj_fm, ← horb_union]
  have hL_tri : L = 6 * orbits.card := by
    rw [hL_eq, hH'_empty', Finset.sum_empty, zero_add]
    have hterm : ∀ O ∈ orbits, 2 * O.card = 6 := fun O hO => by rw [hO3 O hO]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_tri : E = 6 * orbits_full.card + 4 * orbits_miss.card := by
    have hE_Hv : E = ∑ v ∈ Hv ∩ D₀, (w v - 1) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun v hvD₀ hvNot => ?_
      have hvT : v ∈ T := (Finset.mem_inter.mp hvD₀).1
      have hvF : v ∈ F := (Finset.mem_filter.mp hvT).1
      have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2
      have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvF, h2⟩, hvD₀⟩)
      omega
    have hHvD₀ : Hv ∩ D₀ = orbits.biUnion (fun O => O ∩ D₀) := by
      rw [hHv_eq, hH'_empty', Finset.empty_union, ← horbits_biUnion]
      ext v; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨O, hO, hvO⟩, hvD⟩ => ⟨O, hO, hvO, hvD⟩, fun ⟨O, hO, hvO, hvD⟩ => ⟨⟨O, hO, hvO⟩, hvD⟩⟩
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ D₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hE_Hv, hHvD₀, Finset.sum_biUnion hdisj_O, horb_union, Finset.sum_union hdisj_fm]
    have hfull_sum : ∑ O ∈ orbits_full, ∑ v ∈ O ∩ D₀, (w v - 1) = 6 * orbits_full.card := by
      have hterm : ∀ O ∈ orbits_full, ∑ v ∈ O ∩ D₀, (w v - 1) = 6 := fun O hO => by
        rcases Finset.mem_filter.mp hO with ⟨hOorb, hOsub⟩
        rw [horbit_EO O hOorb, Finset.inter_eq_left.mpr hOsub, hO3 O hOorb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmiss_sum : ∑ O ∈ orbits_miss, ∑ v ∈ O ∩ D₀, (w v - 1) = 4 * orbits_miss.card := by
      have hterm : ∀ O ∈ orbits_miss, ∑ v ∈ O ∩ D₀, (w v - 1) = 4 := fun O hO => by
        rcases Finset.mem_filter.mp hO with ⟨hOorb, hOnot⟩
        have hc := (horbit_miss_props O hOorb hOnot).1
        rw [horbit_EO O hOorb, hc, hO3 O hOorb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hfull_sum, hmiss_sum]
  have hmiss_le_τ : orbits_miss.card ≤ τ := by
    calc orbits_miss.card
        = ∑ _O ∈ orbits_miss, 1 := by simp
      _ ≤ ∑ O ∈ orbits_miss, (O ∩ I_R₀).card := Finset.sum_le_sum fun O hO =>
          (horbit_miss_props O (Finset.mem_filter.mp hO).1 (Finset.mem_filter.mp hO).2).2.1
      _ ≤ ∑ O ∈ orbits, (O ∩ I_R₀).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ orbits)
      _ ≤ τ := le_trans (Nat.le_add_left _ _) hτ_ge
  change δ + u + 1 ≤ orbits_miss.card ∧ 7 ≤ orbits_miss.card
  exact ⟨by linarith only [hEq1', hce, hy_def, hu_Z', hL_tri, hE_tri, horb_part, hmiss_le_τ],
    by linarith only [hEq1', hce, hy_def, hu_Z', hL_tri, hE_tri, horb_part, hmiss_le_τ, hδ5, hu_ge1]⟩

end HeliumB5Corollary21

/-! ==========================================================================
## Block 5: Complete Paper 2 Coupled-Polytope Certification, `T₅*` HAQT
Witness Separation, Statement-Level Upgrades, Singer `≤ (q + 1)√q - q`
Bound, Equivariant Minimax, & Shearer / Symmetric LLL `ES-QK` Closures
========================================================================== -/

/-! ### Block 5A: Paper 2 Affine Self-Credit Coupled-Polytope Master (100% Paper 2 Closure) -/

section Paper2AffineCoupledPolytopeMaster

/-- **Paper 2 Master Affine Self-Credit Coupled-Polytope Substitution Theorem:**
Simultaneously certifies exact coupled-polytope minimax equality and attainment for
`γ_cov^(λ)(B[H])` at ANY `λ ∈ [0, 1]`, together with its full-credit (`λ = 1`) and half-credit
(`λ = 1 / 2`) Paper 2 specializations on arbitrary nonempty lexicographic substitutions `B[H]`. -/
theorem paper2_affine_coupled_polytope_master
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (B : Coverage.Digraph ι) (H : ∀ i, Coverage.Digraph (α i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ((B.lex H).gammaAffineCov lam =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) lam (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) lam (σ x.1) x.2} ∧
      ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
        (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
        (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
        ∀ x : Σ i, α i,
          (B.lex H).gammaAffineCov lam ≤
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) lam (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) lam (σ x.1) x.2) ∧
    ((B.lex H).gammaCov =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) 1 (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) 1 (σ x.1) x.2} ∧
      ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
        (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
        (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
        ∀ x : Σ i, α i,
          (B.lex H).gammaCov ≤
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) 1 (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) 1 (σ x.1) x.2) ∧
    ((B.lex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
          (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
          (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' Coverage.Digraph.univ_sigma_nonempty fun x : Σ i, α i =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (σ x.1) x.2} ∧
      ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub)
        (π : ∀ i, Coverage.Digraph.ProbLaw (H i).QKSub)
        (σ : ∀ i, Coverage.Digraph.ProbLaw (H i).IndepSub),
        ∀ x : Σ i, α i,
          (B.lex H).gammaHalfCov ≤
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal (H x.1) (1 / 2) (σ x.1) x.2) :=
  ⟨paper2_affine_coupled_polytope_substitution B H hlam0 hlam1,
   paper2_full_cov_coupled_polytope_substitution B H,
   paper2_half_cov_coupled_polytope_substitution B H⟩

/-- **Paper 2 Uniform Blow-Up Coupled-Polytope Master (`B.prodLex H`):**
Simultaneously packages exact coupled-polytope equalities for `gammaAffineCov lam` (`λ ∈ [0, 1]`),
`gammaCov` (`λ = 1`), and `gammaHalfCov` (`λ = 1 / 2`) on uniform lexicographic products. -/
theorem paper2_prodLex_coupled_polytope_master
    {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Coverage.Digraph V) (H : Coverage.Digraph W)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (B.prodLex H).gammaAffineCov lam =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub) (π : V → Coverage.Digraph.ProbLaw H.QKSub)
          (σ : V → Coverage.Digraph.ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal H lam (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal H lam (σ x.1) x.2} ∧
    (B.prodLex H).gammaCov =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub) (π : V → Coverage.Digraph.ProbLaw H.QKSub)
          (σ : V → Coverage.Digraph.ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal H 1 (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal H 1 (σ x.1) x.2} ∧
    (B.prodLex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : Coverage.Digraph.ProbLaw B.QKSub) (π : V → Coverage.Digraph.ProbLaw H.QKSub)
          (σ : V → Coverage.Digraph.ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            Coverage.Digraph.baseInProb B μ x.1 +
            Coverage.Digraph.baseStrictProb B μ x.1 * Coverage.Digraph.affineMarginal H (1 / 2) (π x.1) x.2 +
            Coverage.Digraph.baseBypassProb B μ x.1 * Coverage.Digraph.affineMarginal H (1 / 2) (σ x.1) x.2} := by
  refine ⟨Coverage.Digraph.prodLex_gammaAffineCov_coupled_polytope_eq B H hlam0 hlam1, ?_,
    paper2_prodLex_half_cov_coupled_polytope_substitution B H⟩
  rw [← (B.prodLex H).gammaAffineCov_one]
  exact Coverage.Digraph.prodLex_gammaAffineCov_coupled_polytope_eq B H zero_le_one le_rfl

end Paper2AffineCoupledPolytopeMaster

/-! ### Block 5B: `Fin 5` HAQT Full-Credit vs Half-Credit Witness Separation (`T₅* = C₃[1, C₃, 1]`) -/

section HAQTWitnessSeparation

/-- The extremal 5-vertex tournament `T₅* = C₃[1, C₃, 1]` on `Fin 5`:
`1 → 0`, `0 → {2, 3, 4} → 1`, and `2 → 3 → 4 → 2`. -/
def t5StarDigraph : Coverage.Digraph (Fin 5) where
  adj u v :=
    (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
    ((u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  loopless v h := by
    fin_cases v <;> simp at h

/-- Exact rational separating probability vector `f = (35, 32, 11, 11, 11) / 100` on `Fin 5`. -/
noncomputable def t5StarWeight : Fin 5 → ℝ
  | ⟨0, _⟩ => 35 / 100
  | ⟨1, _⟩ => 32 / 100
  | ⟨2, _⟩ => 11 / 100
  | ⟨3, _⟩ => 11 / 100
  | ⟨4, _⟩ => 11 / 100

lemma t5StarDigraph_isTournament : t5StarDigraph.IsTournament := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [t5StarDigraph]

lemma t5StarDigraph_isHAQT : t5StarDigraph.IsHAQT :=
  t5StarDigraph_isTournament.isSemicomplete.isQuasiTransitive.isHAQT

private def t5StarEquivBlowup :
    Fin 5 ≃ Σ i : Fin 3, Fin (if i = 1 then 3 else 1) where
  toFun
    | ⟨0, _⟩ => ⟨0, ⟨0, by decide⟩⟩
    | ⟨1, _⟩ => ⟨2, ⟨0, by decide⟩⟩
    | ⟨2, _⟩ => ⟨1, ⟨0, by decide⟩⟩
    | ⟨3, _⟩ => ⟨1, ⟨1, by decide⟩⟩
    | ⟨4, _⟩ => ⟨1, ⟨2, by decide⟩⟩
  invFun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 2
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 3
    | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => 4
    | ⟨⟨2, _⟩, _⟩ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, a⟩
    fin_cases i <;> fin_cases a <;> rfl

/-- `t5StarDigraph` is isomorphic to `C₃[1, C₃, 1]` and hence has exact fractional dichromatic
number `vecChiF(T₅*) = 7 / 4`. -/
theorem t5StarDigraph_vecChiF_eq : t5StarDigraph.vecChiF = 7 / 4 := by
  let α : Fin 3 → Type := fun i => Fin (if i = 1 then 3 else 1)
  let H : ∀ i : Fin 3, Coverage.Digraph (α i) := fun i =>
    if h : i = 1 then h ▸ Coverage.Digraph.dirCycle 3 else Coverage.Digraph.empty (α i)
  have hcomap : t5StarDigraph = ((Coverage.Digraph.dirCycle 3).lex H).comap t5StarEquivBlowup := by
    apply Coverage.Digraph.ext
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [t5StarDigraph, Coverage.Digraph.comap, Coverage.Digraph.lex,
        Coverage.Digraph.dirCycle, Coverage.Digraph.empty, H, t5StarEquivBlowup]
  rw [hcomap, Coverage.Digraph.comap_vecChiF]
  exact cycle3_blowup_1_C3_1_vecChiF.1

private lemma t5Star_inN_singletons :
    t5StarDigraph.inN {0} = {1} ∧
    t5StarDigraph.inN {1} = {2, 3, 4} ∧
    t5StarDigraph.inN {2} = {0, 4} ∧
    t5StarDigraph.inN {3} = {0, 2} ∧
    t5StarDigraph.inN {4} = {0, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext u; fin_cases u <;> simp [Coverage.Digraph.mem_inN, t5StarDigraph])

private lemma t5Star_closedIn_singletons :
    t5StarDigraph.closedIn {0} = {0, 1} ∧
    t5StarDigraph.closedIn {1} = {1, 2, 3, 4} ∧
    t5StarDigraph.closedIn {2} = {0, 2, 4} ∧
    t5StarDigraph.closedIn {3} = {0, 2, 3} ∧
    t5StarDigraph.closedIn {4} = {0, 3, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext u; fin_cases u <;> simp [Coverage.Digraph.mem_closedIn, t5StarDigraph])

private lemma t5Star_singleton_isQK (v : Fin 5) : t5StarDigraph.IsQuasiKernel {v} := by
  refine ⟨t5StarDigraph.isIndep_singleton v, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
  rcases t5Star_closedIn_singletons with ⟨hc0, hc1, hc2, hc3, hc4⟩
  fin_cases v
  · change u ∈ t5StarDigraph.closedIn (t5StarDigraph.closedIn {0})
    rw [hc0]
    fin_cases u
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨1, by simp, by simp [t5StarDigraph]⟩)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨1, by simp, by simp [t5StarDigraph]⟩)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨1, by simp, by simp [t5StarDigraph]⟩)
  · change u ∈ t5StarDigraph.closedIn (t5StarDigraph.closedIn {1})
    rw [hc1]
    fin_cases u
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨2, by simp, by simp [t5StarDigraph]⟩)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
  · change u ∈ t5StarDigraph.closedIn (t5StarDigraph.closedIn {2})
    rw [hc2]
    fin_cases u
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨0, by simp, by simp [t5StarDigraph]⟩)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨4, by simp, by simp [t5StarDigraph]⟩)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
  · change u ∈ t5StarDigraph.closedIn (t5StarDigraph.closedIn {3})
    rw [hc3]
    fin_cases u
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨0, by simp, by simp [t5StarDigraph]⟩)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨2, by simp, by simp [t5StarDigraph]⟩)
  · change u ∈ t5StarDigraph.closedIn (t5StarDigraph.closedIn {4})
    rw [hc4]
    fin_cases u
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨0, by simp, by simp [t5StarDigraph]⟩)
    · exact (t5StarDigraph.mem_closedIn).mpr (Or.inr ⟨3, by simp, by simp [t5StarDigraph]⟩)
    · exact t5StarDigraph.subset_closedIn _ (by simp)
    · exact t5StarDigraph.subset_closedIn _ (by simp)

private lemma t5Star_scores :
    (∑ v : Fin 5, t5StarWeight v = 1) ∧
    (∑ v ∈ t5StarDigraph.closedIn {0}, t5StarWeight v = 67 / 100) ∧
    (∑ v ∈ t5StarDigraph.closedIn {1}, t5StarWeight v = 65 / 100) ∧
    (∑ v ∈ t5StarDigraph.closedIn {2}, t5StarWeight v = 57 / 100) ∧
    (∑ v ∈ t5StarDigraph.closedIn {3}, t5StarWeight v = 57 / 100) ∧
    (∑ v ∈ t5StarDigraph.closedIn {4}, t5StarWeight v = 57 / 100) ∧
    (t5StarDigraph.halfWeight t5StarWeight {0} = 99 / 200) ∧
    (t5StarDigraph.halfWeight t5StarWeight {1} = 98 / 200) ∧
    (t5StarDigraph.halfWeight t5StarWeight {2} = 103 / 200) ∧
    (t5StarDigraph.halfWeight t5StarWeight {3} = 103 / 200) ∧
    (t5StarDigraph.halfWeight t5StarWeight {4} = 103 / 200) := by
  rcases t5Star_inN_singletons with ⟨hi0, hi1, hi2, hi3, hi4⟩
  rcases t5Star_closedIn_singletons with ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hsum : ∑ v : Fin 5, t5StarWeight v = 1 := by
    rw [Fin.sum_univ_five]
    norm_num [t5StarWeight]
  refine ⟨hsum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; norm_num [t5StarWeight]
  · rw [hc1]; norm_num [t5StarWeight]
  · rw [hc2]; norm_num [t5StarWeight]
  · rw [hc3]; norm_num [t5StarWeight]
  · rw [hc4]; norm_num [t5StarWeight]
  · rw [Coverage.Digraph.halfWeight, hi0]; norm_num [t5StarWeight]
  · rw [Coverage.Digraph.halfWeight, hi1]; norm_num [t5StarWeight]
  · rw [Coverage.Digraph.halfWeight, hi2]; norm_num [t5StarWeight]
  · rw [Coverage.Digraph.halfWeight, hi3]; norm_num [t5StarWeight]
  · rw [Coverage.Digraph.halfWeight, hi4]; norm_num [t5StarWeight]

/-- **HAQT Full-Credit vs Half-Credit Witness Separation Theorem (`Fin 5`, Exact Arithmetic):**
On the HAQT tournament `T₅* = C₃[1, C₃, 1]` with probability vector
`f = (35, 32, 11, 11, 11) / 100`:
1. `T₅*` is a tournament (hence HAQT) with `vecChiF(T₅*) = 7 / 4`.
2. There exists a QK `Q_F = {0}` clearing the HAQT full-credit floor
   `f(B(Q_F)) = 67 / 100 ≥ (1 / 2 + 1 / (2 * 5)) * f(V) = 60 / 100`.
3. There exists a QK `Q_H = {2}` clearing the HAQT half-credit floor
   `h_f(Q_H) = 103 / 200 ≥ (1 / 2) * f(V) = 100 / 200`.
4. **Strict Separation:** NO quasi-kernel (and indeed NO nonempty independent set!) `Q` clears
   both the HAQT full-credit floor `3 / 5` and the HAQT half-credit floor `1 / 2` simultaneously,
   certifying that HAQT must quantify `∃ Q_F` and `∃ Q_H` separately! -/
theorem haqt_full_vs_half_witness_separation :
    t5StarDigraph.IsTournament ∧
    t5StarDigraph.IsHAQT ∧
    t5StarDigraph.vecChiF = 7 / 4 ∧
    (∀ v : Fin 5, 0 < t5StarWeight v) ∧
    (∑ v : Fin 5, t5StarWeight v = 1) ∧
    (∃ Q_F : Finset (Fin 5), t5StarDigraph.IsQuasiKernel Q_F ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) * (∑ v : Fin 5, t5StarWeight v) ≤
        ∑ v ∈ t5StarDigraph.closedIn Q_F, t5StarWeight v) ∧
    (∃ Q_H : Finset (Fin 5), t5StarDigraph.IsQuasiKernel Q_H ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, t5StarWeight v) ≤ t5StarDigraph.halfWeight t5StarWeight Q_H) ∧
    (¬ ∃ Q : Finset (Fin 5), t5StarDigraph.IsQuasiKernel Q ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) * (∑ v : Fin 5, t5StarWeight v) ≤
        ∑ v ∈ t5StarDigraph.closedIn Q, t5StarWeight v ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, t5StarWeight v) ≤ t5StarDigraph.halfWeight t5StarWeight Q) ∧
    (¬ ∃ S : Finset (Fin 5), S.Nonempty ∧ t5StarDigraph.IsIndep S ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) * (∑ v : Fin 5, t5StarWeight v) ≤
        ∑ v ∈ t5StarDigraph.closedIn S, t5StarWeight v ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, t5StarWeight v) ≤ t5StarDigraph.halfWeight t5StarWeight S) := by
  rcases t5Star_scores with ⟨hsum, hf0, hf1, hf2, hf3, hf4, hh0, hh1, hh2, hh3, hh4⟩
  have hpos : ∀ v : Fin 5, 0 < t5StarWeight v := fun v => by
    fin_cases v <;> norm_num [t5StarWeight]
  have hno_indep : ¬ ∃ S : Finset (Fin 5), S.Nonempty ∧ t5StarDigraph.IsIndep S ∧
      (1 / 2 + 1 / (2 * (Fintype.card (Fin 5) : ℝ))) * (∑ v : Fin 5, t5StarWeight v) ≤
        ∑ v ∈ t5StarDigraph.closedIn S, t5StarWeight v ∧
      (1 / 2 : ℝ) * (∑ v : Fin 5, t5StarWeight v) ≤ t5StarDigraph.halfWeight t5StarWeight S := by
    rintro ⟨S, hSne, hSind, hfull, hhalf⟩
    have hcard1 : S.card = 1 :=
      le_antisymm (t5StarDigraph.semicomplete_indep_card_le_one t5StarDigraph_isTournament.isSemicomplete hSind)
        hSne.card_pos
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [hsum, Fintype.card_fin] at hfull
    rw [hsum] at hhalf
    fin_cases v
    · change (1 / 2 : ℝ) * 1 ≤ t5StarDigraph.halfWeight t5StarWeight {0} at hhalf
      rw [hh0] at hhalf; norm_num at hhalf
    · change (1 / 2 : ℝ) * 1 ≤ t5StarDigraph.halfWeight t5StarWeight {1} at hhalf
      rw [hh1] at hhalf; norm_num at hhalf
    · change (1 / 2 + 1 / (2 * (5 : ℕ))) * 1 ≤ ∑ v ∈ t5StarDigraph.closedIn {2}, t5StarWeight v at hfull
      rw [hf2] at hfull; norm_num at hfull
    · change (1 / 2 + 1 / (2 * (5 : ℕ))) * 1 ≤ ∑ v ∈ t5StarDigraph.closedIn {3}, t5StarWeight v at hfull
      rw [hf3] at hfull; norm_num at hfull
    · change (1 / 2 + 1 / (2 * (5 : ℕ))) * 1 ≤ ∑ v ∈ t5StarDigraph.closedIn {4}, t5StarWeight v at hfull
      rw [hf4] at hfull; norm_num at hfull
  refine ⟨t5StarDigraph_isTournament, t5StarDigraph_isHAQT, t5StarDigraph_vecChiF_eq, hpos, hsum,
    ⟨{0}, t5Star_singleton_isQK 0, by rw [hsum, hf0, Fintype.card_fin]; norm_num⟩,
    ⟨{2}, t5Star_singleton_isQK 2, by rw [hsum, hh2]; norm_num⟩,
    fun ⟨Q, hQ, hf, hh⟩ => hno_indep ⟨Q, t5StarDigraph.nonempty_of_isQuasiKernel hQ, hQ.1, hf, hh⟩,
    hno_indep⟩

end HAQTWitnessSeparation

/-! ### Block 5C: Paper 2 Statement-Level Upgrades — Arbitrary Violating-Weight Anatomy,
Exact `C₃` Game Values & Limit, Directed-Cycle Blowup Family, & Explicit Lex-Maximizer King -/

section Paper2StatementUpgrades

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Upgraded Minimal-Counterexample Anatomy for ANY Violating Weight `f` (Induced-Subgraph Minimality):**
Given ANY finite nonempty digraph `D` whose every proper induced subdigraph satisfies
`HasHalfCovGe (1 / 2)` and ANY nonnegative weight `f : V → ℝ` strictly violating half-credit
(`∀ Q ∈ QK(D), h_f(Q) < (1 / 2) * ∑ f`), THAT EXACT weight `f` satisfies the strict entrywise
Collatz–Wielandt inequality `f v < ((adjMatrix D)ᵀ *ᵥ f) v` for every vertex `v`, and `D` is
strongly connected, kernel-free, of order `≥ 2`, with `(asymCov D).SinkFree`,
`1 < perronRoot (adjMatrix D)`, and acyclic in-degree-`1` locus `D[V_{1⁻}]`. -/
theorem minimal_halfCov_counterexample_anatomy_of_weight [Nonempty V] (D : Coverage.Digraph V)
    (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v)
    (hf_lt : ∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q < (1 / 2 : ℝ) * ∑ v : V, f v)
    (hind_half : ∀ W : Finset V, W.card < Fintype.card V → (D.induce W).HasHalfCovGe (1 / 2 : ℝ)) :
    D.IsStronglyConnected ∧
    (∀ K : Finset V, ¬ D.IsKernel K) ∧
    2 ≤ Fintype.card V ∧
    (asymCov D).SinkFree ∧
    1 < perronRoot (adjMatrix D) ∧
    (covToHR D).IsAcyclic (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) ∧
    (∀ v : V, f v < ((adjMatrix D)ᵀ *ᵥ f) v) := by
  have hfail : ¬ D.HasHalfCovGe (1 / 2 : ℝ) := by
    intro hcov
    obtain ⟨Q, hQ, hge⟩ := hcov f hf_nn
    linarith [hf_lt Q hQ]
  have hStrong : D.IsStronglyConnected := by
    by_contra hnot
    obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hnot
    have hC_half : (D.induce C).HasHalfCovGe (1 / 2 : ℝ) := hind_half C hClt
    have hR_half : ∀ X : Finset V, X ⊆ Finset.univ \ C → (D.induce X).HasHalfCovGe (1 / 2 : ℝ) := by
      intro X hX
      have hXlt : X.card < Fintype.card V := by
        have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ] at hle
        have hpos : 0 < C.card := hCne.card_pos
        omega
      exact hind_half X hXlt
    exact hfail (D.outClosed_condensation_halfCov hCout (by norm_num) hC_half hR_half)
  have hKerFree : ∀ K : Finset V, ¬ D.IsKernel K := fun K hK =>
    hfail fun g hg => ⟨K, D.isQuasiKernel_of_isKernel hK, halfWeight_ge_half_of_isKernel D hK hg⟩
  have hCard2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have h1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact hKerFree {v₀} ⟨D.isIndep_singleton v₀, by ext u; simp [Subsingleton.elim u v₀]⟩
  have hS_pos : 0 < ∑ v : V, f v := by
    have hnn : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf_nn v
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
      have hlt0 := hf_lt Q₀ hQ₀
      rw [← h0, mul_zero, Coverage.Digraph.halfWeight] at hlt0
      have h1 : 0 ≤ ∑ v ∈ D.inN Q₀, f v := Finset.sum_nonneg fun v _ => hf_nn v
      have h2 : 0 ≤ ∑ v ∈ Q₀, f v := Finset.sum_nonneg fun v _ => hf_nn v
      linarith
    · exact hpos
  have hExpand : ∀ v : V, (∃ r : V, D.adj v r ∧ ¬ D.adj r v) ∧ f v < ∑ u ∈ D.inN {v}, f u := by
    intro v
    let W : Finset V := Finset.univ \ D.closedIn {v}
    have hW_lt : W.card < Fintype.card V := by
      have hsub : W ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ W, fun heq =>
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ v)).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))⟩
      simpa using Finset.card_lt_card hsub
    obtain ⟨R, hR_qk, hR_cov⟩ := (D.hasHalfCovGe_induce_iff).mp (hind_half W hW_lt) f hf_nn
    have hpart : ∑ u ∈ W, f u + (f v + ∑ u ∈ D.inN {v}, f u) = ∑ u : V, f u := by
      have h1 : ∑ u ∈ D.closedIn {v}, f u = f v + ∑ u ∈ D.inN {v}, f u := by
        rw [D.sum_closedIn_of_isIndep (D.isIndep_singleton v), Finset.sum_singleton]
      have h2 : ∑ u ∈ D.closedIn {v}, f u + ∑ u ∈ W, f u = ∑ u : V, f u := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      linarith
    have hv_inR : v ∈ D.inN R := by
      by_contra hv_notR
      let Q : Finset V := insert v R
      have hv_not_memR : v ∉ R := fun hvR =>
        (Finset.mem_sdiff.mp (hR_qk.1 hvR)).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))
      have hQ_ind : D.IsIndep Q := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with hxv | hxR <;> rcases Finset.mem_insert.mp hy with hyv | hyR
        · exact D.loopless _ (hxv ▸ hyv ▸ hadj)
        · exact hv_notR ((D.mem_inN).mpr ⟨y, hyR, hxv ▸ hadj⟩)
        · exact (Finset.mem_sdiff.mp (hR_qk.1 hxR)).2
            ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, hyv ▸ hadj⟩))
        · exact hR_qk.2.1 x hxR y hyR hadj
      have hQ_qk : D.IsQuasiKernel Q := by
        refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
        by_cases huB : u ∈ D.closedIn {v}
        · exact D.subset_closedIn _ (D.closedIn_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v R)) huB)
        · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
          have hu2 := hR_qk.2.2 huW
          rw [Coverage.Digraph.mem_closedInOn] at hu2
          rcases hu2.1 with h1 | ⟨y, hy, huy⟩
          · rw [Coverage.Digraph.mem_closedInOn] at h1
            exact D.subset_closedIn _ (D.closedIn_mono (Finset.subset_insert v R) ((D.mem_closedIn).mpr h1.1))
          · rw [Coverage.Digraph.mem_closedInOn] at hy
            exact (D.mem_closedIn).mpr (Or.inr ⟨y, D.closedIn_mono (Finset.subset_insert v R) ((D.mem_closedIn).mpr hy.1), huy⟩)
      have hdisj_in : Disjoint (D.inN R ∩ W) (D.inN {v}) := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (D.inN_subset_closedIn {v} h2)
      have hsub_in : (D.inN R ∩ W) ∪ D.inN {v} ⊆ D.inN Q := Finset.union_subset
        (Finset.inter_subset_left.trans (D.inN_mono (Finset.subset_insert v R)))
        (D.inN_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v R)))
      have hsum_in : (∑ u ∈ D.inN R ∩ W, f u) + ∑ u ∈ D.inN {v}, f u ≤ ∑ u ∈ D.inN Q, f u := by
        rw [← Finset.sum_union hdisj_in]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => hf_nn u
      have hsum_Q : ∑ u ∈ Q, f u = f v + ∑ u ∈ R, f u := Finset.sum_insert hv_not_memR
      have hin_nn : 0 ≤ ∑ u ∈ D.inN {v}, f u := Finset.sum_nonneg fun u _ => hf_nn u
      have hQ_lt := hf_lt Q hQ_qk
      rw [Coverage.Digraph.halfWeight, hsum_Q] at hQ_lt
      linarith
    rcases (D.mem_inN).mp hv_inR with ⟨r, hrR, hvr⟩
    have hnr : ¬ D.adj r v := fun hrv =>
      (Finset.mem_sdiff.mp (hR_qk.1 hrR)).2 ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, hrv⟩))
    have hR_global : D.IsQuasiKernel R := by
      refine ⟨hR_qk.2.1, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
      by_cases huB : u ∈ D.closedIn {v}
      · rcases (D.mem_closedIn).mp huB with huv | ⟨w, hw, huw⟩
        · rw [Finset.mem_singleton.mp huv]
          exact D.subset_closedIn _ (D.inN_subset_closedIn R hv_inR)
        · rw [Finset.mem_singleton.mp hw] at huw
          exact (D.mem_closedIn).mpr (Or.inr ⟨v, D.inN_subset_closedIn R hv_inR, huw⟩)
      · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
        have hu2 := hR_qk.2.2 huW
        rw [Coverage.Digraph.mem_closedInOn] at hu2
        rcases hu2.1 with h1 | ⟨y, hy, huy⟩
        · rw [Coverage.Digraph.mem_closedInOn] at h1
          exact D.subset_closedIn _ ((D.mem_closedIn).mpr h1.1)
        · rw [Coverage.Digraph.mem_closedInOn] at hy
          exact (D.mem_closedIn).mpr (Or.inr ⟨y, (D.mem_closedIn).mpr hy.1, huy⟩)
    have hv_not_inW : v ∉ D.inN R ∩ W := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (D.subset_closedIn {v} (Finset.mem_singleton_self v))
    have hsub_inR : insert v (D.inN R ∩ W) ⊆ D.inN R :=
      Finset.insert_subset_iff.mpr ⟨hv_inR, Finset.inter_subset_left⟩
    have hsum_inR : f v + ∑ u ∈ D.inN R ∩ W, f u ≤ ∑ u ∈ D.inN R, f u := by
      rw [← Finset.sum_insert hv_not_inW]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_inR fun u _ _ => hf_nn u
    have hR_lt := hf_lt R hR_global
    rw [Coverage.Digraph.halfWeight] at hR_lt
    exact ⟨⟨r, hvr, hnr⟩, by linarith⟩
  have hAsymSF : (asymCov D).SinkFree := fun v => (hExpand v).1
  have hCW : ∀ v : V, f v < ((adjMatrix D)ᵀ *ᵥ f) v := fun v => by
    have hsum_eq : ((adjMatrix D)ᵀ *ᵥ f) v = ∑ u ∈ D.inN {v}, f u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjMatrix]
      have hin : D.inN {v} = Finset.univ.filter (fun u => D.adj u v) := by
        ext u; simp [Coverage.Digraph.mem_inN]
      rw [hin, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hsum_eq]; exact (hExpand v).2
  have hPerron : 1 < perronRoot (adjMatrix D) := by
    have hIrr : IsIrreducible (adjMatrix D) :=
      (isStronglyConnected_iff_isIrreducible_adjMatrix D hCard2).mp hStrong
    have hf_pos : ∃ v : V, 0 < f v := by
      by_contra hno; push Not at hno
      have h0 : ∑ v : V, f v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hno v) (hf_nn v)
      linarith
    exact one_lt_perronRoot_of_strict_transpose_growth hIrr hf_nn hf_pos hCW
  have hV1_acyc : (covToHR D).IsAcyclic (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) := by
    let V1 : Finset V := Finset.univ.filter fun v : V => (D.inN {v}).card = 1
    have hstep_dec : ∀ {a b : V}, (covToHR D).stepIn V1 a b → f b < f a := by
      rintro a b ⟨_, hb1, hab⟩
      have hcard1 : (D.inN {b}).card = 1 := (Finset.mem_filter.mp hb1).2
      have ha_in : a ∈ D.inN {b} := (D.mem_inN).mpr ⟨b, Finset.mem_singleton_self b, hab⟩
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have hau : a = u := Finset.mem_singleton.mp (hu_eq ▸ ha_in)
      have hlt := (hExpand b).2
      rw [hu_eq, Finset.sum_singleton, ← hau] at hlt
      exact hlt
    have htrans_dec : ∀ {a b : V}, Relation.TransGen ((covToHR D).stepIn V1) a b → f b < f a := by
      intro a b h
      induction h with
      | single hab => exact hstep_dec hab
      | tail _ hbc ih => exact (hstep_dec hbc).trans ih
    intro v hv
    exact lt_irrefl (f v) (htrans_dec hv)
  exact ⟨hStrong, hKerFree, hCard2, hAsymSF, hPerron, hV1_acyc, hCW⟩

/-- **Full Minimum-Order Counterexample Anatomy for ANY Given Violating Weight `f`:**
Strengthens `minimal_halfCov_counterexample_anatomy` to quantify over any given violating weight
`f`, retaining `D.IsPrime` alongside `∀ v, f v < ((adjMatrix D)ᵀ *ᵥ f) v`. -/
theorem minimal_halfCov_counterexample_anatomy_for_given_weight [Nonempty V] (D : Coverage.Digraph V)
    (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v)
    (hf_lt : ∀ Q : Finset V, D.IsQuasiKernel Q → D.halfWeight f Q < (1 / 2 : ℝ) * ∑ v : V, f v)
    (hmin : ∀ (m : ℕ), m < Fintype.card V → ∀ (G : Coverage.Digraph (Fin m)),
      G.HasHalfCovGe (1 / 2 : ℝ)) :
    D.IsStronglyConnected ∧
    D.IsPrime ∧
    (∀ K : Finset V, ¬ D.IsKernel K) ∧
    2 ≤ Fintype.card V ∧
    (asymCov D).SinkFree ∧
    1 < perronRoot (adjMatrix D) ∧
    (covToHR D).IsAcyclic (Finset.univ.filter fun v : V => (D.inN {v}).card = 1) ∧
    (∀ v : V, f v < ((adjMatrix D)ᵀ *ᵥ f) v) := by
  have hfail : ¬ D.HasHalfCovGe (1 / 2 : ℝ) := fun hcov => by
    obtain ⟨Q, hQ, hge⟩ := hcov f hf_nn
    linarith [hf_lt Q hQ]
  have hPrime := (minimal_halfCov_counterexample_anatomy D hfail hmin).2.1
  have hind : ∀ W : Finset V, W.card < Fintype.card V → (D.induce W).HasHalfCovGe (1 / 2 : ℝ) := by
    intro W hWlt
    let eW : Fin W.card ≃ {v : V // v ∈ W} := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    exact ((D.induce W).comap_hasHalfCovGe eW).mp (hmin W.card hWlt ((D.induce W).comap eW))
  obtain ⟨hStrong, hKer, hCard2, hAsym, hPer, hV1, hCW⟩ :=
    minimal_halfCov_counterexample_anatomy_of_weight D f hf_nn hf_lt hind
  exact ⟨hStrong, hPrime, hKer, hCard2, hAsym, hPer, hV1, hCW⟩

/-- **Exact Game Values & Asymptotic Scalar Limit on Oriented `C₃`:**
Completes `snc_witness_separation_C3` with:
1. Exact half-credit game value `orientedC3.gammaHalfCov = 1 / 2` (upper bound from uniform `f ≡ 1/3`),
2. Exact full-credit game value `orientedC3.gammaCov = 2 / 3`,
3. Exact fractional dichromatic number `orientedC3.vecChiF = 3 / 2`, and
4. Explicit scalar limit `lim_{M → ∞} h_{f_M}({2}) = 0`: for every `ε > 0` there exists `M₀ > 1`
   such that `∀ M ≥ M₀`, `orientedC3.halfWeight (f_M) {2} < ε`. -/
theorem orientedC3_exact_invariants_and_limit :
    orientedC3.gammaHalfCov = 1 / 2 ∧
    orientedC3.gammaCov = 2 / 3 ∧
    orientedC3.vecChiF = 3 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      let Z : ℝ := M ^ 2 + M + 1
      let f : Fin 3 → ℝ := fun i => if i = 0 then M ^ 2 / Z else if i = 1 then 1 / Z else M / Z
      orientedC3.halfWeight f {2} < ε := by
  have hTour : orientedC3.IsTournament := fun u v huv => by
    fin_cases u <;> fin_cases v <;> simp_all [orientedC3]
  have hqk_sing : ∀ Q : Finset (Fin 3), orientedC3.IsQuasiKernel Q → ∃ v : Fin 3, Q = {v} := fun Q hQ => by
    have h1 : Q.card = 1 :=
      le_antisymm (orientedC3.semicomplete_indep_card_le_one hTour.isSemicomplete hQ.1)
        (orientedC3.nonempty_of_isQuasiKernel hQ).card_pos
    exact Finset.card_eq_one.mp h1
  have hin_card : ∀ v : Fin 3, (orientedC3.inN {v}).card = 1 := fun v => by
    have hin : ∀ x : Fin 3, (orientedC3.inN {x}) = {⟨(x.val + 2) % 3, by omega⟩} := fun x => by
      ext u; fin_cases x <;> fin_cases u <;> simp [Coverage.Digraph.mem_inN, orientedC3]
    rw [hin v, Finset.card_singleton]
  have hcl_card : ∀ v : Fin 3, (orientedC3.closedIn {v}).card = 2 := fun v => by
    have hdisj := orientedC3.disjoint_inN_of_isIndep (orientedC3.isIndep_singleton v)
    rw [Coverage.Digraph.closedIn, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hin_card v]
  have hgam_half : orientedC3.gammaHalfCov = 1 / 2 := by
    apply le_antisymm
    · have hhas : orientedC3.HasHalfCovGe orientedC3.gammaHalfCov :=
        (orientedC3.hasHalfCovGe_iff_le_gammaHalfCov _).mpr le_rfl
      obtain ⟨Q, hQ, hcov⟩ := hhas (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      obtain ⟨v, rfl⟩ := hqk_sing Q hQ
      rw [Coverage.Digraph.halfWeight] at hcov
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hin_card v, Finset.card_singleton] at hcov
      norm_num at hcov
      linarith
    · exact (orientedC3.hasHalfCovGe_iff_le_gammaHalfCov (1 / 2)).mp
        (orientedC3.haqt_greedy_king_halfCov hTour.isSemicomplete.isQuasiTransitive.isHAQT)
  have hgam_full : orientedC3.gammaCov = 2 / 3 := by
    apply le_antisymm
    · have hhas : orientedC3.HasCovGe orientedC3.gammaCov :=
        (orientedC3.hasCovGe_iff_le_gammaCov _).mpr le_rfl
      obtain ⟨Q, hQ, hcov⟩ := hhas (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      obtain ⟨v, rfl⟩ := hqk_sing Q hQ
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hcl_card v] at hcov
      norm_num at hcov
      linarith
    · have hhaqt := orientedC3.haqt_greedy_king_cov hTour.isSemicomplete.isQuasiTransitive.isHAQT
      simp only [Fintype.card_fin] at hhaqt
      norm_num at hhaqt
      exact (orientedC3.hasCovGe_iff_le_gammaCov (2 / 3)).mp hhaqt
  have hchi : orientedC3.vecChiF = 3 / 2 := by
    have heq : orientedC3 = Coverage.Digraph.dirCycle 3 := by
      apply Coverage.Digraph.ext; intro u v; simp [orientedC3, Coverage.Digraph.dirCycle]
    rw [heq, Coverage.Digraph.dirCycle_vecChiF_eq (by omega)]
    norm_num
  refine ⟨hgam_half, hgam_full, hchi, fun ε hε => ?_⟩
  refine ⟨max 2 (2 / ε), by exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), fun M hM => ?_⟩
  have hM2 : (2 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hMε : 2 / ε ≤ M := (le_max_right _ _).trans hM
  have hM1 : (1 : ℝ) < M := by linarith
  have hhw := (snc_witness_separation_C3 M hM1).2.2.2.2.2.2.2.2.1
  dsimp only
  rw [hhw]
  have hZpos : (0 : ℝ) < M ^ 2 + M + 1 := by nlinarith
  rw [div_lt_iff₀ hZpos]
  have h2le : 2 ≤ M * ε := (div_le_iff₀ hε).mp hMε
  nlinarith

/-- **Paper 2 Directed-Cycle Blowup `vecChiF` & Unified `ES-QK` Master Theorem:**
For any `k ≥ 2`, any nonempty fibers `H : ∀ i : Fin k, Coverage.Digraph (α i)`, and any sink-free
spanning subdigraph `D` with `D.asym ⊆ C_k[H]`, setting
`T = max (max_i vecChiF(H_i), (∑_i vecChiF(H_i)) / (k - 1))`:
1. Exact blowup invariant: `((dirCycle k).lex H).vecChiF = T`;
2. Spanning subdigraph bound: `D.asym.vecChiF ≤ T`, `D.HasCovGe (1 / T)`, `1 / T ≤ D.gammaCov`;
3. When `∀ i, (H i).vecChiF ≤ 2` and `∑ i, (H i).vecChiF ≤ 2 * (k - 1)`, exact `ES-QK` holds:
   `D.HasCovGe (1 / 2)`, `1 / 2 ≤ D.gammaCov`, and `2 * D.q2 ≤ |V(D)|`! -/
theorem paper2_dirCycle_blowup_es_qk_master {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i : Fin k, Coverage.Digraph (α i))
    (D : Coverage.Digraph (Σ i : Fin k, α i))
    (hsf : D.SinkFree)
    (hsub : ∀ x y, D.asym.adj x y → ((Coverage.Digraph.dirCycle k).lex H).adj x y) :
    let T : ℝ := max (Finset.univ.sup' (Coverage.Digraph.univ_fin_nonempty hk) (fun i => (H i).vecChiF))
      ((∑ i : Fin k, (H i).vecChiF) / ((k : ℝ) - 1))
    ((Coverage.Digraph.dirCycle k).lex H).vecChiF = T ∧
    D.asym.vecChiF ≤ T ∧
    D.HasCovGe (1 / T) ∧
    1 / T ≤ D.gammaCov ∧
    ((∀ i : Fin k, (H i).vecChiF ≤ 2) →
      (∑ i : Fin k, (H i).vecChiF ≤ 2 * ((k : ℝ) - 1)) →
      D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧
        2 * D.q2 ≤ Fintype.card (Σ i : Fin k, α i)) := by
  intro T
  have hcov := es_qk_cov_of_asym_subdigraph_dirCycle_lex hk H D hsub
  exact ⟨Coverage.Digraph.dirCycle_lex_vecChiF_eq hk H, hcov.1, hcov.2.1, hcov.2.2,
    fun hfib hsum => es_qk_of_asym_subdigraph_dirCycle_lex hk H D hsf hsub hfib hsum⟩

/-- Fiber type constructor for one step of the iterated `C₃[1, ·, 1]` blowup. -/
def IterC3Step (α : Type) : Fin 3 → Type
  | ⟨0, _⟩ => Fin 1
  | ⟨1, _⟩ => α
  | ⟨2, _⟩ => Fin 1

instance instFintypeIterC3Step (α : Type) [Fintype α] : ∀ i : Fin 3, Fintype (IterC3Step α i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype α)
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 1))

instance instDecidableEqIterC3Step (α : Type) [DecidableEq α] :
    ∀ i : Fin 3, DecidableEq (IterC3Step α i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq α)
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 1))

instance instNonemptyIterC3Step (α : Type) [Nonempty α] :
    ∀ i : Fin 3, Nonempty (IterC3Step α i)
  | ⟨0, _⟩ => ⟨(0 : Fin 1)⟩
  | ⟨1, _⟩ => inferInstanceAs (Nonempty α)
  | ⟨2, _⟩ => ⟨(0 : Fin 1)⟩

private def iterC3StepDigraph {α : Type} (D : Coverage.Digraph α) :
    ∀ i : Fin 3, Coverage.Digraph (IterC3Step α i)
  | ⟨0, _⟩ => Coverage.Digraph.empty (Fin 1)
  | ⟨1, _⟩ => D
  | ⟨2, _⟩ => Coverage.Digraph.empty (Fin 1)

/-- Recursive vertex type for the infinite iterated `C₃`-blowup tournament family
`T_{2j+1}^*`: `IterC3Vert 0 = Fin 1`, `IterC3Vert (j + 1) = Σ i : Fin 3, IterC3Step (IterC3Vert j) i`. -/
def IterC3Vert : ℕ → Type
  | 0 => Fin 1
  | j + 1 => Σ i : Fin 3, IterC3Step (IterC3Vert j) i

instance instFintypeIterC3Vert : ∀ j : ℕ, Fintype (IterC3Vert j)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | j + 1 =>
    letI := instFintypeIterC3Vert j
    inferInstanceAs (Fintype (Σ i : Fin 3, IterC3Step (IterC3Vert j) i))

instance instDecidableEqIterC3Vert : ∀ j : ℕ, DecidableEq (IterC3Vert j)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | j + 1 =>
    letI := instDecidableEqIterC3Vert j
    inferInstanceAs (DecidableEq (Σ i : Fin 3, IterC3Step (IterC3Vert j) i))

instance instNonemptyIterC3Vert : ∀ j : ℕ, Nonempty (IterC3Vert j)
  | 0 => ⟨(0 : Fin 1)⟩
  | _ + 1 => ⟨⟨(0 : Fin 3), (0 : Fin 1)⟩⟩

/-- Infinite iterated `C₃[1, ·, 1]` tournament family (`j = 0`: `K₁`; `j = 1`: `C₃`;
`j = 2`: `T₅* = C₃[1, C₃, 1]`; general `j`: order `2j + 1` with `vecChiF = 2 - 2^{-j} < 2`). -/
def iterC3Digraph : ∀ j : ℕ, Coverage.Digraph (IterC3Vert j)
  | 0 => Coverage.Digraph.empty (Fin 1)
  | j + 1 => (Coverage.Digraph.dirCycle 3).lex (iterC3StepDigraph (iterC3Digraph j))

lemma iterC3Vert_card (j : ℕ) : Fintype.card (IterC3Vert j) = 2 * j + 1 := by
  induction j with
  | zero => exact Fintype.card_fin 1
  | succ j ih =>
    change Fintype.card (Σ i : Fin 3, IterC3Step (IterC3Vert j) i) = 2 * (j + 1) + 1
    rw [Fintype.card_sigma, Fin.sum_univ_three]
    change Fintype.card (Fin 1) + Fintype.card (IterC3Vert j) + Fintype.card (Fin 1) =
      2 * (j + 1) + 1
    rw [Fintype.card_fin, ih]
    omega

private lemma empty_fin1_vecChiF : (Coverage.Digraph.empty (Fin 1)).vecChiF = 1 := by
  apply le_antisymm
  · rw [← (Coverage.Digraph.empty (Fin 1)).hasFracAcyclicCover_iff_vecChiF_le]
    let w : Finset (Fin 1) → ℝ := fun S => if S = Finset.univ then 1 else 0
    refine ⟨w, fun S => by dsimp only [w]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro S _ v _ htr
      have hfalse : ∀ a b : Fin 1,
          Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (Coverage.Digraph.empty (Fin 1)).adj x y) a b →
            False := fun a b h => by
        induction h with
        | single hab => exact hab.2.2
        | tail _ _ ih => exact ih
      exact hfalse v v htr
    · dsimp only [w]; rw [Finset.sum_ite_eq']; simp
    · intro v
      have hmem : (Finset.univ : Finset (Fin 1)) ∈ Finset.univ.filter (fun S : Finset (Fin 1) => v ∈ S) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ v⟩
      calc (1 : ℝ) = w Finset.univ := by simp [w]
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 1) => v ∈ S), w S :=
          Finset.single_le_sum (f := w) (fun S _ => by dsimp only [w]; split_ifs <;> norm_num) hmem
  · exact (Coverage.Digraph.empty (Fin 1)).one_le_vecChiF

/-- **Infinite Sharp Blowup Family (`t_j = 2 - 2^{-j} < 2` on `2j + 1` Vertices):**
Every iterated `C₃`-blowup `iterC3Digraph j` has order `2j + 1`, exact fractional dichromatic
number `vecChiF = 2 - (1 / 2)^j < 2`, and (for `j ≥ 1`) satisfies `ES-QK`
(`HasCovGe (1 / 2)` and `2 * q₂ ≤ 2j + 1`). -/
theorem iterC3Blowup_vecChiF_eq (j : ℕ) :
    Fintype.card (IterC3Vert j) = 2 * j + 1 ∧
    (iterC3Digraph j).vecChiF = 2 - (1 / 2 : ℝ) ^ j ∧
    (iterC3Digraph j).vecChiF < 2 ∧
    (1 ≤ j → (iterC3Digraph j).HasCovGe (1 / 2 : ℝ) ∧
      2 * (iterC3Digraph j).q2 ≤ Fintype.card (IterC3Vert j)) := by
  have hvec : ∀ m : ℕ, (iterC3Digraph m).vecChiF = 2 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      change (Coverage.Digraph.empty (Fin 1)).vecChiF = 2 - (1 / 2 : ℝ) ^ 0
      rw [empty_fin1_vecChiF]; norm_num
    | succ m ih =>
      let H := iterC3StepDigraph (iterC3Digraph m)
      have hH0 : (H 0).vecChiF = 1 := empty_fin1_vecChiF
      have hH1 : (H 1).vecChiF = 2 - (1 / 2 : ℝ) ^ m := ih
      have hH2 : (H 2).vecChiF = 1 := empty_fin1_vecChiF
      have hchi := Coverage.Digraph.dirCycle_lex_vecChiF_eq (k := 3) (by omega) H
      change ((Coverage.Digraph.dirCycle 3).lex H).vecChiF = 2 - (1 / 2 : ℝ) ^ (m + 1)
      rw [hchi]
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      have hsum : ∑ i : Fin 3, (H i).vecChiF = 4 - (1 / 2 : ℝ) ^ m := by
        rw [Fin.sum_univ_three, hH0, hH1, hH2]; ring
      have hsup : Finset.univ.sup' (Coverage.Digraph.univ_fin_nonempty (k := 3) (by omega))
          (fun i : Fin 3 => (H i).vecChiF) = 2 - (1 / 2 : ℝ) ^ m := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ => ?_
          fin_cases i
          · change (H 0).vecChiF ≤ _; rw [hH0]; linarith
          · change (H 1).vecChiF ≤ _; rw [hH1]
          · change (H 2).vecChiF ≤ _; rw [hH2]; linarith
        · rw [← hH1]
          exact Finset.le_sup' (fun i : Fin 3 => (H i).vecChiF) (Finset.mem_univ 1)
      rw [hsum, hsup, max_eq_right]
      · rw [pow_succ]; norm_num; ring
      · norm_num; linarith
  have hval := hvec j
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  refine ⟨iterC3Vert_card j, hval, by linarith, fun hj1 => ?_⟩
  cases j with
  | zero => omega
  | succ m =>
    have hsf : (iterC3Digraph (m + 1)).SinkFree := by
      rintro ⟨i, _⟩
      obtain ⟨i', hii'⟩ := Coverage.Digraph.dirCycle_sinkFree (k := 3) (by omega) i
      exact ⟨⟨i', Classical.arbitrary _⟩, Or.inl hii'⟩
    have hes := es_qk_of_vecChiF_le_two (iterC3Digraph (m + 1)) hsf (by linarith)
    exact ⟨hes.1, hes.2.2⟩

/-- **Explicit Lexicographic-Maximizer Weighted Absorbing King Theorem (Paper 2 Upgrade):**
For ANY finite nonempty tournament `D`, ANY nonnegative probability weight `f` on `V`, and
**ANY** vertex `q : V` lexicographically maximizing `(∑ u ∈ D.closedIn {v}, f u, (D.inN {v}).card)`:
1. `q` is an absorbing king of `D` (`D.IsKing q`),
2. `(1 / 2) + (1 / 2) * ∑ v, (f v)^2 ≤ ∑ u ∈ D.closedIn {q}, f u`, and
3. Strictly `(1 / 2) < ∑ u ∈ D.closedIn {q}, f u`! -/
theorem tournament_lex_maximizer_weighted_absorbing_king [Nonempty V] (D : Coverage.Digraph V)
    (hT : D.IsTournament) (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v) (hf_sum : ∑ v : V, f v = 1)
    {q : V}
    (hlex : ∀ v : V,
      (∑ u ∈ D.closedIn {v}, f u) < (∑ u ∈ D.closedIn {q}, f u) ∨
      ((∑ u ∈ D.closedIn {v}, f u) = (∑ u ∈ D.closedIn {q}, f u) ∧
        (D.inN {v}).card ≤ (D.inN {q}).card)) :
    D.IsKing q ∧
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ v : V, (f v) ^ 2) ≤ ∑ u ∈ D.closedIn {q}, f u ∧
    (1 / 2 : ℝ) < ∑ u ∈ D.closedIn {q}, f u := by
  have hking : D.IsKing q := by
    refine ⟨D.isIndep_singleton q, ?_⟩
    ext y
    refine ⟨fun _ => Finset.mem_univ y, fun _ => ?_⟩
    by_contra hy_not
    have hy_not_cl : y ∉ D.closedIn {q} := fun h => hy_not (D.subset_closedIn _ h)
    have hy_ne_q : y ≠ q := fun h => hy_not_cl (by simp [h])
    have hnot_yq : ¬ D.adj y q := fun h =>
      hy_not_cl ((D.mem_closedIn).mpr (Or.inr ⟨q, Finset.mem_singleton_self q, h⟩))
    have hqy : D.adj q y := (hT y q hy_ne_q).elim (fun h => False.elim (hnot_yq h.1)) (fun h => h.1)
    have hsub_in : D.inN {q} ⊆ D.inN {y} := by
      intro x hx
      rcases (D.mem_inN).mp hx with ⟨z, hz, hxz⟩
      rw [Finset.mem_singleton.mp hz] at hxz
      have hxy_ne : x ≠ y := fun h => hy_not_cl (h ▸ (D.mem_closedIn).mpr
        (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩))
      have hnot_yx : ¬ D.adj y x := fun hyx => hy_not ((D.mem_closedIn).mpr
        (Or.inr ⟨x, (D.mem_closedIn).mpr
          (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩), hyx⟩))
      exact (D.mem_inN).mpr
        ⟨y, Finset.mem_singleton_self y,
          (hT y x hxy_ne.symm).elim (fun h => False.elim (hnot_yx h.1)) (fun h => h.1)⟩
    have hq_in_y : q ∈ D.inN {y} := (D.mem_inN).mpr ⟨y, Finset.mem_singleton_self y, hqy⟩
    have hq_not_in_q : q ∉ D.inN {q} := by simp [D.loopless q]
    have hdeg_lt : (D.inN {q}).card < (D.inN {y}).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_in, fun h => hq_not_in_q (h ▸ hq_in_y)⟩)
    have hcl_sub : D.closedIn {q} ⊆ D.closedIn {y} := fun x hx => by
      rcases (D.mem_closedIn).mp hx with hx_eq | ⟨z, hz, hxz⟩
      · rw [Finset.mem_singleton.mp hx_eq]
        exact (D.mem_closedIn).mpr (Or.inr ⟨y, Finset.mem_singleton_self y, hqy⟩)
      · rw [Finset.mem_singleton.mp hz] at hxz
        exact D.inN_subset_closedIn {y}
          (hsub_in ((D.mem_inN).mpr ⟨q, Finset.mem_singleton_self q, hxz⟩))
    have hf_le : ∑ u ∈ D.closedIn {q}, f u ≤ ∑ u ∈ D.closedIn {y}, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg hcl_sub fun u _ _ => hf_nn u
    rcases hlex y with hlt | ⟨_, hgle⟩
    · linarith
    · omega
  have hpart : ∀ v : V,
      ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u = 1 - ∑ u ∈ D.closedIn {v}, f u := by
    intro v
    have hunion : D.closedIn {v} ∪ (D.outN {v} \ D.closedIn {v}) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hu : u ∈ D.closedIn {v}
      · exact Or.inl hu
      · right
        refine ⟨?_, hu⟩
        have huv : u ≠ v := fun h => hu (by simp [h])
        have hnot : ¬ D.adj u v := fun h =>
          hu ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, h⟩))
        exact (D.mem_outN).mpr
          ⟨v, Finset.mem_singleton_self v,
            (hT u v huv).elim (fun h => False.elim (hnot h.1)) (fun h => h.1)⟩
    have hdisj_co : Disjoint (D.closedIn {v}) (D.outN {v} \ D.closedIn {v}) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsum := Finset.sum_union hdisj_co (f := f)
    rw [hunion, hf_sum] at hsum
    linarith
  have hid := D.weighted_anchor_identity f
  have hdig0 : ∑ v : V, ∑ u : V, (if D.adj u v ∧ D.adj v u then f v * f u else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
      have : ¬ (D.adj u v ∧ D.adj v u) := fun ⟨h1, h2⟩ =>
        (hT u v (fun h => D.loopless u (h ▸ h1))).elim (fun h => h.2 h2) (fun h => h.2 h1)
      simp [this]
  rw [hdig0, add_zero] at hid
  have hbound : ∑ v : V, (f v) ^ 2 ≤ 2 * (∑ u ∈ D.closedIn {q}, f u) - 1 := by
    have hstep : ∀ v : V,
        f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) ≤
          f v * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) := by
      intro v
      rw [hpart v]
      have hmax_v : ∑ u ∈ D.closedIn {v}, f u ≤ ∑ u ∈ D.closedIn {q}, f u := by
        rcases hlex v with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact mul_le_mul_of_nonneg_left (by linarith) (hf_nn v)
    calc ∑ v : V, (f v) ^ 2
        = ∑ v : V, f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) := hid.symm
      _ ≤ ∑ v : V, f v * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) :=
          Finset.sum_le_sum fun v _ => hstep v
      _ = (∑ v : V, f v) * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ u ∈ D.closedIn {q}, f u) - 1 := by rw [hf_sum, one_mul]
  have hsq_pos : 0 < ∑ v : V, (f v) ^ 2 := by
    have hex_pos : ∃ v : V, 0 < f v := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ v : V, f v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hnone v) (hf_nn v)
      linarith
    rcases hex_pos with ⟨v₀, hv₀⟩
    exact Finset.sum_pos' (fun v _ => sq_nonneg (f v)) ⟨v₀, Finset.mem_univ v₀, by positivity⟩
  exact ⟨hking, by linarith, by linarith⟩

/-- **Explicit Lexicographic-Maximizer Half-Credit King Theorem (Semicomplete Digraphs):**
For ANY finite nonempty semicomplete digraph `D`, ANY nonnegative weight `f`, and ANY vertex `q`
lexicographically maximizing `(D.deltaHalf Finset.univ f v, (D.closedInPtOn Finset.univ v).card)`,
`q` is an absorbing king achieving `h_f({q}) ≥ (1 / 2) * ∑ v, f v`. -/
theorem semicomplete_lex_maximizer_half_king [Nonempty V] (D : Coverage.Digraph V)
    (hSemi : D.IsSemicomplete) (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v)
    {q : V}
    (hlex : ∀ w : V, D.deltaHalf Finset.univ f w < D.deltaHalf Finset.univ f q ∨
      (D.deltaHalf Finset.univ f w = D.deltaHalf Finset.univ f q ∧
        (D.closedInPtOn Finset.univ w).card ≤ (D.closedInPtOn Finset.univ q).card)) :
    D.IsKing q ∧ (1 / 2 : ℝ) * (∑ v : V, f v) ≤ D.halfWeight f {q} := by
  have hking : D.IsKing q := by
    refine ⟨D.isIndep_singleton q, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    by_cases huq : u = q
    · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_singleton.mpr huq))
    · by_cases huq_adj : D.adj u q
      · exact D.subset_closedIn _ ((D.mem_closedIn).mpr (Or.inr ⟨q, Finset.mem_singleton_self q, huq_adj⟩))
      · have hqu_adj : D.adj q u := (hSemi u q huq).resolve_left huq_adj
        exact haqt_lex_max_asymOut_in_twoBall D hSemi.isQuasiTransitive.isHAQT hf_nn hlex
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hqu_adj, huq_adj⟩)
  have hmax : ∀ w : V, D.deltaHalf Finset.univ f w ≤ D.deltaHalf Finset.univ f q := fun w => by
    rcases hlex w with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hsum_nn : 0 ≤ ∑ u : V, f u * D.deltaHalf Finset.univ f u := by
    rw [D.sum_mul_deltaHalf_eq_digons]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_)
    split_ifs
    · exact mul_nonneg (hf_nn u) (hf_nn w)
    · exact le_rfl
  have hsum_le : ∑ u : V, f u * D.deltaHalf Finset.univ f u ≤
      (∑ u : V, f u) * D.deltaHalf Finset.univ f q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmax u) (hf_nn u)
  have hcu_univ : D.closedUndirOn Finset.univ q = Finset.univ := by
    ext u; simp only [Coverage.Digraph.closedUndirOn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : u = q
    · exact Or.inl h
    · exact Or.inr (hSemi u q h)
  have hin_eq : D.inOn Finset.univ q = D.inN {q} := by
    ext u; simp [Coverage.Digraph.inOn, Coverage.Digraph.mem_inN]
  have hstep := D.inOn_add_half_eq Finset.univ f (Finset.mem_univ q)
  rw [hcu_univ, hin_eq] at hstep
  have htot_nn : 0 ≤ ∑ u : V, f u := Finset.sum_nonneg fun u _ => hf_nn u
  rcases eq_or_lt_of_le htot_nn with h0 | hpos
  · refine ⟨hking, ?_⟩
    rw [← h0, mul_zero, Coverage.Digraph.halfWeight]
    have h1 : 0 ≤ ∑ u ∈ D.inN {q}, f u := Finset.sum_nonneg fun u _ => hf_nn u
    have h2 : 0 ≤ ∑ u ∈ ({q} : Finset V), f u := Finset.sum_nonneg fun u _ => hf_nn u
    linarith
  · have hdh_nn : 0 ≤ D.deltaHalf Finset.univ f q := by nlinarith
    refine ⟨hking, ?_⟩
    rw [Coverage.Digraph.halfWeight, Finset.sum_singleton]
    linarith

end Paper2StatementUpgrades

/-! ### Block 5D: Singer Projective-Plane Independent-Set & QK Bound `≤ (q + 1)√q - q` -/

section SingerSqrtIndepBound

/-- **Singer Projective-Plane Independent-Set Bound (`≤ (q + 1)√q - q`):**
Instantiating `DATG.Core.DPCG.SimpleDigraph.projective_indep_bound` on Paper 2's oriented Singer
difference-set digraph `Sin(q)`: EVERY independent set `S` satisfies both
`(|S| + q)^2 ≤ (q + 1)^2 * q` and `|S| ≤ (q + 1) * √q - q`. -/
theorem singer_indep_sqrt_bound {q : ℕ} {S' : Finset (ZMod (q ^ 2 + q + 1))}
    (hS' : IsOrientedSingerDiffSet q S') {S : Finset (ZMod (q ^ 2 + q + 1))}
    (hS : (singerDigraph S' hS'.2.1).IsIndep S) :
    (S.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
    (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let D := singerDigraph S' hS'.2.1
  have hcard : Fintype.card (ZMod (q ^ 2 + q + 1)) = q ^ 2 + q + 1 := ZMod.card _
  have hdeg : ∀ u : ZMod (q ^ 2 + q + 1),
      (Finset.univ.filter fun w => (covToDPCG D).adj w u).card = q + 1 := fun u => by
    have heq : (Finset.univ.filter fun w => (covToDPCG D).adj w u) = D.inN {u} := by
      ext w
      rw [Finset.mem_filter, Coverage.Digraph.mem_inN]
      simp [covToDPCG]
    rw [heq]
    exact singer_inDeg hS' u
  have hinter : ∀ u v : ZMod (q ^ 2 + q + 1), u ≠ v →
      (Finset.univ.filter fun w => (covToDPCG D).adj w u ∧ (covToDPCG D).adj w v).card ≤ 1 := by
    intro u v huv
    have heq : (Finset.univ.filter fun w => (covToDPCG D).adj w u ∧ (covToDPCG D).adj w v) =
        D.inN {u} ∩ D.inN {v} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_inter, Coverage.Digraph.mem_inN, Coverage.Digraph.mem_inN]
      simp [covToDPCG]
    rw [heq]
    exact (singer_inter_inN_card hS' huv).le
  exact (covToDPCG D).projective_indep_bound hcard hdeg hinter hS

/-- **Singer Projective-Plane Quasi-Kernel Bound (`|Q| ≤ (q + 1)√q - q` for ALL QKs):**
Every quasi-kernel `Q` of `Sin(q)` (and hence `q₂(Sin(q))`) satisfies
`(|Q| + q)^2 ≤ (q + 1)^2 * q` and `|Q| ≤ (q + 1) * √q - q` — an explicit `O(q^{3/2})` bound on
every QK despite `vecChiF(Sin(q)) > √q / 2`. -/
theorem singer_qk_sqrt_bound {q : ℕ} {S' : Finset (ZMod (q ^ 2 + q + 1))}
    (hS' : IsOrientedSingerDiffSet q S') :
    (∀ Q : Finset (ZMod (q ^ 2 + q + 1)), (singerDigraph S' hS'.2.1).IsQuasiKernel Q →
      (Q.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
      (Q.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) ∧
    (((singerDigraph S' hS'.2.1).q2 : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) := by
  have : NeZero (q ^ 2 + q + 1) := ⟨ne_of_gt (singer_n_pos q)⟩
  let D := singerDigraph S' hS'.2.1
  have hQ_all : ∀ Q : Finset (ZMod (q ^ 2 + q + 1)), D.IsQuasiKernel Q →
      (Q.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
      (Q.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) := fun Q hQ =>
    singer_indep_sqrt_bound hS' hQ.1
  obtain ⟨Q₀, hQ₀, hQ₀c⟩ := D.exists_isQuasiKernel_card_eq_q2
  exact ⟨hQ_all, hQ₀c ▸ (hQ_all Q₀ hQ₀).2⟩

/-- Complete all-prime-power Singer theorem augmented with the projective-incidence
`(q + 1)√q - q` bound on every independent set and quasi-kernel. -/
theorem singer_prime_power_complete_with_sqrt_indep_bound (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    let q := p ^ r
    ∃ (S' : Finset (ZMod (q ^ 2 + q + 1))) (hS' : IsOrientedSingerDiffSet q S'),
      let D := singerDigraph S' hS'.2.1
      IsOriented D ∧
      (∀ x, (D.outN {x}).card = q + 1) ∧
      (∀ x, (D.inN {x}).card = q + 1) ∧
      D.IsStronglyConnected ∧
      D.IsPrime ∧
      (∀ e : Fin (q ^ 2 + q + 1) ≃ ZMod (q ^ 2 + q + 1), ¬ (D.comap e).IsRound) ∧
      (3 ≤ q → 2 ≤ D.q2) ∧
      D.HasHalfCovGe (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ D.gammaHalfCov ∧
      (∀ θ : ℝ, (covToHR D).HasFracAcyclicCover θ → Real.sqrt (q : ℝ) / 2 < θ) ∧
      (∀ S : Finset (ZMod (q ^ 2 + q + 1)), D.IsIndep S →
        (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) ∧
      ((D.q2 : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ)) := by
  intro q
  obtain ⟨S', hS', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := singer_prime_power_complete p r hr
  exact ⟨S', hS', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun S hS => (singer_indep_sqrt_bound hS' hS).2, (singer_qk_sqrt_bound hS').2⟩

end SingerSqrtIndepBound

/-! ### Block 5E: Transitive-Action Equivariant Minimax Averaging for `ES-QK` -/

section EquivariantMinimaxESQK

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Identification of local `IsVertexTransitive` with `DATG.Core.AdditiveStructure.IsVertexTransitive`. -/
theorem isVertexTransitive_iff_additive (D : Coverage.Digraph V) :
    IsVertexTransitive D ↔ AdditiveStructure.IsVertexTransitive D := by
  constructor
  · intro h x y
    obtain ⟨σ, hσ, hxy⟩ := h x y
    exact ⟨⟨σ, fun u v => (hσ u v).symm⟩, hxy⟩
  · intro h x y
    obtain ⟨⟨σ, hσ⟩, hxy⟩ := h x y
    exact ⟨σ, fun u v => (hσ u v).symm, hxy⟩

private def autPermQK (D : Coverage.Digraph V) (g : AdditiveStructure.digraphAutSubgroup D) :
    Equiv.Perm (DPCG.QKSet (covToDPCG D) 2) where
  toFun Q :=
    ⟨Q.1.map g.1.toEmbedding,
      (dpcgToCov_isQuasiKernel_iff (covToDPCG D) _).mp
        (aut_isQuasiKernel_map D ⟨g.1, fun u v => (g.2 u v).symm⟩
          ((dpcgToCov_isQuasiKernel_iff (covToDPCG D) Q.1).mpr Q.2))⟩
  invFun Q :=
    ⟨Q.1.map g.1.symm.toEmbedding,
      (dpcgToCov_isQuasiKernel_iff (covToDPCG D) _).mp
        (aut_isQuasiKernel_map D ⟨g.1.symm, fun u v => by
          have := g.2 (g.1.symm u) (g.1.symm v)
          simpa using this⟩
          ((dpcgToCov_isQuasiKernel_iff (covToDPCG D) Q.1).mpr Q.2))⟩
  left_inv Q := by
    apply Subtype.ext
    ext v
    simp
  right_inv Q := by
    apply Subtype.ext
    ext v
    simp

private def autQKHom (D : Coverage.Digraph V) :
    AdditiveStructure.digraphAutSubgroup D →* Equiv.Perm (DPCG.QKSet (covToDPCG D) 2) where
  toFun := autPermQK D
  map_one' := by
    ext Q v
    simp only [autPermQK, Equiv.Perm.one_apply, Equiv.coe_fn_mk, Finset.mem_map,
      Equiv.toEmbedding_apply, Subgroup.coe_one, exists_eq_right]
  map_mul' g₁ g₂ := by
    ext Q v
    simp only [autPermQK, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Finset.mem_map,
      Equiv.toEmbedding_apply, Subgroup.coe_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g₂.1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

private lemma aut_closedIn_mem_iff (D : Coverage.Digraph V)
    (g : AdditiveStructure.digraphAutSubgroup D) (v : V) (Q : Finset V) :
    g.1 v ∈ D.closedIn (Q.map g.1.toEmbedding) ↔ v ∈ D.closedIn Q := by
  have hmap : D.inN (Q.map g.1.toEmbedding) = (D.inN Q).map g.1.toEmbedding :=
    aut_inN_map D ⟨g.1, fun u w => (g.2 u w).symm⟩ Q
  simp only [Coverage.Digraph.closedIn, Finset.mem_union, hmap, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, exists_eq_right]

/-- **Transitive-Action Equivariant Minimax Characterization of `γ_cov(D)`:**
Instantiating `DATG.Core.DPCG.transitive_equivariant_minimax_of_hom` on `Aut(D)`, for EVERY
nonempty vertex-transitive digraph `D`:
1. The uniform vertex distribution is dual-optimal (`D.gammaCov = colMax (qkCovMatrix D 2) uniform`),
2. `D.gammaCov = max_{Q ∈ QK(D)} |B_D(Q)| / |V|`, and
3. There exists an explicit `Q₀ ∈ QK(D)` attaining `D.gammaCov = |B_D(Q₀)| / |V|`. -/
theorem vertexTransitive_gammaCov_eq_max_closedIn_ratio [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.gammaCov = DPCG.colMax (DPCG.qkCovMatrix (covToDPCG D) 2) DPCG.Simplex.uniform ∧
    D.gammaCov = Finset.univ.sup' Finset.univ_nonempty
      (fun Q : DPCG.QKSet (covToDPCG D) 2 => ((D.closedIn Q.1).card : ℝ) / (Fintype.card V : ℝ)) ∧
    ∃ Q₀ : Finset V, D.IsQuasiKernel Q₀ ∧
      D.gammaCov = ((D.closedIn Q₀).card : ℝ) / (Fintype.card V : ℝ) := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have heqD : dpcgToCov (covToDPCG D) = D := rfl
  have hEq : ∀ (g : AdditiveStructure.digraphAutSubgroup D) (v : V) (Q : DPCG.QKSet (covToDPCG D) 2),
      DPCG.qkCovMatrix (covToDPCG D) 2 (g.1 v) (autQKHom D g Q) =
        DPCG.qkCovMatrix (covToDPCG D) 2 v Q := by
    intro g v Q
    unfold DPCG.qkCovMatrix
    have hcl1 : (covToDPCG D).closedInIter (2 - 1) (autQKHom D g Q).1 =
        D.closedIn (Q.1.map g.1.toEmbedding) := by
      simp only [DPCG.SimpleDigraph.closedInIter, ← dpcgToCov_closedIn_eq, heqD, autQKHom, autPermQK,
        MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
    have hcl2 : (covToDPCG D).closedInIter (2 - 1) Q.1 = D.closedIn Q.1 := by
      simp only [DPCG.SimpleDigraph.closedInIter, ← dpcgToCov_closedIn_eq, heqD]
    simp only [hcl1, hcl2, aut_closedIn_mem_iff D g v Q.1]
  have htrans : ∀ v₁ v₂ : V, ∃ g : AdditiveStructure.digraphAutSubgroup D,
      (AdditiveStructure.digraphAutSubgroup D).subtype g v₁ = v₂ :=
    (isVertexTransitive_iff_additive D).mp hvt
  obtain ⟨h1, h2⟩ := DPCG.transitive_equivariant_minimax_of_hom
    (AdditiveStructure.digraphAutSubgroup D).subtype (autQKHom D) hEq htrans
  have hgam : D.gammaCov = DPCG.gammaCov (covToDPCG D) 2 :=
    cov_gammaCov_eq_dpcg_gammaCov (covToDPCG D)
  have hcol : ∀ Q : DPCG.QKSet (covToDPCG D) 2,
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, DPCG.qkCovMatrix (covToDPCG D) 2 v Q =
        ((D.closedIn Q.1).card : ℝ) / (Fintype.card V : ℝ) := fun Q => by
    unfold DPCG.qkCovMatrix
    have hcl : (covToDPCG D).closedInIter (2 - 1) Q.1 = D.closedIn Q.1 := by
      simp only [DPCG.SimpleDigraph.closedInIter, ← dpcgToCov_closedIn_eq, heqD]
    rw [hcl, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun Q : DPCG.QKSet (covToDPCG D) 2 =>
          (Fintype.card V : ℝ)⁻¹ * ∑ v : V, DPCG.qkCovMatrix (covToDPCG D) 2 v Q) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun Q : DPCG.QKSet (covToDPCG D) 2 => ((D.closedIn Q.1).card : ℝ) / (Fintype.card V : ℝ)) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun Q _ => hcol Q
  obtain ⟨Q₀, _, hQ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun Q : DPCG.QKSet (covToDPCG D) 2 => ((D.closedIn Q.1).card : ℝ) / (Fintype.card V : ℝ))
  refine ⟨hgam.trans h1, hgam.trans (h2.trans hsup), Q₀.1,
    (dpcgToCov_isQuasiKernel_iff (covToDPCG D) Q₀.1).mpr Q₀.2,
    (hgam.trans (h2.trans hsup)).trans hQ₀⟩

/-- **Transitive-Action Equivariant Minimax Characterization of `γ_cov^(1/2)(D)`:**
Instantiating `DATG.Core.DPCG.transitive_equivariant_minimax_of_hom` on `qkHalfCovMatrix`, for
EVERY nonempty vertex-transitive digraph `D`:
`D.gammaHalfCov = max_{Q ∈ QK(D)} (|I_D(Q)| + (1 / 2) * |Q|) / |V|`, attained by uniform dual mass. -/
theorem vertexTransitive_gammaHalfCov_eq_max_halfCard_ratio [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.gammaHalfCov = DPCG.colMax (DPCG.qkHalfCovMatrix (covToDPCG D)) DPCG.Simplex.uniform ∧
    D.gammaHalfCov = Finset.univ.sup' Finset.univ_nonempty
      (fun Q : DPCG.QKSet (covToDPCG D) 2 =>
        (((D.inN Q.1).card : ℝ) + (1 / 2 : ℝ) * (Q.1.card : ℝ)) / (Fintype.card V : ℝ)) ∧
    ∃ Q₀ : Finset V, D.IsQuasiKernel Q₀ ∧
      D.gammaHalfCov = (((D.inN Q₀).card : ℝ) + (1 / 2 : ℝ) * (Q₀.card : ℝ)) / (Fintype.card V : ℝ) := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have hEq : ∀ (g : AdditiveStructure.digraphAutSubgroup D) (v : V) (Q : DPCG.QKSet (covToDPCG D) 2),
      DPCG.qkHalfCovMatrix (covToDPCG D) (g.1 v) (autQKHom D g Q) =
        DPCG.qkHalfCovMatrix (covToDPCG D) v Q := by
    intro g v Q
    unfold DPCG.qkHalfCovMatrix
    have hin1 : (covToDPCG D).inNSet (autQKHom D g Q).1 = (D.inN Q.1).map g.1.toEmbedding := by
      rw [← dpcgToCov_inN_eq]
      exact aut_inN_map D ⟨g.1, fun u w => (g.2 u w).symm⟩ Q.1
    have hin2 : (covToDPCG D).inNSet Q.1 = D.inN Q.1 := (dpcgToCov_inN_eq (covToDPCG D) Q.1).symm
    have hmem_in : g.1 v ∈ (D.inN Q.1).map g.1.toEmbedding ↔ v ∈ D.inN Q.1 := by
      simp
    have hmem_Q : g.1 v ∈ (autQKHom D g Q).1 ↔ v ∈ Q.1 := by
      simp [autQKHom, autPermQK]
    simp only [hin1, hin2, hmem_in, hmem_Q]
  have htrans : ∀ v₁ v₂ : V, ∃ g : AdditiveStructure.digraphAutSubgroup D,
      (AdditiveStructure.digraphAutSubgroup D).subtype g v₁ = v₂ :=
    (isVertexTransitive_iff_additive D).mp hvt
  obtain ⟨h1, h2⟩ := DPCG.transitive_equivariant_minimax_of_hom
    (AdditiveStructure.digraphAutSubgroup D).subtype (autQKHom D) hEq htrans
  have hgam : D.gammaHalfCov = DPCG.gammaCovHalf (covToDPCG D) :=
    cov_gammaHalfCov_eq_dpcg_gammaCovHalf (covToDPCG D)
  have hcol : ∀ Q : DPCG.QKSet (covToDPCG D) 2,
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, DPCG.qkHalfCovMatrix (covToDPCG D) v Q =
        (((D.inN Q.1).card : ℝ) + (1 / 2 : ℝ) * (Q.1.card : ℝ)) / (Fintype.card V : ℝ) := fun Q => by
    unfold DPCG.qkHalfCovMatrix
    have hin : (covToDPCG D).inNSet Q.1 = D.inN Q.1 := (dpcgToCov_inN_eq (covToDPCG D) Q.1).symm
    rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    ring
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun Q : DPCG.QKSet (covToDPCG D) 2 =>
          (Fintype.card V : ℝ)⁻¹ * ∑ v : V, DPCG.qkHalfCovMatrix (covToDPCG D) v Q) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun Q : DPCG.QKSet (covToDPCG D) 2 =>
          (((D.inN Q.1).card : ℝ) + (1 / 2 : ℝ) * (Q.1.card : ℝ)) / (Fintype.card V : ℝ)) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun Q _ => hcol Q
  obtain ⟨Q₀, _, hQ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun Q : DPCG.QKSet (covToDPCG D) 2 =>
      (((D.inN Q.1).card : ℝ) + (1 / 2 : ℝ) * (Q.1.card : ℝ)) / (Fintype.card V : ℝ))
  refine ⟨hgam.trans h1, hgam.trans (h2.trans hsup), Q₀.1,
    (dpcgToCov_isQuasiKernel_iff (covToDPCG D) Q₀.1).mpr Q₀.2,
    (hgam.trans (h2.trans hsup)).trans hQ₀⟩

/-- **Uniform-Adversary `ES-QK` Closure for Vertex-Transitive Sink-Free Digraphs:**
On any nonempty vertex-transitive sink-free digraph `D` (including Paley & Cayley digraphs),
exhibiting a single quasi-kernel `Q` with `|B_D(Q)| ≥ |V| / 2` suffices for full weighted
coverage `HasCovGe D (1 / 2)`, `1 / 2 ≤ D.gammaCov`, and `2 * D.q2 ≤ |V|`. -/
theorem es_qk_of_vertexTransitive_uniform [Nonempty V] (D : Coverage.Digraph V)
    (hvt : IsVertexTransitive D) (hsf : D.SinkFree)
    {Q : Finset V} (hQ : D.IsQuasiKernel Q) (hcard : Fintype.card V ≤ 2 * (D.closedIn Q).card) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧ 2 * D.q2 ≤ Fintype.card V := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have hsup := (vertexTransitive_gammaCov_eq_max_closedIn_ratio D hvt).2.1
  let Q' : DPCG.QKSet (covToDPCG D) 2 := ⟨Q, (dpcgToCov_isQuasiKernel_iff (covToDPCG D) Q).mp hQ⟩
  have hle : ((D.closedIn Q).card : ℝ) / (Fintype.card V : ℝ) ≤ D.gammaCov := by
    rw [hsup]
    exact Finset.le_sup' (fun R : DPCG.QKSet (covToDPCG D) 2 =>
      ((D.closedIn R.1).card : ℝ) / (Fintype.card V : ℝ)) (Finset.mem_univ Q')
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf_le : (1 / 2 : ℝ) ≤ ((D.closedIn Q).card : ℝ) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hVpos]
    have hr : (Fintype.card V : ℝ) ≤ 2 * ((D.closedIn Q).card : ℝ) := by exact_mod_cast hcard
    linarith
  have hgam : (1 / 2 : ℝ) ≤ D.gammaCov := hhalf_le.trans hle
  have hcov : D.HasCovGe (1 / 2 : ℝ) := (D.hasCovGe_iff_le_gammaCov (1 / 2)).mpr hgam
  exact ⟨hcov, hgam, D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

/-- Abelian Cayley (Paley, circulant, Singer) specialization of `es_qk_of_vertexTransitive_uniform`. -/
theorem es_qk_of_abelianCayley_uniform {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hSne : S.Nonempty)
    {Q : Finset G} (hQ : (abelianCayley S h0).IsQuasiKernel Q)
    (hcard : Fintype.card G ≤ 2 * ((abelianCayley S h0).closedIn Q).card) :
    (abelianCayley S h0).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (abelianCayley S h0).gammaCov ∧
    2 * (abelianCayley S h0).q2 ≤ Fintype.card G := by
  have hsf : (abelianCayley S h0).SinkFree := fun x => by
    obtain ⟨s, hs⟩ := hSne
    exact ⟨x + s, by simp [abelianCayley, hs]⟩
  exact es_qk_of_vertexTransitive_uniform (abelianCayley S h0)
    (abelianCayley_isVertexTransitive S h0) hsf hQ hcard

/-- Column-transitive equivariant minimax specialization (`vPrimal_eq_kappa_of_col_transitive`):
whenever `Aut(D)` acts transitively on `QKSet (covToDPCG D) 2`, the uniform distribution over
quasi-kernels is primal-optimal (`D.gammaCov = DPCG.kappa (DPCG.qkCovMatrix (covToDPCG D) 2)`). -/
theorem colTransitive_qkCov_eq_kappa [Nonempty V] (D : Coverage.Digraph V)
    (hcolTrans : ∀ Q₁ Q₂ : DPCG.QKSet (covToDPCG D) 2,
      ∃ g : AdditiveStructure.digraphAutSubgroup D, autQKHom D g Q₁ = Q₂) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.gammaCov = DPCG.kappa (DPCG.qkCovMatrix (covToDPCG D) 2) := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  let _ : MulAction (AdditiveStructure.digraphAutSubgroup D) V :=
    MulAction.compHom V (AdditiveStructure.digraphAutSubgroup D).subtype
  let _ : MulAction (AdditiveStructure.digraphAutSubgroup D) (DPCG.QKSet (covToDPCG D) 2) :=
    MulAction.compHom (DPCG.QKSet (covToDPCG D) 2) (autQKHom D)
  have heqD : dpcgToCov (covToDPCG D) = D := rfl
  have hEq : ∀ (g : AdditiveStructure.digraphAutSubgroup D) (v : V) (Q : DPCG.QKSet (covToDPCG D) 2),
      DPCG.qkCovMatrix (covToDPCG D) 2 (g • v) (g • Q) =
        DPCG.qkCovMatrix (covToDPCG D) 2 v Q := by
    intro g v Q
    unfold DPCG.qkCovMatrix
    have hgQ : (g • Q).1 = Q.1.map g.1.toEmbedding := rfl
    have hgv : g • v = g.1 v := rfl
    have hcl1 : (covToDPCG D).closedInIter (2 - 1) (g • Q).1 =
        D.closedIn (Q.1.map g.1.toEmbedding) := by
      rw [hgQ]
      simp only [DPCG.SimpleDigraph.closedInIter, ← dpcgToCov_closedIn_eq, heqD]
    have hcl2 : (covToDPCG D).closedInIter (2 - 1) Q.1 = D.closedIn Q.1 := by
      simp only [DPCG.SimpleDigraph.closedInIter, ← dpcgToCov_closedIn_eq, heqD]
    simp only [hcl1, hcl2, hgv, aut_closedIn_mem_iff D g v Q.1]
  have hgam : D.gammaCov = DPCG.gammaCov (covToDPCG D) 2 :=
    cov_gammaCov_eq_dpcg_gammaCov (covToDPCG D)
  rw [hgam]
  exact DPCG.vPrimal_eq_kappa_of_col_transitive (G := AdditiveStructure.digraphAutSubgroup D) hEq hcolTrans

end EquivariantMinimaxESQK

/-! ### Block 5F: Shearer & Symmetric LLL Acyclic Coloring → Unified `ES-QK` Closures -/

section ShearerLLLESQK

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma entropicLLL_isAcyclicOn_to_hr_asym (D : Coverage.Digraph V) {S : Finset V}
    (hA : GaloisResidual.IsAcyclicOn (EntropicLLL.asymDigraph D) S) :
    (covToHR D).asym.IsAcyclic S := by
  intro v hv
  have hreach : ∀ a b : V,
      Relation.TransGen ((covToHR D).asym.stepIn S) a b →
        ∃ m : ℕ, 1 ≤ m ∧ a ∈ S ∧ GaloisResidual.ReachInOn (EntropicLLL.asymDigraph D) S m a b := by
    intro a b h
    induction h with
    | @single b' hab =>
      refine ⟨1, le_rfl, hab.1, hab.1, b', hab.2.2, hab.2.1, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, hm, haS, hr⟩ := ih
      have hsnoc : ∀ k : ℕ, ∀ x y z : V,
          GaloisResidual.ReachInOn (EntropicLLL.asymDigraph D) S k x y →
          z ∈ S → (EntropicLLL.asymDigraph D).adj y z →
          GaloisResidual.ReachInOn (EntropicLLL.asymDigraph D) S (k + 1) x z := by
        intro k
        induction k with
        | zero =>
          intro x y z ⟨hxS, hxy⟩ hzS hyz
          subst hxy
          exact ⟨hxS, z, hyz, hzS, rfl⟩
        | succ k ihk =>
          intro x y z ⟨hxS, w, hxw, hwy⟩ hzS hyz
          exact ⟨hxS, w, hxw, ihk w y z hwy hzS hyz⟩
      exact ⟨m + 1, by omega, haS, hsnoc m a b c hr hbc.2.1 hbc.2.2⟩
  obtain ⟨m, hm, hvS, hr⟩ := hreach v v hv
  exact hA v hvS m hm hr

private lemma entropicLLL_acyclicColoring_to_hr_cover (D : Coverage.Digraph V)
    {k : ℕ} (hk : 1 ≤ k) {χ : V → Fin k}
    (hχ : EntropicLLL.IsAcyclicColoring (EntropicLLL.asymDigraph D) χ) :
    (covToHR D).asym.HasFracAcyclicCover (k : ℝ) :=
  HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring hk
    (fun c => entropicLLL_isAcyclicOn_to_hr_asym D (hχ c))

/-- **Shearer LLL Acyclic `k`-Coloring → Unified `ES-QK` Closure (All `k ≥ 1`, Digons Allowed):**
If `EntropicLLL.asymDigraph D` satisfies Shearer's independence-polynomial criterion for `k`
colors on a nonempty sink-free digraph `D`, then ALL FIVE unified `ES-QK` bounds hold:
`HasCovGe (1 / k)`, `1 / k ≤ D.gammaCov`, `1 / k ≤ DPCG.gammaCov`,
`DPCG.vQK ≤ max (1 / 2) (1 - 1 / k)`, and `D.q2 ≤ max (1 / 2) (1 - 1 / k) * |V|`. -/
theorem es_qk_of_shearer_acyclic_kColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {k : ℕ} (hk : 1 ≤ k)
    {p : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D) → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D), 1 / (k : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D)),
      0 < EntropicLLL.indepPoly (EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)) p S) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / (k : ℝ)) ∧
    1 / (k : ℝ) ≤ D.gammaCov ∧
    1 / (k : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 1 / (k : ℝ)) ∧
    (D.q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  obtain ⟨χ, hχ⟩ := EntropicLLL.shearer_acyclic_kColoring (EntropicLLL.asymDigraph D) hk hp_nn hp hpos
  have hcov := entropicLLL_acyclicColoring_to_hr_cover D hk hχ
  exact @hasFracAcyclicCover_es_qk_master _ _ _ _ (covToHR D)
    (inferInstance : Fintype (DPCG.QKSet (covToDPCG D) 2))
    (nonempty_qkSet_two (covToDPCG D)) hsf _ hcov

/-- **Shearer LLL Acyclic `2`-Coloring → Exact `ES-QK` Half-Bound Closure (`k = 2`, Digons Allowed):**
Under Shearer's `2`-coloring criterion on `EntropicLLL.asymDigraph D` (with `D` nonempty and
sink-free), ALL FIVE exact `ES-QK` half-bounds hold simultaneously:
`HasCovGe (1 / 2)`, `1 / 2 ≤ D.gammaCov`, `1 / 2 ≤ DPCG.gammaCov`, `DPCG.vQK ≤ 1 / 2`, and
`2 * D.q2 ≤ |V|`. -/
theorem es_qk_of_shearer_acyclic_twoColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    {p : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D) → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D), 1 / (2 : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D)),
      0 < EntropicLLL.indepPoly (EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)) p S) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ D.gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * D.q2 ≤ Fintype.card V := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have hdirect := EntropicLLL.shearer_gammaCov_ge_half D hp_nn hp hpos
  have hfull := es_qk_of_shearer_acyclic_kColoring D hsf (k := 2) (by omega) hp_nn
    (by simpa using hp) hpos
  have hmax : max (1 / 2 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hvqk : DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) := hmax ▸ hfull.2.2.2.1
  have hgam : (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 := by simpa using hfull.2.2.1
  exact ⟨hdirect.1, hdirect.2.1, hgam, hvqk, hdirect.2.2 hsf⟩

/-- **Sharp Symmetric LLL Acyclic `k`-Coloring → Unified `ES-QK` Closure (`d ≥ 1`, Digons Allowed):**
If every minimal asymmetric directed cycle has length `≥ m ≥ 1`, overlaps at most `d ≥ 1` others,
and `1 / k^{m - 1} ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then all five unified `ES-QK` bounds hold. -/
theorem es_qk_of_symmetric_lll_acyclic_kColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hsize : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D),
      ((EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : 1 / (k : ℝ) ^ (m - 1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / (k : ℝ)) ∧
    1 / (k : ℝ) ≤ D.gammaCov ∧
    1 / (k : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 1 / (k : ℝ)) ∧
    (D.q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  obtain ⟨χ, hχ⟩ :=
    EntropicLLL.symmetric_lll_acyclic_kColoring (EntropicLLL.asymDigraph D) hk hm hd hsize hdeg hbound
  exact @hasFracAcyclicCover_es_qk_master _ _ _ _ (covToHR D)
    (inferInstance : Fintype (DPCG.QKSet (covToDPCG D) 2))
    (nonempty_qkSet_two (covToDPCG D)) hsf _
    (entropicLLL_acyclicColoring_to_hr_cover D hk hχ)

/-- **Sharp Symmetric LLL Acyclic `2`-Coloring → Exact `ES-QK` Half-Bound Closure (`d ≥ 1`):**
If every minimal asymmetric directed cycle has length `≥ m ≥ 1`, overlaps at most `d ≥ 1` others,
and `1 / 2^{m - 1} ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then exact `ES-QK` holds (`HasCovGe (1/2)`,
`1/2 ≤ gammaCov`, `1/2 ≤ DPCG.gammaCov`, `DPCG.vQK ≤ 1/2`, `2 * q₂ ≤ |V|`). -/
theorem es_qk_of_symmetric_lll_acyclic_twoColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hsize : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D),
      ((EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : 1 / (2 : ℝ) ^ (m - 1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ D.gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * D.q2 ≤ Fintype.card V := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have hfull := es_qk_of_symmetric_lll_acyclic_kColoring D hsf (k := 2) (by omega) hm hd hsize hdeg
    (by simpa using hbound)
  have hmax : max (1 / 2 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hcov : D.HasCovGe (1 / 2 : ℝ) := by simpa using hfull.1
  have hgam : (1 / 2 : ℝ) ≤ D.gammaCov := by simpa using hfull.2.1
  have hdgam : (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 := by simpa using hfull.2.2.1
  have hvqk : DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) := hmax ▸ hfull.2.2.2.1
  exact ⟨hcov, hgam, hdgam, hvqk, D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

/-- **Exponential Symmetric LLL Acyclic `2`-Coloring → Exact `ES-QK` Closure (All `d : ℕ`):**
If every minimal asymmetric directed cycle has length `≥ m ≥ 1`, overlaps at most `d` others, and
`e · (d + 1) ≤ 2^{m - 1}`, then all five exact `ES-QK` half-bounds hold. -/
theorem es_qk_of_symmetric_lll_exp_acyclic_twoColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {m d : ℕ} (hm : 1 ≤ m)
    (hsize : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D),
      ((EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (m - 1)) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ D.gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * D.q2 ≤ Fintype.card V := by
  have : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
  have hdirect := EntropicLLL.symmetric_lll_exp_gammaCov_ge_half D hm hsize hdeg hbound
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hbound' : Real.exp 1 * (1 / ((2 : ℕ) : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1 := by
    have hrew : Real.exp 1 * (1 / ((2 : ℕ) : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) =
        (Real.exp 1 * ((d : ℝ) + 1)) / (2 : ℝ) ^ (m - 1) := by push_cast; ring
    rw [hrew, div_le_one hpos2]
    exact hbound
  obtain ⟨χ, hχ⟩ :=
    EntropicLLL.symmetric_lll_exp_acyclic_kColoring (EntropicLLL.asymDigraph D) (k := 2) (by omega)
      hm hsize hdeg hbound'
  have hfull : D.HasCovGe (1 / ((2 : ℕ) : ℝ)) ∧
      1 / ((2 : ℕ) : ℝ) ≤ D.gammaCov ∧
      1 / ((2 : ℕ) : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
      DPCG.vQK (covToDPCG D) 2 ≤ max (1 / 2 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) ∧
      (D.q2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) * (Fintype.card V : ℝ) :=
    @hasFracAcyclicCover_es_qk_master _ _ _ _ (covToHR D)
      (inferInstance : Fintype (DPCG.QKSet (covToDPCG D) 2))
      (nonempty_qkSet_two (covToDPCG D)) hsf _
      (entropicLLL_acyclicColoring_to_hr_cover D (by omega) hχ)
  have hmax : max (1 / 2 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hdgam : (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 := by simpa using hfull.2.2.1
  have hvqk : DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) := hmax ▸ hfull.2.2.2.1
  exact ⟨hdirect.1, hdirect.2.1, hdgam, hvqk, hdirect.2.2 hsf⟩

/-- **Girth-Specialized Symmetric LLL → Exact `ES-QK` Half-Bound Closure (`QFree` Asymmetric Core):**
If `EntropicLLL.asymDigraph D` is `QFree(q)`, every minimal asymmetric cycle overlaps at most `d`
others, and `e · (d + 1) ≤ 2^q`, then all five exact `ES-QK` half-bounds hold. -/
theorem es_qk_of_symmetric_lll_exp_qFree_twoColoring [Nonempty V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) {q d : ℕ}
    (hq : GaloisResidual.QFree (EntropicLLL.asymDigraph D) q)
    (hdeg : ∀ C : EntropicLLL.CycleSupport (EntropicLLL.asymDigraph D),
      ((EntropicLLL.cycleDepGraph (EntropicLLL.asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ q) :
    haveI : Nonempty (DPCG.QKSet (covToDPCG D) 2) := nonempty_qkSet_two (covToDPCG D)
    D.HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ D.gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (covToDPCG D) 2 ∧
    DPCG.vQK (covToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * D.q2 ≤ Fintype.card V :=
  es_qk_of_symmetric_lll_exp_acyclic_twoColoring D hsf (m := q + 1) (by omega)
    (fun C => EntropicLLL.min_card_cycleSupport_of_qFree hq (Finset.mem_filter.mp C.2).2)
    hdeg (by simpa using hbound)

end ShearerLLLESQK

end DATG.Targets.ES.ClosuresAndPaper2Complete
