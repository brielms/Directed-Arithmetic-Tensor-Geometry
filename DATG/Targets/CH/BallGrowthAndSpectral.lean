/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.CH
import DATG.Targets.CH.V2Strike
import DATG.Core.SpectralGap
import DATG.Core.FlagSOS
import DATG.Core.CyclePacking
import DATG.Core.GaloisResidual
import DATG.Core.AdditiveStructure
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# DATG.Targets.CH.BallGrowthAndSpectral — Ball-Growth, Non-Normal Spectral Closures, Flag-SOS `CERT_CH3_M4`, & `SNC(q)` Fragment Theorems

Formalizes the exact theorems from Helium B2 and Helium B1:

1. **Elementary Pointwise Ball-Growth Law & 2-Ball All-`q` Bound (Helium B2):**
   - `min_counterexample_ball_growth`: on a minimum-order `QFree q` counterexample to
     `δ⁺(D) ≤ ρ |V|` (`0 < ρ < 1`), every vertex obeys `|B_t(v) \ {v}| > (n - 1)(1 - (1 - ρ)^t)`
     for all `1 ≤ t ≤ q`.
   - `ch_allQ_twoball_disjoint_bound`: for all `q ≥ 2` and all finite nonempty `QFree q` digraphs
     with `δ⁺(D) ≥ r`, `(1 - r/|V|)^(q/2) + (1 - r/|V|)^((q+1)/2) ≥ 1`.
   - `ch_allQ_twoball_13863_bound`: for all `q ≥ 2`, `10000 * q * r ≤ 13863 * |V|` (beating
     `38 / (25 q)` for all `q ≥ 3` with zero flag algebras).
   - `ch_twoball_beats_four_thirds_smallQ`: for all `2 ≤ q ≤ 17`, `3 * q * r ≤ 4 * |V|`.

2. **Non-Normal SVD & Schur-Trace Spectral `CH(q)` Closures (Helium B2 × `SpectralGap`):**
   - `exists_unitary_schur_upperTriangular`: self-contained complex Schur unitary
     triangularization on `Matrix (Fin n) (Fin n) ℂ`.
   - `ch_nonnormal_schur_trace_sigma2_lb`: for any (possibly non-normal) `d`-regular `QFree q`
     digraph (`q ≥ 3`), `d^(q - 1) ≤ σ₂(A, d)^(q - 2) * (|V| - d)`.
   - `ch_nonnormal_svd_alpha_bound` & `ch_nonnormal_svd_half_exact`:
     `σ₂(A, d) ≤ α d` (`α > 0`, `q ≥ 3`) forces `d * (1 + α^(q - 2)) ≤ α^(q - 2) * |V|`;
     in particular `σ₂(A, d) ≤ (1 / 2) * d` forces exact `CH(q)` (`q * d + 1 ≤ |V|`) for all `q ≥ 3`.
   - `ch_nonnormal_q2_q3_q4_spectral_bounds`: lifts `V2Strike`'s normal spectral bounds
     (`2 d + 1 ≤ n`, `67 d ≤ 30 n`, `57 d ≤ 20 n`) to arbitrary non-normal `d`-regular `QFree q`
     digraphs.

3. **Lexicographic Blow-Up Elimination & Exact-Rational `CERT_CH3_M4` (Helium B2 × `FlagSOS`):**
   - `lexBlowup`, `lexBlowup_qfree`, `ch_flagSOS_error_free_of_blowup`.
   - `cert_ch3_m4`: exact `DATG.Core.FlagSOS.FlagSOSCert ℚ 4` (2 Bareiss LDLᵀ PD blocks `[9, 8]`
     and `25` degree multipliers, kernel-verified over all `549` oriented `C₃`-free `4`-digraphs).
   - `ch_q3_897_2500`: `2500 * r ≤ 897 * |V|` (`0.3588`, zero `O(1/n)` error) for all finite
     nonempty `QFree D 3` digraphs with `δ⁺(D) ≥ r`.
   - `ch_q3k_four_thirds`: zero-gap `3 * (3 * k) * r ≤ 4 * |V|` for all `k ≥ 1` and all finite
     nonempty `QFree D (3 * k)` digraphs.

4. **Exact `SNC(q)` & `1`-Fragment Spanning Theorems (Helium B1 × `GaloisResidual` × `AdditiveStructure`):**
   - `weighted_sncQ_diam_deltaIn_closure`: full weighted `SNC(q)` whenever `diam(G) ≤ q` and
     `q * Δ⁻(G) + 1 ≤ |V|`.
   - `weighted_oneFragment_spanning_allQ`: on a minimal weighted `SNC(q)` counterexample, every
     weighted `1`-fragment `F` satisfies `F^{+q} = univ`, `w(V) < w(F) + q κ_{1,w}(G)`, and
     `w(V \ F⁺) < (q - 1) κ_{1,w}(G)`.
   - `unweighted_sncQ_minOutDeg_le_one` (all `q ≥ 2`) and `unweighted_snc3_minOutDeg_eq_two` (`q = 3`).
-/

namespace DATG.Targets.CH.BallGrowthAndSpectral

open Finset Matrix
open scoped BigOperators Classical

/-! ## Section 1: Elementary Pointwise Ball-Growth Law & 2-Ball All-`q` Bound (Helium B2) -/

section BallGrowth

open DATG.Core.Coverage
open DATG.Core.GaloisResidual (ReachLe ReachIn reachLe_refl reachIn_trans
  sum_closedOut_eq_add_weightedExpansion weightedExpansion_ones expansion mem_outBoundary
  closedOut outBoundary)

private lemma qFree_comap_equiv {V W : Type*} {D : Digraph V} {q : ℕ}
    (hQ : DATG.Targets.CH.QFree D q) (e : W ≃ V) :
    DATG.Targets.CH.QFree (D.comap e) q := by
  have hproj : ∀ {k : ℕ} {u v : W}, DATG.Targets.CH.Walk (D.comap e) k u v →
      DATG.Targets.CH.Walk D k (e u) (e v) := by
    intro k u v hw
    induction hw with
    | nil x => exact DATG.Targets.CH.Walk.nil (e x)
    | cons hadj _ ih => exact DATG.Targets.CH.Walk.cons hadj ih
  intro w k hk1 hkq hw
  exact hQ (e w) k hk1 hkq (hproj hw)

private lemma qFree_induce {V : Type*} {D : Digraph V} {q : ℕ}
    (hQ : DATG.Targets.CH.QFree D q) (S : Finset V) :
    DATG.Targets.CH.QFree (D.induce S) q := by
  have hproj : ∀ {k : ℕ} {u v : ↥S}, DATG.Targets.CH.Walk (D.induce S) k u v →
      DATG.Targets.CH.Walk D k u.1 v.1 := by
    intro k u v hw
    induction hw with
    | nil x => exact DATG.Targets.CH.Walk.nil x.1
    | cons hadj _ ih => exact DATG.Targets.CH.Walk.cons hadj ih
  intro w k hk1 hkq hw
  exact hQ w.1 k hk1 hkq (hproj hw)

private lemma outDeg_comap_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (e : W ≃ V) (w : W) :
    DATG.Targets.CH.outDeg (D.comap e) w = DATG.Targets.CH.outDeg D (e w) := by
  unfold DATG.Targets.CH.outDeg
  refine Finset.card_nbij e ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, DATG.Targets.CH.mem_outN] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro v hv
    simp only [Finset.mem_coe, DATG.Targets.CH.mem_outN] at hv
    exact ⟨e.symm v, by simp only [Finset.mem_coe, DATG.Targets.CH.mem_outN, Digraph.comap]; simpa using hv,
      e.apply_symm_apply v⟩

private lemma outDeg_induce_eq_inter {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) (u : ↥S) :
    DATG.Targets.CH.outDeg (D.induce S) u = (DATG.Targets.CH.outN D u.1 ∩ S).card := by
  unfold DATG.Targets.CH.outDeg
  refine Finset.card_nbij Subtype.val ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, DATG.Targets.CH.mem_outN] at hw ⊢
    exact ⟨hw, w.2⟩
  · intro w₁ _ w₂ _ h; exact Subtype.ext h
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, DATG.Targets.CH.mem_outN] at hw
    exact ⟨⟨w, hw.2⟩, by simp only [Finset.mem_coe, DATG.Targets.CH.mem_outN]; exact hw.1, rfl⟩

/-- Any nonempty finite `QFree q` digraph with `ρ * |V| < δ⁺(D)` yields a minimum-order
counterexample on `Fin n` (`1 ≤ n ≤ |V|`). -/
lemma exists_min_counterexample {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} {ρ : ℝ}
    (hQ : DATG.Targets.CH.QFree D q)
    (hgt : ∀ v : V, ρ * (Fintype.card V : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ)) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (D' : Digraph (Fin n)),
      n ≤ Fintype.card V ∧
      DATG.Targets.CH.QFree D' q ∧
      (∀ v : Fin n, ρ * (n : ℝ) < (DATG.Targets.CH.outDeg D' v : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ H : Digraph (Fin m),
        DATG.Targets.CH.QFree H q →
        ∃ w : Fin m, (DATG.Targets.CH.outDeg H w : ℝ) ≤ ρ * (m : ℝ)) := by
  let P : ℕ → Prop := fun m =>
    1 ≤ m ∧ ∃ H : Digraph (Fin m), DATG.Targets.CH.QFree H q ∧
      ∀ v : Fin m, ρ * (m : ℝ) < (DATG.Targets.CH.outDeg H v : ℝ)
  have hEx : ∃ m : ℕ, P m := by
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V, Fintype.card_pos, D.comap e, qFree_comap_equiv hQ e, fun v => ?_⟩
    rw [outDeg_comap_equiv]
    exact hgt (e v)
  let n := Nat.find hEx
  have hn : P n := Nat.find_spec hEx
  rcases hn with ⟨hn1, D', hQ', hgt'⟩
  have hn_le : n ≤ Fintype.card V := by
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    exact Nat.find_min' hEx ⟨Fintype.card_pos, D.comap e, qFree_comap_equiv hQ e, fun v => by
      rw [outDeg_comap_equiv]; exact hgt (e v)⟩
  refine ⟨n, hn1, D', hn_le, hQ', hgt', fun m hm1 hmn H hQH => ?_⟩
  by_contra hbad
  push Not at hbad
  exact Nat.find_min hEx hmn ⟨hm1, H, hQH, hbad⟩

/-- Strengthened ratio version of the pointwise ball-growth law: on a minimum-order counterexample
to `δ⁺ ≤ ρ₀ |V|` (`0 < ρ₀`) with `r ≤ δ⁺(D)` and `ρ₀ * |V| < r`, every vertex obeys
`|B_t(v) \ {v}| > (n - 1) * (1 - (1 - r / n)^t)` for all `1 ≤ t ≤ q`. -/
theorem min_counterexample_ball_growth_ratio {n q r : ℕ} {ρ₀ : ℝ}
    {D : Digraph (Fin n)} (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ₀ : 0 < ρ₀)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : Fin n, r ≤ DATG.Targets.CH.outDeg D v)
    (hr_gt : ρ₀ * (n : ℝ) < (r : ℝ))
    (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ∀ H : Digraph (Fin m),
      DATG.Targets.CH.QFree H q →
      ∃ w : Fin m, (DATG.Targets.CH.outDeg H w : ℝ) ≤ ρ₀ * (m : ℝ)) :
    ∀ v : Fin n, ∀ t : ℕ, 1 ≤ t → t ≤ q →
      ((n : ℝ) - 1) * (1 - (1 - (r : ℝ) / (n : ℝ)) ^ t) <
        (((DATG.Core.GaloisResidual.reachBall D t {v}).erase v).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 1 ≤ r := by
    have hposR : (0 : ℝ) < (r : ℝ) := lt_trans (mul_pos hρ₀ hn_pos) hr_gt
    exact Nat.succ_le_of_lt (by exact_mod_cast hposR)
  have hr_lt_n : r < n := by
    let v0 : Fin n := ⟨0, hn⟩
    have h1 := hdeg v0
    have h2 : DATG.Targets.CH.outDeg D v0 ≤ n - 1 := by
      unfold DATG.Targets.CH.outDeg
      have hsub : DATG.Targets.CH.outN D v0 ⊆ Finset.univ.erase v0 := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
        intro heq; subst heq
        exact D.loopless _ (DATG.Targets.CH.mem_outN.mp hu)
      calc (DATG.Targets.CH.outN D v0).card ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
    omega
  set ρ : ℝ := (r : ℝ) / (n : ℝ)
  have hρ_gt : ρ₀ < ρ := (lt_div_iff₀ hn_pos).mpr hr_gt
  have hρ_pos : 0 < ρ := lt_trans hρ₀ hρ_gt
  have hρ_lt1 : ρ < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hr_lt_n)
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hQ_gr : DATG.Core.GaloisResidual.QFree D q := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree D q).mp hQ
  -- Step 1: Every vertex has positive in-degree (else deleting a source contradicts `hmin`).
  have hin_pos : ∀ v : Fin n, 1 ≤ (D.inN {v}).card := by
    intro v
    by_contra h0
    have hemp : D.inN {v} = ∅ := Finset.card_eq_zero.mp (by omega)
    let S : Finset (Fin n) := Finset.univ.erase v
    have hScard : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hS_pos : 1 ≤ S.card := by omega
    have hS_lt : S.card < n := by omega
    let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])).symm
    let H : Digraph (Fin S.card) := (D.induce S).comap e
    have hQH : DATG.Targets.CH.QFree H q := qFree_comap_equiv (qFree_induce hQ S) e
    obtain ⟨w, hw⟩ := hmin S.card hS_pos hS_lt H hQH
    rw [outDeg_comap_equiv, outDeg_induce_eq_inter] at hw
    have hsub_S : DATG.Targets.CH.outN D (e w).1 ⊆ S := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
      rintro rfl
      have hmem : (e w).1 ∈ D.inN {u} := by
        rw [Digraph.mem_inN]
        exact ⟨u, Finset.mem_singleton_self u, DATG.Targets.CH.mem_outN.mp hu⟩
      rw [hemp] at hmem
      exact (Finset.notMem_empty _ hmem)
    have hdeg_eq : (DATG.Targets.CH.outN D (e w).1 ∩ S).card = DATG.Targets.CH.outDeg D (e w).1 := by
      rw [Finset.inter_eq_left.mpr hsub_S]; rfl
    rw [hdeg_eq] at hw
    have hlt_r : (r : ℝ) ≤ (DATG.Targets.CH.outDeg D (e w).1 : ℝ) := by exact_mod_cast hdeg (e w).1
    have hScast : (S.card : ℝ) < (n : ℝ) := by exact_mod_cast hS_lt
    nlinarith only [hw, hlt_r, hr_gt, hρ₀, hScast]
  -- Step 2: By induction on `t ≤ q`, `n - |B_t(v)| < (n - 1) * (1 - ρ)^t` for `1 ≤ t ≤ q`.
  have hstep : ∀ v : Fin n, ∀ t : ℕ, t ≤ q - 1 →
      (n : ℝ) - ((DATG.Core.GaloisResidual.reachBall D (t + 1) {v}).card : ℝ) <
        (1 - ρ) * ((n : ℝ) - ((DATG.Core.GaloisResidual.reachBall D t {v}).card : ℝ)) := by
    intro v t ht
    let S := DATG.Core.GaloisResidual.reachBall D t {v}
    have hvS : v ∈ S := DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, reachLe_refl D t v⟩
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
    have hdisj : Disjoint S (D.inN {v}) :=
      DATG.Core.AdditiveStructure.reachBall_disjoint_inN_of_qFree hQ_gr (by omega) v
    have hS_lt : S.card < n := by
      have hle : (S ∪ D.inN {v}).card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S ∪ D.inN {v})
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have := hin_pos v
      omega
    have hsucc : DATG.Core.GaloisResidual.reachBall D (t + 1) {v} = closedOut D S :=
      DATG.Core.AdditiveStructure.reachBall_succ_eq_closedOut D t {v}
    have hcard_succ : (DATG.Core.GaloisResidual.reachBall D (t + 1) {v}).card = S.card + (outBoundary D S).card := by
      rw [hsucc]
      have h := sum_closedOut_eq_add_weightedExpansion D (fun _ => 1) S
      simpa [weightedExpansion_ones, expansion] using h
    have hbd_gt : ρ * ((n : ℝ) - (S.card : ℝ)) < ((outBoundary D S).card : ℝ) := by
      by_cases hbig : r ≤ (outBoundary D S).card
      · have h1 : (r : ℝ) ≤ ((outBoundary D S).card : ℝ) := by exact_mod_cast hbig
        have h2 : ρ * (n : ℝ) = (r : ℝ) := by
          dsimp only [ρ]; field_simp [hn_pos.ne']
        have h3 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
        nlinarith only [h1, h2, h3, hρ_pos]
      · push Not at hbig
        let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])).symm
        let H : Digraph (Fin S.card) := (D.induce S).comap e
        have hQH : DATG.Targets.CH.QFree H q := qFree_comap_equiv (qFree_induce hQ S) e
        obtain ⟨w, hw⟩ := hmin S.card hS_pos hS_lt H hQH
        rw [outDeg_comap_equiv, outDeg_induce_eq_inter] at hw
        have hsplit : (DATG.Targets.CH.outN D (e w).1 ∩ S).card +
            (DATG.Targets.CH.outN D (e w).1 \ S).card = DATG.Targets.CH.outDeg D (e w).1 := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
        have hsub_bd : DATG.Targets.CH.outN D (e w).1 \ S ⊆ outBoundary D S := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzN, hznotS⟩
          exact mem_outBoundary.mpr ⟨hznotS, (e w).1, (e w).2, DATG.Targets.CH.mem_outN.mp hzN⟩
        have hbd_ge : (DATG.Targets.CH.outN D (e w).1 \ S).card ≤ (outBoundary D S).card :=
          Finset.card_le_card hsub_bd
        have hdw : r ≤ DATG.Targets.CH.outDeg D (e w).1 := hdeg (e w).1
        have hnat : r ≤ (DATG.Targets.CH.outN D (e w).1 ∩ S).card + (outBoundary D S).card := by
          omega
        have hcast : (r : ℝ) ≤ ((DATG.Targets.CH.outN D (e w).1 ∩ S).card : ℝ) +
            ((outBoundary D S).card : ℝ) := by exact_mod_cast hnat
        have hρn : ρ * (n : ℝ) = (r : ℝ) := by
          dsimp only [ρ]; field_simp [hn_pos.ne']
        have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
        nlinarith only [hcast, hw, hρ₀, hρ_gt, hρn, hSposR]
    have hcard_cast : ((DATG.Core.GaloisResidual.reachBall D (t + 1) {v}).card : ℝ) =
        (S.card : ℝ) + ((outBoundary D S).card : ℝ) := by exact_mod_cast hcard_succ
    linarith only [hcard_cast, hbd_gt]
  have hcomp : ∀ v : Fin n, ∀ t : ℕ, 1 ≤ t → t ≤ q →
      (n : ℝ) - ((DATG.Core.GaloisResidual.reachBall D t {v}).card : ℝ) < ((n : ℝ) - 1) * (1 - ρ) ^ t := by
    intro v t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _ htq
      have hs := hstep v t (by omega)
      cases t with
      | zero =>
        have hb0 : (DATG.Core.GaloisResidual.reachBall D 0 {v}).card = 1 := by
          rw [DATG.Core.AdditiveStructure.reachBall_zero, Finset.card_singleton]
        rw [hb0, Nat.cast_one] at hs
        simpa [pow_one, mul_comm] using hs
      | succ t' =>
        have hp := ih (by omega) (by omega)
        have hmul : (1 - ρ) * ((n : ℝ) - ((DATG.Core.GaloisResidual.reachBall D (t' + 1) {v}).card : ℝ)) <
            (1 - ρ) * (((n : ℝ) - 1) * (1 - ρ) ^ (t' + 1)) :=
          mul_lt_mul_of_pos_left hp h1mρ_pos
        have hrhs : (1 - ρ) * (((n : ℝ) - 1) * (1 - ρ) ^ (t' + 1)) =
            ((n : ℝ) - 1) * (1 - ρ) ^ (t' + 1 + 1) := by ring
        linarith only [hs, hmul, hrhs]
  intro v t ht1 htq
  have hv_mem : v ∈ DATG.Core.GaloisResidual.reachBall D t {v} :=
    DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, reachLe_refl D t v⟩
  have hcard_er : (((DATG.Core.GaloisResidual.reachBall D t {v}).erase v).card : ℝ) =
      ((DATG.Core.GaloisResidual.reachBall D t {v}).card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv_mem⟩),
      Nat.cast_one]
  rw [hcard_er]
  linarith only [hcomp v t ht1 htq]

/-- **Elementary Pointwise Ball-Growth Law (Helium B2, Theorem 3.1):**
On a minimum-order `QFree q` counterexample `D` to `δ⁺(D) ≤ ρ |V|` (`0 < ρ < 1`), every vertex
satisfies `|B_t(v) \ {v}| > (n - 1) * (1 - (1 - ρ)^t)` for all `1 ≤ t ≤ q`. -/
theorem min_counterexample_ball_growth {n q : ℕ} {ρ : ℝ}
    {D : Digraph (Fin n)} (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : DATG.Targets.CH.QFree D q)
    (hgt : ∀ v : Fin n, ρ * (n : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ))
    (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ∀ H : Digraph (Fin m),
      DATG.Targets.CH.QFree H q →
      ∃ w : Fin m, (DATG.Targets.CH.outDeg H w : ℝ) ≤ ρ * (m : ℝ)) :
    ∀ v : Fin n, ∀ t : ℕ, 1 ≤ t → t ≤ q →
      ((n : ℝ) - 1) * (1 - (1 - ρ) ^ t) <
        (((DATG.Core.GaloisResidual.reachBall D t {v}).erase v).card : ℝ) := by
  have _ := hρ1
  let S : Finset ℕ := Finset.univ.image (fun v : Fin n => DATG.Targets.CH.outDeg D v)
  have hSne : S.Nonempty := ⟨DATG.Targets.CH.outDeg D ⟨0, hn⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨r, hr_mem, hr_le⟩ := S.exists_min_image id hSne
  obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hr_mem
  have hdeg : ∀ v : Fin n, r ≤ DATG.Targets.CH.outDeg D v :=
    fun v => hr_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hr_gt : ρ * (n : ℝ) < (r : ℝ) := by rw [← hv₀]; exact hgt v₀
  have hratio := min_counterexample_ball_growth_ratio hn hq hρ0 hQ hdeg hr_gt hmin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hρ_le : ρ ≤ (r : ℝ) / (n : ℝ) := le_of_lt ((lt_div_iff₀ hn_pos).mpr hr_gt)
  have hr_lt_n : (r : ℝ) / (n : ℝ) ≤ 1 := by
    have hle_n : DATG.Targets.CH.outDeg D v₀ ≤ n := by
      calc (DATG.Targets.CH.outN D v₀).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    rw [div_le_one hn_pos]
    exact_mod_cast (hv₀ ▸ hle_n)
  intro v t ht1 htq
  have hpow : (1 - (r : ℝ) / (n : ℝ)) ^ t ≤ (1 - ρ) ^ t :=
    pow_le_pow_left₀ (by linarith) (by linarith) t
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmono : ((n : ℝ) - 1) * (1 - (1 - ρ) ^ t) ≤
      ((n : ℝ) - 1) * (1 - (1 - (r : ℝ) / (n : ℝ)) ^ t) :=
    mul_le_mul_of_nonneg_left (by linarith) hn1_nn
  exact lt_of_le_of_lt hmono (hratio v t ht1 htq)

private lemma reachBall_erase_disjoint_op {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q k l : ℕ} (hQ : DATG.Core.GaloisResidual.QFree D q) (hkl : k + l = q) (v : V) :
    Disjoint ((DATG.Core.GaloisResidual.reachBall D k {v}).erase v)
      ((DATG.Core.GaloisResidual.reachBall D.op l {v}).erase v) := by
  rw [Finset.disjoint_left]
  intro w hwk hwl
  rcases DATG.Core.GaloisResidual.mem_reachBall.mp (Finset.mem_erase.mp hwk).2 with ⟨x, hx, m₁, hm₁, hw1⟩
  rw [Finset.mem_singleton] at hx; subst x
  rcases DATG.Core.GaloisResidual.mem_reachBall.mp (Finset.mem_erase.mp hwl).2 with ⟨y, hy, m₂, hm₂, hw2⟩
  rw [Finset.mem_singleton] at hy; subst y
  have hne : w ≠ v := (Finset.mem_erase.mp hwk).1
  have hm1_pos : 1 ≤ m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    subst hm0; exact hne hw1.symm
  have hw2' : ReachIn D m₂ w v := by
    have h := DATG.Core.AdditiveStructure.reachIn_op hw2
    simpa [DATG.Core.AdditiveStructure.op_op] using h
  exact hQ (m₁ + m₂) (by omega) (by omega) ⟨v, reachIn_trans hw1 hw2'⟩

private lemma sum_card_reachBall_op_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (l : ℕ) :
    ∑ v : V, ((DATG.Core.GaloisResidual.reachBall D.op l {v}).erase v).card =
      ∑ v : V, ((DATG.Core.GaloisResidual.reachBall D l {v}).erase v).card := by
  have hiff : ∀ u v : V, u ∈ (DATG.Core.GaloisResidual.reachBall D.op l {v}).erase v ↔
      v ∈ (DATG.Core.GaloisResidual.reachBall D l {u}).erase u := by
    intro u v
    simp only [Finset.mem_erase, DATG.Core.GaloisResidual.mem_reachBall,
      Finset.mem_singleton, exists_eq_left, ReachLe]
    constructor
    · rintro ⟨huv, m, hm, hwalk⟩
      exact ⟨huv.symm, m, hm, by simpa [DATG.Core.AdditiveStructure.op_op] using
        DATG.Core.AdditiveStructure.reachIn_op hwalk⟩
    · rintro ⟨hvu, m, hm, hwalk⟩
      exact ⟨hvu.symm, m, hm, DATG.Core.AdditiveStructure.reachIn_op hwalk⟩
  calc ∑ v : V, ((DATG.Core.GaloisResidual.reachBall D.op l {v}).erase v).card
      = ∑ v : V, ∑ u : V, if u ∈ (DATG.Core.GaloisResidual.reachBall D.op l {v}).erase v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext u; simp
    _ = ∑ u : V, ∑ v : V, if v ∈ (DATG.Core.GaloisResidual.reachBall D l {u}).erase u then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            simp only [hiff u v]
    _ = ∑ u : V, ((DATG.Core.GaloisResidual.reachBall D l {u}).erase u).card := by
          refine Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp

/-- **2-Ball Disjointness All-`q` Inequality (Helium B2, Corollary 3.2):**
For ALL `q ≥ 2` and ALL finite nonempty `QFree q` digraphs with `δ⁺(D) ≥ r`,
`(1 - r / |V|)^(q / 2) + (1 - r / |V|)^((q + 1) / 2) ≥ 1`. -/
theorem ch_allQ_twoball_disjoint_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    (1 : ℝ) ≤ (1 - (r : ℝ) / (Fintype.card V : ℝ)) ^ (q / 2) +
      (1 - (r : ℝ) / (Fintype.card V : ℝ)) ^ ((q + 1) / 2) := by
  by_cases hr0 : r = 0
  · subst hr0; norm_num
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_lt_n : r < Fintype.card V := by
    let v0 : V := Classical.arbitrary V
    have h1 := hdeg v0
    have h2 : DATG.Targets.CH.outDeg D v0 ≤ Fintype.card V - 1 := by
      unfold DATG.Targets.CH.outDeg
      have hsub : DATG.Targets.CH.outN D v0 ⊆ Finset.univ.erase v0 := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
        intro heq; subst heq
        exact D.loopless _ (DATG.Targets.CH.mem_outN.mp hu)
      calc (DATG.Targets.CH.outN D v0).card ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
    omega
  set k := q / 2
  set l := (q + 1) / 2
  have hkl : k + l = q := by omega
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ l := by omega
  by_contra hlt
  push Not at hlt
  set x0 : ℝ := 1 - (r : ℝ) / (Fintype.card V : ℝ)
  have hx0_pos : 0 < x0 := by
    dsimp only [x0]; rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hr_lt_n
  have hx0_lt1 : x0 < 1 := by
    dsimp only [x0]; have : 0 < (r : ℝ) / (Fintype.card V : ℝ) := by positivity
    linarith
  -- Choose `ρ` strictly below `r / |V|` still violating `(1 - ρ)^k + (1 - ρ)^l < 1`.
  have hcont : Continuous (fun ρ : ℝ => (1 - ρ) ^ k + (1 - ρ) ^ l) :=
    ((continuous_const.sub continuous_id).pow k).add ((continuous_const.sub continuous_id).pow l)
  have hopen : IsOpen {ρ : ℝ | (1 - ρ) ^ k + (1 - ρ) ^ l < 1} :=
    isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen ((r : ℝ) / (Fintype.card V : ℝ)) hlt
  let ρ : ℝ := max (((r : ℝ) / (Fintype.card V : ℝ)) / 2) ((r : ℝ) / (Fintype.card V : ℝ) - δ / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hρ_lt : ρ < (r : ℝ) / (Fintype.card V : ℝ) :=
    max_lt (by linarith [show 0 < (r : ℝ) / (Fintype.card V : ℝ) by positivity]) (by linarith)
  have hρ_lt1 : ρ < 1 := lt_trans hρ_lt ((div_lt_one hn_pos).mpr (by exact_mod_cast hr_lt_n))
  have hρ_mem : ρ ∈ Metric.ball ((r : ℝ) / (Fintype.card V : ℝ)) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right (((r : ℝ) / (Fintype.card V : ℝ)) / 2) ((r : ℝ) / (Fintype.card V : ℝ) - δ / 2)]
    · linarith
  have hρ_bad : (1 - ρ) ^ k + (1 - ρ) ^ l < 1 := hball hρ_mem
  have hgt : ∀ v : V, ρ * (Fintype.card V : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ) := by
    intro v
    have h1 : ρ * (Fintype.card V : ℝ) < (r : ℝ) := (lt_div_iff₀ hn_pos).mp hρ_lt
    have h2 : (r : ℝ) ≤ (DATG.Targets.CH.outDeg D v : ℝ) := by exact_mod_cast hdeg v
    linarith
  obtain ⟨n, hn1, D', _, hQ', hgt', hmin'⟩ := exists_min_counterexample hQ hgt
  have hbg := min_counterexample_ball_growth hn1 (by omega : 1 ≤ q) hρ_pos hρ_lt1 hQ' hgt' hmin'
  have hQ'_gr : DATG.Core.GaloisResidual.QFree D' q := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree D' q).mp hQ'
  have hn_ge2 : 2 ≤ n := by
    have hv : (0 : ℝ) < (DATG.Targets.CH.outDeg D' ⟨0, hn1⟩ : ℝ) :=
      lt_trans (mul_pos hρ_pos (by exact_mod_cast hn1)) (hgt' ⟨0, hn1⟩)
    have hpos : 1 ≤ DATG.Targets.CH.outDeg D' ⟨0, hn1⟩ :=
      Nat.succ_le_of_lt (by exact_mod_cast hv)
    have hle : DATG.Targets.CH.outDeg D' ⟨0, hn1⟩ ≤ n - 1 := by
      unfold DATG.Targets.CH.outDeg
      have hsub : DATG.Targets.CH.outN D' ⟨0, hn1⟩ ⊆ Finset.univ.erase ⟨0, hn1⟩ := by
        intro u hu; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
        intro heq; subst heq; exact D'.loopless _ (DATG.Targets.CH.mem_outN.mp hu)
      calc (DATG.Targets.CH.outN D' ⟨0, hn1⟩).card ≤ (Finset.univ.erase ⟨0, hn1⟩).card :=
            Finset.card_le_card hsub
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hpair_le : ∀ v : Fin n,
      (((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card : ℝ) +
        (((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card : ℝ) ≤ (n : ℝ) - 1 := by
    intro v
    have hdisj := reachBall_erase_disjoint_op hQ'_gr hkl v
    have hsub : ((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v) ∪
        ((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v) ⊆
        Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (Finset.mem_erase.mp h1).1
      · exact (Finset.mem_erase.mp h2).1
    have hle : ((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card +
        ((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card ≤ n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v) ∪
            ((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v)).card
          ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hcast : (((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card : ℝ) +
        (((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_sub hn1, Nat.cast_one] at hcast
  have hsum_le : (∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card : ℝ)) +
      (∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin n, ((((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card : ℝ) +
            (((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card : ℝ))
        ≤ ∑ _v : Fin n, ((n : ℝ) - 1) := Finset.sum_le_sum fun v _ => hpair_le v
      _ = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_op : ∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D'.op l {v}).erase v).card : ℝ) =
      ∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D' l {v}).erase v).card : ℝ) := by
    exact_mod_cast sum_card_reachBall_op_eq D' l
  rw [hsum_op] at hsum_le
  have hsum_k : (n : ℝ) * (((n : ℝ) - 1) * (1 - (1 - ρ) ^ k)) <
      ∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D' k {v}).erase v).card : ℝ) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne fun v _ => hbg v k hk1 (by omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsum_l : (n : ℝ) * (((n : ℝ) - 1) * (1 - (1 - ρ) ^ l)) <
      ∑ v : Fin n, (((DATG.Core.GaloisResidual.reachBall D' l {v}).erase v).card : ℝ) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne fun v _ => hbg v l hl1 (by omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hnn1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  nlinarith only [hsum_le, hsum_k, hsum_l, hnn1, hρ_bad]

private lemma twoball_exp_lt_one {q : ℕ} (hq : 2 ≤ q) :
    (1 - (13863 / (10000 * (q : ℝ)))) ^ (q / 2) +
      (1 - (13863 / (10000 * (q : ℝ)))) ^ ((q + 1) / 2) < 1 := by
  set c : ℝ := 13863 / 10000
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hx_nn : 0 ≤ 1 - c / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hq_pos]; dsimp only [c]; linarith
  have hexp_x : 1 - c / (q : ℝ) ≤ Real.exp (-(c / (q : ℝ))) := by
    linarith [Real.add_one_le_exp (-(c / (q : ℝ)))]
  have hpow_le : ∀ m : ℕ, (1 - c / (q : ℝ)) ^ m ≤ Real.exp (-(c * (m : ℝ) / (q : ℝ))) := by
    intro m
    calc (1 - c / (q : ℝ)) ^ m ≤ (Real.exp (-(c / (q : ℝ)))) ^ m :=
          pow_le_pow_left₀ hx_nn hexp_x m
      _ = Real.exp ((m : ℝ) * -(c / (q : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(c * (m : ℝ) / (q : ℝ))) := by congr 1; ring
  have h2ln2 : 2 * Real.log 2 < c := by
    have := Real.log_two_lt_d9
    dsimp only [c]
    linarith
  have h2exp : 2 * Real.exp (-(c / 2)) < 1 := by
    have hlt : Real.log 2 < c / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2ln2]
    have h1 : (2 : ℝ) < Real.exp (c / 2) := by
      have := Real.exp_lt_exp.mpr hlt
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
    rw [Real.exp_neg]
    have he : 0 < Real.exp (c / 2) := Real.exp_pos _
    have : 2 * (Real.exp (c / 2))⁻¹ < 1 := by
      rw [mul_comm, ← div_eq_inv_mul, div_lt_one he]; exact h1
    exact this
  have hrew : 13863 / (10000 * (q : ℝ)) = c / (q : ℝ) := by dsimp only [c]; ring
  rw [hrew]
  by_cases heven : q % 2 = 0
  · have hk_eq : (q + 1) / 2 = q / 2 := by omega
    have h2k : 2 * (q / 2 : ℕ) = q := by omega
    have hk_half : (q / 2 : ℕ) / (q : ℝ) = (1 : ℝ) / 2 := by
      have hcast : 2 * ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h2k
      field_simp [hq_pos.ne']; linarith
    rw [hk_eq]
    have hp := hpow_le (q / 2)
    have harg : -(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ)) = -(c / 2) := by
      have hcast : 2 * ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h2k
      field_simp [hq_pos.ne']; linarith
    rw [harg] at hp
    linarith only [hp, h2exp]
  · have hk_eq : (q + 1) / 2 = q / 2 + 1 := by omega
    have h2k1 : 2 * (q / 2 : ℕ) + 1 = q := by omega
    rw [hk_eq, pow_succ]
    have hfac : (1 - c / (q : ℝ)) ^ (q / 2) +
        (1 - c / (q : ℝ)) ^ (q / 2) * (1 - c / (q : ℝ)) =
        2 * (1 - c / (q : ℝ)) ^ (q / 2) * (1 - c / (2 * (q : ℝ))) := by ring
    rw [hfac]
    have hp1 := hpow_le (q / 2)
    have hp2 : 1 - c / (2 * (q : ℝ)) ≤ Real.exp (-(c / (2 * (q : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(c / (2 * (q : ℝ))))]
    have hnn2 : 0 ≤ 1 - c / (2 * (q : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; dsimp only [c]; linarith
    have hprod : 2 * (1 - c / (q : ℝ)) ^ (q / 2) * (1 - c / (2 * (q : ℝ))) ≤
        2 * Real.exp (-(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ))) * Real.exp (-(c / (2 * (q : ℝ)))) := by
      nlinarith only [hp1, hp2, hnn2, Real.exp_pos (-(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ))),
        pow_nonneg hx_nn (q / 2)]
    have hcombine : Real.exp (-(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ))) *
        Real.exp (-(c / (2 * (q : ℝ)))) = Real.exp (-(c / 2)) := by
      rw [← Real.exp_add]
      congr 1
      have hcast : 2 * ((q / 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h2k1
      field_simp [hq_pos.ne']
      nlinarith only [hcast]
    have hprod' : 2 * (1 - c / (q : ℝ)) ^ (q / 2) * (1 - c / (2 * (q : ℝ))) ≤
        2 * Real.exp (-(c / 2)) := calc
      2 * (1 - c / (q : ℝ)) ^ (q / 2) * (1 - c / (2 * (q : ℝ)))
          ≤ 2 * Real.exp (-(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ))) * Real.exp (-(c / (2 * (q : ℝ)))) := by
              nlinarith only [hprod]
      _ = 2 * (Real.exp (-(c * ((q / 2 : ℕ) : ℝ) / (q : ℝ))) * Real.exp (-(c / (2 * (q : ℝ))))) := by ring
      _ = 2 * Real.exp (-(c / 2)) := by rw [hcombine]
    linarith only [hprod', h2exp]

/-- **Elementary 2-Ball All-`q` `CH(q)` Bound (`10000 * q * r ≤ 13863 * |V|`, Helium B2):**
Strictly beats `38 / (25 * q) = 1.52 / q` for all `q ≥ 3` (and gives `2 ln 2 / q ≈ 1.3863 / q`)
with zero flag algebras. -/
theorem ch_allQ_twoball_13863_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    10000 * q * r ≤ 13863 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hρ_lt : 13863 / (10000 * (q : ℝ)) < (r : ℝ) / (Fintype.card V : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    have hcast : (13863 : ℝ) * (Fintype.card V : ℝ) < 10000 * (q : ℝ) * (r : ℝ) := by
      exact_mod_cast hgt
    linarith only [hcast]
  have hbase_nn : 0 ≤ 1 - (r : ℝ) / (Fintype.card V : ℝ) := by
    let v0 : V := Classical.arbitrary V
    have hle : r ≤ Fintype.card V := by
      calc r ≤ DATG.Targets.CH.outDeg D v0 := hdeg v0
        _ ≤ Fintype.card V := Finset.card_le_univ _
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle
  have h1 := pow_le_pow_left₀ hbase_nn (sub_le_sub_left hρ_lt.le 1) (q / 2)
  have h2 := pow_le_pow_left₀ hbase_nn (sub_le_sub_left hρ_lt.le 1) ((q + 1) / 2)
  have hge := ch_allQ_twoball_disjoint_bound hq hQ hdeg
  have hlt := twoball_exp_lt_one hq
  linarith only [h1, h2, hge, hlt]

/-- **2-Ball Strictly Beats `4 / (3 q)` for ALL `2 ≤ q ≤ 17` (Helium B2):**
Unconditional exact bound `3 * q * r ≤ 4 * |V|` for all `2 ≤ q ≤ 17` and all finite nonempty
`QFree q` digraphs with `δ⁺(D) ≥ r`. -/
theorem ch_twoball_beats_four_thirds_smallQ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq2 : 2 ≤ q) (hq17 : q ≤ 17)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    3 * q * r ≤ 4 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hρ_lt : 4 / (3 * (q : ℝ)) < (r : ℝ) / (Fintype.card V : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    have hcast : (4 : ℝ) * (Fintype.card V : ℝ) < 3 * (q : ℝ) * (r : ℝ) := by exact_mod_cast hgt
    linarith only [hcast]
  have hbase_nn : 0 ≤ 1 - (r : ℝ) / (Fintype.card V : ℝ) := by
    let v0 : V := Classical.arbitrary V
    have hle : r ≤ Fintype.card V := by
      calc r ≤ DATG.Targets.CH.outDeg D v0 := hdeg v0
        _ ≤ Fintype.card V := Finset.card_le_univ _
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle
  have h1 := pow_le_pow_left₀ hbase_nn (sub_le_sub_left hρ_lt.le 1) (q / 2)
  have h2 := pow_le_pow_left₀ hbase_nn (sub_le_sub_left hρ_lt.le 1) ((q + 1) / 2)
  have hge := ch_allQ_twoball_disjoint_bound hq2 hQ hdeg
  have hlt : (1 - 4 / (3 * (q : ℝ))) ^ (q / 2) + (1 - 4 / (3 * (q : ℝ))) ^ ((q + 1) / 2) < 1 := by
    interval_cases q <;> norm_num
  linarith only [h1, h2, hge, hlt]

end BallGrowth

/-! ## Section 2: Complex Schur Triangularization & Non-Normal Spectral `CH(q)` Closures (Helium B2) -/

section NonNormalSpectral

open DATG.Core.Coverage
open DATG.Core.SpectralGap
open DATG.Core.SpectralPerron

/-- Complex Frobenius norm squared `∑ i, ∑ j, ‖M i j‖^2`. -/
private noncomputable def cfrobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

private lemma cfrobSq_eq_trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    cfrobSq M = ((Mᴴ * M).trace).re := by
  simp only [cfrobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.sq_norm, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cfrobSq_unitary_conj {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ)
    (_hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    cfrobSq (Uᴴ * M * U) = cfrobSq M := by
  rw [cfrobSq_eq_trace_re, cfrobSq_eq_trace_re]
  congr 1
  have h1 : (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * (Mᴴ * M) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [show U * (Uᴴ * (M * U)) = (U * Uᴴ) * (M * U) by simp [Matrix.mul_assoc], hU2, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]

private lemma upperTri_pow_diag {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    ∀ k : ℕ, (∀ i j : Fin n, j < i → (T ^ k) i j = 0) ∧
      (∀ i : Fin n, (T ^ k) i i = (T i i) ^ k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun i j h => ?_, fun i => by simp⟩
    simp [ne_of_gt h]
  | succ k ih =>
    rcases ih with ⟨hlow, hdiag⟩
    rw [pow_succ]
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hir : r < i
      · rw [hlow i r hir, zero_mul]
      · have hjr : j < r := lt_of_lt_of_le hji (le_of_not_gt hir)
        rw [hT r j hjr, mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hdiag i, pow_succ]
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [hlow i r hlt, zero_mul]
        · rw [hT r i hgt, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Complete a unit vector `u₀ : EuclideanSpace ℂ (Fin (n + 1))` to a unitary matrix whose 0-th
column is `u₀`. -/
private lemma exists_unitary_first_col {n : ℕ} (u₀ : EuclideanSpace ℂ (Fin (n + 1)))
    (hu₀ : ‖u₀‖ = 1) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ i : Fin (n + 1), W i 0 = u₀ i := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := (Submodule.span ℂ {u₀})ᗮ
  have hu_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hdim_span : Module.finrank ℂ (Submodule.span ℂ {u₀}) = 1 :=
    finrank_span_singleton hu_ne
  have hdim_S : Module.finrank ℂ S = n := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {u₀})
    have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
    rw [hdim_span, hE] at hadd
    change 1 + Module.finrank ℂ S = n + 1 at hadd
    omega
  let bS : OrthonormalBasis (Fin n) ℂ S :=
    (stdOrthonormalBasis ℂ S).reindex (Fintype.equivFinOfCardEq (by simp [hdim_S]))
  let cols : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    Fin.cases u₀ (fun j => (bS j).1)
  have horth : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [cols, Fin.cases_zero, ite_true]
      rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    · simp only [cols, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ite_false]
      have hmem : (bS j').1 ∈ S := (bS j').2
      exact inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem)
    · simp only [cols, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero i', ite_false]
      have hmem : (bS i').1 ∈ S := (bS i').2
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    · simp only [cols, Fin.cases_succ, Fin.succ_inj]
      have h := orthonormal_iff_ite.mp bS.orthonormal i' j'
      simpa [Submodule.coe_inner] using h
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => cols j i
  have hW1 : Wᴴ * W = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp horth i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply]
    simpa [dotProduct, mul_comm] using h
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.mp hW1
  exact ⟨W, hW1, hW2, fun i => rfl⟩

/-- **Self-Contained Complex Schur Unitary Triangularization:**
For every `M : Matrix (Fin n) (Fin n) ℂ`, there exists a unitary matrix `U` such that
`Uᴴ * M * U` is upper triangular (`∀ i j, j < i → (Uᴴ * M * U) i j = 0`). -/
theorem exists_unitary_schur_upperTriangular :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ∀ i j : Fin n, j < i → (Uᴴ * M * U) i j = 0
  | 0, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | n + 1, M => by
    let f : Module.End ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Matrix.toEuclideanLin M
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u₀ : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      simp only [u₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
      exact inv_mul_cancel₀ hv_norm_pos.ne'
    have hu₀_eig : M *ᵥ (u₀.ofLp) = μ • (u₀.ofLp) := by
      have hv_eq : f v = μ • v := by
        rw [Module.End.genEigenspace_one] at hv_eig
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv_eig)
      have hv_mv : M *ᵥ v.ofLp = μ • v.ofLp := congr_arg WithLp.ofLp hv_eq
      change M *ᵥ (((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp) = μ • (((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp)
      rw [Matrix.mulVec_smul, hv_mv, smul_comm]
    obtain ⟨W, hW1, hW2, hWcol0⟩ := exists_unitary_first_col u₀ hu₀_norm
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Wᴴ * M * W
    have hN_col0 : ∀ i : Fin (n + 1), N i 0 = if i = 0 then μ else 0 := by
      intro i
      have hMW0 : (M * W) *ᵥ Pi.single 0 1 = μ • (W *ᵥ Pi.single 0 1) := by
        have hcol : W *ᵥ Pi.single 0 1 = u₀.ofLp := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hWcol0 r]
        rw [← Matrix.mulVec_mulVec, hcol, hu₀_eig]
      have hN0 : N *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        calc (Wᴴ * M * W) *ᵥ Pi.single 0 1
            = Wᴴ *ᵥ ((M * W) *ᵥ Pi.single 0 1) := by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = Wᴴ *ᵥ (μ • (W *ᵥ Pi.single 0 1)) := by rw [hMW0]
          _ = μ • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
          _ = μ • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
      have := congr_fun hN0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    let M' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => N i.succ j.succ
    obtain ⟨U', hU'1, hU'2, hT'⟩ := exists_unitary_schur_upperTriangular M'
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hV1 : Vᴴ * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V, Matrix.conjTranspose_apply]
      · simp [V, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
      · simp [V, Matrix.conjTranspose_apply, Fin.succ_ne_zero i']
      · simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_add, Fin.succ_inj]
        have := congr_fun (congr_fun hU'1 i') j'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hV2 : V * Vᴴ = 1 := mul_eq_one_comm.mp hV1
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := W * V
    have hU1 : Uᴴ * U = 1 := by
      calc (W * V)ᴴ * (W * V) = Vᴴ * (Wᴴ * W) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW1, Matrix.mul_one, hV1]
    have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
    have hUMU : Uᴴ * M * U = Vᴴ * N * V := by
      simp only [U, N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine ⟨U, hU1, hU2, fun i j hji => ?_⟩
    rw [hUMU]
    have hVN_col0 : ∀ r : Fin (n + 1), (Vᴴ * N) r 0 = if r = 0 then μ else 0 := by
      intro r
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [V, Matrix.conjTranspose_apply, hN_col0]
      · simp [V, Matrix.conjTranspose_apply, hN_col0, Fin.succ_ne_zero r']
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun i' => ?_) i hji
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      simp [V, hVN_col0, Fin.succ_ne_zero i']
    · intro hji'
      have hsub : j' < i' := Fin.succ_lt_succ_iff.mp hji'
      have hzero_term : (Vᴴ * N) i'.succ 0 * V 0 j'.succ = 0 := by simp [V]
      rw [hzero_term, zero_add]
      have hblk : ∑ r : Fin n, (Vᴴ * N) i'.succ r.succ * V r.succ j'.succ =
          (U'ᴴ * M' * U') i' j' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (Vᴴ * N) i'.succ r.succ = (U'ᴴ * M') i' r := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
          simp [V, M', Matrix.conjTranspose_apply]
        simp [h1, V]
      rw [hblk]
      exact hT' i' j' hsub

/-- **Largest Singular Value of a `d`-Regular Nonnegative Matrix:** `σ₁(A) ≤ d` by Cauchy–Schwarz. -/
theorem adjMatrix_singularVal1_le_deg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hnn : ∀ i j : V, 0 ≤ A i j)
    (hrow : ∀ i : V, ∑ j : V, A i j = d)
    (hcol : ∀ j : V, ∑ i : V, A i j = d) :
    singularVal1 A ≤ d := by
  have hsq : (singularVal1 A) ^ 2 ≤ d ^ 2 := by
    rw [singularVal1_sq, maxEig_le_iff]
    intro x
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
    have hrow_cs : ∀ i : V, ((A *ᵥ x) i) ^ 2 ≤ d * ∑ j : V, A i j * (x j) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j) * x j)
      have h1 : ∑ j : V, Real.sqrt (A i j) * (Real.sqrt (A i j) * x j) = (A *ᵥ x) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hnn i j)]
      have h2 : ∑ j : V, (Real.sqrt (A i j)) ^ 2 = d := by
        rw [← hrow i]
        exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn i j)
      have h3 : ∑ j : V, (Real.sqrt (A i j) * x j) ^ 2 = ∑ j : V, A i j * (x j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hnn i j)]
      rwa [h1, h2, h3] at h
    calc ∑ i : V, ((A *ᵥ x) i) ^ 2
        ≤ ∑ i : V, d * ∑ j : V, A i j * (x j) ^ 2 := Finset.sum_le_sum fun i _ => hrow_cs i
      _ = d * ∑ j : V, (∑ i : V, A i j) * (x j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = d ^ 2 * ∑ j : V, (x j) ^ 2 := by
          simp_rw [hcol, ← Finset.mul_sum]; ring
  nlinarith [singularVal1_nonneg A, hd]

/-- Nonnegativity of entries of `(adjMatrix D)^k` and exact vanishing of diagonal entries on
`QFree q` digraphs for all `1 ≤ k ≤ q`. -/
lemma trace_adjMatrix_pow_eq_zero_of_qFree {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q k : ℕ} (hQ : DATG.Targets.CH.QFree D q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (((adjMatrix D).map Complex.ofReal) ^ k).trace = 0 := by
  have hwalk : ∀ (m : ℕ) (u v : V),
      (((adjMatrix D).map Complex.ofReal) ^ m) u v ≠ 0 → DATG.Targets.CH.Walk D m u v := by
    intro m
    induction m with
    | zero =>
      intro u v hne
      simp only [pow_zero, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hne
      subst hne; exact DATG.Targets.CH.Walk.nil u
    | succ m ih =>
      intro u v hne
      rw [pow_succ', Matrix.mul_apply] at hne
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : ((adjMatrix D).map Complex.ofReal) u w ≠ 0 := left_ne_zero_of_mul hw
      have h2 : (((adjMatrix D).map Complex.ofReal) ^ m) w v ≠ 0 := right_ne_zero_of_mul hw
      have hadj : D.adj u w := by
        by_contra hnot
        exact h1 (by simp [adjMatrix, hnot])
      exact DATG.Targets.CH.Walk.cons hadj (ih w v h2)
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_contra hne
  exact hQ v k hk1 hkq (hwalk k v v hne)

/-- **Non-Normal Schur Decomposition for Any `d`-Regular `{0, 1}` Matrix:**
For ANY (not necessarily normal!) `d`-regular `{0, 1}` matrix `A` on a nonempty finite set `V`,
there exist complex non-Perron eigenvalues `lam : Fin (|V| - 1) → ℂ` satisfying:
1. `∀ k ≥ 1, ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i, (lam i) ^ k`;
2. `∑ i, ‖lam i‖ ^ 2 ≤ d * (|V| - d)` (Schur–Frobenius inequality);
3. `∀ i, ‖lam i‖ ≤ secondSingularVal A d` (non-normal SVD bound);
4. `∀ i, ‖lam i‖ ≤ d` (spectral disk bound). -/
theorem nonnormal_regular_schur_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i : V, ∑ j : V, A i j = d)
    (hcol : ∀ j : V, ∑ i : V, A i j = d) :
    ∃ lam : Fin (Fintype.card V - 1) → ℂ,
      (∀ k : ℕ, 1 ≤ k →
        ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i, (lam i) ^ k) ∧
      (∑ i, ‖lam i‖ ^ 2 ≤ d * ((Fintype.card V : ℝ) - d)) ∧
      (∀ i, ‖lam i‖ ≤ secondSingularVal A d) ∧
      (∀ i, ‖lam i‖ ≤ d) := by
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let m := n - 1
  have hm1 : m + 1 = n := by omega
  let e : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = m + 1)).symm
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.reindex e.symm e.symm
  let B : Matrix V V ℝ := deflate A (oneVec V) d
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B.reindex e.symm e.symm
  have hA'_row : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), A' i j = d := fun i => by
    change ∑ j : Fin (m + 1), A (e i) (e j) = d
    rw [Equiv.sum_comp e (fun v => A (e i) v)]; exact hrow (e i)
  have hA'_col : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), A' i j = d := fun j => by
    change ∑ i : Fin (m + 1), A (e i) (e j) = d
    rw [Equiv.sum_comp e (fun u => A u (e j))]; exact hcol (e j)
  have hA'_01 : ∀ i j : Fin (m + 1), A' i j = 0 ∨ A' i j = 1 := fun i j => h01 (e i) (e j)
  -- Build unitary `W` with column 0 = `(1/√n) • 1`.
  let u₀ : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun _ : Fin (m + 1) => ((Real.sqrt (n : ℝ))⁻¹ : ℂ))
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u₀, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcast : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hm1
      rw [hcast, mul_inv_cancel₀ hn_pos.ne']
    nlinarith [norm_nonneg u₀]
  obtain ⟨W, hW1, hW2, hWcol0⟩ := exists_unitary_first_col u₀ hu₀_norm
  have hW_e0 : W *ᵥ Pi.single 0 1 = u₀.ofLp := by
    ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hWcol0 r]
  let AC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := A'.map Complex.ofReal
  let BC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := B'.map Complex.ofReal
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Wᴴ * AC * W
  have hAC_u0 : AC *ᵥ u₀.ofLp = (d : ℂ) • u₀.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, AC, Matrix.map_apply, u₀, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hA'_row i]
  have hACh_u0 : ACᴴ *ᵥ u₀.ofLp = (d : ℂ) • u₀.ofLp := by
    ext j
    simp only [Matrix.mulVec, dotProduct, AC, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, u₀, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hA'_col j]
  have hN_col0 : ∀ i : Fin (m + 1), N i 0 = if i = 0 then (d : ℂ) else 0 := by
    intro i
    have h1 : N *ᵥ Pi.single 0 1 = (d : ℂ) • Pi.single 0 1 := by
      calc (Wᴴ * AC * W) *ᵥ Pi.single 0 1
          = Wᴴ *ᵥ (AC *ᵥ (W *ᵥ Pi.single 0 1)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Wᴴ *ᵥ ((d : ℂ) • u₀.ofLp) := by rw [hW_e0, hAC_u0]
        _ = (d : ℂ) • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by
              rw [← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
    have := congr_fun h1 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hN_row0 : ∀ j : Fin (m + 1), N 0 j = if j = 0 then (d : ℂ) else 0 := by
    intro j
    have h1 : Nᴴ *ᵥ Pi.single 0 1 = (d : ℂ) • Pi.single 0 1 := by
      calc (Wᴴ * AC * W)ᴴ *ᵥ Pi.single 0 1
          = Wᴴ *ᵥ (ACᴴ *ᵥ (W *ᵥ Pi.single 0 1)) := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Wᴴ *ᵥ ((d : ℂ) • u₀.ofLp) := by rw [hW_e0, hACh_u0]
        _ = (d : ℂ) • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by
              rw [← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
    have h2 := congr_arg star (congr_fun h1 j)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pi.smul_apply, smul_eq_mul, star_star] at h2
    rw [h2]; by_cases hj : j = 0 <;> simp [hj, Complex.conj_ofReal]
  -- Block `M'` is the `(1⊥)` compression of both `A` and `B = A - (d / n) J`!
  let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => N i.succ j.succ
  have hWBW : ∀ i j : Fin (m + 1),
      (Wᴴ * BC * W) i j =
        Fin.cases (0 : ℂ) (fun i' => Fin.cases (0 : ℂ) (fun j' => M' i' j') j) i := by
    have hJ : BC = AC - ((d / (n : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ)) (fun _ : Fin (m + 1) => (1 : ℂ)) := by
      ext i j
      simp only [BC, AC, B', A', B, deflate_oneVec_eq, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
        smul_eq_mul, mul_one, Matrix.vecMulVec_apply]
      push_cast; rfl
    have hW1' : Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ)) =
        (Real.sqrt (n : ℝ) : ℂ) • Pi.single 0 1 := by
      have hone : (fun _ : Fin (m + 1) => (1 : ℂ)) = (Real.sqrt (n : ℝ) : ℂ) • u₀.ofLp := by
        ext r; simp only [u₀, Pi.smul_apply, smul_eq_mul]
        have hs : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
        symm; exact mul_inv_cancel₀ hs
      rw [hone, ← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hW1, Matrix.one_mulVec]
    have hWJW : Wᴴ * Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ))
        (fun _ : Fin (m + 1) => (1 : ℂ)) * W =
        (n : ℂ) • Matrix.vecMulVec (Pi.single 0 (1 : ℂ)) (Pi.single 0 (1 : ℂ)) := by
      ext i j
      have hl : (Wᴴ * Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ))
          (fun _ : Fin (m + 1) => (1 : ℂ)) * W) i j =
          (Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ))) i *
            star ((Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ))) j) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, mul_one, Finset.sum_mul, Finset.mul_sum,
          star_sum, star_star]
      rw [hl, hW1']
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.single_apply, Complex.star_def]
      have hsq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hn_pos.le
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, hsq]
    have hmat : Wᴴ * BC * W = N - (d : ℂ) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
      rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWJW, smul_smul]
      have hdn : ((d / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) = (d : ℂ) := by
        push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn_pos.ne']
      rw [hdn]
    intro i j
    rw [hmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hN_col0]
    · simp [hN_row0]
    · simp [hN_col0, Fin.succ_ne_zero i']
    · simp [M', Fin.succ_ne_zero i', Fin.succ_ne_zero j']
  obtain ⟨U', hU'1, hU'2, hT'⟩ := exists_unitary_schur_upperTriangular M'
  let T' : Matrix (Fin m) (Fin m) ℂ := U'ᴴ * M' * U'
  let lam : Fin m → ℂ := fun i => T' i i
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
  have hP1 : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply]
    · simp [P, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
    · simp [P, Matrix.conjTranspose_apply, Fin.succ_ne_zero i']
    · simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_add, Fin.succ_inj]
      have := congr_fun (congr_fun hU'1 i') j'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hP2 : P * Pᴴ = 1 := mul_eq_one_comm.mp hP1
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := W * P
  have hQ1 : Qᴴ * Q = 1 := by
    calc (W * P)ᴴ * (W * P) = Pᴴ * (Wᴴ * W) * P := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW1, Matrix.mul_one, hP1]
  have hQ2 : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ1
  let TA : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * AC * Q
  have hTA_eq : ∀ i j : Fin (m + 1),
      TA i j = Fin.cases (Fin.cases (d : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => T' i' j') j) i := by
    intro i j
    have h1 : TA = Pᴴ * N * P := by simp only [TA, Q, N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hN_row0]
    · simp only [P, Fin.cases_zero, Fin.cases_succ, mul_zero, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.of_apply, zero_add,
        star_one, star_zero, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ => by simp [hN_row0, Fin.succ_ne_zero r]
    · simp only [P, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_zero, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun r _ => by simp [hN_col0, Fin.succ_ne_zero r]
    · have h0 : (Pᴴ * N) i'.succ 0 * P 0 j'.succ = 0 := by simp [P]
      rw [h0, zero_add]
      change ∑ r : Fin m, (Pᴴ * N) i'.succ r.succ * U' r j' = (U'ᴴ * M' * U') i' j'
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
      simp [P, M', Matrix.conjTranspose_apply]
  have hTB_eq : ∀ i j : Fin (m + 1),
      (Qᴴ * BC * Q) i j = Fin.cases (0 : ℂ)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => T' i' j') j) i := by
    intro i j
    have h1 : Qᴴ * BC * Q = Pᴴ * (Wᴴ * BC * W) * P := by
      simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · have h0 : (Pᴴ * (Wᴴ * BC * W)) i'.succ 0 * P 0 j'.succ = 0 := by simp [P]
      rw [h0, zero_add]
      change ∑ r : Fin m, (Pᴴ * (Wᴴ * BC * W)) i'.succ r.succ * U' r j' = (U'ᴴ * M' * U') i' j'
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
      simp [P, hWBW, M', Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- 1. Power-trace identity!
  have htrace : ∀ k : ℕ, 1 ≤ k →
      ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i : Fin m, (lam i) ^ k := by
    intro k _
    have hTA_ut : ∀ i j : Fin (m + 1), j < i → TA i j = 0 := fun i j hji => by
      rw [hTA_eq]
      refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun i' => ?_) i hji
      refine Fin.cases (fun _ => rfl) (fun j' h => hT' i' j' (Fin.succ_lt_succ_iff.mp h)) j
    have hpow_conj : ∀ l : ℕ, TA ^ l = Qᴴ * (AC ^ l) * Q := by
      intro l
      induction l with
      | zero => simp [hQ1]
      | succ l ih =>
        rw [pow_succ, pow_succ, ih]
        simp only [TA, Matrix.mul_assoc]
        rw [show Q * (Qᴴ * (AC * Q)) = (Q * Qᴴ) * (AC * Q) by simp [Matrix.mul_assoc],
          hQ2, Matrix.one_mul]
    have htr_reidx : ((A.map Complex.ofReal) ^ k).trace = (AC ^ k).trace := by
      have hAC_re : AC = (A.map Complex.ofReal).reindex e.symm e.symm := rfl
      have hpow_re : ∀ l : ℕ, AC ^ l = ((A.map Complex.ofReal) ^ l).reindex e.symm e.symm := by
        intro l
        rw [hAC_re]
        induction l with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ l ih =>
          rw [pow_succ, pow_succ, ih]
          ext i j
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
          exact Equiv.sum_comp e
            (fun x => ((A.map Complex.ofReal) ^ l) (e i) x * (A.map Complex.ofReal) x (e j))
      rw [hpow_re k]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact (Equiv.sum_comp e (fun x => ((A.map Complex.ofReal) ^ k) x x)).symm
    rw [htr_reidx, show (AC ^ k).trace = (TA ^ k).trace by
      rw [hpow_conj k, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]]
    simp only [Matrix.trace, Matrix.diag_apply]
    have hd_pow := (upperTri_pow_diag TA hTA_ut k).2
    simp_rw [hd_pow, Fin.sum_univ_succ]
    simp [hTA_eq, lam]
  -- 2. Schur–Frobenius inequality!
  have hfrob : ∑ i : Fin m, ‖lam i‖ ^ 2 ≤ d * ((n : ℝ) - d) := by
    let TB : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * BC * Q
    have hdiag_le : ∀ i : Fin m, ‖lam i‖ ^ 2 ≤ ∑ j : Fin (m + 1), ‖TB i.succ j‖ ^ 2 := by
      intro i
      have hdiag : ‖lam i‖ ^ 2 = ‖TB i.succ i.succ‖ ^ 2 := by simp [TB, hTB_eq, lam]
      rw [hdiag]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖TB i.succ j‖) (Finset.mem_univ i.succ)
    have h1 : ∑ i : Fin m, ‖lam i‖ ^ 2 ≤ cfrobSq TB := by
      unfold cfrobSq
      rw [Fin.sum_univ_succ]
      exact (Finset.sum_le_sum fun i _ => hdiag_le i).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _))
    have h2 : cfrobSq TB = cfrobSq BC := cfrobSq_unitary_conj Q BC hQ1 hQ2
    have h3 : cfrobSq BC = frobSq B := by
      unfold cfrobSq frobSq
      change ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖(B (e i) (e j) : ℂ)‖ ^ 2 = _
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B (e i) (e j) ^ 2
          = ∑ i : Fin (m + 1), ∑ v : V, B (e i) v ^ 2 :=
              Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun v : V => B (e i) v ^ 2)
        _ = ∑ u : V, ∑ v : V, B u v ^ 2 :=
              Equiv.sum_comp e (fun u : V => ∑ v : V, B u v ^ 2)
    have h4 : frobSq B = d * ((n : ℝ) - d) := by
      change frobSq (deflate A (oneVec V) d) = _
      rw [deflate_oneVec_eq]
      unfold frobSq
      have hsqA : ∀ i j : V, (A i j) ^ 2 = A i j := fun i j => by
        rcases h01 i j with h | h <;> simp [h]
      have hexp : ∀ i j : V,
          ((A - (d / (n : ℝ)) • allOnesMat V) i j) ^ 2 =
            A i j - 2 * (d / (n : ℝ)) * A i j + (d / (n : ℝ)) ^ 2 := fun i j => by
        change (A i j - (d / (n : ℝ)) * 1) ^ 2 = _
        nlinarith [hsqA i j]
      have hrow_sum : ∀ i : V, ∑ j : V, ((A - (d / (n : ℝ)) • allOnesMat V) i j) ^ 2 =
          d - 2 * (d / (n : ℝ)) * d + (n : ℝ) * (d / (n : ℝ)) ^ 2 := fun i => by
        rw [Finset.sum_congr rfl fun j _ => hexp i j,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun i _ => hrow_sum i]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    linarith only [h1, h2, h3, h4]
  -- 3 & 4. Every `lam i` is a complex eigenvalue of both `B` and `A`!
  have heig_B : ∀ i : Fin m, ∃ z : V → ℂ, z ≠ 0 ∧ (B.map Complex.ofReal) *ᵥ z = lam i • z := by
    intro i
    have hdet : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hut : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).BlockTriangular id := by
        intro a b hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hba : b < a := hab
        have hTab : T' a b = 0 := hT' a b hba
        simp [hTab, ne_of_gt hba]
      rw [Matrix.det_of_isUpperTriangular hut]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lam])
    obtain ⟨y, hy_ne, hy_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hT'y : T' *ᵥ y = lam i • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy_eq
      exact hy_eq
    let yext : Fin (m + 1) → ℂ := Fin.cases 0 y
    have hyext_ne : yext ≠ 0 := by
      intro h0; apply hy_ne; funext j; exact congr_fun h0 j.succ
    let z' : Fin (m + 1) → ℂ := Q *ᵥ yext
    have hz'_ne : z' ≠ 0 := by
      intro h0; apply hyext_ne
      calc yext = (Qᴴ * Q) *ᵥ yext := by rw [hQ1, Matrix.one_mulVec]
        _ = Qᴴ *ᵥ z' := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hTB_yext : (Qᴴ * BC * Q) *ᵥ yext = lam i • yext := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [hTB_eq, yext]
      · simp only [hTB_eq, yext, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul]
        exact congr_fun hT'y r'
    have hBC_z' : BC *ᵥ z' = lam i • z' := by
      calc BC *ᵥ (Q *ᵥ yext)
          = (Q * Qᴴ) *ᵥ (BC *ᵥ (Q *ᵥ yext)) := by rw [hQ2, Matrix.one_mulVec]
        _ = Q *ᵥ ((Qᴴ * BC * Q) *ᵥ yext) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Q *ᵥ (lam i • yext) := by rw [hTB_yext]
        _ = lam i • z' := Matrix.mulVec_smul _ _ _
    let z : V → ℂ := fun v => z' (e.symm v)
    refine ⟨z, fun h0 => hz'_ne (funext fun r => by simpa [z] using congr_fun h0 (e r)), ?_⟩
    ext v
    have h1 := congr_fun hBC_z' (e.symm v)
    simp only [Matrix.mulVec, dotProduct, BC, B', Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    simpa [z, Equiv.apply_symm_apply] using
      (Equiv.sum_comp e (fun u : V => ((B v u : ℝ) : ℂ) * z u)).symm
  have hsigma2 : ∀ i : Fin m, ‖lam i‖ ≤ secondSingularVal A d := by
    intro i
    obtain ⟨z, hz_ne, hz_eig⟩ := heig_B i
    exact complex_eig_norm_le_sigma1 B hz_ne hz_eig
  have hdisk : ∀ i : Fin m, ‖lam i‖ ≤ d := by
    intro i
    -- Use `TA` directly on `yext` (same eigenvector, since `yext 0 = 0`!).
    have hdet : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hut : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).BlockTriangular id := by
        intro a b hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hba : b < a := hab
        have hTab : T' a b = 0 := hT' a b hba
        simp [hTab, ne_of_gt hba]
      rw [Matrix.det_of_isUpperTriangular hut]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lam])
    obtain ⟨y, hy_ne, hy_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hT'y : T' *ᵥ y = lam i • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy_eq
      exact hy_eq
    let yext : Fin (m + 1) → ℂ := Fin.cases 0 y
    have hyext_ne : yext ≠ 0 := by
      intro h0; apply hy_ne; funext j; exact congr_fun h0 j.succ
    let z' : Fin (m + 1) → ℂ := Q *ᵥ yext
    have hz'_ne : z' ≠ 0 := by
      intro h0; apply hyext_ne
      calc yext = (Qᴴ * Q) *ᵥ yext := by rw [hQ1, Matrix.one_mulVec]
        _ = Qᴴ *ᵥ z' := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hTA_yext : TA *ᵥ yext = lam i • yext := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [hTA_eq, yext]
      · simp only [hTA_eq, yext, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul]
        exact congr_fun hT'y r'
    have hAC_z' : AC *ᵥ z' = lam i • z' := by
      calc AC *ᵥ (Q *ᵥ yext)
          = (Q * Qᴴ) *ᵥ (AC *ᵥ (Q *ᵥ yext)) := by rw [hQ2, Matrix.one_mulVec]
        _ = Q *ᵥ (TA *ᵥ yext) := by
              simp only [TA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Q *ᵥ (lam i • yext) := by rw [hTA_yext]
        _ = lam i • z' := Matrix.mulVec_smul _ _ _
    let z : V → ℂ := fun v => z' (e.symm v)
    have hz_ne : z ≠ 0 := fun h0 => hz'_ne (funext fun r => by simpa [z] using congr_fun h0 (e r))
    have hz_eig : (A.map Complex.ofReal) *ᵥ z = lam i • z := by
      ext v
      have h1 := congr_fun hAC_z' (e.symm v)
      simp only [Matrix.mulVec, dotProduct, AC, A', Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]
      simpa [z, Equiv.apply_symm_apply] using
        (Equiv.sum_comp e (fun u : V => ((A v u : ℝ) : ℂ) * z u)).symm
    have hnnA : ∀ u v : V, 0 ≤ A u v := fun u v => by rcases h01 u v with h | h <;> linarith
    exact (complex_eig_norm_le_sigma1 A hz_ne hz_eig).trans
      (adjMatrix_singularVal1_le_deg A hd hnnA hrow hcol)
  exact ⟨lam, htrace, hfrob, hsigma2, hdisk⟩

/-- **Non-Normal Schur-Trace `σ₂` Lower Bound (Helium B2):**
For ANY (not necessarily normal!) `d`-regular `QFree q` digraph `D` (`q ≥ 3`),
`d^(q - 1) ≤ σ₂(A_D, d)^(q - 2) * (|V| - d)`. -/
theorem ch_nonnormal_schur_trace_sigma2_lb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q d : ℕ} (hq : 3 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hout : ∀ v : V, (D.outN {v}).card = d)
    (hin : ∀ v : V, (D.inN {v}).card = d) :
    (d : ℝ) ^ (q - 1) ≤
      (secondSingularVal (adjMatrix D) (d : ℝ)) ^ (q - 2) * ((Fintype.card V : ℝ) - (d : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hq1 : q - 1 ≠ 0 := by omega
    simp only [Nat.cast_zero, zero_pow hq1, sub_zero]
    exact mul_nonneg (pow_nonneg (secondSingularVal_nonneg _ _) _) (Nat.cast_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  let A := adjMatrix D
  have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := fun i j => by
    simp only [A, adjMatrix]; split_ifs <;> simp
  have hrow : ∀ i : V, ∑ j : V, A i j = (d : ℝ) := fun i => by rw [adjMatrix_row_sum, hout i]
  have hcol : ∀ j : V, ∑ i : V, A i j = (d : ℝ) := fun j => by rw [adjMatrix_col_sum, hin j]
  obtain ⟨lam, htr, hfrob, hσ2, _⟩ := nonnormal_regular_schur_decomp A hd_pos.le h01 hrow hcol
  have htrq : (((d : ℝ) : ℂ)) ^ q + ∑ i, (lam i) ^ q = 0 := by
    rw [← htr q (by omega)]
    exact trace_adjMatrix_pow_eq_zero_of_qFree hQ (by omega) le_rfl
  set σ : ℝ := secondSingularVal A (d : ℝ)
  have hσ_nn : 0 ≤ σ := secondSingularVal_nonneg A (d : ℝ)
  have hnorm_eq : (d : ℝ) ^ q = ‖∑ i, (lam i) ^ q‖ := by
    have hsum : ∑ i, (lam i) ^ q = -((((d : ℝ) : ℂ)) ^ q) := eq_neg_of_add_eq_zero_right htrq
    rw [hsum, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  have hbound : (d : ℝ) ^ q ≤ σ ^ (q - 2) * ∑ i, ‖lam i‖ ^ 2 := by
    calc (d : ℝ) ^ q = ‖∑ i, (lam i) ^ q‖ := hnorm_eq
      _ ≤ ∑ i, ‖(lam i) ^ q‖ := norm_sum_le _ _
      _ = ∑ i, ‖lam i‖ ^ (q - 2) * ‖lam i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_pow, ← pow_add, show q - 2 + 2 = q by omega]
      _ ≤ ∑ i, σ ^ (q - 2) * ‖lam i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hσ2 i) _) (sq_nonneg _)
      _ = σ ^ (q - 2) * ∑ i, ‖lam i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hstep : (d : ℝ) ^ q ≤ σ ^ (q - 2) * ((d : ℝ) * ((Fintype.card V : ℝ) - (d : ℝ))) :=
    hbound.trans (mul_le_mul_of_nonneg_left hfrob (pow_nonneg hσ_nn _))
  have hdq : (d : ℝ) ^ q = (d : ℝ) * (d : ℝ) ^ (q - 1) := by
    have : q = 1 + (q - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  rw [hdq] at hstep
  have hstep' : (d : ℝ) * (d : ℝ) ^ (q - 1) ≤
      (d : ℝ) * (σ ^ (q - 2) * ((Fintype.card V : ℝ) - (d : ℝ))) := by linarith only [hstep]
  exact le_of_mul_le_mul_left hstep' hd_pos

/-- **Non-Normal SVD `α`-Gap `CH(q)` Bound (Helium B2):**
If `σ₂(A_D, d) ≤ α * d` (`α > 0`, `q ≥ 3`) on a `d`-regular `QFree q` digraph `D`, then
`d * (1 + α^(q - 2)) ≤ α^(q - 2) * |V|`. -/
theorem ch_nonnormal_svd_alpha_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q d : ℕ} {α : ℝ} (hq : 3 ≤ q) (hα : 0 < α)
    (hQ : DATG.Targets.CH.QFree D q)
    (hout : ∀ v : V, (D.outN {v}).card = d)
    (hin : ∀ v : V, (D.inN {v}).card = d)
    (hgap : secondSingularVal (adjMatrix D) (d : ℝ) ≤ α * (d : ℝ)) :
    (d : ℝ) * (1 + α ^ (q - 2)) ≤ α ^ (q - 2) * (Fintype.card V : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0; simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (pow_nonneg hα.le _) (Nat.cast_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hd_lt_n : d < Fintype.card V := by
    let v0 : V := Classical.arbitrary V
    have h1 := hout v0
    have h2 : (D.outN {v0}).card ≤ Fintype.card V - 1 := by
      have hsub : D.outN {v0} ⊆ Finset.univ.erase v0 := by
        intro u hu; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
        intro heq; subst heq; exact D.loopless _ (DATG.Targets.CH.mem_outN.mp hu)
      calc (D.outN {v0}).card ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
    omega
  have hnd_nn : 0 ≤ (Fintype.card V : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hd_lt_n.le
    linarith
  have hlb := ch_nonnormal_schur_trace_sigma2_lb hq hQ hout hin
  have hpow := pow_le_pow_left₀ (secondSingularVal_nonneg _ _) hgap (q - 2)
  have h1 : (d : ℝ) ^ (q - 1) ≤ (α * (d : ℝ)) ^ (q - 2) * ((Fintype.card V : ℝ) - (d : ℝ)) :=
    hlb.trans (mul_le_mul_of_nonneg_right hpow hnd_nn)
  rw [mul_pow] at h1
  have hdq : (d : ℝ) ^ (q - 1) = (d : ℝ) ^ (q - 2) * (d : ℝ) := by
    have : q - 1 = (q - 2) + 1 := by omega
    rw [this, pow_succ]
  rw [hdq] at h1
  have h2 : (d : ℝ) ^ (q - 2) * (d : ℝ) ≤
      (d : ℝ) ^ (q - 2) * (α ^ (q - 2) * ((Fintype.card V : ℝ) - (d : ℝ))) := by linarith only [h1]
  have h3 := le_of_mul_le_mul_left h2 (pow_pos hd_pos _)
  linarith only [h3]

/-- **Exact Non-Normal `σ₂ ≤ d / 2` `CH(q)` Closure (Helium B2):**
For ALL `q ≥ 3` and ANY (possibly non-normal!) `d`-regular `QFree q` digraph `D`,
`σ₂(A_D, d) ≤ (1 / 2) * d` implies exact `CH(q)`: **`q * d + 1 ≤ |V|`**! -/
theorem ch_nonnormal_svd_half_exact {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q d : ℕ} (hq : 3 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hout : ∀ v : V, (D.outN {v}).card = d)
    (hin : ∀ v : V, (D.inN {v}).card = d)
    (hgap : secondSingularVal (adjMatrix D) (d : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ)) :
    q * d + 1 ≤ Fintype.card V := by
  by_cases hd0 : d = 0
  · subst hd0; simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V))
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  by_cases hq3 : q = 3
  · subst hq3
    -- At `q = 3`, `α = 1/2` gives `3 * d ≤ |V|`; equality is ruled out by `Tr(A) = Tr(A^2) = Tr(A^3) = 0`!
    have h3d : 3 * d ≤ Fintype.card V := by
      have h := ch_nonnormal_svd_alpha_bound (by decide : 3 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2)
        hQ hout hin hgap
      have hcast : (3 : ℝ) * (d : ℝ) ≤ (Fintype.card V : ℝ) := by norm_num at h; linarith
      exact_mod_cast hcast
    by_contra hlt
    have hneq : Fintype.card V = 3 * d := by omega
    let A := adjMatrix D
    have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, adjMatrix]; split_ifs <;> simp
    have hrow : ∀ i : V, ∑ j : V, A i j = (d : ℝ) := fun i => by rw [adjMatrix_row_sum, hout i]
    have hcol : ∀ j : V, ∑ i : V, A i j = (d : ℝ) := fun j => by rw [adjMatrix_col_sum, hin j]
    obtain ⟨lam, htr, hfrob, hσ2, _⟩ := nonnormal_regular_schur_decomp A hd_pos.le h01 hrow hcol
    have hnR : (Fintype.card V : ℝ) = 3 * (d : ℝ) := by exact_mod_cast hneq
    rw [hnR] at hfrob
    have htr1 : ∑ i, lam i = -(((d : ℝ) : ℂ)) := by
      have h0 : ((A.map Complex.ofReal) ^ 1).trace = 0 :=
        trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide) (by decide)
      rw [htr 1 (by decide), pow_one] at h0
      simp only [pow_one] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have htr2 : ∑ i, (lam i) ^ 2 = -((((d : ℝ) : ℂ)) ^ 2) := by
      have h0 : ((A.map Complex.ofReal) ^ 2).trace = 0 :=
        trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide) (by decide)
      rw [htr 2 (by decide)] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have htr3 : ∑ i, (lam i) ^ 3 = -((((d : ℝ) : ℂ)) ^ 3) := by
      have h0 : ((A.map Complex.ofReal) ^ 3).trace = 0 :=
        trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide) (by decide)
      rw [htr 3 (by decide)] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hre1 : ∑ i, (lam i).re = -(d : ℝ) := by
      have := congr_arg Complex.re htr1
      simpa [Complex.re_sum] using this
    have hre2 : ∑ i, ((lam i) ^ 2).re = -(d : ℝ) ^ 2 := by
      have h := congr_arg Complex.re htr2
      have hd2 : ((((d : ℝ) : ℂ)) ^ 2).re = (d : ℝ) ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Complex.re_sum, Complex.neg_re, hd2] at h; exact h
    have hre3 : ∑ i, ((lam i) ^ 3).re = -(d : ℝ) ^ 3 := by
      have h := congr_arg Complex.re htr3
      have hd3 : ((((d : ℝ) : ℂ)) ^ 3).re = (d : ℝ) ^ 3 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Complex.re_sum, Complex.neg_re, hd3] at h; exact h
    have hnorm_le : ∀ i, ‖lam i‖ ≤ (d : ℝ) / 2 := fun i => by linarith [hσ2 i, hgap]
    -- Every term `((d/2) * ‖λ_i‖^2 + Re(λ_i^3)) ≥ 0` and their sum is `≤ 0`, forcing all terms `= 0`!
    have hterm_nn : ∀ i, 0 ≤ ((d : ℝ) / 2) * ‖lam i‖ ^ 2 + ((lam i) ^ 3).re := by
      intro i
      have h1 : -‖lam i‖ ^ 3 ≤ ((lam i) ^ 3).re := by
        have hre_le : |((lam i) ^ 3).re| ≤ ‖(lam i) ^ 3‖ := Complex.abs_re_le_norm _
        rw [norm_pow] at hre_le
        linarith [(abs_le.mp hre_le).1]
      have h2 : ‖lam i‖ ^ 3 ≤ ((d : ℝ) / 2) * ‖lam i‖ ^ 2 := by
        have : ‖lam i‖ ^ 3 = ‖lam i‖ * ‖lam i‖ ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (hnorm_le i) (sq_nonneg _)
      linarith only [h1, h2]
    have hsum_le0 : ∑ i, (((d : ℝ) / 2) * ‖lam i‖ ^ 2 + ((lam i) ^ 3).re) ≤ 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hre3]
      nlinarith only [hfrob, hd_pos]
    have hterm_eq0 : ∀ i, ((d : ℝ) / 2) * ‖lam i‖ ^ 2 + ((lam i) ^ 3).re = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp
        (le_antisymm hsum_le0 (Finset.sum_nonneg fun j _ => hterm_nn j)) i (Finset.mem_univ i)
    -- Therefore every `lam i` is either `0`, `-d/2`, or `(d/2) e^{±iπ/3}`, so `2 Re(λ_i^2) + ‖λ_i‖^2 ≥ 0`!
    have hquad_nn : ∀ i, 0 ≤ 2 * ((lam i) ^ 2).re + ‖lam i‖ ^ 2 := by
      intro i
      set z := lam i
      have h0 := hterm_eq0 i
      set x := z.re
      set y := z.im
      have hn2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hr2 : (z ^ 2).re = x ^ 2 - y ^ 2 := by rw [sq, Complex.mul_re]; ring
      have hr3 : (z ^ 3).re = x ^ 3 - 3 * x * y ^ 2 := by
        rw [show z ^ 3 = z * (z * z) by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
      rw [hn2, hr3] at h0
      have h1 : ‖z‖ ^ 3 ≤ ((d : ℝ) / 2) * ‖z‖ ^ 2 := by
        have : ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (hnorm_le i) (sq_nonneg _)
      have h2 : -‖z‖ ^ 3 ≤ (z ^ 3).re := by
        have hre_le := Complex.abs_re_le_norm (z ^ 3)
        rw [norm_pow] at hre_le; linarith [(abs_le.mp hre_le).1]
      rw [hr3] at h2
      have heq_norm : ‖z‖ ^ 3 = ((d : ℝ) / 2) * ‖z‖ ^ 2 := by
        rw [hn2] at h1 ⊢
        linarith only [h0, h1, h2]
      by_cases hz0 : ‖z‖ = 0
      · have hxy0 : x ^ 2 + y ^ 2 = 0 := by rw [← hn2, hz0]; norm_num
        rw [hr2, hn2]; nlinarith only [hxy0]
      · have hnorm_eq_d2 : ‖z‖ = (d : ℝ) / 2 := by
          have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
          have hfac0 : ‖z‖ ^ 2 * (‖z‖ - (d : ℝ) / 2) = 0 := by linarith only [heq_norm]
          rcases mul_eq_zero.mp hfac0 with hsq0 | hsub0
          · nlinarith only [hsq0, hzpos]
          · linarith only [hsub0]
        have hxy_eq : x ^ 2 + y ^ 2 = ((d : ℝ) / 2) ^ 2 := by rw [← hn2, hnorm_eq_d2]
        have hfac : x ^ 3 - 3 * x * y ^ 2 + ((d : ℝ) / 2) ^ 3 =
            (x + (d : ℝ) / 2) * (2 * x - (d : ℝ) / 2) ^ 2 := by
          have hy2 : y ^ 2 = ((d : ℝ) / 2) ^ 2 - x ^ 2 := by linarith only [hxy_eq]
          rw [hy2]; ring
        have hc0 : (x + (d : ℝ) / 2) * (2 * x - (d : ℝ) / 2) ^ 2 = 0 := by
          rw [← hfac]; rw [hxy_eq] at h0; nlinarith only [h0]
        rcases mul_eq_zero.mp hc0 with hx1 | hx2
        · -- `x = -d/2, y = 0`
          have hx : x = -((d : ℝ) / 2) := by linarith only [hx1]
          have hy2 : y ^ 2 = 0 := by rw [hx] at hxy_eq; nlinarith only [hxy_eq]
          rw [hr2, hn2]; nlinarith only [hx, hy2]
        · -- `x = d/4, y^2 = 3/16 d^2`
          have hx_eq : x = (d : ℝ) / 4 := by
            have := sq_eq_zero_iff.mp hx2; linarith only [this]
          have hy2 : y ^ 2 = 3 * ((d : ℝ) / 4) ^ 2 := by rw [hx_eq] at hxy_eq; linarith only [hxy_eq]
          rw [hr2, hn2, hx_eq, hy2]; linarith
    have hquad_sum_le0 : ∑ i, (2 * ((lam i) ^ 2).re + ‖lam i‖ ^ 2) ≤ 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hre2]
      nlinarith only [hfrob, hd_pos]
    have hquad_eq0 : ∀ i, 2 * ((lam i) ^ 2).re + ‖lam i‖ ^ 2 = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hquad_nn j).mp
        (le_antisymm hquad_sum_le0 (Finset.sum_nonneg fun j _ => hquad_nn j)) i (Finset.mem_univ i)
    -- Every `lam i` then has `Re(lam i) ≥ 0`!
    have hre_nn : ∀ i, 0 ≤ (lam i).re := by
      intro i
      set z := lam i
      have h0 := hterm_eq0 i
      have hq0 := hquad_eq0 i
      set x := z.re
      set y := z.im
      have hn2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hr2 : (z ^ 2).re = x ^ 2 - y ^ 2 := by rw [sq, Complex.mul_re]; ring
      have hr3 : (z ^ 3).re = x ^ 3 - 3 * x * y ^ 2 := by
        rw [show z ^ 3 = z * (z * z) by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
      rw [hr2, hn2] at hq0
      rw [hn2, hr3] at h0
      have hy2 : y ^ 2 = 3 * x ^ 2 := by linarith only [hq0]
      rw [hy2] at h0
      have hfac0 : x ^ 2 * ((d : ℝ) - 4 * x) = 0 := by linarith only [h0]
      rcases mul_eq_zero.mp hfac0 with hx2 | hx4
      · have : x = 0 := by nlinarith only [hx2]
        linarith only [this]
      · linarith only [hx4, hd_pos]
    have hsum_nn : 0 ≤ ∑ i, (lam i).re := Finset.sum_nonneg fun i _ => hre_nn i
    linarith only [hre1, hsum_nn, hd_pos]
  · -- For `q ≥ 4`, `α = 1/2` gives `(2^(q-2) + 1) * d ≤ |V|`, and `q + 1 ≤ 2^(q-2) + 1`!
    have hq4 : 4 ≤ q := by omega
    have hpow_ge : q ≤ 2 ^ (q - 2) := by
      have haux : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk2 : k = 1
          · subst hk2; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      have := haux (q - 2) (by omega)
      omega
    have h := ch_nonnormal_svd_alpha_bound hq (by norm_num : (0 : ℝ) < 1 / 2) hQ hout hin hgap
    have hmul : (d : ℝ) * (1 + (2 : ℝ) ^ (q - 2)) ≤ (Fintype.card V : ℝ) := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
      have h12 : (1 / 2 : ℝ) ^ (q - 2) = ((2 : ℝ) ^ (q - 2))⁻¹ := by rw [one_div, inv_pow]
      rw [h12] at h
      have h3 := mul_le_mul_of_nonneg_left h h2p.le
      have hl : (2 : ℝ) ^ (q - 2) * ((d : ℝ) * (1 + ((2 : ℝ) ^ (q - 2))⁻¹)) =
          (d : ℝ) * (1 + (2 : ℝ) ^ (q - 2)) := by field_simp [h2p.ne']; ring
      have hr : (2 : ℝ) ^ (q - 2) * (((2 : ℝ) ^ (q - 2))⁻¹ * (Fintype.card V : ℝ)) =
          (Fintype.card V : ℝ) := by field_simp [h2p.ne']
      linarith only [h3, hl, hr]
    have hnat : (1 + 2 ^ (q - 2)) * d ≤ Fintype.card V := by
      have hcast : ((1 + 2 ^ (q - 2) : ℕ) : ℝ) * (d : ℝ) ≤ (Fintype.card V : ℝ) := by
        push_cast; linarith only [hmul]
      exact_mod_cast hcast
    have hstep : q * d + 1 ≤ (1 + 2 ^ (q - 2)) * d := by nlinarith only [hpow_ge, hd1]
    exact hstep.trans hnat

/-- **Non-Normal Extensions of `V2Strike`'s `q = 2, 3, 4` Disk-SOS Spectral Bounds (Helium B2):**
Lifts `2 d + 1 ≤ n`, `67 d ≤ 30 n`, and `57 d ≤ 20 n` from normal spectra to **arbitrary
non-normal** `d`-regular `QFree q` digraphs via complex Schur triangularization! -/
theorem ch_nonnormal_q2_q3_q4_spectral_bounds :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V} {d : ℕ},
      DATG.Targets.CH.QFree D 2 → (∀ v : V, (D.outN {v}).card = d) → (∀ v : V, (D.inN {v}).card = d) →
      2 * d + 1 ≤ Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V} {d : ℕ},
      DATG.Targets.CH.QFree D 3 → (∀ v : V, (D.outN {v}).card = d) → (∀ v : V, (D.inN {v}).card = d) →
      67 * d ≤ 30 * Fintype.card V) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V} {d : ℕ},
      DATG.Targets.CH.QFree D 4 → (∀ v : V, (D.outN {v}).card = d) → (∀ v : V, (D.inN {v}).card = d) →
      57 * d ≤ 20 * Fintype.card V) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Non-normal `q = 2`: `2 * d + 1 ≤ |V|`.
    intro V _ _ _ D d hQ hout hin
    by_cases hd0 : d = 0
    · subst hd0; simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    let A := adjMatrix D
    have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, adjMatrix]; split_ifs <;> simp
    obtain ⟨lam, htr, hfrob, _, _⟩ := nonnormal_regular_schur_decomp A hd_pos.le h01
      (fun i => by rw [adjMatrix_row_sum, hout i]) (fun j => by rw [adjMatrix_col_sum, hin j])
    have hn_ge2 : 2 ≤ Fintype.card V := by
      let v0 : V := Classical.arbitrary V
      have h1 : d ≤ Fintype.card V - 1 := by
        rw [← hout v0]
        have hsub : D.outN {v0} ⊆ Finset.univ.erase v0 := by
          intro u hu; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
          intro heq; subst heq; exact D.loopless _ (DATG.Targets.CH.mem_outN.mp hu)
        calc (D.outN {v0}).card ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
          _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
      omega
    have hre1 : ∑ i, (lam i).re = -(d : ℝ) := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
      rw [htr 1 (by decide), pow_one] at h0; simp only [pow_one] at h0
      simpa [Complex.re_sum] using congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
    have hre2 : ∑ i, ((lam i) ^ 2).re = -(d : ℝ) ^ 2 := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
      rw [htr 2 (by decide)] at h0
      have hd2 : ((((d : ℝ) : ℂ)) ^ 2).re = (d : ℝ) ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h := congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
      rw [Complex.re_sum, Complex.neg_re, hd2] at h; exact h
    have hre2_id : ∀ z : ℂ, (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re]; ring
    have hsum_re_sq : 2 * (∑ i, (lam i).re ^ 2) ≤ (Fintype.card V : ℝ) * (d : ℝ) - 2 * (d : ℝ) ^ 2 := by
      have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hre2_id (lam i)
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum] at hre2
      nlinarith only [hre2, hfrob]
    have hcs : (∑ i, (lam i).re) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * ∑ i, (lam i).re ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => (lam i).re)
      simpa [one_mul, sq, Nat.cast_sub (Fintype.card_pos (α := V)), Nat.cast_one] using h
    rw [hre1] at hcs
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have h2cs : 2 * (d : ℝ) ^ 2 ≤
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) * (d : ℝ) - 2 * (d : ℝ) ^ 2) := by
      have hn1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge2
        linarith
      nlinarith only [hcs, hsum_re_sq, hn1_nn]
    have hfac : (Fintype.card V : ℝ) * (d : ℝ) * ((Fintype.card V : ℝ) - 1 - 2 * (d : ℝ)) =
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) * (d : ℝ) - 2 * (d : ℝ) ^ 2) -
          2 * (d : ℝ) ^ 2 := by ring
    have hreal : 2 * (d : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      nlinarith only [h2cs, hfac, mul_pos hn_pos hd_pos]
    exact_mod_cast hreal
  · -- Non-normal `q = 3`: `67 * d ≤ 30 * |V|`.
    intro V _ _ _ D d hQ hout hin
    by_cases hd0 : d = 0
    · subst hd0; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    let A := adjMatrix D
    have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, adjMatrix]; split_ifs <;> simp
    obtain ⟨lam, htr, hfrob, _, hdom⟩ := nonnormal_regular_schur_decomp A hd_pos.le h01
      (fun i => by rw [adjMatrix_row_sum, hout i]) (fun j => by rw [adjMatrix_col_sum, hin j])
    have hdisk : ∀ z : ℂ, ‖z‖ ≤ (d : ℝ) →
        0 ≤ ‖z‖ ^ 2 + (11 / 15 : ℝ) * (z ^ 2).re + (1 / 2 : ℝ) * (z ^ 3).re / (d : ℝ) := by
      intro z hz
      let x : ℝ := z.re / (d : ℝ)
      let y : ℝ := z.im / (d : ℝ)
      have hnorm_sq : ‖z‖ ^ 2 = (d : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [x, y]; field_simp [hd_pos.ne']
      have hxy_le : x ^ 2 + y ^ 2 ≤ 1 := by
        have h1 : ‖z‖ ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith only [hz, norm_nonneg z, hd_pos]
        rw [hnorm_sq] at h1; nlinarith only [h1, sq_pos_of_pos hd_pos]
      have hx_ge : -1 ≤ x := by nlinarith only [hxy_le, sq_nonneg y]
      have hre2 : (z ^ 2).re = (d : ℝ) ^ 2 * (x ^ 2 - y ^ 2) := by
        rw [sq, Complex.mul_re]; dsimp only [x, y]; field_simp [hd_pos.ne']
      have hre3 : (z ^ 3).re = (d : ℝ) ^ 3 * (x ^ 3 - 3 * x * y ^ 2) := by
        rw [show z ^ 3 = z * (z * z) by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]
        dsimp only [x, y]; field_simp [hd_pos.ne']; ring
      have hfac : ‖z‖ ^ 2 + (11 / 15 : ℝ) * (z ^ 2).re + (1 / 2 : ℝ) * (z ^ 3).re / (d : ℝ) =
          (d : ℝ) ^ 2 * ((26 / 15 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3 +
            ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * y ^ 2) := by
        rw [hnorm_sq, hre2, hre3]; field_simp [hd_pos.ne']; ring
      rw [hfac]; refine mul_nonneg (sq_nonneg _) ?_
      by_cases hcoef : 0 ≤ (4 / 15 : ℝ) - (3 / 2 : ℝ) * x
      · have h1 := mul_nonneg hcoef (sq_nonneg y)
        have h2 := mul_nonneg (sq_nonneg x) (show 0 ≤ (26 / 15 : ℝ) + (1 / 2 : ℝ) * x by linarith)
        linarith only [h1, h2]
      · push Not at hcoef
        have hstep : ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * (1 - x ^ 2) ≤
            ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * y ^ 2 := by nlinarith only [hcoef, hxy_le]
        have hsos : (26 / 15 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3 +
            ((4 / 15 : ℝ) - (3 / 2 : ℝ) * x) * (1 - x ^ 2) =
            (1 / 30 : ℝ) * (60 * (x + 1) * (x - 3 / 10) ^ 2 + 20 * (x - 9 / 25) ^ 2 + 1 / 125) := by ring
        have hpos : 0 ≤ (1 / 30 : ℝ) * (60 * (x + 1) * (x - 3 / 10) ^ 2 +
            20 * (x - 9 / 25) ^ 2 + 1 / 125) := by
          nlinarith only [hx_ge, sq_nonneg (x - 3 / 10), sq_nonneg (x - 9 / 25)]
        linarith only [hstep, hsos, hpos]
    have hre2 : ∑ i, ((lam i) ^ 2).re = -(d : ℝ) ^ 2 := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
      rw [htr 2 (by decide)] at h0
      have hd2 : ((((d : ℝ) : ℂ)) ^ 2).re = (d : ℝ) ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h := congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
      rw [Complex.re_sum, Complex.neg_re, hd2] at h; exact h
    have hre3 : ∑ i, ((lam i) ^ 3).re = -(d : ℝ) ^ 3 := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 3) (by decide : 3 ≤ 3)
      rw [htr 3 (by decide)] at h0
      have hd3 : ((((d : ℝ) : ℂ)) ^ 3).re = (d : ℝ) ^ 3 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h := congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
      rw [Complex.re_sum, Complex.neg_re, hd3] at h; exact h
    have hsum_nn : 0 ≤ ∑ i,
        (‖lam i‖ ^ 2 + (11 / 15 : ℝ) * ((lam i) ^ 2).re + (1 / 2 : ℝ) * ((lam i) ^ 3).re / (d : ℝ)) :=
      Finset.sum_nonneg fun i _ => hdisk (lam i) (hdom i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_nn
    rw [hre2, hre3] at hsum_nn
    have hreal : 67 * (d : ℝ) ≤ 30 * (Fintype.card V : ℝ) := by
      have hstep : 0 ≤ (d : ℝ) * ((Fintype.card V : ℝ) - (d : ℝ)) +
          (11 / 15 : ℝ) * (-(d : ℝ) ^ 2) + (1 / 2 : ℝ) * (-(d : ℝ) ^ 3) / (d : ℝ) := by
        linarith only [hsum_nn, hfrob]
      field_simp [hd_pos.ne'] at hstep
      nlinarith only [hstep, hd_pos]
    exact_mod_cast hreal
  · -- Non-normal `q = 4`: `57 * d ≤ 20 * |V|`.
    intro V _ _ _ D d hQ hout hin
    by_cases hd0 : d = 0
    · subst hd0; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    let A := adjMatrix D
    have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := fun i j => by
      simp only [A, adjMatrix]; split_ifs <;> simp
    obtain ⟨lam, htr, hfrob, _, hdom⟩ := nonnormal_regular_schur_decomp A hd_pos.le h01
      (fun i => by rw [adjMatrix_row_sum, hout i]) (fun j => by rw [adjMatrix_col_sum, hin j])
    have hdisk : ∀ z : ℂ, ‖z‖ ≤ (d : ℝ) →
        0 ≤ ‖z‖ ^ 2 + (z ^ 2).re + (17 / 20 : ℝ) * (z ^ 4).re / (d : ℝ) ^ 2 := by
      intro z hz
      let x : ℝ := z.re / (d : ℝ)
      let y : ℝ := z.im / (d : ℝ)
      let R : ℝ := x ^ 2 + y ^ 2
      let Dv : ℝ := x ^ 2 - y ^ 2
      have hnorm_sq : ‖z‖ ^ 2 = (d : ℝ) ^ 2 * R := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [R, x, y]; field_simp [hd_pos.ne']
      have hR_le : R ≤ 1 := by
        have h1 : ‖z‖ ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith only [hz, norm_nonneg z, hd_pos]
        rw [hnorm_sq] at h1; nlinarith only [h1, sq_pos_of_pos hd_pos]
      have hre2 : (z ^ 2).re = (d : ℝ) ^ 2 * Dv := by
        rw [sq, Complex.mul_re]; dsimp only [Dv, x, y]; field_simp [hd_pos.ne']
      have hre4 : (z ^ 4).re = (d : ℝ) ^ 4 * (2 * Dv ^ 2 - R ^ 2) := by
        rw [show z ^ 4 = (z * z) * (z * z) by ring, Complex.mul_re, Complex.mul_re, Complex.mul_im]
        dsimp only [R, Dv, x, y]; field_simp [hd_pos.ne']; ring
      have hfac : ‖z‖ ^ 2 + (z ^ 2).re + (17 / 20 : ℝ) * (z ^ 4).re / (d : ℝ) ^ 2 =
          ((d : ℝ) ^ 2 / 20) * ((1 - R) * (40 * x ^ 2) + 34 * (Dv + (5 / 17 : ℝ) * R) ^ 2 +
            (1 / 17 : ℝ) * R ^ 2) := by
        rw [hnorm_sq, hre2, hre4]
        have hRD : R + Dv = 2 * x ^ 2 := by dsimp only [R, Dv]; ring
        field_simp [hd_pos.ne']
        linear_combination 20 * (d : ℝ) ^ 2 * (1 - R) * hRD
      rw [hfac]
      refine mul_nonneg (by positivity) ?_
      have ht1 : 0 ≤ (1 - R) * (40 * x ^ 2) := mul_nonneg (by linarith only [hR_le]) (by positivity)
      nlinarith only [ht1, sq_nonneg (Dv + (5 / 17 : ℝ) * R), sq_nonneg R]
    have hre2 : ∑ i, ((lam i) ^ 2).re = -(d : ℝ) ^ 2 := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
      rw [htr 2 (by decide)] at h0
      have hd2 : ((((d : ℝ) : ℂ)) ^ 2).re = (d : ℝ) ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h := congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
      rw [Complex.re_sum, Complex.neg_re, hd2] at h; exact h
    have hre4 : ∑ i, ((lam i) ^ 4).re = -(d : ℝ) ^ 4 := by
      have h0 := trace_adjMatrix_pow_eq_zero_of_qFree hQ (by decide : 1 ≤ 4) (by decide : 4 ≤ 4)
      rw [htr 4 (by decide)] at h0
      have hd4 : ((((d : ℝ) : ℂ)) ^ 4).re = (d : ℝ) ^ 4 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h := congr_arg Complex.re (eq_neg_of_add_eq_zero_right h0)
      rw [Complex.re_sum, Complex.neg_re, hd4] at h; exact h
    have hsum_nn : 0 ≤ ∑ i,
        (‖lam i‖ ^ 2 + ((lam i) ^ 2).re + (17 / 20 : ℝ) * ((lam i) ^ 4).re / (d : ℝ) ^ 2) :=
      Finset.sum_nonneg fun i _ => hdisk (lam i) (hdom i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_nn
    rw [hre2, hre4] at hsum_nn
    have hreal : 57 * (d : ℝ) ≤ 20 * (Fintype.card V : ℝ) := by
      have hstep : 0 ≤ (d : ℝ) * ((Fintype.card V : ℝ) - (d : ℝ)) +
          (-(d : ℝ) ^ 2) + (17 / 20 : ℝ) * (-(d : ℝ) ^ 4) / (d : ℝ) ^ 2 := by
        linarith only [hsum_nn, hfrob]
      field_simp [hd_pos.ne'] at hstep
      nlinarith only [hstep, sq_pos_of_pos hd_pos]
    exact_mod_cast hreal

end NonNormalSpectral

/-! ## Section 3: Lexicographic Blow-Up, Exact `CERT_CH3_M4`, `ch_q3_897_2500`, & Zero-Gap `q = 3k` `4 / (3 q)` (Helium B2) -/

section FlagSOSCertM4

open DATG.Core.Coverage
open DATG.Core.FlagSOS
open DATG.Core.GaloisResidual (ReachLe ReachIn reachIn_trans IsOriented isOriented_of_qFree)

/-- Balanced lexicographic blow-up `G[t]`: replaces every vertex by an independent set of size `t`. -/
def lexBlowup {V : Type*} (G : Digraph V) (t : ℕ) : Digraph (V × Fin t) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

lemma lexBlowup_card {V : Type*} [Fintype V] (t : ℕ) :
    Fintype.card (V × Fin t) = t * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Lexicographic blow-up preserves `QFree q` for every `q` and every `t`. -/
theorem lexBlowup_qfree {V : Type*} {G : Digraph V} {q t : ℕ}
    (hQ : DATG.Targets.CH.QFree G q) :
    DATG.Targets.CH.QFree (lexBlowup G t) q := by
  have hproj : ∀ {k : ℕ} {x y : V × Fin t},
      DATG.Targets.CH.Walk (lexBlowup G t) k x y → DATG.Targets.CH.Walk G k x.1 y.1 := by
    intro k x y hw
    induction hw with
    | nil v => exact DATG.Targets.CH.Walk.nil v.1
    | cons hadj _ ih => exact DATG.Targets.CH.Walk.cons hadj ih
  intro x k hk1 hkq hw
  exact hQ x.1 k hk1 hkq (hproj hw)

lemma lexBlowup_outDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (t : ℕ) (x : V × Fin t) :
    DATG.Targets.CH.outDeg (lexBlowup G t) x = t * DATG.Targets.CH.outDeg G x.1 := by
  unfold DATG.Targets.CH.outDeg
  have heq : DATG.Targets.CH.outN (lexBlowup G t) x =
      DATG.Targets.CH.outN G x.1 ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext ⟨u, j⟩
    simp [DATG.Targets.CH.mem_outN, lexBlowup]
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- **General Blow-Up Error Elimination for `FlagSOS` (Helium B2):**
If a `FlagSOSCert ℚ M` has `0 < cert.gamma`, its theory is preserved by `lexBlowup`, and on
every `G[t]` with `t ≥ t₀` the target density sum is `≤ 0`, then no finite nonempty digraph `G`
satisfying the theory can exist (eliminating ALL `O(1 / n)` finite error!). -/
theorem ch_flagSOS_error_free_of_blowup {M : ℕ} (cert : FlagSOSCert ℚ M)
    (hγ : 0 < cert.gamma)
    {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    (hblow : ∀ t : ℕ, 1 ≤ t → SatisfiesTheory cert.theory (lexBlowup G t))
    (hupper : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∑ H : FinDigraph M, cert.target H * indDensity H.toDigraph (lexBlowup G t) ≤ 0) :
    False := by
  obtain ⟨t₀, ht₀, hub⟩ := hupper
  obtain ⟨K_nat, hK⟩ := exists_nat_gt (cert.explicitErrorConst / cert.gamma)
  let t' : ℕ := max t₀ (max M (K_nat + 1))
  have ht'1 : 1 ≤ t' := ht₀.trans (le_max_left _ _)
  have ht'_ge0 : t₀ ≤ t' := le_max_left _ _
  have ht'_M : M ≤ Fintype.card (V × Fin t') := by
    rw [lexBlowup_card]
    calc M ≤ t' := (le_max_left _ _).trans (le_max_right _ _)
      _ = t' * 1 := (mul_one t').symm
      _ ≤ t' * Fintype.card V := Nat.mul_le_mul_left t' Fintype.card_pos
  have hlb' := flagSOS_linear_lower_bound cert (lexBlowup G t') (hblow t' ht'1) ht'_M
  simp only [Rat.cast_id] at hlb'
  have hle0' := hub t' ht'_ge0
  have hn'_pos : (0 : ℚ) < (Fintype.card (V × Fin t') : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card (V × Fin t') by
      rw [lexBlowup_card]; exact Nat.mul_pos (by omega) Fintype.card_pos)
  have hdiv_lt : cert.explicitErrorConst / cert.gamma < (Fintype.card (V × Fin t') : ℚ) := by
    have h1 : K_nat + 1 ≤ t' := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : t' ≤ Fintype.card (V × Fin t') := by
      rw [lexBlowup_card]
      calc t' = t' * 1 := (mul_one t').symm
        _ ≤ t' * Fintype.card V := Nat.mul_le_mul_left t' Fintype.card_pos
    have h3 : (K_nat : ℚ) < (Fintype.card (V × Fin t') : ℚ) := by exact_mod_cast (by omega : K_nat < _)
    linarith only [hK, h3]
  have hC_lt_gn : cert.explicitErrorConst < cert.gamma * (Fintype.card (V × Fin t') : ℚ) := by
    have := (div_lt_iff₀ hγ).mp hdiv_lt
    linarith only [this]
  have herr_lt : cert.explicitErrorConst / (Fintype.card (V × Fin t') : ℚ) < cert.gamma :=
    (div_lt_iff₀ hn'_pos).mpr hC_lt_gn
  linarith only [hlb', hle0', herr_lt]

/-! ### Exact-Rational `CERT_CH3_M4` Data & Bareiss LDLᵀ Factorization (Helium B2) -/

private def m4Q0 (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 42914 | 1 => -20083 | 2 => -66121 | 3 => -20083 | 4 => 35293 | 5 => 37309 | 6 => -66121 | 7 => 37309 | 8 => -100540 | _ => 0
  | 1 => match j with | 0 => -20083 | 1 => 62545 | 2 => 171596 | 3 => 45408 | 4 => -105429 | 5 => -88058 | 6 => 183487 | 7 => -130797 | 8 => 108209 | _ => 0
  | 2 => match j with | 0 => -66121 | 1 => 171596 | 2 => 602402 | 3 => 183487 | 4 => -358524 | 5 => -386170 | 6 => 589908 | 7 => -345671 | 8 => 369799 | _ => 0
  | 3 => match j with | 0 => -20083 | 1 => 45408 | 2 => 183487 | 3 => 62545 | 4 => -105429 | 5 => -130797 | 6 => 171596 | 7 => -88058 | 8 => 108209 | _ => 0
  | 4 => match j with | 0 => 35293 | 1 => -105429 | 2 => -358524 | 3 => -105429 | 4 => 224475 | 5 => 219919 | 6 => -358524 | 7 => 219919 | 8 => -230631 | _ => 0
  | 5 => match j with | 0 => 37309 | 1 => -88058 | 2 => -386170 | 3 => -130797 | 4 => 219919 | 5 => 305916 | 6 => -345671 | 7 => 144368 | 8 => -220414 | _ => 0
  | 6 => match j with | 0 => -66121 | 1 => 183487 | 2 => 589908 | 3 => 171596 | 4 => -358524 | 5 => -345671 | 6 => 602402 | 7 => -386170 | 8 => 369799 | _ => 0
  | 7 => match j with | 0 => 37309 | 1 => -130797 | 2 => -345671 | 3 => -88058 | 4 => 219919 | 5 => 144368 | 6 => -386170 | 7 => 305916 | 8 => -220414 | _ => 0
  | 8 => match j with | 0 => -100540 | 1 => 108209 | 2 => 369799 | 3 => 108209 | 4 => -230631 | 5 => -220414 | 6 => 369799 | 7 => -220414 | 8 => 361777 | _ => 0
  | _ => 0

private def m4R0 (k i : Nat) : Int :=
  match k with
  | 0 => match i with | 0 => 42914 | 1 => -20083 | 2 => -66121 | 3 => -20083 | 4 => 35293 | 5 => 37309 | 6 => -66121 | 7 => 37309 | 8 => -100540 | _ => 0
  | 1 => match i with | 1 => 2280729241 | 2 => 6035962701 | 3 => 1545312023 | 4 => -3815590787 | 5 => -3029644365 | 6 => 6546253075 | 7 => -4863745811 | 8 => 2624536206 | _ => 0
  | 2 => match i with | 2 => 292586604681369 | 3 => 130558444211768 | 4 => -157000530086794 | 5 => -323514497800919 | 6 => 192317541066724 | 7 => 26823765608379 | 8 => 120956094222470 | _ => 0
  | 3 => match i with | 3 => 937630047513665648 | 4 => 598999910218619741 | 5 => -646046124765459824 | 6 => -96630605469724856 | 7 => 276679592010732336 | 8 => -1154133612210928162 | _ => 0
  | 4 => match i with | 4 => 7928376472511556562863 | 5 => -3353467207458366644128 | 6 => -3268935674802704605400 | 7 => 5000379089891779190672 | 8 => -13738516494246501813526 | _ => 0
  | 5 => match i with | 5 => 157178443666659198321141682 | 6 => 47424683491726983764325641 | 7 => -180050979693575290483958273 | 8 => -16179824511550991968169495 | _ => 0
  | 6 => match i with | 6 => 626344551512235735124517045715 | 7 => -308398929083947624406539246239 | 8 => -210761869861376506415084201419 | _ => 0
  | 7 => match i with | 7 => 51944054749575276106358864451387 | 8 => -24067389488047367251290962899503 | _ => 0
  | 8 => match i with | 8 => 155995101686372216505706999050523275 | _ => 0
  | _ => 0

private def m4Scales0 (k : Nat) : Nat :=
  match k with
  | 0 => 50936608552791805536308238462666950602857244462312217510910170403985484834869259581074448815061188359908909145622978039115240058451180711080642058198932710658687436187675683144600
  | 1 => 22333474590985789678972348679010491365405019798363788992570806612456408119015851027568093873121517259447856198035643126616641671956877721760503380242728562736346061600600
  | 2 => 3275675349667138352499798586495166276899560544139631807706776656738514228745009561241904160237294377001690304725081903939123025964856318141558037373239395383600
  | 3 => 7967885173709576263606806136812064579033253556626013339670554349354409805952981308966732260842811970107763566204415548522549593615294160397691964669325
  | 4 => 294044622824046503930045464929579793622952500456234820482211977255451917028641387292524599313275651981932073726770088103674752900632006303942475
  | 5 => 1754089601843610641857748739612471391401905468538835531360000469270648728554840502308190197303572330431663148225840962197401863021343400
  | 6 => 22203566226220089549135221603044162230316789085880388709224461907445372699546032282247993178500605175555379167895653702653895880
  | 7 => 67186167889895169989996430057227426710634399747795161762455468996240935050753433636126905555665006639293533357380350021680
  | 8 => 269762894731318567472204331465093820329337618161604262471770277320573740376547212723795265895878483371689023029778608
  | _ => 0

private def m4Lcm0 : Nat := 2185893619434507542785131745386889518171015788855666502263199052716633096203579405662228896449535837277130927075264479570591411868373969035314673285548998345206912636557914266467364400

private def m4Q1 (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 121552 | 1 => 203704 | 2 => -2699 | 3 => -81967 | 4 => -116465 | 5 => -120177 | 6 => -52012 | 7 => 22577 | _ => 0
  | 1 => match j with | 0 => 203704 | 1 => 739604 | 2 => -125189 | 3 => -38331 | 4 => -264381 | 5 => -278810 | 6 => -405284 | 7 => 105674 | _ => 0
  | 2 => match j with | 0 => -2699 | 1 => -125189 | 2 => 39382 | 3 => -31368 | 4 => 23643 | 5 => 24596 | 6 => 98992 | 7 => -21148 | _ => 0
  | 3 => match j with | 0 => -81967 | 1 => -38331 | 2 => -31368 | 3 => 186449 | 4 => 2598 | 5 => 116542 | 6 => -99745 | 7 => 59350 | _ => 0
  | 4 => match j with | 0 => -116465 | 1 => -264381 | 2 => 23643 | 3 => 2598 | 4 => 158459 | 5 => 98157 | 6 => 136117 | 7 => -67604 | _ => 0
  | 5 => match j with | 0 => -120177 | 1 => -278810 | 2 => 24596 | 3 => 116542 | 4 => 98157 | 5 => 163267 | 6 => 83463 | 7 => -5640 | _ => 0
  | 6 => match j with | 0 => -52012 | 1 => -405284 | 2 => 98992 | 3 => -99745 | 4 => 136117 | 5 => 83463 | 6 => 306713 | 7 => -94302 | _ => 0
  | 7 => match j with | 0 => 22577 | 1 => 105674 | 2 => -21148 | 3 => 59350 | 4 => -67604 | 5 => -5640 | 6 => -94302 | 7 => 49369 | _ => 0
  | _ => 0

private def m4R1 (k i : Nat) : Int :=
  match k with
  | 0 => match i with | 0 => 121552 | 1 => 203704 | 2 => -2699 | 3 => -81967 | 4 => -116465 | 5 => -120177 | 6 => -52012 | 7 => 22577 | _ => 0
  | 1 => match i with | 1 => 48405025792 | 2 => -14667176232 | 3 => 12037796056 | 4 => -8411652952 | 5 => -9409377512 | 6 => -38668028320 | 7 => 8245860840 | _ => 0
  | 2 => match i with | 2 => 133558429045836 | 3 => -153916729864628 | 4 => 4263101787764 | 5 => -73987887995668 | 6 => 69896585618096 | 7 => -4409662441068 | _ => 0
  | 3 => match i with | 3 => 13740821398614022616 | 4 => -7830177346222549688 | 5 => 7077500794158962926 | 6 => -7217733327702239948 | 7 => 7692821695698085890 | _ => 0
  | 4 => match i with | 4 => 19662172387055999719616 | 5 => -2701210614230589965760 | 6 => 2176852721084039920096 | 7 => -18655331702238997141448 | _ => 0
  | 5 => match i with | 5 => 24252645443231712812289336 | 6 => -22459805418353833063138512 | 7 => -707245020097226075829240 | _ => 0
  | 6 => match i with | 6 => 2710116423031227790903979904 | 7 => -709084107876944156972785668 | _ => 0
  | 7 => match i with | 7 => 196614837563348913816298379490 | _ => 0
  | _ => 0

private def m4Scales1 (k : Nat) : Nat :=
  match k with
  | 0 => 199317594854749073413612956342413035280066112633525873264159334568830292821008394483083342167411886106345773313028195244564565334282381399040
  | 1 => 4117704548102744938490145704050718653112914193683358946037917536594591240022954897449243407840634460917296918378392241071622427745
  | 2 => 3747537514530159105475475590239228215008246926949714573725135949352027965473977384604345767717288793388919136574718441340
  | 3 => 13201514289794708088019565684906818204218245218597459908862923346097929216232334942475049018643438880039179502080
  | 4 => 89673382720002437004733537949009269994223182522874524754660835328291814899617579501155243706876694875680
  | 5 => 50806248705911201791058839216508893149765585207866413438860921845258340314471900096987377814962080
  | 6 => 368604541083863298546266729493392632069796973052072493927761950824910323921609101058642098320
  | 7 => 45467754898160933641114704226186416020640880176442446344922008760221537210225927703770048
  | _ => 0

private def m4Lcm1 : Nat := 24227452289784459371571482069332989264362596122830336947005095435510459752979212366207746407133249579998541437745203188367312045512692023816110080

private def m4Lam (k : Nat) : Nat :=
  match k with
  | 0 => 120789 | 1 => 836582 | 2 => 836582 | 3 => 4752 | 4 => 45751
  | 5 => 14826 | 6 => 1890775 | 7 => 579265 | 8 => 476970 | 9 => 4752
  | 10 => 14826 | 11 => 45751 | 12 => 244180 | 13 => 5972 | 14 => 5972
  | 15 => 293263 | 16 => 99835 | 17 => 1890775 | 18 => 476970 | 19 => 579265
  | 20 => 293263 | 21 => 99835 | 22 => 438287 | 23 => 1061151 | 24 => 1061151
  | _ => 0

private def m4LdltCheck0 : Bool :=
  (List.range 9).all fun i =>
    (List.range 9).all fun j =>
      m4Q0 i j * (m4Lcm0 : Int) ==
        ((List.range 9).map fun k => (m4Scales0 k : Int) * m4R0 k i * m4R0 k j).sum

private def m4LdltCheck1 : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      m4Q1 i j * (m4Lcm1 : Int) ==
        ((List.range 8).map fun k => (m4Scales1 k : Int) * m4R1 k i * m4R1 k j).sum

private lemma m4LdltCheck0_eq : m4LdltCheck0 = true := by decide +kernel
private lemma m4LdltCheck1_eq : m4LdltCheck1 = true := by decide +kernel

private def m4PairState (s01 s02 s03 s12 s13 s23 : Nat) (a b : Nat) : Nat :=
  let flip (s : Nat) := if s == 1 then 2 else if s == 2 then 1 else 0
  match a, b with
  | 0, 1 => s01 | 1, 0 => flip s01
  | 0, 2 => s02 | 2, 0 => flip s02
  | 0, 3 => s03 | 3, 0 => flip s03
  | 1, 2 => s12 | 2, 1 => flip s12
  | 1, 3 => s13 | 3, 1 => flip s13
  | 2, 3 => s23 | 3, 2 => flip s23
  | _, _ => 0

private def m4Perms : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private def m4Idx1 (r0 r1 : Nat) : Nat :=
  let c := 3 * r0 + r1
  if c < 7 then c else c - 1

private def m4IdxK1M3 (a b c : Nat) : Nat :=
  let code := 9 * a + 3 * b + c
  if code < 16 then code else if code < 23 then code - 1 else code - 2

private def m4IsC3Free6 (s01 s02 s03 s12 s13 s23 : Nat) : Bool :=
  let st := m4PairState s01 s02 s03 s12 s13 s23
  m4Perms.all fun (a, b, c, _) =>
    !(st a b == 1 && st b c == 1 && st c a == 1)

private def m4Eval6 (s01 s02 s03 s12 s13 s23 : Nat) : Int :=
  let st := m4PairState s01 s02 s03 s12 s13 s23
  m4Perms.foldl (fun acc (a, b, c, d) =>
    let t01 := st a b
    let r0 := st a c
    let r1 := st b c
    let r0b := st a d
    let r1b := st b d
    let qterm : Int :=
      if t01 == 0 then 2500 * m4Q0 (3 * r0 + r1) (3 * r0b + r1b)
      else if t01 == 1 then 2500 * m4Q1 (m4Idx1 r0 r1) (m4Idx1 r0b r1b)
      else 0
    let fi := m4IdxK1M3 t01 r0 r1
    let dterm : Int :=
      if st a d == 1 then (m4Lam fi : Int) * 1603 else (m4Lam fi : Int) * (-897)
    acc + qterm + dterm) 0

private def m4All3 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2

private def m4CheckAll : Bool :=
  m4All3 fun s01 => m4All3 fun s02 => m4All3 fun s03 =>
  m4All3 fun s12 => m4All3 fun s13 => m4All3 fun s23 =>
    !m4IsC3Free6 s01 s02 s03 s12 s13 s23 || (m4Eval6 s01 s02 s03 s12 s13 s23 ≤ -60000)

private lemma m4CheckAll_eq : m4CheckAll = true := by decide +kernel

private lemma m4CheckAll_spec {s01 s02 s03 s12 s13 s23 : Nat}
    (h01 : s01 < 3) (h02 : s02 < 3) (h03 : s03 < 3)
    (h12 : s12 < 3) (h13 : s13 < 3) (h23 : s23 < 3)
    (hcf : m4IsC3Free6 s01 s02 s03 s12 s13 s23 = true) :
    m4Eval6 s01 s02 s03 s12 s13 s23 ≤ -60000 := by
  have hall3 : ∀ {f : Nat → Bool}, m4All3 f = true → ∀ x < 3, f x = true := by
    intro f hf x hx
    simp only [m4All3, Bool.and_eq_true] at hf
    interval_cases x
    · exact hf.1.1
    · exact hf.1.2
    · exact hf.2
  have h := m4CheckAll_eq
  unfold m4CheckAll at h
  have h := hall3 (hall3 (hall3 (hall3 (hall3 (hall3 h s01 h01) s02 h02) s03 h03) s12 h12) s13 h13) s23 h23
  simp only [Bool.or_eq_true, Bool.not_eq_true', hcf, decide_eq_true_eq] at h
  exact h.resolve_left (by decide)

-- Helper: edge state in `{0, 1, 2}` for an oriented `FinDigraph`.
private def edgeSt {m : ℕ} (H : FinDigraph m) (i j : Fin m) : Nat :=
  if H.adj i j then 1 else if H.adj j i then 2 else 0

private def mkFin2 (b01 b10 : Bool) : FinDigraph 2 where
  adj i j :=
    match i.val, j.val with
    | 0, 1 => b01 | 1, 0 => b10 | _, _ => false
  loopless i := by fin_cases i <;> rfl

private def mkFin3 (t01 t10 : Bool) (r0 r1 : Nat) : FinDigraph 3 where
  adj i j :=
    match i.val, j.val with
    | 0, 1 => t01 | 1, 0 => t10
    | 0, 2 => r0 == 1 | 2, 0 => r0 == 2
    | 1, 2 => r1 == 1 | 2, 1 => r1 == 2
    | _, _ => false
  loopless i := by fin_cases i <;> rfl

private def m4Flag0 (i : Fin 9) : Flag (by decide : 2 ≤ 3) (mkFin2 false false) where
  graph := mkFin3 false false (i.val / 3) (i.val % 3)
  extends_type a b := by fin_cases a <;> fin_cases b <;> rfl

private def m4Flag1Pair (i : Fin 8) : Nat := if i.val < 7 then i.val else i.val + 1

private def m4Flag1 (i : Fin 8) : Flag (by decide : 2 ≤ 3) (mkFin2 true false) where
  graph := mkFin3 true false (m4Flag1Pair i / 3) (m4Flag1Pair i % 3)
  extends_type a b := by fin_cases a <;> fin_cases b <;> rfl

/-- First `FlagBlock ℚ 4` of `CERT_CH3_M4` (non-edge root type, `9` basis flags, Bareiss LDLᵀ). -/
def m4Block0 : FlagBlock ℚ 4 where
  k := 2
  m := 3
  r := 9
  s := 9
  hk := by decide
  hM := by decide
  typeGraph := mkFin2 false false
  basis := m4Flag0
  factor := Matrix.of fun k i => (m4R0 k.val i.val : ℚ)
  weights := fun k => (m4Scales0 k.val : ℚ) / (m4Lcm0 : ℚ)
  weights_nonneg _ := by positivity

/-- Second `FlagBlock ℚ 4` of `CERT_CH3_M4` (directed-arc root type, `8` basis flags, Bareiss LDLᵀ). -/
def m4Block1 : FlagBlock ℚ 4 where
  k := 2
  m := 3
  r := 8
  s := 8
  hk := by decide
  hM := by decide
  typeGraph := mkFin2 true false
  basis := m4Flag1
  factor := Matrix.of fun k i => (m4R1 k.val i.val : ℚ)
  weights := fun k => (m4Scales1 k.val : ℚ) / (m4Lcm1 : ℚ)
  weights_nonneg _ := by positivity

private lemma gramMat_ldlt_entry {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℚ) (w : Fin s → ℚ)
    (i j : Fin r) :
    (Mᵀ * Matrix.diagonal w * M) i j = ∑ k : Fin s, w k * M k i * M k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun a _ hak => by simp [hak]) (fun h => (h (Finset.mem_univ k)).elim)]
  simp only [ite_true]; ring

private lemma m4Block0_gramMat (i j : Fin 9) :
    m4Block0.gramMat i j = (m4Q0 i.val j.val : ℚ) := by
  have hchk : ∀ a b : Fin 9,
      m4Q0 a.val b.val * (m4Lcm0 : Int) =
        ∑ k : Fin 9, (m4Scales0 k.val : Int) * m4R0 k.val a.val * m4R0 k.val b.val := by
    intro a b
    have h1 := List.all_eq_true.mp m4LdltCheck0_eq a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
    have heq : m4Q0 a.val b.val * (m4Lcm0 : Int) =
        ((List.range 9).map fun k => (m4Scales0 k : Int) * m4R0 k a.val * m4R0 k b.val).sum :=
      beq_iff_eq.mp h2
    rw [heq]
    have hmap : ((List.range 9).map fun k => (m4Scales0 k : Int) * m4R0 k a.val * m4R0 k b.val).sum =
        ((List.finRange 9).map fun k : Fin 9 =>
          (m4Scales0 k.val : Int) * m4R0 k.val a.val * m4R0 k.val b.val).sum := rfl
    rw [hmap, Fin.sum_univ_def]
  have hldl : m4Block0.gramMat i j =
      ∑ k : Fin 9, m4Block0.weights k * m4Block0.factor k i * m4Block0.factor k j :=
    gramMat_ldlt_entry (Matrix.of fun k i : Fin 9 => (m4R0 k.val i.val : ℚ))
      (fun k : Fin 9 => (m4Scales0 k.val : ℚ) / (m4Lcm0 : ℚ)) i j
  rw [hldl]
  have hpos : (m4Lcm0 : ℚ) ≠ 0 := by
    exact_mod_cast (by decide +kernel : m4Lcm0 ≠ 0)
  have hQeq := congr_arg (Int.cast (R := ℚ)) (hchk i j)
  push_cast at hQeq
  have hlhs : ∑ k : Fin 9, m4Block0.weights k * m4Block0.factor k i * m4Block0.factor k j =
      (∑ k : Fin 9, (m4Scales0 k.val : ℚ) * (m4R0 k.val i.val : ℚ) * (m4R0 k.val j.val : ℚ)) /
        (m4Lcm0 : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [m4Block0, Matrix.of_apply]; ring
  rw [hlhs, ← hQeq, mul_div_cancel_right₀ _ hpos]

private lemma m4Block1_gramMat (i j : Fin 8) :
    m4Block1.gramMat i j = (m4Q1 i.val j.val : ℚ) := by
  have hchk : ∀ a b : Fin 8,
      m4Q1 a.val b.val * (m4Lcm1 : Int) =
        ∑ k : Fin 8, (m4Scales1 k.val : Int) * m4R1 k.val a.val * m4R1 k.val b.val := by
    intro a b
    have h1 := List.all_eq_true.mp m4LdltCheck1_eq a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
    have heq : m4Q1 a.val b.val * (m4Lcm1 : Int) =
        ((List.range 8).map fun k => (m4Scales1 k : Int) * m4R1 k a.val * m4R1 k b.val).sum :=
      beq_iff_eq.mp h2
    rw [heq]
    have hmap : ((List.range 8).map fun k => (m4Scales1 k : Int) * m4R1 k a.val * m4R1 k b.val).sum =
        ((List.finRange 8).map fun k : Fin 8 =>
          (m4Scales1 k.val : Int) * m4R1 k.val a.val * m4R1 k.val b.val).sum := rfl
    rw [hmap, Fin.sum_univ_def]
  have hldl : m4Block1.gramMat i j =
      ∑ k : Fin 8, m4Block1.weights k * m4Block1.factor k i * m4Block1.factor k j :=
    gramMat_ldlt_entry (Matrix.of fun k i : Fin 8 => (m4R1 k.val i.val : ℚ))
      (fun k : Fin 8 => (m4Scales1 k.val : ℚ) / (m4Lcm1 : ℚ)) i j
  rw [hldl]
  have hpos : (m4Lcm1 : ℚ) ≠ 0 := by
    exact_mod_cast (by decide +kernel : m4Lcm1 ≠ 0)
  have hQeq := congr_arg (Int.cast (R := ℚ)) (hchk i j)
  push_cast at hQeq
  have hlhs : ∑ k : Fin 8, m4Block1.weights k * m4Block1.factor k i * m4Block1.factor k j =
      (∑ k : Fin 8, (m4Scales1 k.val : ℚ) * (m4R1 k.val i.val : ℚ) * (m4R1 k.val j.val : ℚ)) /
        (m4Lcm1 : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [m4Block1, Matrix.of_apply]; ring
  rw [hlhs, ← hQeq, mul_div_cancel_right₀ _ hpos]

private def m4PermTuple (idx : Fin 24) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match idx.val with
  | 0 => (0,1,2,3) | 1 => (0,1,3,2) | 2 => (0,2,1,3) | 3 => (0,2,3,1) | 4 => (0,3,1,2) | 5 => (0,3,2,1)
  | 6 => (1,0,2,3) | 7 => (1,0,3,2) | 8 => (1,2,0,3) | 9 => (1,2,3,0) | 10 => (1,3,0,2) | 11 => (1,3,2,0)
  | 12 => (2,0,1,3) | 13 => (2,0,3,1) | 14 => (2,1,0,3) | 15 => (2,1,3,0) | 16 => (2,3,0,1) | 17 => (2,3,1,0)
  | 18 => (3,0,1,2) | 19 => (3,0,2,1) | 20 => (3,1,0,2) | 21 => (3,1,2,0) | 22 => (3,2,0,1) | _ => (3,2,1,0)

private lemma m4PermTuple_inj : Function.Injective m4PermTuple := by decide

private def m4Perm4Fn (idx : Fin 24) : Fin 4 ↪ Fin 4 :=
  let t := m4PermTuple idx
  have hne : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    fin_cases idx <;> decide
  ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2], by
    intro i j hij
    rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
    fin_cases i <;> fin_cases j <;> simp_all⟩

private noncomputable def m4Perm4Equiv : Fin 24 ≃ (Fin 4 ↪ Fin 4) :=
  Equiv.ofBijective m4Perm4Fn <|
    (Fintype.bijective_iff_injective_and_card m4Perm4Fn).mpr ⟨by
      intro i j hij
      apply m4PermTuple_inj
      have h0 : (m4PermTuple i).1 = (m4PermTuple j).1 := congr_fun (congr_arg DFunLike.coe hij) 0
      have h1 : (m4PermTuple i).2.1 = (m4PermTuple j).2.1 := congr_fun (congr_arg DFunLike.coe hij) 1
      have h2 : (m4PermTuple i).2.2.1 = (m4PermTuple j).2.2.1 := congr_fun (congr_arg DFunLike.coe hij) 2
      have h3 : (m4PermTuple i).2.2.2 = (m4PermTuple j).2.2.2 := congr_fun (congr_arg DFunLike.coe hij) 3
      exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)), by
      rw [Fintype.card_fin, card_fin_embedding, Fintype.card_fin]; norm_num⟩

private lemma m4Perms_sum_eq {α : Type*} [AddCommMonoid α]
    (g : Nat → Nat → Nat → Nat → α) :
    (m4Perms.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2).sum =
      ∑ f : Fin 4 ↪ Fin 4, g (f 0).val (f 1).val (f 2).val (f 3).val := by
  rw [← Fintype.sum_equiv m4Perm4Equiv (fun i => g (m4Perm4Fn i 0).val (m4Perm4Fn i 1).val
    (m4Perm4Fn i 2).val (m4Perm4Fn i 3).val) _ (fun _ => rfl)]
  rw [Fin.sum_univ_def]
  simp [m4Perms, m4Perm4Fn, m4PermTuple, List.finRange]

private noncomputable def m4TargetFn (H : FinDigraph 4) : ℚ :=
  ((24 * 2500 : ℚ)⁻¹) * ∑ f : Fin 4 ↪ Fin 4,
    let fi := m4IdxK1M3 (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2))
    (m4Lam fi : ℚ) * (if H.adj (f 0) (f 3) then -1603 else 897)

private lemma m4_emb_iff_edgeSt {H : FinDigraph 4} (hOr : IsOriented H.toDigraph)
    (t01 t10 : Bool) (r0 r1 : Nat) (hr0 : r0 < 3) (hr1 : r1 < 3)
    (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsInducedEmb (mkFin3 t01 t10 r0 r1).toDigraph H.toDigraph ![a, b, c] ↔
      H.adj a b = t01 ∧ H.adj b a = t10 ∧ edgeSt H a c = r0 ∧ edgeSt H b c = r1 := by
  have hst : ∀ (x y : Fin 4) (r : Nat) (_ : r < 3),
      (H.adj x y = (r == 1) ∧ H.adj y x = (r == 2)) ↔ edgeSt H x y = r := by
    intro x y r hr
    have hnot : ¬ (H.adj x y = true ∧ H.adj y x = true) := fun ⟨h1, h2⟩ => hOr x y h1 h2
    cases hxy : H.adj x y <;> cases hyx : H.adj y x <;> interval_cases r <;>
      simp_all [edgeSt]
  constructor
  · rintro ⟨_, h⟩
    have h01 := Bool.eq_iff_iff.mpr (h 0 1)
    have h10 := Bool.eq_iff_iff.mpr (h 1 0)
    have h02 := Bool.eq_iff_iff.mpr (h 0 2)
    have h20 := Bool.eq_iff_iff.mpr (h 2 0)
    have h12 := Bool.eq_iff_iff.mpr (h 1 2)
    have h21 := Bool.eq_iff_iff.mpr (h 2 1)
    refine ⟨?_, ?_, (hst a c r0 hr0).mp ⟨?_, ?_⟩, (hst b c r1 hr1).mp ⟨?_, ?_⟩⟩
    · simpa [mkFin3, FinDigraph.toDigraph] using h01.symm
    · simpa [mkFin3, FinDigraph.toDigraph] using h10.symm
    · simpa [mkFin3, FinDigraph.toDigraph] using h02.symm
    · simpa [mkFin3, FinDigraph.toDigraph] using h20.symm
    · simpa [mkFin3, FinDigraph.toDigraph] using h12.symm
    · simpa [mkFin3, FinDigraph.toDigraph] using h21.symm
  · rintro ⟨h01, h10, hr0e, hr1e⟩
    have ⟨h02, h20⟩ := (hst a c r0 hr0).mpr hr0e
    have ⟨h12, h21⟩ := (hst b c r1 hr1).mpr hr1e
    refine ⟨by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [mkFin3, FinDigraph.toDigraph, H.loopless, h01, h10, h02, h20, h12, h21]

private lemma edgeSt_lt_three {m : ℕ} (H : FinDigraph m) (i j : Fin m) : edgeSt H i j < 3 := by
  unfold edgeSt; split_ifs <;> omega

private lemma edgeSt_not_two_one_of_qFree3 {H : FinDigraph 4} (hQ : DATG.Targets.CH.QFree H.toDigraph 3)
    {a b c : Fin 4} (hab : H.adj a b = true) :
    3 * edgeSt H a c + edgeSt H b c ≠ 7 := by
  intro h7
  have h1 := edgeSt_lt_three H a c
  have h2 := edgeSt_lt_three H b c
  have ha : edgeSt H a c = 2 := by omega
  have hb : edgeSt H b c = 1 := by omega
  have hca : H.adj c a = true := by
    unfold edgeSt at ha; split_ifs at ha with h1' h2' <;> simp_all
  have hbc : H.adj b c = true := by
    unfold edgeSt at hb; split_ifs at hb with h1' h2' <;> simp_all
  exact hQ a 3 (by decide) (by decide)
    (DATG.Targets.CH.Walk.cons hab (DATG.Targets.CH.Walk.cons hbc
      (DATG.Targets.CH.Walk.cons hca (DATG.Targets.CH.Walk.nil a))))

private lemma m4Block0_coeff_eq {H : FinDigraph 4} (hOr : IsOriented H.toDigraph) :
    m4Block0.blockCoeff H = (24 : ℚ)⁻¹ *
      ∑ f : Fin 4 ↪ Fin 4,
        if edgeSt H (f 0) (f 1) = 0 then
          (m4Q0 (3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2))
            (3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3)) : ℚ)
        else 0 := by
  rw [m4Block0.blockCoeff_eq_perm_sum (by decide : 3 + (3 - 2) = 4) H]
  rw [show Nat.factorial 4 = 24 by norm_num]
  congr 1
  have hterm : ∀ i j : Fin m4Block0.r,
      m4Block0.gramMat i j *
        (((Finset.univ : Finset (Fin 4 ↪ Fin 4)).filter fun f =>
          IsInducedEmb (m4Block0.basis i).graph.toDigraph H.toDigraph
            (fun a => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
              by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) ∧
          IsInducedEmb (m4Block0.basis j).graph.toDigraph H.toDigraph
            (fun a => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
              by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩)).card : ℚ) =
      ∑ f : Fin 4 ↪ Fin 4,
        if edgeSt H (f 0) (f 1) = 0 ∧
           3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2) = i.val ∧
           3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3) = j.val
        then (m4Q0 i.val j.val : ℚ) else 0 := by
    intro i j
    have hgm : m4Block0.gramMat i j = (m4Q0 i.val j.val : ℚ) := m4Block0_gramMat i j
    rw [hgm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hf1 : (fun a : Fin 3 => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
        by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) = ![f 0, f 1, f 2] :=
      funext fun a => by fin_cases a <;> rfl
    have hf2 : (fun a : Fin 3 => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
        by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩) = ![f 0, f 1, f 3] :=
      funext fun a => by fin_cases a <;> rfl
    change (IsInducedEmb (mkFin3 false false (i.val / 3) (i.val % 3)).toDigraph H.toDigraph
        (fun a : Fin 3 => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
          by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) ∧
      IsInducedEmb (mkFin3 false false (j.val / 3) (j.val % 3)).toDigraph H.toDigraph
        (fun a : Fin 3 => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
          by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩)) ↔ _
    rw [hf1, hf2]
    have hi9 : i.val < 9 := i.isLt; have hj9 : j.val < 9 := j.isLt
    rw [m4_emb_iff_edgeSt hOr false false _ _ (by omega) (by omega) _ _ _
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      m4_emb_iff_edgeSt hOr false false _ _ (by omega) (by omega) _ _ _
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))]
    have h0 : H.adj (f 0) (f 1) = false ∧ H.adj (f 1) (f 0) = false ↔ edgeSt H (f 0) (f 1) = 0 := by
      cases h1 : H.adj (f 0) (f 1) <;> cases h2 : H.adj (f 1) (f 0) <;> simp [edgeSt, h1, h2]
    have h1 := edgeSt_lt_three H (f 0) (f 2)
    have h2 := edgeSt_lt_three H (f 1) (f 2)
    have h3 := edgeSt_lt_three H (f 0) (f 3)
    have h4 := edgeSt_lt_three H (f 1) (f 3)
    rw [← h0]; constructor
    · rintro ⟨⟨a, b, c, d⟩, ⟨_, _, e, g⟩⟩; exact ⟨⟨a, b⟩, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, b, by omega, by omega⟩, ⟨a, b, by omega, by omega⟩⟩
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j).trans ?_
  change (∑ i : Fin 9, ∑ j : Fin 9, ∑ f : Fin 4 ↪ Fin 4, _) = _
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h0 : edgeSt H (f 0) (f 1) = 0
  · simp only [h0, true_and, ite_true]
    have h1 := edgeSt_lt_three H (f 0) (f 2)
    have h2 := edgeSt_lt_three H (f 1) (f 2)
    have h3 := edgeSt_lt_three H (f 0) (f 3)
    have h4 := edgeSt_lt_three H (f 1) (f 3)
    let i0 : Fin 9 := ⟨3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2), by omega⟩
    let j0 : Fin 9 := ⟨3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3), by omega⟩
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · simp [i0, j0]
      · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, h⟩; exact (hj (Fin.ext h.symm)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [ite_eq_right_iff]; rintro ⟨h, _⟩; exact (hi (Fin.ext h.symm)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [h0]

private lemma m4Block1_coeff_eq {H : FinDigraph 4} (hQ : DATG.Targets.CH.QFree H.toDigraph 3) :
    m4Block1.blockCoeff H = (24 : ℚ)⁻¹ *
      ∑ f : Fin 4 ↪ Fin 4,
        if edgeSt H (f 0) (f 1) = 1 then
          (m4Q1 (m4Idx1 (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2)))
            (m4Idx1 (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3))) : ℚ)
        else 0 := by
  have hOr : IsOriented H.toDigraph :=
    isOriented_of_qFree (by decide : 2 ≤ 3) ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ _).mp hQ)
  rw [m4Block1.blockCoeff_eq_perm_sum (by decide : 3 + (3 - 2) = 4) H]
  rw [show Nat.factorial 4 = 24 by norm_num]
  congr 1
  have hterm : ∀ i j : Fin m4Block1.r,
      m4Block1.gramMat i j *
        (((Finset.univ : Finset (Fin 4 ↪ Fin 4)).filter fun f =>
          IsInducedEmb (m4Block1.basis i).graph.toDigraph H.toDigraph
            (fun a => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
              by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) ∧
          IsInducedEmb (m4Block1.basis j).graph.toDigraph H.toDigraph
            (fun a => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
              by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩)).card : ℚ) =
      ∑ f : Fin 4 ↪ Fin 4,
        if edgeSt H (f 0) (f 1) = 1 ∧
           3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2) = m4Flag1Pair i ∧
           3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3) = m4Flag1Pair j
        then (m4Q1 i.val j.val : ℚ) else 0 := by
    intro i j
    have hgm : m4Block1.gramMat i j = (m4Q1 i.val j.val : ℚ) := m4Block1_gramMat i j
    rw [hgm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hf1 : (fun a : Fin 3 => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
        by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) = ![f 0, f 1, f 2] :=
      funext fun a => by fin_cases a <;> rfl
    have hf2 : (fun a : Fin 3 => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
        by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩) = ![f 0, f 1, f 3] :=
      funext fun a => by fin_cases a <;> rfl
    change (IsInducedEmb (mkFin3 true false (m4Flag1Pair i / 3) (m4Flag1Pair i % 3)).toDigraph H.toDigraph
        (fun a : Fin 3 => f ⟨(jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).val,
          by have := (jointIncl₁ (k := 2) (m₁ := 3) (m₂ := 3) a).isLt; exact this⟩) ∧
      IsInducedEmb (mkFin3 true false (m4Flag1Pair j / 3) (m4Flag1Pair j % 3)).toDigraph H.toDigraph
        (fun a : Fin 3 => f ⟨(jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).val,
          by have := (jointIncl₂ (k := 2) (m₁ := 3) (m₂ := 3) (by decide) a).isLt; exact this⟩)) ↔ _
    rw [hf1, hf2]
    rw [m4_emb_iff_edgeSt hOr true false _ _ (by dsimp only [m4Flag1Pair]; split_ifs <;> omega)
        (by omega) _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      m4_emb_iff_edgeSt hOr true false _ _ (by dsimp only [m4Flag1Pair]; split_ifs <;> omega)
        (by omega) _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))]
    have h0 : H.adj (f 0) (f 1) = true ∧ H.adj (f 1) (f 0) = false ↔ edgeSt H (f 0) (f 1) = 1 := by
      cases h1 : H.adj (f 0) (f 1) <;> cases h2 : H.adj (f 1) (f 0) <;>
        simp [edgeSt, h1, h2]
      exact hOr (f 0) (f 1) h1 h2
    have h1 := edgeSt_lt_three H (f 0) (f 2)
    have h2 := edgeSt_lt_three H (f 1) (f 2)
    have h3 := edgeSt_lt_three H (f 0) (f 3)
    have h4 := edgeSt_lt_three H (f 1) (f 3)
    rw [← h0]; constructor
    · rintro ⟨⟨a, b, c, d⟩, ⟨_, _, e, g⟩⟩; exact ⟨⟨a, b⟩, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, b, by omega, by omega⟩, ⟨a, b, by omega, by omega⟩⟩
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j).trans ?_
  change (∑ i : Fin 8, ∑ j : Fin 8, ∑ f : Fin 4 ↪ Fin 4, _) = _
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h1 : edgeSt H (f 0) (f 1) = 1
  · simp only [h1, true_and, ite_true]
    have hab : H.adj (f 0) (f 1) = true := by
      unfold edgeSt at h1; split_ifs at h1 with ha hb <;> simp_all
    have ha := edgeSt_lt_three H (f 0) (f 2)
    have hb := edgeSt_lt_three H (f 1) (f 2)
    have hc := edgeSt_lt_three H (f 0) (f 3)
    have hd := edgeSt_lt_three H (f 1) (f 3)
    have hne1 := edgeSt_not_two_one_of_qFree3 hQ hab (c := f 2)
    have hne2 := edgeSt_not_two_one_of_qFree3 hQ hab (c := f 3)
    let i0 : Fin 8 := ⟨m4Idx1 (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2)),
      by unfold m4Idx1; dsimp only; split_ifs <;> omega⟩
    let j0 : Fin 8 := ⟨m4Idx1 (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3)),
      by unfold m4Idx1; dsimp only; split_ifs <;> omega⟩
    have hi0 : m4Flag1Pair i0 = 3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2) := by
      dsimp only [m4Flag1Pair, i0, m4Idx1]; split_ifs <;> omega
    have hj0 : m4Flag1Pair j0 = 3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3) := by
      dsimp only [m4Flag1Pair, j0, m4Idx1]; split_ifs <;> omega
    have hpinj : ∀ x y : Fin 8, m4Flag1Pair x = m4Flag1Pair y → x = y := by
      intro x y hxy; dsimp only [m4Flag1Pair] at hxy; apply Fin.ext; split_ifs at hxy <;> omega
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · simp [hi0, hj0, i0, j0]
      · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, h⟩; exact (hj (hpinj j j0 (h.symm.trans hj0.symm))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [ite_eq_right_iff]; rintro ⟨h, _⟩; exact (hi (hpinj i i0 (h.symm.trans hi0.symm))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [h1]

/-- **Exact-Rational `CERT_CH3_M4` (`FlagSOSCert ℚ 4`, Helium B2):**
Certifies `δ⁺(G) ≤ (897 / 2500) |V|` (`0.3588`, strictly beating `38 / 75` and golden ratio
`0.3820`) via 2 Bareiss LDLᵀ PD blocks `[9, 8]` and `25` degree multipliers, kernel-verified
with pure kernel verification and zero floating-point arithmetic. -/
noncomputable def cert_ch3_m4 : FlagSOSCert ℚ 4 where
  theory H := DATG.Targets.CH.QFree H.toDigraph 3
  target := m4TargetFn
  gamma := 1
  blocks := [m4Block0, m4Block1]
  cert_ge H hH := by
    have hOr : IsOriented H.toDigraph :=
      isOriented_of_qFree (by decide : 2 ≤ 3) ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ _).mp hH)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [m4Block0_coeff_eq hOr, m4Block1_coeff_eq hH]
    unfold m4TargetFn
    let s01 := edgeSt H 0 1; let s02 := edgeSt H 0 2; let s03 := edgeSt H 0 3
    let s12 := edgeSt H 1 2; let s13 := edgeSt H 1 3; let s23 := edgeSt H 2 3
    have hst_eq : ∀ a b : Fin 4, edgeSt H a b = m4PairState s01 s02 s03 s12 s13 s23 a.val b.val := by
      have hflip : ∀ a b : Fin 4, edgeSt H b a =
          (if edgeSt H a b == 1 then 2 else if edgeSt H a b == 2 then 1 else 0) := by
        intro a b
        have hnot : ¬ (H.adj a b = true ∧ H.adj b a = true) := fun ⟨h1, h2⟩ => hOr a b h1 h2
        cases h1 : H.adj a b <;> cases h2 : H.adj b a <;> simp_all [edgeSt]
      have hdiag : ∀ a : Fin 4, edgeSt H a a = 0 := fun a => by simp [edgeSt, H.loopless a]
      have h10 := hflip 0 1; have h20 := hflip 0 2; have h30 := hflip 0 3
      have h21 := hflip 1 2; have h31 := hflip 1 3; have h32 := hflip 2 3
      intro a b
      fin_cases a <;> fin_cases b <;>
        dsimp only [m4PairState, s01, s02, s03, s12, s13, s23] <;>
        first | rfl | exact hdiag _ | exact h10 | exact h20 | exact h30
              | exact h21 | exact h31 | exact h32
    have hcf : m4IsC3Free6 s01 s02 s03 s12 s13 s23 = true := by
      rw [m4IsC3Free6, List.all_eq_true]
      rintro ⟨a, b, c, d⟩ hmem
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_contra hall
      push Not at hall
      have hb1 : m4PairState s01 s02 s03 s12 s13 s23 a b = 1 :=
        beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hall.1.1)
      have hb2 : m4PairState s01 s02 s03 s12 s13 s23 b c = 1 :=
        beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hall.1.2)
      have hb3 : m4PairState s01 s02 s03 s12 s13 s23 c a = 1 :=
        beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hall.2)
      have hpair : ∀ x y : Fin 4, m4PairState s01 s02 s03 s12 s13 s23 x.val y.val = 1 → H.adj x y = true := by
        intro x y h1; rw [← hst_eq] at h1; unfold edgeSt at h1; split_ifs at h1 <;> simp_all
      have hlt : a < 4 ∧ b < 4 ∧ c < 4 := by
        simp only [m4Perms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        omega
      let fa : Fin 4 := ⟨a, hlt.1⟩; let fb : Fin 4 := ⟨b, hlt.2.1⟩; let fc : Fin 4 := ⟨c, hlt.2.2⟩
      exact hH fa 3 (by decide) (by decide)
        (DATG.Targets.CH.Walk.cons (hpair fa fb hb1)
          (DATG.Targets.CH.Walk.cons (hpair fb fc hb2)
            (DATG.Targets.CH.Walk.cons (hpair fc fa hb3) (DATG.Targets.CH.Walk.nil fa))))
    have heval_le : m4Eval6 s01 s02 s03 s12 s13 s23 ≤ -60000 :=
      m4CheckAll_spec (edgeSt_lt_three H 0 1) (edgeSt_lt_three H 0 2) (edgeSt_lt_three H 0 3)
        (edgeSt_lt_three H 1 2) (edgeSt_lt_three H 1 3) (edgeSt_lt_three H 2 3) hcf
    have hfold_eq : (m4Eval6 s01 s02 s03 s12 s13 s23 : ℚ) =
        ∑ f : Fin 4 ↪ Fin 4,
          (2500 * (if edgeSt H (f 0) (f 1) = 0 then
              (m4Q0 (3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2))
                (3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3)) : ℚ)
            else if edgeSt H (f 0) (f 1) = 1 then
              (m4Q1 (m4Idx1 (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2)))
                (m4Idx1 (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3))) : ℚ)
            else 0) +
          (m4Lam (m4IdxK1M3 (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2))) : ℚ) *
            (if H.adj (f 0) (f 3) then 1603 else -897)) := by
      have hfold_sum : ∀ (l : List (Nat × Nat × Nat × Nat)) (init : Int)
          (fn : Nat × Nat × Nat × Nat → Int),
          l.foldl (fun acc p => acc + fn p) init = init + (l.map fn).sum := by
        intro l
        induction l with
        | nil => intro init _; simp
        | cons p ps ih => intro init fn; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      let st := m4PairState s01 s02 s03 s12 s13 s23
      let termInt : Nat × Nat × Nat × Nat → Int := fun (a, b, c, d) =>
        (if st a b == 0 then 2500 * m4Q0 (3 * st a c + st b c) (3 * st a d + st b d)
         else if st a b == 1 then 2500 * m4Q1 (m4Idx1 (st a c) (st b c)) (m4Idx1 (st a d) (st b d))
         else 0) +
        (m4Lam (m4IdxK1M3 (st a b) (st a c) (st b c)) : Int) * (if st a d == 1 then 1603 else -897)
      have heval_rew : m4Eval6 s01 s02 s03 s12 s13 s23 =
          m4Perms.foldl (fun acc p => acc + termInt p) 0 := by
        unfold m4Eval6
        refine congrArg (fun fn => m4Perms.foldl fn 0) ?_
        funext acc p
        rcases p with ⟨a, b, c, d⟩
        dsimp only [termInt, st]
        rw [add_assoc]
        congr 1
        by_cases hd : m4PairState s01 s02 s03 s12 s13 s23 a d == 1 <;> simp [hd]
      rw [heval_rew, hfold_sum, zero_add]
      push_cast
      have hmap := m4Perms_sum_eq (fun a b c d =>
        (if st a b == 0 then (2500 : ℚ) * (m4Q0 (3 * st a c + st b c) (3 * st a d + st b d) : ℚ)
         else if st a b == 1 then (2500 : ℚ) * (m4Q1 (m4Idx1 (st a c) (st b c)) (m4Idx1 (st a d) (st b d)) : ℚ)
         else 0) +
        (m4Lam (m4IdxK1M3 (st a b) (st a c) (st b c)) : ℚ) *
          (if st a d == 1 then 1603 else -897))
      have hlist : ((m4Perms.map termInt).sum : ℚ) =
          (m4Perms.map fun p =>
            (if st p.1 p.2.1 == 0 then (2500 : ℚ) * (m4Q0 (3 * st p.1 p.2.2.1 + st p.2.1 p.2.2.1)
                (3 * st p.1 p.2.2.2 + st p.2.1 p.2.2.2) : ℚ)
             else if st p.1 p.2.1 == 1 then (2500 : ℚ) * (m4Q1 (m4Idx1 (st p.1 p.2.2.1) (st p.2.1 p.2.2.1))
                (m4Idx1 (st p.1 p.2.2.2) (st p.2.1 p.2.2.2)) : ℚ)
             else 0) +
            (m4Lam (m4IdxK1M3 (st p.1 p.2.1) (st p.1 p.2.2.1) (st p.2.1 p.2.2.1)) : ℚ) *
              (if st p.1 p.2.2.2 == 1 then 1603 else -897)).sum := by
        rw [Int.cast_list_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro ⟨a, b, c, d⟩ _
        dsimp only [Function.comp_apply, termInt]; split_ifs <;> push_cast <;> ring
      rw [Int.cast_list_sum] at hlist
      rw [hlist, hmap]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hadj_iff : (edgeSt H (f 0) (f 3) == 1) = H.adj (f 0) (f 3) := by
        unfold edgeSt; cases H.adj (f 0) (f 3) <;> cases H.adj (f 3) (f 0) <;> rfl
      dsimp only [st]
      simp_rw [← hst_eq, hadj_iff, beq_iff_eq]
      split_ifs <;> ring
    have hq_le : (m4Eval6 s01 s02 s03 s12 s13 s23 : ℚ) ≤ -60000 := by exact_mod_cast heval_le
    rw [hfold_eq] at hq_le
    have hsplit_sum :
        (∑ f : Fin 4 ↪ Fin 4,
          (2500 * (if edgeSt H (f 0) (f 1) = 0 then
              (m4Q0 (3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2))
                (3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3)) : ℚ)
            else if edgeSt H (f 0) (f 1) = 1 then
              (m4Q1 (m4Idx1 (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2)))
                (m4Idx1 (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3))) : ℚ)
            else 0) +
          (m4Lam (m4IdxK1M3 (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2))) : ℚ) *
            (if H.adj (f 0) (f 3) then 1603 else -897))) =
        2500 * ((∑ f : Fin 4 ↪ Fin 4, if edgeSt H (f 0) (f 1) = 0 then
            (m4Q0 (3 * edgeSt H (f 0) (f 2) + edgeSt H (f 1) (f 2))
              (3 * edgeSt H (f 0) (f 3) + edgeSt H (f 1) (f 3)) : ℚ) else 0) +
          (∑ f : Fin 4 ↪ Fin 4, if edgeSt H (f 0) (f 1) = 1 then
            (m4Q1 (m4Idx1 (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2)))
              (m4Idx1 (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3))) : ℚ) else 0)) -
        ∑ f : Fin 4 ↪ Fin 4,
          (m4Lam (m4IdxK1M3 (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2))) : ℚ) *
            (if H.adj (f 0) (f 3) then -1603 else 897) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h0 : edgeSt H (f 0) (f 1) = 0
        · simp [h0]
        · by_cases h1 : edgeSt H (f 0) (f 1) = 1 <;> simp [h0, h1]
      · refine Finset.sum_congr rfl fun f _ => ?_
        by_cases ha : H.adj (f 0) (f 3) = true <;> simp [ha]
    rw [hsplit_sum] at hq_le
    linarith only [hq_le]

/-- **Unconditional Zero-Error `CH(3)` Bound `2500 * r ≤ 897 * |V|` (`0.3588`, Helium B2):**
Every nonempty finite `QFree 3` digraph with `δ⁺(D) ≥ r` obeys `2500 * r ≤ 897 * |V|`
with zero `O(1 / n)` error (proved via `cert_ch3_m4` + lexicographic blow-up). -/
theorem ch_q3_897_2500 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {r : ℕ}
    (hQ : DATG.Targets.CH.QFree D 3)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    2500 * r ≤ 897 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  set n := Fintype.card V
  refine ch_flagSOS_error_free_of_blowup cert_ch3_m4 (by norm_num : (0 : ℚ) < 1) D ?_ ?_
  · intro t _ f
    have hQ' := lexBlowup_qfree (t := t) hQ
    intro x k hk1 hkq hw
    have hproj : ∀ {m : ℕ} {u v : Fin 4},
        DATG.Targets.CH.Walk (toFinDigraph (pullbackDigraph (lexBlowup D t) f)).toDigraph m u v →
        DATG.Targets.CH.Walk (lexBlowup D t) m (f u) (f v) := by
      intro m u v h
      induction h with
      | nil z => exact DATG.Targets.CH.Walk.nil (f z)
      | cons hadj _ ih =>
        exact DATG.Targets.CH.Walk.cons ((toFinDigraph_adj _ _ _).mp hadj) ih
    exact hQ' (f x) k hk1 hkq (hproj hw)
  · refine ⟨max 4 (2309), by omega, fun t ht => ?_⟩
    let G := lexBlowup D t
    have hN_ge4 : 4 ≤ Fintype.card (V × Fin t) := by
      rw [lexBlowup_card]
      calc 4 ≤ t := (le_max_left _ _).trans ht
        _ = t * 1 := (mul_one t).symm
        _ ≤ t * n := Nat.mul_le_mul_left t Fintype.card_pos
    have hdesc_pos : (0 : ℚ) < ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ) := by
      exact_mod_cast descFactorial_pos_of_le hN_ge4
    have hcoeff_nn : (0 : ℚ) ≤ (24 * 2500 * ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ))⁻¹ := by
      positivity
    -- Reduce `∑ H, m4TargetFn H * indDensity H G` to a sum over `h : Fin 4 ↪ V × Fin t`!
    let termOfG : (Fin 4 ↪ V × Fin t) → ℚ := fun h =>
      let H := toFinDigraph (pullbackDigraph G h)
      (m4Lam (m4IdxK1M3 (edgeSt H 0 1) (edgeSt H 0 2) (edgeSt H 1 2)) : ℚ) *
        (if H.adj 0 3 then -1603 else 897)
    have hrew : ∑ H : FinDigraph 4, cert_ch3_m4.target H * indDensity H.toDigraph G =
        (24 * 2500 * ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ))⁻¹ *
          ∑ f : Fin 4 ↪ Fin 4, ∑ h : Fin 4 ↪ V × Fin t, termOfG h := by
      let wt : FinDigraph 4 → (Fin 4 ↪ Fin 4) → ℚ := fun H f =>
        (m4Lam (m4IdxK1M3 (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 1) (f 2))) : ℚ) *
          (if H.adj (f 0) (f 3) then -1603 else 897)
      have h1 : ∀ H : FinDigraph 4,
          cert_ch3_m4.target H * indDensity H.toDigraph G =
            (24 * 2500 * ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ))⁻¹ *
              ∑ f : Fin 4 ↪ Fin 4, ∑ g : Fin 4 ↪ V × Fin t,
                if toFinDigraph (pullbackDigraph G g) = H then wt H f else 0 := by
        intro H
        change m4TargetFn H * indDensity H.toDigraph G = _
        unfold m4TargetFn indDensity embCount indEmbs
        have hcnt : ((Finset.univ.filter fun g : Fin 4 ↪ V × Fin t =>
            IsInducedEmb H.toDigraph G g).card : ℚ) =
            ∑ g : Fin 4 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInducedEmb_finDigraph_iff, eq_comm]
        rw [hcnt, div_eq_mul_inv]
        change (24 * 2500 : ℚ)⁻¹ * (∑ f : Fin 4 ↪ Fin 4, wt H f) *
            ((∑ g : Fin 4 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0) *
              ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ)⁻¹) = _
        have hfac : (24 * 2500 : ℚ)⁻¹ * (∑ f : Fin 4 ↪ Fin 4, wt H f) *
            ((∑ g : Fin 4 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0) *
              ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ)⁻¹) =
            (24 * 2500 * ((Fintype.card (V × Fin t)).descFactorial 4 : ℚ))⁻¹ *
              ((∑ f : Fin 4 ↪ Fin 4, wt H f) *
                (∑ g : Fin 4 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0)) := by
          rw [mul_inv (24 * 2500 : ℚ)]; ring
        rw [hfac]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      have hreidx : ∑ g : Fin 4 ↪ V × Fin t, ∑ H : FinDigraph 4,
          (if toFinDigraph (pullbackDigraph G g) = H then wt H f else 0) =
          ∑ g : Fin 4 ↪ V × Fin t, termOfG (f.trans g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (toFinDigraph (pullbackDigraph G g))]
        · simp only [ite_true, wt, termOfG]
          have hedge : ∀ a b : Fin 4,
              edgeSt (toFinDigraph (pullbackDigraph G g)) (f a) (f b) =
                edgeSt (toFinDigraph (pullbackDigraph G (f.trans g))) a b := by
            intro a b
            simp only [edgeSt, toFinDigraph, pullbackDigraph, Function.Embedding.trans_apply]
            by_cases hp : G.adj (g (f a)) (g (f b)) <;>
              by_cases hq : G.adj (g (f b)) (g (f a)) <;> simp [hp, hq]
          have hadj : (toFinDigraph (pullbackDigraph G g)).adj (f 0) (f 3) =
              (toFinDigraph (pullbackDigraph G (f.trans g))).adj 0 3 := by
            simp only [toFinDigraph, pullbackDigraph]; rfl
          rw [hedge 0 1, hedge 0 2, hedge 1 2, hadj]
        · intro H _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hreidx]
      let feq : Equiv.Perm (Fin 4) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
      exact Fintype.sum_equiv
        { toFun := fun g => feq.toEmbedding.trans g
          invFun := fun h => feq.symm.toEmbedding.trans h
          left_inv := fun g => by apply Function.Embedding.ext; intro i; simp [feq]
          right_inv := fun h => by apply Function.Embedding.ext; intro i; simp [feq] }
        _ termOfG (fun g => rfl)
    rw [hrew]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff_nn ?_
    refine Finset.sum_nonpos fun _ _ => ?_
    -- Group `h : Fin 4 ↪ V × Fin t` by its prefix `φ : Fin 3 ↪ V × Fin t` and last vertex `x`.
    let extend3 : (φ : Fin 3 ↪ V × Fin t) → {v : V × Fin t // v ∉ Set.range φ} → (Fin 4 ↪ V × Fin t) :=
      fun φ x =>
        { toFun := fun i => if h : i.val < 3 then φ ⟨i.val, h⟩ else x.1
          inj' := fun i j hij => by
            by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
              simp only [hi, hj, dite_true, dite_false] at hij
            · have := congr_arg Fin.val (φ.injective hij); exact Fin.ext this
            · exact (x.2 ⟨⟨i.val, hi⟩, hij⟩).elim
            · exact (x.2 ⟨⟨j.val, hj⟩, hij.symm⟩).elim
            · exact Fin.ext (by omega) }
    have hsplit : ∑ h : Fin 4 ↪ V × Fin t, termOfG h =
        ∑ φ : Fin 3 ↪ V × Fin t,
          ∑ x : {v : V × Fin t // v ∉ Set.range φ}, termOfG (extend3 φ x) := by
      have hsig_eq : ∀ (ψ₁ ψ₂ : Fin 3 ↪ V × Fin t) (_ : ψ₁ = ψ₂)
          (a : {v : V × Fin t // v ∉ Set.range ψ₁}) (b : {v : V × Fin t // v ∉ Set.range ψ₂}),
          a.1 = b.1 → (⟨ψ₁, a⟩ : Σ ψ : Fin 3 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range ψ}) = ⟨ψ₂, b⟩ := by
        rintro ψ₁ _ rfl a b hab; exact congrArg (Sigma.mk ψ₁) (Subtype.ext hab)
      let e4 : (Σ φ : Fin 3 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range φ}) ≃
          (Fin 4 ↪ V × Fin t) :=
        { toFun := fun ⟨φ, x⟩ => extend3 φ x
          invFun := fun h =>
            let φ : Fin 3 ↪ V × Fin t := (Fin.castLEEmb (by decide : 3 ≤ 4)).trans h
            ⟨φ, ⟨h 3, by
              rintro ⟨i, hi⟩
              have := congr_arg Fin.val (h.injective hi)
              change i.val = 3 at this; omega⟩⟩
          left_inv := fun ⟨φ, x⟩ => by
            have hφ : (Fin.castLEEmb (by decide : 3 ≤ 4)).trans (extend3 φ x) = φ := by
              apply Function.Embedding.ext; intro i
              fin_cases i <;> rfl
            exact hsig_eq _ _ hφ _ _ rfl
          right_inv := fun h => by
            apply Function.Embedding.ext; intro i
            fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e4 (fun p => termOfG (e4 p)) termOfG (fun _ => rfl), Fintype.sum_sigma]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ =>
        Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [hsplit]
    refine Finset.sum_nonpos fun φ _ => ?_
    let fi := m4IdxK1M3
      (edgeSt (toFinDigraph (pullbackDigraph G φ)) 0 1)
      (edgeSt (toFinDigraph (pullbackDigraph G φ)) 0 2)
      (edgeSt (toFinDigraph (pullbackDigraph G φ)) 1 2)
    have hinner : ∑ x : {v : V × Fin t // v ∉ Set.range φ}, termOfG (extend3 φ x) =
        (m4Lam fi : ℚ) *
          ∑ x : {v : V × Fin t // v ∉ Set.range φ},
            (if G.adj (φ 0) x.1 then (-1603 : ℚ) else 897) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [termOfG]
      have h0 : extend3 φ x 0 = φ 0 := rfl
      have h3 : extend3 φ x 3 = x.1 := rfl
      have he : ∀ (a b : Fin 3),
          edgeSt (toFinDigraph (pullbackDigraph G (extend3 φ x)))
            (a.castLE (by decide)) (b.castLE (by decide)) =
          edgeSt (toFinDigraph (pullbackDigraph G φ)) a b := by
        intro a b
        have ha : extend3 φ x (a.castLE (by decide)) = φ a := by fin_cases a <;> rfl
        have hb : extend3 φ x (b.castLE (by decide)) = φ b := by fin_cases b <;> rfl
        simp only [edgeSt, toFinDigraph, pullbackDigraph, ha, hb]
        by_cases hp : G.adj (φ a) (φ b) <;>
          by_cases hq : G.adj (φ b) (φ a) <;> simp [hp, hq]
      rw [show (0 : Fin 4) = (0 : Fin 3).castLE (by decide) from rfl,
        show (1 : Fin 4) = (1 : Fin 3).castLE (by decide) from rfl,
        show (2 : Fin 4) = (2 : Fin 3).castLE (by decide) from rfl,
        he 0 1, he 0 2, he 1 2]
      have hadj : (toFinDigraph (pullbackDigraph G (extend3 φ x))).adj 0 3 = true ↔
          G.adj (φ 0) x.1 := by
        rw [toFinDigraph_adj]; simp [pullbackDigraph, h0, h3]
      by_cases hg : G.adj (φ 0) x.1
      · simp [hadj.mpr hg, hg, fi]
      · have hbf : (toFinDigraph (pullbackDigraph G (extend3 φ x))).adj 0 3 = false :=
          Bool.eq_false_iff.mpr fun ht => hg (hadj.mp ht)
        simp [hbf, hg, fi]
    rw [hinner]
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    set N := Fintype.card (V × Fin t)
    let rem : Finset (V × Fin t) := Finset.univ.filter fun v => v ∉ Set.range φ
    let good : Finset (V × Fin t) := rem.filter fun v => G.adj (φ 0) v
    have hrem_card : rem.card = N - 3 := by
      have hsub : Finset.univ.filter (fun v : V × Fin t => v ∈ Set.range φ) = Finset.univ.image φ := by
        ext v; simp [Set.mem_range]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V × Fin t))) (p := fun v => v ∈ Set.range φ)
      rw [hsub, Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin] at hpart
      change 3 + rem.card = Fintype.card (V × Fin t) at hpart
      change rem.card = Fintype.card (V × Fin t) - 3
      omega
    have hgood_ge : t * r - 2 ≤ good.card := by
      have hdeg_G : t * r ≤ DATG.Targets.CH.outDeg G (φ 0) := by
        rw [lexBlowup_outDeg]; exact Nat.mul_le_mul_left t (hdeg (φ 0).1)
      have hout_sub : DATG.Targets.CH.outN G (φ 0) ⊆ good ∪ {φ 1, φ 2} := by
        intro v hv
        by_cases hmem : v ∈ Set.range φ
        · rcases hmem with ⟨i, rfl⟩
          fin_cases i
          · exact (G.loopless _ (DATG.Targets.CH.mem_outN.mp hv)).elim
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩, DATG.Targets.CH.mem_outN.mp hv⟩)
      have hle : DATG.Targets.CH.outDeg G (φ 0) ≤ good.card + 2 := by
        calc (DATG.Targets.CH.outN G (φ 0)).card
            ≤ (good ∪ {φ 1, φ 2}).card := Finset.card_le_card hout_sub
          _ ≤ good.card + ({φ 1, φ 2} : Finset (V × Fin t)).card := Finset.card_union_le _ _
          _ ≤ good.card + 2 := by
                have := Finset.card_le_two (a := φ 1) (b := φ 2); omega
      omega
    have hsum_rem : ∑ x : {v : V × Fin t // v ∉ Set.range φ},
        (if G.adj (φ 0) x.1 then (-1603 : ℚ) else 897) =
        897 * (rem.card : ℚ) - 2500 * (good.card : ℚ) := by
      have h1 : ∑ x : {v : V × Fin t // v ∉ Set.range φ},
          (if G.adj (φ 0) x.1 then (-1603 : ℚ) else 897) =
          ∑ v ∈ rem, (if G.adj (φ 0) v then (-1603 : ℚ) else 897) := by
        rw [Finset.sum_subtype rem (p := fun v => v ∉ Set.range φ) (fun v => by simp [rem])]
      rw [h1]
      have h2 : ∀ v : V × Fin t, (if G.adj (φ 0) v then (-1603 : ℚ) else 897) =
          897 - 2500 * (if G.adj (φ 0) v then (1 : ℚ) else 0) := fun v => by split_ifs <;> norm_num
      simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [hsum_rem, hrem_card]
    have hN_eq : N = t * n := lexBlowup_card t
    have htr_ge2 : 2 ≤ t * r := by
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
      have ht2 : 2 ≤ t := by omega
      nlinarith
    have hcast_rem : ((N - 3 : ℕ) : ℚ) = (t : ℚ) * (n : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ N), hN_eq, Nat.cast_mul]; norm_num
    have hcast_good : (t : ℚ) * (r : ℚ) - 2 ≤ (good.card : ℚ) := by
      have h1 : ((t * r - 2 : ℕ) : ℚ) ≤ (good.card : ℚ) := by exact_mod_cast hgood_ge
      rw [Nat.cast_sub htr_ge2, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    rw [hcast_rem]
    have ht_ge : (2309 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ((le_max_right _ _).trans ht)
    have hgap : (1 : ℚ) ≤ 2500 * (r : ℚ) - 897 * (n : ℚ) := by
      have : 897 * n + 1 ≤ 2500 * r := hgt
      have hcast : (897 : ℚ) * (n : ℚ) + 1 ≤ 2500 * (r : ℚ) := by exact_mod_cast this
      linarith only [hcast]
    nlinarith only [hcast_good, ht_ge, hgap]

/-! ### Exact Analytical Closure: `3 * (3 * k) * r ≤ 4 * |V|` for ALL `k ≥ 1` (Zero Gap!) -/

private lemma one_sub_le_exp_neg_sub_half_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ Real.exp (-x - x ^ 2 / 2) := by
  let f : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := by
      have ha := hasDerivAt_id t
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const 2
      exact ha.add hb
    have h3 := h1.mul h2.exp
    convert h3 using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hf_deriv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (Real.exp_pos _).le)
  have hle : f x ≤ f 0 := hanti (by simp) hx hx
  simp only [f, sub_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, Real.exp_zero] at hle
  have hneg : Real.exp (-x - x ^ 2 / 2) = (Real.exp (x + x ^ 2 / 2))⁻¹ := by
    rw [show -x - x ^ 2 / 2 = -(x + x ^ 2 / 2) by ring, Real.exp_neg]
  rw [hneg]
  have hp : 0 < Real.exp (x + x ^ 2 / 2) := Real.exp_pos _
  rw [← one_div, le_div_iff₀ hp]
  linarith only [hle]

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) * Real.exp t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((t ^ 2 / 2) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const 2
      exact ha.add hb
    have h2 := h1.mul (Real.hasDerivAt_exp t)
    convert h2 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hg_deriv t).deriv]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hge : g 0 ≤ g u := hmono (by simp) hu hu
  simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.exp_zero, one_mul] at hge
  rw [Real.exp_neg]
  have hp : 0 < Real.exp u := Real.exp_pos _
  exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [hge])

private lemma exp_neg_four_ninths_bounds :
    (641 / 1000 : ℝ) < Real.exp (-(4 / 9 : ℝ)) ∧
      Real.exp (-(4 / 9 : ℝ)) < (1603 / 2500 : ℝ) := by
  have hlo : (641 / 1000 : ℝ) < Real.exp (-(4 / 9 : ℝ)) := by
    -- Lower bound: `exp(4/9) < 1000/641` via `sum_bound`!
    -- Even simpler: `exp(x) ≤ ∑_{k=0}^n x^k/k! + x^{n+1}/((n+1)!*(1-x))` from Mathlib or `exp_bound`!
    have hx : |(4 / 9 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound hx (n := 6) (by decide)
    rw [abs_le] at hb
    have hsum : (∑ m ∈ Finset.range 6, (4 / 9 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(4 / 9 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((Nat.factorial 6 : ℝ) * 6)) < 1000 / 641 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have he_lt : Real.exp (4 / 9 : ℝ) < 1000 / 641 := by linarith only [hb.2, hsum]
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith only [he_lt]
  have hhi : Real.exp (-(4 / 9 : ℝ)) < (1603 / 2500 : ℝ) := by
    have hx : |-(4 / 9 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound hx (n := 6) (by decide)
    rw [abs_le] at hb
    have hsum : (∑ m ∈ Finset.range 6, (-(4 / 9 : ℝ)) ^ m / (Nat.factorial m : ℝ)) +
        |-(4 / 9 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((Nat.factorial 6 : ℝ) * 6)) < 1603 / 2500 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    linarith only [hb.2, hsum]
  exact ⟨hlo, hhi⟩

/-- **Zero-Gap `q = 3 k` Past-Third Theorem (`3 * (3 * k) * r ≤ 4 * |V|`, Helium B2):**
Using `CERT_CH3_M4` (`897 / 2500`) alone together with pointwise ball-growth and the 2-ball bound,
EVERY nonempty finite `QFree (3 * k)` digraph (`k ≥ 1`) with `δ⁺(D) ≥ r` satisfies
**`3 * (3 * k) * r ≤ 4 * |V|`** with ZERO `O(1 / n)` error and ZERO `n₀` cutoff! -/
theorem ch_q3k_four_thirds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {k r : ℕ} (hk : 1 ≤ k)
    (hQ : DATG.Targets.CH.QFree D (3 * k))
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    3 * (3 * k) * r ≤ 4 * Fintype.card V := by
  by_cases hk5 : k ≤ 5
  · exact ch_twoball_beats_four_thirds_smallQ (by omega) (by omega) hQ hdeg
  have hk6 : 6 ≤ k := by omega
  by_contra hgt
  push Not at hgt
  set ρ₀ : ℝ := 4 / (9 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hgt_real : ∀ v : V, ρ₀ * (Fintype.card V : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ) := by
    intro v
    have h1 : (4 : ℝ) * (Fintype.card V : ℝ) < 9 * (k : ℝ) * (r : ℝ) := by
      have : 4 * Fintype.card V < 9 * k * r := by
        rwa [show 9 * k * r = 3 * (3 * k) * r by ring]
      exact_mod_cast this
    have h2 : (r : ℝ) ≤ (DATG.Targets.CH.outDeg D v : ℝ) := by exact_mod_cast hdeg v
    have h3 : ρ₀ * (Fintype.card V : ℝ) < (r : ℝ) := by
      dsimp only [ρ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith only [h1]
    linarith only [h2, h3]
  obtain ⟨n, hn1, D', _, hQ', hgt', hmin'⟩ := exists_min_counterexample hQ hgt_real
  -- Pick `r' := min_v outDeg D' v` on the minimum-order counterexample `D'`.
  let degs := Finset.univ.image (fun v : Fin n => DATG.Targets.CH.outDeg D' v)
  have hdegs_ne : degs.Nonempty := ⟨DATG.Targets.CH.outDeg D' ⟨0, hn1⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨r', hr'_mem, hr'_le⟩ := degs.exists_min_image id hdegs_ne
  obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hr'_mem
  have hdeg' : ∀ v : Fin n, r' ≤ DATG.Targets.CH.outDeg D' v :=
    fun v => hr'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hr'_gt : ρ₀ * (n : ℝ) < (r' : ℝ) := by rw [← hv₀]; exact hgt' v₀
  have h9kr : 4 * n < 9 * k * r' := by
    have h1 : 4 * (n : ℝ) < 9 * (k : ℝ) * (r' : ℝ) := by
      dsimp only [ρ₀] at hr'_gt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hr'_gt
      linarith only [hr'_gt]
    exact_mod_cast h1
  -- Rule out `r' ≤ 1` using `QFree (3 * k) ⟹ 3 * k + 1 ≤ n`.
  have hr'_ge2 : 2 ≤ r' := by
    by_contra hlt
    have h1 : r' = 1 := by
      have : 0 < (r' : ℝ) := lt_trans (mul_pos hρ₀_pos (by exact_mod_cast hn1)) hr'_gt
      have : 0 < r' := by exact_mod_cast this
      omega
    have hwalk : ∀ m : ℕ, m ≤ 3 * k →
        ∃ (f : ℕ → Fin n), (∀ i < m, D'.adj (f i) (f (i + 1))) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨fun _ => ⟨0, hn1⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ m ih =>
        intro hm
        obtain ⟨f, hf⟩ := ih (by omega)
        have hpos : 0 < (DATG.Targets.CH.outN D' (f m)).card := by
          have := hdeg' (f m); unfold DATG.Targets.CH.outDeg at this; omega
        obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp hpos
        refine ⟨fun i => if i = m + 1 then nxt else f i, fun i hi => ?_⟩
        by_cases him : i = m
        · subst him; simp [DATG.Targets.CH.mem_outN.mp hnxt]
        · have hi1 : i ≠ m + 1 := by omega
          have hi2 : i + 1 ≠ m + 1 := by omega
          dsimp only; rw [ite_eq_right hi1, ite_eq_right hi2]; exact hf i (by omega)
    obtain ⟨f, hf⟩ := hwalk (3 * k) le_rfl
    have hinj : Function.Injective (fun i : Fin (3 * k + 1) => f i.val) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hmk_walk : ∀ a b : ℕ, a ≤ b → b ≤ 3 * k → DATG.Targets.CH.Walk D' (b - a) (f a) (f b) := by
        intro a b hab hb
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [Nat.add_sub_cancel_left]
        induction d with
        | zero => exact DATG.Targets.CH.Walk.nil _
        | succ d ih =>
          have h1' := ih (by omega) (by omega)
          have h2' := DATG.Targets.CH.Walk.cons (hf (a + d) (by omega)) (DATG.Targets.CH.Walk.nil _)
          simpa [Nat.add_assoc] using DATG.Targets.CH.walk_trans h1' h2'
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hw := hmk_walk i.val j.val hlt.le (by omega)
        rw [hij] at hw
        exact hQ' (f j.val) (j.val - i.val) (by omega) (by omega) hw
      · have hw := hmk_walk j.val i.val hgt.le (by omega)
        rw [hij] at hw
        exact hQ' (f j.val) (i.val - j.val) (by omega) (by omega) hw
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    subst h1; nlinarith only [hcard, h9kr]
  -- Apply `ch_allQ_twoball_13863_bound` to get `n / k ≥ 30000 * r' / 13863`.
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have h2b : 10000 * (3 * k) * r' ≤ 13863 * n := by
    have := ch_allQ_twoball_13863_bound (by omega : 2 ≤ 3 * k) hQ' hdeg'
    simpa [Fintype.card_fin] using this
  -- Apply `min_counterexample_ball_growth_ratio` at `t = k` and form the `QFree 3` digraph `D'^(k)`.
  have hbg := min_counterexample_ball_growth_ratio hn1 (by omega : 1 ≤ 3 * k) hρ₀_pos hQ' hdeg' hr'_gt hmin'
  have hQ'_gr : DATG.Core.GaloisResidual.QFree D' (3 * k) := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree D' (3 * k)).mp hQ'
  let Dk : Digraph (Fin n) :=
    { adj := fun u v => u ≠ v ∧ ReachLe D' k u v
      loopless := fun _ h => h.1 rfl }
  have hDk_q3 : DATG.Targets.CH.QFree Dk 3 := by
    have hDk_gr : DATG.Core.GaloisResidual.QFree Dk 3 := by
      intro m hm1 hm3 ⟨v, hcyc⟩
      have hlift : ∀ (l : ℕ) (a b : Fin n), ReachIn Dk l a b →
          ∃ s : ℕ, l ≤ s ∧ s ≤ l * k ∧ ReachIn D' s a b := by
        intro l
        induction l with
        | zero => intro a b h; exact ⟨0, le_rfl, by simp, h⟩
        | succ l ih =>
          intro a b ⟨w, haw, hwb⟩
          obtain ⟨s₂, hs2l, hs2u, hw2⟩ := ih w b hwb
          rcases haw.2 with ⟨s₁, hs1k, hw1⟩
          have hs1_pos : 1 ≤ s₁ := Nat.pos_of_ne_zero fun h0 => by
            subst h0; exact haw.1 hw1
          refine ⟨s₁ + s₂, by omega, by nlinarith only [hs1k, hs2u], reachIn_trans hw1 hw2⟩
      obtain ⟨s, hs1, hs2, hwalk⟩ := hlift m v v hcyc
      exact hQ'_gr s (by omega) (by nlinarith only [hs2, hm3]) ⟨v, hwalk⟩
    exact (DATG.Targets.CH.qFree_iff_galoisResidual_qFree Dk 3).mpr hDk_gr
  -- Pick `rk := min_v outDeg Dk v` and apply `ch_q3_897_2500` to `Dk`.
  let degsk := Finset.univ.image (fun v : Fin n => DATG.Targets.CH.outDeg Dk v)
  have hdegsk_ne : degsk.Nonempty := ⟨DATG.Targets.CH.outDeg Dk ⟨0, hn1⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨rk, hrk_mem, hrk_le⟩ := degsk.exists_min_image id hdegsk_ne
  obtain ⟨vk, _, hvk⟩ := Finset.mem_image.mp hrk_mem
  have hdeg_Dk : ∀ v : Fin n, rk ≤ DATG.Targets.CH.outDeg Dk v :=
    fun v => hrk_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hch3 : 2500 * rk ≤ 897 * n := by
    have := ch_q3_897_2500 hDk_q3 hdeg_Dk
    simpa [Fintype.card_fin] using this
  have hout_eq : DATG.Targets.CH.outN Dk vk = (DATG.Core.GaloisResidual.reachBall D' k {vk}).erase vk := by
    ext w
    simp [DATG.Targets.CH.mem_outN, Dk, DATG.Core.GaloisResidual.mem_reachBall, Finset.mem_erase, ne_comm]
  have hrk_gt : ((n : ℝ) - 1) * (1 - (1 - (r' : ℝ) / (n : ℝ)) ^ k) < (rk : ℝ) := by
    rw [← hvk]; unfold DATG.Targets.CH.outDeg; rw [hout_eq]
    exact hbg vk k hk (by omega)
  have hch3_R : 2500 * (rk : ℝ) ≤ 897 * (n : ℝ) := by exact_mod_cast hch3
  -- Analytical closure: `((n - 1) / n) * (1 - (1 - r'/n)^k) > 897/2500` for ALL `k ≥ 6, r' ≥ 2`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
  have hgap_nat : 9 * k * r' - 4 * n ≥ (if r' = 2 then 2 else 1) := by
    by_cases h2 : r' = 2
    · subst h2; simp only [ite_true]; omega
    · simp only [h2, ite_false]; omega
  set j : ℝ := if r' = 2 then 2 else 1
  have hj_le : j ≤ 9 * (k : ℝ) * (r' : ℝ) - 4 * (n : ℝ) := by
    have hcast : ((if r' = 2 then 2 else 1 : ℕ) : ℝ) ≤ ((9 * k * r' - 4 * n : ℕ) : ℝ) := by
      exact_mod_cast hgap_nat
    rw [Nat.cast_sub h9kr.le] at hcast
    push_cast at hcast
    dsimp only [j]; by_cases h2 : r' = 2 <;> simp_all
  have hnk_lb : (30000 : ℝ) * (r' : ℝ) / 13863 ≤ (n : ℝ) / (k : ℝ) := by
    have hcast : (30000 : ℝ) * (k : ℝ) * (r' : ℝ) ≤ 13863 * (n : ℝ) := by
      have : 30000 * k * r' ≤ 13863 * n := by
        rwa [show 30000 * k * r' = 10000 * (3 * k) * r' by ring]
      exact_mod_cast this
    rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith only [hcast]
  have hn_ge25 : (25 : ℝ) ≤ (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge2
    have h6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    have hnk : (30000 * 2 / 13863 : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
      le_trans (by linarith only [h2]) hnk_lb
    have := (le_div_iff₀ hk_pos).mp hnk
    nlinarith only [this, h6]
  set ρ : ℝ := (r' : ℝ) / (n : ℝ)
  have hρ_nn : 0 ≤ ρ := by positivity
  have h1mρ_nn : 0 ≤ 1 - ρ := by
    have hle : r' ≤ n := by
      calc r' ≤ DATG.Targets.CH.outDeg D' v₀ := hdeg' v₀
        _ ≤ n := by unfold DATG.Targets.CH.outDeg; simpa [Fintype.card_fin] using Finset.card_le_univ (DATG.Targets.CH.outN D' v₀)
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle
  set u : ℝ := (k : ℝ) * (ρ - 4 / (9 * (k : ℝ))) + (k : ℝ) * ρ ^ 2 / 2
  have hρ_ge : 4 / (9 * (k : ℝ)) ≤ ρ := le_of_lt ((lt_div_iff₀ hn_pos).mpr hr'_gt)
  have hu_ge : (16 / 25 : ℝ) / (n : ℝ) ≤ u := by
    have h1 : j / (9 * (n : ℝ)) ≤ (k : ℝ) * (ρ - 4 / (9 * (k : ℝ))) := by
      dsimp only [ρ]
      have : (k : ℝ) * ((r' : ℝ) / (n : ℝ) - 4 / (9 * (k : ℝ))) =
          (9 * (k : ℝ) * (r' : ℝ) - 4 * (n : ℝ)) / (9 * (n : ℝ)) := by
        field_simp [hk_pos.ne', hn_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right hj_le (by positivity)
    have h2 : (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ)) / (n : ℝ) ≤ (k : ℝ) * ρ ^ 2 / 2 := by
      have hsq : (4 / (9 * (k : ℝ))) ^ 2 ≤ ρ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hρ_ge 2
      have hstep : (k : ℝ) * (4 / (9 * (k : ℝ))) ^ 2 / 2 ≤ (k : ℝ) * ρ ^ 2 / 2 := by
        nlinarith only [hsq, hk_pos]
      have heq : (k : ℝ) * (4 / (9 * (k : ℝ))) ^ 2 / 2 =
          (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ)) / (n : ℝ) := by
        field_simp [hk_pos.ne', hn_pos.ne']; ring
      linarith only [hstep, heq]
    have ha_lb : (16 / 25 : ℝ) ≤ j / 9 + (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ)) := by
      by_cases h2' : r' = 2
      · have hj2 : j = 2 := by simp [j, h2']
        have hnk2 : (30000 * 2 / 13863 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
          simpa [h2'] using hnk_lb
        rw [hj2]; linarith only [hnk2]
      · have hj1 : j = 1 := by simp [j, h2']
        have hr3 : (3 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (show 3 ≤ r' by omega)
        have hnk3 : (30000 * 3 / 13863 : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          le_trans (by linarith only [hr3]) hnk_lb
        rw [hj1]; linarith only [hnk3]
    have hsum : (j / 9 + (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ))) / (n : ℝ) =
        j / (9 * (n : ℝ)) + (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    calc (16 / 25 : ℝ) / (n : ℝ)
        ≤ (j / 9 + (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ))) / (n : ℝ) :=
            div_le_div_of_nonneg_right ha_lb hn_pos.le
      _ = j / (9 * (n : ℝ)) + (8 / 81 : ℝ) * ((n : ℝ) / (k : ℝ)) / (n : ℝ) := hsum
      _ ≤ u := by dsimp only [u]; linarith only [h1, h2]
  have hu_nn : 0 ≤ u := le_trans (by positivity) hu_ge
  set E : ℝ := Real.exp (-(4 / 9 : ℝ))
  have ⟨hE_lo, hE_hi⟩ := exp_neg_four_ninths_bounds
  have hpow_le : (1 - ρ) ^ k ≤ E * Real.exp (-u) := by
    calc (1 - ρ) ^ k ≤ (Real.exp (-ρ - ρ ^ 2 / 2)) ^ k :=
          pow_le_pow_left₀ h1mρ_nn (one_sub_le_exp_neg_sub_half_sq hρ_nn) k
      _ = Real.exp ((k : ℝ) * (-ρ - ρ ^ 2 / 2)) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(4 / 9 : ℝ) + (-u)) := by
            congr 1; dsimp only [u]; field_simp [hk_pos.ne']; ring
      _ = E * Real.exp (-u) := Real.exp_add _ _
  -- Monotonicity of `t ↦ 1 - t + t^2 / 2` on `[0, 1]`! Let `u0 = (16/25)/n ∈ (0, 1)`.
  set u0 : ℝ := (16 / 25 : ℝ) / (n : ℝ)
  have hu0_nn : 0 ≤ u0 := by positivity
  have hexp_u : Real.exp (-u) ≤ 1 - u0 + u0 ^ 2 / 2 := by
    calc Real.exp (-u) ≤ Real.exp (-u0) := Real.exp_le_exp.mpr (by linarith only [hu_ge])
      _ ≤ 1 - u0 + u0 ^ 2 / 2 := exp_neg_le_quad hu0_nn
  have hE_pos : 0 < E := Real.exp_pos _
  have hfinal_gt : (897 / 2500 : ℝ) * (n : ℝ) < ((n : ℝ) - 1) * (1 - (1 - ρ) ^ k) := by
    have h1 : ((n : ℝ) - 1) * (1 - E * (1 - u0 + u0 ^ 2 / 2)) ≤
        ((n : ℝ) - 1) * (1 - (1 - ρ) ^ k) := by
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := by linarith only [hn_ge25]
      have hsub : E * Real.exp (-u) ≤ E * (1 - u0 + u0 ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp_u hE_pos.le
      have hpow' : (1 - ρ) ^ k ≤ E * (1 - u0 + u0 ^ 2 / 2) := hpow_le.trans hsub
      exact mul_le_mul_of_nonneg_left (by linarith only [hpow']) hn1_nn
    have h2 : (897 / 2500 : ℝ) * (n : ℝ) < ((n : ℝ) - 1) * (1 - E * (1 - u0 + u0 ^ 2 / 2)) := by
      have hmul : (n : ℝ) * (((n : ℝ) - 1) * (1 - E * (1 - u0 + u0 ^ 2 / 2)) -
          (897 / 2500 : ℝ) * (n : ℝ)) =
          (n : ℝ) ^ 2 * (1 - E - 897 / 2500) +
          (n : ℝ) * (E * (16 / 25) - (1 - E)) -
          E * ((16 / 25) + (16 / 25) ^ 2 / 2) +
          E * ((16 / 25) ^ 2 / 2) / (n : ℝ) := by
        dsimp only [u0]; field_simp [hn_pos.ne']; ring
      have hterm1 : 0 ≤ (n : ℝ) ^ 2 * (1 - E - 897 / 2500) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hE_hi])
      have hterm2 : 0 < (n : ℝ) * (E * (16 / 25) - (1 - E)) -
          E * ((16 / 25) + (16 / 25) ^ 2 / 2) := by
        nlinarith only [hE_lo, hE_hi, hn_ge25]
      have hterm3 : 0 ≤ E * ((16 / 25) ^ 2 / 2) / (n : ℝ) := by positivity
      have hpos : 0 < (n : ℝ) * (((n : ℝ) - 1) * (1 - E * (1 - u0 + u0 ^ 2 / 2)) -
          (897 / 2500 : ℝ) * (n : ℝ)) := by linarith only [hmul, hterm1, hterm2, hterm3]
      nlinarith only [hpos, hn_pos]
    exact lt_of_lt_of_le h2 h1
  linarith only [hrk_gt, hch3_R, hfinal_gt]

end FlagSOSCertM4

/-! ## Section 4: Exact `SNC(q)` & `1`-Fragment Spanning Theorems (Helium B1) -/

section SNCQAndFragments

open DATG.Core.Coverage
open DATG.Core.GaloisResidual (ReachLe ReachIn reachLe_refl reachIn_trans
  WeightedQCounterexample qOutShell mem_closedOutPt closedOut outBoundary
  subset_closedOut mem_closedOut IsOriented isOriented_of_qFree weightedExpansion
  reachBall_one_eq_closedOut)
open DATG.Core.AdditiveStructure

/-- **Uniform Singleton Dual Closure for Full Weighted `SNC(q)` (Helium B1, Theorem 2):**
Whenever `G` is a nonempty finite digraph with `diam(G) ≤ q` (`∀ u v, ReachLe G q u v`) and
`q * Δ⁻(G) + 1 ≤ |V|`, full weighted `SNC(q)` holds for ALL nonnegative vertex weights `w : V → ℕ`. -/
theorem weighted_sncQ_diam_deltaIn_closure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hdiam : ∀ u v : V, ReachLe G q u v)
    (hdin : ∀ y : V, q * (G.inN {y}).card + 1 ≤ Fintype.card V)
    (w : V → ℕ) :
    ¬ WeightedQCounterexample G q w := by
  intro hbad
  have hsum_lt : ∑ v : V, ∑ y ∈ qOutShell G q v, w y <
      ∑ v : V, (q - 1) * ∑ y ∈ G.outN {v}, w y :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hbad v
  have hlhs : ∑ v : V, ∑ y ∈ qOutShell G q v, w y =
      ∑ y : V, w y * (Fintype.card V - 1 - (G.inN {y}).card) := by
    have hmem : ∀ v y : V, y ∈ qOutShell G q v ↔ y ≠ v ∧ ¬ G.adj v y := by
      intro v y
      simp only [qOutShell, Finset.mem_sdiff, DATG.Core.GaloisResidual.mem_reachBall, Finset.mem_singleton, exists_eq_left,
        mem_closedOutPt, not_or]
      exact ⟨fun ⟨_, hne, hna⟩ => ⟨hne, hna⟩, fun ⟨hne, hna⟩ => ⟨hdiam v y, hne, hna⟩⟩
    calc ∑ v : V, ∑ y ∈ qOutShell G q v, w y
        = ∑ v : V, ∑ y : V, if y ≠ v ∧ ¬ G.adj v y then w y else 0 :=
            Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter]; congr 1; ext y; simp [hmem v y]
      _ = ∑ y : V, ∑ v : V, if y ≠ v ∧ ¬ G.adj v y then w y else 0 := Finset.sum_comm
      _ = ∑ y : V, w y * (Finset.univ.filter fun v : V => y ≠ v ∧ ¬ G.adj v y).card :=
            Finset.sum_congr rfl fun y _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ y : V, w y * (Fintype.card V - 1 - (G.inN {y}).card) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            let A := G.inN {y}
            let B := Finset.univ.filter fun v : V => y ≠ v ∧ ¬ G.adj v y
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro v hvA hvB
              have hadj : G.adj v y := by simpa [A, Digraph.mem_inN] using hvA
              exact (Finset.mem_filter.mp hvB).2.2 hadj
            have hunion : A ∪ B = Finset.univ.erase y := by
              ext v
              simp only [A, B, Finset.mem_union, Digraph.mem_inN, Finset.mem_singleton,
                exists_eq_left, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true]
              constructor
              · rintro (hadj | ⟨hne, _⟩)
                · rintro rfl; exact G.loopless v hadj
                · exact hne.symm
              · intro hne
                by_cases h : G.adj v y
                · exact Or.inl h
                · exact Or.inr ⟨hne.symm, h⟩
            have hcard : A.card + B.card = Fintype.card V - 1 := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion,
                Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
            change (G.inN {y}).card + (Finset.univ.filter fun v : V => y ≠ v ∧ ¬ G.adj v y).card =
              Fintype.card V - 1 at hcard
            omega
  have hrhs : ∑ v : V, (q - 1) * ∑ y ∈ G.outN {v}, w y =
      ∑ y : V, w y * ((q - 1) * (G.inN {y}).card) := by
    rw [← Finset.mul_sum]
    calc (q - 1) * ∑ v : V, ∑ y ∈ G.outN {v}, w y
        = (q - 1) * ∑ v : V, ∑ y : V, if G.adj v y then w y else 0 := by
            congr 1; refine Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter]; congr 1; ext y; simp [Digraph.mem_outN]
      _ = (q - 1) * ∑ y : V, ∑ v : V, if G.adj v y then w y else 0 := by rw [Finset.sum_comm]
      _ = (q - 1) * ∑ y : V, w y * (G.inN {y}).card := by
            congr 1; refine Finset.sum_congr rfl fun y _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
              congr 2; ext v; simp [Digraph.mem_inN]
      _ = ∑ y : V, w y * ((q - 1) * (G.inN {y}).card) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs, hrhs] at hsum_lt
  have hge : ∑ y : V, w y * ((q - 1) * (G.inN {y}).card) ≤
      ∑ y : V, w y * (Fintype.card V - 1 - (G.inN {y}).card) :=
    Finset.sum_le_sum fun y _ => Nat.mul_le_mul_left (w y) (by
      have := hdin y
      have hq_eq : (q - 1) * (G.inN {y}).card + (G.inN {y}).card = q * (G.inN {y}).card := by
        have h : q = (q - 1) + 1 := by omega
        conv_rhs => rw [h, add_mul, one_mul]
      omega)
  omega

/-- **All-`q` Weighted `1`-Fragment Spanning Theorem (Helium B1, Theorem 2):**
On every `(G, w)` satisfying Seacrest's all-`q` weighted shell-contraction property (`q ≥ 2`),
EVERY weighted `1`-fragment `F` satisfies:
1. `reachBall G q F = Finset.univ` (`F^{+q} = V`);
2. `∑ v, w v < (∑ y ∈ F, w y) + q * κ_{1, w}(G)`;
3. `∑ y ∈ Finset.univ \ closedOut G F, w y < (q - 1) * κ_{1, w}(G)`. -/
theorem weighted_oneFragment_spanning_allQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (w : V → ℕ)
    (hcontract : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \ closedOut G X, w y < (q - 1) * weightedExpansion G w X)
    {F : Finset V} (hF : IsWeightedKFragment G w 1 F) :
    DATG.Core.GaloisResidual.reachBall G q F = Finset.univ ∧
    (∑ v : V, w v < (∑ y ∈ F, w y) + q * weightedKappa G w 1) ∧
    (∑ y ∈ Finset.univ \ closedOut G F, w y < (q - 1) * weightedKappa G w 1) := by
  have hFne : F.Nonempty := Finset.card_pos.mp hF.1.1
  have hFprop : F ≠ Finset.univ := by
    intro huniv
    have hext := hF.1.2
    have hcl_univ : closedOut G Finset.univ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v => subset_closedOut G Finset.univ (Finset.mem_univ v)
    have hemp : exterior G F = ∅ := by rw [huniv, exterior, hcl_univ, Finset.sdiff_self]
    rw [hemp, Finset.card_empty] at hext; omega
  have hspan : DATG.Core.GaloisResidual.reachBall G q F = Finset.univ := by
    by_contra hne_univ
    have hmono : ∀ a b : ℕ, a ≤ b →
        DATG.Core.GaloisResidual.reachBall G a F ⊆ DATG.Core.GaloisResidual.reachBall G b F := fun a b hab y hy => by
      rcases DATG.Core.GaloisResidual.mem_reachBall.mp hy with ⟨x, hx, m, hm, hw⟩
      exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, m, hm.trans hab, hw⟩
    have htel : ∀ k : ℕ,
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G (1 + k) F \ closedOut G F, w y =
          ∑ t ∈ Finset.range k, weightedExpansion G w (DATG.Core.GaloisResidual.reachBall G (1 + t) F) := by
      intro k
      induction k with
      | zero => simp [reachBall_one_eq_closedOut]
      | succ k ih =>
        have hstep : DATG.Core.GaloisResidual.reachBall G (1 + (k + 1)) F =
            closedOut G (DATG.Core.GaloisResidual.reachBall G (1 + k) F) := by
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, reachBall_succ_eq_closedOut]
        have hsub1 : closedOut G F ⊆ DATG.Core.GaloisResidual.reachBall G (1 + k) F := by
          rw [← reachBall_one_eq_closedOut]; exact hmono 1 (1 + k) (by omega)
        have hpart : DATG.Core.GaloisResidual.reachBall G (1 + (k + 1)) F \ closedOut G F =
            (DATG.Core.GaloisResidual.reachBall G (1 + k) F \ closedOut G F) ∪
              outBoundary G (DATG.Core.GaloisResidual.reachBall G (1 + k) F) := by
          rw [hstep]; ext y
          simp only [Finset.mem_sdiff, Finset.mem_union, outBoundary]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h3 : y ∈ DATG.Core.GaloisResidual.reachBall G (1 + k) F
            · exact Or.inl ⟨h3, h2⟩
            · exact Or.inr ⟨h1, h3⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h3⟩)
            · exact ⟨subset_closedOut G _ h1, h2⟩
            · exact ⟨h1, fun hc => h3 (hsub1 hc)⟩
        have hdisj : Disjoint (DATG.Core.GaloisResidual.reachBall G (1 + k) F \ closedOut G F)
            (outBoundary G (DATG.Core.GaloisResidual.reachBall G (1 + k) F)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_sdiff.mp hy1).1
        rw [hpart, Finset.sum_union hdisj, ih, Finset.sum_range_succ, weightedExpansion]
    have hsum_ge : (q - 1) * weightedKappa G w 1 ≤
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q F \ closedOut G F, w y := by
      have hq_eq : 1 + (q - 1) = q := by omega
      conv_rhs => rw [← hq_eq, htel (q - 1)]
      calc (q - 1) * weightedKappa G w 1
          = ∑ _t ∈ Finset.range (q - 1), weightedKappa G w 1 := by
              simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range (q - 1),
              weightedExpansion G w (DATG.Core.GaloisResidual.reachBall G (1 + t) F) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_lt : t < q - 1 := Finset.mem_range.mp ht
              have hsep : IsKSeparable G 1 (DATG.Core.GaloisResidual.reachBall G (1 + t) F) := by
                refine ⟨Finset.card_pos.mpr (hFne.mono (by
                  intro x hx; exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, reachLe_refl G _ x⟩)), ?_⟩
                obtain ⟨z, hz⟩ : (Finset.univ \ DATG.Core.GaloisResidual.reachBall G q F).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  exact hne_univ (Finset.eq_univ_iff_forall.mpr fun z => by
                    by_contra hz; exact (Finset.eq_empty_iff_forall_notMem.mp hemp z)
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩))
                have hz_not : z ∉ DATG.Core.GaloisResidual.reachBall G q F := (Finset.mem_sdiff.mp hz).2
                have hz_ext : z ∈ exterior G (DATG.Core.GaloisResidual.reachBall G (1 + t) F) := by
                  rw [mem_exterior, ← reachBall_succ_eq_closedOut]
                  exact fun h => hz_not (hmono (1 + t + 1) q (by omega) h)
                exact Finset.card_pos.mpr ⟨z, hz_ext⟩
              exact weightedKappa_le (w := w) hsep
    have hlt := hcontract F hFne hFprop
    rw [hF.2] at hlt
    omega
  have hobs := DATG.Targets.CH.V2Strike.ch_minimal_sncQ_weighted_fragment_obstruction hq w hcontract hF
  rw [hspan] at hobs
  have hlt_tail : ∑ y ∈ Finset.univ \ closedOut G F, w y < (q - 1) * weightedKappa G w 1 := by
    have hlt := hcontract F hFne hFprop
    rwa [hspan, hF.2] at hlt
  exact ⟨hspan, hobs, hlt_tail⟩

/-- **Unweighted `SNC(q)` for `δ⁺(G) ≤ 1` (All `q ≥ 2`, Helium B1 Theorem 3.1):**
Every finite nonempty `QFree q` digraph (`q ≥ 2`) with minimum out-degree `outDeg G v ≤ 1`
satisfies `(q - 1) * outDeg G v ≤ |B_q(v) \ B_1(v)|`. -/
theorem unweighted_sncQ_minOutDeg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Targets.CH.QFree G q)
    {v : V} (hmin : ∀ u : V, DATG.Targets.CH.outDeg G v ≤ DATG.Targets.CH.outDeg G u)
    (hd : DATG.Targets.CH.outDeg G v ≤ 1) :
    (q - 1) * DATG.Targets.CH.outDeg G v ≤
      (DATG.Core.GaloisResidual.reachBall G q {v} \ closedOut G {v}).card := by
  by_cases h0 : DATG.Targets.CH.outDeg G v = 0
  · simp [h0]
  have h1 : DATG.Targets.CH.outDeg G v = 1 := by omega
  rw [h1, mul_one]
  have hpos : ∀ u : V, 1 ≤ (DATG.Targets.CH.outN G u).card := fun u => by
    have := hmin u; unfold DATG.Targets.CH.outDeg at this h1; omega
  have hchain : ∀ m : ℕ, ∃ f : ℕ → V, f 0 = v ∧ ∀ i < m, G.adj (f i) (f (i + 1)) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => v, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp (hpos (f m))
      refine ⟨fun i => if i = m + 1 then nxt else f i, by simp [hf0], fun i hi => ?_⟩
      by_cases him : i = m
      · subst him; simp [DATG.Targets.CH.mem_outN.mp hnxt]
      · have hi1 : i ≠ m + 1 := by omega
        have hi2 : i + 1 ≠ m + 1 := by omega
        dsimp only; rw [ite_eq_right hi1, ite_eq_right hi2]; exact hf i (by omega)
  obtain ⟨f, hf0, hf⟩ := hchain q
  have hwalk : ∀ a b : ℕ, a ≤ b → b ≤ q → DATG.Targets.CH.Walk G (b - a) (f a) (f b) := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => exact DATG.Targets.CH.Walk.nil _
    | succ d ih =>
      have h1' := ih (by omega) (by omega)
      have h2' := DATG.Targets.CH.Walk.cons (hf (a + d) (by omega)) (DATG.Targets.CH.Walk.nil _)
      simpa [Nat.add_assoc] using DATG.Targets.CH.walk_trans h1' h2'
  have hinj : Function.Injective (fun i : Fin (q + 1) => f i.val) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hw := hwalk i.val j.val hlt.le (by omega)
      rw [hij] at hw
      exact hQ (f j.val) (j.val - i.val) (by omega) (by omega) hw
    · have hw := hwalk j.val i.val hgt.le (by omega)
      rw [hij] at hw
      exact hQ (f j.val) (i.val - j.val) (by omega) (by omega) hw
  have hQ_gr : DATG.Core.GaloisResidual.QFree G q := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).mp hQ
  let img : Finset V := (Finset.Icc 2 q).image f
  have himg_card : img.card = q - 1 := by
    have hinj_on : Set.InjOn f (Finset.Icc 2 q : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have := hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) hab
      simpa using congr_arg Fin.val this
    rw [Finset.card_image_of_injOn hinj_on, Nat.card_Icc]; omega
  have himg_sub : img ⊆ DATG.Core.GaloisResidual.reachBall G q {v} \ closedOut G {v} := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · have hwm : ReachIn G m v (f m) := by
        have hw' := hwalk 0 m (Nat.zero_le m) hm.2
        rw [hf0, Nat.sub_zero] at hw'
        have hconv : ∀ (k : ℕ) (a b : V), DATG.Targets.CH.Walk G k a b → ReachIn G k a b := by
          intro k a b h; induction h with
          | nil _ => rfl
          | cons hadj _ ih => exact ⟨_, hadj, ih⟩
        exact hconv m v (f m) hw'
      exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, m, hm.2, hwm⟩
    · intro hcl
      rcases mem_closedOut.mp hcl with hmem_v | ⟨x, hx, hxv⟩
      · rw [Finset.mem_singleton] at hmem_v
        have := hinj (a₁ := ⟨m, by omega⟩) (a₂ := ⟨0, by omega⟩) (hmem_v.trans hf0.symm)
        simp only [Fin.ext_iff] at this; omega
      · rw [Finset.mem_singleton] at hx; subst x
        have h1_mem : f 1 ∈ DATG.Targets.CH.outN G v := by
          rw [DATG.Targets.CH.mem_outN, ← hf0]; exact hf 0 (by omega)
        have hm_mem : f m ∈ DATG.Targets.CH.outN G v := DATG.Targets.CH.mem_outN.mpr hxv
        have hsubsing : (DATG.Targets.CH.outN G v).card ≤ 1 := by
          unfold DATG.Targets.CH.outDeg at hd; omega
        have heq : f m = f 1 := Finset.card_le_one.mp hsubsing _ hm_mem _ h1_mem
        have := hinj (a₁ := ⟨m, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
        simp only [Fin.ext_iff] at this; omega
  rw [← himg_card]
  exact Finset.card_le_card himg_sub

/-- **Unweighted `SNC(3)` at `δ⁺(G) = 2` (Helium B1, Theorem 3.2):**
Every finite nonempty `QFree 3` digraph with `δ⁺(G) = 2` and `outDeg G v = 2` satisfies
`4 ≤ |B_3(v) \ B_1(v)|` (i.e., `2 * outDeg G v ≤ |N^{++}(v)| + |N^{+++}(v)|`). -/
theorem unweighted_snc3_minOutDeg_eq_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hQ : DATG.Targets.CH.QFree G 3)
    (hdeg : ∀ u : V, 2 ≤ DATG.Targets.CH.outDeg G u)
    {v : V} (hv : DATG.Targets.CH.outDeg G v = 2) :
    4 ≤ (DATG.Core.GaloisResidual.reachBall G 3 {v} \ closedOut G {v}).card := by
  have hQ_gr : DATG.Core.GaloisResidual.QFree G 3 := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree G 3).mp hQ
  have hOr : IsOriented G := isOriented_of_qFree (by decide : 2 ≤ 3) hQ_gr
  let N1 := DATG.Targets.CH.outN G v
  let B1 := closedOut G {v}
  let B2 := DATG.Core.GaloisResidual.reachBall G 2 {v}
  let B3 := DATG.Core.GaloisResidual.reachBall G 3 {v}
  let N2 := B2 \ B1
  let N3 := B3 \ B2
  have hB1_sub_B2 : B1 ⊆ B2 := by
    rw [show B1 = DATG.Core.GaloisResidual.reachBall G 1 {v} from (reachBall_one_eq_closedOut G {v}).symm]
    intro y hy; rcases DATG.Core.GaloisResidual.mem_reachBall.mp hy with ⟨x, hx, m, hm, hw⟩
    exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, m, by omega, hw⟩
  have hB2_sub_B3 : B2 ⊆ B3 := by
    intro y hy; rcases DATG.Core.GaloisResidual.mem_reachBall.mp hy with ⟨x, hx, m, hm, hw⟩
    exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, m, by omega, hw⟩
  have hsplit : (B3 \ B1).card = N2.card + N3.card := by
    have hdisj : Disjoint N2 N3 := by
      rw [Finset.disjoint_left]; intro y h2 h3
      exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_sdiff.mp h2).1
    have hunion : N2 ∪ N3 = B3 \ B1 := by
      ext y; simp only [N2, N3, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h2, h1⟩ | ⟨h3, h2⟩)
        · exact ⟨hB2_sub_B3 h2, h1⟩
        · exact ⟨h3, fun h1 => h2 (hB1_sub_B2 h1)⟩
      · rintro ⟨h3, h1⟩
        by_cases h2 : y ∈ B2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h3, h2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hv_not_N1 : v ∉ N1 := by simp [N1, DATG.Targets.CH.mem_outN, G.loopless v]
  have hB1_card : B1.card = 3 := by
    have : B1 = insert v N1 := by
      ext y; simp [B1, N1, mem_closedOut, DATG.Targets.CH.mem_outN]
    rw [this, Finset.card_insert_of_notMem hv_not_N1, show N1.card = 2 from hv]
  change 4 ≤ (B3 \ B1).card
  rw [hsplit]
  by_cases hN3_empty : N3.card = 0
  · -- Case 1: `N3 = ∅`, so `B2` is out-closed with `δ⁺ ≥ 2`; `ch_q3_two_fifths` gives `13 ≤ 2 * |B2|`!
    have hN3_eq : N3 = ∅ := Finset.card_eq_zero.mp hN3_empty
    have hclosed : ∀ u ∈ B2, ∀ w : V, G.adj u w → w ∈ B2 := by
      intro u hu w huw
      have hw3 : w ∈ B3 := by
        rcases DATG.Core.GaloisResidual.mem_reachBall.mp hu with ⟨x, hx, m, hm, hw⟩
        exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, m + 1, by omega, reachIn_trans hw ⟨w, huw, rfl⟩⟩
      by_contra hnot
      have : w ∈ N3 := Finset.mem_sdiff.mpr ⟨hw3, hnot⟩
      rw [hN3_eq] at this; exact Finset.notMem_empty _ this
    have : Nonempty ↥B2 := ⟨⟨v, DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, reachLe_refl G 2 v⟩⟩⟩
    have hdeg_B2 : ∀ u : ↥B2, 2 ≤ DATG.Targets.CH.outDeg (G.induce B2) u := by
      intro u
      rw [outDeg_induce_eq_inter]
      have hsub : DATG.Targets.CH.outN G u.1 ⊆ B2 := fun w hw =>
        hclosed u.1 u.2 w (DATG.Targets.CH.mem_outN.mp hw)
      rw [Finset.inter_eq_left.mpr hsub]; exact hdeg u.1
    have h25 := DATG.Targets.CH.V2Strike.ch_q3_two_fifths (by decide : 1 ≤ 2) (qFree_induce hQ B2) hdeg_B2
    rw [Fintype.card_coe] at h25
    have hB2_card : B2.card = B1.card + N2.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB1_sub_B2]
    omega
  · -- Case 2: `N3.card ≥ 1`. Obtain sink `u₁` of `N1` giving `N2.card ≥ 2`; rule out `(2, 1)`.
    obtain ⟨u₁, u₂, hu12, hN1_eq⟩ := Finset.card_eq_two.mp (show N1.card = 2 from hv)
    have hvu1 : G.adj v u₁ := DATG.Targets.CH.mem_outN.mp (by change u₁ ∈ N1; rw [hN1_eq]; simp)
    have hvu2 : G.adj v u₂ := DATG.Targets.CH.mem_outN.mp (by change u₂ ∈ N1; rw [hN1_eq]; simp)
    -- Swap if needed so `¬ G.adj u₁ u₂`, making `u₁` a sink of `N1`!
    have hex_sink : ∃ s t : V, s ≠ t ∧ N1 = {s, t} ∧ G.adj v s ∧ G.adj v t ∧ ¬ G.adj s t := by
      by_cases h12 : G.adj u₁ u₂
      · exact ⟨u₂, u₁, hu12.symm, by rw [hN1_eq, Finset.pair_comm], hvu2, hvu1, hOr u₁ u₂ h12⟩
      · exact ⟨u₁, u₂, hu12, hN1_eq, hvu1, hvu2, h12⟩
    obtain ⟨s, t, hst, hN1_st, hvs, hvt, hnst⟩ := hex_sink
    have hs_out_sub : DATG.Targets.CH.outN G s ⊆ N2 := by
      intro w hw
      have hsw : G.adj s w := DATG.Targets.CH.mem_outN.mp hw
      have hw2 : w ∈ B2 := DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, 2, le_rfl,
        ⟨s, hvs, ⟨w, hsw, rfl⟩⟩⟩
      refine Finset.mem_sdiff.mpr ⟨hw2, fun hw1 => ?_⟩
      rcases mem_closedOut.mp hw1 with hwv | ⟨x, hx, hxw⟩
      · rw [Finset.mem_singleton] at hwv; rw [hwv] at hsw
        exact hOr v s hvs hsw
      · rw [Finset.mem_singleton] at hx; rw [hx] at hxw
        have hwN1 : w ∈ ({s, t} : Finset V) := by rw [← hN1_st]; exact DATG.Targets.CH.mem_outN.mpr hxw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwN1
        rcases hwN1 with hws | hwt
        · rw [hws] at hsw; exact G.loopless s hsw
        · rw [hwt] at hsw; exact hnst hsw
    have hN2_ge2 : 2 ≤ N2.card := (hdeg s).trans (Finset.card_le_card hs_out_sub)
    by_contra hlt4
    have hN2_eq2 : N2.card = 2 := by omega
    have hN3_eq1 : N3.card = 1 := by omega
    obtain ⟨w₁, w₂, hw12, hN2_eq⟩ := Finset.card_eq_two.mp hN2_eq2
    obtain ⟨z, hN3_eq⟩ := Finset.card_eq_one.mp hN3_eq1
    have hN2_eq_out : N2 = DATG.Targets.CH.outN G s :=
      (Finset.eq_of_subset_of_card_le hs_out_sub (by rw [hN2_eq2]; exact hdeg s)).symm
    have hsw1 : G.adj s w₁ := DATG.Targets.CH.mem_outN.mp (by rw [← hN2_eq_out, hN2_eq]; simp)
    have hsw2 : G.adj s w₂ := DATG.Targets.CH.mem_outN.mp (by rw [← hN2_eq_out, hN2_eq]; simp)
    -- No back-arc `w → u` from `N2` to `N1`!
    have hno_back : ∀ w ∈ N2, ∀ u ∈ N1, ¬ G.adj w u := by
      intro w hw u hu hwu
      have hw_sw : G.adj s w := DATG.Targets.CH.mem_outN.mp (by rw [← hN2_eq_out]; exact hw)
      have hu_st : u = s ∨ u = t := by
        have : u ∈ ({s, t} : Finset V) := by rw [← hN1_st]; exact hu
        simpa using this
      rcases hu_st with hus | hut
      · rw [hus] at hwu; exact hOr s w hw_sw hwu
      · rw [hut] at hwu
        -- `w → t`: then `t` must send to `s` OR to both `w₁, w₂` (both give a cycle ≤ 3!).
        have ht_out_sub : DATG.Targets.CH.outN G t ⊆ insert s N2 := by
          intro x hx
          have htx : G.adj t x := DATG.Targets.CH.mem_outN.mp hx
          have hx2 : x ∈ B2 := DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨v, Finset.mem_singleton_self v, 2, le_rfl,
            ⟨t, hvt, ⟨x, htx, rfl⟩⟩⟩
          by_cases hx1 : x ∈ B1
          · rcases mem_closedOut.mp hx1 with hxv | ⟨y, hy, hyx⟩
            · rw [Finset.mem_singleton] at hxv; rw [hxv] at htx; exact (hOr v t hvt htx).elim
            · rw [Finset.mem_singleton] at hy; rw [hy] at hyx
              have hxN1 : x ∈ ({s, t} : Finset V) := by rw [← hN1_st]; exact DATG.Targets.CH.mem_outN.mpr hyx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxN1
              rcases hxN1 with hxs | hxt
              · rw [hxs]; exact Finset.mem_insert_self s N2
              · rw [hxt] at htx; exact (G.loopless t htx).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩)
        by_cases hts : G.adj t s
        · exact hQ_gr 3 (by decide) le_rfl ⟨t, ⟨s, hts, ⟨w, hw_sw, ⟨t, hwu, rfl⟩⟩⟩⟩
        · have hsub_N2 : DATG.Targets.CH.outN G t ⊆ N2 := fun x hx => by
            have := ht_out_sub hx
            rcases Finset.mem_insert.mp this with hxs | hx2
            · rw [hxs] at hx; exact (hts (DATG.Targets.CH.mem_outN.mp hx)).elim
            · exact hx2
          have htw : G.adj t w := by
            have heq := Finset.eq_of_subset_of_card_le hsub_N2 (by rw [hN2_eq2]; exact hdeg t)
            exact DATG.Targets.CH.mem_outN.mp (by rw [heq]; exact hw)
          exact hOr t w htw hwu
    -- Every `w ∈ N2` sends all its out-neighbors into `N2 ∪ {z}`!
    have hN2_out : ∀ w ∈ N2, DATG.Targets.CH.outN G w ⊆ N2 ∪ {z} := by
      intro w hw x hx
      have hwx : G.adj w x := DATG.Targets.CH.mem_outN.mp hx
      have hx3 : x ∈ B3 := by
        rcases DATG.Core.GaloisResidual.mem_reachBall.mp (Finset.mem_sdiff.mp hw).1 with ⟨a, ha, m, hm, hwalk⟩
        exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨a, ha, m + 1, by omega, reachIn_trans hwalk ⟨x, hwx, rfl⟩⟩
      by_cases hx2 : x ∈ B2
      · by_cases hx1 : x ∈ B1
        · rcases mem_closedOut.mp hx1 with hxv | ⟨a, ha, hax⟩
          · rw [Finset.mem_singleton] at hxv; rw [hxv] at hwx
            exact (hQ_gr 3 (by decide) le_rfl ⟨v, ⟨s, hvs, ⟨w,
              DATG.Targets.CH.mem_outN.mp (by rw [← hN2_eq_out]; exact hw), ⟨v, hwx, rfl⟩⟩⟩⟩).elim
          · rw [Finset.mem_singleton] at ha; rw [ha] at hax
            exact (hno_back w hw x (DATG.Targets.CH.mem_outN.mpr hax) hwx).elim
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩)
      · have : x ∈ N3 := Finset.mem_sdiff.mpr ⟨hx3, hx2⟩
        rw [hN3_eq] at this; exact Finset.mem_union_right _ this
    -- `w₁` has `d⁺(w₁) ≥ 2` inside `{w₁, w₂, z} \ {w₁} = {w₂, z}`, forcing `w₁ → w₂`; symmetrically `w₂ → w₁`!
    have hw1_sub : DATG.Targets.CH.outN G w₁ ⊆ {w₂, z} := by
      intro x hx
      have := hN2_out w₁ (by rw [hN2_eq]; simp) hx
      rw [hN2_eq] at this
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with (hx1 | hx2) | hxz
      · have h1 := DATG.Targets.CH.mem_outN.mp hx; rw [hx1] at h1
        exact (G.loopless w₁ h1).elim
      · exact Or.inl hx2
      · exact Or.inr hxz
    have hw2_sub : DATG.Targets.CH.outN G w₂ ⊆ {w₁, z} := by
      intro x hx
      have := hN2_out w₂ (by rw [hN2_eq]; simp) hx
      rw [hN2_eq] at this
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with (hx1 | hx2) | hxz
      · exact Or.inl hx1
      · have h2 := DATG.Targets.CH.mem_outN.mp hx; rw [hx2] at h2
        exact (G.loopless w₂ h2).elim
      · exact Or.inr hxz
    have hw1_eq : DATG.Targets.CH.outN G w₁ = {w₂, z} :=
      Finset.eq_of_subset_of_card_le hw1_sub (by
        calc ({w₂, z} : Finset V).card ≤ 2 := Finset.card_le_two
          _ ≤ (DATG.Targets.CH.outN G w₁).card := hdeg w₁)
    have hw2_eq : DATG.Targets.CH.outN G w₂ = {w₁, z} :=
      Finset.eq_of_subset_of_card_le hw2_sub (by
        calc ({w₁, z} : Finset V).card ≤ 2 := Finset.card_le_two
          _ ≤ (DATG.Targets.CH.outN G w₂).card := hdeg w₂)
    have h12 : G.adj w₁ w₂ := DATG.Targets.CH.mem_outN.mp (by rw [hw1_eq]; simp)
    have h21 : G.adj w₂ w₁ := DATG.Targets.CH.mem_outN.mp (by rw [hw2_eq]; simp)
    exact hOr w₁ w₂ h12 h21

end SNCQAndFragments

end DATG.Targets.CH.BallGrowthAndSpectral
