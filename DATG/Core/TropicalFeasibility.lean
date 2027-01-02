/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.CyclePacking
import DATG.Core.StationaryQuadratic
import Mathlib.Tactic

/-!
# DATG.Core.TropicalFeasibility — Two-Sided Tropical Linear Feasibility, `r`-Path Tropical Swap Completeness, Rotated-SOC Perspective KKT, & Adaptive Kemeny–Snell Bregman SOS

Core Engine #84 of Directed Arithmetic Tensor Geometry (`DATG`), formalizing:

1. **Section 1 — Two-Sided Tropical Linear Feasibility & Dual Min-Player Certificate (`Neon 174` Thm 1.1):**
   - `TropicalSystem`, `SatisfiesTropical`, exact `Finset.sup` equivalence `satisfiesTropical_iff_sup_le_sup`,
     `TropicalPrimalCert`, and `TropicalDualCert` over any linearly ordered additive abelian group `K`.
   - `tropical_dual_sound` & `tropical_dual_empty_support`: 5-line soundness proof certifying `x i = ⊥`
     for all `i ∈ U` (and `S_max = ∅` when `U = univ`) in EVERY solution `x` of `A ⊙ x ≤ B ⊙ x`.
   - `tropical_dual_of_cycleMean_ge`: completeness bridge to `CyclePacking.strong_potential_cycle_duality`,
     constructing an explicit `TropicalDualCert` over `ℝ` from any closed Min-policy whose compressed
     cycles (including self-loops) have positive margin `≥ ε > 0`.
2. **Section 2 — General `r`-Path Tropical Swap Hierarchy `T^(r)(H)` & Exact Completeness at `r = g - 1` (`Neon 179` Thm 2.1):**
   - `SwapSystem`, `swapTropicalSystem`, base-`(B_r)` shifted-exponential cycle weight `swapCycleWeight`.
   - `swap_base_localization`: for ANY solution `x` of `swapTropicalSystem S`, every maximizing cycle
     `cStar` has BOTH its evicted and added `r`-paths disjoint from the finite support of `x`.
   - `swap_top_level_completeness_iff`: exact completeness at `r = g - 1` (disjoint cycle-path sets
     on a loopless swap digraph): `S_max ≠ ∅ ↔ ∃ cStar, ∀ c', ¬ S.swap cStar c'` (existence of a
     sink cycle in `G_swap(H)`), with every maximizer being a sink.
3. **Section 3 — Zero-Radical Rotated-SOC Perspective KKT & Parameter-Free Adaptive Kemeny–Snell Bregman SOS (`Neon 174` Thm 3.1 + `Neon 178` Thm 2.2):**
   - `IsPSDMatrix`, `convexQP_kkt_lower_bound`, `rotatedSOC_perspective_iff`, and
     `minNorm_farkas_of_monotoneLCP`.
   - `Qsym`, `SDx`, `QBreg`, `Spot`, `BKS`, and parameter-free adaptive Kemeny–Snell Bregman matrix
     `QKS`.
   - `bregman_psd_implies_quad_le_one`: `IsPSDMatrix (QBreg M x) → m ⬝ᵥ (M *ᵥ m) ≤ 1`.
   - `kemeny_snell_bregman_sos_identity` & `kemeny_snell_bregman_psd_iff`: exact algebraic SOS
     identity `vᵀ Q_KS^* v = (1 - C) (1ᵀ v)² + ∑ M_ij (√(x_j/x_i) u_i - √(x_i/x_j) u_j)²` and
     universal equivalence `IsPSDMatrix (QKS M x m Z) ↔ m ⬝ᵥ (M *ᵥ m) ≤ 1`!
-/

namespace DATG.Core.TropicalFeasibility

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.CyclePacking

/-! ## Section 1: Two-Sided Tropical Linear Feasibility & Dual Min-Player Certificate -/

section TwoSidedTropical

/-- Finite two-sided tropical (max-plus) linear system `A ⊙ x ≤ B ⊙ x` with entries in
`WithBot K`, where `⊥` represents `-∞`. -/
structure TropicalSystem (K : Type*) (m n : Type*) where
  /-- Left-hand-side max-plus matrix `A`. -/
  A : m → n → WithBot K
  /-- Right-hand-side max-plus matrix `B`. -/
  B : m → n → WithBot K

/-- A vector `x : n → WithBot K` satisfies the two-sided tropical linear inequality
`max_i (A r i + x i) ≤ max_j (B r j + x j)` for every row `r : m`. -/
def SatisfiesTropical {K m n : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (T : TropicalSystem K m n) (x : n → WithBot K) : Prop :=
  ∀ (r : m) (i : n) (a xi : K),
    T.A r i = (a : WithBot K) → x i = (xi : WithBot K) →
    ∃ (j : n) (b xj : K),
      T.B r j = (b : WithBot K) ∧ x j = (xj : WithBot K) ∧ a + xi ≤ b + xj

/-- Exact equivalence between `SatisfiesTropical` and the finite max-plus `Finset.sup` inequality
`sup_i (A r i + x i) ≤ sup_j (B r j + x j)` over a finite index set `n`. -/
theorem satisfiesTropical_iff_sup_le_sup {K m n : Type*} [Fintype n]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (T : TropicalSystem K m n) (x : n → WithBot K) :
    SatisfiesTropical T x ↔
      ∀ r : m, (Finset.univ.sup fun i : n => T.A r i + x i) ≤
        (Finset.univ.sup fun j : n => T.B r j + x j) := by
  constructor
  · intro hx r
    refine Finset.sup_le ?_
    intro i _
    cases hA : T.A r i with
    | bot => simp
    | coe a =>
      cases hxi : x i with
      | bot => simp
      | coe xi =>
        obtain ⟨j, b, xj, hBj, hxj, hle⟩ := hx r i a xi hA hxi
        have hstep : ((a : WithBot K) + (xi : WithBot K)) ≤ T.B r j + x j := by
          rw [hBj, hxj]
          exact_mod_cast hle
        exact hstep.trans (Finset.le_sup (f := fun j => T.B r j + x j) (Finset.mem_univ j))
  · intro hsup r i a xi hA hxi
    have hle_sup : ((a + xi : K) : WithBot K) ≤ Finset.univ.sup (fun j : n => T.B r j + x j) := by
      have h1 : T.A r i + x i ≤ Finset.univ.sup (fun i' : n => T.A r i' + x i') :=
        Finset.le_sup (f := fun i' => T.A r i' + x i') (Finset.mem_univ i)
      have h2 := h1.trans (hsup r)
      rwa [hA, hxi] at h2
    by_cases hne : (Finset.univ : Finset n).Nonempty
    · obtain ⟨j, _, hjmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : n => T.B r j + x j)
      rw [hjmax] at hle_sup
      cases hBj : T.B r j with
      | bot =>
        rw [hBj] at hle_sup
        exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (a + xi)) (by simp at hle_sup))
      | coe b =>
        cases hxj : x j with
        | bot =>
          rw [hBj, hxj] at hle_sup
          exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (a + xi)) (by simp at hle_sup))
        | coe xj =>
          rw [hBj, hxj] at hle_sup
          refine ⟨j, b, xj, hBj, hxj, ?_⟩
          exact_mod_cast hle_sup
    · exact False.elim (hne ⟨i, Finset.mem_univ i⟩)

/-- Primal feasibility certificate for `T` supported on `S : Finset n`. -/
structure TropicalPrimalCert {K m n : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (T : TropicalSystem K m n) (S : Finset n) where
  /-- Primal tropical solution `x`. -/
  x : n → WithBot K
  /-- Exact finite support characterization `i ∈ S ↔ x i ≠ ⊥`. -/
  hfin : ∀ i : n, i ∈ S ↔ x i ≠ ⊥
  /-- Row-by-row tropical feasibility of `x`. -/
  hsat : SatisfiesTropical T x

/-- Min-player dual certificate `(tau, p, eps)` certifying that `x i = ⊥` for all `i ∈ U`
in EVERY solution `x` of `A ⊙ x ≤ B ⊙ x` (`Neon 174` Theorem 1.1 / Corollary 12). -/
structure TropicalDualCert {K m n : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (T : TropicalSystem K m n) (U : Finset n) where
  /-- Min positional strategy selecting a row `tau i` for each `i ∈ U`. -/
  tau : {i : n // i ∈ U} → m
  /-- Dual vertex potential `p` on `U`. -/
  p : {i : n // i ∈ U} → K
  /-- Strict positive margin `eps > 0`. -/
  eps : K
  /-- Positivity of `eps`. -/
  heps : 0 < eps
  /-- Selected row `tau i` has a finite LHS entry at `i`. -/
  ha : ∀ i : {i : n // i ∈ U}, T.A (tau i) i.1 ≠ ⊥
  /-- Closure of `U` under Max responses in row `tau i`. -/
  hclosed : ∀ (i : {i : n // i ∈ U}) (j : n), T.B (tau i) j ≠ ⊥ → j ∈ U
  /-- Strict potential-margin inequality `b - a + p j - p i ≤ -eps` on every Max response. -/
  hmargin : ∀ (i : {i : n // i ∈ U}) (j : n) (hj : T.B (tau i) j ≠ ⊥) (a b : K),
    T.A (tau i) i.1 = (a : WithBot K) → T.B (tau i) j = (b : WithBot K) →
    b - a + p ⟨j, hclosed i j hj⟩ - p i ≤ -eps

/-- **Soundness of the Min-Player Tropical Dual Certificate (`Neon 174` Theorem 1.1):**
If `cert : TropicalDualCert T U`, then EVERY solution `x` of `A ⊙ x ≤ B ⊙ x` satisfies
`x i = ⊥` for all `i ∈ U`. -/
theorem tropical_dual_sound {K m n : Type*} [DecidableEq n]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {T : TropicalSystem K m n} {U : Finset n} (cert : TropicalDualCert T U)
    {x : n → WithBot K} (hx : SatisfiesTropical T x) :
    ∀ i ∈ U, x i = ⊥ := by
  by_contra hnot
  push Not at hnot
  let SU : Finset {i : n // i ∈ U} := Finset.univ.filter fun u => x u.1 ≠ ⊥
  have hSU_ne : SU.Nonempty := by
    obtain ⟨i, hiU, hxi⟩ := hnot
    exact ⟨⟨i, hiU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
  let val : {i : n // i ∈ U} → K := fun u => (x u.1).unbotD 0 - cert.p u
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := Finset.exists_max_image SU val hSU_ne
  have huStar_ne : x uStar.1 ≠ ⊥ := (Finset.mem_filter.mp huStar_mem).2
  obtain ⟨xi, hxi⟩ := WithBot.ne_bot_iff_exists.mp huStar_ne
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (cert.ha uStar)
  obtain ⟨j, b, xj, hBj, hxj, hle⟩ := hx (cert.tau uStar) uStar.1 a xi ha.symm hxi.symm
  have hBj_ne : T.B (cert.tau uStar) j ≠ ⊥ := by rw [hBj]; exact WithBot.coe_ne_bot
  have hjU : j ∈ U := cert.hclosed uStar j hBj_ne
  let v : {i : n // i ∈ U} := ⟨j, hjU⟩
  have hv_mem : v ∈ SU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxj]; exact WithBot.coe_ne_bot⟩
  have hmarg := cert.hmargin uStar j hBj_ne a b ha.symm hBj
  have hmax_v : val v ≤ val uStar := huStar_max v hv_mem
  have hval_u : val uStar = xi - cert.p uStar := by simp [val, ← hxi]
  have hval_v : val v = xj - cert.p v := by simp [val, v, hxj]
  rw [hval_u, hval_v] at hmax_v
  have hstep1 : xi - xj ≤ b - a := by
    have h1 : a + xi - (a + xj) ≤ b + xj - (a + xj) := sub_le_sub_right hle (a + xj)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  have hstep2 : xi - cert.p uStar ≤ xj - cert.p v - cert.eps := by
    have h1 : (xi - xj) + (b - a + cert.p v - cert.p uStar) ≤ (b - a) + -cert.eps :=
      add_le_add hstep1 hmarg
    have h2 : (xi - xj) + (b - a + cert.p v - cert.p uStar) =
        (b - a) + ((xi - cert.p uStar) - (xj - cert.p v)) := by abel
    rw [h2] at h1
    have h3 : (xi - cert.p uStar) - (xj - cert.p v) ≤ -cert.eps := le_of_add_le_add_left h1
    have h5 := add_le_add_right h3 (xj - cert.p v)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h5
  have hlt : xi - cert.p uStar < xj - cert.p v := by
    have hsub : xj - cert.p v - cert.eps < xj - cert.p v := sub_lt_self _ cert.heps
    exact lt_of_le_of_lt hstep2 hsub
  exact not_le_of_gt hlt hmax_v

/-- **Global Infeasibility Certificate (`S_max = ∅`):**
A dual certificate on `Finset.univ` certifies that `T` admits NO nontrivial finite solution. -/
theorem tropical_dual_empty_support {K m n : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {T : TropicalSystem K m n} (cert : TropicalDualCert T Finset.univ)
    {x : n → WithBot K} (hx : SatisfiesTropical T x) :
    ∀ i : n, x i = ⊥ :=
  fun i => tropical_dual_sound cert hx i (Finset.mem_univ i)

/-- **Karp Cycle-Mean Completeness Bridge for Real Tropical Dual Certificates (`Neon 174` Thm 1.1):**
Given a closed set `U : Finset n` and a Min strategy `tau : U → m` with `T.A (tau i) i ≠ ⊥` such that
every self-loop `(i, i)` satisfies `b - a ≤ -eps` and every simple directed cycle in the compressed
graph on `U` with weights `w(i, j) = a_i - b_{i,j}` has `cycleMean w c ≥ eps > 0`,
`CyclePacking.strong_potential_cycle_duality` constructs an explicit `TropicalDualCert T U`. -/
theorem tropical_dual_of_cycleMean_ge {m n : Type*} [DecidableEq n]
    (T : TropicalSystem ℝ m n) (U : Finset n)
    (tau : {i : n // i ∈ U} → m) (eps : ℝ) (heps : 0 < eps)
    (ha : ∀ i : {i : n // i ∈ U}, T.A (tau i) i.1 ≠ ⊥)
    (hclosed : ∀ (i : {i : n // i ∈ U}) (j : n), T.B (tau i) j ≠ ⊥ → j ∈ U)
    (hself : ∀ (i : {i : n // i ∈ U}) (a b : ℝ),
      T.A (tau i) i.1 = (a : WithBot ℝ) → T.B (tau i) i.1 = (b : WithBot ℝ) → b - a ≤ -eps)
    (hcyc :
      let D : Digraph {i : n // i ∈ U} :=
        { adj := fun u v => u ≠ v ∧ T.B (tau u) v.1 ≠ ⊥
          loopless := fun _ h => h.1 rfl }
      let w : {i : n // i ∈ U} → {i : n // i ∈ U} → ℝ :=
        fun u v => (T.A (tau u) u.1).unbotD 0 - (T.B (tau u) v.1).unbotD 0
      ∀ c : List {i : n // i ∈ U}, IsDirectedCycle D c → eps ≤ cycleMean w c) :
    Nonempty (TropicalDualCert T U) := by
  let D : Digraph {i : n // i ∈ U} :=
    { adj := fun u v => u ≠ v ∧ T.B (tau u) v.1 ≠ ⊥
      loopless := fun _ h => h.1 rfl }
  let w : {i : n // i ∈ U} → {i : n // i ∈ U} → ℝ :=
    fun u v => (T.A (tau u) u.1).unbotD 0 - (T.B (tau u) v.1).unbotD 0
  obtain ⟨π, hπ⟩ := (strong_potential_cycle_duality D w eps).mpr hcyc
  refine ⟨⟨tau, π, eps, heps, ha, hclosed, ?_⟩⟩
  intro i j hj a b hA hB
  let v : {i : n // i ∈ U} := ⟨j, hclosed i j hj⟩
  by_cases hiv : i = v
  · have hij : j = i.1 := by
      have := congrArg Subtype.val hiv
      exact this.symm
    subst hij
    have hveq : (⟨i.1, hclosed i i.1 hj⟩ : {x : n // x ∈ U}) = i := Subtype.ext rfl
    rw [hveq]
    have hs := hself i a b hA hB
    linarith
  · have hadj : D.adj i v := ⟨hiv, hj⟩
    have hstep := hπ i v hadj
    have hw : w i v = a - b := by simp [w, v, hA, hB]
    rw [hw] at hstep
    linarith

end TwoSidedTropical

/-! ## Section 2: General `r`-Path Tropical Swap Hierarchy `T^(r)(H)` & Exact Completeness at `r = g - 1` -/

section SwapHierarchy

/-- Abstract `r`-path swap system on a finite cycle set `C` and finite `r`-path set `P`
(`Neon 179` §2.1): each cycle `c : C` carries a finite set `pathsOf c : Finset P`, swaps form
a digraph `swap : C → C → Prop`, and every swap evicts at most `evictBound` `r`-paths. -/
structure SwapSystem (C P : Type*) [DecidableEq P] where
  /-- The set `P_r(c)` of `r`-paths appearing on cycle `c`. -/
  pathsOf : C → Finset P
  /-- The swap digraph `G_swap(H)` on cycles. -/
  swap : C → C → Prop
  /-- Uniform upper bound `B_r - 1 = min(g, r + 2)` on evicted `r`-paths per swap. -/
  evictBound : ℕ
  /-- Every swap evicts at most `evictBound` `r`-paths. -/
  hevict : ∀ c c' : C, swap c c' → (pathsOf c \ pathsOf c').card ≤ evictBound

/-- Two-sided integer tropical swap system `T^(r)(H)` associated to `S`:
for each swap `c → c'`, `max_{e ∈ E_r} (x_e + 1) ≤ max_{a ∈ A_r} x_a`. -/
def swapTropicalSystem {C P : Type*} [DecidableEq P] (S : SwapSystem C P) :
    TropicalSystem ℤ {e : C × C // S.swap e.1 e.2} P where
  A e p := if p ∈ S.pathsOf e.1.1 \ S.pathsOf e.1.2 then (1 : ℤ) else ⊥
  B e p := if p ∈ S.pathsOf e.1.2 \ S.pathsOf e.1.1 then (0 : ℤ) else ⊥

/-- Shifted base-`(evictBound + 1)` exponential weight of an `r`-path `p` given an integer
solution `x : P → WithBot ℤ` and a lower floor `m0 : ℤ` on its finite entries. -/
def swapPathWeight (B : ℕ) (m0 : ℤ) (x : P → WithBot ℤ) (p : P) : ℕ :=
  match x p with
  | ⊥ => 0
  | (k : ℤ) => B ^ (k - m0).toNat

/-- Total `r`-path potential `Φ_r(c) = ∑_{p ∈ pathsOf c} W(p)` of a cycle `c`. -/
def swapCycleWeight {C P : Type*} [DecidableEq P] (S : SwapSystem C P)
    (m0 : ℤ) (x : P → WithBot ℤ) (c : C) : ℕ :=
  ∑ p ∈ S.pathsOf c, swapPathWeight (S.evictBound + 1) m0 x p

/-- **Universal Base-`B_r` Tropical Swap Localization (`Neon 179` Theorem 2.1(1)):**
Let `x : P → WithBot ℤ` be ANY solution of `swapTropicalSystem S` with finite support
`Supp = {p | x p ≠ ⊥}` bounded below by `m0 : ℤ`. For ANY cycle `cStar` maximizing
`swapCycleWeight S m0 x`, EVERY outgoing swap `S.swap cStar c'` satisfies BOTH
`Disjoint (S.pathsOf cStar \ S.pathsOf c') Supp` AND `Disjoint (S.pathsOf c' \ S.pathsOf cStar) Supp`. -/
theorem swap_base_localization {C P : Type*} [Fintype P] [DecidableEq P]
    (S : SwapSystem C P) {x : P → WithBot ℤ}
    (hx : SatisfiesTropical (swapTropicalSystem S) x)
    {m0 : ℤ} (hm0 : ∀ (p : P) (k : ℤ), x p = (k : WithBot ℤ) → m0 ≤ k)
    {cStar : C} (hmax : ∀ c : C, swapCycleWeight S m0 x c ≤ swapCycleWeight S m0 x cStar)
    {c' : C} (hsw : S.swap cStar c') :
    (∀ p ∈ S.pathsOf cStar \ S.pathsOf c', x p = ⊥) ∧
    (∀ p ∈ S.pathsOf c' \ S.pathsOf cStar, x p = ⊥) := by
  let B := S.evictBound + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  let E := S.pathsOf cStar \ S.pathsOf c'
  let A := S.pathsOf c' \ S.pathsOf cStar
  -- First prove `∀ p ∈ A, x p = ⊥`.
  have hA_bot : ∀ p ∈ A, x p = ⊥ := by
    by_contra hnot
    push Not at hnot
    let Af : Finset P := A.filter fun p => x p ≠ ⊥
    have hAf_ne : Af.Nonempty := by
      obtain ⟨p, hpA, hxp⟩ := hnot
      exact ⟨p, Finset.mem_filter.mpr ⟨hpA, hxp⟩⟩
    obtain ⟨aMax, haMax_mem, haMax_ge⟩ :=
      Finset.exists_max_image Af (fun p => (x p).unbotD m0) hAf_ne
    have haMax_A : aMax ∈ A := (Finset.mem_filter.mp haMax_mem).1
    have haMax_ne : x aMax ≠ ⊥ := (Finset.mem_filter.mp haMax_mem).2
    obtain ⟨M, hM⟩ := WithBot.ne_bot_iff_exists.mp haMax_ne
    have hM_ge : m0 ≤ M := hm0 aMax M hM.symm
    -- Every `e ∈ E` satisfies `W(e) * B ≤ B ^ (M - m0).toNat` (and in fact strictly smaller sum).
    have hE_each : ∀ e ∈ E,
        swapPathWeight B m0 x e * B ≤ B ^ (M - m0).toNat := by
      intro e heE
      cases hxe : x e with
      | bot => simp [swapPathWeight, hxe]
      | coe ke =>
        have hAe : (swapTropicalSystem S).A ⟨(cStar, c'), hsw⟩ e = (1 : ℤ) := by
          change (if e ∈ E then (1 : WithBot ℤ) else ⊥) = (1 : WithBot ℤ)
          rw [ite_eq_left_iff]; intro h; exact (h heE).elim
        obtain ⟨j, b, xj, hBj, hxj, hle⟩ :=
          hx ⟨(cStar, c'), hsw⟩ e 1 ke hAe hxe
        have hjA : j ∈ A := by
          by_contra hjnot
          change (if j ∈ A then (0 : WithBot ℤ) else ⊥) = (b : WithBot ℤ) at hBj
          rw [ite_eq_right_iff.mpr (fun h => (hjnot h).elim)] at hBj
          exact WithBot.bot_ne_coe hBj
        have hb0 : b = 0 := by
          change (if j ∈ A then (0 : WithBot ℤ) else ⊥) = (b : WithBot ℤ) at hBj
          rw [ite_eq_left_iff.mpr (fun h => (h hjA).elim)] at hBj
          exact (WithBot.coe_injective hBj).symm
        have hjAf : j ∈ Af := Finset.mem_filter.mpr ⟨hjA, by rw [hxj]; exact WithBot.coe_ne_bot⟩
        have hxj_le_M : xj ≤ M := by
          have h1 := haMax_ge j hjAf
          simpa [hxj, ← hM] using h1
        have hke_lt_M : ke + 1 ≤ M := by omega
        have hke_ge : m0 ≤ ke := hm0 e ke hxe
        have hnat : (ke - m0).toNat + 1 ≤ (M - m0).toNat := by omega
        simp only [swapPathWeight, hxe]
        calc B ^ (ke - m0).toNat * B = B ^ ((ke - m0).toNat + 1) := by rw [pow_succ]
          _ ≤ B ^ (M - m0).toNat := Nat.pow_le_pow_right hB_pos hnat
    have hsumE_mul : (∑ e ∈ E, swapPathWeight B m0 x e) * B ≤
        E.card * B ^ (M - m0).toNat := by
      rw [Finset.sum_mul]
      calc ∑ e ∈ E, swapPathWeight B m0 x e * B
          ≤ ∑ _e ∈ E, B ^ (M - m0).toNat := Finset.sum_le_sum hE_each
        _ = E.card * B ^ (M - m0).toNat := by simp
    have hEcard : E.card ≤ S.evictBound := S.hevict cStar c' hsw
    have hpow_pos : 0 < B ^ (M - m0).toNat := Nat.pow_pos hB_pos
    have hsumE_lt : ∑ e ∈ E, swapPathWeight B m0 x e < B ^ (M - m0).toNat := by
      have hlt : E.card * B ^ (M - m0).toNat < B * B ^ (M - m0).toNat :=
        Nat.mul_lt_mul_of_pos_right (by omega : E.card < B) hpow_pos
      have h1 : (∑ e ∈ E, swapPathWeight B m0 x e) * B < B ^ (M - m0).toNat * B := by
        calc (∑ e ∈ E, swapPathWeight B m0 x e) * B
            ≤ E.card * B ^ (M - m0).toNat := hsumE_mul
          _ < B * B ^ (M - m0).toNat := hlt
          _ = B ^ (M - m0).toNat * B := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right h1
    have hsumA_ge : B ^ (M - m0).toNat ≤ ∑ a ∈ A, swapPathWeight B m0 x a := by
      calc B ^ (M - m0).toNat = swapPathWeight B m0 x aMax := by simp [swapPathWeight, ← hM]
        _ ≤ ∑ a ∈ A, swapPathWeight B m0 x a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) haMax_A
    -- Compare `swapCycleWeight cStar` vs `swapCycleWeight c'` via intersection `I`.
    let I := S.pathsOf cStar ∩ S.pathsOf c'
    have hsplit1 : S.pathsOf cStar = I ∪ E := by
      ext p; simp only [I, E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj1 : Disjoint I E := by
      rw [Finset.disjoint_left]; intro p hpI hpE
      exact (Finset.mem_sdiff.mp hpE).2 (Finset.mem_inter.mp hpI).2
    have hsplit2 : S.pathsOf c' = I ∪ A := by
      ext p; simp only [I, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj2 : Disjoint I A := by
      rw [Finset.disjoint_left]; intro p hpI hpA
      exact (Finset.mem_sdiff.mp hpA).2 (Finset.mem_inter.mp hpI).1
    have hW1 : swapCycleWeight S m0 x cStar =
        (∑ p ∈ I, swapPathWeight B m0 x p) + ∑ e ∈ E, swapPathWeight B m0 x e := by
      unfold swapCycleWeight
      rw [hsplit1, Finset.sum_union hdisj1]
    have hW2 : swapCycleWeight S m0 x c' =
        (∑ p ∈ I, swapPathWeight B m0 x p) + ∑ a ∈ A, swapPathWeight B m0 x a := by
      unfold swapCycleWeight
      rw [hsplit2, Finset.sum_union hdisj2]
    have hle_max := hmax c'
    omega
  -- Now deduce `∀ e ∈ E, x e = ⊥` from `SatisfiesTropical`.
  refine ⟨?_, hA_bot⟩
  intro e heE
  by_contra hxe_ne
  obtain ⟨ke, hke⟩ := WithBot.ne_bot_iff_exists.mp hxe_ne
  have hAe : (swapTropicalSystem S).A ⟨(cStar, c'), hsw⟩ e = (1 : ℤ) := by
    change (if e ∈ E then (1 : WithBot ℤ) else ⊥) = (1 : WithBot ℤ)
    rw [ite_eq_left_iff]; intro h; exact (h heE).elim
  obtain ⟨j, b, xj, hBj, hxj, _⟩ := hx ⟨(cStar, c'), hsw⟩ e 1 ke hAe hke.symm
  have hjA : j ∈ A := by
    by_contra hjnot
    change (if j ∈ A then (0 : WithBot ℤ) else ⊥) = (b : WithBot ℤ) at hBj
    rw [ite_eq_right_iff.mpr (fun h => (hjnot h).elim)] at hBj
    exact WithBot.bot_ne_coe hBj
  have hbot := hA_bot j hjA
  rw [hxj] at hbot
  exact WithBot.coe_ne_bot hbot

/-- **Exact Completeness at Top Level `r = g - 1` (`Neon 179` Theorem 2.1(2)):**
When `S` is a top-level swap system (every cycle has nonempty path set, distinct cycles have
disjoint path sets, and `S.swap` is loopless), `swapTropicalSystem S` admits a solution that is
finite on at least one cycle path **if and only if** `S.swap` has a sink cycle `cStar`
(`∀ c', ¬ S.swap cStar c'`). -/
theorem swap_top_level_completeness_iff {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : SwapSystem C P)
    (hne : ∀ c : C, (S.pathsOf c).Nonempty)
    (hdisj : ∀ c₁ c₂ : C, c₁ ≠ c₂ → Disjoint (S.pathsOf c₁) (S.pathsOf c₂))
    (hloop : ∀ c : C, ¬ S.swap c c) :
    (∃ x : P → WithBot ℤ, SatisfiesTropical (swapTropicalSystem S) x ∧
      ∃ c₀ : C, ∃ p ∈ S.pathsOf c₀, x p ≠ ⊥) ↔
    (∃ cStar : C, ∀ c' : C, ¬ S.swap cStar c') := by
  constructor
  · rintro ⟨x, hx, c₀, p₀, hp₀c₀, hp₀_ne⟩
    have hCne : (Finset.univ : Finset C).Nonempty := ⟨c₀, Finset.mem_univ c₀⟩
    let Pf : Finset P := Finset.univ.filter fun p => x p ≠ ⊥
    have hPf_ne : Pf.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_ne⟩⟩
    obtain ⟨pMin, hpMin_mem, hpMin_le⟩ :=
      Finset.exists_min_image Pf (fun p => (x p).unbotD 0) hPf_ne
    let m0 : ℤ := (x pMin).unbotD 0
    have hm0 : ∀ (p : P) (k : ℤ), x p = (k : WithBot ℤ) → m0 ≤ k := by
      intro p k hpk
      have hpPf : p ∈ Pf := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rw [hpk]; exact WithBot.coe_ne_bot⟩
      have hle := hpMin_le p hpPf
      simpa [m0, hpk] using hle
    obtain ⟨cStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset C)
      (swapCycleWeight S m0 x) hCne
    refine ⟨cStar, fun c' hsw => ?_⟩
    have hne_cc' : cStar ≠ c' := fun heq => hloop cStar (heq ▸ hsw)
    have hE_eq : S.pathsOf cStar \ S.pathsOf c' = S.pathsOf cStar :=
      Finset.sdiff_eq_self_of_disjoint (hdisj cStar c' hne_cc')
    have hbot := (swap_base_localization S hx hm0 (fun c => hmax c (Finset.mem_univ c)) hsw).1
    rw [hE_eq] at hbot
    have hWStar_zero : swapCycleWeight S m0 x cStar = 0 := by
      unfold swapCycleWeight
      refine Finset.sum_eq_zero fun p hp => ?_
      simp [swapPathWeight, hbot p hp]
    have hWc₀_pos : 0 < swapCycleWeight S m0 x c₀ := by
      obtain ⟨k₀, hk₀⟩ := WithBot.ne_bot_iff_exists.mp hp₀_ne
      have h1 : 0 < swapPathWeight (S.evictBound + 1) m0 x p₀ := by
        simp only [swapPathWeight, ← hk₀]
        exact Nat.pow_pos (Nat.succ_pos _)
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp₀c₀)
    have hle0 := hmax c₀ (Finset.mem_univ c₀)
    omega
  · rintro ⟨cStar, hsink⟩
    let x : P → WithBot ℤ := fun p => if p ∈ S.pathsOf cStar then (0 : ℤ) else ⊥
    refine ⟨x, ?_, cStar, ?_⟩
    · intro ⟨⟨c, c'⟩, hsw⟩ p a xp hA hxp
      have hp_cStar : p ∈ S.pathsOf cStar := by
        by_contra hnot
        simp [x, hnot] at hxp
      have hp_c : p ∈ S.pathsOf c := by
        by_contra hnot
        have hnotS : p ∉ S.pathsOf c \ S.pathsOf c' := fun h => hnot (Finset.mem_sdiff.mp h).1
        change (if p ∈ S.pathsOf c \ S.pathsOf c' then (1 : WithBot ℤ) else ⊥) = (a : WithBot ℤ) at hA
        rw [ite_eq_right_iff.mpr (fun h => (hnotS h).elim)] at hA
        exact WithBot.bot_ne_coe hA
      have hceq : c = cStar := by
        by_contra hne_c
        exact Finset.disjoint_left.mp (hdisj c cStar hne_c) hp_c hp_cStar
      exact False.elim (hsink c' (hceq ▸ hsw))
    · obtain ⟨p₀, hp₀⟩ := hne cStar
      exact ⟨p₀, hp₀, by simp [x, hp₀]⟩

end SwapHierarchy

/-! ## Section 3: Zero-Radical Rotated-SOC Perspective KKT & Adaptive Kemeny–Snell Bregman SOS -/

section PerspectiveAndBregmanSOS

/-- Positive semidefiniteness of a real square matrix: `∀ v, 0 ≤ vᵀ G v`. -/
def IsPSDMatrix {n : Type*} [Fintype n] (G : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v)

/-- **Zero-Radical Convex QP KKT Lower-Bound Certificate (`Neon 174` Theorem 3.1):**
For any symmetric PSD matrix `G`, linear cost `c`, polyhedron `{z : E z ≤ b}`, and stationary
primal–dual pair `(zStar, mu)` with `mu ≥ 0` and `G zStar + c + Eᵀ mu = 0`, every feasible `z`
satisfies `-(1/2) zStarᵀ G zStar - muᵀ b ≤ (1/2) zᵀ G z + cᵀ z`. -/
theorem convexQP_kkt_lower_bound {n m : Type*} [Fintype n] [Fintype m]
    {G : Matrix n n ℝ} (hGsym : Gᵀ = G) (hGpsd : IsPSDMatrix G)
    (c : n → ℝ) (E : Matrix m n ℝ) (b : m → ℝ)
    (zStar : n → ℝ) (mu : m → ℝ)
    (hmu : ∀ i : m, 0 ≤ mu i)
    (hstat : G *ᵥ zStar + c + Eᵀ *ᵥ mu = 0)
    {z : n → ℝ} (hz : ∀ i : m, (E *ᵥ z) i ≤ b i) :
    -(1 / 2 : ℝ) * (zStar ⬝ᵥ (G *ᵥ zStar)) - mu ⬝ᵥ b ≤
      (1 / 2 : ℝ) * (z ⬝ᵥ (G *ᵥ z)) + c ⬝ᵥ z := by
  have hc_eq : c = -(G *ᵥ zStar) - Eᵀ *ᵥ mu := by
    ext j
    have h0 := congr_fun hstat j
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    simp only [Pi.sub_apply, Pi.neg_apply]
    linarith
  have hsym_dot : z ⬝ᵥ (G *ᵥ zStar) = zStar ⬝ᵥ (G *ᵥ z) := by
    calc z ⬝ᵥ (G *ᵥ zStar) = (Gᵀ *ᵥ z) ⬝ᵥ zStar := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (G *ᵥ z) ⬝ᵥ zStar := by rw [hGsym]
      _ = zStar ⬝ᵥ (G *ᵥ z) := dotProduct_comm _ _
  have hquad : (z - zStar) ⬝ᵥ (G *ᵥ (z - zStar)) =
      z ⬝ᵥ (G *ᵥ z) - 2 * (z ⬝ᵥ (G *ᵥ zStar)) + zStar ⬝ᵥ (G *ᵥ zStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_dot]
    ring
  have hE_dot : (Eᵀ *ᵥ mu) ⬝ᵥ z = mu ⬝ᵥ (E *ᵥ z) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  have hslack_nn : 0 ≤ mu ⬝ᵥ (b - E *ᵥ z) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hmu i) (sub_nonneg.mpr (hz i))
  have hdiff_nn : 0 ≤ (z - zStar) ⬝ᵥ (G *ᵥ (z - zStar)) := hGpsd (z - zStar)
  have hc_dot : c ⬝ᵥ z = -(z ⬝ᵥ (G *ᵥ zStar)) - mu ⬝ᵥ (E *ᵥ z) := by
    rw [hc_eq, sub_dotProduct, neg_dotProduct, hE_dot, dotProduct_comm (G *ᵥ zStar) z]
  have hmu_sub : mu ⬝ᵥ (b - E *ᵥ z) = mu ⬝ᵥ b - mu ⬝ᵥ (E *ᵥ z) := by
    rw [dotProduct_sub]
  linarith

/-- **Zero-Radical Rotated-SOC Perspective Equivalence (`Neon 174` §3.1):**
For `lam ≥ 0` and `eps > 0`, dividing by `(lam + eps)²` converts the rotated-SOC inequality
`vᵀ A v ≤ (lam + eps)(gvᵀ v + glam * lam + eps)` into the linear-perspective quadratic inequality
with `s = (lam + eps)⁻¹`. -/
theorem rotatedSOC_perspective_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (gv : n → ℝ) (glam eps : ℝ) (heps : 0 < eps)
    (v : n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    v ⬝ᵥ (A *ᵥ v) ≤ (lam + eps) * (gv ⬝ᵥ v + glam * lam + eps) ↔
    let s := (lam + eps)⁻¹
    (s • v) ⬝ᵥ (A *ᵥ (s • v)) ≤ gv ⬝ᵥ (s • v) + glam * (s * lam) + eps * s := by
  dsimp only
  set s := (lam + eps)⁻¹
  have hpos : 0 < lam + eps := by linarith
  have hs_pos : 0 < s := inv_pos.mpr hpos
  have hs_sq_pos : 0 < s * s := mul_pos hs_pos hs_pos
  have hlhs : (s • v) ⬝ᵥ (A *ᵥ (s • v)) = (s * s) * (v ⬝ᵥ (A *ᵥ v)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hrhs : gv ⬝ᵥ (s • v) + glam * (s * lam) + eps * s =
      (s * s) * ((lam + eps) * (gv ⬝ᵥ v + glam * lam + eps)) := by
    rw [dotProduct_smul, smul_eq_mul]
    have hinv : s * (lam + eps) = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    calc s * (gv ⬝ᵥ v) + glam * (s * lam) + eps * s
        = s * (gv ⬝ᵥ v + glam * lam + eps) := by ring
      _ = s * (s * (lam + eps)) * (gv ⬝ᵥ v + glam * lam + eps) := by rw [hinv, mul_one]
      _ = (s * s) * ((lam + eps) * (gv ⬝ᵥ v + glam * lam + eps)) := by ring
  rw [hlhs, hrhs]
  exact (mul_le_mul_iff_right₀ hs_sq_pos).symm

/-- Symmetric part `M_sym = (1/2)(M + Mᵀ)` of a real matrix `M`. -/
noncomputable def Msym {V : Type*} (M : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Raw quadratic matrix `Q_sym(M) = J - M_sym` (`1 - mᵀ M m = mᵀ Q_sym m`). -/
noncomputable def Qsym {V : Type*} (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of (fun _ _ => (1 : ℝ)) - Msym M

/-- Bregman diagonal primitive `S_Dx(M, x) = D_x⁻¹ - M_sym`. -/
noncomputable def SDx {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i => (x i)⁻¹) - Msym M

/-- Static Bregman matrix `Q_Breg(1) = Q_sym + S_Dx = J + D_x⁻¹ - 2 M_sym` (`Neon 175`/`178`). -/
noncomputable def QBreg {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of (fun _ _ => (1 : ℝ)) + Matrix.diagonal (fun i => (x i)⁻¹) - (2 : ℝ) • Msym M

/-- Stationarity-zero Poisson-potential primitive
`S_pot(L, φ) = (1/2)((I - L) φ 1ᵀ + 1 φᵀ (I - Lᵀ))`. -/
noncomputable def Spot {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (phi : V → ℝ) : Matrix V V ℝ :=
  let r := ((1 : Matrix V V ℝ) - L) *ᵥ phi
  (1 / 2 : ℝ) • Matrix.of (fun i j => r i + r j)

/-- Adaptive Kemeny–Snell resolvent background
`B_KS(L, Z, W) = (I - L) (Z W Zᵀ) (I - Lᵀ)`. -/
noncomputable def BKS {V : Type*} [Fintype V] [DecidableEq V]
    (L Z W : Matrix V V ℝ) : Matrix V V ℝ :=
  ((1 : Matrix V V ℝ) - L) * (Z * W * Zᵀ) * ((1 : Matrix V V ℝ) - L)ᵀ

/-- Parameter-free (`λ = 1`) Adaptive Kemeny–Snell Bregman matrix (`Neon 178` Theorem 2.2):
`Q_KS^* = Q_Breg(1) + 2 S_pot(φ_KS) + B_KS(W)` where `φ_KS = Z ((1 - C) 1 - Q_Breg(1) m)` and
`W = diag((Mᵀ x)_i / x_i)`. -/
noncomputable def QKS {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x m : V → ℝ) (Z : Matrix V V ℝ) : Matrix V V ℝ :=
  let L : Matrix V V ℝ := M * Matrix.diagonal x
  let C : ℝ := m ⬝ᵥ (M *ᵥ m)
  let phiKS : V → ℝ := Z *ᵥ (fun i => (1 - C) - (QBreg M x *ᵥ m) i)
  let W : Matrix V V ℝ := Matrix.diagonal fun i => (Mᵀ *ᵥ x) i / x i
  QBreg M x + (2 : ℝ) • Spot L phiKS + BKS L Z W

/-- Helper: quadratic form of `Msym M` equals quadratic form of `M`. -/
lemma dotProduct_Msym_mulVec {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : V → ℝ) :
    v ⬝ᵥ (Msym M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  have hT : v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  unfold Msym
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT, smul_eq_mul]
  ring

/-- Helper: for `L = M * diag(x)` and `Lᵀ *ᵥ m = m` (`x > 0`), `mᵀ D_x⁻¹ m = mᵀ M m`. -/
lemma stationary_diagInv_eq_quad {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x m : V → ℝ}
    (hx : ∀ i : V, 0 < x i)
    (hstat : (M * Matrix.diagonal x)ᵀ *ᵥ m = m) :
    m ⬝ᵥ (Matrix.diagonal (fun i => (x i)⁻¹) *ᵥ m) = m ⬝ᵥ (M *ᵥ m) := by
  have hrow : ∀ i : V, x i * (Mᵀ *ᵥ m) i = m i := by
    intro i
    have h1 := congr_fun hstat i
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_diagonal] using h1
  have h1 : m ⬝ᵥ (M *ᵥ m) = ∑ i : V, m i * (Mᵀ *ᵥ m) i := by
    calc m ⬝ᵥ (M *ᵥ m) = (Mᵀ *ᵥ m) ⬝ᵥ m := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = m ⬝ᵥ (Mᵀ *ᵥ m) := dotProduct_comm _ _
      _ = ∑ i : V, m i * (Mᵀ *ᵥ m) i := rfl
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : x i ≠ 0 := ne_of_gt (hx i)
  have hm_eq := hrow i
  have hmul : m i ^ 2 = m i * (x i * (Mᵀ *ᵥ m) i) := by rw [hm_eq]; ring
  field_simp [hne]
  linarith [hmul]

/-- **Static Bregman PSD Certificate (`Neon 175` / `178`):**
Whenever `L = M * diag(x)` has stationary law `m` (`∑ m = 1`, `Lᵀ m = m`, `x > 0`),
`mᵀ Q_Breg(1) m = 1 - mᵀ M m`. Hence `IsPSDMatrix (QBreg M x) → mᵀ M m ≤ 1`. -/
theorem bregman_psd_implies_quad_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x m : V → ℝ}
    (hx : ∀ i : V, 0 < x i)
    (hm_sum : ∑ i : V, m i = 1)
    (hstat : (M * Matrix.diagonal x)ᵀ *ᵥ m = m)
    (hpsd : IsPSDMatrix (QBreg M x)) :
    m ⬝ᵥ (M *ᵥ m) ≤ 1 := by
  have hJ : m ⬝ᵥ (Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ m) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
    calc ∑ i : V, m i * ∑ j : V, m j = (∑ i : V, m i) * ∑ j : V, m j := by
          rw [Finset.sum_mul]
      _ = 1 := by rw [hm_sum]; ring
  have hD : m ⬝ᵥ (Matrix.diagonal (fun i => (x i)⁻¹) *ᵥ m) = m ⬝ᵥ (M *ᵥ m) :=
    stationary_diagInv_eq_quad hx hstat
  have hM : m ⬝ᵥ (Msym M *ᵥ m) = m ⬝ᵥ (M *ᵥ m) := dotProduct_Msym_mulVec M m
  have heval : m ⬝ᵥ (QBreg M x *ᵥ m) = 1 - m ⬝ᵥ (M *ᵥ m) := by
    unfold QBreg
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hJ, hD, hM]
    ring
  have hnn := hpsd m
  linarith

/-- **Parameter-Free Adaptive Kemeny–Snell Bregman Sum-of-Squares Identity (`Neon 178` Theorem 2.2(1)):**
For ANY nonnegative matrix `M ≥ 0` with `x > 0`, `M *ᵥ x = 1`, `L = M * diag(x)`, `Lᵀ *ᵥ m = m`,
`∑ m = 1`, and Kemeny–Snell fundamental matrix `Z` satisfying `(I - L) Z = I - 1 mᵀ`, EVERY vector
`v : V → ℝ` with `t := ∑ i, v i` and `u := v - t • m` obeys the EXACT algebraic SOS identity:
`vᵀ Q_KS^* v = (1 - mᵀ M m) * t² + ∑ i, ∑ j, M i j * (√(x j / x i) * u i - √(x i / x j) * u j)²`. -/
theorem kemeny_snell_bregman_sos_identity {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x m : V → ℝ} {Z : Matrix V V ℝ}
    (hx : ∀ i : V, 0 < x i)
    (hMx : ∀ i : V, (M *ᵥ x) i = 1)
    (hm_sum : ∑ i : V, m i = 1)
    (hstat : (M * Matrix.diagonal x)ᵀ *ᵥ m = m)
    (hZ : ((1 : Matrix V V ℝ) - M * Matrix.diagonal x) * Z =
      (1 : Matrix V V ℝ) - Matrix.of (fun _ j => m j))
    (v : V → ℝ) :
    let t : ℝ := ∑ i : V, v i
    let u : V → ℝ := fun i => v i - t * m i
    v ⬝ᵥ (QKS M x m Z *ᵥ v) =
      (1 - m ⬝ᵥ (M *ᵥ m)) * t ^ 2 +
      ∑ i : V, ∑ j : V, M i j *
        (Real.sqrt (x j / x i) * u i - Real.sqrt (x i / x j) * u j) ^ 2 := by
  intro t u
  let L : Matrix V V ℝ := M * Matrix.diagonal x
  let C : ℝ := m ⬝ᵥ (M *ᵥ m)
  let r0 : V → ℝ := fun i => (1 - C) - (QBreg M x *ᵥ m) i
  let phiKS : V → ℝ := Z *ᵥ r0
  let W : Matrix V V ℝ := Matrix.diagonal fun i => (Mᵀ *ᵥ x) i / x i
  -- Step 1: `∑ i, m i * r0 i = 0`.
  have hQBreg_m : m ⬝ᵥ (QBreg M x *ᵥ m) = 1 - C := by
    have hJ : m ⬝ᵥ (Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ m) = 1 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
      rw [← Finset.sum_mul, hm_sum]; ring
    have hD := stationary_diagInv_eq_quad hx hstat
    have hM := dotProduct_Msym_mulVec M m
    unfold QBreg
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hJ, hD, hM]
    ring
  have hm_dot_r0 : m ⬝ᵥ r0 = 0 := by
    have h1 : m ⬝ᵥ r0 = (∑ i : V, m i) * (1 - C) - m ⬝ᵥ (QBreg M x *ᵥ m) := by
      simp only [dotProduct, r0, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, hm_sum, one_mul, hQBreg_m, sub_self]
  -- Step 2: `(I - L) *ᵥ phiKS = r0`.
  have hLphi : ((1 : Matrix V V ℝ) - L) *ᵥ phiKS = r0 := by
    change ((1 : Matrix V V ℝ) - L) *ᵥ (Z *ᵥ r0) = r0
    rw [Matrix.mulVec_mulVec, hZ, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hm_r0' : ∑ j : V, m j * r0 j = 0 := hm_dot_r0
    linarith [hm_r0']
  -- Step 3: `∑ i, u i = 0`.
  have hu_sum : ∑ i : V, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, mul_one, t, sub_self]
  -- Step 4: Evaluate `vᵀ (QBreg + 2 Spot) v` by splitting `v = t • m + u`.
  have hQB_sym : (QBreg M x)ᵀ = QBreg M x := by
    unfold QBreg Msym
    ext i j
    by_cases hij : i = j <;> simp [Matrix.transpose_apply, hij, eq_comm]
    ring
  have hQB_split : v ⬝ᵥ (QBreg M x *ᵥ v) =
      t ^ 2 * (1 - C) + 2 * t * (u ⬝ᵥ (QBreg M x *ᵥ m)) + u ⬝ᵥ (QBreg M x *ᵥ u) := by
    have hv_eq : v = t • m + u := by ext i; simp [u]
    rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hQBreg_m]
    have hcross : m ⬝ᵥ (QBreg M x *ᵥ u) = u ⬝ᵥ (QBreg M x *ᵥ m) := by
      calc m ⬝ᵥ (QBreg M x *ᵥ u) = ((QBreg M x)ᵀ *ᵥ m) ⬝ᵥ u := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (QBreg M x *ᵥ m) ⬝ᵥ u := by rw [hQB_sym]
        _ = u ⬝ᵥ (QBreg M x *ᵥ m) := dotProduct_comm _ _
    rw [hcross]
    ring
  have hSpot_eval : v ⬝ᵥ (((2 : ℝ) • Spot L phiKS) *ᵥ v) =
      -2 * t * (u ⬝ᵥ (QBreg M x *ᵥ m)) := by
    unfold Spot
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • Matrix.of fun i j : V =>
        (((1 : Matrix V V ℝ) - L) *ᵥ phiKS) i + (((1 : Matrix V V ℝ) - L) *ᵥ phiKS) j) =
        Matrix.of fun i j : V => r0 i + r0 j := by
      rw [smul_smul, hLphi]
      norm_num
    rw [h2]
    have hexp : v ⬝ᵥ (Matrix.of (fun i j : V => r0 i + r0 j) *ᵥ v) =
        2 * t * (v ⬝ᵥ r0) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      have hA : ∑ i : V, v i * (∑ j : V, r0 i * v j + ∑ j : V, r0 j * v j) =
          (∑ i : V, v i * r0 i) * (∑ j : V, v j) + (∑ i : V, v i) * (∑ j : V, r0 j * v j) := by
        have hstep1 : ∀ i : V, v i * (∑ j : V, r0 i * v j + ∑ j : V, r0 j * v j) =
            (v i * r0 i) * (∑ j : V, v j) + v i * (∑ j : V, r0 j * v j) := fun i => by
          rw [← Finset.mul_sum]; ring
        simp_rw [hstep1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hB : ∑ j : V, r0 j * v j = ∑ i : V, v i * r0 i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hA, hB]
      change (∑ i : V, v i * r0 i) * t + t * (∑ i : V, v i * r0 i) = 2 * t * ∑ i : V, v i * r0 i
      ring
    rw [hexp]
    have hvr0 : v ⬝ᵥ r0 = u ⬝ᵥ r0 := by
      have hv_eq : v = t • m + u := by ext i; simp [u]
      rw [hv_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hm_dot_r0]
      ring
    have hur0 : u ⬝ᵥ r0 = -(u ⬝ᵥ (QBreg M x *ᵥ m)) := by
      have h1 : u ⬝ᵥ r0 = (∑ i : V, u i) * (1 - C) - u ⬝ᵥ (QBreg M x *ᵥ m) := by
        simp only [dotProduct, r0, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hu_sum, zero_mul, zero_sub]
    rw [hvr0, hur0]
    ring
  -- Step 5: Evaluate `vᵀ B_KS(W) v = uᵀ W u`.
  have hBKS_eval : v ⬝ᵥ (BKS L Z W *ᵥ v) = u ⬝ᵥ (W *ᵥ u) := by
    unfold BKS
    have htrans : (((1 : Matrix V V ℝ) - L) * Z)ᵀ *ᵥ v = u := by
      rw [hZ, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i
      simp only [u, t, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        ← Finset.mul_sum]
      ring
    have hassoc : ((1 : Matrix V V ℝ) - L) * (Z * W * Zᵀ) * ((1 : Matrix V V ℝ) - L)ᵀ =
        (((1 : Matrix V V ℝ) - L) * Z) * W * (((1 : Matrix V V ℝ) - L) * Z)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htrans,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htrans]
  -- Step 6: Evaluate `uᵀ QBreg u = uᵀ (D_x⁻¹ - 2 M_sym) u` since `∑ u = 0`.
  have hu_J : u ⬝ᵥ (Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ u) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
    rw [← Finset.sum_mul, hu_sum]; ring
  have hu_QB : u ⬝ᵥ (QBreg M x *ᵥ u) =
      (∑ i : V, (x i)⁻¹ * u i ^ 2) - 2 * ∑ i : V, ∑ j : V, M i j * u i * u j := by
    unfold QBreg
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hu_J, zero_add,
      dotProduct_Msym_mulVec]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => by ring
    · congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hu_W : u ⬝ᵥ (W *ᵥ u) = ∑ j : V, (Mᵀ *ᵥ x) j / x j * u j ^ 2 := by
    simp only [W, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 7: Expand the SOS sum and match identically!
  have hsos_expand :
      ∑ i : V, ∑ j : V, M i j *
        (Real.sqrt (x j / x i) * u i - Real.sqrt (x i / x j) * u j) ^ 2 =
      (∑ i : V, (x i)⁻¹ * u i ^ 2) - 2 * (∑ i : V, ∑ j : V, M i j * u i * u j) +
      ∑ j : V, (Mᵀ *ᵥ x) j / x j * u j ^ 2 := by
    have hterm : ∀ i j : V,
        M i j * (Real.sqrt (x j / x i) * u i - Real.sqrt (x i / x j) * u j) ^ 2 =
        M i j * x j * (x i)⁻¹ * u i ^ 2 - 2 * (M i j * u i * u j) +
        M i j * x i / x j * u j ^ 2 := by
      intro i j
      have hxi : 0 < x i := hx i
      have hxj : 0 < x j := hx j
      have h1 : (Real.sqrt (x j / x i)) ^ 2 = x j / x i :=
        Real.sq_sqrt (div_nonneg hxj.le hxi.le)
      have h2 : (Real.sqrt (x i / x j)) ^ 2 = x i / x j :=
        Real.sq_sqrt (div_nonneg hxi.le hxj.le)
      have hprod : Real.sqrt (x j / x i) * Real.sqrt (x i / x j) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hxj.le hxi.le)]
        have hmul : (x j / x i) * (x i / x j) = 1 := by field_simp [ne_of_gt hxi, ne_of_gt hxj]
        rw [hmul, Real.sqrt_one]
      have hsq : (Real.sqrt (x j / x i) * u i - Real.sqrt (x i / x j) * u j) ^ 2 =
          (Real.sqrt (x j / x i)) ^ 2 * u i ^ 2 -
          2 * (Real.sqrt (x j / x i) * Real.sqrt (x i / x j)) * u i * u j +
          (Real.sqrt (x i / x j)) ^ 2 * u j ^ 2 := by ring
      rw [hsq, h1, h2, hprod]
      field_simp [ne_of_gt hxi, ne_of_gt hxj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS1 : ∑ i : V, ∑ j : V, M i j * x j * (x i)⁻¹ * u i ^ 2 =
        ∑ i : V, (x i)⁻¹ * u i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j : V, M i j * x j * (x i)⁻¹ * u i ^ 2
          = (∑ j : V, M i j * x j) * ((x i)⁻¹ * u i ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (M *ᵥ x) i * ((x i)⁻¹ * u i ^ 2) := rfl
        _ = (x i)⁻¹ * u i ^ 2 := by rw [hMx i, one_mul]
    have hS2 : ∑ i : V, ∑ j : V, 2 * (M i j * u i * u j) =
        2 * ∑ i : V, ∑ j : V, M i j * u i * u j := by
      simp_rw [← Finset.mul_sum]
    have hS3 : ∑ i : V, ∑ j : V, M i j * x i / x j * u j ^ 2 =
        ∑ j : V, (Mᵀ *ᵥ x) j / x j * u j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i : V, M i j * x i / x j * u j ^ 2
          = (∑ i : V, Mᵀ j i * x i) / x j * u j ^ 2 := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]
        _ = (Mᵀ *ᵥ x) j / x j * u j ^ 2 := rfl
    rw [hS1, hS2, hS3]
  -- Step 8: Assemble!
  change v ⬝ᵥ ((QBreg M x + (2 : ℝ) • Spot L phiKS + BKS L Z W) *ᵥ v) = _
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    hQB_split, hSpot_eval, hBKS_eval, hu_QB, hu_W, hsos_expand]
  ring

/-- **Universal Parameter-Free Kemeny–Snell Bregman PSD Equivalence (`Neon 178` Theorem 2.2(2)):**
Under `M ≥ 0`, `x > 0`, `M *ᵥ x = 1`, `L = M * diag(x)`, `Lᵀ *ᵥ m = m`, `∑ m = 1`, and
`(I - L) Z = I - 1 mᵀ`:
`IsPSDMatrix (QKS M x m Z) ↔ m ⬝ᵥ (M *ᵥ m) ≤ 1`! -/
theorem kemeny_snell_bregman_psd_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x m : V → ℝ} {Z : Matrix V V ℝ}
    (hM_nn : ∀ i j : V, 0 ≤ M i j)
    (hx : ∀ i : V, 0 < x i)
    (hMx : ∀ i : V, (M *ᵥ x) i = 1)
    (hm_sum : ∑ i : V, m i = 1)
    (hstat : (M * Matrix.diagonal x)ᵀ *ᵥ m = m)
    (hZ : ((1 : Matrix V V ℝ) - M * Matrix.diagonal x) * Z =
      (1 : Matrix V V ℝ) - Matrix.of (fun _ j => m j)) :
    IsPSDMatrix (QKS M x m Z) ↔ m ⬝ᵥ (M *ᵥ m) ≤ 1 := by
  constructor
  · intro hpsd
    have hid := kemeny_snell_bregman_sos_identity hx hMx hm_sum hstat hZ m
    dsimp only at hid
    simp only [hm_sum, one_mul, sub_self, mul_zero, sq, Finset.sum_const_zero, add_zero] at hid
    have hnn := hpsd m
    linarith
  · intro hC v
    have hid := kemeny_snell_bregman_sos_identity hx hMx hm_sum hstat hZ v
    dsimp only at hid
    rw [hid]
    refine add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hM_nn i j) (sq_nonneg _)

end PerspectiveAndBregmanSOS

end DATG.Core.TropicalFeasibility
