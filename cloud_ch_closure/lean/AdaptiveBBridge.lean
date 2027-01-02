/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-`B` Max-Weight-Closure Bridge (Eq. (12))

This file gives a self-contained Lean 4 formalization of the Exact Fractional Adaptive-`B`
Max-Weight-Closure Bridge for finite reflexive `C_3`-free relations `A` on a finite vertex set `V`.

## Main definitions

* `AdaptiveBBridge.ReflexiveC3Free`: finite reflexive `C_3`-free binary relation `A`.
* `AdaptiveBBridge.N`, `AdaptiveBBridge.S`, `AdaptiveBBridge.T`, `AdaptiveBBridge.reach3Strict`:
  the strict distance-1, distance-2, distance-3 shells and strict 3-step reachability set.
* `AdaptiveBBridge.Gamma`: the two-sided covering edge set `Γ_{i,k}` for `k ∈ T_i`.
* `AdaptiveBBridge.payoff`: the concave piecewise-linear fractional row payoff of Eq. (12).
* `AdaptiveBBridge.binaryRel`: the binary adaptive relation `B_z` induced by `z : V × V → ℝ`.
* `AdaptiveBBridge.StatementM`: the fractional closure statement
  `∀ z ∈ [0,1]^{V×V}, ∃ i, payoff A w z i ≤ 0`.

## Main results

* `AdaptiveBBridge.two_le_card_gamma_of_mem_T` and `AdaptiveBBridge.gamma_nonempty_of_mem_T`:
  for every `k ∈ T A i`, `2 ≤ (Gamma A i k).card` and hence `(Gamma A i k).Nonempty`.
* `AdaptiveBBridge.reach3Strict_eq_pow3_sdiff_self`: `reach3Strict A i = (iA^3) \ {i}`.
* `AdaptiveBBridge.payoff_concave`: concavity of `z ↦ payoff A w z i`.
* `AdaptiveBBridge.payoff_half_eq_half_M3`: exact half-point identity relating `z ≡ 1/2` to `SNC_3`.
* `AdaptiveBBridge.binaryRel_admissible` and `AdaptiveBBridge.payoff_binary_eq_cfz`:
  binary realization of `payoff A w z i` as `w(A°(i)) + w(B_z°(i)) - w((A B_z ∪ B_z A)°(i))`.
* `AdaptiveBBridge.exists_binary_ge_weighted_payoff`: exact finite level-set integration
  (Choquet/Lovász decomposition) showing every fractional `z ∈ [0,1]^{V×V}` is dominated by a
  binary `z_bin` for any linear row weighting `p`.
* `AdaptiveBBridge.minimax_iff_statementM`: exact minimax equivalence between binary dual
  probability certificates `p ∈ Δ(V)` and Statement `(M)`.
* `AdaptiveBBridge.dualFlow_certifies_statementM`: explicit dual flow certificate for
  Statement `(M)`.
* `AdaptiveBBridge.statementM_implies_weighted_SNC3_and_CH3` and
  `AdaptiveBBridge.statementM_implies_unweighted_CH3`: weighted `SNC_3`, weighted `CH(3)`, and
  unweighted `CH(3)` consequences of Statement `(M)`.
-/

namespace AdaptiveBBridge

open Finset
open scoped BigOperators

/-! ## Section 1: Reflexive `C_3`-Free Relations and Strict Shells -/

/-- A reflexive `C_3`-free relation on a vertex type `V`. -/
structure ReflexiveC3Free (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v, rel v v
  /-- `C_3`-freeness: every directed closed 3-walk collapses to a single vertex. -/
  c3Free : ∀ u v w, rel u v → rel v w → rel w u → u = v ∧ v = w

section RelationBasics

variable {V : Type*}

/-- Antisymmetry (no digons) for a reflexive `C_3`-free relation. -/
lemma ReflexiveC3Free.antisymm (A : ReflexiveC3Free V) {u v : V}
    (huv : A.rel u v) (hvu : A.rel v u) : u = v :=
  (A.c3Free u v u huv hvu (A.refl u)).1

/-- Equivalent non-existence formulation of `C_3`-freeness for reflexive relations. -/
lemma ReflexiveC3Free.c3Free_iff (rel : V → V → Prop) (hrefl : ∀ v, rel v v) :
    (∀ u v w, rel u v → rel v w → rel w u → u = v ∧ v = w) ↔
      (∀ u v, u ≠ v → rel u v → ¬ ∃ w, rel v w ∧ rel w u) := by
  constructor
  · intro hc3 u v hne huv ⟨w, hvw, hwu⟩
    exact hne (hc3 u v w huv hvw hwu).1
  · intro hno u v w huv hvw hwu
    have huv_eq : u = v := by
      by_contra hne
      exact hno u v hne huv ⟨w, hvw, hwu⟩
    subst huv_eq
    have hvw_eq : u = w := by
      by_contra hne
      exact hno u w hne hvw ⟨u, hwu, hrefl u⟩
    exact ⟨rfl, hvw_eq⟩

/-- Composition of two binary relations. -/
def relComp (R₁ R₂ : V → V → Prop) (i k : V) : Prop :=
  ∃ j, R₁ i j ∧ R₂ j k

/-- Two-step reachability `A^2`. -/
def relPow2 (A : ReflexiveC3Free V) (i j : V) : Prop :=
  relComp A.rel A.rel i j

/-- Three-step reachability `A^3`. -/
def relPow3 (A : ReflexiveC3Free V) (i k : V) : Prop :=
  ∃ u v, A.rel i u ∧ A.rel u v ∧ A.rel v k

end RelationBasics

section Shells

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Strict out-neighborhood `R°(i) = {j ≠ i | R i j}` of a relation `R`. -/
noncomputable def strictOut (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

open Classical in
/-- Strict distance-1 out-neighborhood `N_i = A°(i)`. -/
noncomputable def N (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ A.rel i j)

open Classical in
/-- Strict distance-2 shell `S_i = (A^2)°(i) \ A°(i)`. -/
noncomputable def S (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j)

open Classical in
/-- Strict distance-3 shell `T_i = (A^3)°(i) \ (A^2)°(i)`. -/
noncomputable def T (A : ReflexiveC3Free V) (i : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k)

/-- Strict 3-step reachability set `N_i ∪ S_i ∪ T_i`. -/
noncomputable def reach3Strict (A : ReflexiveC3Free V) (i : V) : Finset V :=
  N A i ∪ S A i ∪ T A i

open Classical in
/-- Two-sided covering `S`-edge set `Γ_{i,k}` for `k ∈ T_i`. -/
noncomputable def Gamma (A : ReflexiveC3Free V) (i k : V) : Finset (V × V) :=
  ((S A i).filter (fun j => A.rel j k)).image (fun j => (i, j)) ∪
    ((N A i).filter (fun j => k ∈ S A j)).image (fun j => (j, k))

lemma strictOut_rel_eq_N (A : ReflexiveC3Free V) (i : V) :
    strictOut A.rel i = N A i := rfl

lemma mem_strictOut {R : V → V → Prop} {i j : V} :
    j ∈ strictOut R i ↔ j ≠ i ∧ R i j := by
  simp [strictOut]

lemma mem_N {A : ReflexiveC3Free V} {i j : V} :
    j ∈ N A i ↔ j ≠ i ∧ A.rel i j := by
  simp [N]

lemma mem_S {A : ReflexiveC3Free V} {i j : V} :
    j ∈ S A i ↔ j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j := by
  simp [S]

lemma mem_T {A : ReflexiveC3Free V} {i k : V} :
    k ∈ T A i ↔ k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k := by
  simp [T]

lemma notMem_N_self (A : ReflexiveC3Free V) (i : V) : i ∉ N A i := by
  simp [mem_N]

lemma notMem_S_self (A : ReflexiveC3Free V) (i : V) : i ∉ S A i := by
  simp [mem_S]

lemma notMem_T_self (A : ReflexiveC3Free V) (i : V) : i ∉ T A i := by
  simp [mem_T]

lemma notMem_reach3Strict_self (A : ReflexiveC3Free V) (i : V) : i ∉ reach3Strict A i := by
  simp [reach3Strict, notMem_N_self, notMem_S_self, notMem_T_self]

lemma disjoint_N_S (A : ReflexiveC3Free V) (i : V) : Disjoint (N A i) (S A i) := by
  rw [Finset.disjoint_left]
  intro j hjN hjS
  exact (mem_S.mp hjS).2.1 (mem_N.mp hjN).2

lemma disjoint_N_T (A : ReflexiveC3Free V) (i : V) : Disjoint (N A i) (T A i) := by
  rw [Finset.disjoint_left]
  intro j hjN hjT
  exact (mem_T.mp hjT).2.1 hjN

lemma disjoint_S_T (A : ReflexiveC3Free V) (i : V) : Disjoint (S A i) (T A i) := by
  rw [Finset.disjoint_left]
  intro j hjS hjT
  exact (mem_T.mp hjT).2.2.1 hjS

lemma disjoint_N_union_S_T (A : ReflexiveC3Free V) (i : V) :
    Disjoint (N A i ∪ S A i) (T A i) :=
  Finset.disjoint_union_left.mpr ⟨disjoint_N_T A i, disjoint_S_T A i⟩

lemma mem_Gamma_iff {A : ReflexiveC3Free V} {i k : V} {e : V × V} :
    e ∈ Gamma A i k ↔
      (∃ j ∈ S A i, A.rel j k ∧ (i, j) = e) ∨ (∃ j ∈ N A i, k ∈ S A j ∧ (j, k) = e) := by
  simp [Gamma, and_assoc]

/-- Every edge `(a, b) ∈ Gamma A i k` is an `S`-edge, i.e., `b ∈ S A a`. -/
lemma mem_S_of_mem_Gamma {A : ReflexiveC3Free V} {i k a b : V}
    (he : (a, b) ∈ Gamma A i k) : b ∈ S A a := by
  rcases mem_Gamma_iff.mp he with ⟨j, hjS, _, hEq⟩ | ⟨j, _, hkS, hEq⟩
  · cases hEq
    exact hjS
  · cases hEq
    exact hkS

/-- For every `k ∈ T A i`, the covering edge set `Gamma A i k` has cardinality at least `2`. -/
theorem two_le_card_gamma_of_mem_T (A : ReflexiveC3Free V) (i k : V) (hk : k ∈ T A i) :
    2 ≤ (Gamma A i k).card := by
  rcases mem_T.mp hk with ⟨hki, hkN, hkS, j, hjS, hjk⟩
  rcases mem_S.mp hjS with ⟨_, hij, u, huN, huj⟩
  have hui : u ≠ i := (mem_N.mp huN).1
  have hiu : A.rel i u := (mem_N.mp huN).2
  have hik : ¬ A.rel i k := fun h => hkN (mem_N.mpr ⟨hki, h⟩)
  have hju : j ≠ u := by
    rintro rfl
    exact hij hiu
  have hku : k ≠ u := by
    rintro rfl
    exact hju (A.antisymm huj hjk).symm
  have huk : ¬ A.rel u k := fun h => hkS (mem_S.mpr ⟨hki, hik, u, huN, h⟩)
  have hkSu : k ∈ S A u := mem_S.mpr ⟨hku, huk, j, mem_N.mpr ⟨hju, huj⟩, hjk⟩
  have he₁ : (i, j) ∈ Gamma A i k := mem_Gamma_iff.mpr (Or.inl ⟨j, hjS, hjk, rfl⟩)
  have he₂ : (u, k) ∈ Gamma A i k := mem_Gamma_iff.mpr (Or.inr ⟨u, huN, hkSu, rfl⟩)
  have hne : (i, j) ≠ (u, k) := fun h => hui (Prod.mk.inj h).1.symm
  have hsub : ({(i, j), (u, k)} : Finset (V × V)) ⊆ Gamma A i k := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₁
    · rw [Finset.mem_singleton.mp he']
      exact he₂
  have hcard : ({(i, j), (u, k)} : Finset (V × V)).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

/-- For every `k ∈ T A i`, the covering edge set `Gamma A i k` is nonempty. -/
theorem gamma_nonempty_of_mem_T (A : ReflexiveC3Free V) (i k : V) (hk : k ∈ T A i) :
    (Gamma A i k).Nonempty := by
  have hcard : 0 < (Gamma A i k).card :=
    lt_of_lt_of_le (by decide) (two_le_card_gamma_of_mem_T A i k hk)
  exact Finset.card_pos.mp hcard

lemma mem_N_union_S_iff {A : ReflexiveC3Free V} {i j : V} :
    j ∈ N A i ∪ S A i ↔ j ≠ i ∧ relPow2 A i j := by
  classical
  constructor
  · intro hj
    rcases Finset.mem_union.mp hj with hjN | hjS
    · rcases mem_N.mp hjN with ⟨hji, hij⟩
      exact ⟨hji, i, A.refl i, hij⟩
    · rcases mem_S.mp hjS with ⟨hji, _, u, huN, huj⟩
      exact ⟨hji, u, (mem_N.mp huN).2, huj⟩
  · rintro ⟨hji, u, hiu, huj⟩
    by_cases hij : A.rel i j
    · exact Finset.mem_union_left _ (mem_N.mpr ⟨hji, hij⟩)
    · have hui : u ≠ i := by
        rintro rfl
        exact hij huj
      exact Finset.mem_union_right _ (mem_S.mpr ⟨hji, hij, u, mem_N.mpr ⟨hui, hiu⟩, huj⟩)

open Classical in
/-- Exact characterization `reach3Strict A i = (iA^3) \ {i}`. -/
theorem reach3Strict_eq_pow3_sdiff_self (A : ReflexiveC3Free V) (i : V) :
    reach3Strict A i = (Finset.univ.filter (fun k => relPow3 A i k)) \ {i} := by
  ext k
  simp only [reach3Strict, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hk
    rcases hk with (hkN | hkS) | hkT
    · rcases mem_N.mp hkN with ⟨hki, hik⟩
      exact ⟨⟨i, i, A.refl i, A.refl i, hik⟩, hki⟩
    · rcases mem_S.mp hkS with ⟨hki, _, u, huN, huk⟩
      exact ⟨⟨u, k, (mem_N.mp huN).2, huk, A.refl k⟩, hki⟩
    · rcases mem_T.mp hkT with ⟨hki, _, _, j, hjS, hjk⟩
      rcases mem_S.mp hjS with ⟨_, _, u, huN, huj⟩
      exact ⟨⟨u, j, (mem_N.mp huN).2, huj, hjk⟩, hki⟩
  · rintro ⟨⟨u, v, hiu, huv, hvk⟩, hki⟩
    by_cases hkN : k ∈ N A i
    · exact Or.inl (Or.inl hkN)
    · by_cases hkS : k ∈ S A i
      · exact Or.inl (Or.inr hkS)
      · refine Or.inr (mem_T.mpr ⟨hki, hkN, hkS, ?_⟩)
        have hik : ¬ A.rel i k := fun h => hkN (mem_N.mpr ⟨hki, h⟩)
        have hvi : v ≠ i := by
          rintro rfl
          exact hik hvk
        have hiv : ¬ A.rel i v := fun h =>
          hkS (mem_S.mpr ⟨hki, hik, v, mem_N.mpr ⟨hvi, h⟩, hvk⟩)
        have hui : u ≠ i := by
          rintro rfl
          exact hiv huv
        exact ⟨v, mem_S.mpr ⟨hvi, hiv, u, mem_N.mpr ⟨hui, hiu⟩, huv⟩, hvk⟩

end Shells

/-! ## Section 2: Concave Row Payoff and Exact Half-Point Identity -/

section PayoffBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The concave piecewise-linear fractional row payoff of Eq. (12). -/
noncomputable def payoff (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)

/-- Statement `(M)`: for every fractional `z ∈ [0, 1]^{V×V}`, some vertex has nonpositive payoff. -/
def StatementM (A : ReflexiveC3Free V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∃ i, payoff A w z i ≤ 0

/-- For every `i`, the row payoff `z ↦ payoff A w z i` is concave whenever `w ≥ 0`. -/
theorem payoff_concave (A : ReflexiveC3Free V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (z₁ z₂ : V × V → ℝ) (i : V) :
    a * payoff A w z₁ i + b * payoff A w z₂ i ≤ payoff A w (a • z₁ + b • z₂) i := by
  have hsup :
      ∀ k ∈ T A i,
        w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h (a • z₁ + b • z₂) else 0) ≤
          a * (w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z₁ else 0)) +
          b * (w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z₂ else 0)) := by
    intro k hk
    have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A i k hk
    rw [dite_eq_left hne, dite_eq_left hne, dite_eq_left hne]
    have hle :
        (Gamma A i k).sup' hne (a • z₁ + b • z₂) ≤
          a * (Gamma A i k).sup' hne z₁ + b * (Gamma A i k).sup' hne z₂ := by
      refine Finset.sup'_le hne _ (fun e he => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * z₁ e ≤ a * (Gamma A i k).sup' hne z₁ :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' z₁ he) ha
      have h2 : b * z₂ e ≤ b * (Gamma A i k).sup' hne z₂ :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' z₂ he) hb
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (hw k)
    linarith
  have hT_le :
      (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (a • z₁ + b • z₂) else 0)) ≤
        a * (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h z₁ else 0)) +
        b * (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h z₂ else 0)) := by
    calc
      (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (a • z₁ + b • z₂) else 0))
          ≤ ∑ k ∈ T A i,
              (a * (w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z₁ else 0)) +
               b * (w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z₂ else 0))) :=
        Finset.sum_le_sum hsup
      _ = a * (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z₁ else 0)) +
          b * (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z₂ else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_eq :
      (∑ j ∈ S A i, w j * (a • z₁ + b • z₂) (i, j)) =
        a * (∑ j ∈ S A i, w j * z₁ (i, j)) + b * (∑ j ∈ S A i, w j * z₂ (i, j)) := by
    calc
      (∑ j ∈ S A i, w j * (a • z₁ + b • z₂) (i, j))
          = ∑ j ∈ S A i, (a * (w j * z₁ (i, j)) + b * (w j * z₂ (i, j))) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = a * (∑ j ∈ S A i, w j * z₁ (i, j)) + b * (∑ j ∈ S A i, w j * z₂ (i, j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hconst :
      a * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) +
      b * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) =
        (∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j := by
    calc
      a * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) +
        b * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j)
          = (a + b) * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) := by ring
      _ = (∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j := by rw [hab, one_mul]
  unfold payoff
  linarith

/-- Bundled `ConcaveOn` form of `payoff_concave` on `Set.univ`. -/
theorem concaveOn_payoff (A : ReflexiveC3Free V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (i : V) :
    ConcaveOn ℝ Set.univ (fun z : V × V → ℝ => payoff A w z i) :=
  ⟨convex_univ, fun z₁ _ z₂ _ _ _ ha hb hab => payoff_concave A w hw ha hb hab z₁ z₂ i⟩

/-- Exact half-point identity: evaluating `payoff` at `z ≡ 1/2` gives half the `SNC_3` surplus. -/
theorem payoff_half_eq_half_M3 (A : ReflexiveC3Free V) (w : V → ℝ) (i : V) :
    payoff A w (fun _ => (1 / 2 : ℝ)) i =
      (1 / 2 : ℝ) * (3 * (∑ j ∈ N A i, w j) - ∑ j ∈ reach3Strict A i, w j) := by
  have hT_sum :
      (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (1 / 2 : ℝ)) else 0)) =
        (1 / 2 : ℝ) * ∑ k ∈ T A i, w k := by
    calc
      (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (1 / 2 : ℝ)) else 0))
          = ∑ k ∈ T A i, (1 / 2 : ℝ) * w k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A i k hk
        rw [dite_eq_left hne, Finset.sup'_const]
        ring
      _ = (1 / 2 : ℝ) * ∑ k ∈ T A i, w k := by
        rw [← Finset.mul_sum]
  have hS_sum :
      (∑ j ∈ S A i, w j * (1 / 2 : ℝ)) = (1 / 2 : ℝ) * ∑ j ∈ S A i, w j := by
    rw [← Finset.sum_mul]
    ring
  have hR_sum :
      (∑ j ∈ reach3Strict A i, w j) =
        (∑ j ∈ N A i, w j) + (∑ j ∈ S A i, w j) + ∑ k ∈ T A i, w k := by
    rw [reach3Strict, Finset.sum_union (disjoint_N_union_S_T A i),
      Finset.sum_union (disjoint_N_S A i)]
  unfold payoff
  rw [hT_sum, hS_sum, hR_sum]
  ring

end PayoffBasics

/-! ## Section 3: Binary Realization Identity -/

section BinaryRealization

variable {V : Type*}

open Classical in
private lemma sup'_binary_eq_ite {G : Finset (V × V)} (hG : G.Nonempty)
    {z : V × V → ℝ} (hz : ∀ e, z e = 0 ∨ z e = 1) :
    G.sup' hG z = if ∃ e ∈ G, z e = 1 then (1 : ℝ) else 0 := by
  by_cases h1 : ∃ e ∈ G, z e = 1
  · rw [ite_eq_left h1]
    apply le_antisymm
    · refine Finset.sup'_le hG z (fun e _ => ?_)
      rcases hz e with h0 | h1e <;> linarith
    · rcases h1 with ⟨e, he, hze⟩
      exact hze ▸ Finset.le_sup' z he
  · rw [ite_eq_right h1]
    apply le_antisymm
    · refine Finset.sup'_le hG z (fun e he => ?_)
      rcases hz e with h0 | h1e
      · linarith
      · exact False.elim (h1 ⟨e, he, h1e⟩)
    · rcases hG with ⟨e, he⟩
      rcases hz e with h0 | h1e
      · exact h0 ▸ Finset.le_sup' z he
      · exact False.elim (h1 ⟨e, he, h1e⟩)

variable [Fintype V] [DecidableEq V]

/-- The binary adaptive relation `B_z` induced by `z : V × V → ℝ`. -/
def binaryRel (A : ReflexiveC3Free V) (z : V × V → ℝ) (i j : V) : Prop :=
  A.rel i j ∨ (j ∈ S A i ∧ z (i, j) = 1)

/-- The composite union relation `A B_z ∪ B_z A`. -/
def compUnionRel (A : ReflexiveC3Free V) (z : V × V → ℝ) (i k : V) : Prop :=
  relComp A.rel (binaryRel A z) i k ∨ relComp (binaryRel A z) A.rel i k

/-- Admissibility of `B_z`: reflexive, `A ⊆ B_z ⊆ A^2`, and compatible with `A`. -/
theorem binaryRel_admissible (A : ReflexiveC3Free V) (z : V × V → ℝ) :
    (∀ v, binaryRel A z v v) ∧
    (∀ u v, A.rel u v → binaryRel A z u v) ∧
    (∀ u v, binaryRel A z u v → relPow2 A u v) ∧
    (∀ u v, u ≠ v → A.rel u v → ¬ binaryRel A z v u) := by
  refine ⟨fun v => Or.inl (A.refl v), fun u v h => Or.inl h, ?_, ?_⟩
  · intro u v h
    rcases h with huv | ⟨hvS, _⟩
    · exact ⟨u, A.refl u, huv⟩
    · rcases mem_S.mp hvS with ⟨_, _, x, hxN, hxv⟩
      exact ⟨x, (mem_N.mp hxN).2, hxv⟩
  · intro u v hne huv hBvu
    rcases hBvu with hvu | ⟨huS, _⟩
    · exact hne (A.antisymm huv hvu)
    · rcases mem_S.mp huS with ⟨_, _, x, hxN, hxu⟩
      exact hne (A.c3Free u v x huv (mem_N.mp hxN).2 hxu).1

open Classical in
private lemma strictOut_binaryRel_eq (A : ReflexiveC3Free V) (z : V × V → ℝ) (i : V) :
    strictOut (binaryRel A z) i = N A i ∪ (S A i).filter (fun j => z (i, j) = 1) := by
  ext j
  simp only [mem_strictOut, binaryRel, Finset.mem_union, mem_N, Finset.mem_filter]
  constructor
  · rintro ⟨hji, hij | ⟨hjS, hzij⟩⟩
    · exact Or.inl ⟨hji, hij⟩
    · exact Or.inr ⟨hjS, hzij⟩
  · rintro (⟨hji, hij⟩ | ⟨hjS, hzij⟩)
    · exact ⟨hji, Or.inl hij⟩
    · exact ⟨(mem_S.mp hjS).1, Or.inr ⟨hjS, hzij⟩⟩

private lemma compUnionRel_iff_gamma_of_mem_T (A : ReflexiveC3Free V) (z : V × V → ℝ)
    {i k : V} (hk : k ∈ T A i) :
    compUnionRel A z i k ↔ ∃ e ∈ Gamma A i k, z e = 1 := by
  rcases mem_T.mp hk with ⟨hki, hkN, hkS, _⟩
  have hnotPow2 : ¬ relPow2 A i k := fun h => by
    have hmem : k ∈ N A i ∪ S A i := mem_N_union_S_iff.mpr ⟨hki, h⟩
    rcases Finset.mem_union.mp hmem with hN | hS
    · exact hkN hN
    · exact hkS hS
  constructor
  · rintro (⟨j, hij, hjk | ⟨hkSj, hzjk⟩⟩ | ⟨j, hij | ⟨hjS, hzij⟩, hjk⟩)
    · exact False.elim (hnotPow2 ⟨j, hij, hjk⟩)
    · have hji : j ≠ i := by
        rintro rfl
        exact hkS hkSj
      exact ⟨(j, k), mem_Gamma_iff.mpr (Or.inr ⟨j, mem_N.mpr ⟨hji, hij⟩, hkSj, rfl⟩), hzjk⟩
    · exact False.elim (hnotPow2 ⟨j, hij, hjk⟩)
    · exact ⟨(i, j), mem_Gamma_iff.mpr (Or.inl ⟨j, hjS, hjk, rfl⟩), hzij⟩
  · rintro ⟨e, he, hze⟩
    rcases mem_Gamma_iff.mp he with ⟨j, hjS, hjk, rfl⟩ | ⟨j, hjN, hkSj, rfl⟩
    · exact Or.inr ⟨j, Or.inr ⟨hjS, hze⟩, hjk⟩
    · exact Or.inl ⟨j, (mem_N.mp hjN).2, Or.inr ⟨hkSj, hze⟩⟩

open Classical in
private lemma strictOut_compUnionRel_eq (A : ReflexiveC3Free V) (z : V × V → ℝ) (i : V) :
    strictOut (compUnionRel A z) i =
      N A i ∪ S A i ∪ (T A i).filter (fun k => ∃ e ∈ Gamma A i k, z e = 1) := by
  have hB2 := (binaryRel_admissible A z).2.2.1
  ext k
  simp only [mem_strictOut, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hki, hcomp⟩
    have hpow3 : relPow3 A i k := by
      rcases hcomp with ⟨j, hij, hBjk⟩ | ⟨j, hBij, hjk⟩
      · rcases hB2 j k hBjk with ⟨u, hju, huk⟩
        exact ⟨j, u, hij, hju, huk⟩
      · rcases hB2 i j hBij with ⟨u, hiu, huj⟩
        exact ⟨u, j, hiu, huj, hjk⟩
    have hkR : k ∈ reach3Strict A i := by
      rw [reach3Strict_eq_pow3_sdiff_self]
      simp [hki, hpow3]
    rcases Finset.mem_union.mp hkR with hkNS | hkT
    · exact Or.inl (Finset.mem_union.mp hkNS)
    · exact Or.inr ⟨hkT, (compUnionRel_iff_gamma_of_mem_T A z hkT).mp hcomp⟩
  · rintro ((hkN | hkS) | ⟨hkT, hgam⟩)
    · rcases mem_N.mp hkN with ⟨hki, hik⟩
      exact ⟨hki, Or.inl ⟨i, A.refl i, Or.inl hik⟩⟩
    · rcases mem_S.mp hkS with ⟨hki, _, u, huN, huk⟩
      exact ⟨hki, Or.inl ⟨u, (mem_N.mp huN).2, Or.inl huk⟩⟩
    · exact ⟨(mem_T.mp hkT).1, (compUnionRel_iff_gamma_of_mem_T A z hkT).mpr hgam⟩

/-- Binary realization identity: for binary `z`, `payoff A w z i` equals
`w(A°(i)) + w(B_z°(i)) - w((A B_z ∪ B_z A)°(i))`. -/
theorem payoff_binary_eq_cfz (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ)
    (hz : ∀ e, z e = 0 ∨ z e = 1) (i : V) :
    payoff A w z i =
      (∑ j ∈ strictOut A.rel i, w j) +
      (∑ j ∈ strictOut (binaryRel A z) i, w j) -
      ∑ k ∈ strictOut (compUnionRel A z) i, w k := by
  classical
  have hB_sum :
      (∑ j ∈ strictOut (binaryRel A z) i, w j) =
        (∑ j ∈ N A i, w j) + ∑ j ∈ S A i, w j * z (i, j) := by
    rw [strictOut_binaryRel_eq]
    have hdisj : Disjoint (N A i) ((S A i).filter (fun j => z (i, j) = 1)) :=
      (disjoint_N_S A i).mono_right (Finset.filter_subset _ _)
    rw [Finset.sum_union hdisj, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases hz (i, j) with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      simp
  have hAB_sum :
      (∑ k ∈ strictOut (compUnionRel A z) i, w k) =
        (∑ j ∈ N A i, w j) + (∑ j ∈ S A i, w j) +
          ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z else 0) := by
    rw [strictOut_compUnionRel_eq]
    have hdisj :
        Disjoint (N A i ∪ S A i) ((T A i).filter (fun k => ∃ e ∈ Gamma A i k, z e = 1)) :=
      (disjoint_N_union_S_T A i).mono_right (Finset.filter_subset _ _)
    rw [Finset.sum_union hdisj, Finset.sum_union (disjoint_N_S A i), Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A i k hk
    rw [dite_eq_left hne, sup'_binary_eq_ite hne hz]
    split_ifs <;> ring
  rw [strictOut_rel_eq_N, hB_sum, hAB_sum]
  unfold payoff
  ring

end BinaryRealization

/-! ## Section 4: Exact Finite Level-Set Integration -/

section LevelSetIntegration

private lemma sum_fin_sub_lt {m : ℕ} (t : Fin (m + 1) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < k), (t r.succ - t r.castSucc)) =
        t ⟨k, Nat.lt_succ_of_le hk⟩ - t 0
  | 0, _ => by
    simp
  | k + 1, hk => by
    have hkm : k < m := hk
    let r₀ : Fin m := ⟨k, hkm⟩
    have hfilt :
        Finset.univ.filter (fun r : Fin m => r.val < k + 1) =
          insert r₀ (Finset.univ.filter (fun r : Fin m => r.val < k)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀]
      omega
    have hnot : r₀ ∉ Finset.univ.filter (fun r : Fin m => r.val < k) := by
      simp [r₀]
    rw [hfilt, Finset.sum_insert hnot, sum_fin_sub_lt t k (Nat.le_of_lt hkm)]
    have hcast : r₀.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkm)⟩ := rfl
    have hsucc : r₀.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [hcast, hsucc]
    ring

private lemma levelSet_decomp {V : Type*} [Finite V]
    (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    ∃ (m : ℕ) (_ : 0 < m) (Δ : Fin m → ℝ) (b : Fin m → V × V → ℝ),
      (∀ r, 0 ≤ Δ r) ∧
      (∑ r : Fin m, Δ r = 1) ∧
      (∀ r e, b r e = 0 ∨ b r e = 1) ∧
      (∀ e, z e = ∑ r : Fin m, Δ r * b r e) ∧
      (∀ (G : Finset (V × V)) (hG : G.Nonempty),
        G.sup' hG z = ∑ r : Fin m, Δ r * G.sup' hG (b r)) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let vals : Finset ℝ := ({(0 : ℝ), (1 : ℝ)} : Finset ℝ) ∪ Finset.univ.image z
  let L : List ℝ := vals.sort (· ≤ ·)
  have hmemL : ∀ x, x ∈ L ↔ x ∈ vals := fun x => Finset.mem_sort (r := (· ≤ ·))
  have h0L : (0 : ℝ) ∈ L := (hmemL 0).mpr (by simp [vals])
  have h1L : (1 : ℝ) ∈ L := (hmemL 1).mpr (by simp [vals])
  have hbounds : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    have hxv : x ∈ vals := (hmemL x).mp hx
    simp only [vals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hxv
    rcases hxv with (rfl | rfl) | ⟨e, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hz e
  have hlt : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort vals (· ≤ ·)).and (Finset.sort_nodup vals (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hlen2 : 2 ≤ L.length := by
    have hcard : ({(0 : ℝ), (1 : ℝ)} : Finset ℝ).card ≤ vals.card :=
      Finset.card_le_card Finset.subset_union_left
    have hpair : ({(0 : ℝ), (1 : ℝ)} : Finset ℝ).card = 2 :=
      Finset.card_pair (by norm_num)
    rw [Finset.length_sort]
    omega
  let m : ℕ := L.length - 1
  have hm_pos : 0 < m := by omega
  let t : Fin (m + 1) → ℝ := fun k => L[k.val]'(by omega)
  have ht_strict : StrictMono t := by
    intro a b hab
    exact List.pairwise_iff_getElem.mp hlt a.val b.val (by omega) (by omega) hab
  have ht_mem : ∀ k : Fin (m + 1), t k ∈ L := fun k => List.getElem_mem (by omega)
  have ht0 : t 0 = 0 := by
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0L
    have hle1 : 0 ≤ t 0 := (hbounds (t 0) (ht_mem 0)).1
    have hle2 : t 0 ≤ t ⟨idx, by omega⟩ := ht_strict.monotone (Fin.zero_le _)
    have hval' : t ⟨idx, by omega⟩ = 0 := hval
    linarith
  have htm : t ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1L
    have hle1 : t ⟨m, Nat.lt_succ_self m⟩ ≤ 1 :=
      (hbounds (t ⟨m, Nat.lt_succ_self m⟩) (ht_mem _)).2
    have hle2 : t ⟨idx, by omega⟩ ≤ t ⟨m, Nat.lt_succ_self m⟩ := by
      apply ht_strict.monotone
      change idx ≤ m
      omega
    have hval' : t ⟨idx, by omega⟩ = 1 := hval
    linarith
  let Δ : Fin m → ℝ := fun r => t r.succ - t r.castSucc
  let b : Fin m → V × V → ℝ := fun r e => if t r.succ ≤ z e then 1 else 0
  have hΔ_nonneg : ∀ r : Fin m, 0 ≤ Δ r := by
    intro r
    have hlt' : t r.castSucc < t r.succ := ht_strict Fin.castSucc_lt_succ
    linarith
  have hΔ_sum : ∑ r : Fin m, Δ r = 1 := by
    have hfilt : Finset.univ.filter (fun r : Fin m => r.val < m) = Finset.univ := by
      ext r
      simp
    have htele := sum_fin_sub_lt t m le_rfl
    rw [hfilt, htm, ht0, sub_zero] at htele
    exact htele
  have hb_bin : ∀ r e, b r e = 0 ∨ b r e = 1 := by
    intro r e
    simp only [b]
    split_ifs <;> simp
  have hz_eq : ∀ e, z e = ∑ r : Fin m, Δ r * b r e := by
    intro e
    have heL : z e ∈ L := (hmemL (z e)).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem z
      (Finset.mem_univ e)))
    obtain ⟨k, hk, htk⟩ := List.getElem_of_mem heL
    have hkm : k ≤ m := by omega
    have htk' : t ⟨k, Nat.lt_succ_of_le hkm⟩ = z e := htk
    have hsum :
        (∑ r : Fin m, Δ r * b r e) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < k), Δ r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [b, ← htk']
      have hiff : t r.succ ≤ t ⟨k, Nat.lt_succ_of_le hkm⟩ ↔ r.val < k := by
        rw [ht_strict.le_iff_le]
        change r.val + 1 ≤ k ↔ r.val < k
        omega
      by_cases h : r.val < k
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]
    rw [hsum, sum_fin_sub_lt t k hkm, ht0, sub_zero, htk']
  refine ⟨m, hm_pos, Δ, b, hΔ_nonneg, hΔ_sum, hb_bin, hz_eq, ?_⟩
  intro G hG
  obtain ⟨e₀, he₀G, hmax⟩ := Finset.exists_max_image G z hG
  have hsupz : G.sup' hG z = z e₀ := by
    apply le_antisymm
    · exact Finset.sup'_le hG z (fun e he => hmax e he)
    · exact Finset.le_sup' z he₀G
  have hsupb : ∀ r : Fin m, G.sup' hG (b r) = b r e₀ := by
    intro r
    apply le_antisymm
    · refine Finset.sup'_le hG (b r) (fun e he => ?_)
      have hze : z e ≤ z e₀ := hmax e he
      simp only [b]
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (le_trans h1 hze))
      · exact zero_le_one
      · exact le_rfl
    · exact Finset.le_sup' (b r) he₀G
  rw [hsupz, hz_eq e₀]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [hsupb r]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact finite level-set integration: for any row weights `p` and any fractional
`z ∈ [0,1]^{V×V}`, there exists a binary `z_bin` achieving at least the weighted payoff of `z`. -/
theorem exists_binary_ge_weighted_payoff (A : ReflexiveC3Free V) (w p : V → ℝ)
    (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    ∃ z_bin : V × V → ℝ, (∀ e, z_bin e = 0 ∨ z_bin e = 1) ∧
      ∑ i, p i * payoff A w z i ≤ ∑ i, p i * payoff A w z_bin i := by
  obtain ⟨m, hm_pos, Δ, b, hΔ_nonneg, hΔ_sum, hb_bin, hz_eq, hsup_eq⟩ := levelSet_decomp z hz
  have hpayoff_decomp : ∀ i : V, payoff A w z i = ∑ r : Fin m, Δ r * payoff A w (b r) i := by
    intro i
    have hconst :
        (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) =
          ∑ r : Fin m, Δ r * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) := by
      rw [← Finset.sum_mul, hΔ_sum, one_mul]
    have hS :
        (∑ j ∈ S A i, w j * z (i, j)) =
          ∑ r : Fin m, Δ r * ∑ j ∈ S A i, w j * b r (i, j) := by
      calc
        (∑ j ∈ S A i, w j * z (i, j))
            = ∑ j ∈ S A i, ∑ r : Fin m, Δ r * (w j * b r (i, j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hz_eq (i, j), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by ring)
        _ = ∑ r : Fin m, ∑ j ∈ S A i, Δ r * (w j * b r (i, j)) := Finset.sum_comm
        _ = ∑ r : Fin m, Δ r * ∑ j ∈ S A i, w j * b r (i, j) := by
          refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    have hT :
        (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z else 0)) =
          ∑ r : Fin m, Δ r * ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h (b r) else 0) := by
      calc
        (∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z else 0))
            = ∑ k ∈ T A i, ∑ r : Fin m, Δ r * (w k * (if h : (Gamma A i k).Nonempty then
                (Gamma A i k).sup' h (b r) else 0)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A i k hk
          rw [dite_eq_left hne, hsup_eq (Gamma A i k) hne, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [dite_eq_left hne]
          ring
        _ = ∑ r : Fin m, ∑ k ∈ T A i, Δ r * (w k * (if h : (Gamma A i k).Nonempty then
              (Gamma A i k).sup' h (b r) else 0)) := Finset.sum_comm
        _ = ∑ r : Fin m, Δ r * ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
              (Gamma A i k).sup' h (b r) else 0) := by
          refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    calc
      payoff A w z i
          = ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
              ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
                (Gamma A i k).sup' h z else 0) := rfl
      _ = (∑ r : Fin m, Δ r * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j)) +
            (∑ r : Fin m, Δ r * ∑ j ∈ S A i, w j * b r (i, j)) -
            (∑ r : Fin m, Δ r * ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
              (Gamma A i k).sup' h (b r) else 0)) := by rw [hS, hT, ← hconst]
      _ = ∑ r : Fin m, Δ r * payoff A w (b r) i := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        unfold payoff
        ring
  have hweighted :
      (∑ i, p i * payoff A w z i) =
        ∑ r : Fin m, Δ r * (∑ i, p i * payoff A w (b r) i) := by
    calc
      (∑ i, p i * payoff A w z i)
          = ∑ i, ∑ r : Fin m, Δ r * (p i * payoff A w (b r) i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hpayoff_decomp i, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      _ = ∑ r : Fin m, ∑ i, Δ r * (p i * payoff A w (b r) i) := Finset.sum_comm
      _ = ∑ r : Fin m, Δ r * (∑ i, p i * payoff A w (b r) i) := by
        refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun r => ∑ i, p i * payoff A w (b r) i) hfin_ne
  refine ⟨b r₀, hb_bin r₀, ?_⟩
  rw [hweighted]
  calc
    (∑ r : Fin m, Δ r * (∑ i, p i * payoff A w (b r) i))
        ≤ ∑ r : Fin m, Δ r * (∑ i, p i * payoff A w (b r₀) i) :=
      Finset.sum_le_sum (fun r _ =>
        mul_le_mul_of_nonneg_left (hr₀max r (Finset.mem_univ r)) (hΔ_nonneg r))
    _ = (∑ r : Fin m, Δ r) * (∑ i, p i * payoff A w (b r₀) i) := (Finset.sum_mul _ _ _).symm
    _ = ∑ i, p i * payoff A w (b r₀) i := by rw [hΔ_sum, one_mul]

end LevelSetIntegration

/-! ## Section 5: Exact Minimax Separation Equivalence -/

section MinimaxSeparation

private lemma exists_nonpos_of_weighted_sum_nonpos {V : Type*} [Fintype V] {p g : V → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hsum : ∑ i, p i * g i ≤ 0) :
    ∃ i, g i ≤ 0 := by
  by_contra hall
  push Not at hall
  have hex : ∃ i, p i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hpi₀_pos : 0 < p i₀ := lt_of_le_of_ne (hp i₀) (Ne.symm hi₀)
  have hpos : 0 < ∑ i, p i * g i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (hall i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hpi₀_pos (hall i₀)⟩
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact minimax separation equivalence: a dual probability vector `p ∈ Δ(V)` certifying all
binary adaptive realizations exists if and only if Statement `(M)` holds. -/
theorem minimax_iff_statementM (A : ReflexiveC3Free V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ z_bin : V × V → ℝ, (∀ e, z_bin e = 0 ∨ z_bin e = 1) →
        ∑ i, p i * payoff A w z_bin i ≤ 0) ↔
    StatementM A w := by
  constructor
  · rintro ⟨p, hp, hp_sum, hbin⟩ z hz
    obtain ⟨z_bin, hz_bin, hle⟩ := exists_binary_ge_weighted_payoff A w p z hz
    have hsum : ∑ i, p i * payoff A w z i ≤ 0 := le_trans hle (hbin z_bin hz_bin)
    exact exists_nonpos_of_weighted_sum_nonpos hp hp_sum hsum
  · intro hM
    let s : Set (V → ℝ) := {u | ∀ i, 0 < u i}
    let t : Set (V → ℝ) :=
      {u | ∃ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ ∀ i, u i ≤ payoff A w z i}
    have hs_conv : Convex ℝ s := by
      intro u hu v hv a b ha hb hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : 0 < a * u i := mul_pos ha_pos (hu i)
        have h2 : 0 ≤ b * v i := mul_nonneg hb (hv i).le
        linarith
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]
        exact hv i
    have hs_open : IsOpen s := by
      have hs_eq : s = Set.univ.pi (fun _ : V => Set.Ioi (0 : ℝ)) := by
        ext u
        simp [s]
      rw [hs_eq]
      exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
    have ht_conv : Convex ℝ t := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      rcases hu₁ with ⟨z₁, hz₁, hle₁⟩
      rcases hu₂ with ⟨z₂, hz₂, hle₂⟩
      refine ⟨a • z₁ + b • z₂, ?_, ?_⟩
      · intro e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor
        · nlinarith [(hz₁ e).1, (hz₂ e).1]
        · nlinarith [(hz₁ e).2, (hz₂ e).2]
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hlin :
            a * u₁ i + b * u₂ i ≤ a * payoff A w z₁ i + b * payoff A w z₂ i := by
          have h1 := mul_le_mul_of_nonneg_left (hle₁ i) ha
          have h2 := mul_le_mul_of_nonneg_left (hle₂ i) hb
          linarith
        exact le_trans hlin (payoff_concave A w hw ha hb hab z₁ z₂ i)
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_left]
      intro u hus hut
      rcases hut with ⟨z, hz, hle⟩
      obtain ⟨i, hi⟩ := hM z hz
      linarith [hus i, hle i]
    obtain ⟨f, c, hf_s, hf_t⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
    let q : V → ℝ := fun i => -(f (Pi.single i 1))
    have hrep : ∀ x : V → ℝ, -(f x) = ∑ i, q i * x i := by
      intro x
      have hx_eq : x = ∑ i : V, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_eq]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, smul_eq_mul]
      simp only [q]
      ring
    have hq_s : ∀ a ∈ s, -c < ∑ i, q i * a i := by
      intro a ha
      rw [← hrep a]
      linarith [hf_s a ha]
    have hq_t : ∀ b ∈ t, ∑ i, q i * b i ≤ -c := by
      intro b hb
      rw [← hrep b]
      linarith [hf_t b hb]
    have hq_nonneg : ∀ i, 0 ≤ q i := by
      intro i₀
      by_contra hneg
      push Not at hneg
      let S₁ : ℝ := ∑ i, q i
      let R : ℝ := max 0 ((-c - S₁) / q i₀) + 1
      have hR_pos : 0 < R := by
        have h0 : (0 : ℝ) ≤ max 0 ((-c - S₁) / q i₀) := le_max_left _ _
        linarith
      let a : V → ℝ := fun i => 1 + if i = i₀ then R else 0
      have ha_s : a ∈ s := by
        intro i
        simp only [a]
        split_ifs <;> linarith
      have hsum_a : ∑ i, q i * a i = S₁ + q i₀ * R := by
        calc
          ∑ i, q i * a i = ∑ i, (q i + if i = i₀ then q i * R else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [a]
            split_ifs <;> ring
          _ = S₁ + q i₀ * R := by
            rw [Finset.sum_add_distrib]
            simp [S₁]
      have hR_gt : (-c - S₁) / q i₀ < R := by
        have hle : (-c - S₁) / q i₀ ≤ max 0 ((-c - S₁) / q i₀) := le_max_right _ _
        linarith
      have hmul : q i₀ * R < q i₀ * ((-c - S₁) / q i₀) :=
        mul_lt_mul_of_neg_left hR_gt hneg
      have hcancel : q i₀ * ((-c - S₁) / q i₀) = -c - S₁ :=
        mul_div_cancel₀ _ (ne_of_lt hneg)
      have hlt_a : ∑ i, q i * a i < -c := by linarith
      linarith [hq_s a ha_s]
    have hnegc_nonpos : -c ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let S₁ : ℝ := ∑ i, q i
      have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg (fun i _ => hq_nonneg i)
      let ε : ℝ := (-c) / (S₁ + 1)
      have hε_pos : 0 < ε := div_pos hpos (by linarith)
      have ha_s : (fun _ : V => ε) ∈ s := fun _ => hε_pos
      have hgt : -c < ∑ i, q i * ε := hq_s (fun _ => ε) ha_s
      rw [← Finset.sum_mul] at hgt
      have hS₁_lt : S₁ * ε < -c := by
        have h1 : S₁ * (-c) < (S₁ + 1) * (-c) := by nlinarith
        have h2 : S₁ * ε = (S₁ * (-c)) / (S₁ + 1) := by
          simp only [ε]
          ring
        rw [h2, div_lt_iff₀ (by linarith : (0 : ℝ) < S₁ + 1)]
        linarith
      linarith
    have hS_pos : 0 < ∑ i, q i := by
      have hS_nonneg : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq_nonneg i)
      rcases lt_or_eq_of_le hS_nonneg with hpos | hzero
      · exact hpos
      · have hq0 : ∀ i, q i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq_nonneg j)).mp hzero.symm i
            (Finset.mem_univ i)
        have h1 : -c < ∑ i, q i * (1 : ℝ) := hq_s (fun _ => 1) (fun _ => zero_lt_one)
        have hb0 : payoff A w (fun _ => 0) ∈ t :=
          ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => le_rfl⟩
        have h2 : ∑ i, q i * payoff A w (fun _ => 0) i ≤ -c := hq_t _ hb0
        have hs1 : ∑ i, q i * (1 : ℝ) = 0 := Finset.sum_eq_zero (fun i _ => by simp [hq0 i])
        have hs2 : ∑ i, q i * payoff A w (fun _ => 0) i = 0 :=
          Finset.sum_eq_zero (fun i _ => by simp [hq0 i])
        linarith
    let S_sum : ℝ := ∑ i, q i
    let p : V → ℝ := fun i => q i / S_sum
    refine ⟨p, fun i => div_nonneg (hq_nonneg i) hS_pos.le, ?_, ?_⟩
    · simp only [p, div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hS_pos.ne']
    · intro z_bin hz_bin
      have hz_unit : ∀ e, 0 ≤ z_bin e ∧ z_bin e ≤ 1 := by
        intro e
        rcases hz_bin e with h0 | h1 <;> constructor <;> linarith
      have hmem : payoff A w z_bin ∈ t := ⟨z_bin, hz_unit, fun _ => le_rfl⟩
      have hq_le : ∑ i, q i * payoff A w z_bin i ≤ 0 := le_trans (hq_t _ hmem) hnegc_nonpos
      have hp_eq :
          (∑ i, p i * payoff A w z_bin i) =
            (∑ i, q i * payoff A w z_bin i) / S_sum := by
        simp only [p, div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hp_eq]
      exact div_nonpos_of_nonpos_of_nonneg hq_le hS_pos.le

end MinimaxSeparation

/-! ## Section 6: Dual Flow Certificate -/

section DualFlowCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_gamma_eq_sum_S_edges (A : ReflexiveC3Free V)
    (i k : V) (g : V × V → ℝ) :
    (∑ e ∈ Gamma A i k, g e) =
      ∑ a : V, ∑ b ∈ S A a, if (a, b) ∈ Gamma A i k then g (a, b) else 0 := by
  have h1 :
      (∑ e ∈ Gamma A i k, g e) =
        ∑ e : V × V, if e ∈ Gamma A i k then g e else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun b _ hbS => ?_)
  have hnot : (a, b) ∉ Gamma A i k := fun h => hbS (mem_S_of_mem_Gamma h)
  simp [hnot]

/-- Explicit dual flow certificate: any flow `f ≥ 0` distributing `p_i w_k` across `Γ_{i,k}` with
nonpositive dual objective certifies `∑ i, p i * payoff A w z i ≤ 0` for all `z ∈ [0,1]^{V×V}`,
and therefore certifies Statement `(M)`. -/
theorem dualFlow_certifies_statementM (A : ReflexiveC3Free V) (w p : V → ℝ)
    (f : V → V → (V × V) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hf_nonneg : ∀ i k e, 0 ≤ f i k e)
    (hf_sum : ∀ i, ∀ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e = p i * w k)
    (hcert :
      (∑ i, p i * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j)) +
        ∑ a, ∑ b ∈ S A a,
          max 0 (p a * w b -
            ∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) ≤ 0) :
    (∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∑ i, p i * payoff A w z i ≤ 0) ∧
    StatementM A w := by
  have hweighted :
      ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∑ i, p i * payoff A w z i ≤ 0 := by
    intro z hz
    have hT_bound :
        (∑ i, ∑ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e * z e) ≤
          ∑ i, ∑ k ∈ T A i, p i * w k *
            (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k hk => ?_))
      have hne : (Gamma A i k).Nonempty := gamma_nonempty_of_mem_T A i k hk
      rw [dite_eq_left hne]
      calc
        (∑ e ∈ Gamma A i k, f i k e * z e)
            ≤ ∑ e ∈ Gamma A i k, f i k e * (Gamma A i k).sup' hne z :=
          Finset.sum_le_sum (fun e he =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' z he) (hf_nonneg i k e))
        _ = (∑ e ∈ Gamma A i k, f i k e) * (Gamma A i k).sup' hne z :=
          (Finset.sum_mul _ _ _).symm
        _ = p i * w k * (Gamma A i k).sup' hne z := by rw [hf_sum i k hk]
    have hflow_swap :
        (∑ i, ∑ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e * z e) =
          ∑ a, ∑ b ∈ S A a,
            (∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) * z (a, b) := by
      have hinner :
          ∀ i, (∑ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e * z e) =
            ∑ a, ∑ b ∈ S A a,
              ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 := by
        intro i
        calc
          (∑ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e * z e)
              = ∑ k ∈ T A i, ∑ a, ∑ b ∈ S A a,
                  if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 :=
            Finset.sum_congr rfl
              (fun k _ => sum_gamma_eq_sum_S_edges A i k (fun e => f i k e * z e))
          _ = ∑ a, ∑ k ∈ T A i, ∑ b ∈ S A a,
                if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 := Finset.sum_comm
          _ = ∑ a, ∑ b ∈ S A a, ∑ k ∈ T A i,
                if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      calc
        (∑ i, ∑ k ∈ T A i, ∑ e ∈ Gamma A i k, f i k e * z e)
            = ∑ i, ∑ a, ∑ b ∈ S A a, ∑ k ∈ T A i,
                if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 :=
          Finset.sum_congr rfl (fun i _ => hinner i)
        _ = ∑ a, ∑ i, ∑ b ∈ S A a, ∑ k ∈ T A i,
              if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 := Finset.sum_comm
        _ = ∑ a, ∑ b ∈ S A a, ∑ i, ∑ k ∈ T A i,
              if (a, b) ∈ Gamma A i k then f i k (a, b) * z (a, b) else 0 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ a, ∑ b ∈ S A a,
              (∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) * z (a, b) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          split_ifs <;> ring
    have hexpand :
        (∑ i, p i * payoff A w z i) =
          (∑ i, p i * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j)) +
          (∑ a, ∑ b ∈ S A a, p a * w b * z (a, b)) -
          (∑ i, ∑ k ∈ T A i, p i * w k *
            (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)) := by
      have h1 :
          (∑ i, p i * payoff A w z i) =
            ∑ i, (p i * ((∑ j ∈ N A i, w j) - ∑ j ∈ S A i, w j) +
              (∑ j ∈ S A i, p i * w j * z (i, j)) -
              (∑ k ∈ T A i, p i * w k *
                (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold payoff
        rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl (fun j _ => by ring)
        · refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiff_le :
        (∑ a, ∑ b ∈ S A a, p a * w b * z (a, b)) -
          (∑ a, ∑ b ∈ S A a,
            (∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) * z (a, b)) ≤
          ∑ a, ∑ b ∈ S A a,
            max 0 (p a * w b -
              ∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun b _ => ?_)
      let c := p a * w b - ∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0
      have hcz :
          p a * w b * z (a, b) -
            (∑ i, ∑ k ∈ T A i, if (a, b) ∈ Gamma A i k then f i k (a, b) else 0) * z (a, b) =
            c * z (a, b) := by
        simp only [c]
        ring
      rw [hcz]
      have h1 : c * z (a, b) ≤ max 0 c * z (a, b) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 c) (hz (a, b)).1
      have h2 : max 0 c * z (a, b) ≤ max 0 c * 1 :=
        mul_le_mul_of_nonneg_left (hz (a, b)).2 (le_max_left 0 c)
      linarith
    linarith
  exact ⟨hweighted, fun z hz => exists_nonpos_of_weighted_sum_nonpos hp hp_sum (hweighted z hz)⟩

end DualFlowCertificate

/-! ## Section 7: Headline Closure Consequences (`SNC_3` and `CH(3)`) -/

section ClosureConsequences

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Statement `(M)` implies both weighted `SNC_3` and weighted `CH(3)`. -/
theorem statementM_implies_weighted_SNC3_and_CH3 (A : ReflexiveC3Free V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hM : StatementM A w) :
    (∃ i, 3 * (∑ j ∈ N A i, w j) ≤ ∑ j ∈ reach3Strict A i, w j) ∧
    (∃ i, 3 * (∑ j ∈ N A i, w j) + w i ≤ ∑ v, w v) := by
  obtain ⟨i, hi⟩ := hM (fun _ => (1 / 2 : ℝ)) (fun _ => by constructor <;> norm_num)
  rw [payoff_half_eq_half_M3] at hi
  have hsnc3 : 3 * (∑ j ∈ N A i, w j) ≤ ∑ j ∈ reach3Strict A i, w j := by linarith
  have hsum_le : (∑ j ∈ reach3Strict A i, w j) + w i ≤ ∑ v : V, w v := by
    have hins :
        (∑ j ∈ insert i (reach3Strict A i), w j) = w i + ∑ j ∈ reach3Strict A i, w j :=
      Finset.sum_insert (notMem_reach3Strict_self A i)
    have huniv : ∑ j ∈ insert i (reach3Strict A i), w j ≤ ∑ v : V, w v :=
      Finset.sum_le_univ_sum_of_nonneg hw
    linarith
  exact ⟨⟨i, hsnc3⟩, ⟨i, by linarith⟩⟩

/-- Setting `w ≡ 1`, Statement `(M)` implies unweighted `CH(3)`: `∃ i, 3 * |N_i| + 1 ≤ |V|`. -/
theorem statementM_implies_unweighted_CH3 (A : ReflexiveC3Free V)
    (hM : StatementM A (fun _ => (1 : ℝ))) :
    ∃ i, 3 * (N A i).card + 1 ≤ Fintype.card V := by
  obtain ⟨_, i, hi⟩ :=
    statementM_implies_weighted_SNC3_and_CH3 A (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hM
  refine ⟨i, ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hi
  exact_mod_cast hi

end ClosureConsequences

end AdaptiveBBridge

/-! ## Section 8: Axiom Verification -/

section AxiomChecks

/--
info: 'AdaptiveBBridge.two_le_card_gamma_of_mem_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.two_le_card_gamma_of_mem_T

/--
info: 'AdaptiveBBridge.gamma_nonempty_of_mem_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.gamma_nonempty_of_mem_T

/--
info: 'AdaptiveBBridge.reach3Strict_eq_pow3_sdiff_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.reach3Strict_eq_pow3_sdiff_self

/--
info: 'AdaptiveBBridge.payoff_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.payoff_concave

/--
info: 'AdaptiveBBridge.concaveOn_payoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.concaveOn_payoff

/--
info: 'AdaptiveBBridge.payoff_half_eq_half_M3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.payoff_half_eq_half_M3

/--
info: 'AdaptiveBBridge.binaryRel_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.binaryRel_admissible

/--
info: 'AdaptiveBBridge.payoff_binary_eq_cfz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.payoff_binary_eq_cfz

/--
info: 'AdaptiveBBridge.exists_binary_ge_weighted_payoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.exists_binary_ge_weighted_payoff

/--
info: 'AdaptiveBBridge.minimax_iff_statementM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.minimax_iff_statementM

/--
info: 'AdaptiveBBridge.dualFlow_certifies_statementM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.dualFlow_certifies_statementM

/--
info: 'AdaptiveBBridge.statementM_implies_weighted_SNC3_and_CH3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.statementM_implies_weighted_SNC3_and_CH3

/--
info: 'AdaptiveBBridge.statementM_implies_unweighted_CH3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AdaptiveBBridge.statementM_implies_unweighted_CH3

end AxiomChecks
