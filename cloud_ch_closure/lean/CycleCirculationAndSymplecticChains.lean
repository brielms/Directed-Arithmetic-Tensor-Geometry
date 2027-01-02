/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Cycle Circulation, Weighted Harmonic Arcs, Symplectic Chains, and Asymmetric Endomorphisms

This self-contained pure-Mathlib Lean 4.35.0 module formalizes four unrestricted structural
theorems for Directed Arithmetic Tensor Geometry (DATG):

## Section 1: Acyclic Local-Sink/Source Obstruction & Exact Eulerian Circulation Bound
* `CycleCirculationAndSymplecticChains.acyclic_subset_has_sink_and_source`: every finite nonempty
  acyclic subset of a reflexive `C_3`-free relation has both a local sink and a local source.
* `CycleCirculationAndSymplecticChains.c3Free_le_three_acyclic`: every subset of size at most `3`
  in a reflexive `C_3`-free relation is acyclic.
* `CycleCirculationAndSymplecticChains.c3Free_directed_c4_chordless`: every directed `4`-cycle in
  a reflexive `C_3`-free relation has `4` pairwise distinct vertices and no diagonal chords.
* `CycleCirculationAndSymplecticChains.eulerian_circulation_payoff_bound`: exact Eulerian
  circulation upper bound for the fractional Eq. (12) payoff (`Theorem E2.2`).
* `CycleCirculationAndSymplecticChains.directed_cycle_certifies_statementM`: directed-cycle
  sufficiency criterion for Statement `(M)`.
* `CycleCirculationAndSymplecticChains.c4_alpha_half_refuted`: exact in-kernel refutation of the
  symmetric `(M_arc, 1/2)` bound on `C_4` with `w = ![3, 7, 1, 6]`.

## Section 2: Unrestricted Weighted Harmonic Arc Theorem
* `CycleCirculationAndSymplecticChains.weighted_harmonic_arc_exists`: for every finite nonempty
  sinkless digraph and strictly positive vertex weight `w`, there exists an arc `u → v` with
  `w(N⁺(u)) ≤ w(N⁻(v))` (`Theorem E3.1`).

## Section 3: All-`d` Symplectic Nested-Chain Theorems for Universal Coupled CFZ
* `CycleCirculationAndSymplecticChains.strictOut_subset_strictOut_symComp` and
  `CycleCirculationAndSymplecticChains.prefix_hall_dominance_all_d`: prefix Hall dominance for all
  `d` (`Lemma E1.0`).
* `CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_eq_neg_omegaT`,
  `CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_skew`, and
  `CycleCirculationAndSymplecticChains.symF_sharedE0_basepoint_commutant_zero`: shared-`E₀`
  left-right symplectic anti-symmetry, skew-symmetry, and basepoint commutant vanishing
  (`Theorem E1.3`).
* `CycleCirculationAndSymplecticChains.polyMul_assoc`,
  `CycleCirculationAndSymplecticChains.topTrace_polyMul_comm`,
  `CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_eq_neg_omegaT`, and
  `CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_skew`: truncated polynomial ring
  Frobenius top-degree trace cyclicity and exact left-right anti-symmetry (`Theorem E1.1`).

## Section 4: Unconditional Asymmetric Two-Relation Endomorphisms `E1`, `E2` & Saturated Collapse
* `CycleCirculationAndSymplecticChains.endomorphism_E1_isExtPair`: unconditional `E1` endomorphism
  `(R₁ · A, (R₂ · A) ∪ A²)` preserving compatible extensions (`Theorem C2.3`, part 1).
* `CycleCirculationAndSymplecticChains.endomorphism_E2_isExtPair`: unconditional `E2` endomorphism
  `(R₁ ∪ A, (R₂ · A) ∪ B')` without `C_3`-freeness (`Theorem C2.3`, part 2).
* `CycleCirculationAndSymplecticChains.saturated_c3Free_ext_singleton`: singleton collapse of
  `Ext(A, A²)` for every saturated reflexive `C_3`-free relation `A` (`Theorem C2.2`).
-/

namespace CycleCirculationAndSymplecticChains

open Finset
open scoped BigOperators

/-! ## Section 1: Acyclic Local-Sink/Source Obstruction & Exact Eulerian Circulation Bound -/

/-- A reflexive `C_3`-free binary relation on a vertex type `V`. -/
structure ReflexiveC3Free (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v, rel v v
  /-- `C_3`-freeness: every closed directed `3`-walk collapses to a single vertex. -/
  c3Free : ∀ u v w, rel u v → rel v w → rel w u → u = v ∧ v = w

section Section1Acyclic

variable {V : Type*}

/-- Antisymmetry for a reflexive `C_3`-free relation. -/
private lemma ReflexiveC3Free.antisymm (A : ReflexiveC3Free V) {u v : V}
    (huv : A.rel u v) (hvu : A.rel v u) : u = v :=
  (A.c3Free u v u huv hvu (A.refl u)).1

/-- Opposite (arc-reversed) reflexive `C_3`-free relation. -/
def ReflexiveC3Free.op (A : ReflexiveC3Free V) : ReflexiveC3Free V where
  rel u v := A.rel v u
  refl := A.refl
  c3Free u v w huv hvw hwu := by
    have h := A.c3Free u w v hwu hvw huv
    exact ⟨h.1.trans h.2, h.2.symm⟩

/-- A finite vertex subset `K` is acyclic in `A` if it contains no nonempty closed strict
directed walk. -/
def IsAcyclicSet (A : ReflexiveC3Free V) (K : Finset V) : Prop :=
  ¬ ∃ (m : ℕ) (_ : NeZero m) (c : Fin m → V),
      (∀ t : Fin m, c t ∈ K) ∧ ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))

private lemma isAcyclicSet_op {A : ReflexiveC3Free V} {K : Finset V}
    (hacyc : IsAcyclicSet A K) : IsAcyclicSet A.op K := by
  rintro ⟨m, hm, c, hcK, hc⟩
  apply hacyc
  refine ⟨m, hm, fun t => c (-t), fun t => hcK (-t), fun t => ?_⟩
  have hstep := hc (-(t + 1))
  have hidx : -(t + 1) + 1 = -t := by
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  rw [hidx] at hstep
  exact ⟨hstep.1.symm, hstep.2⟩

private lemma acyclic_subset_has_sink (A : ReflexiveC3Free V) (K : Finset V)
    (hK : K.Nonempty) (hacyc : IsAcyclicSet A K) :
    ∃ s ∈ K, ∀ v ∈ K, v ≠ s → ¬ A.rel s v := by
  by_contra hnosink
  push Not at hnosink
  have hstep : ∀ x : {x // x ∈ K}, ∃ y : {x // x ∈ K}, y.1 ≠ x.1 ∧ A.rel x.1 y.1 := by
    intro x
    rcases hnosink x.1 x.2 with ⟨y, hyK, hyne, hxy⟩
    exact ⟨⟨y, hyK⟩, hyne, hxy⟩
  choose f hfne hfrel using hstep
  rcases hK with ⟨x₀, hx₀⟩
  let seq : Fin (K.card + 1) → {x // x ∈ K} := fun i => f^[i.val] ⟨x₀, hx₀⟩
  have hcard : Fintype.card {x // x ∈ K} < Fintype.card (Fin (K.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_self K.card
  rcases Fintype.exists_ne_map_eq_of_card_lt seq hcard with ⟨i, j, hij, hseq⟩
  have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  have hex : ∃ a b : ℕ, a < b ∧ f^[a] ⟨x₀, hx₀⟩ = f^[b] ⟨x₀, hx₀⟩ := by
    rcases hlt_or with h | h
    · exact ⟨i.val, j.val, h, hseq⟩
    · exact ⟨j.val, i.val, h, hseq.symm⟩
  rcases hex with ⟨a, b, hab, hfab⟩
  let m : ℕ := b - a
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hab
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let c : Fin m → V := fun t => (f^[a + t.val] ⟨x₀, hx₀⟩).1
  apply hacyc
  refine ⟨m, inferInstance, c, fun t => (f^[a + t.val] ⟨x₀, hx₀⟩).2, fun t => ?_⟩
  have hnext : f^[a + (t + 1).val] ⟨x₀, hx₀⟩ = f (f^[a + t.val] ⟨x₀, hx₀⟩) := by
    by_cases hlast : t.val + 1 < m
    · have hval : (t + 1).val = t.val + 1 := by
        change (t.val + 1 % m) % m = t.val + 1
        have hm2 : 1 < m := by omega
        rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hlast]
      rw [hval, ← Nat.add_assoc, Function.iterate_succ_apply']
    · have htval : t.val + 1 = m := by omega
      have hval : (t + 1).val = 0 := by
        change (t.val + 1 % m) % m = 0
        by_cases hm1 : m = 1
        · have := Nat.mod_lt (t.val + 1 % m) hm_pos
          omega
        · have hm2 : 1 < m := by omega
          rw [Nat.mod_eq_of_lt hm2, htval, Nat.mod_self]
      rw [hval, Nat.add_zero, hfab]
      have habm : b = a + t.val + 1 := by omega
      rw [habm, Function.iterate_succ_apply']
  have hne := hfne (f^[a + t.val] ⟨x₀, hx₀⟩)
  have hrel := hfrel (f^[a + t.val] ⟨x₀, hx₀⟩)
  change (f^[a + t.val] ⟨x₀, hx₀⟩).1 ≠ (f^[a + (t + 1).val] ⟨x₀, hx₀⟩).1 ∧
    A.rel (f^[a + t.val] ⟨x₀, hx₀⟩).1 (f^[a + (t + 1).val] ⟨x₀, hx₀⟩).1
  rw [hnext]
  exact ⟨hne.symm, hrel⟩

/-- Every finite nonempty acyclic subset of a reflexive `C_3`-free relation has both a local sink
and a local source. -/
theorem acyclic_subset_has_sink_and_source (A : ReflexiveC3Free V) (K : Finset V)
    (hK : K.Nonempty) (hacyc : IsAcyclicSet A K) :
    (∃ s ∈ K, ∀ v ∈ K, v ≠ s → ¬ A.rel s v) ∧
      (∃ r ∈ K, ∀ u ∈ K, u ≠ r → ¬ A.rel u r) :=
  ⟨acyclic_subset_has_sink A K hK hacyc,
    acyclic_subset_has_sink A.op K hK (isAcyclicSet_op hacyc)⟩

/-- Every subset of size at most `3` in a reflexive `C_3`-free relation is acyclic. -/
theorem c3Free_le_three_acyclic (A : ReflexiveC3Free V) (K : Finset V) (hcard : K.card ≤ 3) :
    IsAcyclicSet A K := by
  classical
  intro hcyc
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ (_ : NeZero m) (c : Fin m → V),
      (∀ t : Fin m, c t ∈ K) ∧ ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1)) := by
    rcases hcyc with ⟨m, hm, c, hcK, hc⟩
    exact ⟨m, Nat.pos_of_ne_zero hm.out, hm, c, hcK, hc⟩
  obtain ⟨m, hm_pos, hm_nz, c, hcK, hc, hmin⟩ :
      ∃ m : ℕ, 0 < m ∧ ∃ (_ : NeZero m) (c : Fin m → V),
        (∀ t : Fin m, c t ∈ K) ∧
        (∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))) ∧
        (∀ m' : ℕ, m' < m →
          ¬ (0 < m' ∧ ∃ (_ : NeZero m') (c' : Fin m' → V),
            (∀ t : Fin m', c' t ∈ K) ∧
            ∀ t : Fin m', c' t ≠ c' (t + 1) ∧ A.rel (c' t) (c' (t + 1)))) := by
    rcases Nat.find_spec hex with ⟨hpos, hnz, c, hcK, hc⟩
    exact ⟨Nat.find hex, hpos, hnz, c, hcK, hc, fun m' hm' => Nat.find_min hex hm'⟩
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    have hlt_or : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hpair : ∃ p q : Fin m, p.val < q.val ∧ c p = c q := by
      rcases hlt_or with h | h
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, h, hab.symm⟩
    rcases hpair with ⟨p, q, hpq, hcpq⟩
    let m' : ℕ := q.val - p.val
    have hm'_pos : 0 < m' := Nat.sub_pos_of_lt hpq
    have hm'_lt : m' < m := by omega
    have : NeZero m' := ⟨Nat.ne_of_gt hm'_pos⟩
    let c' : Fin m' → V := fun t => c ⟨p.val + t.val, by omega⟩
    apply hmin m' hm'_lt
    refine ⟨hm'_pos, inferInstance, c', fun t => hcK _, fun t => ?_⟩
    have hidx_eq : c' (t + 1) = c (⟨p.val + t.val, by omega⟩ + 1) := by
      have hm2 : 1 < m := by omega
      have hsucc : (⟨p.val + t.val, by omega⟩ + (1 : Fin m)).val = p.val + t.val + 1 := by
        change (p.val + t.val + 1 % m) % m = p.val + t.val + 1
        rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : t.val + 1 < m'
      · have hval : (t + 1).val = t.val + 1 := by
          change (t.val + 1 % m') % m' = t.val + 1
          have hm'2 : 1 < m' := by omega
          rw [Nat.mod_eq_of_lt hm'2, Nat.mod_eq_of_lt hlast]
        dsimp only [c']
        congr 1
        apply Fin.ext
        dsimp only
        omega
      · have htval : t.val + 1 = m' := by omega
        have hval : (t + 1).val = 0 := by
          change (t.val + 1 % m') % m' = 0
          by_cases hm'1 : m' = 1
          · have := Nat.mod_lt (t.val + 1 % m') hm'_pos
            omega
          · have hm'2 : 1 < m' := by omega
            rw [Nat.mod_eq_of_lt hm'2, htval, Nat.mod_self]
        dsimp only [c']
        have hp_eq : (⟨p.val + (t + 1).val, by omega⟩ : Fin m) = p := by
          apply Fin.ext
          simp [hval]
        have hq_eq : (⟨p.val + t.val, by omega⟩ + (1 : Fin m)) = q := by
          apply Fin.ext
          rw [hsucc]
          omega
        rw [hp_eq, hq_eq, hcpq]
    rw [hidx_eq]
    exact hc ⟨p.val + t.val, by omega⟩
  have hm4 : 4 ≤ m := by
    by_contra hm_lt4
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h0 := (hc 0).1
      have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
      rw [h01] at h0
      exact h0 rfl
    · have h0 := hc 0
      have h1 := hc 1
      have h01 : (0 : Fin 2) + 1 = 1 := Fin.ext (by change (0 % 2 + 1 % 2) % 2 = 1 % 2; decide)
      have h10 : (1 : Fin 2) + 1 = 0 := Fin.ext (by change (1 % 2 + 1 % 2) % 2 = 0 % 2; decide)
      rw [h01] at h0
      rw [h10] at h1
      exact h0.1 (A.antisymm h0.2 h1.2)
    · have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      have h01 : (0 : Fin 3) + 1 = 1 := Fin.ext (by change (0 % 3 + 1 % 3) % 3 = 1 % 3; decide)
      have h12 : (1 : Fin 3) + 1 = 2 := Fin.ext (by change (1 % 3 + 1 % 3) % 3 = 2 % 3; decide)
      have h20 : (2 : Fin 3) + 1 = 0 := Fin.ext (by change (2 % 3 + 1 % 3) % 3 = 0 % 3; decide)
      rw [h01] at h0
      rw [h12] at h1
      rw [h20] at h2
      exact h0.1 (A.c3Free (c 0) (c 1) (c 2) h0.2 h1.2 h2.2).1
  have hsub : (Finset.univ : Finset (Fin m)).image c ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hcK t
  have himg_card : ((Finset.univ : Finset (Fin m)).image c).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hle : m ≤ K.card := by
    rw [← himg_card]
    exact Finset.card_le_card hsub
  omega

/-- Every directed `4`-cycle in a reflexive `C_3`-free relation has `4` pairwise distinct vertices
and no diagonal chords. -/
theorem c3Free_directed_c4_chordless (A : ReflexiveC3Free V) {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁ ∧ A.rel v₀ v₁) (h12 : v₁ ≠ v₂ ∧ A.rel v₁ v₂)
    (h23 : v₂ ≠ v₃ ∧ A.rel v₂ v₃) (h30 : v₃ ≠ v₀ ∧ A.rel v₃ v₀) :
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      ¬ A.rel v₀ v₂ ∧ ¬ A.rel v₂ v₀ ∧ ¬ A.rel v₁ v₃ ∧ ¬ A.rel v₃ v₁ := by
  have hna02 : ¬ A.rel v₀ v₂ := fun h02 =>
    h23.1 (A.c3Free v₀ v₂ v₃ h02 h23.2 h30.2).2
  have hna20 : ¬ A.rel v₂ v₀ := fun h20 =>
    h01.1 (A.c3Free v₀ v₁ v₂ h01.2 h12.2 h20).1
  have hna13 : ¬ A.rel v₁ v₃ := fun h13 =>
    h30.1 (A.c3Free v₁ v₃ v₀ h13 h30.2 h01.2).2
  have hna31 : ¬ A.rel v₃ v₁ := fun h31 =>
    h12.1 (A.c3Free v₁ v₂ v₃ h12.2 h23.2 h31).1
  have hne02 : v₀ ≠ v₂ := fun h => hna02 (h ▸ A.refl v₀)
  have hne13 : v₁ ≠ v₃ := fun h => hna13 (h ▸ A.refl v₁)
  exact ⟨h01.1, hne02, h30.1.symm, h12.1, hne13, h23.1, hna02, hna20, hna13, hna31⟩

end Section1Acyclic

section Section1Circulation

variable {V : Type*} [Fintype V] [DecidableEq V]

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

open Classical in
/-- Two-sided covering `S`-edge set `Γ_{i,k}` for `k ∈ T_i`. -/
noncomputable def Gamma (A : ReflexiveC3Free V) (i k : V) : Finset (V × V) :=
  ((S A i).filter (fun j => A.rel j k)).image (fun j => (i, j)) ∪
    ((N A i).filter (fun j => k ∈ S A j)).image (fun j => (j, k))

/-- Concave piecewise-linear fractional row payoff of Eq. (12). -/
noncomputable def payoff (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)

/-- Statement `(M)`: for every fractional `z ∈ [0, 1]^{V×V}`, some vertex has nonpositive payoff. -/
def StatementM (A : ReflexiveC3Free V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∃ i, payoff A w z i ≤ 0

private lemma mem_N {A : ReflexiveC3Free V} {i j : V} :
    j ∈ N A i ↔ j ≠ i ∧ A.rel i j := by
  simp [N]

private lemma mem_gamma_of_mem_N_mem_S {A : ReflexiveC3Free V} {u v j : V}
    (hv : v ∈ N A u) (hj : j ∈ S A v) : (v, j) ∈ Gamma A u j := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hj⟩, rfl⟩

private lemma payoff_eq_sub_sub (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) :
    payoff A w z i =
      (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j * (1 - z (i, j))) -
        ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0) := by
  have hS :
      ∑ j ∈ S A i, w j * (1 - z (i, j)) =
        (∑ j ∈ S A i, w j) - ∑ j ∈ S A i, w j * z (i, j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold payoff
  linarith

/-- **Theorem E2.2 (Exact Eulerian Circulation Payoff Bound):**
For any reflexive `C_3`-free `A`, nonnegative weight `w`, nonnegative strict-arc circulation `f`
with vertex flow `λ(u) = ∑ v, f u v = ∑ v, f v u`, and any fractional `z ∈ [0, 1]^{V×V}`,
`∑ u, λ(u) * payoff A w z u ≤ ∑ u, ∑ v, f u v * (w(N_u) - w(S_v ∩ T_u))`. -/
theorem eulerian_circulation_payoff_bound (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (f : V → V → ℝ) (hf_nonneg : ∀ u v, 0 ≤ f u v)
    (hf_supp : ∀ u v, f u v ≠ 0 → u ≠ v ∧ A.rel u v)
    (hf_cons : ∀ u, ∑ v, f u v = ∑ v, f v u)
    (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    ∑ u, (∑ v, f u v) * payoff A w z u ≤
      ∑ u, ∑ v, f u v * ((∑ j ∈ N A u, w j) - ∑ j ∈ S A v ∩ T A u, w j) := by
  let M : V → V → ℝ := fun u k =>
    if h : (Gamma A u k).Nonempty then (Gamma A u k).sup' h z else 0
  have hLHS :
      ∑ u, (∑ v, f u v) * payoff A w z u =
        ∑ u, ∑ v, f u v *
          ((∑ j ∈ N A u, w j) - (∑ j ∈ S A v, w j * (1 - z (v, j))) -
            ∑ k ∈ T A u, w k * M u k) := by
    have hsplit :
        ∑ u, (∑ v, f u v) * payoff A w z u =
          (∑ u, (∑ v, f u v) * ∑ j ∈ N A u, w j) -
          (∑ u, (∑ v, f u v) * ∑ j ∈ S A u, w j * (1 - z (u, j))) -
          (∑ u, (∑ v, f u v) * ∑ k ∈ T A u, w k * M u k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [payoff_eq_sub_sub]
      dsimp only [M]
      ring
    have h1 :
        (∑ u, (∑ v, f u v) * ∑ j ∈ N A u, w j) =
          ∑ u, ∑ v, f u v * ∑ j ∈ N A u, w j := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    have h2 :
        (∑ v, (∑ u, f v u) * ∑ j ∈ S A v, w j * (1 - z (v, j))) =
          ∑ u, ∑ v, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
      calc
        ∑ v, (∑ u, f v u) * ∑ j ∈ S A v, w j * (1 - z (v, j))
            = ∑ v, (∑ u, f u v) * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [hf_cons v]
        _ = ∑ v, ∑ u, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
        _ = ∑ u, ∑ v, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := Finset.sum_comm
    have h3 :
        (∑ u, (∑ v, f u v) * ∑ k ∈ T A u, w k * M u k) =
          ∑ u, ∑ v, f u v * ∑ k ∈ T A u, w k * M u k := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    rw [hsplit, h1, h2, h3]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hLHS]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases hf0 : f u v = 0
  · simp [hf0]
  · have hstep := hf_supp u v hf0
    have hvN : v ∈ N A u := mem_N.mpr ⟨hstep.1.symm, hstep.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (hf_nonneg u v)
    have hS_sub :
        ∑ j ∈ S A v ∩ T A u, w j * (1 - z (v, j)) ≤
          ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun j _ _ => ?_
      exact mul_nonneg (hw j) (sub_nonneg.mpr (hz (v, j)).2)
    have hM_nonneg : ∀ k : V, 0 ≤ M u k := by
      intro k
      dsimp only [M]
      split_ifs with hne
      · rcases hne with ⟨e, he⟩
        exact le_trans (hz e).1 (Finset.le_sup' z he)
      · exact le_rfl
    have hT_sub :
        ∑ k ∈ S A v ∩ T A u, w k * M u k ≤ ∑ k ∈ T A u, w k * M u k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => ?_
      exact mul_nonneg (hw k) (hM_nonneg k)
    have hz_le_M :
        ∑ j ∈ S A v ∩ T A u, w j * z (v, j) ≤ ∑ j ∈ S A v ∩ T A u, w j * M u j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjS : j ∈ S A v := (Finset.mem_inter.mp hj).1
      have hmem : (v, j) ∈ Gamma A u j := mem_gamma_of_mem_N_mem_S hvN hjS
      have hne : (Gamma A u j).Nonempty := ⟨(v, j), hmem⟩
      refine mul_le_mul_of_nonneg_left ?_ (hw j)
      dsimp only [M]
      simp only [hne, ↓reduceDIte]
      exact Finset.le_sup' z hmem
    have hsum_eq :
        ∑ j ∈ S A v ∩ T A u, w j =
          (∑ j ∈ S A v ∩ T A u, w j * (1 - z (v, j))) +
            ∑ j ∈ S A v ∩ T A u, w j * z (v, j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith

/-- Any nonempty directed cycle (or closed directed walk) whose circulation upper bound is
nonpositive certifies Statement `(M)`. -/
theorem directed_cycle_certifies_statementM (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {m : ℕ} [NeZero m] (c : Fin m → V)
    (hc : ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1)))
    (hbound : ∑ t : Fin m,
        ((∑ j ∈ N A (c t), w j) - ∑ j ∈ S A (c (t + 1)) ∩ T A (c t), w j) ≤ 0) :
    StatementM A w := by
  intro z hz
  let f : V → V → ℝ := fun u v =>
    ∑ t : Fin m, if c t = u ∧ c (t + 1) = v then (1 : ℝ) else 0
  have hf_nonneg : ∀ u v, 0 ≤ f u v := fun u v =>
    Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
  have hf_supp : ∀ u v, f u v ≠ 0 → u ≠ v ∧ A.rel u v := by
    intro u v hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨t, _, ht⟩
    split_ifs at ht with h
    · rcases h with ⟨rfl, rfl⟩
      exact hc t
    · exact (ht rfl).elim
  have hout : ∀ u : V, ∑ v, f u v = ∑ t : Fin m, if c t = u then (1 : ℝ) else 0 := by
    intro u
    dsimp only [f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hct : c t = u
    · simp [hct]
    · simp [hct]
  have hin : ∀ u : V, ∑ v, f v u = ∑ t : Fin m, if c (t + 1) = u then (1 : ℝ) else 0 := by
    intro u
    dsimp only [f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hct : c (t + 1) = u
    · simp [hct]
    · simp [hct]
  have hf_cons : ∀ u, ∑ v, f u v = ∑ v, f v u := by
    intro u
    rw [hout u, hin u]
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin m))
      (fun t : Fin m => if c t = u then (1 : ℝ) else 0)).symm
  have hcirc := eulerian_circulation_payoff_bound A w hw f hf_nonneg hf_supp hf_cons z hz
  have hLHS : ∑ u, (∑ v, f u v) * payoff A w z u = ∑ t : Fin m, payoff A w z (c t) := by
    calc
      ∑ u, (∑ v, f u v) * payoff A w z u
          = ∑ u, (∑ t : Fin m, if c t = u then (1 : ℝ) else 0) * payoff A w z u := by
              refine Finset.sum_congr rfl fun u _ => by rw [hout u]
      _ = ∑ u, ∑ t : Fin m, (if c t = u then (1 : ℝ) else 0) * payoff A w z u := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin m, ∑ u, (if c t = u then (1 : ℝ) else 0) * payoff A w z u := Finset.sum_comm
      _ = ∑ t : Fin m, payoff A w z (c t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp
  have hRHS :
      ∑ u, ∑ v, f u v * ((∑ j ∈ N A u, w j) - ∑ j ∈ S A v ∩ T A u, w j) =
        ∑ t : Fin m, ((∑ j ∈ N A (c t), w j) - ∑ j ∈ S A (c (t + 1)) ∩ T A (c t), w j) := by
    let g : V → V → ℝ := fun u v =>
      (∑ j ∈ N A u, w j) - ∑ j ∈ S A v ∩ T A u, w j
    change ∑ u, ∑ v, f u v * g u v = ∑ t : Fin m, g (c t) (c (t + 1))
    calc
      ∑ u, ∑ v, f u v * g u v
          = ∑ u, ∑ v, ∑ t : Fin m,
              (if c t = u ∧ c (t + 1) = v then (1 : ℝ) else 0) * g u v := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                exact Finset.sum_mul _ _ _
      _ = ∑ u, ∑ t : Fin m, ∑ v,
            (if c t = u ∧ c (t + 1) = v then (1 : ℝ) else 0) * g u v := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ t : Fin m, ∑ u, ∑ v,
            (if c t = u ∧ c (t + 1) = v then (1 : ℝ) else 0) * g u v := Finset.sum_comm
      _ = ∑ t : Fin m, g (c t) (c (t + 1)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hinner :
                ∀ u : V,
                  (∑ v, (if c t = u ∧ c (t + 1) = v then (1 : ℝ) else 0) * g u v) =
                    if c t = u then g u (c (t + 1)) else 0 := by
              intro u
              by_cases hct : c t = u
              · simp [hct]
              · simp [hct]
            simp_rw [hinner]
            simp
  rw [hLHS, hRHS] at hcirc
  have hsum_le : ∑ t : Fin m, payoff A w z (c t) ≤ 0 := le_trans hcirc hbound
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ t : Fin m, payoff A w z (c t) :=
    Finset.sum_pos (fun t _ => hall (c t)) Finset.univ_nonempty
  linarith

end Section1Circulation

section Section1C4Refutation

/-- Reflexive directed `4`-cycle `C_4` on `Fin 4`. -/
def c4Rel : ReflexiveC3Free (Fin 4) where
  rel u v := u = v ∨ v = u + 1
  refl _ := Or.inl rfl
  c3Free := by decide

/-- Explicit positive weight vector `w = ![3, 7, 1, 6]` on `C_4` refuting symmetric
`(M_arc, 1/2)`. -/
def c4RefutationWeight : Fin 4 → ℝ := ![3, 7, 1, 6]

private lemma c4Rel_N (i : Fin 4) : N c4Rel i = {i + 1} := by
  ext j
  rw [mem_N, Finset.mem_singleton]
  change (j ≠ i ∧ (i = j ∨ j = i + 1)) ↔ j = i + 1
  fin_cases i <;> fin_cases j <;> decide

private lemma c4Rel_S (i : Fin 4) : S c4Rel i = {i + 2} := by
  ext j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c4Rel_N,
    exists_eq_left]
  change (j ≠ i ∧ ¬ (i = j ∨ j = i + 1) ∧ (i + 1 = j ∨ j = i + 1 + 1)) ↔ j = i + 2
  fin_cases i <;> fin_cases j <;> decide

private lemma c4Rel_T (i : Fin 4) : T c4Rel i = {i + 3} := by
  ext k
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c4Rel_N,
    c4Rel_S, exists_eq_left]
  change (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2 ∧ (i + 2 = k ∨ k = i + 2 + 1)) ↔ k = i + 3
  fin_cases i <;> fin_cases k <;> decide

private lemma c4Rel_Gamma (i : Fin 4) :
    Gamma c4Rel i (i + 3) = {(i, i + 2), (i + 1, i + 3)} := by
  ext p
  rcases p with ⟨a, b⟩
  simp only [Gamma, Finset.mem_union, Finset.mem_image, Finset.mem_filter, c4Rel_N, c4Rel_S,
    Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq]
  change ((∃ j, (j = i + 2 ∧ (j = i + 3 ∨ i + 3 = j + 1)) ∧ i = a ∧ j = b) ∨
      ∃ j, (j = i + 1 ∧ i + 3 = j + 2) ∧ j = a ∧ i + 3 = b) ↔
    (a = i ∧ b = i + 2) ∨ (a = i + 1 ∧ b = i + 3)
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide

private lemma c4Rel_payoff_eq (w : Fin 4 → ℝ) (z : Fin 4 × Fin 4 → ℝ) (i : Fin 4) :
    payoff c4Rel w z i =
      w (i + 1) - w (i + 2) + w (i + 2) * z (i, i + 2) -
        w (i + 3) * max (z (i, i + 2)) (z (i + 1, i + 3)) := by
  unfold payoff
  rw [c4Rel_N, c4Rel_S, c4Rel_T, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, c4Rel_Gamma]
  have hne : ({(i, i + 2), (i + 1, i + 3)} : Finset (Fin 4 × Fin 4)).Nonempty :=
    Finset.insert_nonempty _ _
  simp only [hne, ↓reduceDIte]
  rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]

/-- Exact in-kernel refutation of the symmetric `(M_arc, 1/2)` arc-average bound:
on `C_4` with `w = ![3, 7, 1, 6]`, for every strict arc `u → v` there exists `z ∈ [0, 1]^{V×V}`
with `payoff C_4 w z u + payoff C_4 w z v ≥ 1 > 0`. -/
theorem c4_alpha_half_refuted :
    ∀ u v : Fin 4, u ≠ v → c4Rel.rel u v →
      ∃ z : Fin 4 × Fin 4 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧
        1 ≤ payoff c4Rel c4RefutationWeight z u + payoff c4Rel c4RefutationWeight z v := by
  intro u v hne huv
  have hsucc : v = u + 1 := by
    rcases huv with rfl | h
    · exact (hne rfl).elim
    · exact h
  subst hsucc
  fin_cases u
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [c4Rel_payoff_eq, c4Rel_payoff_eq]
    simp only [c4RefutationWeight]
    norm_num
  · refine ⟨fun e => if e = (1, 3) then 1 else 0,
      fun e => by dsimp only; split_ifs <;> constructor <;> norm_num, ?_⟩
    rw [c4Rel_payoff_eq, c4Rel_payoff_eq]
    simp only [c4RefutationWeight]
    norm_num
  · refine ⟨fun e => if e = (2, 0) ∨ e = (3, 1) then 1 else 0,
      fun e => by dsimp only; split_ifs <;> constructor <;> norm_num, ?_⟩
    rw [c4Rel_payoff_eq, c4Rel_payoff_eq]
    simp only [c4RefutationWeight]
    norm_num
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [c4Rel_payoff_eq, c4Rel_payoff_eq]
    simp only [c4RefutationWeight]
    norm_num

end Section1C4Refutation

/-! ## Section 2: Unrestricted Weighted Harmonic Arc Theorem (Theorem E3.1) -/

section Section2HarmonicArc

open Classical in
/-- **Theorem E3.1 (Unrestricted Weighted Harmonic Arc Theorem):**
For every finite nonempty sinkless directed graph `(V, E)` and every strictly positive weight
`w : V → ℝ`, there exists an arc `(u, v)` with `w(N⁺(u)) ≤ w(N⁻(v))`. -/
theorem weighted_harmonic_arc_exists {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop)
    (hsinkless : ∀ u : V, (Finset.univ.filter (fun v => E u v)).Nonempty)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    ∃ u v : V, E u v ∧
      (∑ x ∈ Finset.univ.filter (fun x => E u x), w x) ≤
        ∑ x ∈ Finset.univ.filter (fun x => E x v), w x := by
  let outW : V → ℝ := fun u => ∑ x ∈ Finset.univ.filter (fun x => E u x), w x
  let inW : V → ℝ := fun v => ∑ x ∈ Finset.univ.filter (fun x => E x v), w x
  have hout_pos : ∀ u : V, 0 < outW u := fun u =>
    Finset.sum_pos (fun x _ => hw x) (hsinkless u)
  have hsum_out :
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => E u v), w u * w v / outW u =
        ∑ u : V, w u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfactor :
        ∑ v ∈ Finset.univ.filter (fun v => E u v), w u * w v / outW u =
          w u / outW u * outW u := by
      dsimp only [outW]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hfactor, div_mul_cancel₀ _ (ne_of_gt (hout_pos u))]
  have hsum_in_le :
      ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => E u v), w u * w v / inW v ≤
        ∑ v : V, w v := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hne : (Finset.univ.filter (fun u => E u v)).Nonempty
    · have hin_pos : 0 < inW v := Finset.sum_pos (fun x _ => hw x) hne
      have hfactor :
          ∑ u ∈ Finset.univ.filter (fun u => E u v), w u * w v / inW v =
            w v / inW v * inW v := by
        dsimp only [inW]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      rw [hfactor, div_mul_cancel₀ _ (ne_of_gt hin_pos)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact le_of_lt (hw v)
  have hswap :
      (∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => E u v), w u * w v / inW v) =
        ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => E u v), w u * w v / inW v := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  by_contra hno
  push Not at hno
  have hstrict :
      (∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => E u v), w u * w v / outW u) <
        ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => E u v), w u * w v / inW v := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => ?_
    refine Finset.sum_lt_sum_of_nonempty (hsinkless u) fun v hv => ?_
    have huv : E u v := (Finset.mem_filter.mp hv).2
    have hin_pos : 0 < inW v :=
      Finset.sum_pos (fun x _ => hw x) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩⟩
    exact div_lt_div_of_pos_left (mul_pos (hw u) (hw v)) hin_pos (hno u v huv)
  rw [hsum_out, hswap] at hstrict
  exact not_lt_of_ge hsum_in_le hstrict

end Section2HarmonicArc

/-! ## Section 3: All-`d` Symplectic Nested-Chain Theorems (E1.0, E1.1, E1.3) -/

section Section3SymplecticChains

open Classical in
/-- Strict out-neighborhood `R°(i) = {j ≠ i | R i j}` of a relation `R`. -/
noncomputable def strictOut {V : Type*} [Fintype V] (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

/-- Symmetrized composition `A B ∪ B A` of two relations. -/
def symComp {V : Type*} (A B : V → V → Prop) (u v : V) : Prop :=
  (∃ x, A u x ∧ B x v) ∨ (∃ x, B u x ∧ A x v)

/-- For any reflexive relation `A` and any relation `B`, `B°(i) ⊆ (A B ∪ B A)°(i)`. -/
theorem strictOut_subset_strictOut_symComp {V : Type*} [Fintype V]
    (A B : V → V → Prop) (hA : ∀ v, A v v) (i : V) :
    strictOut B i ⊆ strictOut (symComp A B) i := by
  classical
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨_, hji, hBij⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, Or.inl ⟨i, hA i, hBij⟩⟩

/-- **Lemma E1.0 (Prefix Hall Dominance for All `d`):**
For any finite vertex type `V`, reflexive `A`, and `d` relations `B_0, …, B_{d-1}` with
`C_m = A B_m ∪ B_m A`, global strict excess `d |A°(i)| + ∑_m |B_m°(i)| > ∑_m |C_m°(i)|` implies
strict excess on every subset `I ⊆ Fin d`. -/
theorem prefix_hall_dominance_all_d {V : Type*} [Fintype V]
    (A : V → V → Prop) (hA : ∀ v, A v v) {d : ℕ} (B : Fin d → V → V → Prop) (i : V)
    (hexcess : ∑ m : Fin d, (strictOut (symComp A (B m)) i).card <
      d * (strictOut A i).card + ∑ m : Fin d, (strictOut (B m) i).card)
    (I : Finset (Fin d)) :
    ∑ m ∈ I, (strictOut (symComp A (B m)) i).card <
      d * (strictOut A i).card + ∑ m ∈ I, (strictOut (B m) i).card := by
  have hle_compl :
      ∑ m ∈ Iᶜ, (strictOut (B m) i).card ≤
        ∑ m ∈ Iᶜ, (strictOut (symComp A (B m)) i).card :=
    Finset.sum_le_sum fun m _ =>
      Finset.card_le_card (strictOut_subset_strictOut_symComp A (B m) hA i)
  have hsplitB :
      (∑ m ∈ I, (strictOut (B m) i).card) + ∑ m ∈ Iᶜ, (strictOut (B m) i).card =
        ∑ m : Fin d, (strictOut (B m) i).card :=
    Finset.sum_add_sum_compl I (fun m => (strictOut (B m) i).card)
  have hsplitC :
      (∑ m ∈ I, (strictOut (symComp A (B m)) i).card) +
          ∑ m ∈ Iᶜ, (strictOut (symComp A (B m)) i).card =
        ∑ m : Fin d, (strictOut (symComp A (B m)) i).card :=
    Finset.sum_add_sum_compl I (fun m => (strictOut (symComp A (B m)) i).card)
  omega

/-- Left-action symplectic bilinear form `ω_L(U, V)` for shared `E₀` and channel matrices `F`. -/
def omegaL {K : Type*} [CommRing K] {d n : ℕ}
    (E₀ : Matrix (Fin n) (Fin n) K) (F : Fin d → Fin d → Matrix (Fin n) (Fin n) K)
    (U V : Fin d → Matrix (Fin n) (Fin n) K) : K :=
  ∑ a : Fin d, ∑ b : Fin d,
    Matrix.trace (U a * E₀ * V b * F a b - U a * F a b * V b * E₀)

/-- Right/transposed-action symplectic bilinear form `ω_T(U, V)` for shared `E₀` and `F`. -/
def omegaT {K : Type*} [CommRing K] {d n : ℕ}
    (E₀ : Matrix (Fin n) (Fin n) K) (F : Fin d → Fin d → Matrix (Fin n) (Fin n) K)
    (U V : Fin d → Matrix (Fin n) (Fin n) K) : K :=
  ∑ a : Fin d, ∑ b : Fin d,
    Matrix.trace (E₀ * U a * F a b * V b - F a b * U a * E₀ * V b)

/-- **Theorem E1.3 (Shared-`E₀` Exact Left-Right Anti-Symmetry):**
Over any commutative ring `K`, `ω_L(U, V) = - ω_T(U, V)` identically for all `E₀, F, U, V`. -/
theorem symF_sharedE0_omegaL_eq_neg_omegaT {K : Type*} [CommRing K] {d n : ℕ}
    (E₀ : Matrix (Fin n) (Fin n) K) (F : Fin d → Fin d → Matrix (Fin n) (Fin n) K)
    (U V : Fin d → Matrix (Fin n) (Fin n) K) :
    omegaL E₀ F U V = - omegaT E₀ F U V := by
  unfold omegaL omegaT
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (U a * E₀ * V b * F a b) = Matrix.trace (F a b * U a * E₀ * V b) := by
    rw [Matrix.trace_mul_comm (U a * E₀ * V b) (F a b)]
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (U a * F a b * V b * E₀) = Matrix.trace (E₀ * U a * F a b * V b) := by
    rw [Matrix.trace_mul_comm (U a * F a b * V b) E₀]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- **Theorem E1.3 (Skew-Symmetry of `ω_L` under Symmetric `F`):**
When `F a b = F b a`, the bilinear form `ω_L` is skew-symmetric: `ω_L(U, V) = - ω_L(V, U)`. -/
theorem symF_sharedE0_omegaL_skew {K : Type*} [CommRing K] {d n : ℕ}
    (E₀ : Matrix (Fin n) (Fin n) K) (F : Fin d → Fin d → Matrix (Fin n) (Fin n) K)
    (hF : ∀ a b, F a b = F b a)
    (U V : Fin d → Matrix (Fin n) (Fin n) K) :
    omegaL E₀ F U V = - omegaL E₀ F V U := by
  unfold omegaL
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hF b a, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (U b * E₀ * V a * F a b) = Matrix.trace (V a * F a b * U b * E₀) := by
    calc
      Matrix.trace (U b * E₀ * V a * F a b)
          = Matrix.trace ((U b * E₀) * (V a * F a b)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((V a * F a b) * (U b * E₀)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (V a * F a b * U b * E₀) := by simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (U b * F a b * V a * E₀) = Matrix.trace (V a * E₀ * U b * F a b) := by
    calc
      Matrix.trace (U b * F a b * V a * E₀)
          = Matrix.trace ((U b * F a b) * (V a * E₀)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((V a * E₀) * (U b * F a b)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (V a * E₀ * U b * F a b) := by simp only [Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- **Theorem E1.3 (Basepoint Commutant Vanishing at `E₀ = 1`):**
For any symmetric channel family `F a b = F b a`, the diagonal-channel symplectic bracket at
`E₀ = 1` vanishes identically for every `(a, b)`. -/
theorem symF_sharedE0_basepoint_commutant_zero {K : Type*} [CommRing K] {d n : ℕ}
    (F : Fin d → Fin d → Matrix (Fin n) (Fin n) K) (hF : ∀ a b, F a b = F b a) (a b : Fin d) :
    ∑ j : Fin d,
      ((if a = j then (1 : Matrix (Fin n) (Fin n) K) else 0) * F b j -
        F a j * (if b = j then (1 : Matrix (Fin n) (Fin n) K) else 0)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 :
      ∑ j : Fin d, (if a = j then (1 : Matrix (Fin n) (Fin n) K) else 0) * F b j = F b a := by
    simp
  have h2 :
      ∑ j : Fin d, F a j * (if b = j then (1 : Matrix (Fin n) (Fin n) K) else 0) = F a b := by
    simp
  rw [h1, h2, hF b a, sub_self]

/-- Truncated polynomial multiplication on `Mat_n(K[ε]/(ε^d))`. -/
def polyMul {K : Type*} [CommRing K] {d n : ℕ}
    (X Y : Fin d → Matrix (Fin n) (Fin n) K) : Fin d → Matrix (Fin n) (Fin n) K :=
  fun k =>
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin d × Fin d => p.1.val + p.2.val = k.val),
      X p.1 * Y p.2

/-- Top-degree Frobenius trace functional `Z ↦ Tr(Z_{d-1})` on `Mat_n(K[ε]/(ε^d))`. -/
def topTrace {K : Type*} [CommRing K] {d n : ℕ} (hd : 1 ≤ d)
    (Z : Fin d → Matrix (Fin n) (Fin n) K) : K :=
  Matrix.trace (Z ⟨d - 1, by omega⟩)

private lemma polyMul_eq_sum_ite {K : Type*} [CommRing K] {d n : ℕ}
    (X Y : Fin d → Matrix (Fin n) (Fin n) K) (k : Fin d) :
    polyMul X Y k =
      ∑ a : Fin d, ∑ b : Fin d, if a.val + b.val = k.val then X a * Y b else 0 := by
  unfold polyMul
  rw [Finset.sum_filter, Finset.sum_product]

/-- Associativity of truncated polynomial matrix multiplication on `Mat_n(K[ε]/(ε^d))`. -/
theorem polyMul_assoc {K : Type*} [CommRing K] {d n : ℕ}
    (X Y Z : Fin d → Matrix (Fin n) (Fin n) K) :
    polyMul (polyMul X Y) Z = polyMul X (polyMul Y Z) := by
  funext k
  have hL :
      polyMul (polyMul X Y) Z k =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          if a.val + b.val + c.val = k.val then X a * Y b * Z c else 0 := by
    rw [polyMul_eq_sum_ite]
    simp_rw [polyMul_eq_sum_ite]
    have hstep1 :
        (∑ r : Fin d, ∑ c : Fin d,
            if r.val + c.val = k.val then
              (∑ a : Fin d, ∑ b : Fin d, if a.val + b.val = r.val then X a * Y b else 0) * Z c
            else 0) =
          ∑ r : Fin d, ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
            if r.val + c.val = k.val ∧ a.val + b.val = r.val then X a * Y b * Z c else 0 := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hrc : r.val + c.val = k.val
      · simp only [hrc, ↓reduceIte, true_and, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      · simp [hrc]
    rw [hstep1]
    calc
      ∑ r : Fin d, ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (if r.val + c.val = k.val ∧ a.val + b.val = r.val then X a * Y b * Z c else 0)
          = ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
              if r.val + c.val = k.val ∧ a.val + b.val = r.val then X a * Y b * Z c else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ r : Fin d,
            if r.val + c.val = k.val ∧ a.val + b.val = r.val then X a * Y b * Z c else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            if a.val + b.val + c.val = k.val then X a * Y b * Z c else 0 := by
              refine Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
              by_cases habc : a.val + b.val + c.val = k.val
              · simp only [habc, ↓reduceIte]
                have hab_lt : a.val + b.val < d := by omega
                let r₀ : Fin d := ⟨a.val + b.val, hab_lt⟩
                rw [Finset.sum_eq_single r₀]
                · have hcond : r₀.val + c.val = k.val ∧ a.val + b.val = r₀.val :=
                    ⟨habc, rfl⟩
                  simp only [hcond, and_self, ↓reduceIte]
                · intro r _ hr
                  have hneg : ¬ (r.val + c.val = k.val ∧ a.val + b.val = r.val) := by
                    intro hcond
                    exact hr (Fin.ext hcond.2.symm)
                  simp only [hneg, ↓reduceIte]
                · intro hnot
                  exact (hnot (Finset.mem_univ r₀)).elim
              · simp only [habc, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hneg : ¬ (r.val + c.val = k.val ∧ a.val + b.val = r.val) := by
                  intro hcond
                  exact habc (by omega)
                simp only [hneg, ↓reduceIte]
  have hR :
      polyMul X (polyMul Y Z) k =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          if a.val + b.val + c.val = k.val then X a * (Y b * Z c) else 0 := by
    rw [polyMul_eq_sum_ite]
    simp_rw [polyMul_eq_sum_ite]
    have hstep1 :
        (∑ a : Fin d, ∑ r : Fin d,
            if a.val + r.val = k.val then
              X a * ∑ b : Fin d, ∑ c : Fin d, if b.val + c.val = r.val then Y b * Z c else 0
            else 0) =
          ∑ a : Fin d, ∑ r : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            if a.val + r.val = k.val ∧ b.val + c.val = r.val then X a * (Y b * Z c) else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases har : a.val + r.val = k.val
      · simp only [har, ↓reduceIte, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp
      · simp [har]
    rw [hstep1]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      ∑ r : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (if a.val + r.val = k.val ∧ b.val + c.val = r.val then X a * (Y b * Z c) else 0)
          = ∑ b : Fin d, ∑ c : Fin d, ∑ r : Fin d,
              if a.val + r.val = k.val ∧ b.val + c.val = r.val then X a * (Y b * Z c) else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b : Fin d, ∑ c : Fin d,
            if a.val + b.val + c.val = k.val then X a * (Y b * Z c) else 0 := by
              refine Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
              by_cases habc : a.val + b.val + c.val = k.val
              · simp only [habc, ↓reduceIte]
                have hbc_lt : b.val + c.val < d := by omega
                let r₀ : Fin d := ⟨b.val + c.val, hbc_lt⟩
                rw [Finset.sum_eq_single r₀]
                · have hcond : a.val + r₀.val = k.val ∧ b.val + c.val = r₀.val := by
                    change a.val + (b.val + c.val) = k.val ∧ b.val + c.val = b.val + c.val
                    exact ⟨by omega, rfl⟩
                  simp only [hcond, and_self, ↓reduceIte]
                · intro r _ hr
                  have hneg : ¬ (a.val + r.val = k.val ∧ b.val + c.val = r.val) := by
                    intro hcond
                    exact hr (Fin.ext hcond.2.symm)
                  simp only [hneg, ↓reduceIte]
                · intro hnot
                  exact (hnot (Finset.mem_univ r₀)).elim
              · simp only [habc, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hneg : ¬ (a.val + r.val = k.val ∧ b.val + c.val = r.val) := by
                  intro hcond
                  exact habc (by omega)
                simp only [hneg, ↓reduceIte]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc]

/-- **Theorem E1.1 (Frobenius Top-Degree Trace Commutativity):**
`topTrace (X * Y) = topTrace (Y * X)` in `Mat_n(K[ε]/(ε^d))`. -/
theorem topTrace_polyMul_comm {K : Type*} [CommRing K] {d n : ℕ} (hd : 1 ≤ d)
    (X Y : Fin d → Matrix (Fin n) (Fin n) K) :
    topTrace hd (polyMul X Y) = topTrace hd (polyMul Y X) := by
  unfold topTrace
  rw [polyMul_eq_sum_ite, polyMul_eq_sum_ite, Matrix.trace_sum, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : b.val + a.val = d - 1
  · have hba : a.val + b.val = d - 1 := by omega
    simp only [hab, hba, ↓reduceIte]
    exact Matrix.trace_mul_comm _ _
  · have hba : a.val + b.val ≠ d - 1 := by omega
    simp only [hab, hba, ↓reduceIte, Matrix.trace_zero]

/-- **Theorem E1.1 (Exact Left-Right Anti-Symmetry in `Mat_n(K[ε]/(ε^d))`):**
The Frobenius top-degree symplectic forms satisfy `ω_L(U, V) = - ω_T(U, V)` identically for all
`E, F, U, V ∈ Mat_n(K[ε]/(ε^d))`. -/
theorem frobenius_Rd_omegaL_eq_neg_omegaT {K : Type*} [CommRing K] {d n : ℕ} (hd : 1 ≤ d)
    (E F U V : Fin d → Matrix (Fin n) (Fin n) K) :
    topTrace hd (polyMul (polyMul (polyMul U E) V) F - polyMul (polyMul (polyMul U F) V) E) =
      - topTrace hd
          (polyMul (polyMul (polyMul E U) F) V - polyMul (polyMul (polyMul F U) E) V) := by
  have hsub : ∀ X Y : Fin d → Matrix (Fin n) (Fin n) K,
      topTrace hd (X - Y) = topTrace hd X - topTrace hd Y := fun X Y => by
    unfold topTrace
    exact Matrix.trace_sub _ _
  rw [hsub, hsub]
  have h1 :
      topTrace hd (polyMul (polyMul (polyMul U E) V) F) =
        topTrace hd (polyMul (polyMul (polyMul F U) E) V) := by
    rw [topTrace_polyMul_comm hd, ← polyMul_assoc, ← polyMul_assoc]
  have h2 :
      topTrace hd (polyMul (polyMul (polyMul U F) V) E) =
        topTrace hd (polyMul (polyMul (polyMul E U) F) V) := by
    rw [topTrace_polyMul_comm hd, ← polyMul_assoc, ← polyMul_assoc]
  rw [h1, h2]
  ring

/-- **Theorem E1.1 (Skew-Symmetry in `Mat_n(K[ε]/(ε^d))`):**
The Frobenius top-degree form is skew-symmetric in `(U, V)`. -/
theorem frobenius_Rd_omegaL_skew {K : Type*} [CommRing K] {d n : ℕ} (hd : 1 ≤ d)
    (E F U V : Fin d → Matrix (Fin n) (Fin n) K) :
    topTrace hd (polyMul (polyMul (polyMul U E) V) F - polyMul (polyMul (polyMul U F) V) E) =
      - topTrace hd
          (polyMul (polyMul (polyMul V E) U) F - polyMul (polyMul (polyMul V F) U) E) := by
  have hsub : ∀ X Y : Fin d → Matrix (Fin n) (Fin n) K,
      topTrace hd (X - Y) = topTrace hd X - topTrace hd Y := fun X Y => by
    unfold topTrace
    exact Matrix.trace_sub _ _
  rw [hsub, hsub]
  have h1 :
      topTrace hd (polyMul (polyMul (polyMul U E) V) F) =
        topTrace hd (polyMul (polyMul (polyMul V F) U) E) := by
    rw [polyMul_assoc (polyMul U E) V F, topTrace_polyMul_comm hd, ← polyMul_assoc]
  have h2 :
      topTrace hd (polyMul (polyMul (polyMul U F) V) E) =
        topTrace hd (polyMul (polyMul (polyMul V E) U) F) := by
    rw [polyMul_assoc (polyMul U F) V E, topTrace_polyMul_comm hd, ← polyMul_assoc]
  rw [h1, h2]
  ring

end Section3SymplecticChains

/-! ## Section 4: Unconditional Asymmetric Endomorphisms `E1`, `E2` & Saturated Collapse -/

section Section4Endomorphisms

variable {V : Type*}

/-- Relation inclusion `P ⊆ Q`. -/
def RelSub (P Q : V → V → Prop) : Prop :=
  ∀ u v : V, P u v → Q u v

/-- Compatibility `P ∩ Qᵀ = Δ`. -/
def Compatible (P Q : V → V → Prop) : Prop :=
  ∀ u v : V, P u v → Q v u → u = v

/-- Relational composition `P · Q`. -/
def relComp (P Q : V → V → Prop) (u v : V) : Prop :=
  ∃ x : V, P u x ∧ Q x v

/-- Relational square `A² = A · A`. -/
def relSq (A : V → V → Prop) : V → V → Prop :=
  relComp A A

/-- Relational union `P ∪ Q`. -/
def relUnion (P Q : V → V → Prop) (u v : V) : Prop :=
  P u v ∨ Q u v

/-- Left-Galois residual `S \ H`: `(S \ H) v y ↔ ∀ u, S u v → H u y`. -/
def leftRes (S H : V → V → Prop) (v y : V) : Prop :=
  ∀ u : V, S u v → H u y

/-- **Theorem C2.3, Part 1 (Unconditional Endomorphism `E1`):**
For any reflexive `C_3`-free `A` and any compatible extension pair `(H₁, H₂)` with `A ⊆ H₁` and
`A² ⊆ H₂`, letting `R₁ = A \ H₁` and `R₂ = A² \ H₂`, the transformed pair
`(R₁ · A, (R₂ · A) ∪ A²)` is unconditionally a compatible extension pair of `(A, A²)`. -/
theorem endomorphism_E1_isExtPair (A : ReflexiveC3Free V) (H₁ H₂ : V → V → Prop)
    (hH₁ : RelSub A.rel H₁) (hH₂ : RelSub (relSq A.rel) H₂) (hComp : Compatible H₁ H₂) :
    let R₁ := leftRes A.rel H₁
    let R₂ := leftRes (relSq A.rel) H₂
    RelSub A.rel (relComp R₁ A.rel) ∧
      RelSub (relSq A.rel) (relUnion (relComp R₂ A.rel) (relSq A.rel)) ∧
      Compatible (relComp R₁ A.rel) (relUnion (relComp R₂ A.rel) (relSq A.rel)) := by
  intro R₁ R₂
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact ⟨u, fun z hzu => hH₁ z u hzu, huv⟩
  · intro u v huv
    exact Or.inr huv
  · intro u v hp hq
    rcases hp with ⟨x, hR₁ux, hAxv⟩
    rcases hq with ⟨y, hR₂vy, hAyu⟩ | ⟨w, hAvw, hAwu⟩
    · have hH₁yx : H₁ y x := hR₁ux y hAyu
      have hH₂xy : H₂ x y := hR₂vy x ⟨v, hAxv, A.refl v⟩
      have hyx : y = x := hComp y x hH₁yx hH₂xy
      subst hyx
      have hH₁ux : H₁ u y := hR₁ux u (A.refl u)
      have hH₂xu : H₂ y u := hH₂ y u ⟨u, hAyu, A.refl u⟩
      have huy : u = y := hComp u y hH₁ux hH₂xu
      have hH₁yv : H₁ y v := hH₁ y v hAxv
      have hH₂vy : H₂ v y := hR₂vy v ⟨v, A.refl v, A.refl v⟩
      have hyv : y = v := hComp y v hH₁yv hH₂vy
      exact huy.trans hyv
    · have hH₁wx : H₁ w x := hR₁ux w hAwu
      have hH₂xw : H₂ x w := hH₂ x w ⟨v, hAxv, hAvw⟩
      have hwx : w = x := hComp w x hH₁wx hH₂xw
      subst hwx
      have hxv : w = v := A.antisymm hAxv hAvw
      have hH₁uw : H₁ u w := hR₁ux u (A.refl u)
      have hH₂wu : H₂ w u := hH₂ w u ⟨u, hAwu, A.refl u⟩
      have huw : u = w := hComp u w hH₁uw hH₂wu
      exact huw.trans hxv

/-- **Theorem C2.3, Part 2 (Unconditional Endomorphism `E2`, No `C_3`-Freeness Required):**
For any reflexive `A ⊆ B'` and any compatible extension pair `(H₁, H₂)` with `A ⊆ H₁` and
`B' ⊆ H₂`, letting `R₁ = A \ H₁` and `R₂ = B' \ H₂`, the transformed pair
`(R₁ ∪ A, (R₂ · A) ∪ B')` is unconditionally a compatible extension pair of `(A, B')`. -/
theorem endomorphism_E2_isExtPair (A B' H₁ H₂ : V → V → Prop)
    (hA_refl : ∀ v, A v v) (hAB' : RelSub A B')
    (hH₁ : RelSub A H₁) (hH₂ : RelSub B' H₂) (hComp : Compatible H₁ H₂) :
    let R₁ := leftRes A H₁
    let R₂ := leftRes B' H₂
    RelSub A (relUnion R₁ A) ∧
      RelSub B' (relUnion (relComp R₂ A) B') ∧
      Compatible (relUnion R₁ A) (relUnion (relComp R₂ A) B') := by
  intro R₁ R₂
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact Or.inr huv
  · intro u v huv
    exact Or.inr huv
  · intro u v hp hq
    rcases hp with hR₁uv | hAuv
    · rcases hq with ⟨y, hR₂vy, hAyu⟩ | hB'vu
      · have hH₁yv : H₁ y v := hR₁uv y hAyu
        have hH₂vy : H₂ v y := hR₂vy v (hAB' v v (hA_refl v))
        have hyv : y = v := hComp y v hH₁yv hH₂vy
        subst hyv
        have hH₁uv : H₁ u y := hR₁uv u (hA_refl u)
        have hH₂yu : H₂ y u := hH₂ y u (hAB' y u hAyu)
        exact hComp u y hH₁uv hH₂yu
      · exact hComp u v (hR₁uv u (hA_refl u)) (hH₂ v u hB'vu)
    · rcases hq with ⟨y, hR₂vy, hAyu⟩ | hB'vu
      · have hH₁yu : H₁ y u := hH₁ y u hAyu
        have hH₂uy : H₂ u y := hR₂vy u (hAB' u v hAuv)
        have hyu : y = u := hComp y u hH₁yu hH₂uy
        subst hyu
        have hH₁yv : H₁ y v := hH₁ y v hAuv
        have hH₂vy : H₂ v y := hR₂vy v (hAB' v v (hA_refl v))
        exact hComp y v hH₁yv hH₂vy
      · exact hComp u v (hH₁ u v hAuv) (hH₂ v u hB'vu)

/-- A reflexive `C_3`-free relation `A` is saturated if every incomparable pair `(u, v)` is
connected in both directions by `2`-step paths in `A`. -/
def IsSaturated (A : ReflexiveC3Free V) : Prop :=
  ∀ u v : V, u ≠ v → ¬ A.rel u v → ¬ A.rel v u →
    (∃ x, A.rel u x ∧ A.rel x v) ∧ (∃ y, A.rel v y ∧ A.rel y u)

/-- **Theorem C2.2 (Saturated Singleton Collapse):**
For every saturated reflexive `C_3`-free relation `A`, the only compatible extension pair
`(H₁, H₂)` with `A ⊆ H₁` and `A² ⊆ H₂` is `(A, A²)`. -/
theorem saturated_c3Free_ext_singleton (A : ReflexiveC3Free V) (hsat : IsSaturated A)
    (H₁ H₂ : V → V → Prop) (hH₁ : RelSub A.rel H₁) (hH₂ : RelSub (relSq A.rel) H₂)
    (hComp : Compatible H₁ H₂) :
    H₁ = A.rel ∧ H₂ = relSq A.rel := by
  constructor
  · funext u v
    apply propext
    refine ⟨fun h1 => ?_, fun h => hH₁ u v h⟩
    by_contra hna
    have hne : u ≠ v := fun h => hna (h ▸ A.refl u)
    have hnavu : ¬ A.rel v u := fun hvu =>
      hne (hComp u v h1 (hH₂ v u ⟨u, hvu, A.refl u⟩))
    have hsq : relSq A.rel v u := (hsat u v hne hna hnavu).2
    exact hne (hComp u v h1 (hH₂ v u hsq))
  · funext u v
    apply propext
    refine ⟨fun h2 => ?_, fun h => hH₂ u v h⟩
    by_contra hnsq
    have hne : u ≠ v := fun h => hnsq ⟨u, A.refl u, h ▸ A.refl u⟩
    have hnauv : ¬ A.rel u v := fun huv => hnsq ⟨v, huv, A.refl v⟩
    have hnavu : ¬ A.rel v u := fun hvu => hne (hComp v u (hH₁ v u hvu) h2).symm
    exact hnsq (hsat u v hne hnauv hnavu).1

end Section4Endomorphisms

end CycleCirculationAndSymplecticChains

/-! ## Axiom Verification -/

section AxiomChecks

/--
info: 'CycleCirculationAndSymplecticChains.acyclic_subset_has_sink_and_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.acyclic_subset_has_sink_and_source

/--
info: 'CycleCirculationAndSymplecticChains.c3Free_le_three_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.c3Free_le_three_acyclic

/--
info: 'CycleCirculationAndSymplecticChains.c3Free_directed_c4_chordless' does not depend on any axioms
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.c3Free_directed_c4_chordless

/--
info: 'CycleCirculationAndSymplecticChains.eulerian_circulation_payoff_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.eulerian_circulation_payoff_bound

/--
info: 'CycleCirculationAndSymplecticChains.directed_cycle_certifies_statementM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.directed_cycle_certifies_statementM

/--
info: 'CycleCirculationAndSymplecticChains.c4_alpha_half_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.c4_alpha_half_refuted

/--
info: 'CycleCirculationAndSymplecticChains.weighted_harmonic_arc_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.weighted_harmonic_arc_exists

/--
info: 'CycleCirculationAndSymplecticChains.strictOut_subset_strictOut_symComp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.strictOut_subset_strictOut_symComp

/--
info: 'CycleCirculationAndSymplecticChains.prefix_hall_dominance_all_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.prefix_hall_dominance_all_d

/--
info: 'CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_eq_neg_omegaT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_eq_neg_omegaT

/--
info: 'CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_skew

/--
info: 'CycleCirculationAndSymplecticChains.symF_sharedE0_basepoint_commutant_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.symF_sharedE0_basepoint_commutant_zero

/--
info: 'CycleCirculationAndSymplecticChains.polyMul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.polyMul_assoc

/--
info: 'CycleCirculationAndSymplecticChains.topTrace_polyMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.topTrace_polyMul_comm

/--
info: 'CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_eq_neg_omegaT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_eq_neg_omegaT

/--
info: 'CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_skew

/--
info: 'CycleCirculationAndSymplecticChains.endomorphism_E1_isExtPair' does not depend on any axioms
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.endomorphism_E1_isExtPair

/--
info: 'CycleCirculationAndSymplecticChains.endomorphism_E2_isExtPair' does not depend on any axioms
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.endomorphism_E2_isExtPair

/--
info: 'CycleCirculationAndSymplecticChains.saturated_c3Free_ext_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CycleCirculationAndSymplecticChains.saturated_c3Free_ext_singleton

end AxiomChecks
