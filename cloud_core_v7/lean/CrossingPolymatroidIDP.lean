/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Core v7 — Pillar 1 (`P1-CROSS-IDP`): Crossing Polymatroid IDP & Active Dual-Transport

This standalone, pure-Mathlib module formalizes Pillar 1 (`P1-CROSS-IDP`) of Directed Arithmetic
Tensor Geometry (DATG) Core v7:

1. **Section 1 — Frank Discrete Separation, `g`-Polymatroids, 1-Shot Box Convolution, & Universal
   All-`k` IDP:**
   - Self-contained pure-`ℤ` coordinate-elimination proof of Frank's discrete separation theorem
     (`frank_discrete_separation`).
   - Frank–Tardos 1-element slack lift `Option E` inducing an exact additive lattice bijection
     `Q_ℤ(k p, k b) ↔ B_ℤ(k f*)` (`gPolymatroid_basePoly_lift`).
   - Universal base-polyhedron all-`k` IDP (`basePoly_idp`), 1-shot box convolution submodularity
     (`boxConv_isIntSubmodular`), box-restricted base-polyhedron IDP (`boxBasePoly_idp`),
     box+plank `g`-polymatroid all-`k` IDP (`gPolymatroid_box_plank_idp`), and Frank's
     `g`-polymatroid intersection theorem (`frank_gPolymatroid_intersection`).
   - Ghouila-Houri alternating-depth row signing proving 2-laminar arc-set incidence matrices are
     totally unimodular, paired with the Woodall all-`k` `g`-polymatroid dijoin packing upgrade
     (`two_laminar_arcSets_tu_and_woodall_idp`).

2. **Section 2 — Schrijver Supermodular Coloring (1985) & Exact Non-IDP Obstructions:**
   - Complete self-contained proof of Schrijver's supermodular coloring theorem for any two
     intersecting families `ℱ₁, ℱ₂` via closed-form paramodular pairs `(p̃ᵢ, b̃ᵢ)`, `∑ |S|²`
     multiset uncrossing, and `k`-peeling induction (`schrijver_supermodular_coloring`), together
     with 2-intersecting `k`-splitting (`two_intersecting_families_k_splitting`) and unconditional
     all-`k` weighted Woodall packing for 2-laminar minimal dicuts
     (`two_laminar_weighted_woodall_packing`).
   - Exact sharp in-kernel obstructions: the `n = 3, k = 2` crossing / 3-function wall
     (`crossing_three_family_sharp_wall`), the 6-element `M(K_4) ∩ M_match` integral non-IDP
     matroid intersection (`k4_matroid_intersection_non_idp`), and the regular parity-cut
     octahedron & 12-vertex planar Schrijver digraph `D_12^S`
     (`schrijver_d12_parity_octahedron_no_int_point`).

3. **Section 3 — Active Dual-Measure Transport & `Euler-factT2` Homotopy (`CH(q)` & `BT` Bridge):**
   - Zero-support persistence under digon-symmetrization (`digonSym_zeroSupport_persistence`) and
     exact rank-1 active-shift threshold (`rank1_active_shift_threshold`).
   - Exact vertex-by-vertex decoupling of `Euler-factT2` into local 3-cycle Gale–Hall conditions
     via a self-contained real-weighted bipartite Gale–Hall theorem
     (`eulerFactT2_vertex_decoupling`), plus unconditional lexicographic / module-substitution
     closure for all `w ≥ 0` (`eulerFactT2_lexProduct_closure`).
   - Zero-residual back-chord necessity (`eulerFactT2_backChord_necessity`), all-`w` all-`r ≥ 1`
     zero-flow `Euler-factT2` certification on rotational tournaments `C_{2r+1}(1, ..., r)`
     (`rotational_tournament_all_w_eulerFactT2`), and Bermond–Thomassen disjoint-cycle conic
     pooling (`bt_disjoint_cycles_conic_pooling`).
-/

namespace DATG.Core.CrossingPolymatroidIDP

open Finset
open scoped BigOperators Matrix

/-! ## Section 1: Frank Discrete Separation, `g`-Polymatroids, Box Convolution, & All-`k` IDP -/

section DiscreteSeparationAndGPolymatroids

/-- Integer submodularity on finite subsets of `V`. -/
def IsIntSubmodular {V : Type*} [DecidableEq V] (f : Finset V → ℤ) : Prop :=
  ∀ A B : Finset V, f (A ∩ B) + f (A ∪ B) ≤ f A + f B

/-- Integer supermodularity on finite subsets of `V`. -/
def IsIntSupermodular {V : Type*} [DecidableEq V] (p : Finset V → ℤ) : Prop :=
  ∀ A B : Finset V, p A + p B ≤ p (A ∩ B) + p (A ∪ B)

/-- A paramodular pair `(p, b)` of integer set functions on a ground type `E`. -/
structure IsParamodularPair {E : Type*} [DecidableEq E]
    (p b : Finset E → ℤ) : Prop where
  /-- Normalization of `p` at `∅`. -/
  p_empty : p ∅ = 0
  /-- Normalization of `b` at `∅`. -/
  b_empty : b ∅ = 0
  /-- Supermodularity of `p`. -/
  p_super : IsIntSupermodular p
  /-- Submodularity of `b`. -/
  b_sub : IsIntSubmodular b
  /-- Paramodular cross-inequality `b(X \ Y) - p(Y \ X) ≤ b(X) - p(Y)`. -/
  cross : ∀ X Y : Finset E, b (X \ Y) - p (Y \ X) ≤ b X - p Y

/-- Membership in the integer base polyhedron `B_ℤ(f)`. -/
def InIntBasePoly {V : Type*} [Fintype V] (f : Finset V → ℤ) (x : V → ℤ) : Prop :=
  (∑ v : V, x v) = f Finset.univ ∧ ∀ S : Finset V, (∑ v ∈ S, x v) ≤ f S

/-- Membership in the integer generalized polymatroid (`g`-polymatroid) `Q_ℤ(p, b)`. -/
def InIntGPolymatroid {E : Type*} (p b : Finset E → ℤ) (x : E → ℤ) : Prop :=
  ∀ S : Finset E, p S ≤ (∑ e ∈ S, x e) ∧ (∑ e ∈ S, x e) ≤ b S

private lemma insert_inter_insert_eq {V : Type*} [DecidableEq V] (e : V) (A B : Finset V) :
    insert e A ∩ insert e B = insert e (A ∩ B) := by
  ext v; simp only [Finset.mem_inter, Finset.mem_insert]; tauto

private lemma insert_union_insert_eq {V : Type*} [DecidableEq V] (e : V) (A B : Finset V) :
    insert e A ∪ insert e B = insert e (A ∪ B) := by
  ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private lemma union_insert_eq {V : Type*} [DecidableEq V] (A B : Finset V) (e : V) :
    A ∪ insert e B = insert e (A ∪ B) := by
  ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Constructive coordinate-elimination induction proving Frank's discrete separation theorem on
all subsets of an arbitrary finite set `U : Finset V`. -/
private lemma frank_discrete_separation_on {V : Type*} [DecidableEq V] :
    ∀ U : Finset V, ∀ (p f : Finset V → ℤ),
      p ∅ = 0 → f ∅ = 0 →
      (∀ A ⊆ U, ∀ B ⊆ U, p A + p B ≤ p (A ∩ B) + p (A ∪ B)) →
      (∀ A ⊆ U, ∀ B ⊆ U, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) →
      (∀ S ⊆ U, p S ≤ f S) →
      ∃ x : V → ℤ, ∀ S ⊆ U, p S ≤ (∑ v ∈ S, x v) ∧ (∑ v ∈ S, x v) ≤ f S := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro p f hp0 hf0 _ _ _
    refine ⟨fun _ => 0, fun S hS => ?_⟩
    have hSe : S = ∅ := Finset.subset_empty.mp hS
    subst hSe
    simp [hp0, hf0]
  | @insert e U heU ih =>
    intro p f hp0 hf0 hp hf hpf
    have hne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
    let L : ℤ := U.powerset.sup' hne fun A => p (insert e A) - f A
    let R : ℤ := U.powerset.inf' hne fun B => f (insert e B) - p B
    have hLR : L ≤ R := by
      refine Finset.sup'_le hne _ fun A hA => ?_
      refine Finset.le_inf' hne _ fun B hB => ?_
      have hAU : A ⊆ U := Finset.mem_powerset.mp hA
      have hBU : B ⊆ U := Finset.mem_powerset.mp hB
      have heA : e ∉ A := fun h => heU (hAU h)
      have heB : e ∉ B := fun h => heU (hBU h)
      have h1 := hp (insert e A) (Finset.insert_subset_insert e hAU) B
        (hBU.trans (Finset.subset_insert e U))
      have h2 := hf A (hAU.trans (Finset.subset_insert e U)) (insert e B)
        (Finset.insert_subset_insert e hBU)
      rw [Finset.insert_inter_of_notMem heB, Finset.insert_union] at h1
      rw [Finset.inter_insert_of_notMem heA, union_insert_eq] at h2
      have hAB_inter : A ∩ B ⊆ insert e U :=
        (Finset.inter_subset_left.trans hAU).trans (Finset.subset_insert e U)
      have hAB_union : insert e (A ∪ B) ⊆ insert e U :=
        Finset.insert_subset_insert e (Finset.union_subset hAU hBU)
      have hle1 := hpf (A ∩ B) hAB_inter
      have hle2 := hpf (insert e (A ∪ B)) hAB_union
      omega
    let val : ℤ := L
    have hL_le : ∀ A ⊆ U, p (insert e A) - f A ≤ val := fun A hA =>
      Finset.le_sup' (f := fun S => p (insert e S) - f S) (Finset.mem_powerset.mpr hA)
    have hle_R : ∀ B ⊆ U, val ≤ f (insert e B) - p B := fun B hB =>
      le_trans hLR
        (Finset.inf'_le (f := fun S => f (insert e S) - p S) (Finset.mem_powerset.mpr hB))
    let p' : Finset V → ℤ := fun S => max (p S) (p (insert e S) - val)
    let f' : Finset V → ℤ := fun S => min (f S) (f (insert e S) - val)
    have hp'0 : p' ∅ = 0 := by
      have h1 := hL_le ∅ (Finset.empty_subset U)
      dsimp only [p']
      omega
    have hf'0 : f' ∅ = 0 := by
      have h1 := hle_R ∅ (Finset.empty_subset U)
      dsimp only [f']
      omega
    have hp'_super : ∀ A ⊆ U, ∀ B ⊆ U, p' A + p' B ≤ p' (A ∩ B) + p' (A ∪ B) := by
      intro A hAU B hBU
      have heA : e ∉ A := fun h => heU (hAU h)
      have heB : e ∉ B := fun h => heU (hBU h)
      have hA1 : A ⊆ insert e U := hAU.trans (Finset.subset_insert e U)
      have hB1 : B ⊆ insert e U := hBU.trans (Finset.subset_insert e U)
      have hA2 : insert e A ⊆ insert e U := Finset.insert_subset_insert e hAU
      have hB2 : insert e B ⊆ insert e U := Finset.insert_subset_insert e hBU
      have h00 := hp A hA1 B hB1
      have h01 := hp A hA1 (insert e B) hB2
      rw [Finset.inter_insert_of_notMem heA, union_insert_eq] at h01
      have h10 := hp (insert e A) hA2 B hB1
      rw [Finset.insert_inter_of_notMem heB, Finset.insert_union] at h10
      have h11 := hp (insert e A) hA2 (insert e B) hB2
      rw [insert_inter_insert_eq, insert_union_insert_eq] at h11
      dsimp only [p']
      omega
    have hf'_sub : ∀ A ⊆ U, ∀ B ⊆ U, f' (A ∩ B) + f' (A ∪ B) ≤ f' A + f' B := by
      intro A hAU B hBU
      have heA : e ∉ A := fun h => heU (hAU h)
      have heB : e ∉ B := fun h => heU (hBU h)
      have hA1 : A ⊆ insert e U := hAU.trans (Finset.subset_insert e U)
      have hB1 : B ⊆ insert e U := hBU.trans (Finset.subset_insert e U)
      have hA2 : insert e A ⊆ insert e U := Finset.insert_subset_insert e hAU
      have hB2 : insert e B ⊆ insert e U := Finset.insert_subset_insert e hBU
      have h00 := hf A hA1 B hB1
      have h01 := hf A hA1 (insert e B) hB2
      rw [Finset.inter_insert_of_notMem heA, union_insert_eq] at h01
      have h10 := hf (insert e A) hA2 B hB1
      rw [Finset.insert_inter_of_notMem heB, Finset.insert_union] at h10
      have h11 := hf (insert e A) hA2 (insert e B) hB2
      rw [insert_inter_insert_eq, insert_union_insert_eq] at h11
      dsimp only [f']
      omega
    have hp'f' : ∀ S ⊆ U, p' S ≤ f' S := by
      intro S hSU
      have h1 := hpf S (hSU.trans (Finset.subset_insert e U))
      have h2 := hpf (insert e S) (Finset.insert_subset_insert e hSU)
      have h3 := hL_le S hSU
      have h4 := hle_R S hSU
      dsimp only [p', f']
      omega
    obtain ⟨x', hx'⟩ := ih p' f' hp'0 hf'0 hp'_super hf'_sub hp'f'
    refine ⟨Function.update x' e val, fun S hS => ?_⟩
    by_cases heS : e ∈ S
    · have hS'U : S.erase e ⊆ U := by
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hne_v, hvS⟩
        rcases Finset.mem_insert.mp (hS hvS) with rfl | hvU
        · exact (hne_v rfl).elim
        · exact hvU
      have hS_eq : S = insert e (S.erase e) := (Finset.insert_erase heS).symm
      have hsum : ∑ v ∈ S, Function.update x' e val v = val + ∑ v ∈ S.erase e, x' v := by
        conv_lhs => rw [hS_eq]
        rw [Finset.sum_insert (Finset.notMem_erase e S), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        exact Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
      have hsep := hx' (S.erase e) hS'U
      dsimp only [p', f'] at hsep
      rw [← hS_eq] at hsep
      omega
    · have hSU : S ⊆ U := by
        intro v hv
        rcases Finset.mem_insert.mp (hS hv) with rfl | hvU
        · exact (heS hv).elim
        · exact hvU
      have hsum : ∑ v ∈ S, Function.update x' e val v = ∑ v ∈ S, x' v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hve : v ≠ e := fun h => heS (h ▸ hv)
        exact Function.update_of_ne hve _ _
      have hsep := hx' S hSU
      dsimp only [p', f'] at hsep
      omega

/-- **Frank's Discrete Separation Theorem (1982):** For any integer supermodular `p` and integer
submodular `f` on a finite ground set `V` with `p ∅ = f ∅ = 0` and `p ≤ f`, there exists an
integer modular separator `x : V → ℤ` satisfying `p(S) ≤ ∑_{v ∈ S} x(v) ≤ f(S)` for all `S`. -/
theorem frank_discrete_separation {V : Type*} [Finite V] [DecidableEq V]
    {p f : Finset V → ℤ} (hp0 : p ∅ = 0) (hf0 : f ∅ = 0)
    (hp : IsIntSupermodular p) (hf : IsIntSubmodular f)
    (hpf : ∀ S : Finset V, p S ≤ f S) :
    ∃ x : V → ℤ, ∀ S : Finset V, p S ≤ (∑ v ∈ S, x v) ∧ (∑ v ∈ S, x v) ≤ f S := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨x, hx⟩ := frank_discrete_separation_on Finset.univ p f hp0 hf0
    (fun A _ B _ => hp A B) (fun A _ B _ => hf A B) (fun S _ => hpf S)
  exact ⟨x, fun S => hx S (Finset.subset_univ S)⟩

/--
info: 'DATG.Core.CrossingPolymatroidIDP.frank_discrete_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frank_discrete_separation

/-- Restriction of a subset `X ⊆ Option E` to the ground coordinates `E`. -/
def optGround {E : Type*} [Fintype E] [DecidableEq E] (X : Finset (Option E)) : Finset E :=
  Finset.univ.filter fun e => some e ∈ X

private lemma mem_optGround {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset (Option E)) (e : E) : e ∈ optGround X ↔ some e ∈ X := by
  simp [optGround]

private lemma optGround_empty {E : Type*} [Fintype E] [DecidableEq E] :
    optGround (∅ : Finset (Option E)) = ∅ := by
  ext e; simp [optGround]

private lemma optGround_univ {E : Type*} [Fintype E] [DecidableEq E] :
    optGround (Finset.univ : Finset (Option E)) = Finset.univ := by
  ext e; simp [optGround]

private lemma optGround_inter {E : Type*} [Fintype E] [DecidableEq E]
    (A B : Finset (Option E)) : optGround (A ∩ B) = optGround A ∩ optGround B := by
  ext e; simp [optGround]

private lemma optGround_union {E : Type*} [Fintype E] [DecidableEq E]
    (A B : Finset (Option E)) : optGround (A ∪ B) = optGround A ∪ optGround B := by
  ext e; simp [optGround]

/-- Frank–Tardos 1-element slack lift `f* : Finset (Option E) → ℤ` of `(p, b)`. -/
def slackLiftFn {E : Type*} [Fintype E] [DecidableEq E]
    (p b : Finset E → ℤ) (X : Finset (Option E)) : ℤ :=
  if (none : Option E) ∈ X then -p (Finset.univ \ optGround X) else b (optGround X)

/-- Additive slack lift of a vector `x : E → ℤ` to a zero-sum vector on `Option E`. -/
def slackLiftVec {E : Type*} [Fintype E] (x : E → ℤ) : Option E → ℤ :=
  fun o => Option.elim o (-(∑ e : E, x e)) x

private lemma sum_option_subset {E : Type*} [Fintype E] [DecidableEq E]
    (y : Option E → ℤ) (X : Finset (Option E)) :
    (∑ o ∈ X, y o) =
      (if (none : Option E) ∈ X then y none else 0) + ∑ e ∈ optGround X, y (some e) := by
  have hdisj : Disjoint (X.filter fun o => o = none) (X.filter fun o => o ≠ none) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : X = (X.filter fun o => o = none) ∪ (X.filter fun o => o ≠ none) := by
    ext o
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ho : o = none <;> simp [ho]
  conv_lhs => rw [hunion, Finset.sum_union hdisj]
  congr 1
  · by_cases hnone : (none : Option E) ∈ X
    · have hfilt : X.filter (fun o => o = none) = {none} := by
        ext o; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; exact h.2
        · rintro rfl; exact ⟨hnone, rfl⟩
      rw [hfilt, Finset.sum_singleton]
      simp [hnone]
    · have hfilt : X.filter (fun o => o = none) = ∅ := by
        ext o; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ho hEq; exact hnone (hEq ▸ ho)
      rw [hfilt, Finset.sum_empty]
      simp [hnone]
  · symm
    refine Finset.sum_bij (fun e _ => some e) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter]
      exact ⟨(mem_optGround X e).mp he, Option.some_ne_none e⟩
    · intro _ _ _ _ h; exact Option.some.inj h
    · intro o ho
      rw [Finset.mem_filter] at ho
      cases o with
      | none => exact (ho.2 rfl).elim
      | some e => exact ⟨e, (mem_optGround X e).mpr ho.1, rfl⟩
    · intro _ _; rfl

private lemma sdiff_inter_eq {E : Type*} [DecidableEq E] (U A B : Finset E) :
    U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto

private lemma sdiff_union_eq {E : Type*} [DecidableEq E] (U A B : Finset E) :
    U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto

/-- **Theorem 1.3 (`gPolymatroid_basePoly_lift` — Frank–Tardos 1-Element Slack Equivalence):**
For any integer paramodular pair `(p, b)` on `E`:
1. The slack lift `f* = slackLiftFn p b` satisfies `f* ∅ = 0`, `f* univ = 0`, and full integer
   submodularity on `Option E`.
2. For every `k : ℕ`, `x ↦ slackLiftVec x` induces an exact additive bijection between
   `Q_ℤ(k • p, k • b)` and `B_ℤ(k • f*)`. -/
theorem gPolymatroid_basePoly_lift {E : Type*} [Fintype E] [DecidableEq E]
    {p b : Finset E → ℤ} (hpb : IsParamodularPair p b) :
    (slackLiftFn p b ∅ = 0 ∧ slackLiftFn p b Finset.univ = 0 ∧
      IsIntSubmodular (slackLiftFn p b)) ∧
    (∀ (k : ℕ) (x : E → ℤ),
      InIntGPolymatroid (fun S => (k : ℤ) * p S) (fun S => (k : ℤ) * b S) x ↔
        InIntBasePoly (fun X => (k : ℤ) * slackLiftFn p b X) (slackLiftVec x)) ∧
    (∀ (k : ℕ) (y : Option E → ℤ),
      InIntBasePoly (fun X => (k : ℤ) * slackLiftFn p b X) y →
        y = slackLiftVec (fun e => y (some e))) := by
  have h0 : slackLiftFn p b ∅ = 0 := by
    simp [slackLiftFn, optGround_empty, hpb.b_empty]
  have huniv : slackLiftFn p b Finset.univ = 0 := by
    simp [slackLiftFn, optGround_univ, hpb.p_empty]
  have hsub : IsIntSubmodular (slackLiftFn p b) := by
    intro A B
    dsimp only [slackLiftFn]
    by_cases hA : (none : Option E) ∈ A <;> by_cases hB : (none : Option E) ∈ B
    · have hAi : (none : Option E) ∈ A ∩ B := Finset.mem_inter.mpr ⟨hA, hB⟩
      have hAu : (none : Option E) ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hA)
      simp only [hA, hB, hAi, hAu, ↓reduceIte, optGround_inter, optGround_union]
      rw [sdiff_inter_eq, sdiff_union_eq]
      linarith [hpb.p_super (Finset.univ \ optGround A) (Finset.univ \ optGround B)]
    · have hAi : (none : Option E) ∉ A ∩ B := fun h => hB (Finset.mem_inter.mp h).2
      have hAu : (none : Option E) ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hA)
      simp only [hA, hB, hAi, hAu, ↓reduceIte, optGround_inter, optGround_union]
      have h1 : optGround A ∩ optGround B = optGround B \ (Finset.univ \ optGround A) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have h2 : Finset.univ \ (optGround A ∪ optGround B) =
          (Finset.univ \ optGround A) \ optGround B := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
      rw [h1, h2]
      linarith [hpb.cross (optGround B) (Finset.univ \ optGround A)]
    · have hAi : (none : Option E) ∉ A ∩ B := fun h => hA (Finset.mem_inter.mp h).1
      have hAu : (none : Option E) ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hB)
      simp only [hA, hB, hAi, hAu, ↓reduceIte, optGround_inter, optGround_union]
      have h1 : optGround A ∩ optGround B = optGround A \ (Finset.univ \ optGround B) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have h2 : Finset.univ \ (optGround A ∪ optGround B) =
          (Finset.univ \ optGround B) \ optGround A := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
      rw [h1, h2]
      linarith [hpb.cross (optGround A) (Finset.univ \ optGround B)]
    · have hAi : (none : Option E) ∉ A ∩ B := fun h => hA (Finset.mem_inter.mp h).1
      have hAu : (none : Option E) ∉ A ∪ B := by
        simp [Finset.mem_union, hA, hB]
      simp only [hA, hB, hAi, hAu, ↓reduceIte, optGround_inter, optGround_union]
      exact hpb.b_sub (optGround A) (optGround B)
  refine ⟨⟨h0, huniv, hsub⟩, ?_, ?_⟩
  · intro k x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [Fintype.sum_option, huniv, mul_zero]
        simp [slackLiftVec]
      · intro X
        rw [sum_option_subset]
        dsimp only [slackLiftFn, slackLiftVec]
        by_cases hnone : (none : Option E) ∈ X
        · simp only [hnone, ↓reduceIte, Option.elim_none, Option.elim_some]
          have hcomp : (∑ e ∈ Finset.univ \ optGround X, x e) + (∑ e ∈ optGround X, x e) =
              ∑ e : E, x e :=
            Finset.sum_sdiff (Finset.subset_univ (optGround X))
          linarith [(hx (Finset.univ \ optGround X)).1]
        · simp only [hnone, ↓reduceIte, zero_add, Option.elim_some]
          exact (hx (optGround X)).2
    · intro hy S
      constructor
      · let X : Finset (Option E) := insert none ((Finset.univ \ S).image some)
        have hopt : optGround X = Finset.univ \ S := by
          ext e; simp [optGround, X]
        have hnone : (none : Option E) ∈ X := Finset.mem_insert_self none _
        have hle := hy.2 X
        rw [sum_option_subset] at hle
        dsimp only [slackLiftFn, slackLiftVec] at hle
        simp only [hnone, ↓reduceIte, hopt, Option.elim_none, Option.elim_some] at hle
        have hsdiff : Finset.univ \ (Finset.univ \ S) = S := by ext e; simp
        rw [hsdiff] at hle
        have hcomp : (∑ e ∈ Finset.univ \ S, x e) + (∑ e ∈ S, x e) = ∑ e : E, x e :=
          Finset.sum_sdiff (Finset.subset_univ S)
        linarith
      · let X : Finset (Option E) := S.image some
        have hopt : optGround X = S := by ext e; simp [optGround, X]
        have hnone : (none : Option E) ∉ X := by simp [X]
        have hle := hy.2 X
        rw [sum_option_subset] at hle
        dsimp only [slackLiftFn, slackLiftVec] at hle
        simp only [hnone, ↓reduceIte, zero_add, hopt, Option.elim_some] at hle
        exact hle
  · intro k y hy
    funext o
    cases o with
    | none =>
      have htot := hy.1
      dsimp only at htot
      rw [Fintype.sum_option, huniv, mul_zero] at htot
      dsimp only [slackLiftVec, Option.elim_none]
      linarith
    | some e => rfl

/--
info: 'DATG.Core.CrossingPolymatroidIDP.gPolymatroid_basePoly_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gPolymatroid_basePoly_lift

/-- **Theorem 1.4 (`basePoly_idp` — Universal Base-Polyhedron All-`k` IDP):**
For any normalized integer submodular function `f` on `V`, every `k ≥ 1`, and every
`x ∈ B_ℤ(k • f)`, there exist `x_0, ..., x_{k-1} ∈ B_ℤ(f)` summing to `x`. -/
theorem basePoly_idp {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℤ} (hf0 : f ∅ = 0) (hf : IsIntSubmodular f)
    {k : ℕ} (hk : 1 ≤ k) {x : V → ℤ}
    (hx : InIntBasePoly (fun S => (k : ℤ) * f S) x) :
    ∃ xs : Fin k → (V → ℤ),
      (∀ j : Fin k, InIntBasePoly f (xs j)) ∧ (∀ v : V, ∑ j : Fin k, xs j v = x v) := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨fun _ => x, fun _ => ?_, fun v => by simp⟩
      simpa [InIntBasePoly] using hx
    · have hm1 : 1 ≤ m := by omega
      let p : Finset V → ℤ := fun S => (∑ v ∈ S, x v) - (m : ℤ) * f S
      have hp0 : p ∅ = 0 := by simp [p, hf0]
      have hp_super : IsIntSupermodular p := by
        intro A B
        have hmod : (∑ v ∈ A ∪ B, x v) + (∑ v ∈ A ∩ B, x v) =
            (∑ v ∈ A, x v) + (∑ v ∈ B, x v) := Finset.sum_union_inter
        have hsub := mul_le_mul_of_nonneg_left (hf A B) (Int.natCast_nonneg m)
        dsimp only [p]
        linarith
      have hpf : ∀ S : Finset V, p S ≤ f S := by
        intro S
        have hle := hx.2 S
        push_cast at hle
        dsimp only [p]
        linarith
      obtain ⟨z, hz⟩ := frank_discrete_separation hp0 hf0 hp_super hf hpf
      have hz_base : InIntBasePoly f z := by
        refine ⟨?_, fun S => (hz S).2⟩
        have h1 := (hz Finset.univ).1
        have h2 := (hz Finset.univ).2
        have htot := hx.1
        push_cast at htot
        dsimp only [p] at h1
        linarith
      have hrem_base : InIntBasePoly (fun S => (m : ℤ) * f S) (fun v => x v - z v) := by
        refine ⟨?_, fun S => ?_⟩
        · rw [Finset.sum_sub_distrib, hx.1, hz_base.1]
          push_cast
          ring
        · rw [Finset.sum_sub_distrib]
          have h1 := (hz S).1
          dsimp only [p] at h1
          linarith
      obtain ⟨ys, hys_base, hys_sum⟩ := ih hm1 hrem_base
      refine ⟨Fin.cons z ys, ?_, ?_⟩
      · intro j
        refine Fin.cases hz_base (fun i => hys_base i) j
      · intro v
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith [hys_sum v]

/--
info: 'DATG.Core.CrossingPolymatroidIDP.basePoly_idp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms basePoly_idp

/-- 1-shot box convolution `f_{l, u}(S) = min_{T ⊆ V} (f(T) + u(S \ T) - l(T \ S))`. -/
def boxConvFn {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℤ) (l u : V → ℤ) (S : Finset V) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun T : Finset V =>
    f T + (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v)

private lemma box_diff_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (l u : V → ℤ) (S T : Finset V) :
    (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v) =
      ∑ v : V, if v ∈ S ∧ v ∉ T then u v else if v ∈ T ∧ v ∉ S then -l v else 0 := by
  have h1 : (∑ v ∈ S \ T, u v) = ∑ v : V, if v ∈ S ∧ v ∉ T then u v else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp [Finset.mem_sdiff]
  have h2 : (∑ v ∈ T \ S, l v) = ∑ v : V, if v ∈ T ∧ v ∉ S then l v else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext v; simp [Finset.mem_sdiff]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp [hvS, hvT]

/-- **Theorem 1.5a (`boxConv_isIntSubmodular` — 1-Shot Box Convolution Submodularity):**
For any integer submodular `f` and box bounds `l ≤ u`, the 1-shot box convolution `boxConvFn f l u`
is fully integer submodular on `2^V`. -/
theorem boxConv_isIntSubmodular {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℤ} (hf : IsIntSubmodular f)
    {l u : V → ℤ} (hlu : ∀ v, l v ≤ u v) :
    IsIntSubmodular (boxConvFn f l u) := by
  intro A B
  let g : Finset V → Finset V → ℤ := fun S T =>
    f T + (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v)
  obtain ⟨T₁, _, hT₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (g A)
  obtain ⟨T₂, _, hT₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (g B)
  have hle_inter : boxConvFn f l u (A ∩ B) ≤ g (A ∩ B) (T₁ ∩ T₂) :=
    Finset.inf'_le (g (A ∩ B)) (Finset.mem_univ (T₁ ∩ T₂))
  have hle_union : boxConvFn f l u (A ∪ B) ≤ g (A ∪ B) (T₁ ∪ T₂) :=
    Finset.inf'_le (g (A ∪ B)) (Finset.mem_univ (T₁ ∪ T₂))
  have hpt : ∀ v : V,
      (if v ∈ A ∩ B ∧ v ∉ T₁ ∩ T₂ then u v else if v ∈ T₁ ∩ T₂ ∧ v ∉ A ∩ B then -l v else 0) +
      (if v ∈ A ∪ B ∧ v ∉ T₁ ∪ T₂ then u v else if v ∈ T₁ ∪ T₂ ∧ v ∉ A ∪ B then -l v else 0) ≤
      (if v ∈ A ∧ v ∉ T₁ then u v else if v ∈ T₁ ∧ v ∉ A then -l v else 0) +
      (if v ∈ B ∧ v ∉ T₂ then u v else if v ∈ T₂ ∧ v ∉ B then -l v else 0) := by
    intro v
    have hlv := hlu v
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
      by_cases hv1 : v ∈ T₁ <;> by_cases hv2 : v ∈ T₂ <;> simp [hvA, hvB, hv1, hv2] <;> omega
  have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => hpt v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← box_diff_sum_eq, ← box_diff_sum_eq,
    ← box_diff_sum_eq, ← box_diff_sum_eq] at hsum_le
  have hsub := hf T₁ T₂
  change boxConvFn f l u A = g A T₁ at hT₁
  change boxConvFn f l u B = g B T₂ at hT₂
  dsimp only [g] at hle_inter hle_union hT₁ hT₂
  linarith

/--
info: 'DATG.Core.CrossingPolymatroidIDP.boxConv_isIntSubmodular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms boxConv_isIntSubmodular

/-- **Theorem 1.5b (`boxBasePoly_idp` — Box-Restricted Base-Polyhedron All-`k` IDP):**
For any normalized integer submodular `f`, box bounds `l ≤ u`, `k ≥ 1`, and
`x ∈ B_ℤ(k • f) ∩ [k l, k u]`, `x` decomposes as a sum of `k` vectors in `B_ℤ(f) ∩ [l, u]`. -/
theorem boxBasePoly_idp {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℤ} (hf0 : f ∅ = 0) (hf : IsIntSubmodular f)
    {l u : V → ℤ} (hlu : ∀ v, l v ≤ u v) {k : ℕ} (hk : 1 ≤ k) {x : V → ℤ}
    (hx : InIntBasePoly (fun S => (k : ℤ) * f S) x)
    (hbox : ∀ v : V, (k : ℤ) * l v ≤ x v ∧ x v ≤ (k : ℤ) * u v) :
    ∃ xs : Fin k → (V → ℤ),
      (∀ j : Fin k, InIntBasePoly f (xs j) ∧ ∀ v, l v ≤ xs j v ∧ xs j v ≤ u v) ∧
      (∀ v : V, ∑ j : Fin k, xs j v = x v) := by
  let fb := boxConvFn f l u
  have hfb_sub : IsIntSubmodular fb := boxConv_isIntSubmodular hf hlu
  have hx_fb : ∀ S : Finset V, (∑ v ∈ S, x v) ≤ (k : ℤ) * fb S := by
    intro S
    obtain ⟨T, _, hT⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun T : Finset V => f T + (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v))
    change fb S = f T + (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v) at hT
    have hsplit : (∑ v ∈ S, x v) =
        (∑ v ∈ T, x v) + (∑ v ∈ S \ T, x v) - (∑ v ∈ T \ S, x v) := by
      have h1 : (∑ v ∈ S \ T, x v) + (∑ v ∈ S ∩ T, x v) = ∑ v ∈ S, x v := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
      have h2 : (∑ v ∈ T \ S, x v) + (∑ v ∈ T ∩ S, x v) = ∑ v ∈ T, x v := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
      rw [Finset.inter_comm] at h2
      linarith
    have hT_le : (∑ v ∈ T, x v) ≤ (k : ℤ) * f T := hx.2 T
    have hu_le : (∑ v ∈ S \ T, x v) ≤ (k : ℤ) * ∑ v ∈ S \ T, u v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => (hbox v).2
    have hl_le : (k : ℤ) * (∑ v ∈ T \ S, l v) ≤ ∑ v ∈ T \ S, x v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => (hbox v).1
    rw [hT, hsplit]
    linarith
  have hfb_le : ∀ S : Finset V, fb S ≤ f S := fun S => by
    have h : fb S ≤ f S + (∑ v ∈ S \ S, u v) - (∑ v ∈ S \ S, l v) :=
      Finset.inf'_le
        (fun T : Finset V => f T + (∑ v ∈ S \ T, u v) - (∑ v ∈ T \ S, l v))
        (Finset.mem_univ S)
    simpa only [Finset.sdiff_self, Finset.sum_empty, add_zero, sub_zero] using h
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hfb0 : fb ∅ = 0 := by
    have h1 := hx_fb ∅
    have h2 := hfb_le ∅
    simp only [Finset.sum_empty, hf0] at h1 h2
    nlinarith
  have hfb_univ : fb Finset.univ = f Finset.univ := by
    have h1 := hx_fb Finset.univ
    have h2 := hfb_le Finset.univ
    rw [hx.1] at h1
    nlinarith
  have hx_base : InIntBasePoly (fun S => (k : ℤ) * fb S) x :=
    ⟨by dsimp only; rw [hfb_univ, hx.1], hx_fb⟩
  obtain ⟨xs, hxs_base, hxs_sum⟩ := basePoly_idp hfb0 hfb_sub hk hx_base
  refine ⟨xs, fun j => ⟨⟨?_, fun S => le_trans ((hxs_base j).2 S) (hfb_le S)⟩, fun v => ?_⟩,
    hxs_sum⟩
  · rw [← hfb_univ, (hxs_base j).1]
  · constructor
    · have hle := (hxs_base j).2 (Finset.univ.erase v)
      have hconv : fb (Finset.univ.erase v) ≤ f Finset.univ - l v := by
        have h : fb (Finset.univ.erase v) ≤
            f Finset.univ + (∑ w ∈ (Finset.univ.erase v) \ Finset.univ, u w) -
              (∑ w ∈ Finset.univ \ (Finset.univ.erase v), l w) :=
          Finset.inf'_le
            (fun T : Finset V =>
              f T + (∑ w ∈ (Finset.univ.erase v) \ T, u w) -
                (∑ w ∈ T \ (Finset.univ.erase v), l w))
            (Finset.mem_univ Finset.univ)
        have hs1 : (Finset.univ.erase v) \ Finset.univ = ∅ := by ext w; simp
        have hs2 : Finset.univ \ (Finset.univ.erase v) = {v} := by ext w; simp [eq_comm]
        rw [hs1, hs2, Finset.sum_empty, Finset.sum_singleton, add_zero] at h
        exact h
      have hsplit : xs j v + ∑ w ∈ Finset.univ.erase v, xs j w = ∑ w : V, xs j w :=
        Finset.add_sum_erase Finset.univ (xs j) (Finset.mem_univ v)
      have htot : ∑ w : V, xs j w = f Finset.univ := by rw [(hxs_base j).1, hfb_univ]
      linarith
    · have hle := (hxs_base j).2 {v}
      have hconv : fb {v} ≤ u v := by
        have h : fb {v} ≤ f ∅ + (∑ w ∈ ({v} : Finset V) \ ∅, u w) -
            (∑ w ∈ (∅ : Finset V) \ {v}, l w) :=
          Finset.inf'_le
            (fun T : Finset V =>
              f T + (∑ w ∈ ({v} : Finset V) \ T, u w) - (∑ w ∈ T \ {v}, l w))
            (Finset.mem_univ ∅)
        simpa only [hf0, Finset.sdiff_empty, Finset.empty_sdiff, Finset.sum_singleton,
          Finset.sum_empty, zero_add, sub_zero] using h
      simp only [Finset.sum_singleton] at hle
      linarith

/--
info: 'DATG.Core.CrossingPolymatroidIDP.boxBasePoly_idp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms boxBasePoly_idp

/-- **Theorem 1.6 (`gPolymatroid_box_plank_idp` — Universal Box+Plank `g`-Polymatroid IDP):**
For any integer paramodular pair `(p, b)` on `E`, box bounds `l ≤ u`, plank bounds `α ≤ β`, `k ≥ 1`,
and `x ∈ Q_ℤ(k p, k b) ∩ [k l, k u] ∩ {z | k α ≤ ∑ z ≤ k β}`, `x` splits as a sum of `k` integer
points in `Q_ℤ(p, b) ∩ [l, u] ∩ {z | α ≤ ∑ z ≤ β}`. -/
theorem gPolymatroid_box_plank_idp {E : Type*} [Fintype E] [DecidableEq E]
    {p b : Finset E → ℤ} (hpb : IsParamodularPair p b)
    {l u : E → ℤ} (hlu : ∀ e, l e ≤ u e) {α β : ℤ}
    {k : ℕ} (hk : 1 ≤ k) {x : E → ℤ}
    (hx : InIntGPolymatroid (fun S => (k : ℤ) * p S) (fun S => (k : ℤ) * b S) x)
    (hbox : ∀ e : E, (k : ℤ) * l e ≤ x e ∧ x e ≤ (k : ℤ) * u e)
    (hplank : (k : ℤ) * α ≤ (∑ e : E, x e) ∧ (∑ e : E, x e) ≤ (k : ℤ) * β) :
    ∃ xs : Fin k → (E → ℤ),
      (∀ j : Fin k, InIntGPolymatroid p b (xs j) ∧
        (∀ e, l e ≤ xs j e ∧ xs j e ≤ u e) ∧
        (α ≤ (∑ e : E, xs j e) ∧ (∑ e : E, xs j e) ≤ β)) ∧
      (∀ e : E, ∑ j : Fin k, xs j e = x e) := by
  have hlift := gPolymatroid_basePoly_lift hpb
  rcases hlift with ⟨⟨hf0, _, hf_sub⟩, hiff, hsurj⟩
  let l' : Option E → ℤ := fun o => Option.elim o (max (-b Finset.univ) (-β)) l
  let u' : Option E → ℤ := fun o => Option.elim o (min (-p Finset.univ) (-α)) u
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hlu' : ∀ o : Option E, l' o ≤ u' o := by
    intro o
    cases o with
    | none =>
      dsimp only [l', u', Option.elim_none]
      have hp_univ := (hx Finset.univ).1
      have hb_univ := (hx Finset.univ).2
      have h1 : -b Finset.univ ≤ -p Finset.univ := by nlinarith
      have h2 : -b Finset.univ ≤ -α := by nlinarith [hplank.1]
      have h3 : -β ≤ -p Finset.univ := by nlinarith [hplank.2]
      have h4 : -β ≤ -α := by nlinarith [hplank.1, hplank.2]
      omega
    | some e => exact hlu e
  have hbox' : ∀ o : Option E,
      (k : ℤ) * l' o ≤ slackLiftVec x o ∧ slackLiftVec x o ≤ (k : ℤ) * u' o := by
    intro o
    cases o with
    | none =>
      dsimp only [l', u', slackLiftVec, Option.elim_none]
      have hp_univ := (hx Finset.univ).1
      have hb_univ := (hx Finset.univ).2
      constructor
      · rw [mul_max_of_nonneg _ _ (le_of_lt hk_pos)]
        exact max_le (by linarith) (by linarith [hplank.2])
      · rw [mul_min_of_nonneg _ _ (le_of_lt hk_pos)]
        exact le_min (by linarith) (by linarith [hplank.1])
    | some e => exact hbox e
  have hx_base := (hiff k x).mp hx
  obtain ⟨ys, hys, hys_sum⟩ := boxBasePoly_idp hf0 hf_sub hlu' hk hx_base hbox'
  refine ⟨fun j e => ys j (some e), fun j => ?_, fun e => hys_sum (some e)⟩
  have hy_eq : ys j = slackLiftVec (fun e => ys j (some e)) := by
    have h1 := (hys j).1
    have h1' : InIntBasePoly (fun X => ((1 : ℕ) : ℤ) * slackLiftFn p b X) (ys j) := by
      simpa using h1
    exact hsurj 1 (ys j) h1'
  have hgp : InIntGPolymatroid p b (fun e => ys j (some e)) := by
    have h1 : InIntBasePoly (fun X => ((1 : ℕ) : ℤ) * slackLiftFn p b X)
        (slackLiftVec (fun e => ys j (some e))) := by
      simpa [← hy_eq] using (hys j).1
    have h2 := (hiff 1 (fun e => ys j (some e))).mpr h1
    simpa [InIntGPolymatroid] using h2
  have hnone := (hys j).2 none
  rw [hy_eq] at hnone
  dsimp only [l', u', slackLiftVec, Option.elim_none] at hnone
  refine ⟨hgp, fun e => (hys j).2 (some e), ?_, ?_⟩
  · have := le_trans hnone.2 (min_le_right _ _)
    linarith
  · have := le_trans (le_max_right _ _) hnone.1
    linarith

/--
info: 'DATG.Core.CrossingPolymatroidIDP.gPolymatroid_box_plank_idp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gPolymatroid_box_plank_idp

/-- **Theorem 1.7 (`frank_gPolymatroid_intersection` — Frank 1984 `g`-Polymatroid Intersection):**
Two integer `g`-polymatroids `Q_ℤ(p₁, b₁)` and `Q_ℤ(p₂, b₂)` share an integer point if and only
if `p₁(S) ≤ b₂(S)` and `p₂(S) ≤ b₁(S)` for every subset `S ⊆ E`. -/
theorem frank_gPolymatroid_intersection {E : Type*} [Finite E] [DecidableEq E]
    {p₁ b₁ p₂ b₂ : Finset E → ℤ}
    (h1 : IsParamodularPair p₁ b₁) (h2 : IsParamodularPair p₂ b₂) :
    (∃ x : E → ℤ, InIntGPolymatroid p₁ b₁ x ∧ InIntGPolymatroid p₂ b₂ x) ↔
      (∀ S : Finset E, p₁ S ≤ b₂ S ∧ p₂ S ≤ b₁ S) := by
  have : Fintype E := Fintype.ofFinite E
  constructor
  · rintro ⟨x, hx1, hx2⟩ S
    exact ⟨le_trans (hx1 S).1 (hx2 S).2, le_trans (hx2 S).1 (hx1 S).2⟩
  · intro hcompat
    rcases gPolymatroid_basePoly_lift h1 with ⟨⟨hf1_0, hf1_u, hf1_sub⟩, hiff1, hsurj1⟩
    rcases gPolymatroid_basePoly_lift h2 with ⟨⟨hf2_0, hf2_u, hf2_sub⟩, hiff2, _⟩
    let g₂ : Finset (Option E) → ℤ := fun X => -slackLiftFn p₂ b₂ (Finset.univ \ X)
    have hg₂_0 : g₂ ∅ = 0 := by simp [g₂, hf2_u]
    have hg₂_u : g₂ Finset.univ = 0 := by simp [g₂, hf2_0]
    have hg₂_super : IsIntSupermodular g₂ := by
      intro A B
      dsimp only [g₂]
      rw [sdiff_inter_eq, sdiff_union_eq]
      linarith [hf2_sub (Finset.univ \ A) (Finset.univ \ B)]
    have hg₂_le : ∀ X : Finset (Option E), g₂ X ≤ slackLiftFn p₁ b₁ X := by
      intro X
      dsimp only [g₂, slackLiftFn]
      have hopt_sdiff : optGround (Finset.univ \ X) = Finset.univ \ optGround X := by
        ext e; simp [optGround]
      by_cases hnone : (none : Option E) ∈ X
      · have hnone' : (none : Option E) ∉ Finset.univ \ X := by simp [hnone]
        simp only [hnone, hnone', ↓reduceIte, hopt_sdiff]
        linarith [(hcompat (Finset.univ \ optGround X)).1]
      · have hnone' : (none : Option E) ∈ Finset.univ \ X := by simp [hnone]
        simp only [hnone, hnone', ↓reduceIte, hopt_sdiff]
        have hsdiff2 : Finset.univ \ (Finset.univ \ optGround X) = optGround X := by
          ext e; simp
        rw [hsdiff2, neg_neg]
        exact (hcompat (optGround X)).2
    obtain ⟨y, hy⟩ := frank_discrete_separation hg₂_0 hf1_0 hg₂_super hf1_sub hg₂_le
    have hsum_y : ∑ o : Option E, y o = 0 := by
      have hlo := (hy Finset.univ).1
      have hhi := (hy Finset.univ).2
      rw [hg₂_u] at hlo
      rw [hf1_u] at hhi
      omega
    have hy1 : InIntBasePoly (fun X => ((1 : ℕ) : ℤ) * slackLiftFn p₁ b₁ X) y := by
      refine ⟨by simpa [hf1_u] using hsum_y, fun X => by simpa using (hy X).2⟩
    have hy2 : InIntBasePoly (fun X => ((1 : ℕ) : ℤ) * slackLiftFn p₂ b₂ X) y := by
      refine ⟨by simpa [hf2_u] using hsum_y, fun X => ?_⟩
      have hlo := (hy (Finset.univ \ X)).1
      dsimp only [g₂] at hlo
      have hsdiff2 : Finset.univ \ (Finset.univ \ X) = X := by ext o; simp
      rw [hsdiff2] at hlo
      have hcomp : (∑ o ∈ Finset.univ \ X, y o) + (∑ o ∈ X, y o) = ∑ o : Option E, y o :=
        Finset.sum_sdiff (Finset.subset_univ X)
      simp only [Nat.cast_one, one_mul]
      linarith
    have hy_eq : y = slackLiftVec (fun e => y (some e)) := hsurj1 1 y hy1
    rw [hy_eq] at hy1 hy2
    refine ⟨fun e => y (some e), ?_, ?_⟩
    · simpa [InIntGPolymatroid] using (hiff1 1 (fun e => y (some e))).mpr hy1
    · simpa [InIntGPolymatroid] using (hiff2 1 (fun e => y (some e))).mpr hy2

/--
info: 'DATG.Core.CrossingPolymatroidIDP.frank_gPolymatroid_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frank_gPolymatroid_intersection

end DiscreteSeparationAndGPolymatroids

/-! ### Two-Laminar Arc-Cut Total Unimodularity (Ghouila-Houri) & Woodall `g`-Polymatroid Bridge -/

section TwoLaminarTUAndWoodall

/-- Total unimodularity of an integer matrix `M : Matrix R C ℤ`. -/
def IsTotallyUnimodular {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → R) (c : Fin k → C), (M.submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Ghouila-Houri's equitable `±1` row-signing condition. -/
def HasEquitableRowSigning {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (S : Finset R), S.Nonempty →
    ∃ ε : R → ℤ,
      (∀ r ∈ S, ε r = 1 ∨ ε r = -1) ∧
      ∀ c : C, (∑ r ∈ S, ε r * M r c) ∈ ({-1, 0, 1} : Set ℤ)

/-- A laminar family of finite subsets: any two members are disjoint or comparable by inclusion. -/
def IsLaminar {A : Type*} [DecidableEq A] (ℒ : Finset (Finset A)) : Prop :=
  ∀ S ∈ ℒ, ∀ T ∈ ℒ, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S

/-- The `{0, 1}`-incidence matrix of the disjoint union of two set families `ℒ₁, ℒ₂` on `A`. -/
def twoFamilyIncidenceMat {A : Type*} [DecidableEq A] (ℒ₁ ℒ₂ : Finset (Finset A)) :
    Matrix ({S // S ∈ ℒ₁} ⊕ {S // S ∈ ℒ₂}) A ℤ
  | Sum.inl S, a => if a ∈ S.1 then 1 else 0
  | Sum.inr S, a => if a ∈ S.1 then 1 else 0

/-- Minimal finite multidigraph structure for self-contained Woodall dijoin packing statements. -/
structure MultiDigraph (V A : Type*) where
  /-- Source vertex of each arc. -/
  tail : A → V
  /-- Target vertex of each arc. -/
  head : A → V

/-- A nontrivial dicut shore `U ⊆ V` with no incoming arcs. -/
def IsDicutShore {V A : Type*} [Fintype V] (D : MultiDigraph V A) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ ∀ a : A, D.tail a ∉ U → D.head a ∉ U

/-- The directed cut `δ^+(U)` leaving a vertex set `U`. -/
def dicut {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.tail a ∈ U ∧ D.head a ∉ U

/-- A dijoin of `D`: an arc subset hitting every directed cut. -/
def IsDijoin {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → (J ∩ dicut D U).Nonempty

/-- Existence of a `k`-dijoin packing within integer arc capacities `w : A → ℕ`. -/
def HasWeightedDijoinPacking {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset A,
    (∀ j : Fin k, IsDijoin D (J j)) ∧
    ∀ a : A, (∑ j : Fin k, if a ∈ J j then (1 : ℕ) else 0) ≤ w a

private lemma mem_pm_one_zero_iff (z : ℤ) :
    z ∈ ({-1, 0, 1} : Set ℤ) ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mul_mem_pm_one_zero {a b : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Set ℤ)) (hb : b ∈ ({-1, 0, 1} : Set ℤ)) :
    a * b ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_pm_one_zero_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private lemma neg_one_pow_mem_pm_one_zero (n : ℕ) :
    ((-1 : ℤ) ^ n) ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, pow_mul]; norm_num
  · rw [pow_succ, pow_mul]; norm_num

private lemma adjugate_zero_eq_minor {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) :
    B.adjugate 0 i = (-1 : ℤ) ^ i.val * (B.submatrix i.succAbove Fin.succ).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
  have hsingle :
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i.val + j.val) * (B.updateRow i (Pi.single 0 1)) i j *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove j.succAbove).det =
        (-1 : ℤ) ^ (i.val + (0 : Fin (n + 1)).val) *
          (B.updateRow i (Pi.single 0 1)) i 0 *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove
            (0 : Fin (n + 1)).succAbove).det := by
    refine Finset.sum_eq_single 0
      (fun j _ hne => by simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne])
      (fun h => absurd (Finset.mem_univ 0) h)
  rw [hsingle]
  have hsub : (B.updateRow i (Pi.single 0 1)).submatrix i.succAbove (0 : Fin (n + 1)).succAbove =
      B.submatrix i.succAbove Fin.succ := by
    ext k l; simp [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [hsub]
  simp [Matrix.updateRow_self]

/-- Self-contained pure-`ℤ` proof of Ghouila-Houri sufficiency (1962). -/
private lemma isTotallyUnimodular_of_equitableRowSigning {R C : Type*}
    {M : Matrix R C ℤ} (hM : HasEquitableRowSigning M) : IsTotallyUnimodular M := by
  classical
  intro k
  induction k with
  | zero => intro r c; simp
  | succ n ih =>
    intro r c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix r c
    change B.det ∈ ({-1, 0, 1} : Set ℤ)
    by_cases hdet0 : B.det = 0
    · rw [hdet0]; simp
    · have hr_inj : Function.Injective r := by
        intro i j hij
        by_contra hne
        exact hdet0 (Matrix.det_zero_of_row_eq hne (by ext l; simp [B, hij]))
      let u : Fin (n + 1) → ℤ := fun i => B.adjugate 0 i
      have hu_mem : ∀ i : Fin (n + 1), u i ∈ ({-1, 0, 1} : Set ℤ) := by
        intro i
        dsimp only [u]
        rw [adjugate_zero_eq_minor]
        exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero i.val) (ih _ _)
      have huB : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), u i * B i j =
          if (0 : Fin (n + 1)) = j then B.det else 0 := by
        intro j
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, u] using
          congrFun (congrFun (Matrix.adjugate_mul B) 0) j
      let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => u i ≠ 0
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hu0 : ∀ i, u i = 0 := fun i => by
          by_contra hne
          have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        have h0 := huB 0
        simp [hu0] at h0
        exact hdet0 h0.symm
      obtain ⟨ε, hε_pm, hε_sum⟩ := hM (I.image r) (hI_ne.image r)
      let e : Fin (n + 1) → ℤ := fun i => if i ∈ I then ε (r i) else 0
      let v : Fin (n + 1) → ℤ := fun j => ∑ i : Fin (n + 1), e i * B i j
      have hv_mem : ∀ j : Fin (n + 1), v j ∈ ({-1, 0, 1} : Set ℤ) := by
        intro j
        have heq : v j = ∑ x ∈ I.image r, ε x * M x (c j) := by
          rw [Finset.sum_image (fun a _ b _ hab => hr_inj hab)]
          dsimp only [v, e, B]
          simp only [ite_mul, zero_mul, Matrix.submatrix_apply, Finset.sum_ite_mem,
            Finset.univ_inter]
        rw [heq]
        exact hε_sum (c j)
      have hmod2_i : ∀ i : Fin (n + 1), (2 : ℤ) ∣ (e i - u i) := by
        intro i
        by_cases hi : i ∈ I
        · have hu_ne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hu_pm : u i = -1 ∨ u i = 1 := by
            have := (mem_pm_one_zero_iff (u i)).mp (hu_mem i); tauto
          have he_pm : e i = 1 ∨ e i = -1 := by
            simpa [e, hi] using hε_pm (r i) (Finset.mem_image_of_mem r hi)
          rcases hu_pm with h1 | h1 <;> rcases he_pm with h2 | h2 <;> rw [h1, h2] <;> norm_num
        · have hu0 : u i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [e, hi, hu0]
      have hv_zero : ∀ j : Fin (n + 1), j ≠ 0 → v j = 0 := by
        intro j hj
        have h2 : (2 : ℤ) ∣ v j := by
          have hdiff : v j - ∑ i : Fin (n + 1), u i * B i j =
              ∑ i : Fin (n + 1), (e i - u i) * B i j := by
            dsimp only [v]; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have huBj : ∑ i : Fin (n + 1), u i * B i j = 0 := by
            simpa [Ne.symm hj] using huB j
          rw [huBj, sub_zero] at hdiff
          rw [hdiff]
          exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hmod2_i i) (B i j)
        have hmem := (mem_pm_one_zero_iff (v j)).mp (hv_mem j)
        rcases hmem with h1 | h1 | h1 <;> omega
      have hkey : ∀ i : Fin (n + 1), B.det * e i = v 0 * u i := by
        intro i
        have h1 : ∑ j : Fin (n + 1), v j * B.adjugate j i = v 0 * u i :=
          Finset.sum_eq_single 0 (fun j _ hj => by simp [hv_zero j hj])
            (fun h => absurd (Finset.mem_univ 0) h)
        have h2 : ∑ j : Fin (n + 1), v j * B.adjugate j i = B.det * e i := by
          calc ∑ j : Fin (n + 1), v j * B.adjugate j i
              = ∑ j : Fin (n + 1), ∑ l : Fin (n + 1), e l * (B l j * B.adjugate j i) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [v]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ l : Fin (n + 1), e l * ∑ j : Fin (n + 1), B l j * B.adjugate j i := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
            _ = ∑ l : Fin (n + 1), e l * (if l = i then B.det else 0) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  congr 1
                  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
                    congrFun (congrFun (Matrix.mul_adjugate B) l) i
            _ = B.det * e i := by
                  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
                    (fun h => absurd (Finset.mem_univ i) h)]
                  simp [mul_comm]
        linarith
      obtain ⟨i₀, hi₀⟩ := hI_ne
      have hu_ne : u i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hu_pm : u i₀ = -1 ∨ u i₀ = 1 := by
        have := (mem_pm_one_zero_iff (u i₀)).mp (hu_mem i₀); tauto
      have he_pm : e i₀ = 1 ∨ e i₀ = -1 := by
        simpa [e, hi₀] using hε_pm (r i₀) (Finset.mem_image_of_mem r hi₀)
      have hv0_mem := (mem_pm_one_zero_iff (v 0)).mp (hv_mem 0)
      have hEq := hkey i₀
      rw [mem_pm_one_zero_iff]
      rcases hu_pm with h1 | h1 <;> rcases he_pm with h2 | h2 <;>
        rcases hv0_mem with h3 | h3 | h3 <;> rw [h1, h2, h3] at hEq <;> omega

private lemma sum_neg_one_pow_range (m : ℕ) :
    (∑ d ∈ Finset.range m, (-1 : ℤ) ^ d) = if m % 2 = 0 then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) % 2 = 0 := by omega
      have h2 : ¬ (k + k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (k + k) = 1 := by rw [show k + k = 2 * k by omega, pow_mul]; norm_num
      simp [h1, h2, hpow]
    · have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [h2, hpow]

private lemma laminar_altDepth_col_sum {A : Type*} [DecidableEq A]
    (R : Finset (Finset A)) (hR : IsLaminar R) (a : A) :
    (∑ S ∈ R, (-1 : ℤ) ^ ((R.filter fun T => S ⊂ T).card) * (if a ∈ S then 1 else 0)) ∈
      ({0, 1} : Set ℤ) := by
  let C : Finset (Finset A) := R.filter fun S => a ∈ S
  let depth : Finset A → ℕ := fun S => (R.filter fun T => S ⊂ T).card
  have hsum_eq :
      (∑ S ∈ R, (-1 : ℤ) ^ depth S * (if a ∈ S then 1 else 0)) =
        ∑ S ∈ C, (-1 : ℤ) ^ depth S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hsum_eq]
  have hdepth_C : ∀ S ∈ C, depth S = (C.filter fun T => S ⊂ T).card := by
    intro S hS
    dsimp only [depth]
    congr 1
    ext T
    simp only [Finset.mem_filter, C]
    constructor
    · rintro ⟨hTR, hST⟩
      exact ⟨⟨hTR, hST.1 (Finset.mem_filter.mp hS).2⟩, hST⟩
    · rintro ⟨⟨hTR, _⟩, hST⟩
      exact ⟨hTR, hST⟩
  have hcomp : ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S := by
    intro S hS T hT
    rcases Finset.mem_filter.mp hS with ⟨hSR, haS⟩
    rcases Finset.mem_filter.mp hT with ⟨hTR, haT⟩
    rcases hR S hSR T hTR with hdisj | h1 | h2
    · exact False.elim (Finset.disjoint_left.mp hdisj haS haT)
    · exact Or.inl h1
    · exact Or.inr h2
  have hinj : Set.InjOn depth (C : Set (Finset A)) := by
    intro S hS T hT hEq
    by_contra hne
    rcases hcomp S hS T hT with hST | hTS
    · have hss : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩
      have hsub : C.filter (fun U => T ⊂ U) ⊂ C.filter (fun U => S ⊂ U) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨T, Finset.mem_filter.mpr ⟨hT, hss⟩,
            fun h => lt_irrefl T (Finset.mem_filter.mp h).2⟩
        · intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUC, hTU⟩
          exact Finset.mem_filter.mpr ⟨hUC, lt_trans hss hTU⟩
      have hlt := Finset.card_lt_card hsub
      rw [← hdepth_C S hS, ← hdepth_C T hT] at hlt
      omega
    · have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, Ne.symm hne⟩
      have hsub : C.filter (fun U => S ⊂ U) ⊂ C.filter (fun U => T ⊂ U) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨S, Finset.mem_filter.mpr ⟨hS, hss⟩,
            fun h => lt_irrefl S (Finset.mem_filter.mp h).2⟩
        · intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUC, hSU⟩
          exact Finset.mem_filter.mpr ⟨hUC, lt_trans hss hSU⟩
      have hlt := Finset.card_lt_card hsub
      rw [← hdepth_C S hS, ← hdepth_C T hT] at hlt
      omega
  have himg_sub : C.image depth ⊆ Finset.range C.card := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
    rw [Finset.mem_range, hdepth_C S hS]
    have hsub : C.filter (fun T => S ⊂ T) ⊆ C.erase S := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTC, hST⟩
      exact Finset.mem_erase.mpr ⟨ne_of_gt hST, hTC⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_lt_of_mem hS
    omega
  have himg_eq : C.image depth = Finset.range C.card :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
  have hreindex : (∑ S ∈ C, (-1 : ℤ) ^ depth S) = ∑ d ∈ Finset.range C.card, (-1 : ℤ) ^ d := by
    rw [← himg_eq, Finset.sum_image hinj]
  rw [hreindex, sum_neg_one_pow_range]
  split_ifs <;> simp

/-- **Theorems 1.9–1.10 (`two_laminar_arcSets_tu_and_woodall_idp`):**
1. **Two-Laminar Arc-Cut Ghouila-Houri TU:** For any two laminar arc-set families `ℒ₁, ℒ₂ ⊆ 2^A`,
   alternating-depth row signing proves `HasEquitableRowSigning` and hence `IsTotallyUnimodular`
   for `twoFamilyIncidenceMat ℒ₁ ℒ₂`.
2. **Woodall All-`k` `g`-Polymatroid Dijoin Packing Upgrade:** For any multidigraph `D`, capacities
   `w : A → ℕ`, and `k ≥ 1`, if an integer paramodular pair `(p, b)` on `A` models the dijoin
   polytope (`w' = min(w, k) ∈ Q_ℤ(k p, k b)` and every `z ∈ Q_ℤ(p, b) ∩ [0, 1]^A` hits every
   dicut), then `D` admits an exact `k`-dijoin packing within `w`. -/
theorem two_laminar_arcSets_tu_and_woodall_idp {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (ℒ₁ ℒ₂ : Finset (Finset A)) (hL1 : IsLaminar ℒ₁) (hL2 : IsLaminar ℒ₂)
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p b : Finset A → ℤ) (hpb : IsParamodularPair p b)
    (hw_mem : InIntGPolymatroid (fun S => (k : ℤ) * p S) (fun S => (k : ℤ) * b S)
      (fun a => ((min (w a) k : ℕ) : ℤ)))
    (hcover : ∀ z : A → ℤ, InIntGPolymatroid p b z → (∀ a, 0 ≤ z a ∧ z a ≤ 1) →
      ∀ U : Finset V, IsDicutShore D U → 1 ≤ ∑ a ∈ dicut D U, z a) :
    IsTotallyUnimodular (twoFamilyIncidenceMat ℒ₁ ℒ₂) ∧ HasWeightedDijoinPacking D w k := by
  constructor
  · apply isTotallyUnimodular_of_equitableRowSigning
    intro S _
    let R₁ : Finset (Finset A) := ℒ₁.filter fun X => ∃ h : X ∈ ℒ₁, Sum.inl ⟨X, h⟩ ∈ S
    let R₂ : Finset (Finset A) := ℒ₂.filter fun X => ∃ h : X ∈ ℒ₂, Sum.inr ⟨X, h⟩ ∈ S
    have hR₁ : IsLaminar R₁ := fun X hX Y hY =>
      hL1 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1
    have hR₂ : IsLaminar R₂ := fun X hX Y hY =>
      hL2 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1
    let ε : ({X // X ∈ ℒ₁} ⊕ {X // X ∈ ℒ₂}) → ℤ
      | Sum.inl X => (-1 : ℤ) ^ ((R₁.filter fun T => X.1 ⊂ T).card)
      | Sum.inr X => -((-1 : ℤ) ^ ((R₂.filter fun T => X.1 ⊂ T).card))
    refine ⟨ε, ?_, ?_⟩
    · intro r _
      cases r with
      | inl X =>
        dsimp only [ε]
        have h := (mem_pm_one_zero_iff ((-1 : ℤ) ^ ((R₁.filter fun T => X.1 ⊂ T).card))).mp
          (neg_one_pow_mem_pm_one_zero _)
        have hne : (-1 : ℤ) ^ ((R₁.filter fun T => X.1 ⊂ T).card) ≠ 0 := by positivity
        tauto
      | inr X =>
        dsimp only [ε]
        have h := (mem_pm_one_zero_iff ((-1 : ℤ) ^ ((R₂.filter fun T => X.1 ⊂ T).card))).mp
          (neg_one_pow_mem_pm_one_zero _)
        have hne : (-1 : ℤ) ^ ((R₂.filter fun T => X.1 ⊂ T).card) ≠ 0 := by positivity
        rcases h with h1 | h1 | h1
        · left; omega
        · exact (hne h1).elim
        · right; omega
    · intro a
      let SL := S.filter fun r => r.isLeft = true
      let SR := S.filter fun r => r.isRight = true
      have hsplit : (∑ r ∈ S, ε r * twoFamilyIncidenceMat ℒ₁ ℒ₂ r a) =
          (∑ X ∈ R₁, (-1 : ℤ) ^ ((R₁.filter fun T => X ⊂ T).card) * (if a ∈ X then 1 else 0)) -
          (∑ X ∈ R₂, (-1 : ℤ) ^ ((R₂.filter fun T => X ⊂ T).card) * (if a ∈ X then 1 else 0)) := by
        have hdisj : Disjoint SL SR :=
          Finset.disjoint_filter.mpr fun r _ h1 h2 => by cases r <;> simp at h1 h2
        have hunion : S = SL ∪ SR := by
          ext r; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
          cases r <;> simp
        conv_lhs => rw [hunion, Finset.sum_union hdisj]
        have hl : (∑ r ∈ SL, ε r * twoFamilyIncidenceMat ℒ₁ ℒ₂ r a) =
            ∑ X ∈ R₁, (-1 : ℤ) ^ ((R₁.filter fun T => X ⊂ T).card) * (if a ∈ X then 1 else 0) := by
          refine Finset.sum_bij (fun r _ => match r with
            | Sum.inl X => X.1
            | Sum.inr _ => ∅) ?_ ?_ ?_ ?_
          · intro r hr
            cases r with
            | inl X => exact Finset.mem_filter.mpr ⟨X.2, X.2, (Finset.mem_filter.mp hr).1⟩
            | inr X => simp [SL] at hr
          · intro r₁ hr₁ r₂ hr₂ hEq
            cases r₁ with
            | inr _ => simp [SL] at hr₁
            | inl X₁ =>
              cases r₂ with
              | inr _ => simp [SL] at hr₂
              | inl X₂ => exact congrArg Sum.inl (Subtype.ext hEq)
          · intro X hX
            rcases Finset.mem_filter.mp hX with ⟨_, hXL, hmem⟩
            exact ⟨Sum.inl ⟨X, hXL⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          · intro r hr
            cases r with
            | inl X => rfl
            | inr _ => simp [SL] at hr
        have hr_sum : (∑ r ∈ SR, ε r * twoFamilyIncidenceMat ℒ₁ ℒ₂ r a) =
            -(∑ X ∈ R₂,
              (-1 : ℤ) ^ ((R₂.filter fun T => X ⊂ T).card) * (if a ∈ X then 1 else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r _ => match r with
            | Sum.inr X => X.1
            | Sum.inl _ => ∅) ?_ ?_ ?_ ?_
          · intro r hr
            cases r with
            | inr X => exact Finset.mem_filter.mpr ⟨X.2, X.2, (Finset.mem_filter.mp hr).1⟩
            | inl X => simp [SR] at hr
          · intro r₁ hr₁ r₂ hr₂ hEq
            cases r₁ with
            | inl _ => simp [SR] at hr₁
            | inr X₁ =>
              cases r₂ with
              | inl _ => simp [SR] at hr₂
              | inr X₂ => exact congrArg Sum.inr (Subtype.ext hEq)
          · intro X hX
            rcases Finset.mem_filter.mp hX with ⟨_, hXL, hmem⟩
            exact ⟨Sum.inr ⟨X, hXL⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
          · intro r hr
            cases r with
            | inr X =>
              dsimp only [ε, twoFamilyIncidenceMat]
              split_ifs <;> ring
            | inl _ => simp [SR] at hr
        rw [hl, hr_sum]
        ring
      rw [hsplit]
      have h1 := laminar_altDepth_col_sum R₁ hR₁ a
      have h2 := laminar_altDepth_col_sum R₂ hR₂ a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢
      omega
  · let w' : A → ℤ := fun a => ((min (w a) k : ℕ) : ℤ)
    have hbox : ∀ a : A, (k : ℤ) * 0 ≤ w' a ∧ w' a ≤ (k : ℤ) * 1 := by
      intro a
      dsimp only [w']
      have hle : min (w a) k ≤ k := Nat.min_le_right _ _
      omega
    have hplank : (k : ℤ) * 0 ≤ (∑ a : A, w' a) ∧
        (∑ a : A, w' a) ≤ (k : ℤ) * (Fintype.card A : ℤ) := by
      constructor
      · simp only [mul_zero]
        exact Finset.sum_nonneg fun a _ => by linarith [(hbox a).1]
      · calc (∑ a : A, w' a)
            ≤ ∑ _a : A, (k : ℤ) := Finset.sum_le_sum fun a _ => by linarith [(hbox a).2]
          _ = (k : ℤ) * (Fintype.card A : ℤ) := by simp [Finset.sum_const, mul_comm]
    obtain ⟨xs, hxs, hxs_sum⟩ := gPolymatroid_box_plank_idp hpb (l := fun _ => 0) (u := fun _ => 1)
      (fun _ => by omega) hk hw_mem hbox hplank
    let J : Fin k → Finset A := fun j => Finset.univ.filter fun a => xs j a = 1
    refine ⟨J, fun j U hU => ?_, fun a => ?_⟩
    · have h1 := hcover (xs j) (hxs j).1 (hxs j).2.1 U hU
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : ∑ a ∈ dicut D U, xs j a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hbd := (hxs j).2.1 a
        have hne1 : xs j a ≠ 1 := by
          intro hEq
          have hmem : a ∈ J j ∩ dicut D U :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hEq⟩, ha⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty a hmem
        omega
      omega
    · have hcast : ((∑ j : Fin k, if a ∈ J j then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ((min (w a) k : ℕ) : ℤ) := by
        rw [← hxs_sum a]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbd := (hxs j).2.1 a
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 <;> omega
      have hle : min (w a) k ≤ w a := Nat.min_le_left _ _
      omega

/--
info: 'DATG.Core.CrossingPolymatroidIDP.two_laminar_arcSets_tu_and_woodall_idp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_laminar_arcSets_tu_and_woodall_idp

end TwoLaminarTUAndWoodall

/-! ## Section 2: Schrijver Supermodular Coloring (1985) & Exact Non-IDP Obstructions -/

section SchrijverSupermodularColoring

/-- An intersecting family of nonempty subsets of `E`: closed under intersection and union of
any two intersecting members. -/
def IsIntersectingFamily {E : Type*} [DecidableEq E] (ℱ : Finset (Finset E)) : Prop :=
  (∀ X ∈ ℱ, X.Nonempty) ∧
    ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty → A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ

/-- Intersecting supermodularity of `p : Finset E → ℤ` on `ℱ`. -/
def IsIntersectingSupermodular {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (p : Finset E → ℤ) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty → p A + p B ≤ p (A ∩ B) + p (A ∪ B)

open Classical in
/-- Valid pairwise-disjoint subfamilies of `ℱ` contained in `W`. -/
private noncomputable def validPacks {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (W : Finset E) : Finset (Finset (Finset E)) :=
  ℱ.powerset.filter fun P => (∀ S ∈ P, S ⊆ W) ∧ (P : Set (Finset E)).PairwiseDisjoint id

private lemma mem_validPacks {E : Type*} [DecidableEq E]
    {ℱ : Finset (Finset E)} {W : Finset E} {P : Finset (Finset E)} :
    P ∈ validPacks ℱ W ↔
      (∀ S ∈ P, S ∈ ℱ) ∧ (∀ S ∈ P, S ⊆ W) ∧ (P : Set (Finset E)).PairwiseDisjoint id := by
  classical
  simp only [validPacks, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]

private lemma empty_mem_validPacks {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (W : Finset E) : (∅ : Finset (Finset E)) ∈ validPacks ℱ W :=
  mem_validPacks.mpr ⟨by simp, by simp, by simp⟩

private lemma validPacks_nonempty {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (W : Finset E) : (validPacks ℱ W).Nonempty :=
  ⟨∅, empty_mem_validPacks ℱ W⟩

/-- Supermodular packing score `φ(W) = max_{disjoint P ⊆ ℱ, ⋃ P ⊆ W} ∑_{S ∈ P} (p(S) - 1)`. -/
private noncomputable def packPhi {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (p : Finset E → ℤ) (W : Finset E) : ℤ :=
  (validPacks ℱ W).sup' (validPacks_nonempty ℱ W) fun P => ∑ S ∈ P, (p S - 1)

private lemma int_le_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℤ)
    {a : α} (ha : a ∈ s) : f a ≤ s.sup' hs f :=
  Finset.le_sup' f ha

private lemma int_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℤ)
    {a : α} (ha : a ∈ s) : s.inf' hs f ≤ f a :=
  Finset.inf'_le f ha

private lemma le_packPhi {E : Type*} [DecidableEq E]
    {ℱ : Finset (Finset E)} {p : Finset E → ℤ} {W : Finset E} {P : Finset (Finset E)}
    (hP : P ∈ validPacks ℱ W) : (∑ S ∈ P, (p S - 1)) ≤ packPhi ℱ p W :=
  int_le_sup' (validPacks_nonempty ℱ W) (fun Q : Finset (Finset E) => ∑ S ∈ Q, (p S - 1)) hP

private lemma packPhi_nonneg {E : Type*} [DecidableEq E]
    (ℱ : Finset (Finset E)) (p : Finset E → ℤ) (W : Finset E) : 0 ≤ packPhi ℱ p W := by
  have h := le_packPhi (p := p) (empty_mem_validPacks ℱ W)
  simpa only [Finset.sum_empty] using h

private lemma card_sq_uncross_strict {E : Type*} [DecidableEq E] {U V : Finset E}
    (hUV : ¬ U ⊆ V) (hVU : ¬ V ⊆ U) :
    U.card ^ 2 + V.card ^ 2 < (U ∩ V).card ^ 2 + (U ∪ V).card ^ 2 := by
  have ha : 1 ≤ (U \ V).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hUV)
  have hb : 1 ≤ (V \ U).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hVU)
  have hU : (U \ V).card + (U ∩ V).card = U.card := Finset.card_sdiff_add_card_inter U V
  have hV : (V \ U).card + (U ∩ V).card = V.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter V U
  have hUV_card : (U ∪ V).card + (U ∩ V).card = U.card + V.card :=
    Finset.card_union_add_card_inter U V
  nlinarith

private lemma multiset_map_card_sq_le {E : Type*} [Fintype E] (M : Multiset (Finset E)) :
    (M.map fun S => S.card ^ 2).sum ≤ M.card * (Fintype.card E) ^ 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    have hS : S.card ^ 2 ≤ (Fintype.card E) ^ 2 := Nat.pow_le_pow_left (Finset.card_le_univ S) 2
    omega

/-- Terminal laminar multiset decomposition: any laminar multiset `M` of sets in `ℱ` with
pointwise coverage `≤ 1_A + 1_B` splits into two valid disjoint packs in `A ∪ B` and `A ∩ B`. -/
private lemma laminar_multiset_split {E : Type*} [DecidableEq E]
    {ℱ : Finset (Finset E)} {p : Finset E → ℤ}
    (hF : IsIntersectingFamily ℱ) (A B : Finset E) (M : Multiset (Finset E))
    (hMF : ∀ S ∈ M, S ∈ ℱ)
    (hcov : ∀ e : E, (M.filter fun S => e ∈ S).card ≤
      (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0))
    (hlam : ∀ U ∈ M, ∀ V ∈ M, (U ∩ V).Nonempty → U ⊆ V ∨ V ⊆ U) :
    (M.map fun S => p S - 1).sum ≤ packPhi ℱ p (A ∩ B) + packPhi ℱ p (A ∪ B) := by
  classical
  let Pmax : Finset (Finset E) := M.toFinset.filter fun S => ∀ T ∈ M, S ⊆ T → T = S
  have hPmax_le : Pmax.val ≤ M := by
    rw [Multiset.le_iff_count]
    intro S
    by_cases hS : S ∈ Pmax
    · have h1 : Pmax.val.count S = 1 := Multiset.count_eq_one_of_mem Pmax.nodup hS
      have hpos : 1 ≤ M.count S :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1)
      omega
    · rw [Multiset.count_eq_zero.mpr hS]; omega
  let Minner : Multiset (Finset E) := M - Pmax.val
  have hM_split : M = Pmax.val + Minner := (add_tsub_cancel_of_le hPmax_le).symm
  have hex_max : ∀ S ∈ M, ∃ T ∈ Pmax, S ⊆ T := by
    intro S hSM
    let supS : Finset (Finset E) := M.toFinset.filter fun T => S ⊆ T
    have hne : supS.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hSM, le_rfl⟩⟩
    obtain ⟨T, hTsup, hTmax⟩ := Finset.exists_max_image supS Finset.card hne
    rcases Finset.mem_filter.mp hTsup with ⟨hTM, hST⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨hTM, fun U hUM hTU => ?_⟩, hST⟩
    have hUsup : U ∈ supS :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hUM, hST.trans hTU⟩
    exact (Finset.eq_of_subset_of_card_le hTU (hTmax U hUsup)).symm
  have hcard_pos_of_mem : ∀ {N : Multiset (Finset E)} {S : Finset E} {e : E},
      S ∈ N → e ∈ S → 1 ≤ (N.filter fun U => e ∈ U).card := fun hS he =>
    Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hS, he⟩⟩
  have hPmax_valid : Pmax ∈ validPacks ℱ (A ∪ B) := by
    rw [mem_validPacks]
    refine ⟨fun S hS => hMF S (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1), ?_, ?_⟩
    · intro S hS e heS
      have hSM : S ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1
      have hpos := hcard_pos_of_mem hSM heS
      have hle := hcov e
      rw [Finset.mem_union]
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp_all
    · intro S hS T hT hne
      have hSM : S ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1
      have hTM : T ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hT).1
      have hSmax := (Finset.mem_filter.mp hS).2
      have hTmax := (Finset.mem_filter.mp hT).2
      rw [Function.onFun, id_eq, Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hint : (S ∩ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
      rcases hlam S hSM T hTM hint with hST | hTS
      · exact hne (hSmax T hTM hST).symm
      · exact hne (hTmax S hSM hTS)
  have hMinner_cov : ∀ e : E, (Minner.filter fun S => e ∈ S).card ≤ 1 := by
    intro e
    by_contra hgt
    push Not at hgt
    have hpos : 0 < (Minner.filter fun S => e ∈ S).card := by omega
    obtain ⟨S, hSf⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    rcases Multiset.mem_filter.mp hSf with ⟨hSin, heS⟩
    have hSM : S ∈ M := Multiset.mem_of_le (Multiset.sub_le_self M Pmax.val) hSin
    obtain ⟨T, hTP, hST⟩ := hex_max S hSM
    have hPpos : 1 ≤ (Pmax.val.filter fun U => e ∈ U).card := hcard_pos_of_mem hTP (hST heS)
    have hsplit_e : (M.filter fun U => e ∈ U).card =
        (Pmax.val.filter fun U => e ∈ U).card + (Minner.filter fun U => e ∈ U).card := by
      conv_lhs => rw [hM_split]
      rw [Multiset.filter_add, Multiset.card_add]
    have hle := hcov e
    by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp_all <;> omega
  have hMinner_nodup : Minner.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro S
    by_cases hSin : S ∈ Minner
    · have hSM : S ∈ M := Multiset.mem_of_le (Multiset.sub_le_self M Pmax.val) hSin
      obtain ⟨e, heS⟩ := hF.1 S (hMF S hSM)
      have h1 : Minner.count S ≤ (Minner.filter fun U => e ∈ U).card := by
        have hsub : Multiset.replicate (Minner.count S) S ≤ Minner.filter (fun U => e ∈ U) := by
          rw [Multiset.le_iff_count]
          intro U
          by_cases hUS : U = S
          · subst hUS
            simp [Multiset.count_replicate_self, heS]
          · simp [Multiset.count_replicate, Ne.symm hUS]
        simpa using Multiset.card_le_card hsub
      exact le_trans h1 (hMinner_cov e)
    · rw [Multiset.count_eq_zero.mpr hSin]; omega
  have hMinner_valid : Minner.toFinset ∈ validPacks ℱ (A ∩ B) := by
    rw [mem_validPacks]
    refine ⟨fun S hS => hMF S (Multiset.mem_of_le (Multiset.sub_le_self M Pmax.val)
      (Multiset.mem_toFinset.mp hS)), ?_, ?_⟩
    · intro S hS e heS
      have hSin : S ∈ Minner := Multiset.mem_toFinset.mp hS
      have hSM : S ∈ M := Multiset.mem_of_le (Multiset.sub_le_self M Pmax.val) hSin
      obtain ⟨T, hTP, hST⟩ := hex_max S hSM
      have hPpos := hcard_pos_of_mem hTP (hST heS)
      have hIpos := hcard_pos_of_mem hSin heS
      have hsplit_e : (M.filter fun U => e ∈ U).card =
          (Pmax.val.filter fun U => e ∈ U).card + (Minner.filter fun U => e ∈ U).card := by
        conv_lhs => rw [hM_split]
        rw [Multiset.filter_add, Multiset.card_add]
      have hle := hcov e
      rw [Finset.mem_inter]
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp_all <;> omega
    · intro S hS T hT hne
      rw [Function.onFun, id_eq, Finset.disjoint_left]
      intro e heS heT
      change e ∈ T at heT
      have hSin : S ∈ Minner := Multiset.mem_toFinset.mp hS
      have hTin : T ∈ Minner := Multiset.mem_toFinset.mp hT
      have hsub : S ::ₘ T ::ₘ 0 ≤ Minner.filter (fun U => e ∈ U) := by
        rw [Multiset.le_iff_count]
        intro U
        by_cases hUS : U = S
        · subst hUS
          have h1 : (U ::ₘ T ::ₘ 0).count U = 1 := by simp [hne]
          rw [h1]
          simp only [Multiset.count_filter, heS, ↓reduceIte]
          exact Multiset.count_pos.mpr hSin
        · by_cases hUT : U = T
          · subst hUT
            have h1 : (S ::ₘ U ::ₘ 0).count U = 1 := by simp [Ne.symm hne]
            rw [h1]
            simp only [Multiset.count_filter, heT, ↓reduceIte]
            exact Multiset.count_pos.mpr hTin
          · have h0 : (S ::ₘ T ::ₘ 0).count U = 0 := by simp [hUS, hUT]
            omega
      have hcard2 := Multiset.card_le_card hsub
      simp only [Multiset.card_cons, Multiset.card_zero] at hcard2
      have := hMinner_cov e
      omega
  have hMinner_eq : Minner = Minner.toFinset.val :=
    (Multiset.dedup_eq_self.mpr hMinner_nodup).symm
  have hsum_split : (M.map fun S => p S - 1).sum =
      (∑ S ∈ Pmax, (p S - 1)) + (∑ S ∈ Minner.toFinset, (p S - 1)) := by
    conv_lhs => rw [hM_split, hMinner_eq]
    rw [Multiset.map_add, Multiset.sum_add]
    rfl
  rw [hsum_split]
  linarith [le_packPhi (p := p) hMinner_valid, le_packPhi (p := p) hPmax_valid]

private lemma multiset_uncross_step {E : Type*} [Fintype E] [DecidableEq E]
    {ℱ : Finset (Finset E)} {p : Finset E → ℤ}
    (hF : IsIntersectingFamily ℱ) (hp : IsIntersectingSupermodular ℱ p)
    (A B : Finset E) (N : ℕ) :
    ∀ (d : ℕ) (M : Multiset (Finset E)),
      (∀ S ∈ M, S ∈ ℱ) →
      (∀ e : E, (M.filter fun S => e ∈ S).card ≤
        (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0)) →
      M.card = N →
      N * (Fintype.card E) ^ 2 - (M.map fun S => S.card ^ 2).sum ≤ d →
      (M.map fun S => p S - 1).sum ≤ packPhi ℱ p (A ∩ B) + packPhi ℱ p (A ∪ B) := by
  classical
  intro d
  induction d with
  | zero =>
    intro M hMF hcov hcard hpot
    refine laminar_multiset_split hF A B M hMF hcov fun U hU V hV hint => ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hUV, hVU⟩
    have hne : U ≠ V := fun h => hUV (h ▸ Finset.Subset.refl U)
    let M₀ : Multiset (Finset E) := (M.erase U).erase V
    have hV_er : V ∈ M.erase U := (Multiset.mem_erase_of_ne hne.symm).mpr hV
    have hM_eq : M = U ::ₘ V ::ₘ M₀ := by
      rw [Multiset.cons_erase hV_er, Multiset.cons_erase hU]
    let M' : Multiset (Finset E) := (U ∩ V) ::ₘ (U ∪ V) ::ₘ M₀
    have hcard' : M'.card = N := by rw [← hcard, hM_eq]; simp [M']
    have hbound : (M'.map fun S => S.card ^ 2).sum ≤ N * (Fintype.card E) ^ 2 := by
      rw [← hcard']; exact multiset_map_card_sq_le M'
    have hlt : (M.map fun S => S.card ^ 2).sum < (M'.map fun S => S.card ^ 2).sum := by
      rw [hM_eq]
      simp only [M', Multiset.map_cons, Multiset.sum_cons]
      have hsq := card_sq_uncross_strict hUV hVU
      omega
    omega
  | succ d ih =>
    intro M hMF hcov hcard hpot
    by_cases hcross : ∃ U ∈ M, ∃ V ∈ M, (U ∩ V).Nonempty ∧ ¬ U ⊆ V ∧ ¬ V ⊆ U
    · rcases hcross with ⟨U, hU, V, hV, hint, hUV, hVU⟩
      have hne : U ≠ V := fun h => hUV (h ▸ Finset.Subset.refl U)
      let M₀ : Multiset (Finset E) := (M.erase U).erase V
      have hV_er : V ∈ M.erase U := (Multiset.mem_erase_of_ne hne.symm).mpr hV
      have hM_eq : M = U ::ₘ V ::ₘ M₀ := by
        rw [Multiset.cons_erase hV_er, Multiset.cons_erase hU]
      let M' : Multiset (Finset E) := (U ∩ V) ::ₘ (U ∪ V) ::ₘ M₀
      have hM'F : ∀ S ∈ M', S ∈ ℱ := by
        intro S hS
        simp only [M', Multiset.mem_cons] at hS
        rcases hS with rfl | rfl | hS0
        · exact (hF.2 U (hMF U hU) V (hMF V hV) hint).1
        · exact (hF.2 U (hMF U hU) V (hMF V hV) hint).2
        · exact hMF S (by rw [hM_eq]; simp [hS0])
      have hM'cov : ∀ e : E, (M'.filter fun S => e ∈ S).card ≤
          (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) := by
        intro e
        have heq : (M'.filter fun S => e ∈ S).card = (M.filter fun S => e ∈ S).card := by
          rw [hM_eq]
          simp only [M', Multiset.filter_cons]
          by_cases heU : e ∈ U <;> by_cases heV : e ∈ V <;> simp [heU, heV]
        rw [heq]; exact hcov e
      have hM'card : M'.card = N := by rw [← hcard, hM_eq]; simp [M']
      have hlt : (M.map fun S => S.card ^ 2).sum < (M'.map fun S => S.card ^ 2).sum := by
        rw [hM_eq]
        simp only [M', Multiset.map_cons, Multiset.sum_cons]
        have hsq := card_sq_uncross_strict hUV hVU
        omega
      have hM'pot : N * (Fintype.card E) ^ 2 - (M'.map fun S => S.card ^ 2).sum ≤ d := by omega
      have hscore : (M.map fun S => p S - 1).sum ≤ (M'.map fun S => p S - 1).sum := by
        rw [hM_eq]
        simp only [M', Multiset.map_cons, Multiset.sum_cons]
        linarith [hp U (hMF U hU) V (hMF V hV) hint]
      exact le_trans hscore (ih M' hM'F hM'cov hM'card hM'pot)
    · push Not at hcross
      exact laminar_multiset_split hF A B M hMF hcov fun U hU V hV hint => by
        by_cases hUV : U ⊆ V
        · exact Or.inl hUV
        · exact Or.inr (hcross U hU V hV hint hUV)

private lemma packPhi_isIntSupermodular {E : Type*} [Finite E] [DecidableEq E]
    {ℱ : Finset (Finset E)} {p : Finset E → ℤ}
    (hF : IsIntersectingFamily ℱ) (hp : IsIntersectingSupermodular ℱ p) :
    IsIntSupermodular (packPhi ℱ p) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  intro A B
  obtain ⟨PA, hPA, hPA_eq⟩ := Finset.exists_mem_eq_sup' (validPacks_nonempty ℱ A)
    (fun P : Finset (Finset E) => ∑ S ∈ P, (p S - 1))
  obtain ⟨PB, hPB, hPB_eq⟩ := Finset.exists_mem_eq_sup' (validPacks_nonempty ℱ B)
    (fun P : Finset (Finset E) => ∑ S ∈ P, (p S - 1))
  change packPhi ℱ p A = ∑ S ∈ PA, (p S - 1) at hPA_eq
  change packPhi ℱ p B = ∑ S ∈ PB, (p S - 1) at hPB_eq
  let M : Multiset (Finset E) := PA.val + PB.val
  have hPA_mem := mem_validPacks.mp hPA
  have hPB_mem := mem_validPacks.mp hPB
  have hMF : ∀ S ∈ M, S ∈ ℱ := by
    intro S hS
    rcases Multiset.mem_add.mp hS with h1 | h2
    · exact hPA_mem.1 S h1
    · exact hPB_mem.1 S h2
  have hcov_single : ∀ (P : Finset (Finset E)) (W : Finset E), P ∈ validPacks ℱ W →
      ∀ e : E, (P.val.filter fun S => e ∈ S).card ≤ if e ∈ W then 1 else 0 := by
    intro P W hP e
    have hPm := mem_validPacks.mp hP
    by_cases heW : e ∈ W
    · simp only [heW, ↓reduceIte]
      have hcard_eq : (P.val.filter fun S => e ∈ S).card = (P.filter fun S => e ∈ S).card := rfl
      rw [hcard_eq]
      by_contra hgt
      push Not at hgt
      obtain ⟨S, hS, T, hT, hne⟩ := Finset.one_lt_card.mp hgt
      have hdisj := hPm.2.2 (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1 hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2
    · simp only [heW, ↓reduceIte]
      have hemp : P.val.filter (fun S => e ∈ S) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro S hS heS
        exact heW (hPm.2.1 S hS heS)
      simp [hemp]
  have hcov : ∀ e : E, (M.filter fun S => e ∈ S).card ≤
      (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) := by
    intro e
    dsimp only [M]
    rw [Multiset.filter_add, Multiset.card_add]
    exact Nat.add_le_add (hcov_single PA A hPA e) (hcov_single PB B hPB e)
  have hsum : (M.map fun S => p S - 1).sum = packPhi ℱ p A + packPhi ℱ p B := by
    rw [hPA_eq, hPB_eq]
    dsimp only [M]
    rw [Multiset.map_add, Multiset.sum_add]
    rfl
  rw [← hsum]
  exact multiset_uncross_step hF hp A B M.card
    (M.card * (Fintype.card E) ^ 2 - (M.map fun S => S.card ^ 2).sum) M hMF hcov rfl le_rfl

/-- Lemma 2.1: Exact closed-form paramodular peeling pair `(pTilde, bTilde)` for an
intersecting-supermodular function `p` on an intersecting family `ℱ`. -/
private lemma build_schrijver_paramodular_pair {E : Type*} [Finite E] [DecidableEq E]
    (ℱ : Finset (Finset E)) (p : Finset E → ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hF : IsIntersectingFamily ℱ) (hp : IsIntersectingSupermodular ℱ p)
    (hb : ∀ X ∈ ℱ, p X ≤ min (k : ℤ) (X.card : ℤ)) :
    ∃ pTilde bTilde : Finset E → ℤ,
      IsParamodularPair pTilde bTilde ∧
      (∀ X : Finset E, (k : ℤ) * pTilde X ≤ (X.card : ℤ) ∧
        (X.card : ℤ) ≤ (k : ℤ) * bTilde X) ∧
      (∀ e : E, 0 ≤ pTilde {e} ∧ bTilde {e} ≤ 1) ∧
      (∀ X ∈ ℱ, p X = k → 1 ≤ pTilde X) ∧
      (∀ X ∈ ℱ, 1 ≤ p X → bTilde X ≤ (X.card : ℤ) - p X + 1) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let Kmin : Finset (Finset E) :=
    (ℱ.filter fun X => p X = k).filter fun X => ∀ Y ∈ ℱ, p Y = k → Y ⊆ X → Y = X
  have hKmin_sub : ∀ M ∈ Kmin, M ∈ ℱ ∧ p M = k := fun M hM =>
    Finset.mem_filter.mp (Finset.mem_filter.mp hM).1
  have hKmin_disj : (Kmin : Set (Finset E)).PairwiseDisjoint id := by
    intro M₁ hM₁ M₂ hM₂ hne
    rw [Function.onFun, id_eq, Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have hint : (M₁ ∩ M₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
    rcases hKmin_sub M₁ hM₁ with ⟨h1F, h1k⟩
    rcases hKmin_sub M₂ hM₂ with ⟨h2F, h2k⟩
    have hiF : M₁ ∩ M₂ ∈ ℱ := (hF.2 M₁ h1F M₂ h2F hint).1
    have huF : M₁ ∪ M₂ ∈ ℱ := (hF.2 M₁ h1F M₂ h2F hint).2
    have hsup := hp M₁ h1F M₂ h2F hint
    have hi_le : p (M₁ ∩ M₂) ≤ k := le_trans (hb (M₁ ∩ M₂) hiF) (min_le_left _ _)
    have hu_le : p (M₁ ∪ M₂) ≤ k := le_trans (hb (M₁ ∪ M₂) huF) (min_le_left _ _)
    have hik : p (M₁ ∩ M₂) = k := by omega
    have heq1 := (Finset.mem_filter.mp hM₁).2 (M₁ ∩ M₂) hiF hik Finset.inter_subset_left
    have heq2 := (Finset.mem_filter.mp hM₂).2 (M₁ ∩ M₂) hiF hik Finset.inter_subset_right
    exact hne (heq1.symm.trans heq2)
  let pTilde : Finset E → ℤ := fun X => ((Kmin.filter fun M => M ⊆ X).card : ℤ)
  let bDil : Finset E → ℤ := fun W => (W.card : ℤ) - packPhi ℱ p W
  let supSets : Finset E → Finset (Finset E) := fun X => Finset.univ.filter fun W => X ⊆ W
  have hsup_ne : ∀ X : Finset E, (supSets X).Nonempty := fun X =>
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, le_rfl⟩⟩
  let bTilde : Finset E → ℤ := fun X => (supSets X).inf' (hsup_ne X) bDil
  have hpT_empty : pTilde ∅ = 0 := by
    have hnot : (∅ : Finset E) ∉ Kmin := fun h =>
      Finset.not_nonempty_empty (hF.1 ∅ (hKmin_sub ∅ h).1)
    have hemp : Kmin.filter (fun M => M ⊆ ∅) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro M hM hsub
      exact hnot (Finset.subset_empty.mp hsub ▸ hM)
    simp only [pTilde, hemp, Finset.card_empty, Nat.cast_zero]
  have hpT_super : IsIntSupermodular pTilde := by
    intro A B
    have hsum : ∀ X : Finset E, pTilde X = ∑ M ∈ Kmin, if M ⊆ X then (1 : ℤ) else 0 := by
      intro X; simp [pTilde, Finset.sum_boole]
    rw [hsum A, hsum B, hsum (A ∩ B), hsum (A ∪ B), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    by_cases hA : M ⊆ A <;> by_cases hB : M ⊆ B
    · have hi : M ⊆ A ∩ B := Finset.subset_inter hA hB
      have hu : M ⊆ A ∪ B := hA.trans Finset.subset_union_left
      simp [hA, hB, hi, hu]
    · have hu : M ⊆ A ∪ B := hA.trans Finset.subset_union_left
      split_ifs <;> simp_all
    · have hu : M ⊆ A ∪ B := hB.trans Finset.subset_union_right
      split_ifs <;> simp_all
    · split_ifs <;> omega
  have hbDil_nonneg : ∀ W : Finset E, 0 ≤ bDil W := by
    intro W
    obtain ⟨P, hP, hPeq⟩ := Finset.exists_mem_eq_sup' (validPacks_nonempty ℱ W)
      (fun P : Finset (Finset E) => ∑ S ∈ P, (p S - 1))
    change packPhi ℱ p W = ∑ S ∈ P, (p S - 1) at hPeq
    have hPm := mem_validPacks.mp hP
    have hle : ∑ S ∈ P, (p S - 1) ≤ (W.card : ℤ) := by
      have hcard : (P.biUnion id).card = ∑ S ∈ P, S.card :=
        Finset.card_biUnion fun S hS T hT hne => hPm.2.2 hS hT hne
      have hsub : P.biUnion id ⊆ W := Finset.biUnion_subset.mpr fun S hS => hPm.2.1 S hS
      have h1 : (∑ S ∈ P, (p S - 1)) ≤ ∑ S ∈ P, (S.card : ℤ) :=
        Finset.sum_le_sum fun S hS => by
          have := le_trans (hb S (hPm.1 S hS)) (min_le_right _ _)
          omega
      have h2 : (∑ S ∈ P, (S.card : ℤ)) ≤ (W.card : ℤ) := by
        have := Finset.card_le_card hsub
        rw [hcard] at this
        exact_mod_cast this
      linarith
    dsimp only [bDil]
    linarith
  have hbDil_empty : bDil ∅ = 0 := by
    have h1 := hbDil_nonneg ∅
    have h2 := packPhi_nonneg ℱ p ∅
    dsimp only [bDil] at h1 ⊢
    simp only [Finset.card_empty, Nat.cast_zero] at h1 ⊢
    omega
  have hbT_empty : bTilde ∅ = 0 := by
    have hle : bTilde ∅ ≤ bDil ∅ :=
      int_inf'_le (hsup_ne ∅) bDil (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, le_rfl⟩)
    have hge : 0 ≤ bTilde ∅ := Finset.le_inf' (hsup_ne ∅) bDil fun W _ => hbDil_nonneg W
    omega
  have hbDil_sub : IsIntSubmodular bDil := by
    intro A B
    have hphi := packPhi_isIntSupermodular hF hp A B
    have hcard : ((A ∩ B).card : ℤ) + ((A ∪ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
      have := Finset.card_union_add_card_inter A B
      omega
    dsimp only [bDil]
    linarith
  have hbT_sub : IsIntSubmodular bTilde := by
    intro A B
    obtain ⟨W₁, hW₁, hEq₁⟩ := Finset.exists_mem_eq_inf' (hsup_ne A) bDil
    obtain ⟨W₂, hW₂, hEq₂⟩ := Finset.exists_mem_eq_inf' (hsup_ne B) bDil
    have hA : A ⊆ W₁ := (Finset.mem_filter.mp hW₁).2
    have hB : B ⊆ W₂ := (Finset.mem_filter.mp hW₂).2
    have hi : bTilde (A ∩ B) ≤ bDil (W₁ ∩ W₂) := int_inf'_le (hsup_ne (A ∩ B)) bDil
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_inter hA hB⟩)
    have hu : bTilde (A ∪ B) ≤ bDil (W₁ ∪ W₂) := int_inf'_le (hsup_ne (A ∪ B)) bDil
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.union_subset_union hA hB⟩)
    change bTilde A = bDil W₁ at hEq₁
    change bTilde B = bDil W₂ at hEq₂
    linarith [hbDil_sub W₁ W₂]
  have hcross : ∀ X Y : Finset E, bTilde (X \ Y) - pTilde (Y \ X) ≤ bTilde X - pTilde Y := by
    intro X Y
    let Khit : Finset (Finset E) := Kmin.filter fun M => M ⊆ Y ∧ (M ∩ X).Nonempty
    have hp_diff : pTilde Y - pTilde (Y \ X) = (Khit.card : ℤ) := by
      have hdisj : Disjoint (Kmin.filter fun M => M ⊆ Y \ X) Khit :=
        Finset.disjoint_filter.mpr fun M _ h1 h2 => by
          obtain ⟨e, he⟩ := h2.2
          have := h1 (Finset.mem_inter.mp he).1
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp he).2
      have hunion : (Kmin.filter fun M => M ⊆ Y) =
          (Kmin.filter fun M => M ⊆ Y \ X) ∪ Khit := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_union, Khit]
        constructor
        · rintro ⟨hM, hMY⟩
          by_cases hMX : (M ∩ X).Nonempty
          · exact Or.inr ⟨hM, hMY, hMX⟩
          · left
            refine ⟨hM, fun e heM => Finset.mem_sdiff.mpr ⟨hMY heM, fun heX => hMX ⟨e, ?_⟩⟩⟩
            exact Finset.mem_inter.mpr ⟨heM, heX⟩
        · rintro (⟨hM, hMYX⟩ | ⟨hM, hMY, _⟩)
          · exact ⟨hM, hMYX.trans Finset.sdiff_subset⟩
          · exact ⟨hM, hMY⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      dsimp only [pTilde]
      omega
    obtain ⟨W, hW, hWeq⟩ := Finset.exists_mem_eq_inf' (hsup_ne X) bDil
    change bTilde X = bDil W at hWeq
    have hXW : X ⊆ W := (Finset.mem_filter.mp hW).2
    obtain ⟨P0, hP0, hP0eq⟩ := Finset.exists_mem_eq_sup' (validPacks_nonempty ℱ W)
      (fun P : Finset (Finset E) => ∑ S ∈ P, (p S - 1))
    change packPhi ℱ p W = ∑ S ∈ P0, (p S - 1) at hP0eq
    let P : Finset (Finset E) := P0.filter fun S => 2 ≤ p S
    have hP0m := mem_validPacks.mp hP0
    have hP_sub : P ⊆ P0 := Finset.filter_subset _ _
    have hP_valid : P ∈ validPacks ℱ W :=
      mem_validPacks.mpr ⟨fun S hS => hP0m.1 S (hP_sub hS), fun S hS => hP0m.2.1 S (hP_sub hS),
        hP0m.2.2.subset (Finset.coe_subset.mpr hP_sub)⟩
    have hPm := mem_validPacks.mp hP_valid
    have hPeq : packPhi ℱ p W = ∑ S ∈ P, (p S - 1) := by
      have hle1 : (∑ S ∈ P, (p S - 1)) ≤ packPhi ℱ p W := le_packPhi hP_valid
      have hle2 : ∑ S ∈ P0, (p S - 1) ≤ ∑ S ∈ P, (p S - 1) := by
        rw [← Finset.sum_sdiff hP_sub]
        have hnonpos : ∑ S ∈ P0 \ P, (p S - 1) ≤ 0 :=
          Finset.sum_nonpos fun S hS => by
            have hnot : ¬ (2 ≤ p S) := fun h2 =>
              (Finset.mem_sdiff.mp hS).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hS).1, h2⟩)
            omega
        linarith
      omega
    let UK : Finset E := Khit.biUnion id
    let W' : Finset E := W \ UK
    have hUK_sub : UK ⊆ Y := Finset.biUnion_subset.mpr fun M hM => (Finset.mem_filter.mp hM).2.1
    have hXY_sub : X \ Y ⊆ W' := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heX, heY⟩
      exact Finset.mem_sdiff.mpr ⟨hXW heX, fun heUK => heY (hUK_sub heUK)⟩
    have hbXY_le : bTilde (X \ Y) ≤ bDil W' :=
      int_inf'_le (hsup_ne (X \ Y)) bDil (Finset.mem_filter.mpr ⟨Finset.mem_univ W', hXY_sub⟩)
    let P_miss : Finset (Finset E) := P.filter fun S => Disjoint S UK
    let P_hit : Finset (Finset E) := P.filter fun S => ¬ Disjoint S UK
    have hP_miss_valid : P_miss ∈ validPacks ℱ W' := by
      rw [mem_validPacks]
      refine ⟨fun S hS => hPm.1 S (Finset.mem_filter.mp hS).1, ?_,
        hPm.2.2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
      intro S hS e heS
      rcases Finset.mem_filter.mp hS with ⟨hSP, hdisj⟩
      exact Finset.mem_sdiff.mpr ⟨hPm.2.1 S hSP heS, Finset.disjoint_left.mp hdisj heS⟩
    have hphi_W' : (∑ S ∈ P_miss, (p S - 1)) ≤ packPhi ℱ p W' := le_packPhi hP_miss_valid
    have hP_part : (∑ S ∈ P, (p S - 1)) =
        (∑ S ∈ P_miss, (p S - 1)) + (∑ S ∈ P_hit, (p S - 1)) := by
      have hdisj : Disjoint P_miss P_hit :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : P = P_miss ∪ P_hit := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter, P_miss, P_hit]
        by_cases h : Disjoint S UK <;> simp [h]
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
    let KS : Finset E → Finset (Finset E) := fun S => Khit.filter fun M => (S ∩ M).Nonempty
    have hS_bound : ∀ S ∈ P_hit,
        p S - 1 ≤ ((S ∩ UK).card : ℤ) - ((KS S).card : ℤ) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSP, hndisj⟩
      have hSF : S ∈ ℱ := hPm.1 S hSP
      have hpS2 : 2 ≤ p S := (Finset.mem_filter.mp hSP).2
      have hKS_ne : (KS S).Nonempty := by
        rw [Finset.not_disjoint_iff] at hndisj
        rcases hndisj with ⟨e, heS, heUK⟩
        rcases Finset.mem_biUnion.mp heUK with ⟨M, hMK, heM⟩
        exact ⟨M, Finset.mem_filter.mpr ⟨hMK, ⟨e, Finset.mem_inter.mpr ⟨heS, heM⟩⟩⟩⟩
      have hKS_pos : 1 ≤ (KS S).card := Finset.card_pos.mpr hKS_ne
      have hM_inter : ∀ M ∈ KS S, p S ≤ ((S ∩ M).card : ℤ) := by
        intro M hM
        rcases Finset.mem_filter.mp hM with ⟨hMK, hint⟩
        rcases hKmin_sub M (Finset.mem_filter.mp hMK).1 with ⟨hMF, hMk⟩
        have hsup := hp S hSF M hMF hint
        have hiF : S ∩ M ∈ ℱ := (hF.2 S hSF M hMF hint).1
        have huF : S ∪ M ∈ ℱ := (hF.2 S hSF M hMF hint).2
        have hi_le : p (S ∩ M) ≤ ((S ∩ M).card : ℤ) :=
          le_trans (hb (S ∩ M) hiF) (min_le_right _ _)
        have hu_le : p (S ∪ M) ≤ k := le_trans (hb (S ∪ M) huF) (min_le_left _ _)
        omega
      have hbi_eq : (KS S).biUnion (fun M => S ∩ M) = S ∩ UK := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_inter, KS, UK, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨M, ⟨hMK, _⟩, heS, heM⟩
          exact ⟨heS, M, hMK, heM⟩
        · rintro ⟨heS, M, hMK, heM⟩
          exact ⟨M, ⟨hMK, ⟨e, Finset.mem_inter.mpr ⟨heS, heM⟩⟩⟩, heS, heM⟩
      have hbi_card : (S ∩ UK).card = ∑ M ∈ KS S, (S ∩ M).card := by
        rw [← hbi_eq]
        refine Finset.card_biUnion fun M₁ hM₁ M₂ hM₂ hne => ?_
        have hdisj := hKmin_disj (Finset.mem_filter.mp (Finset.mem_filter.mp hM₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hM₂).1).1 hne
        exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum_ge : ((KS S).card : ℤ) * p S ≤ ((S ∩ UK).card : ℤ) := by
        rw [hbi_card]
        push_cast
        calc ((KS S).card : ℤ) * p S
            = ∑ _M ∈ KS S, p S := by simp [Finset.sum_const]
          _ ≤ ∑ M ∈ KS S, ((S ∩ M).card : ℤ) := Finset.sum_le_sum hM_inter
      have hKS_posZ : (1 : ℤ) ≤ ((KS S).card : ℤ) := by exact_mod_cast hKS_pos
      nlinarith
    let Khit_P : Finset (Finset E) := Khit.filter fun M => ∃ S ∈ P_hit, (S ∩ M).Nonempty
    let Kmiss_P : Finset (Finset E) := Khit.filter fun M => ∀ S ∈ P_hit, Disjoint S M
    have hK_part : Khit.card = Khit_P.card + Kmiss_P.card := by
      have hdisj : Disjoint Khit_P Kmiss_P :=
        Finset.disjoint_filter.mpr fun M _ ⟨S, hS, hint⟩ h2 =>
          Finset.disjoint_iff_inter_eq_empty.mp (h2 S hS) |> fun h =>
            Finset.nonempty_iff_ne_empty.mp hint h
      have hunion : Khit = Khit_P ∪ Kmiss_P := by
        ext M
        simp only [Finset.mem_union, Finset.mem_filter, Khit_P, Kmiss_P]
        constructor
        · intro hM
          by_cases h : ∃ S ∈ P_hit, (S ∩ M).Nonempty
          · exact Or.inl ⟨hM, h⟩
          · push Not at h
            exact Or.inr ⟨hM, fun S hS => Finset.disjoint_iff_inter_eq_empty.mpr (h S hS)⟩
        · rintro (⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hdouble : Khit_P.card ≤ ∑ S ∈ P_hit, (KS S).card := by
      have hswap : (∑ S ∈ P_hit, (KS S).card) =
          ∑ M ∈ Khit, (P_hit.filter fun S => (S ∩ M).Nonempty).card := by
        have h1 : ∀ S ∈ P_hit, (KS S).card =
            ∑ M ∈ Khit, if (S ∩ M).Nonempty then 1 else 0 := fun S _ => by
          simp [KS, Finset.sum_boole]
        have h2 : ∀ M ∈ Khit, (P_hit.filter fun S => (S ∩ M).Nonempty).card =
            ∑ S ∈ P_hit, if (S ∩ M).Nonempty then 1 else 0 := fun M _ => by
          simp [Finset.sum_boole]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm,
          Finset.sum_congr rfl fun M hM => (h2 M hM).symm]
      rw [hswap]
      calc Khit_P.card
          = ∑ _M ∈ Khit_P, 1 := by simp
        _ ≤ ∑ M ∈ Khit_P, (P_hit.filter fun S => (S ∩ M).Nonempty).card := by
            refine Finset.sum_le_sum fun M hM => Finset.card_pos.mpr ?_
            rcases (Finset.mem_filter.mp hM).2 with ⟨S, hS, hint⟩
            exact ⟨S, Finset.mem_filter.mpr ⟨hS, hint⟩⟩
        _ ≤ ∑ M ∈ Khit, (P_hit.filter fun S => (S ∩ M).Nonempty).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.zero_le _
    have hpack_W : (∑ S ∈ P_hit, (S ∩ UK).card) + Kmiss_P.card ≤ (W ∩ UK).card := by
      let U1 : Finset E := P_hit.biUnion fun S => S ∩ UK
      let U2 : Finset E := Kmiss_P.biUnion fun M => M ∩ W
      have hU1_card : U1.card = ∑ S ∈ P_hit, (S ∩ UK).card := by
        refine Finset.card_biUnion fun S₁ hS₁ S₂ hS₂ hne => ?_
        have hdisj := hPm.2.2 (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hne
        exact hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hU2_card : U2.card = ∑ M ∈ Kmiss_P, (M ∩ W).card := by
        refine Finset.card_biUnion fun M₁ hM₁ M₂ hM₂ hne => ?_
        have hdisj := hKmin_disj
          (Finset.mem_filter.mp (Finset.mem_filter.mp hM₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hM₂).1).1 hne
        exact hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hU2_ge : Kmiss_P.card ≤ U2.card := by
        rw [hU2_card]
        calc Kmiss_P.card = ∑ _M ∈ Kmiss_P, 1 := by simp
          _ ≤ ∑ M ∈ Kmiss_P, (M ∩ W).card := by
              refine Finset.sum_le_sum fun M hM => Finset.card_pos.mpr ?_
              obtain ⟨e, he⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2.2
              exact ⟨e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
                hXW (Finset.mem_inter.mp he).2⟩⟩
      have hU_disj : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_biUnion.mp he1 with ⟨S, hS, heS⟩
        rcases Finset.mem_biUnion.mp he2 with ⟨M, hM, heM⟩
        have hdisj := (Finset.mem_filter.mp hM).2 S hS
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mp heS).1 (Finset.mem_inter.mp heM).1
      have hU_sub : U1 ∪ U2 ⊆ W ∩ UK := by
        refine Finset.union_subset ?_ ?_
        · refine Finset.biUnion_subset.mpr fun S hS e he => ?_
          exact Finset.mem_inter.mpr
            ⟨hPm.2.1 S (Finset.mem_filter.mp hS).1 (Finset.mem_inter.mp he).1,
              (Finset.mem_inter.mp he).2⟩
        · refine Finset.biUnion_subset.mpr fun M hM e he => ?_
          exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp he).2,
              Finset.mem_biUnion.mpr ⟨M, (Finset.mem_filter.mp hM).1, (Finset.mem_inter.mp he).1⟩⟩
      have hcard := Finset.card_le_card hU_sub
      rw [Finset.card_union_of_disjoint hU_disj, hU1_card] at hcard
      omega
    have hW_card : W'.card + (W ∩ UK).card = W.card := Finset.card_sdiff_add_card_inter W UK
    have hsum_Phit : ∑ S ∈ P_hit, (p S - 1) ≤ ((W ∩ UK).card : ℤ) - (Khit.card : ℤ) := by
      have h1 : ∑ S ∈ P_hit, (p S - 1) ≤
          (∑ S ∈ P_hit, ((S ∩ UK).card : ℤ)) - (∑ S ∈ P_hit, ((KS S).card : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum hS_bound
      have h2 : (Khit_P.card : ℤ) ≤ ∑ S ∈ P_hit, ((KS S).card : ℤ) := by exact_mod_cast hdouble
      have h3 : (∑ S ∈ P_hit, ((S ∩ UK).card : ℤ)) + (Kmiss_P.card : ℤ) ≤
          ((W ∩ UK).card : ℤ) := by exact_mod_cast hpack_W
      have h4 : (Khit.card : ℤ) = (Khit_P.card : ℤ) + (Kmiss_P.card : ℤ) := by
        exact_mod_cast hK_part
      linarith
    dsimp only [bDil] at hWeq hbXY_le
    linarith
  refine ⟨pTilde, bTilde, ⟨hpT_empty, hbT_empty, hpT_super, hbT_sub, hcross⟩, ?_, ?_, ?_, ?_⟩
  · intro X
    constructor
    · let KX : Finset (Finset E) := Kmin.filter fun M => M ⊆ X
      have hbi_sub : KX.biUnion id ⊆ X :=
        Finset.biUnion_subset.mpr fun M hM => (Finset.mem_filter.mp hM).2
      have hbi_card : (KX.biUnion id).card = ∑ M ∈ KX, M.card :=
        Finset.card_biUnion fun M₁ hM₁ M₂ hM₂ hne =>
          hKmin_disj (Finset.mem_filter.mp hM₁).1 (Finset.mem_filter.mp hM₂).1 hne
      have hge : KX.card * k ≤ ∑ M ∈ KX, M.card := by
        calc KX.card * k = ∑ _M ∈ KX, k := by simp [Finset.sum_const]
          _ ≤ ∑ M ∈ KX, M.card := Finset.sum_le_sum fun M hM => by
              rcases hKmin_sub M (Finset.mem_filter.mp hM).1 with ⟨hMF, hMk⟩
              have := le_trans (hb M hMF) (min_le_right _ _)
              omega
      have hle := Finset.card_le_card hbi_sub
      rw [hbi_card] at hle
      dsimp only [pTilde]
      have : k * KX.card ≤ X.card := by rw [mul_comm]; exact le_trans hge hle
      exact_mod_cast this
    · obtain ⟨W, hW, hWeq⟩ := Finset.exists_mem_eq_inf' (hsup_ne X) bDil
      change bTilde X = bDil W at hWeq
      rw [hWeq]
      have hXW : X ⊆ W := (Finset.mem_filter.mp hW).2
      obtain ⟨P, hP, hPeq⟩ := Finset.exists_mem_eq_sup' (validPacks_nonempty ℱ W)
        (fun Q : Finset (Finset E) => ∑ S ∈ Q, (p S - 1))
      change packPhi ℱ p W = ∑ S ∈ P, (p S - 1) at hPeq
      have hPm := mem_validPacks.mp hP
      have hterm : ∀ S ∈ P, (k : ℤ) * (p S - 1) ≤ ((k : ℤ) - 1) * (S.card : ℤ) := by
        intro S hS
        have hSF : S ∈ ℱ := hPm.1 S hS
        have hp_k : p S ≤ k := le_trans (hb S hSF) (min_le_left _ _)
        have hp_c : p S ≤ (S.card : ℤ) := le_trans (hb S hSF) (min_le_right _ _)
        have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        nlinarith
      have hsum_le : (k : ℤ) * packPhi ℱ p W ≤ ((k : ℤ) - 1) * (W.card : ℤ) := by
        rw [hPeq, Finset.mul_sum]
        calc ∑ S ∈ P, (k : ℤ) * (p S - 1)
            ≤ ∑ S ∈ P, ((k : ℤ) - 1) * (S.card : ℤ) := Finset.sum_le_sum hterm
          _ = ((k : ℤ) - 1) * ∑ S ∈ P, (S.card : ℤ) := by rw [← Finset.mul_sum]
          _ ≤ ((k : ℤ) - 1) * (W.card : ℤ) := by
              have hcard : (P.biUnion id).card = ∑ S ∈ P, S.card :=
                Finset.card_biUnion fun S₁ hS₁ S₂ hS₂ hne => hPm.2.2 hS₁ hS₂ hne
              have hsub : P.biUnion id ⊆ W :=
                Finset.biUnion_subset.mpr fun S hS => hPm.2.1 S hS
              have hle : (∑ S ∈ P, (S.card : ℤ)) ≤ (W.card : ℤ) := by
                have := Finset.card_le_card hsub
                rw [hcard] at this
                exact_mod_cast this
              have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
              exact mul_le_mul_of_nonneg_left hle hk1
      have hXW_card : (X.card : ℤ) ≤ (W.card : ℤ) := by exact_mod_cast Finset.card_le_card hXW
      dsimp only [bDil]
      linarith
  · intro e
    constructor
    · dsimp only [pTilde]; omega
    · have h1 : bTilde {e} ≤ bDil {e} :=
        int_inf'_le (hsup_ne {e}) bDil (Finset.mem_filter.mpr ⟨Finset.mem_univ {e}, le_rfl⟩)
      have h2 := packPhi_nonneg ℱ p {e}
      dsimp only [bDil] at h1
      simp only [Finset.card_singleton, Nat.cast_one] at h1
      linarith
  · intro X hXF hXk
    let cand : Finset (Finset E) := ℱ.filter fun Y => p Y = k ∧ Y ⊆ X
    have hne : cand.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hXF, hXk, le_rfl⟩⟩
    obtain ⟨M, hM, hMmin⟩ := Finset.exists_min_image cand Finset.card hne
    rcases Finset.mem_filter.mp hM with ⟨hMF, hMk, hMX⟩
    have hMKmin : M ∈ Kmin := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hMF, hMk⟩, fun Y hYF hYk hYM => ?_⟩
      have hYc : Y ∈ cand := Finset.mem_filter.mpr ⟨hYF, hYk, hYM.trans hMX⟩
      exact Finset.eq_of_subset_of_card_le hYM (hMmin Y hYc)
    have hpos : 1 ≤ (Kmin.filter fun M => M ⊆ X).card :=
      Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hMKmin, hMX⟩⟩
    dsimp only [pTilde]
    exact_mod_cast hpos
  · intro X hXF _
    have h1 : bTilde X ≤ bDil X :=
      int_inf'_le (hsup_ne X) bDil (Finset.mem_filter.mpr ⟨Finset.mem_univ X, le_rfl⟩)
    have hsing : ({X} : Finset (Finset E)) ∈ validPacks ℱ X := by
      rw [mem_validPacks]
      refine ⟨by simpa using hXF, by simp, ?_⟩
      intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_singleton] at hA hB
      exact (hne (hA.trans hB.symm)).elim
    have h2 : p X - 1 ≤ packPhi ℱ p X := by
      have h := le_packPhi (p := p) hsing
      simpa only [Finset.sum_singleton] using h
    dsimp only [bDil] at h1
    linarith

private def peelFam {E : Type*} [DecidableEq E]
    (C₁ : Finset E) (ℱ : Finset (Finset E)) : Finset (Finset E) :=
  (ℱ.image fun X => X \ C₁).filter Finset.Nonempty

private def peelIota {E : Type*} [DecidableEq E] (C₁ X : Finset E) : ℤ :=
  if (X ∩ C₁).Nonempty then 1 else 0

private def peelFn {E : Type*} [DecidableEq E]
    (C₁ : Finset E) (ℱ : Finset (Finset E)) (p : Finset E → ℤ) (X' : Finset E) : ℤ :=
  if h : (ℱ.filter fun X => X \ C₁ = X').Nonempty then
    (ℱ.filter fun X => X \ C₁ = X').sup' h fun X => p X - peelIota C₁ X
  else 0

private lemma peel_preserves {E : Type*} [DecidableEq E]
    {C₁ : Finset E} {ℱ : Finset (Finset E)} {p pt bt : Finset E → ℤ} {z : E → ℤ} {m : ℕ}
    (hF : IsIntersectingFamily ℱ) (hp : IsIntersectingSupermodular ℱ p)
    (hb : ∀ X ∈ ℱ, p X ≤ min ((m + 1 : ℕ) : ℤ) (X.card : ℤ))
    (hz : InIntGPolymatroid pt bt z)
    (hsum_z : ∀ S : Finset E, (∑ e ∈ S, z e) = ((S ∩ C₁).card : ℤ))
    (hpk : ∀ X ∈ ℱ, p X = ((m + 1 : ℕ) : ℤ) → 1 ≤ pt X)
    (hpge : ∀ X ∈ ℱ, 1 ≤ p X → bt X ≤ (X.card : ℤ) - p X + 1) :
    IsIntersectingFamily (peelFam C₁ ℱ) ∧
    IsIntersectingSupermodular (peelFam C₁ ℱ) (peelFn C₁ ℱ p) ∧
    (∀ X' ∈ peelFam C₁ ℱ, peelFn C₁ ℱ p X' ≤ min (m : ℤ) (X'.card : ℤ)) ∧
    (∀ X ∈ ℱ, X \ C₁ = ∅ → p X ≤ 1) ∧
    (∀ X ∈ ℱ, (X \ C₁).Nonempty → p X - peelIota C₁ X ≤ peelFn C₁ ℱ p (X \ C₁)) := by
  have hiota_sub : ∀ A B : Finset E,
      peelIota C₁ (A ∩ B) + peelIota C₁ (A ∪ B) ≤ peelIota C₁ A + peelIota C₁ B := by
    intro A B
    dsimp only [peelIota]
    by_cases h1 : ((A ∩ B) ∩ C₁).Nonempty
    · obtain ⟨e, he⟩ := h1
      have heA : (A ∩ C₁).Nonempty := ⟨e, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1, (Finset.mem_inter.mp he).2⟩⟩
      have heB : (B ∩ C₁).Nonempty := ⟨e, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp he).1).2, (Finset.mem_inter.mp he).2⟩⟩
      simp only [heA, heB, ↓reduceIte]
      split_ifs <;> omega
    · by_cases h2 : ((A ∪ B) ∩ C₁).Nonempty
      · obtain ⟨e, he⟩ := h2
        have h2_ne : ((A ∪ B) ∩ C₁).Nonempty := ⟨e, he⟩
        rcases Finset.mem_union.mp (Finset.mem_inter.mp he).1 with heA | heB
        · have hA : (A ∩ C₁).Nonempty :=
            ⟨e, Finset.mem_inter.mpr ⟨heA, (Finset.mem_inter.mp he).2⟩⟩
          simp only [h1, h2_ne, hA, ↓reduceIte]
          split_ifs <;> omega
        · have hB : (B ∩ C₁).Nonempty :=
            ⟨e, Finset.mem_inter.mpr ⟨heB, (Finset.mem_inter.mp he).2⟩⟩
          simp only [h1, h2_ne, hB, ↓reduceIte]
          split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> omega
  have hfib_ne : ∀ X' ∈ peelFam C₁ ℱ, (ℱ.filter fun X => X \ C₁ = X').Nonempty := by
    intro X' hX'
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hX').1 with ⟨X, hXF, hXeq⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨hXF, hXeq⟩⟩
  have hmem_c : ∀ X ∈ ℱ, (X \ C₁).Nonempty → X \ C₁ ∈ peelFam C₁ ℱ := fun X hXF hne =>
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hXF, hne⟩
  have hle_c : ∀ X ∈ ℱ, (X \ C₁).Nonempty → p X - peelIota C₁ X ≤ peelFn C₁ ℱ p (X \ C₁) := by
    intro X hXF hne
    have hne_fib := hfib_ne (X \ C₁) (hmem_c X hXF hne)
    simp only [peelFn, hne_fib, ↓reduceDIte]
    exact int_le_sup' hne_fib (fun Y => p Y - peelIota C₁ Y) (Finset.mem_filter.mpr ⟨hXF, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, hle_c⟩
  · refine ⟨fun X' hX' => (Finset.mem_filter.mp hX').2, fun A' hA' B' hB' hint => ?_⟩
    obtain ⟨A, hAf⟩ := hfib_ne A' hA'
    obtain ⟨B, hBf⟩ := hfib_ne B' hB'
    rcases Finset.mem_filter.mp hAf with ⟨hAF, rfl⟩
    rcases Finset.mem_filter.mp hBf with ⟨hBF, rfl⟩
    have hintAB : (A ∩ B).Nonempty := by
      obtain ⟨e, he⟩ := hint
      exact ⟨e, Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1).1,
         (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1⟩⟩
    have hi_eq : (A ∩ B) \ C₁ = (A \ C₁) ∩ (B \ C₁) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hu_eq : (A ∪ B) \ C₁ = (A \ C₁) ∪ (B \ C₁) := Finset.union_sdiff_distrib A B C₁
    refine ⟨?_, ?_⟩
    · rw [← hi_eq]
      exact hmem_c (A ∩ B) (hF.2 A hAF B hBF hintAB).1 (by rw [hi_eq]; exact hint)
    · rw [← hu_eq]
      exact hmem_c (A ∪ B) (hF.2 A hAF B hBF hintAB).2
        (by rw [hu_eq]; exact (hint.mono Finset.inter_subset_left).mono Finset.subset_union_left)
  · intro A' hA' B' hB' hint
    have hneA := hfib_ne A' hA'
    have hneB := hfib_ne B' hB'
    obtain ⟨A, hAf, hAeq⟩ := Finset.exists_mem_eq_sup' hneA (fun X => p X - peelIota C₁ X)
    obtain ⟨B, hBf, hBeq⟩ := Finset.exists_mem_eq_sup' hneB (fun X => p X - peelIota C₁ X)
    rcases Finset.mem_filter.mp hAf with ⟨hAF, hAsd⟩
    rcases Finset.mem_filter.mp hBf with ⟨hBF, hBsd⟩
    have hcA : peelFn C₁ ℱ p A' = p A - peelIota C₁ A := by
      simp only [peelFn, hneA, ↓reduceDIte]; exact hAeq
    have hcB : peelFn C₁ ℱ p B' = p B - peelIota C₁ B := by
      simp only [peelFn, hneB, ↓reduceDIte]; exact hBeq
    have hintAB : (A ∩ B).Nonempty := by
      obtain ⟨e, he⟩ := hint
      rw [← hAsd, ← hBsd] at he
      exact ⟨e, Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1).1,
         (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1⟩⟩
    have hi_eq : (A ∩ B) \ C₁ = A' ∩ B' := by
      rw [← hAsd, ← hBsd]; ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hu_eq : (A ∪ B) \ C₁ = A' ∪ B' := by
      rw [← hAsd, ← hBsd, Finset.union_sdiff_distrib]
    have h1 := hle_c (A ∩ B) (hF.2 A hAF B hBF hintAB).1 (by rw [hi_eq]; exact hint)
    have h2 := hle_c (A ∪ B) (hF.2 A hAF B hBF hintAB).2
      (by rw [hu_eq]; exact (hint.mono Finset.inter_subset_left).mono Finset.subset_union_left)
    rw [hi_eq] at h1
    rw [hu_eq] at h2
    linarith [hp A hAF B hBF hintAB, hiota_sub A B]
  · intro X' hX'
    have hne_fib := hfib_ne X' hX'
    simp only [peelFn, hne_fib, ↓reduceDIte]
    refine Finset.sup'_le hne_fib _ fun X hXf => ?_
    rcases Finset.mem_filter.mp hXf with ⟨hXF, rfl⟩
    have hpk_le : p X ≤ ((m + 1 : ℕ) : ℤ) := le_trans (hb X hXF) (min_le_left _ _)
    have hpc_le : p X ≤ (X.card : ℤ) := le_trans (hb X hXF) (min_le_right _ _)
    refine le_min ?_ ?_
    · by_cases htop : p X = ((m + 1 : ℕ) : ℤ)
      · have hpt := hpk X hXF htop
        have hlo := (hz X).1
        rw [hsum_z X] at hlo
        have hne_int : (X ∩ C₁).Nonempty := Finset.card_pos.mp (by omega)
        simp only [peelIota, hne_int, ↓reduceIte]
        omega
      · have hi0 : 0 ≤ peelIota C₁ X := by dsimp only [peelIota]; split_ifs <;> omega
        omega
    · by_cases hp1_ge : 1 ≤ p X
      · have hhi := (hz X).2
        rw [hsum_z X] at hhi
        have hbt := hpge X hXF hp1_ge
        have hcard_split : (X \ C₁).card + (X ∩ C₁).card = X.card :=
          Finset.card_sdiff_add_card_inter X C₁
        by_cases hne_int : (X ∩ C₁).Nonempty
        · simp only [peelIota, hne_int, ↓reduceIte]; omega
        · have hemp : (X ∩ C₁).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_int)
          simp only [peelIota, hne_int, ↓reduceIte]; omega
      · have hi0 : 0 ≤ peelIota C₁ X := by dsimp only [peelIota]; split_ifs <;> omega
        omega
  · intro X hXF hsd_empty
    by_contra hgt
    push Not at hgt
    have hbt := hpge X hXF (by omega)
    have hhi := (hz X).2
    rw [hsum_z X] at hhi
    have hcard_split : (X \ C₁).card + (X ∩ C₁).card = X.card :=
      Finset.card_sdiff_add_card_inter X C₁
    rw [hsd_empty, Finset.card_empty, zero_add] at hcard_split
    omega

/-- **Theorem 2.2 (`schrijver_supermodular_coloring` — Schrijver 1985 Supermodular Coloring):**
For ANY two intersecting families `ℱ₁, ℱ₂ ⊆ 2^E \ {∅}` and intersecting-supermodular functions
`p₁, p₂` satisfying `pᵢ(X) ≤ min(k, |X|)` (`k ≥ 1`), there exists a `k`-coloring `col : E → Fin k`
such that every `X ∈ ℱᵢ` receives at least `pᵢ(X)` distinct colors. -/
theorem schrijver_supermodular_coloring {E : Type*} [Finite E] [DecidableEq E]
    (ℱ₁ ℱ₂ : Finset (Finset E)) (p₁ p₂ : Finset E → ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hF1 : IsIntersectingFamily ℱ₁) (hF2 : IsIntersectingFamily ℱ₂)
    (hp1 : IsIntersectingSupermodular ℱ₁ p₁) (hp2 : IsIntersectingSupermodular ℱ₂ p₂)
    (hb1 : ∀ X ∈ ℱ₁, p₁ X ≤ min (k : ℤ) (X.card : ℤ))
    (hb2 : ∀ X ∈ ℱ₂, p₂ X ≤ min (k : ℤ) (X.card : ℤ)) :
    ∃ col : E → Fin k,
      (∀ X ∈ ℱ₁, p₁ X ≤ ((X.image col).card : ℤ)) ∧
      (∀ X ∈ ℱ₂, p₂ X ≤ ((X.image col).card : ℤ)) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  induction k generalizing ℱ₁ ℱ₂ p₁ p₂ with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨fun _ => 0, fun X hX => ?_, fun X hX => ?_⟩
      · have h1 : 1 ≤ (X.image (fun _ : E => (0 : Fin 1))).card :=
          Finset.card_pos.mpr ((hF1.1 X hX).image _)
        have hle := le_trans (hb1 X hX) (min_le_left _ _)
        omega
      · have h1 : 1 ≤ (X.image (fun _ : E => (0 : Fin 1))).card :=
          Finset.card_pos.mpr ((hF2.1 X hX).image _)
        have hle := le_trans (hb2 X hX) (min_le_left _ _)
        omega
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨pt1, bt1, hpm1, hmid1, hbox1, hk1, hge1⟩ :=
        build_schrijver_paramodular_pair ℱ₁ p₁ (m + 1) hk hF1 hp1 hb1
      obtain ⟨pt2, bt2, hpm2, hmid2, hbox2, hk2, hge2⟩ :=
        build_schrijver_paramodular_pair ℱ₂ p₂ (m + 1) hk hF2 hp2 hb2
      have hcompat : ∀ S : Finset E, pt1 S ≤ bt2 S ∧ pt2 S ≤ bt1 S := by
        intro S
        have h1 := hmid1 S
        have h2 := hmid2 S
        have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨z, hz1, hz2⟩ := (frank_gPolymatroid_intersection hpm1 hpm2).mpr hcompat
      have hz01 : ∀ e : E, z e = 0 ∨ z e = 1 := by
        intro e
        have hlo := (hz1 {e}).1
        have hhi := (hz1 {e}).2
        simp only [Finset.sum_singleton] at hlo hhi
        have hb0 := (hbox1 e).1
        have hb1e := (hbox1 e).2
        omega
      let C₁ : Finset E := Finset.univ.filter fun e => z e = 1
      have hsum_z : ∀ S : Finset E, (∑ e ∈ S, z e) = ((S ∩ C₁).card : ℤ) := by
        intro S
        have h1 : (∑ e ∈ S, z e) = ∑ e ∈ S, if e ∈ C₁ then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz01 e with he0 | he1
          · simp [he0]
          · simp [he1]
        rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter]
      rcases peel_preserves hF1 hp1 hb1 hz1 hsum_z hk1 hge1 with
        ⟨hF1', hp1', hb1', hsub1, hred1⟩
      rcases peel_preserves hF2 hp2 hb2 hz2 hsum_z hk2 hge2 with
        ⟨hF2', hp2', hb2', hsub2, hred2⟩
      obtain ⟨col', hcol1', hcol2'⟩ :=
        ih (peelFam C₁ ℱ₁) (peelFam C₁ ℱ₂) (peelFn C₁ ℱ₁ p₁) (peelFn C₁ ℱ₂ p₂)
          hm1 hF1' hF2' hp1' hp2' hb1' hb2'
      let col : E → Fin (m + 1) := fun e => if e ∈ C₁ then 0 else (col' e).succ
      have hlift_cov : ∀ (ℱ : Finset (Finset E)) (p : Finset E → ℤ),
          IsIntersectingFamily ℱ →
          (∀ X ∈ ℱ, X \ C₁ = ∅ → p X ≤ 1) →
          (∀ X ∈ ℱ, (X \ C₁).Nonempty → p X - peelIota C₁ X ≤ peelFn C₁ ℱ p (X \ C₁)) →
          (∀ X' ∈ peelFam C₁ ℱ, peelFn C₁ ℱ p X' ≤ ((X'.image col').card : ℤ)) →
          ∀ X ∈ ℱ, p X ≤ ((X.image col).card : ℤ) := by
        intro ℱ p hF hsub hred hcol' X hXF
        by_cases hsd : (X \ C₁).Nonempty
        · have hX'mem : X \ C₁ ∈ peelFam C₁ ℱ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hXF, hsd⟩
          have h1 := hred X hXF hsd
          have h2 := hcol' (X \ C₁) hX'mem
          have himg_sd : (X \ C₁).image col = ((X \ C₁).image col').image Fin.succ := by
            ext c
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨e, he, rfl⟩
              have henot : e ∉ C₁ := (Finset.mem_sdiff.mp he).2
              exact ⟨col' e, ⟨e, he, rfl⟩, by simp [col, henot]⟩
            · rintro ⟨c', ⟨e, he, rfl⟩, rfl⟩
              have henot : e ∉ C₁ := (Finset.mem_sdiff.mp he).2
              exact ⟨e, he, by simp [col, henot]⟩
          have hcard_sd : ((X \ C₁).image col).card = ((X \ C₁).image col').card := by
            rw [himg_sd, Finset.card_image_of_injective _ (Fin.succ_injective m)]
          have hsub_img : (X \ C₁).image col ⊆ X.image col :=
            Finset.image_subset_image Finset.sdiff_subset
          by_cases hint : (X ∩ C₁).Nonempty
          · obtain ⟨e₀, he₀⟩ := hint
            have hint_ne : (X ∩ C₁).Nonempty := ⟨e₀, he₀⟩
            have h0_mem : (0 : Fin (m + 1)) ∈ X.image col :=
              Finset.mem_image.mpr ⟨e₀, (Finset.mem_inter.mp he₀).1,
                by simp [col, (Finset.mem_inter.mp he₀).2]⟩
            have h0_not : (0 : Fin (m + 1)) ∉ (X \ C₁).image col := by
              rw [himg_sd]; simp
            have hins_sub : insert (0 : Fin (m + 1)) ((X \ C₁).image col) ⊆ X.image col :=
              Finset.insert_subset h0_mem hsub_img
            have hcard_le := Finset.card_le_card hins_sub
            rw [Finset.card_insert_of_notMem h0_not, hcard_sd] at hcard_le
            simp only [peelIota, hint_ne, ↓reduceIte] at h1
            omega
          · have hcard_le := Finset.card_le_card hsub_img
            rw [hcard_sd] at hcard_le
            simp only [peelIota, hint, ↓reduceIte] at h1
            omega
        · have hemp : X \ C₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsd
          have hp1_le := hsub X hXF hemp
          have hcard1 : 1 ≤ (X.image col).card := Finset.card_pos.mpr ((hF.1 X hXF).image col)
          omega
      exact ⟨col, hlift_cov ℱ₁ p₁ hF1 hsub1 hred1 hcol1', hlift_cov ℱ₂ p₂ hF2 hsub2 hred2 hcol2'⟩

/--
info: 'DATG.Core.CrossingPolymatroidIDP.schrijver_supermodular_coloring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrijver_supermodular_coloring

/-- **Corollary 2.3 (`two_intersecting_families_k_splitting`):**
Every union of two intersecting families `ℱ₁, ℱ₂` whose sets all have size `≥ k` (`k ≥ 1`) admits
a `k`-partition of `E` into `k` disjoint covers meeting every `X ∈ ℱ₁ ∪ ℱ₂`. -/
theorem two_intersecting_families_k_splitting {E : Type*} [Finite E] [DecidableEq E]
    (ℱ₁ ℱ₂ : Finset (Finset E)) (k : ℕ) (hk : 1 ≤ k)
    (hF1 : IsIntersectingFamily ℱ₁) (hF2 : IsIntersectingFamily ℱ₂)
    (hcard1 : ∀ X ∈ ℱ₁, k ≤ X.card) (hcard2 : ∀ X ∈ ℱ₂, k ≤ X.card) :
    ∃ col : E → Fin k,
      ∀ X ∈ ℱ₁ ∪ ℱ₂, ∀ j : Fin k, ∃ e ∈ X, col e = j := by
  obtain ⟨col, hc1, hc2⟩ := schrijver_supermodular_coloring ℱ₁ ℱ₂
    (fun _ => (k : ℤ)) (fun _ => (k : ℤ)) k hk hF1 hF2
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    (fun X hX => le_min le_rfl (by exact_mod_cast hcard1 X hX))
    (fun X hX => le_min le_rfl (by exact_mod_cast hcard2 X hX))
  refine ⟨col, fun X hX j => ?_⟩
  have hcard_ge : k ≤ (X.image col).card := by
    rcases Finset.mem_union.mp hX with h1 | h2
    · exact_mod_cast hc1 X h1
    · exact_mod_cast hc2 X h2
  have himg_eq : X.image col = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard_ge)
  have hj : j ∈ X.image col := himg_eq ▸ Finset.mem_univ j
  exact Finset.mem_image.mp hj

/--
info: 'DATG.Core.CrossingPolymatroidIDP.two_intersecting_families_k_splitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_intersecting_families_k_splitting

/-- **Bonus Cross-Target Corollary (`two_laminar_weighted_woodall_packing`):**
Unconditional all-`k` weighted Woodall dijoin packing for ANY multidigraph whose minimal dicuts
are covered by two laminar arc families `ℒ₁, ℒ₂`, proved purely over `ℤ` via arc-copying and
`two_intersecting_families_k_splitting` (zero LP duality required!). -/
theorem two_laminar_weighted_woodall_packing {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (ℒ₁ ℒ₂ : Finset (Finset A)) (hL1 : IsLaminar ℒ₁) (hL2 : IsLaminar ℒ₂)
    (hbasis : ∀ U : Finset V, IsDicutShore D U → ∃ S ∈ ℒ₁ ∪ ℒ₂, S ⊆ dicut D U)
    (hcap : ∀ S ∈ ℒ₁ ∪ ℒ₂, k ≤ ∑ a ∈ S, w a) :
    HasWeightedDijoinPacking D w k := by
  let E := Σ a : A, Fin (min (w a) k)
  let lift : Finset A → Finset E := fun S => Finset.univ.filter fun x : E => x.1 ∈ S
  have hlift_card : ∀ S : Finset A, (lift S).card = ∑ a ∈ S, min (w a) k := by
    intro S
    calc (lift S).card
        = ∑ x : E, if x.1 ∈ S then 1 else 0 := by simp [lift, Finset.sum_boole]
      _ = ∑ a : A, ∑ _i : Fin (min (w a) k), if a ∈ S then 1 else 0 := Fintype.sum_sigma _
      _ = ∑ a : A, if a ∈ S then min (w a) k else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
      _ = ∑ a ∈ S, min (w a) k := by rw [← Finset.sum_filter]; simp
  have hlift_ge : ∀ S ∈ ℒ₁ ∪ ℒ₂, k ≤ (lift S).card := by
    intro S hS
    rw [hlift_card S]
    by_cases hbig : ∃ a ∈ S, k ≤ w a
    · rcases hbig with ⟨a, haS, hak⟩
      have hterm : min (w a) k = k := min_eq_right hak
      calc k = min (w a) k := hterm.symm
        _ ≤ ∑ b ∈ S, min (w b) k :=
            Finset.single_le_sum (f := fun b => min (w b) k) (fun _ _ => Nat.zero_le _) haS
    · push Not at hbig
      have heq : ∑ a ∈ S, min (w a) k = ∑ a ∈ S, w a :=
        Finset.sum_congr rfl fun a ha => min_eq_left (Nat.le_of_lt (hbig a ha))
      rw [heq]
      exact hcap S hS
  have hlift_inter : ∀ (ℒ : Finset (Finset A)), IsLaminar ℒ →
      (∀ S ∈ ℒ, k ≤ (lift S).card) → IsIntersectingFamily (ℒ.image lift) := by
    intro ℒ hL hge
    refine ⟨fun X hX => ?_, fun X hX Y hY hint => ?_⟩
    · rcases Finset.mem_image.mp hX with ⟨S, hS, rfl⟩
      exact Finset.card_pos.mp (by have := hge S hS; omega)
    · rcases Finset.mem_image.mp hX with ⟨S, hS, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨T, hT, rfl⟩
      rcases hL S hS T hT with hdisj | hST | hTS
      · exfalso
        obtain ⟨x, hx⟩ := hint
        have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
        have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
        exact Finset.disjoint_left.mp hdisj hx1 hx2
      · have hsub : lift S ⊆ lift T := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hST (Finset.mem_filter.mp hx).2⟩
        rw [Finset.inter_eq_left.mpr hsub, Finset.union_eq_right.mpr hsub]
        exact ⟨Finset.mem_image_of_mem lift hS, Finset.mem_image_of_mem lift hT⟩
      · have hsub : lift T ⊆ lift S := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hTS (Finset.mem_filter.mp hx).2⟩
        rw [Finset.inter_eq_right.mpr hsub, Finset.union_eq_left.mpr hsub]
        exact ⟨Finset.mem_image_of_mem lift hT, Finset.mem_image_of_mem lift hS⟩
  have hF1 := hlift_inter ℒ₁ hL1 (fun S hS => hlift_ge S (Finset.mem_union_left ℒ₂ hS))
  have hF2 := hlift_inter ℒ₂ hL2 (fun S hS => hlift_ge S (Finset.mem_union_right ℒ₁ hS))
  obtain ⟨col, hcol⟩ := two_intersecting_families_k_splitting (ℒ₁.image lift) (ℒ₂.image lift) k hk
    hF1 hF2
    (fun X hX => by
      rcases Finset.mem_image.mp hX with ⟨S, hS, rfl⟩
      exact hlift_ge S (Finset.mem_union_left _ hS))
    (fun X hX => by
      rcases Finset.mem_image.mp hX with ⟨S, hS, rfl⟩
      exact hlift_ge S (Finset.mem_union_right _ hS))
  let J : Fin k → Finset A := fun j =>
    Finset.univ.filter fun a => ∃ i : Fin (min (w a) k), col ⟨a, i⟩ = j
  refine ⟨J, fun j U hU => ?_, fun a => ?_⟩
  · obtain ⟨S, hS, hSsub⟩ := hbasis U hU
    have hXmem : lift S ∈ ℒ₁.image lift ∪ ℒ₂.image lift := by
      rcases Finset.mem_union.mp hS with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem lift h1)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem lift h2)
    obtain ⟨⟨a, i⟩, hmem, hcol_eq⟩ := hcol (lift S) hXmem j
    have haS : a ∈ S := (Finset.mem_filter.mp hmem).2
    exact ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨i, hcol_eq⟩⟩, hSsub haS⟩⟩
  · have hsum_eq : (∑ j : Fin k, if a ∈ J j then (1 : ℕ) else 0) =
        ((Finset.univ : Finset (Fin (min (w a) k))).image fun i => col ⟨a, i⟩).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp [J]
    rw [hsum_eq]
    calc ((Finset.univ : Finset (Fin (min (w a) k))).image fun i => col ⟨a, i⟩).card
        ≤ (Finset.univ : Finset (Fin (min (w a) k))).card := Finset.card_image_le
      _ = min (w a) k := by simp
      _ ≤ w a := Nat.min_le_left _ _

/--
info: 'DATG.Core.CrossingPolymatroidIDP.two_laminar_weighted_woodall_packing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_laminar_weighted_woodall_packing

end SchrijverSupermodularColoring

/-! ### Exact Sharp In-Kernel Non-IDP Obstructions -/

section ExactObstructions

/-- A crossing family of finite subsets of `E`: closed under `∩` and `∪` for crossing pairs
(`A ∩ B ≠ ∅`, `A \ B ≠ ∅`, `B \ A ≠ ∅`, `A ∪ B ≠ univ`). -/
def IsCrossingFamily {E : Type*} [Fintype E] [DecidableEq E] (ℱ : Finset (Finset E)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    (A ∩ B).Nonempty → (A \ B).Nonempty → (B \ A).Nonempty → A ∪ B ≠ Finset.univ →
      A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ

instance instDecidableIsCrossingFamily {E : Type*} [Fintype E] [DecidableEq E]
    (ℱ : Finset (Finset E)) : Decidable (IsCrossingFamily ℱ) := by
  unfold IsCrossingFamily
  infer_instance

/-- **Obstruction 2.4 (`crossing_three_family_sharp_wall`):**
On `E = Fin 3` with `k = 2`, `ℱ₃ = {{0, 1}, {1, 2}, {2, 0}}` is a crossing family with every set
of size `2` and fractional cover-packing value `ν* = 3/2` (`1/2` on each of the 3 covers), yet
admits ZERO 2-coloring hitting every set in both colors (`ν = 1 < 3/2 = ν* < 2 = τ`), proving
sharpness of Schrijver's 2-function supermodular coloring theorem at 3 supermodular functions. -/
theorem crossing_three_family_sharp_wall :
    let F3 : Finset (Finset (Fin 3)) :=
      {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3)), ({2, 0} : Finset (Fin 3))}
    IsCrossingFamily F3 ∧
    (∀ X ∈ F3, X.card = 2) ∧
    (∀ X ∈ F3, ∀ C ∈ F3, (X ∩ C).Nonempty) ∧
    (∀ e : Fin 3, (∑ C ∈ F3, if e ∈ C then (1 / 2 : ℚ) else 0) = 1) ∧
    (∑ _C ∈ F3, (1 / 2 : ℚ)) = 3 / 2 ∧
    ¬ ∃ col : Fin 3 → Fin 2, ∀ X ∈ F3, ∀ j : Fin 2, ∃ e ∈ X, col e = j := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro e
    have hc : (({({0, 1} : Finset (Fin 3)), {1, 2}, {2, 0}} :
        Finset (Finset (Fin 3))).filter fun C => e ∈ C).card = 2 := by
      revert e; decide
    rw [← Finset.sum_filter, Finset.sum_const, hc]
    norm_num
  · have hc : ({({0, 1} : Finset (Fin 3)), {1, 2}, {2, 0}} : Finset (Finset (Fin 3))).card = 3 :=
      by decide
    rw [Finset.sum_const, hc]
    norm_num
  · rintro ⟨col, hcol⟩
    have h01 := hcol {0, 1} (by simp)
    have h12 := hcol {1, 2} (by simp)
    have h20 := hcol {2, 0} (by simp)
    have hne01 : col 0 ≠ col 1 := by
      intro heq
      obtain ⟨e, he, hce⟩ := h01 ⟨1 - (col 0).1, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have := congrArg Fin.val hce; dsimp at this; omega
      · rw [← heq] at hce; have := congrArg Fin.val hce; dsimp at this; omega
    have hne12 : col 1 ≠ col 2 := by
      intro heq
      obtain ⟨e, he, hce⟩ := h12 ⟨1 - (col 1).1, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have := congrArg Fin.val hce; dsimp at this; omega
      · rw [← heq] at hce; have := congrArg Fin.val hce; dsimp at this; omega
    have hne20 : col 2 ≠ col 0 := by
      intro heq
      obtain ⟨e, he, hce⟩ := h20 ⟨1 - (col 2).1, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have := congrArg Fin.val hce; dsimp at this; omega
      · rw [← heq] at hce; have := congrArg Fin.val hce; dsimp at this; omega
    have h0 : (col 0).1 < 2 := (col 0).2
    have h1 : (col 1).1 < 2 := (col 1).2
    have h2 : (col 2).1 < 2 := (col 2).2
    have hv01 : (col 0).1 ≠ (col 1).1 := fun h => hne01 (Fin.ext h)
    have hv12 : (col 1).1 ≠ (col 2).1 := fun h => hne12 (Fin.ext h)
    have hv20 : (col 2).1 ≠ (col 0).1 := fun h => hne20 (Fin.ext h)
    omega

/--
info: 'DATG.Core.CrossingPolymatroidIDP.crossing_three_family_sharp_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossing_three_family_sharp_wall

/-- Spanning-tree predicate for the graphic matroid `M(K_4)` on `Fin 6`
(edges: `0=(0,1), 1=(2,3), 2=(0,2), 3=(1,3), 4=(0,3), 5=(1,2)`). -/
def IsK4SpanningTree (S : Finset (Fin 6)) : Prop :=
  S.card = 3 ∧
  ¬ ({0, 2, 5} : Finset (Fin 6)) ⊆ S ∧
  ¬ ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∧
  ¬ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∧
  ¬ ({1, 3, 5} : Finset (Fin 6)) ⊆ S

/-- Opposite-matching transversal predicate for `M_match` on `Fin 6`
(one edge from each opposite pair `{0,1}`, `{2,3}`, `{4,5}`). -/
def IsK4MatchBase (S : Finset (Fin 6)) : Prop :=
  (S ∩ ({0, 1} : Finset (Fin 6))).card = 1 ∧
  (S ∩ ({2, 3} : Finset (Fin 6))).card = 1 ∧
  (S ∩ ({4, 5} : Finset (Fin 6))).card = 1

/-- Common base of the matroid intersection `M(K_4) ∩ M_match`. -/
def IsK4CommonBase (S : Finset (Fin 6)) : Prop :=
  IsK4SpanningTree S ∧ IsK4MatchBase S

instance instDecidableIsK4CommonBase (S : Finset (Fin 6)) : Decidable (IsK4CommonBase S) := by
  unfold IsK4CommonBase IsK4SpanningTree IsK4MatchBase
  infer_instance

/-- **Obstruction 2.6 (`k4_matroid_intersection_non_idp`):**
On `|E| = 6`, the integral matroid-intersection base polytope `B(M(K_4)) ∩ B(M_match)` has
precisely the 4 star bases `{0,2,4}`, `{0,3,5}`, `{1,2,5}`, `{1,3,4}` whose `1/2`-integral sum
equals `1 ∈ 2P`, yet admits ZERO integral 2-decompositions `χ_{B₁} + χ_{B₂} = 1`. -/
theorem k4_matroid_intersection_non_idp :
    let stars : Finset (Finset (Fin 6)) :=
      {({0, 2, 4} : Finset (Fin 6)), ({0, 3, 5} : Finset (Fin 6)),
       ({1, 2, 5} : Finset (Fin 6)), ({1, 3, 4} : Finset (Fin 6))}
    (Finset.univ.filter IsK4CommonBase = stars) ∧
    (∀ e : Fin 6, (∑ S ∈ stars, if e ∈ S then (1 / 2 : ℚ) else 0) = 1) ∧
    (∑ _S ∈ stars, (1 / 2 : ℚ)) = 2 ∧
    ¬ ∃ B₁ B₂ : Finset (Fin 6), IsK4CommonBase B₁ ∧ IsK4CommonBase B₂ ∧
      ∀ e : Fin 6, (if e ∈ B₁ then (1 : ℤ) else 0) + (if e ∈ B₂ then (1 : ℤ) else 0) = 1 := by
  dsimp only
  have hchar : Finset.univ.filter IsK4CommonBase =
      {({0, 2, 4} : Finset (Fin 6)), ({0, 3, 5} : Finset (Fin 6)),
       ({1, 2, 5} : Finset (Fin 6)), ({1, 3, 4} : Finset (Fin 6))} := by decide
  refine ⟨hchar, ?_, ?_, ?_⟩
  · intro e
    have hc : (({({0, 2, 4} : Finset (Fin 6)), {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} :
        Finset (Finset (Fin 6))).filter fun S => e ∈ S).card = 2 := by
      revert e; decide
    rw [← Finset.sum_filter, Finset.sum_const, hc]
    norm_num
  · have hc : ({({0, 2, 4} : Finset (Fin 6)), {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} :
        Finset (Finset (Fin 6))).card = 4 := by decide
    rw [Finset.sum_const, hc]
    norm_num
  · rintro ⟨B₁, B₂, hB₁, hB₂, hsum⟩
    have h1 : B₁ ∈ ({({0, 2, 4} : Finset (Fin 6)), ({0, 3, 5} : Finset (Fin 6)),
        ({1, 2, 5} : Finset (Fin 6)), ({1, 3, 4} : Finset (Fin 6))} :
          Finset (Finset (Fin 6))) := by
      rw [← hchar]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩
    have h2 : B₂ ∈ ({({0, 2, 4} : Finset (Fin 6)), ({0, 3, 5} : Finset (Fin 6)),
        ({1, 2, 5} : Finset (Fin 6)), ({1, 3, 4} : Finset (Fin 6))} :
          Finset (Finset (Fin 6))) := by
      rw [← hchar]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd (hsum 0) (by decide)
      | exact absurd (hsum 2) (by decide)
      | exact absurd (hsum 4) (by decide)

/--
info: 'DATG.Core.CrossingPolymatroidIDP.k4_matroid_intersection_non_idp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k4_matroid_intersection_non_idp

/-- The 9 weight-1 arcs of Schrijver's 1980 12-vertex planar digraph `D_12^S`. -/
def schrijverD12Arcs1 : Fin 9 → Fin 12 × Fin 12
  | 0 => (0, 1)
  | 1 => (0, 6)
  | 2 => (11, 6)
  | 3 => (2, 3)
  | 4 => (2, 8)
  | 5 => (7, 8)
  | 6 => (4, 5)
  | 7 => (4, 10)
  | 8 => (9, 10)

/-- The 12 weight-0 arcs of Schrijver's 1980 12-vertex planar digraph `D_12^S`. -/
def schrijverD12Arcs0 : Fin 12 → Fin 12 × Fin 12
  | 0 => (0, 5)
  | 1 => (2, 1)
  | 2 => (4, 3)
  | 3 => (7, 6)
  | 4 => (9, 8)
  | 5 => (11, 10)
  | 6 => (1, 8)
  | 7 => (3, 10)
  | 8 => (5, 6)
  | 9 => (0, 7)
  | 10 => (2, 9)
  | 11 => (4, 11)

/-- Dicut-shore predicate for Schrijver's `D_12^S` (no weight-1 or weight-0 arc enters `U`). -/
def IsSchrijverD12Shore (U : Finset (Fin 12)) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧
  (∀ i : Fin 9, (schrijverD12Arcs1 i).1 ∉ U → (schrijverD12Arcs1 i).2 ∉ U) ∧
  (∀ i : Fin 12, (schrijverD12Arcs0 i).1 ∉ U → (schrijverD12Arcs0 i).2 ∉ U)

instance instDecidableIsSchrijverD12Shore (U : Finset (Fin 12)) :
    Decidable (IsSchrijverD12Shore U) := by
  unfold IsSchrijverD12Shore
  infer_instance

/-- Weight-1 dicut leaving a vertex shore `U` in `D_12^S`. -/
def schrijverD12Dicut (U : Finset (Fin 12)) : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 =>
    (schrijverD12Arcs1 i).1 ∈ U ∧ (schrijverD12Arcs1 i).2 ∉ U

/-- Crossing relation on two vertex shores of `D_12^S`. -/
def Crosses12 (A B : Finset (Fin 12)) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ A ∪ B ≠ Finset.univ

instance instDecidableCrosses12 (A B : Finset (Fin 12)) : Decidable (Crosses12 A B) := by
  unfold Crosses12
  infer_instance

/-- The 4 parity-cut octahedron inequalities on `(a, b, c)`. -/
def InParityOctahedron {α : Type*} [AddGroup α] [LE α] [OfNat α 0] [OfNat α 1] [OfNat α 2]
    (a b c : α) : Prop :=
  (1 ≤ a + b + c ∧ a + b + c ≤ 2) ∧
  (0 ≤ a + b - c ∧ a + b - c ≤ 1) ∧
  (0 ≤ -a + b + c ∧ -a + b + c ≤ 1) ∧
  (0 ≤ a - b + c ∧ a - b + c ≤ 1)

/-- **Obstruction 2.7 (`schrijver_d12_parity_octahedron_no_int_point`):**
Exact algebraic & combinatorial certification of Schrijver's 12-vertex planar non-IDP digraph
`D_12^S` and its regular parity-cut octahedron:
1. All 6 tight shores (`|δ^+| = 2`) are valid shores and 100% cross-free (`0` crossing pairs).
2. All 4 minimal non-tight shores (`|δ^+| = 3`) are valid shores forming a crossing `K_4`
   (every distinct pair crosses).
3. The 4 dijoins `{1,4,7}`, `{0,2,3,5,7}`, `{0,2,4,6,8}`, `{1,3,5,6,8}` hit all 10 minimal dicuts
   and form an exact `1/2`-integral packing of value `ν*_dj = 2 = τ_dc`.
4. The parity-cut octahedron contains the half-integral vertex `(1/2, 1/2, 0)` over `ℚ`, yet
   contains ZERO integer points in all of `ℤ³`, proving that `D_12^S` admits ZERO integral
   2-dijoin packing (`ν_dj < 2 = ν*_dj`). -/
theorem schrijver_d12_parity_octahedron_no_int_point :
    let tightShores : Fin 6 → Finset (Fin 12) := ![
      {0}, Finset.univ.erase 6, {2}, Finset.univ.erase 8, {4}, Finset.univ.erase 10]
    let nonTightShores : Fin 4 → Finset (Fin 12) := ![
      {0, 1, 2, 3, 4, 5}, {0, 4, 5, 6, 7, 11}, {0, 1, 2, 7, 8, 9}, {2, 3, 4, 9, 10, 11}]
    let fracDijoins : Fin 4 → Finset (Fin 9) := ![
      {1, 4, 7}, {0, 2, 3, 5, 7}, {0, 2, 4, 6, 8}, {1, 3, 5, 6, 8}]
    (∀ i : Fin 6, IsSchrijverD12Shore (tightShores i) ∧
      (schrijverD12Dicut (tightShores i)).card = 2) ∧
    (∀ i j : Fin 6, ¬ Crosses12 (tightShores i) (tightShores j)) ∧
    (∀ i : Fin 4, IsSchrijverD12Shore (nonTightShores i) ∧
      (schrijverD12Dicut (nonTightShores i)).card = 3) ∧
    (∀ i j : Fin 4, i ≠ j → Crosses12 (nonTightShores i) (nonTightShores j)) ∧
    (∀ d : Fin 4, (∀ i : Fin 6, (fracDijoins d ∩ schrijverD12Dicut (tightShores i)).Nonempty) ∧
      (∀ i : Fin 4, (fracDijoins d ∩ schrijverD12Dicut (nonTightShores i)).Nonempty)) ∧
    (∀ a : Fin 9, (∑ d : Fin 4, if a ∈ fracDijoins d then (1 / 2 : ℚ) else 0) = 1) ∧
    InParityOctahedron (1 / 2 : ℚ) (1 / 2 : ℚ) (0 : ℚ) ∧
    (∀ a b c : ℤ, ¬ InParityOctahedron a b c) ∧
    ¬ ∃ z : Fin 9 → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧
      (∀ i : Fin 6, 1 ≤ (∑ e ∈ schrijverD12Dicut (tightShores i), z e) ∧
        (∑ e ∈ schrijverD12Dicut (tightShores i), z e) ≤ 1) ∧
      (∀ i : Fin 4, 1 ≤ (∑ e ∈ schrijverD12Dicut (nonTightShores i), z e) ∧
        (∑ e ∈ schrijverD12Dicut (nonTightShores i), z e) ≤ 2) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp <;> norm_num
  · unfold InParityOctahedron; norm_num
  · intro a b c h
    unfold InParityOctahedron at h
    omega
  · rintro ⟨z, _, htight, hnt⟩
    have ht0 : schrijverD12Dicut ({0} : Finset (Fin 12)) = {0, 1} := by decide
    have ht1 : schrijverD12Dicut (Finset.univ.erase (6 : Fin 12)) = {1, 2} := by decide
    have ht2 : schrijverD12Dicut ({2} : Finset (Fin 12)) = {3, 4} := by decide
    have ht3 : schrijverD12Dicut (Finset.univ.erase (8 : Fin 12)) = {4, 5} := by decide
    have ht4 : schrijverD12Dicut ({4} : Finset (Fin 12)) = {6, 7} := by decide
    have ht5 : schrijverD12Dicut (Finset.univ.erase (10 : Fin 12)) = {7, 8} := by decide
    have hn0 : schrijverD12Dicut ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) = {1, 4, 7} := by decide
    have hn1 : schrijverD12Dicut ({0, 4, 5, 6, 7, 11} : Finset (Fin 12)) = {0, 5, 7} := by decide
    have hn2 : schrijverD12Dicut ({0, 1, 2, 7, 8, 9} : Finset (Fin 12)) = {1, 3, 8} := by decide
    have hn3 : schrijverD12Dicut ({2, 3, 4, 9, 10, 11} : Finset (Fin 12)) = {2, 4, 6} := by decide
    have sum2 : ∀ (a b : Fin 9), a ≠ b → ∑ e ∈ ({a, b} : Finset (Fin 9)), z e = z a + z b :=
      fun a b hab => Finset.sum_pair hab
    have sum3 : ∀ (a b c : Fin 9), a ≠ b → a ≠ c → b ≠ c →
        ∑ e ∈ ({a, b, c} : Finset (Fin 9)), z e = z a + z b + z c := by
      intro a b c hab hac hbc
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    have c0 := htight 0; simp only [Matrix.cons_val_zero, ht0, sum2 0 1 (by decide)] at c0
    have c1 := htight 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ht1, sum2 1 2 (by decide)] at c1
    have c2 := htight 2; simp only [Matrix.cons_val, ht2, sum2 3 4 (by decide)] at c2
    have c3 := htight 3; simp only [Matrix.cons_val, ht3, sum2 4 5 (by decide)] at c3
    have c4 := htight 4; simp only [Matrix.cons_val, ht4, sum2 6 7 (by decide)] at c4
    have c5 := htight 5; simp only [Matrix.cons_val, ht5, sum2 7 8 (by decide)] at c5
    have d0 := hnt 0
    simp only [Matrix.cons_val_zero, hn0, sum3 1 4 7 (by decide) (by decide) (by decide)] at d0
    have d1 := hnt 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hn1,
      sum3 0 5 7 (by decide) (by decide) (by decide)] at d1
    have d2 := hnt 2
    simp only [Matrix.cons_val, hn2, sum3 1 3 8 (by decide) (by decide) (by decide)] at d2
    have d3 := hnt 3
    simp only [Matrix.cons_val, hn3, sum3 2 4 6 (by decide) (by decide) (by decide)] at d3
    have hno : InParityOctahedron (z 1) (z 4) (z 7) := by
      unfold InParityOctahedron
      omega
    unfold InParityOctahedron at hno
    omega

/--
info: 'DATG.Core.CrossingPolymatroidIDP.schrijver_d12_parity_octahedron_no_int_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrijver_d12_parity_octahedron_no_int_point

end ExactObstructions

/-! ## Section 3: Active Dual-Measure Transport & `Euler-factT2` Homotopy (`CH(q)` & `BT`) -/

section ActiveDualTransportAndEulerFactT2

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

/-- Adding a single directed arc `(v, u)` to a reflexive relation `A`. -/
def addArc {V : Type*} (A : ReflRel V) (v u : V) : ReflRel V where
  rel x y := A.rel x y ∨ (x = v ∧ y = u)
  refl x := Or.inl (A.refl x)

open Classical in
/-- Set of non-arcs `{(i, k) | ¬ A i k}` of a relation `A`. -/
noncomputable def nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => ¬ A p.1 p.2

private lemma mem_nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {p : V × V} : p ∈ nonArcs A ↔ ¬ A p.1 p.2 := by
  classical
  simp [nonArcs]

open Classical in
/-- Two-sided covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k))

private lemma mem_univGamma {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {i k : V} {e : V × V} :
    e ∈ univGamma A i k ↔
      e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)) := by
  classical
  simp [univGamma]

/-- A bipartite Hall-flow certificate `f` for `(A, w, p)` on the covering graph `Γ^A`. -/
structure HallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative flow from supply non-arc `(i, k)` to demand compatible edge `(a, b)`. -/
  f : (V × V) → (V × V) → ℝ
  /-- Every flow value is nonnegative. -/
  f_nonneg : ∀ ik e : V × V, 0 ≤ f ik e
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ A.rel i k →
    ∑ e ∈ univGamma A.rel i k, f (i, k) e ≤ p i * w k
  /-- Demand satisfaction at every compatible edge `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ A.rel b a →
    p a * w b ≤
      ∑ ik ∈ (nonArcs A.rel).filter (fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2),
        f ik (a, b)

/-- **Theorem 3.1 (`digonSym_zeroSupport_persistence` — Zero-Support Persistence Law):**
Under single-arc digon-symmetrization `A ↦ A ∪ {(v, u)}`, any `HallFlowCert A w p` with
`p v = 0` restricts unconditionally to a valid `HallFlowCert (addArc A v u) w p`. -/
theorem digonSym_zeroSupport_persistence {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (u v : V) (w p : V → ℝ) (hpv : p v = 0)
    (cert : HallFlowCert A w p) :
    Nonempty (HallFlowCert (addArc A v u) w p) := by
  classical
  let A' : ReflRel V := addArc A v u
  let f' : (V × V) → (V × V) → ℝ := fun ik e =>
    if ¬ A.rel ik.1 ik.2 ∧ e ∈ univGamma A.rel ik.1 ik.2 then cert.f ik e else 0
  refine ⟨⟨f', ?_, ?_, ?_⟩⟩
  · intro ik e
    dsimp only [f']
    split_ifs
    · exact cert.f_nonneg ik e
    · exact le_rfl
  · intro i k hnik'
    have hnik : ¬ A.rel i k := fun h => hnik' (Or.inl h)
    calc ∑ e ∈ univGamma A'.rel i k, f' (i, k) e
        = ∑ e ∈ univGamma A'.rel i k,
            if e ∈ univGamma A.rel i k then cert.f (i, k) e else 0 := by
          refine Finset.sum_congr rfl fun e _ => by simp [f', hnik]
      _ = ∑ e ∈ (univGamma A'.rel i k).filter (fun e => e ∈ univGamma A.rel i k),
            cert.f (i, k) e := (Finset.sum_filter _ _).symm
      _ ≤ ∑ e ∈ univGamma A.rel i k, cert.f (i, k) e :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
            fun e _ _ => cert.f_nonneg (i, k) e
      _ ≤ p i * w k := cert.supply_le i k hnik
  · intro a b hab hnba'
    have hnba : ¬ A.rel b a := fun h => hnba' (Or.inl h)
    let SA : Finset (V × V) :=
      (nonArcs A.rel).filter fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2
    let SA' : Finset (V × V) :=
      (nonArcs A'.rel).filter fun ik => (a, b) ∈ univGamma A'.rel ik.1 ik.2
    have hsub : SA.erase (v, u) ⊆ SA' := by
      intro ik hik
      rcases Finset.mem_erase.mp hik with ⟨hne, hikSA⟩
      rcases Finset.mem_filter.mp hikSA with ⟨hna, hgam⟩
      have hna_rel : ¬ A.rel ik.1 ik.2 := mem_nonArcs.mp hna
      have hna' : ¬ A'.rel ik.1 ik.2 := by
        rintro (h1 | ⟨h2, h3⟩)
        · exact hna_rel h1
        · exact hne (Prod.ext h2 h3)
      have hgam_props := mem_univGamma.mp hgam
      have hgam' : (a, b) ∈ univGamma A'.rel ik.1 ik.2 := by
        rw [mem_univGamma]
        refine ⟨hgam_props.1, hnba', ?_⟩
        rcases hgam_props.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inl h1, h2⟩
        · exact Or.inr ⟨h1, Or.inl h2⟩
      exact Finset.mem_filter.mpr ⟨mem_nonArcs.mpr hna', hgam'⟩
    have hvu_zero : (v, u) ∈ SA → cert.f (v, u) (a, b) = 0 := by
      intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨hna, hgam⟩
      have hna_rel : ¬ A.rel v u := mem_nonArcs.mp hna
      have hsup := cert.supply_le v u hna_rel
      rw [hpv, zero_mul] at hsup
      have hle : cert.f (v, u) (a, b) ≤ ∑ e ∈ univGamma A.rel v u, cert.f (v, u) e :=
        Finset.single_le_sum (fun e _ => cert.f_nonneg (v, u) e) hgam
      have hge := cert.f_nonneg (v, u) (a, b)
      linarith
    have hsum_er : ∑ ik ∈ SA, cert.f ik (a, b) = ∑ ik ∈ SA.erase (v, u), cert.f ik (a, b) := by
      by_cases hmem : (v, u) ∈ SA
      · have hsplit := Finset.add_sum_erase SA (fun ik => cert.f ik (a, b)) hmem
        rw [hvu_zero hmem, zero_add] at hsplit
        exact hsplit.symm
      · rw [Finset.erase_eq_of_notMem hmem]
    have hcongr : ∑ ik ∈ SA.erase (v, u), cert.f ik (a, b) =
        ∑ ik ∈ SA.erase (v, u), f' ik (a, b) := by
      refine Finset.sum_congr rfl fun ik hik => ?_
      have hikSA := (Finset.mem_erase.mp hik).2
      rcases Finset.mem_filter.mp hikSA with ⟨hna, hgam⟩
      simp [f', mem_nonArcs.mp hna, hgam]
    calc p a * w b
        ≤ ∑ ik ∈ SA, cert.f ik (a, b) := cert.demand_ge a b hab hnba
      _ = ∑ ik ∈ SA.erase (v, u), f' ik (a, b) := by rw [hsum_er, hcongr]
      _ ≤ ∑ ik ∈ SA', f' ik (a, b) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ik _ _ => by
            dsimp only [f']
            split_ifs
            · exact cert.f_nonneg ik (a, b)
            · exact le_rfl

/--
info: 'DATG.Core.CrossingPolymatroidIDP.digonSym_zeroSupport_persistence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms digonSym_zeroSupport_persistence

open Classical in
/-- Exact rank-1 transport threshold `t*(p, q) ∈ [0, 1)` for a finite linear inequality system
`r : I → V → ℝ`. -/
noncomputable def rank1ShiftThreshold {V I : Type*} [Fintype V] [Fintype I]
    (r : I → V → ℝ) (p q : V → ℝ) : ℝ :=
  let viol : Finset I := Finset.univ.filter fun i => 0 < ∑ v : V, r i v * p v
  if h : viol.Nonempty then
    viol.sup' h fun i =>
      (∑ v : V, r i v * p v) / ((∑ v : V, r i v * p v) - (∑ v : V, r i v * q v))
  else 0

/-- **Theorem 3.2 (`rank1_active_shift_threshold` — Exact Rank-1 Shift Threshold):**
For any finite cut-row system `r : I → V → ℝ` and feasible anchor `q` strictly satisfying all
`p`-violated cuts, the exact threshold `t* = rank1ShiftThreshold r p q` lies in `[0, 1)` and
characterizes feasibility along the line segment `p_t = (1 - t) p + t q`:
`p_t` is feasible iff `t* ≤ t`. -/
theorem rank1_active_shift_threshold {V I : Type*} [Fintype V] [Fintype I]
    (r : I → V → ℝ) (p q : V → ℝ)
    (hq : ∀ i : I, ∑ v : V, r i v * q v ≤ 0)
    (hq_strict : ∀ i : I, 0 < (∑ v : V, r i v * p v) → (∑ v : V, r i v * q v) < 0) :
    (0 ≤ rank1ShiftThreshold r p q ∧ rank1ShiftThreshold r p q < 1) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((∀ i : I, ∑ v : V, r i v * ((1 - t) * p v + t * q v) ≤ 0) ↔
        rank1ShiftThreshold r p q ≤ t)) := by
  let a : I → ℝ := fun i => ∑ v : V, r i v * p v
  let b : I → ℝ := fun i => ∑ v : V, r i v * q v
  have hlin : ∀ (t : ℝ) (i : I),
      (∑ v : V, r i v * ((1 - t) * p v + t * q v)) = (1 - t) * a i + t * b i := by
    intro t i
    calc ∑ v : V, r i v * ((1 - t) * p v + t * q v)
        = ∑ v : V, ((1 - t) * (r i v * p v) + t * (r i v * q v)) :=
          Finset.sum_congr rfl fun v _ => by ring
      _ = (1 - t) * a i + t * b i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold rank1ShiftThreshold
  dsimp only
  constructor
  · split_ifs with hne
    · constructor
      · obtain ⟨i₀, hi₀⟩ := hne
        have hai : 0 < a i₀ := (Finset.mem_filter.mp hi₀).2
        have hbi : b i₀ < 0 := hq_strict i₀ hai
        have h0 : 0 ≤ a i₀ / (a i₀ - b i₀) := div_nonneg (le_of_lt hai) (by linarith)
        exact le_trans h0 (Finset.le_sup' (f := fun i => a i / (a i - b i)) hi₀)
      · refine (Finset.sup'_lt_iff hne).mpr fun i hi => ?_
        have hai : 0 < a i := (Finset.mem_filter.mp hi).2
        have hbi : b i < 0 := hq_strict i hai
        rw [div_lt_one (by linarith)]
        linarith
    · exact ⟨le_rfl, by norm_num⟩
  · intro t ht0 ht1
    constructor
    · intro hfeas
      split_ifs with hne
      · refine Finset.sup'_le hne _ fun i hi => ?_
        have hai : 0 < a i := (Finset.mem_filter.mp hi).2
        have hbi : b i < 0 := hq_strict i hai
        have hle := hfeas i
        rw [hlin t i] at hle
        rw [div_le_iff₀ (by linarith)]
        linarith
      · exact ht0
    · intro hge i
      rw [hlin t i]
      by_cases hai : 0 < a i
      · split_ifs at hge with hne
        · have hi : i ∈ Finset.univ.filter (fun j => 0 < a j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
          have hbi : b i < 0 := hq_strict i hai
          have hle := le_trans (Finset.le_sup' (f := fun j => a j / (a j - b j)) hi) hge
          rw [div_le_iff₀ (by linarith)] at hle
          linarith
        · exact (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩).elim
      · push Not at hai
        have h1t : 0 ≤ 1 - t := by linarith
        have hbi : b i ≤ 0 := hq i
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1t hai)
          (mul_nonpos_of_nonneg_of_nonpos ht0 hbi)

/--
info: 'DATG.Core.CrossingPolymatroidIDP.rank1_active_shift_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank1_active_shift_threshold

open Classical in
/-- Self-contained real-weighted bipartite Gale–Hall theorem proved purely via compactness of the
feasible flow box and shortest-chain flow augmentation (zero Hahn–Banach / Farkas needed!). -/
private lemma weighted_bipartite_gale_hall {S D : Type*}
    [Fintype S] [Fintype D]
    (E : S → D → Prop) (sup : S → ℝ) (dem : D → ℝ)
    (hsup : ∀ s, 0 ≤ sup s) (hdem : ∀ d, 0 ≤ dem d)
    (hhall : ∀ B : Finset D,
      (∑ d ∈ B, dem d) ≤ ∑ s ∈ Finset.univ.filter (fun s => ∃ d ∈ B, E s d), sup s) :
    ∃ g : S → D → ℝ,
      (∀ s d, 0 ≤ g s d) ∧
      (∀ s d, g s d ≠ 0 → E s d) ∧
      (∀ s, ∑ d : D, g s d ≤ sup s) ∧
      (∀ d, dem d ≤ ∑ s : S, g s d) := by
  let K : Set (S × D → ℝ) := { g |
    (∀ p : S × D, 0 ≤ g p) ∧
    (∀ p : S × D, ¬ E p.1 p.2 → g p = 0) ∧
    (∀ s : S, ∑ d : D, g (s, d) ≤ sup s) ∧
    (∀ d : D, ∑ s : S, g (s, d) ≤ dem d) }
  have h0K : (0 : S × D → ℝ) ∈ K :=
    ⟨fun _ => le_rfl, fun _ _ => rfl,
      fun s => by simpa using hsup s, fun d => by simpa using hdem d⟩
  have hK_sub : K ⊆ Set.pi Set.univ fun p : S × D => Set.Icc (0 : ℝ) (sup p.1) := by
    intro g hg p _
    refine ⟨hg.1 p, ?_⟩
    calc g p = g (p.1, p.2) := rfl
      _ ≤ ∑ d : D, g (p.1, d) :=
          Finset.single_le_sum (fun d _ => hg.1 (p.1, d)) (Finset.mem_univ p.2)
      _ ≤ sup p.1 := hg.2.2.1 p.1
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { g : S × D → ℝ | ∀ p : S × D, 0 ≤ g p } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun p : S × D => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed { g : S × D → ℝ | ∀ p : S × D, ¬ E p.1 p.2 → g p = 0 } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun p : S × D => isClosed_iInter fun (_ : ¬ E p.1 p.2) =>
          isClosed_eq (continuous_apply p) continuous_const
    have h3 : IsClosed { g : S × D → ℝ | ∀ s : S, ∑ d : D, g (s, d) ≤ sup s } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun s : S => isClosed_le
          (continuous_finsetSum Finset.univ fun d _ => continuous_apply (s, d)) continuous_const
    have h4 : IsClosed { g : S × D → ℝ | ∀ d : D, ∑ s : S, g (s, d) ≤ dem d } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun d : D => isClosed_le
          (continuous_finsetSum Finset.univ fun s _ => continuous_apply (s, d)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let obj : (S × D → ℝ) → ℝ := fun g => ∑ p : S × D, g p
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun p _ => continuous_apply p
  obtain ⟨g, hgK, hgMax⟩ := hK_compact.exists_isMaxOn ⟨0, h0K⟩ hobj_cont.continuousOn
  have hsat : ∀ d : D, dem d ≤ ∑ s : S, g (s, d) := by
    intro d₀
    by_contra hlt
    push Not at hlt
    let AltChain : ∀ (n : ℕ), (Fin (n + 1) → D) → (Fin (n + 1) → S) → Prop :=
      fun n d s =>
        d 0 = d₀ ∧
        (∀ i : Fin n, E (s i.castSucc) (d i.castSucc) ∧ 0 < g (s i.castSucc, d i.succ)) ∧
        E (s (Fin.last n)) (d (Fin.last n)) ∧
        ∑ v : D, g (s (Fin.last n), v) < sup (s (Fin.last n))
    have hno_aug : ¬ ∃ n d s, AltChain n d s := by
      intro hex
      have hspec := Nat.find_spec hex
      have hmin : ∀ m < Nat.find hex, ¬ ∃ d' s', AltChain m d' s' :=
        fun m hm => Nat.find_min hex hm
      generalize Nat.find hex = n₀ at hspec hmin
      obtain ⟨d, s, hd0, hstep, hElast, hunsat⟩ := hspec
      have hs_inj : Function.Injective s := by
        have hlt_ne : ∀ i j : Fin (n₀ + 1), i.1 < j.1 → s i ≠ s j := by
          intro i j hij hEq
          by_cases hj : j.1 = n₀
          · have hj_last : j = Fin.last n₀ := Fin.ext hj
            let d' : Fin (i.1 + 1) → D := fun k => d ⟨k.1, by omega⟩
            let s' : Fin (i.1 + 1) → S := fun k => s ⟨k.1, by omega⟩
            refine hmin i.1 (by omega) ⟨d', s', ?_, ?_, ?_, ?_⟩
            · exact hd0
            · intro k
              exact hstep ⟨k.1, by omega⟩
            · have hi_eq : (⟨i.1, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext rfl
              change E (s ⟨i.1, by omega⟩) (d ⟨i.1, by omega⟩)
              rw [hi_eq]
              exact (hstep ⟨i.1, by omega⟩).1
            · have hi_eq : (⟨i.1, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext rfl
              change ∑ v : D, g (s ⟨i.1, by omega⟩, v) < sup (s ⟨i.1, by omega⟩)
              rw [hi_eq, hEq, hj_last]
              exact hunsat
          · have hj_lt : j.1 < n₀ := by have := j.2; omega
            set δ : ℕ := j.1 - i.1 with hδ_def
            set m : ℕ := n₀ - δ with hm_def
            have hm_lt : m < n₀ := by omega
            let idx : Fin (m + 1) → Fin (n₀ + 1) := fun k =>
              ⟨if k.1 ≤ i.1 then k.1 else k.1 + δ, by have := k.2; split_ifs <;> omega⟩
            let d' : Fin (m + 1) → D := fun k => d (idx k)
            let s' : Fin (m + 1) → S := fun k => s (idx k)
            refine hmin m hm_lt ⟨d', s', ?_, ?_, ?_, ?_⟩
            · have h0 : idx 0 = 0 := Fin.ext (by simp [idx])
              dsimp only [d']; rw [h0]; exact hd0
            · intro k
              have hk : k.1 < m := k.2
              by_cases hki : k.1 < i.1
              · have h1 : idx k.castSucc = (⟨k.1, by omega⟩ : Fin n₀).castSucc :=
                  Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                have h2 : idx k.succ = (⟨k.1, by omega⟩ : Fin n₀).succ :=
                  Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                dsimp only [d', s']; rw [h1, h2]
                exact hstep ⟨k.1, by omega⟩
              · by_cases hkeq : k.1 = i.1
                · have h1 : idx k.castSucc = (⟨i.1, by omega⟩ : Fin n₀).castSucc :=
                    Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                  have h1i : (⟨i.1, by omega⟩ : Fin n₀).castSucc = i := Fin.ext rfl
                  have h2 : idx k.succ = (⟨j.1, by omega⟩ : Fin n₀).succ :=
                    Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                  have hjc : (⟨j.1, by omega⟩ : Fin n₀).castSucc = j := Fin.ext rfl
                  have hE_i : E (s (⟨i.1, by omega⟩ : Fin n₀).castSucc)
                      (d (⟨i.1, by omega⟩ : Fin n₀).castSucc) := (hstep ⟨i.1, by omega⟩).1
                  have hg_j : 0 < g (s (⟨j.1, by omega⟩ : Fin n₀).castSucc,
                      d (⟨j.1, by omega⟩ : Fin n₀).succ) := (hstep ⟨j.1, by omega⟩).2
                  rw [hjc, ← hEq, ← h1i] at hg_j
                  dsimp only [d', s']; rw [h1, h2]
                  exact ⟨hE_i, hg_j⟩
                · have h1 : idx k.castSucc = (⟨k.1 + δ, by omega⟩ : Fin n₀).castSucc :=
                    Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                  have h2 : idx k.succ = (⟨k.1 + δ, by omega⟩ : Fin n₀).succ :=
                    Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                  dsimp only [d', s']; rw [h1, h2]
                  exact hstep ⟨k.1 + δ, by omega⟩
            · have hlast : idx (Fin.last m) = Fin.last n₀ :=
                Fin.ext (by dsimp only [idx, Fin.val_last]; split_ifs <;> omega)
              dsimp only [d', s']; rw [hlast]; exact hElast
            · have hlast : idx (Fin.last m) = Fin.last n₀ :=
                Fin.ext (by dsimp only [idx, Fin.val_last]; split_ifs <;> omega)
              dsimp only [s']; rw [hlast]; exact hunsat
        intro i j hEq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
        · exact hlt_ne i j h1 hEq
        · exact hlt_ne j i h2 hEq.symm
      let minPos : ℝ :=
        if h : 0 < n₀ then
          (Finset.univ : Finset (Fin n₀)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
            fun i => g (s i.castSucc, d i.succ)
        else 1
      have hminPos_pos : 0 < minPos := by
        dsimp only [minPos]
        split_ifs with h
        · exact (Finset.lt_inf'_iff _).mpr fun i _ => (hstep i).2
        · norm_num
      have hminPos_le : ∀ i : Fin n₀, minPos ≤ g (s i.castSucc, d i.succ) := by
        intro i
        have hpos : 0 < n₀ := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
        simp only [minPos, hpos, ↓reduceDIte]
        exact Finset.inf'_le (fun j : Fin n₀ => g (s j.castSucc, d j.succ)) (Finset.mem_univ i)
      let ε : ℝ := min (dem d₀ - ∑ u : S, g (u, d₀))
        (min (sup (s (Fin.last n₀)) - ∑ v : D, g (s (Fin.last n₀), v)) minPos)
      have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) hminPos_pos)
      have hε_dem : ε ≤ dem d₀ - ∑ u : S, g (u, d₀) := min_le_left _ _
      have hε_sup : ε ≤ sup (s (Fin.last n₀)) - ∑ v : D, g (s (Fin.last n₀), v) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_step : ∀ i : Fin n₀, ε ≤ g (s i.castSucc, d i.succ) := fun i =>
        le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hminPos_le i)
      let g' : S × D → ℝ := fun p =>
        g p + (∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) -
          (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0)
      have hg'K : g' ∈ K := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          dsimp only [g']
          have hadd_nn : 0 ≤ ∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0 :=
            Finset.sum_nonneg fun i _ => by
              by_cases hc : p = (s i, d i)
              · simp only [hc, ↓reduceIte]; exact le_of_lt hε_pos
              · simp only [hc, ↓reduceIte]; exact le_rfl
          by_cases hex_sub : ∃ i₀ : Fin n₀, p = (s i₀.castSucc, d i₀.succ)
          · rcases hex_sub with ⟨i₀, hp_eq⟩
            have hsub_eq : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = ε := by
              rw [Finset.sum_eq_single i₀]
              · simp [hp_eq]
              · intro i _ hne
                have hne_p : p ≠ (s i.castSucc, d i.succ) := by
                  intro h
                  have hs_eq : s i₀.castSucc = s i.castSucc :=
                    congrArg Prod.fst (hp_eq.symm.trans h)
                  have hi_eq := hs_inj hs_eq
                  exact hne (Fin.ext (congrArg Fin.val hi_eq).symm)
                simp [hne_p]
              · intro h; exact (h (Finset.mem_univ i₀)).elim
            rw [hp_eq] at hadd_nn
            rw [hsub_eq, hp_eq]
            linarith [hε_step i₀, hadd_nn]
          · push Not at hex_sub
            have hsub_zero : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [hex_sub i]
            rw [hsub_zero, sub_zero]
            linarith [hgK.1 p]
        · intro p hnE
          dsimp only [g']
          have h1 : g p = 0 := hgK.2.1 p hnE
          have h2 : (∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : p ≠ (s i, d i) := by
              intro h
              apply hnE
              rw [h]
              by_cases hi : i.1 < n₀
              · exact (hstep ⟨i.1, hi⟩).1
              · have hil : i = Fin.last n₀ :=
                  Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
                rw [hil]; exact hElast
            simp [hne]
          have h3 : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : p ≠ (s i.castSucc, d i.succ) := by
              intro h
              have hpos := (hstep i).2
              rw [← h, h1] at hpos
              exact lt_irrefl 0 hpos
            simp [hne]
          rw [h1, h2, h3]; ring
        · intro u
          have hsum_u : ∑ v : D, g' (u, v) =
              (∑ v : D, g (u, v)) + if u = s (Fin.last n₀) then ε else 0 := by
            dsimp only [g']
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : (∑ v : D, ∑ i : Fin (n₀ + 1), if (u, v) = (s i, d i) then ε else 0) =
                ∑ i : Fin (n₀ + 1), if u = s i then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (d i)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hB : (∑ v : D, ∑ i : Fin n₀, if (u, v) = (s i.castSucc, d i.succ) then ε else 0) =
                ∑ i : Fin n₀, if u = s i.castSucc then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (d i.succ)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hA, hB, Fin.sum_univ_castSucc]
            ring
          rw [hsum_u]
          by_cases hu : u = s (Fin.last n₀)
          · simp only [hu, ↓reduceIte]; linarith
          · simp only [hu, ↓reduceIte, add_zero]; exact hgK.2.2.1 u
        · intro v
          have hsum_v : ∑ u : S, g' (u, v) =
              (∑ u : S, g (u, v)) + if v = d₀ then ε else 0 := by
            dsimp only [g']
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : (∑ u : S, ∑ i : Fin (n₀ + 1), if (u, v) = (s i, d i) then ε else 0) =
                ∑ i : Fin (n₀ + 1), if v = d i then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (s i)]
              · simp
              · intro u _ hu; simp [hu]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hB : (∑ u : S, ∑ i : Fin n₀, if (u, v) = (s i.castSucc, d i.succ) then ε else 0) =
                ∑ i : Fin n₀, if v = d i.succ then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (s i.castSucc)]
              · simp
              · intro u _ hu; simp [hu]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hA, hB, Fin.sum_univ_succ, hd0]
            ring
          rw [hsum_v]
          by_cases hv : v = d₀
          · simp only [hv, ↓reduceIte]; linarith
          · simp only [hv, ↓reduceIte, add_zero]; exact hgK.2.2.2 v
      have hobj_gt : obj g < obj g' := by
        have hEq : obj g' = obj g + ε := by
          dsimp only [obj, g']
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have h1 : (∑ p : S × D, ∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) =
              ((n₀ + 1 : ℕ) : ℝ) * ε := by
            rw [Finset.sum_comm]
            have hpt : ∀ i : Fin (n₀ + 1),
                (∑ p : S × D, if p = (s i, d i) then ε else 0) = ε := fun i => by
              rw [Finset.sum_eq_single (s i, d i)]
              · simp
              · intro p _ hp; simp [hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp [hpt]
          have h2 : (∑ p : S × D, ∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) =
              (n₀ : ℝ) * ε := by
            rw [Finset.sum_comm]
            have hpt : ∀ i : Fin n₀,
                (∑ p : S × D, if p = (s i.castSucc, d i.succ) then ε else 0) = ε := fun i => by
              rw [Finset.sum_eq_single (s i.castSucc, d i.succ)]
              · simp
              · intro p _ hp; simp [hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp [hpt]
          rw [h1, h2]
          push_cast
          ring
        linarith
      exact not_le_of_gt hobj_gt (hgMax hg'K)
    -- No augmenting chain => reachable set `B` violates Gale–Hall!
    let ReachD : D → Prop := fun v =>
      ∃ (n : ℕ) (d : Fin (n + 1) → D) (s : Fin n → S),
        d 0 = d₀ ∧ d (Fin.last n) = v ∧
        ∀ i : Fin n, E (s i) (d i.castSucc) ∧ 0 < g (s i, d i.succ)
    let B : Finset D := Finset.univ.filter ReachD
    let A : Finset S := Finset.univ.filter fun u => ∃ v ∈ B, E u v
    have hd0_B : d₀ ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, 0, fun _ => d₀, Fin.elim0, rfl, rfl, ?_⟩
      intro i; exact Fin.elim0 i
    have hA_sat : ∀ u ∈ A, ∑ v : D, g (u, v) = sup u := by
      intro u hu
      have hle := hgK.2.2.1 u
      by_contra hne
      have hlt_u : ∑ v : D, g (u, v) < sup u := lt_of_le_of_ne hle hne
      rcases (Finset.mem_filter.mp hu).2 with ⟨v, hvB, hEuv⟩
      rcases (Finset.mem_filter.mp hvB).2 with ⟨n, d, s, hd0, hdn, hsteps⟩
      let s' : Fin (n + 1) → S := Fin.snoc s u
      refine hno_aug ⟨n, d, s', hd0, ?_, ?_, ?_⟩
      · intro i
        simpa [s', Fin.snoc_castSucc] using hsteps i
      · simpa [s', Fin.snoc_last, hdn] using hEuv
      · simpa [s', Fin.snoc_last] using hlt_u
    have hA_into_B : ∀ u ∈ A, ∀ v : D, v ∉ B → g (u, v) = 0 := by
      intro u hu v hvnot
      have hge := hgK.1 (u, v)
      by_contra hne
      have hpos : 0 < g (u, v) := lt_of_le_of_ne hge (Ne.symm hne)
      rcases (Finset.mem_filter.mp hu).2 with ⟨v', hv'B, hEuv'⟩
      rcases (Finset.mem_filter.mp hv'B).2 with ⟨n, d, s, hd0, hdn, hsteps⟩
      apply hvnot
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, n + 1, Fin.snoc d v, Fin.snoc s u, ?_, ?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using hd0
      · simp [Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hdn]
          exact ⟨hEuv', hpos⟩
        · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
          exact hsteps j
    have hsum_A : ∑ u ∈ A, sup u = ∑ u ∈ A, ∑ v ∈ B, g (u, v) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hA_sat u hu]
      symm
      exact Finset.sum_subset (Finset.subset_univ B) fun v _ hvnot => hA_into_B u hu v hvnot
    have hsum_le : ∑ u ∈ A, ∑ v ∈ B, g (u, v) ≤ ∑ v ∈ B, ∑ u : S, g (u, v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun v _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun u _ _ => hgK.1 (u, v)
    have hsum_lt : ∑ v ∈ B, ∑ u : S, g (u, v) < ∑ v ∈ B, dem v :=
      Finset.sum_lt_sum (fun v _ => hgK.2.2.2 v) ⟨d₀, hd0_B, hlt⟩
    linarith [hhall B]
  exact ⟨fun s d => g (s, d), fun s d => hgK.1 (s, d),
    fun s d hne => by by_contra hnE; exact hne (hgK.2.1 (s, d) hnE),
    hgK.2.2.1, hsat⟩

open Classical in
/-- An `Euler-factT2` certificate on a tournament `T`: a nonnegative Eulerian circulation `h`
supported on strict forward arcs of `T` together with nonnegative Type-1 flow `f1`. -/
structure EulerFactT2Cert {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative Type-2 circulation on strict forward arcs of `T`. -/
  h : V → V → ℝ
  /-- Nonnegative Type-1 flow `f1 i k b` from non-arc `(i, k)` to forward arc `(i, b)`. -/
  f1 : V → V → V → ℝ
  /-- Nonnegativity of `h`. -/
  h_nonneg : ∀ u a : V, 0 ≤ h u a
  /-- Support of `h` lies on strict forward arcs of `T`. -/
  h_supp : ∀ u a : V, h u a ≠ 0 → u ≠ a ∧ T.rel u a
  /-- Circulation (Eulerian flow conservation) at every vertex. -/
  h_euler : ∀ i : V, ∑ a : V, h i a = ∑ u : V, h u i
  /-- Nonnegativity of `f1`. -/
  f1_nonneg : ∀ i k b : V, 0 ≤ f1 i k b
  /-- Support of `f1` lies on valid Type-1 triples `(i, k, b)` (`k → i → b → k`). -/
  f1_supp : ∀ i k b : V, f1 i k b ≠ 0 → ¬ T.rel i k ∧ b ≠ i ∧ T.rel i b ∧ T.rel b k
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ T.rel i k →
    (∑ b : V, f1 i k b) + (∑ a : V, if a ≠ k ∧ T.rel a k then h i a * w k else 0) ≤ p i * w k
  /-- Demand bound at every strict forward arc `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ T.rel b a →
    p a * w b ≤ (∑ k : V, f1 a k b) + (∑ i : V, if ¬ T.rel i b then h i a * w b else 0)

open Classical in
/-- Local 3-cycle supply at `(v, k)` (`k ∈ N^-(v)`) in the vertex-decoupled `Euler-factT2` game. -/
noncomputable def localSupply {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v k : V) : ℝ :=
  w k * ((p v - ∑ a : V, h v a) + ∑ a : V, if a ≠ v ∧ T.rel v a ∧ T.rel k a then h v a else 0)

open Classical in
/-- Local 3-cycle demand at `(v, b)` (`b ∈ N^+(v)`) in the vertex-decoupled `Euler-factT2` game. -/
noncomputable def localDemand {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v b : V) : ℝ :=
  w b * ((p v - ∑ a : V, h v a) + ∑ i : V, if i ≠ v ∧ T.rel i v ∧ T.rel i b then h i v else 0)

open Classical in
/-- Local Gale–Hall condition on the 3-cycle bipartite graph `H_v` at vertex `v`. -/
def LocalThreeCycleHall {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v : V) : Prop :=
  (∀ k : V, ¬ T.rel v k → 0 ≤ localSupply T w p h v k) ∧
  ∀ B : Finset V, (∀ b ∈ B, b ≠ v ∧ T.rel v b) →
    (∑ b ∈ B, localDemand T w p h v b) ≤
      ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B, T.rel b k),
        localSupply T w p h v k

open Classical in
private lemma localSupply_eq_residual {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (w p : V → ℝ) {h : V → V → ℝ}
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    {v k : V} (hnvk : ¬ T.rel v k) :
    localSupply T w p h v k =
      p v * w k - ∑ a : V, if a ≠ k ∧ T.rel a k then h v a * w k else 0 := by
  have hsplit : (∑ a : V, h v a) =
      (∑ a : V, if a ≠ k ∧ T.rel a k then h v a else 0) +
      (∑ a : V, if a ≠ v ∧ T.rel v a ∧ T.rel k a then h v a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : h v a = 0
    · simp [h0]
    · obtain ⟨hva, hTva⟩ := h_supp v a h0
      have hak : a ≠ k := fun h => hnvk (h ▸ hTva)
      have htor := hT a k hak
      by_cases hTak : T.rel a k
      · have hnTka : ¬ T.rel k a := htor.mp hTak
        simp [hak, hTak, hnTka]
      · have hTka : T.rel k a := by by_contra hn; exact hTak (htor.mpr hn)
        simp [hva.symm, hTva, hTak, hTka]
  have hmul : (∑ a : V, if a ≠ k ∧ T.rel a k then h v a * w k else 0) =
      w k * (∑ a : V, if a ≠ k ∧ T.rel a k then h v a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  dsimp only [localSupply]
  rw [hmul, hsplit]
  ring

open Classical in
private lemma localDemand_eq_residual {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (w p : V → ℝ) {h : V → V → ℝ}
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    (h_euler : ∀ i, ∑ a : V, h i a = ∑ u : V, h u i)
    (v b : V) :
    localDemand T w p h v b =
      p v * w b - ∑ i : V, if ¬ T.rel i b then h i v * w b else 0 := by
  have hsplit : (∑ i : V, h i v) =
      (∑ i : V, if ¬ T.rel i b then h i v else 0) +
      (∑ i : V, if i ≠ v ∧ T.rel i v ∧ T.rel i b then h i v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : h i v = 0
    · simp [h0]
    · obtain ⟨hiv, hTiv⟩ := h_supp i v h0
      by_cases hTib : T.rel i b
      · simp [hiv, hTiv, hTib]
      · simp [hTib]
  have hmul : (∑ i : V, if ¬ T.rel i b then h i v * w b else 0) =
      w b * (∑ i : V, if ¬ T.rel i b then h i v else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  dsimp only [localDemand]
  rw [h_euler v, hmul, hsplit]
  ring

open Classical in
/-- **Theorem 3.3 (`eulerFactT2_vertex_decoupling` — Exact Local Decoupling of `Euler-factT2`):**
For a tournament `T`, weights `w`, measure `p`, and nonnegative Eulerian circulation `h` supported
on strict forward arcs of `T`:
1. `(p, h)` completes to an `EulerFactT2Cert T w p` **if and only if** every vertex `v` satisfies
   the decoupled local 3-cycle bipartite Gale–Hall condition `LocalThreeCycleHall T w p h v`.
2. Any inactive vertex with `p v = 0` and `∑ a, h v a = 0` satisfies `LocalThreeCycleHall`
   vacuously. -/
theorem eulerFactT2_vertex_decoupling {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (w p : V → ℝ) (h : V → V → ℝ)
    (h_nonneg : ∀ u a, 0 ≤ h u a)
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    (h_euler : ∀ i, ∑ a : V, h i a = ∑ u : V, h u i) :
    ((∃ cert : EulerFactT2Cert T w p, cert.h = h) ↔
      ∀ v : V, LocalThreeCycleHall T w p h v) ∧
    (∀ v : V, p v = 0 → ∑ a : V, h v a = 0 → LocalThreeCycleHall T w p h v) := by
  constructor
  · constructor
    · rintro ⟨cert, rfl⟩ v
      refine ⟨fun k hnvk => ?_, fun B hB => ?_⟩
      · rw [localSupply_eq_residual hT w p h_supp hnvk]
        have hsup := cert.supply_le v k hnvk
        have hf1_nn : 0 ≤ ∑ b : V, cert.f1 v k b :=
          Finset.sum_nonneg fun b _ => cert.f1_nonneg v k b
        linarith
      · let NB : Finset V := Finset.univ.filter fun k => ¬ T.rel v k ∧ ∃ b ∈ B, T.rel b k
        calc ∑ b ∈ B, localDemand T w p cert.h v b
            = ∑ b ∈ B, (p v * w b - ∑ i : V, if ¬ T.rel i b then cert.h i v * w b else 0) :=
              Finset.sum_congr rfl fun b _ =>
                localDemand_eq_residual w p h_supp h_euler v b
          _ ≤ ∑ b ∈ B, ∑ k : V, cert.f1 v k b := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hvb : v ≠ b := (hB b hb).1.symm
              have hnbv : ¬ T.rel b v := (hT v b hvb).mp (hB b hb).2
              linarith [cert.demand_ge v b hvb hnbv]
          _ = ∑ b ∈ B, ∑ k ∈ NB, cert.f1 v k b := by
              refine Finset.sum_congr rfl fun b hb => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ NB) fun k _ hkNB => ?_
              by_contra hne
              have hsp := cert.f1_supp v k b hne
              exact hkNB (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsp.1, b, hb, hsp.2.2.2⟩)
          _ = ∑ k ∈ NB, ∑ b ∈ B, cert.f1 v k b := Finset.sum_comm
          _ ≤ ∑ k ∈ NB, ∑ b : V, cert.f1 v k b :=
              Finset.sum_le_sum fun k _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                  fun b _ _ => cert.f1_nonneg v k b
          _ ≤ ∑ k ∈ NB, localSupply T w p cert.h v k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hnvk : ¬ T.rel v k := (Finset.mem_filter.mp hk).2.1
              rw [localSupply_eq_residual hT w p h_supp hnvk]
              linarith [cert.supply_le v k hnvk]
    · intro hhall
      have hex_local : ∀ v : V, ∃ g : V → V → ℝ,
          (∀ k b, 0 ≤ g k b) ∧
          (∀ k b, g k b ≠ 0 → ¬ T.rel v k ∧ b ≠ v ∧ T.rel v b ∧ T.rel b k) ∧
          (∀ k, ¬ T.rel v k → ∑ b : V, g k b ≤ localSupply T w p h v k) ∧
          (∀ b, b ≠ v → T.rel v b → localDemand T w p h v b ≤ ∑ k : V, g k b) := by
        intro v
        let E_v : V → V → Prop := fun k b => ¬ T.rel v k ∧ b ≠ v ∧ T.rel v b ∧ T.rel b k
        let sup_v : V → ℝ := fun k => if ¬ T.rel v k then localSupply T w p h v k else 0
        let dem_v : V → ℝ := fun b =>
          if b ≠ v ∧ T.rel v b then max (localDemand T w p h v b) 0 else 0
        have hsup_nn : ∀ k, 0 ≤ sup_v k := fun k => by
          dsimp only [sup_v]
          by_cases hk : ¬ T.rel v k
          · rw [ite_eq_left hk]; exact (hhall v).1 k hk
          · rw [ite_eq_right hk]
        have hdem_nn : ∀ b, 0 ≤ dem_v b := fun b => by
          dsimp only [dem_v]
          by_cases hb : b ≠ v ∧ T.rel v b
          · rw [ite_eq_left hb]; exact le_max_right _ _
          · rw [ite_eq_right hb]
        have hhall_v : ∀ B : Finset V,
            (∑ b ∈ B, dem_v b) ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k := by
          intro B
          let B' : Finset V := B.filter fun b => b ≠ v ∧ T.rel v b ∧ 0 ≤ localDemand T w p h v b
          have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
          have hdem_eq : ∑ b ∈ B, dem_v b = ∑ b ∈ B', localDemand T w p h v b := by
            have h1 : ∑ b ∈ B, dem_v b = ∑ b ∈ B', dem_v b := by
              symm
              refine Finset.sum_subset hB'_sub fun b hb hbnot => ?_
              dsimp only [dem_v]
              by_cases h1 : b ≠ v ∧ T.rel v b
              · have hneg : ¬ (0 ≤ localDemand T w p h v b) := fun hpos =>
                  hbnot (Finset.mem_filter.mpr ⟨hb, h1.1, h1.2, hpos⟩)
                rw [ite_eq_left h1, max_eq_right (le_of_not_ge hneg)]
              · rw [ite_eq_right h1]
            rw [h1]
            refine Finset.sum_congr rfl fun b hb => ?_
            rcases (Finset.mem_filter.mp hb).2 with ⟨h1, h2, h3⟩
            simp [dem_v, h1, h2, max_eq_left h3]
          have hnbh_sub : Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k) ⊆
              Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b) := by
            intro k hk
            rcases (Finset.mem_filter.mp hk).2 with ⟨hnvk, b, hb', hTbk⟩
            rcases Finset.mem_filter.mp hb' with ⟨hbB, hbv, hTvb, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, b, hbB, hnvk, hbv, hTvb, hTbk⟩
          rw [hdem_eq]
          calc ∑ b ∈ B', localDemand T w p h v b
              ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k),
                  localSupply T w p h v k :=
                (hhall v).2 B' fun b hb => ⟨(Finset.mem_filter.mp hb).2.1,
                  (Finset.mem_filter.mp hb).2.2.1⟩
            _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k), sup_v k :=
                Finset.sum_congr rfl fun k hk => by
                  simp [sup_v, (Finset.mem_filter.mp hk).2.1]
            _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k :=
                Finset.sum_le_sum_of_subset_of_nonneg hnbh_sub fun k _ _ => hsup_nn k
        obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩ :=
          weighted_bipartite_gale_hall E_v sup_v dem_v hsup_nn hdem_nn fun B => by
            refine le_trans (hhall_v B) (le_of_eq ?_)
            refine Finset.sum_congr ?_ fun _ _ => rfl
            exact Finset.ext fun k => by simp
        refine ⟨g, hg_nn, hg_supp, ?_, ?_⟩
        · intro k hnvk
          simpa [sup_v, hnvk] using hg_sup k
        · intro b hbv hTvb
          have h1 := hg_dem b
          dsimp only [dem_v] at h1
          rw [ite_eq_left ⟨hbv, hTvb⟩] at h1
          exact le_trans (le_max_left _ _) h1
      choose f1 hf1_nn hf1_supp hf1_sup hf1_dem using hex_local
      refine ⟨⟨h, f1, h_nonneg, h_supp, h_euler, hf1_nn, hf1_supp, ?_, ?_⟩, rfl⟩
      · intro i k hnik
        have hle := hf1_sup i k hnik
        rw [localSupply_eq_residual hT w p h_supp hnik] at hle
        linarith
      · intro a b hab hnba
        have hTab : T.rel a b := (hT a b hab).mpr hnba
        have hle := hf1_dem a b hab.symm hTab
        rw [localDemand_eq_residual w p h_supp h_euler a b] at hle
        linarith
  · intro v hp0 hh0
    have hha0 : ∀ a : V, h v a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => h_nonneg v u).mp hh0 a (Finset.mem_univ a)
    have hhu0 : ∀ u : V, h u v = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h_nonneg a v).mp (by rw [← h_euler v, hh0]) u
        (Finset.mem_univ u)
    have hsup0 : ∀ k, localSupply T w p h v k = 0 := fun k => by
      simp [localSupply, hp0, hha0]
    have hdem0 : ∀ b, localDemand T w p h v b = 0 := fun b => by
      simp [localDemand, hp0, hh0, hhu0]
    exact ⟨fun k _ => by rw [hsup0 k], fun B _ => by simp [hdem0, hsup0]⟩

/--
info: 'DATG.Core.CrossingPolymatroidIDP.eulerFactT2_vertex_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_vertex_decoupling

/-- Lexicographic / module substitution `Q[M_j]` of reflexive relations. -/
def lexTournament {Q : Type*} [DecidableEq Q] {M : Q → Type*}
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j)) : ReflRel (Σ j, M j) where
  rel x y :=
    match x, y with
    | ⟨j₁, x₁⟩, ⟨j₂, x₂⟩ =>
      if h : j₁ = j₂ then (TM j₂).rel (h ▸ x₁) x₂ else TQ.rel j₁ j₂
  refl x := by
    cases x with
    | mk j x => simp [(TM j).refl x]

/-- **Theorem 3.4 (`eulerFactT2_lexProduct_closure` — Unconditional Module-Substitution Closure):**
For ANY lexicographic substitution `T = Q[M_j]` of tournaments with arbitrary weights `w ≥ 0`,
if `(Q, W)` (`W j = ∑_{x ∈ M j} w ⟨j, x⟩`) admits an `EulerFactT2Cert` with measure `pQ`, and
every active module (`pQ j > 0`) admits an `EulerFactT2Cert` for `(TM j, w|_{M j})`, then `(T, w)`
unconditionally admits a full `EulerFactT2Cert` (including zero-weight vertices and inactive
modules). -/
theorem eulerFactT2_lexProduct_closure
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)] [∀ j, Nonempty (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j) (hsumQ : ∑ j : Q, pQ j = 1)
    (cQ : EulerFactT2Cert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (cM : ∀ j : Q, 0 < pQ j → ∃ pj : M j → ℝ,
      (∀ x, 0 ≤ pj x) ∧ (∑ x : M j, pj x = 1) ∧
      Nonempty (EulerFactT2Cert (TM j) (fun x => w ⟨j, x⟩) pj)) :
    ∃ p : (Σ j, M j) → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x : Σ j, M j, p x = 1) ∧
      Nonempty (EulerFactT2Cert (lexTournament TQ TM) w p) := by
  classical
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  have hW_nn : ∀ j : Q, 0 ≤ W j := fun j => Finset.sum_nonneg fun x _ => hw ⟨j, x⟩
  have hW_zero : ∀ j : Q, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw ⟨j, y⟩).mp h0 x (Finset.mem_univ x)
  have hex_mod : ∀ j : Q, ∃ pj : M j → ℝ,
      (∀ x, 0 ≤ pj x) ∧ (∑ x : M j, pj x = 1) ∧
      (0 < pQ j → Nonempty (EulerFactT2Cert (TM j) (fun x => w ⟨j, x⟩) pj)) := by
    intro j
    by_cases hpos : 0 < pQ j
    · obtain ⟨pj, hpj_nn, hpj_sum, hcert⟩ := cM j hpos
      exact ⟨pj, hpj_nn, hpj_sum, fun _ => hcert⟩
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty (M j))
      refine ⟨fun x => if x = x₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num,
        by simp, fun h => (hpos h).elim⟩
  choose pm hpm_nn hpm_sum hpm_cert using hex_mod
  let hm : ∀ j : Q, M j → M j → ℝ := fun j x y =>
    if h : 0 < pQ j then (Classical.choice (hpm_cert j h)).h x y else 0
  let f1m : ∀ j : Q, M j → M j → M j → ℝ := fun j x k b =>
    if h : 0 < pQ j then (Classical.choice (hpm_cert j h)).f1 x k b else 0
  let p : (Σ j, M j) → ℝ := fun x => pQ x.1 * pm x.1 x.2
  let h : (Σ j, M j) → (Σ j, M j) → ℝ := fun x y =>
    if eq : x.1 = y.1 then pQ x.1 * hm x.1 x.2 (eq.symm ▸ y.2)
    else pm x.1 x.2 * cQ.h x.1 y.1 * pm y.1 y.2
  let f1 : (Σ j, M j) → (Σ j, M j) → (Σ j, M j) → ℝ := fun x k b =>
    if eq1 : x.1 = k.1 then
      if eq2 : x.1 = b.1 then pQ x.1 * f1m x.1 x.2 (eq1.symm ▸ k.2) (eq2.symm ▸ b.2)
      else 0
    else if k.1 = b.1 ∨ x.1 = b.1 then 0
    else if W k.1 = 0 ∨ W b.1 = 0 then 0
    else pm x.1 x.2 * (w k / W k.1) * (w b / W b.1) * cQ.f1 x.1 k.1 b.1
  have hp_nn : ∀ x, 0 ≤ p x := fun x => mul_nonneg (hpQ x.1) (hpm_nn x.1 x.2)
  have hp_sum : ∑ x : Σ j, M j, p x = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ j : Q, ∑ x : M j, pQ j * pm j x
        = ∑ j : Q, pQ j * ∑ x : M j, pm j x :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Q, pQ j := by simp [hpm_sum]
      _ = 1 := hsumQ
  have hhm_nn : ∀ j x y, 0 ≤ hm j x y := fun j x y => by
    dsimp only [hm]; split_ifs with hp
    · exact (Classical.choice (hpm_cert j hp)).h_nonneg x y
    · exact le_rfl
  have hf1m_nn : ∀ j x k b, 0 ≤ f1m j x k b := fun j x k b => by
    dsimp only [f1m]; split_ifs with hp
    · exact (Classical.choice (hpm_cert j hp)).f1_nonneg x k b
    · exact le_rfl
  have h_nn : ∀ x y, 0 ≤ h x y := by
    rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
    dsimp only [h]
    split_ifs with heq
    · exact mul_nonneg (hpQ j₁) (hhm_nn j₁ x₁ _)
    · exact mul_nonneg (mul_nonneg (hpm_nn j₁ x₁) (cQ.h_nonneg j₁ j₂)) (hpm_nn j₂ x₂)
  have hite_nn : ∀ (P : Prop) [Decidable P] (u v z : Σ j, M j),
      0 ≤ (if P then h u v * w z else 0) := fun P _ u v z => by
    by_cases hP : P
    · simp only [hP, ↓reduceIte]; exact mul_nonneg (h_nn u v) (hw z)
    · simp only [hP, ↓reduceIte]; exact le_rfl
  have h_supp : ∀ x y, h x y ≠ 0 → x ≠ y ∧ (lexTournament TQ TM).rel x y := by
    rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ hne
    dsimp only [h] at hne
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceDIte] at hne
      have hppos : 0 < pQ j₁ := lt_of_le_of_ne (hpQ j₁) (fun h0 => hne (by simp [← h0]))
      have hm_ne : (Classical.choice (hpm_cert j₁ hppos)).h x₁ x₂ ≠ 0 := by
        intro h0; apply hne; simp [hm, hppos, h0]
      obtain ⟨hxne, hrel⟩ := (Classical.choice (hpm_cert j₁ hppos)).h_supp x₁ x₂ hm_ne
      exact ⟨fun hEq => hxne (by cases hEq; rfl), by simpa [lexTournament] using hrel⟩
    · simp only [heq, ↓reduceDIte] at hne
      have hcQ_ne : cQ.h j₁ j₂ ≠ 0 := fun h0 => hne (by simp [h0])
      obtain ⟨_, hrel⟩ := cQ.h_supp j₁ j₂ hcQ_ne
      exact ⟨fun hEq => heq (congrArg Sigma.fst hEq), by simp [lexTournament, heq, hrel]⟩
  have h_euler : ∀ x, ∑ y : Σ j, M j, h x y = ∑ u : Σ j, M j, h u x := by
    rintro ⟨j, x⟩
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    have hsplit_out : (∑ j' : Q, ∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩) =
        pQ j * (∑ y : M j, hm j x y) + pm j x * ∑ j' : Q, cQ.h j j' := by
      have hterm : ∀ j' : Q, (∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩) =
          (if j' = j then pQ j * ∑ y : M j, hm j x y else 0) + pm j x * cQ.h j j' := by
        intro j'
        by_cases heq : j' = j
        · subst heq
          have hc0 : cQ.h j' j' = 0 := by
            by_contra hne; exact (cQ.h_supp j' j' hne).1 rfl
          simp only [↓reduceIte, hc0, mul_zero, add_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by simp [h]
        · have hne : j ≠ j' := Ne.symm heq
          simp only [heq, ↓reduceIte, zero_add]
          calc ∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩
              = ∑ y : M j', (pm j x * cQ.h j j') * pm j' y :=
                Finset.sum_congr rfl fun y _ => by simp [h, hne]
            _ = pm j x * cQ.h j j' * ∑ y : M j', pm j' y := (Finset.mul_sum _ _ _).symm
            _ = pm j x * cQ.h j j' := by rw [hpm_sum j', mul_one]
      rw [Finset.sum_congr rfl fun j' _ => hterm j', Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hsplit_in : (∑ j' : Q, ∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩) =
        pQ j * (∑ u : M j, hm j u x) + pm j x * ∑ j' : Q, cQ.h j' j := by
      have hterm : ∀ j' : Q, (∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩) =
          (if j' = j then pQ j * ∑ u : M j, hm j u x else 0) + pm j x * cQ.h j' j := by
        intro j'
        by_cases heq : j' = j
        · subst heq
          have hc0 : cQ.h j' j' = 0 := by
            by_contra hne; exact (cQ.h_supp j' j' hne).1 rfl
          simp only [↓reduceIte, hc0, mul_zero, add_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by simp [h]
        · simp only [heq, ↓reduceIte, zero_add]
          calc ∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩
              = ∑ u : M j', (pm j x * cQ.h j' j) * pm j' u :=
                Finset.sum_congr rfl fun u _ => by simp [h, heq]; ring
            _ = pm j x * cQ.h j' j * ∑ u : M j', pm j' u := (Finset.mul_sum _ _ _).symm
            _ = pm j x * cQ.h j' j := by rw [hpm_sum j', mul_one]
      rw [Finset.sum_congr rfl fun j' _ => hterm j', Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit_out, hsplit_in, cQ.h_euler j]
    congr 1
    by_cases hppos : 0 < pQ j
    · simp only [hm, hppos, ↓reduceDIte, (Classical.choice (hpm_cert j hppos)).h_euler x]
    · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
      simp [hp0]
  have hf1_nn : ∀ x k b, 0 ≤ f1 x k b := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
    dsimp only [f1]
    split_ifs with e1 e2 _ _
    · exact mul_nonneg (hpQ j) (hf1m_nn j x _ _)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hpm_nn j x)
        (div_nonneg (hw ⟨j'', k⟩) (hW_nn j'')))
        (div_nonneg (hw ⟨j', b⟩) (hW_nn j'))) (cQ.f1_nonneg j j'' j')
  have hf1_supp : ∀ x k b, f1 x k b ≠ 0 →
      ¬ (lexTournament TQ TM).rel x k ∧ b ≠ x ∧
      (lexTournament TQ TM).rel x b ∧ (lexTournament TQ TM).rel b k := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩ hne
    dsimp only [f1] at hne
    by_cases e1 : j = j''
    · subst e1
      by_cases e2 : j = j'
      · subst e2
        simp only [↓reduceDIte] at hne
        have hppos : 0 < pQ j := lt_of_le_of_ne (hpQ j) (fun h0 => hne (by simp [← h0]))
        have hm_ne : (Classical.choice (hpm_cert j hppos)).f1 x k b ≠ 0 := fun h0 =>
          hne (by simp [f1m, hppos, h0])
        obtain ⟨h1, h2, h3, h4⟩ := (Classical.choice (hpm_cert j hppos)).f1_supp x k b hm_ne
        exact ⟨by simpa [lexTournament] using h1, fun hEq => h2 (by cases hEq; rfl),
          by simpa [lexTournament] using h3, by simpa [lexTournament] using h4⟩
      · simp [e2] at hne
    · simp only [e1, ↓reduceDIte] at hne
      by_cases hkb : j'' = j' ∨ j = j'
      · simp [hkb] at hne
      · push Not at hkb
        by_cases hW0 : W j'' = 0 ∨ W j' = 0
        · simp [hkb.1, hkb.2, hW0] at hne
        · simp only [hkb.1, hkb.2, or_self, ↓reduceIte, hW0] at hne
          have hQ_ne : cQ.f1 j j'' j' ≠ 0 := fun h0 => hne (by simp [h0])
          obtain ⟨h1, h2, h3, h4⟩ := cQ.f1_supp j j'' j' hQ_ne
          exact ⟨by simp [lexTournament, e1, h1],
            fun hEq => hkb.2 (congrArg Sigma.fst hEq).symm,
            by simp [lexTournament, hkb.2, h3],
            by simp [lexTournament, Ne.symm hkb.1, h4]⟩
  have hsup_le : ∀ x k, ¬ (lexTournament TQ TM).rel x k →
      (∑ b : Σ j, M j, f1 x k b) +
        (∑ a : Σ j, M j, if a ≠ k ∧ (lexTournament TQ TM).rel a k then h x a * w k else 0) ≤
      p x * w k := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ hnxk
    by_cases ej : j = j''
    · subst ej
      have hnxk_m : ¬ (TM j).rel x k := by simpa [lexTournament] using hnxk
      have hf1_eq : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j, k⟩ b) =
          pQ j * ∑ b : M j, f1m j x k b := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => by simp [f1]
        · intro j' _ hj'; refine Finset.sum_eq_zero fun b _ => by simp [f1, Ne.symm hj']
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hh_eq : (∑ a : Σ j', M j',
          if a ≠ ⟨j, k⟩ ∧ (lexTournament TQ TM).rel a ⟨j, k⟩ then h ⟨j, x⟩ a * w ⟨j, k⟩ else 0) =
          pQ j * ∑ a : M j, if a ≠ k ∧ (TM j).rel a k then hm j x a * w ⟨j, k⟩ else 0 := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun a _ => by
            simp only [lexTournament, ↓reduceDIte, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and, h]
            split_ifs <;> ring
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases hcond : (⟨j', a⟩ : Σ q, M q) ≠ ⟨j, k⟩ ∧
              (lexTournament TQ TM).rel ⟨j', a⟩ ⟨j, k⟩
          · rw [ite_eq_left hcond]
            have hT_j'j : TQ.rel j' j := by simpa [lexTournament, hj'] using hcond.2
            have hnT_jj' : ¬ TQ.rel j j' := (hTQ j' j hj').mp hT_j'j
            have hcQ0 : cQ.h j j' = 0 := by
              by_contra hne; exact hnT_jj' (cQ.h_supp j j' hne).2
            simp [h, Ne.symm hj', hcQ0]
          · rw [ite_eq_right hcond]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hf1_eq, hh_eq]
      by_cases hppos : 0 < pQ j
      · have hcm := (Classical.choice (hpm_cert j hppos)).supply_le x k hnxk_m
        have hmul := mul_le_mul_of_nonneg_left hcm (le_of_lt hppos)
        simp only [hm, f1m, hppos, ↓reduceDIte]
        dsimp only [p]
        linarith
      · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
        simp [p, hp0]
    · have hnxk_Q : ¬ TQ.rel j j'' := by simpa [lexTournament, ej] using hnxk
      by_cases hWj'' : W j'' = 0
      · have hwk0 : w ⟨j'', k⟩ = 0 := hW_zero j'' hWj'' k
        have hf1_0 : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j'', k⟩ b) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [f1, ej, hWj'']
        simp [hf1_0, hwk0]
      · have hWj''_pos : 0 < W j'' := lt_of_le_of_ne (hW_nn j'') (Ne.symm hWj'')
        have hf1_le : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j'', k⟩ b) ≤
            pm j x * (w ⟨j'', k⟩ / W j'') * ∑ j' : Q, cQ.f1 j j'' j' := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_le_sum fun j' _ => ?_
          by_cases hbad : j'' = j' ∨ j = j' ∨ W j' = 0
          · have hzero : (∑ b : M j', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              dsimp only [f1]
              rcases hbad with h1 | h2 | h3
              · simp only [ej, ↓reduceDIte]; simp only [h1, true_or, ↓reduceIte]
              · simp only [ej, ↓reduceDIte]; simp only [h2, or_true, ↓reduceIte]
              · simp [ej, h3]
            rw [hzero]
            exact mul_nonneg (mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j'', k⟩) (hW_nn j'')))
              (cQ.f1_nonneg j j'' j')
          · push Not at hbad
            refine le_of_eq ?_
            calc ∑ b : M j', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
                = ∑ b : M j', (pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' / W j') *
                    w ⟨j', b⟩ :=
                  Finset.sum_congr rfl fun b _ => by
                    simp only [f1, ej, hbad.1, hbad.2.1, hWj'', hbad.2.2, or_self, ↓reduceDIte,
                      ↓reduceIte]
                    ring
              _ = pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' / W j' * W j' :=
                  (Finset.mul_sum _ _ _).symm
              _ = pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' :=
                  div_mul_cancel₀ _ hbad.2.2
        have hh_eq : (∑ a : Σ j', M j',
            if a ≠ ⟨j'', k⟩ ∧ (lexTournament TQ TM).rel a ⟨j'', k⟩ then
              h ⟨j, x⟩ a * w ⟨j'', k⟩ else 0) =
            pm j x * (w ⟨j'', k⟩ / W j'') *
              (∑ j' : Q, if j' ≠ j'' ∧ TQ.rel j' j'' then cQ.h j j' * W j'' else 0) := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          by_cases h1 : j' = j
          · subst h1
            simp only [lexTournament, ej, ↓reduceDIte, hnxk_Q, and_false, ↓reduceIte,
              Finset.sum_const_zero, mul_zero]
          · by_cases h2 : j' = j''
            · subst h2
              have hcond : ¬ TQ.rel j j' := hnxk_Q
              have hc0 : cQ.h j j' = 0 := by
                by_contra hne; exact hcond (cQ.h_supp j j' hne).2
              simp [h, ej, hc0]
            · simp only [lexTournament, h2, ↓reduceDIte, ne_eq, Sigma.mk.injEq, false_and,
                not_false_eq_true, true_and, h, Ne.symm h1]
              by_cases hT : TQ.rel j' j''
              · simp only [hT, ↓reduceIte]
                calc ∑ a : M j', pm j x * cQ.h j j' * pm j' a * w ⟨j'', k⟩
                    = (pm j x * cQ.h j j' * w ⟨j'', k⟩) * ∑ a : M j', pm j' a := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
                  _ = pm j x * cQ.h j j' * w ⟨j'', k⟩ := by rw [hpm_sum j', mul_one]
                  _ = pm j x * (w ⟨j'', k⟩ / W j'') * (cQ.h j j' * W j'') := by
                      field_simp [hWj'']
              · simp [hT]
        have hQsup := cQ.supply_le j j'' hnxk_Q
        have hfac_nn : 0 ≤ pm j x * (w ⟨j'', k⟩ / W j'') :=
          mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j'', k⟩) (hW_nn j''))
        have hmul := mul_le_mul_of_nonneg_left hQsup hfac_nn
        have hrhs : pm j x * (w ⟨j'', k⟩ / W j'') * (pQ j * W j'') = p ⟨j, x⟩ * w ⟨j'', k⟩ := by
          dsimp only [p]; field_simp [hWj'']
        rw [hh_eq]
        linarith
  have hdem_ge : ∀ a b, a ≠ b → ¬ (lexTournament TQ TM).rel b a →
      p a * w b ≤ (∑ k : Σ j, M j, f1 a k b) +
        (∑ i : Σ j, M j, if ¬ (lexTournament TQ TM).rel i b then h i a * w b else 0) := by
    rintro ⟨j, x⟩ ⟨j', b⟩ hab hnba
    by_cases ej : j = j'
    · subst ej
      have hab_m : x ≠ b := fun hEq => hab (by rw [hEq])
      have hnba_m : ¬ (TM j).rel b x := by simpa [lexTournament] using hnba
      have hf1_eq : (∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j, b⟩) =
          pQ j * ∑ k : M j, f1m j x k b := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by simp [f1]
        · intro j'' _ hj''; refine Finset.sum_eq_zero fun k _ => by simp [f1, Ne.symm hj'']
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hh_ge : pQ j * (∑ i : M j, if ¬ (TM j).rel i b then hm j i x * w ⟨j, b⟩ else 0) ≤
          ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j, b⟩ then h i ⟨j, x⟩ * w ⟨j, b⟩ else 0 := by
        rw [Fintype.sum_sigma]
        have hsing := Finset.single_le_sum
          (f := fun j'' : Q => ∑ i : M j'',
            if ¬ (lexTournament TQ TM).rel ⟨j'', i⟩ ⟨j, b⟩ then
              h ⟨j'', i⟩ ⟨j, x⟩ * w ⟨j, b⟩ else 0)
          (fun j'' _ => Finset.sum_nonneg fun i _ => hite_nn _ _ _ _)
          (Finset.mem_univ j)
        refine le_trans ?_ hsing
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
        simp only [lexTournament, ↓reduceDIte, h]
        split_ifs <;> ring
      by_cases hppos : 0 < pQ j
      · have hcm := (Classical.choice (hpm_cert j hppos)).demand_ge x b hab_m hnba_m
        have hmul := mul_le_mul_of_nonneg_left hcm (le_of_lt hppos)
        simp only [hm, f1m, hppos, ↓reduceDIte] at hf1_eq hh_ge
        dsimp only [p]
        linarith
      · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
        have hnn1 : 0 ≤ ∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j, b⟩ :=
          Finset.sum_nonneg fun k _ => hf1_nn _ _ _
        have hnn2 : 0 ≤ ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j, b⟩ then h i ⟨j, x⟩ * w ⟨j, b⟩ else 0 :=
          Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
        simp only [p, hp0, zero_mul]
        linarith
    · have hnba_Q : ¬ TQ.rel j' j := by simpa [lexTournament, Ne.symm ej] using hnba
      by_cases hWj' : W j' = 0
      · have hwb0 : w ⟨j', b⟩ = 0 := hW_zero j' hWj' b
        have hnn1 : 0 ≤ ∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j', b⟩ :=
          Finset.sum_nonneg fun k _ => hf1_nn _ _ _
        have hnn2 : 0 ≤ ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j', b⟩ then h i ⟨j, x⟩ * w ⟨j', b⟩ else 0 :=
          Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
        rw [hwb0] at hnn2
        rw [hwb0, mul_zero]
        linarith
      · have hf1_eq : (∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j', b⟩) =
            pm j x * (w ⟨j', b⟩ / W j') * ∑ j'' : Q, cQ.f1 j j'' j' := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j'' _ => ?_
          by_cases h1 : j = j''
          · subst h1
            have hc0 : cQ.f1 j j j' = 0 := by
              by_contra hne; exact (cQ.f1_supp j j j' hne).1 (TQ.refl j)
            simp [f1, ej, hc0]
          · by_cases h2 : j'' = j'
            · subst h2
              have hc0 : cQ.f1 j j'' j'' = 0 := by
                by_contra hne
                have hsp := cQ.f1_supp j j'' j'' hne
                exact hsp.1 hsp.2.2.1
              simp [f1, h1, hc0]
            · by_cases hWj'' : W j'' = 0
              · have hc0 : cQ.f1 j j'' j' = 0 := by
                  by_cases hT : TQ.rel j j''
                  · by_contra hne; exact (cQ.f1_supp j j'' j' hne).1 hT
                  · have hsup := cQ.supply_le j j'' hT
                    have hWj''_sum : (∑ y : M j'', w ⟨j'', y⟩) = 0 := hWj''
                    simp only [hWj''_sum, mul_zero, ite_self, Finset.sum_const_zero,
                      add_zero] at hsup
                    have hle := Finset.single_le_sum (fun b' _ => cQ.f1_nonneg j j'' b')
                      (Finset.mem_univ j')
                    have hge := cQ.f1_nonneg j j'' j'
                    linarith
                simp [f1, h1, h2, hWj'', hc0]
              · calc ∑ k : M j'', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
                    = ∑ k : M j'', (pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' / W j'') *
                        w ⟨j'', k⟩ :=
                      Finset.sum_congr rfl fun k _ => by
                        simp only [f1, h1, h2, ej, hWj'', hWj', or_self, ↓reduceDIte, ↓reduceIte]
                        ring
                  _ = pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' / W j'' * W j'' :=
                      (Finset.mul_sum _ _ _).symm
                  _ = pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' :=
                      div_mul_cancel₀ _ hWj''
        have hh_ge : pm j x * (w ⟨j', b⟩ / W j') *
            (∑ j'' : Q, if ¬ TQ.rel j'' j' then cQ.h j'' j * W j' else 0) ≤
            ∑ i : Σ j'', M j'',
              if ¬ (lexTournament TQ TM).rel i ⟨j', b⟩ then h i ⟨j, x⟩ * w ⟨j', b⟩ else 0 := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_le_sum fun j'' _ => ?_
          by_cases h1 : j'' = j
          · subst h1
            have hc0 : cQ.h j'' j'' = 0 := by
              by_contra hne; exact (cQ.h_supp j'' j'' hne).1 rfl
            simp only [hc0, zero_mul, ite_self, mul_zero]
            exact Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
          · by_cases h2 : j'' = j'
            · subst h2
              have hc0 : cQ.h j'' j = 0 := by
                by_contra hne; exact hnba_Q (cQ.h_supp j'' j hne).2
              simp only [hc0, zero_mul, ite_self, mul_zero]
              exact Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
            · simp only [lexTournament, h2, ↓reduceDIte, h, h1]
              by_cases hT : ¬ TQ.rel j'' j'
              · rw [ite_eq_left hT]
                refine le_of_eq ?_
                calc pm j x * (w ⟨j', b⟩ / W j') * (cQ.h j'' j * W j')
                    = pm j x * cQ.h j'' j * w ⟨j', b⟩ := by field_simp [hWj']
                  _ = (pm j x * cQ.h j'' j * w ⟨j', b⟩) * ∑ i : M j'', pm j'' i := by
                      rw [hpm_sum j'', mul_one]
                  _ = ∑ i : M j'', pm j'' i * cQ.h j'' j * pm j x * w ⟨j', b⟩ := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                  _ = ∑ i : M j'', if ¬ TQ.rel j'' j' then
                        pm j'' i * cQ.h j'' j * pm j x * w ⟨j', b⟩ else 0 :=
                      Finset.sum_congr rfl fun i _ => (ite_eq_left hT).symm
              · simp only [ite_eq_right hT, mul_zero, Finset.sum_const_zero, le_rfl]
        have hQdem := cQ.demand_ge j j' ej hnba_Q
        have hfac_nn : 0 ≤ pm j x * (w ⟨j', b⟩ / W j') :=
          mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j', b⟩) (hW_nn j'))
        have hmul := mul_le_mul_of_nonneg_left hQdem hfac_nn
        have hlhs : pm j x * (w ⟨j', b⟩ / W j') * (pQ j * W j') = p ⟨j, x⟩ * w ⟨j', b⟩ := by
          dsimp only [p]; field_simp [hWj']
        rw [hf1_eq]
        linarith
  exact ⟨p, hp_nn, hp_sum, ⟨⟨h, f1, h_nn, h_supp, h_euler, hf1_nn, hf1_supp, hsup_le, hdem_ge⟩⟩⟩

/--
info: 'DATG.Core.CrossingPolymatroidIDP.eulerFactT2_lexProduct_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_lexProduct_closure

/-- Cyclic successor `i + 1 (mod L)` on `Fin L` (no `[NeZero L]` instance required). -/
def finNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩

/-- Cyclic predecessor `i - 1 (mod L)` on `Fin L` (no `[NeZero L]` instance required). -/
def finPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + (L - 1)) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩

private lemma finNext_finPrev {L : ℕ} (i : Fin L) : finNext (finPrev i) = i := by
  apply Fin.ext
  have hi : i.1 < L := i.2
  dsimp only [finNext, finPrev]
  rw [Nat.mod_add_mod]
  have h : i.1 + (L - 1) + 1 = i.1 + L := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma finPrev_finNext {L : ℕ} (i : Fin L) : finPrev (finNext i) = i := by
  apply Fin.ext
  have hi : i.1 < L := i.2
  dsimp only [finNext, finPrev]
  rw [Nat.mod_add_mod]
  have h : i.1 + 1 + (L - 1) = i.1 + L := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma finNext_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : finNext i ≠ i := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp only [finNext] at hv
  have hi : i.1 < L := i.2
  by_cases h1 : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : i.1 + 1 = L := by omega
    rw [h2, Nat.mod_self] at hv; omega

private lemma finPrev_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : finPrev i ≠ i := fun h =>
  finNext_ne_self hL (finPrev i) (by rw [finNext_finPrev, h])

private lemma finNext_ne_finPrev {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : finNext i ≠ finPrev i := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp only [finNext, finPrev] at hv
  have hi : i.1 < L := i.2
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hprev : (i.1 + (L - 1)) % L = i.1 - 1 := by
      have h1 : i.1 + (L - 1) = (i.1 - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev] at hv
    by_cases hlast : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have h2 : i.1 + 1 = L := by omega
      rw [h2, Nat.mod_self] at hv; omega

/-- Uniform probability vector supported on a directed cycle `cyc : Fin L ↪ V` with mass `α` per
vertex. -/
def cycleMeasure {V : Type*} [DecidableEq V] {L : ℕ} (cyc : Fin L ↪ V) (α : ℝ) (v : V) : ℝ :=
  ∑ i : Fin L, if v = cyc i then α else 0

/-- Uniform directed-cycle circulation of intensity `α` along `cyc : Fin L ↪ V`. -/
def cycleCirc {V : Type*} [DecidableEq V] {L : ℕ} (cyc : Fin L ↪ V) (α : ℝ) (u v : V) : ℝ :=
  ∑ i : Fin L, if u = cyc i ∧ v = cyc (finNext i) then α else 0

open Classical in
/-- **Theorem 3.6(1) (`eulerFactT2_backChord_necessity`):**
For any tournament `T` with strictly positive weights `w > 0` and any directed cycle `cyc` of
length `L ≥ 3`, if the zero-residual single-cycle pair `(cycleMeasure cyc α, cycleCirc cyc α)`
(`α > 0`) extends to an `EulerFactT2Cert`, then EVERY consecutive triple `(v⁻, v, v⁺)` MUST have
the back-chord `v⁺ → v⁻`. -/
theorem eulerFactT2_backChord_necessity {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {L : ℕ} (hL : 3 ≤ L) (cyc : Fin L ↪ V)
    (hcyc : ∀ i : Fin L, T.rel (cyc i) (cyc (finNext i)))
    {α : ℝ} (hα : 0 < α)
    (cert : EulerFactT2Cert T w (cycleMeasure cyc α))
    (hh : cert.h = cycleCirc cyc α) :
    ∀ i : Fin L, T.rel (cyc (finNext i)) (cyc (finPrev i)) := by
  intro i
  have hvp_ne : cyc i ≠ cyc (finNext i) :=
    fun h => (finNext_ne_self (by omega) i).symm (cyc.injective h)
  have hvpm_ne : cyc (finNext i) ≠ cyc (finPrev i) :=
    fun h => finNext_ne_finPrev hL i (cyc.injective h)
  by_contra hnb
  have hfwd : T.rel (cyc (finPrev i)) (cyc (finNext i)) := (hT _ _ hvpm_ne.symm).mpr hnb
  have hp_i : cycleMeasure cyc α (cyc i) = α := by
    dsimp only [cycleMeasure]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [cyc.injective.ne hj.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hh_val : ∀ (u v : V), cert.h u v =
      ∑ j : Fin L, if u = cyc j ∧ v = cyc (finNext j) then α else 0 := fun u v => by
    rw [hh]; rfl
  have hh_out : cert.h (cyc i) (cyc (finNext i)) = α := by
    rw [hh_val]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [cyc.injective.ne hj.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hh_in_zero : (∑ u : V, if ¬ T.rel u (cyc (finNext i)) then
      cert.h u (cyc i) * w (cyc (finNext i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hcond : ¬ T.rel u (cyc (finNext i))
    · rw [ite_eq_left hcond]
      have hhu0 : cert.h u (cyc i) = 0 := by
        rw [hh_val]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hEq : u = cyc j ∧ cyc i = cyc (finNext j)
        · exfalso
          have hj_eq : finNext j = i := (cyc.injective hEq.2).symm
          have hj_sub : j = finPrev i := by rw [← hj_eq, finPrev_finNext]
          rw [hEq.1, hj_sub] at hcond
          exact hcond hfwd
        · rw [ite_eq_right hEq]
      simp [hhu0]
    · rw [ite_eq_right hcond]
  have hf1_zero : ∀ k : V, cert.f1 (cyc i) k (cyc (finNext i)) = 0 := by
    intro k
    by_contra hne
    obtain ⟨hnvk, _, _, hTpk⟩ := cert.f1_supp (cyc i) k (cyc (finNext i)) hne
    have hpk_ne : cyc (finNext i) ≠ k := fun h => hnvk (h ▸ hcyc i)
    have hsup := cert.supply_le (cyc i) k hnvk
    rw [hp_i] at hsup
    have hf1_le : cert.f1 (cyc i) k (cyc (finNext i)) ≤ ∑ b : V, cert.f1 (cyc i) k b :=
      Finset.single_le_sum (fun b _ => cert.f1_nonneg (cyc i) k b) (Finset.mem_univ _)
    have hh_le : α * w k ≤
        ∑ a : V, if a ≠ k ∧ T.rel a k then cert.h (cyc i) a * w k else 0 := by
      have hsing := Finset.single_le_sum
        (f := fun a : V => if a ≠ k ∧ T.rel a k then cert.h (cyc i) a * w k else 0)
        (fun a _ => by
          by_cases hc : a ≠ k ∧ T.rel a k
          · rw [ite_eq_left hc]
            exact mul_nonneg (cert.h_nonneg _ _) (le_of_lt (hw k))
          · rw [ite_eq_right hc])
        (Finset.mem_univ (cyc (finNext i)))
      simpa [hpk_ne, hTpk, hh_out] using hsing
    have hf1_nn := cert.f1_nonneg (cyc i) k (cyc (finNext i))
    have hf1_le0 : cert.f1 (cyc i) k (cyc (finNext i)) ≤ 0 := by linarith
    exact hne (le_antisymm hf1_le0 hf1_nn)
  have hdem := cert.demand_ge (cyc i) (cyc (finNext i)) hvp_ne ((hT _ _ hvp_ne).mp (hcyc i))
  rw [hp_i, hh_in_zero, Finset.sum_eq_zero fun k _ => hf1_zero k, add_zero] at hdem
  have hpos : 0 < α * w (cyc (finNext i)) := mul_pos hα (hw (cyc (finNext i)))
  linarith

/--
info: 'DATG.Core.CrossingPolymatroidIDP.eulerFactT2_backChord_necessity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_backChord_necessity

/-- The rotational tournament `C_{2r+1}(1, ..., r)` on `ZMod (2 * r + 1)`:
`u → v` iff `(v - u).val ≤ r`. -/
def rotationalTournament (r : ℕ) : ReflRel (ZMod (2 * r + 1)) where
  rel u v := (v - u).val ≤ r
  refl u := by simp

open Classical in
/-- **Theorem 3.6(2) (`rotational_tournament_all_w_eulerFactT2`):**
For EVERY `r ≥ 1` and EVERY nonnegative weight vector `w : ZMod (2 * r + 1) → ℝ`, the rotational
tournament `C_{2r+1}(1, ..., r)` is a tournament and admits a weight-independent zero-flow
(`f1 ≡ 0`) `EulerFactT2Cert` driven by its uniform step-`+r` Hamiltonian cycle. -/
theorem rotational_tournament_all_w_eulerFactT2 (r : ℕ) (hr : 1 ≤ r)
    (w : ZMod (2 * r + 1) → ℝ) (hw : ∀ v, 0 ≤ w v) :
    IsTournament (rotationalTournament r) ∧
    Nonempty (EulerFactT2Cert (rotationalTournament r) w
      (fun _ => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ))) := by
  have : NeZero (2 * r + 1) := ⟨by omega⟩
  have hval_neg : ∀ x : ZMod (2 * r + 1), x ≠ 0 → (-x).val = 2 * r + 1 - x.val := by
    intro x hx
    rw [ZMod.neg_val]
    simp [hx]
  have hT : IsTournament (rotationalTournament r) := by
    intro u v huv
    dsimp only [rotationalTournament]
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hpos : 0 < (v - u).val := Nat.pos_of_ne_zero fun h0 =>
      hne ((ZMod.val_eq_zero (v - u)).mp h0)
    have hlt : (v - u).val < 2 * r + 1 := ZMod.val_lt (v - u)
    have hneg_eq : (u - v).val = 2 * r + 1 - (v - u).val := by
      have : u - v = -(v - u) := by ring
      rw [this, hval_neg (v - u) hne]
    omega
  refine ⟨hT, ?_⟩
  let c : ℝ := (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  let rZ : ZMod (2 * r + 1) := (r : ZMod (2 * r + 1))
  have hrZ_val : rZ.val = r := ZMod.val_natCast_of_lt (by omega)
  let h : ZMod (2 * r + 1) → ZMod (2 * r + 1) → ℝ := fun u v => if v = u + rZ then c else 0
  have hh_nn : ∀ u a, 0 ≤ h u a := fun u a => by
    dsimp only [h]
    by_cases heq : a = u + rZ
    · rw [ite_eq_left heq]; exact hc_nn
    · rw [ite_eq_right heq]
  refine ⟨⟨h, fun _ _ _ => 0, hh_nn, ?_, ?_, fun _ _ _ => le_rfl,
    fun _ _ _ h0 => (h0 rfl).elim, ?_, ?_⟩⟩
  · intro u a hne
    have ha : a = u + rZ := by
      by_contra hnot; exact hne (by simp [h, hnot])
    subst ha
    refine ⟨?_, ?_⟩
    · intro hEq
      have hr0 : rZ = 0 := by simpa using congrArg (fun x => x - u) hEq.symm
      have := congrArg ZMod.val hr0
      rw [hrZ_val, ZMod.val_zero] at this
      omega
    · dsimp only [rotationalTournament]
      have : u + rZ - u = rZ := by ring
      rw [this, hrZ_val]
  · intro i
    have h1 : (∑ a : ZMod (2 * r + 1), h i a) = c := by
      dsimp only [h]
      rw [Finset.sum_eq_single (i + rZ)]
      · simp
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h2 : (∑ u : ZMod (2 * r + 1), h u i) = c := by
      dsimp only [h]
      rw [Finset.sum_eq_single (i - rZ)]
      · simp
      · intro u _ hu
        have hne : i ≠ u + rZ := fun hEq => hu (by rw [hEq]; ring)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h1, h2]
  · intro i k _
    simp only [Finset.sum_const_zero, zero_add]
    have h1 : (∑ a : ZMod (2 * r + 1),
        if a ≠ k ∧ (rotationalTournament r).rel a k then h i a * w k else 0) ≤
        ∑ a : ZMod (2 * r + 1), h i a * w k :=
      Finset.sum_le_sum fun a _ => by
        by_cases hc : a ≠ k ∧ (rotationalTournament r).rel a k
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]; exact mul_nonneg (hh_nn i a) (hw k)
    have h2 : (∑ a : ZMod (2 * r + 1), h i a * w k) = c * w k := by
      rw [← Finset.sum_mul]
      have : (∑ a : ZMod (2 * r + 1), h i a) = c := by
        dsimp only [h]
        rw [Finset.sum_eq_single (i + rZ)]
        · simp
        · intro a _ ha; simp [ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [this]
    linarith
  · intro a b hab hnba
    simp only [Finset.sum_const_zero, zero_add]
    have hTab : (rotationalTournament r).rel a b := (hT a b hab).mpr hnba
    have hba_pos : 1 ≤ (b - a).val := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      exact Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero (b - a)).mp h0)
    have hba_le : (b - a).val ≤ r := hTab
    have hnot_rel : ¬ (rotationalTournament r).rel (a - rZ) b := by
      dsimp only [rotationalTournament]
      have hsub : b - (a - rZ) = (b - a) + rZ := by ring
      rw [hsub, ZMod.val_add, hrZ_val, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsing := Finset.single_le_sum
      (f := fun i : ZMod (2 * r + 1) =>
        if ¬ (rotationalTournament r).rel i b then h i a * w b else 0)
      (fun i _ => by
        by_cases hc : ¬ (rotationalTournament r).rel i b
        · rw [ite_eq_left hc]; exact mul_nonneg (hh_nn i a) (hw b)
        · rw [ite_eq_right hc])
      (Finset.mem_univ (a - rZ))
    simpa [h, c, hnot_rel] using hsing

/--
info: 'DATG.Core.CrossingPolymatroidIDP.rotational_tournament_all_w_eulerFactT2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotational_tournament_all_w_eulerFactT2

open Classical in
/-- A back-chorded directed cycle `cyc : Fin L ↪ V` in `(T, w)` that is locally Hall-balanced at
every cycle vertex (Theorem 3.6(4)). -/
def IsLocallyHallBalancedCycle {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) (L : ℕ) (cyc : Fin L ↪ V) : Prop :=
  3 ≤ L ∧
  (∀ i : Fin L, T.rel (cyc i) (cyc (finNext i))) ∧
  (∀ i : Fin L, T.rel (cyc (finNext i)) (cyc (finPrev i))) ∧
  ∀ (i : Fin L) (B : Finset V),
    (∀ b ∈ B, b ≠ cyc i ∧ T.rel (cyc i) b ∧ T.rel (cyc (finPrev i)) b) →
      (∑ b ∈ B, w b) ≤
        ∑ k ∈ Finset.univ.filter (fun k =>
          ¬ T.rel (cyc i) k ∧ ¬ T.rel (cyc (finNext i)) k ∧ ∃ b ∈ B, T.rel b k), w k

open Classical in
/-- **Theorem 3.6(4) (`bt_disjoint_cycles_conic_pooling` — Bermond–Thomassen Cycle-Packing
Conic Pooling Bridge):**
Any vertex-disjoint packing of `r` locally Hall-balanced back-chorded cycles in a weighted
tournament `(T, w)` (`w ≥ 0`) generates an entire `(r - 1)`-simplex of valid `EulerFactT2Cert`
certificates parameterized by all convex weights `α : Fin r → ℝ` (`α ≥ 0`, `∑ α = 1`). -/
theorem bt_disjoint_cycles_conic_pooling {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {r : ℕ} (L : Fin r → ℕ) (cyc : ∀ j : Fin r, Fin (L j) ↪ V)
    (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ∀ t₁ t₂, cyc j₁ t₁ ≠ cyc j₂ t₂)
    (hbal : ∀ j : Fin r, IsLocallyHallBalancedCycle T w (L j) (cyc j))
    (α : Fin r → ℝ) (hα_nn : ∀ j, 0 ≤ α j) (hα_sum : ∑ j : Fin r, α j = 1) :
    let p : V → ℝ := fun v => ∑ j : Fin r, cycleMeasure (cyc j) (α j / (L j : ℝ)) v
    let h : V → V → ℝ := fun u v => ∑ j : Fin r, cycleCirc (cyc j) (α j / (L j : ℝ)) u v
    (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    ∃ cert : EulerFactT2Cert T w p, cert.h = h := by
  dsimp only
  let c : Fin r → ℝ := fun j => α j / (L j : ℝ)
  have hc_nn : ∀ j : Fin r, 0 ≤ c j := fun j => div_nonneg (hα_nn j) (Nat.cast_nonneg _)
  let p : V → ℝ := fun v => ∑ j : Fin r, cycleMeasure (cyc j) (c j) v
  let h : V → V → ℝ := fun u v => ∑ j : Fin r, cycleCirc (cyc j) (c j) u v
  have hp_nn : ∀ v : V, 0 ≤ p v := fun v =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => by
      by_cases heq : v = cyc j t
      · rw [ite_eq_left heq]; exact hc_nn j
      · rw [ite_eq_right heq]
  have hp_sum : ∑ v : V, p v = 1 := by
    dsimp only [p, cycleMeasure]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin r, (∑ v : V, ∑ t : Fin (L j), if v = cyc j t then c j else 0) =
        α j := by
      intro j
      rw [Finset.sum_comm]
      have hpt : ∀ t : Fin (L j), (∑ v : V, if v = cyc j t then c j else 0) = c j := fun t => by
        rw [Finset.sum_eq_single (cyc j t)]
        · simp
        · intro v _ hv; simp [hv]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hL_ne : ((L j : ℕ) : ℝ) ≠ 0 := by
        have hL3 : 3 ≤ L j := (hbal j).1
        exact_mod_cast (by omega : L j ≠ 0)
      simp [hpt, c, mul_div_cancel₀ _ hL_ne]
    simp [hinner, hα_sum]
  have hh_nn : ∀ u a, 0 ≤ h u a := fun u a => by
    dsimp only [h, cycleCirc]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => by
      by_cases hc : u = cyc j t ∧ a = cyc j (finNext t)
      · rw [ite_eq_left hc]; exact hc_nn j
      · rw [ite_eq_right hc]
  have hh_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a := by
    intro u a hne
    have hex : ∃ j : Fin r, cycleCirc (cyc j) (c j) u a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun j _ => hall j)
    rcases hex with ⟨j, hj⟩
    have hex_t : ∃ t : Fin (L j), u = cyc j t ∧ a = cyc j (finNext t) := by
      by_contra hall; push Not at hall
      exact hj (Finset.sum_eq_zero fun t _ => by
        have : ¬ (u = cyc j t ∧ a = cyc j (finNext t)) := fun h1 => hall t h1.1 h1.2
        simp [this])
    rcases hex_t with ⟨t, rfl, rfl⟩
    have hL3 : 3 ≤ L j := (hbal j).1
    exact ⟨fun hEq => (finNext_ne_self (by omega) t).symm ((cyc j).injective hEq), (hbal j).2.1 t⟩
  have hh_out_eq_p : ∀ v : V, ∑ a : V, h v a = p v := by
    intro v
    dsimp only [h, p, cycleCirc, cycleMeasure]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (cyc j (finNext t))]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hh_in_eq_p : ∀ v : V, ∑ u : V, h u v = p v := by
    intro v
    dsimp only [h, p, cycleCirc, cycleMeasure]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hstep : ∀ t : Fin (L j),
        (∑ u : V, if u = cyc j t ∧ v = cyc j (finNext t) then c j else 0) =
          if v = cyc j (finNext t) then c j else 0 := fun t => by
      rw [Finset.sum_eq_single (cyc j t)]
      · simp
      · intro u _ hu; simp [hu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun t _ => hstep t]
    let eNext : Fin (L j) ≃ Fin (L j) := ⟨finNext, finPrev, finPrev_finNext, finNext_finPrev⟩
    exact Fintype.sum_equiv eNext _ _ fun t => rfl
  have hh_euler : ∀ v : V, ∑ a : V, h v a = ∑ u : V, h u v := fun v => by
    rw [hh_out_eq_p v, hh_in_eq_p v]
  refine ⟨hp_nn, hp_sum, (eulerFactT2_vertex_decoupling hT w p h hh_nn hh_supp hh_euler).1.mpr ?_⟩
  intro v
  by_cases hon : ∃ (j : Fin r) (t : Fin (L j)), v = cyc j t
  · rcases hon with ⟨j₀, t₀, rfl⟩
    have hL3 : 3 ≤ L j₀ := (hbal j₀).1
    have hvp_ne : cyc j₀ (finNext t₀) ≠ cyc j₀ t₀ :=
      fun hEq => finNext_ne_self (by omega) t₀ ((cyc j₀).injective hEq)
    have hvm_ne : cyc j₀ (finPrev t₀) ≠ cyc j₀ t₀ :=
      fun hEq => finPrev_ne_self (by omega) t₀ ((cyc j₀).injective hEq)
    have hh_out_val : ∀ a : V, h (cyc j₀ t₀) a = if a = cyc j₀ (finNext t₀) then c j₀ else 0 := by
      intro a
      dsimp only [h, cycleCirc]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single t₀]
        · simp
        · intro t _ ht; simp [(cyc j₀).injective.ne ht.symm]
        · intro hm; exact (hm (Finset.mem_univ t₀)).elim
      · intro j _ hj
        refine Finset.sum_eq_zero fun t _ => by simp [hdisj j₀ j hj.symm t₀ t]
      · intro hm; exact (hm (Finset.mem_univ j₀)).elim
    have hh_in_val : ∀ u : V, h u (cyc j₀ t₀) = if u = cyc j₀ (finPrev t₀) then c j₀ else 0 := by
      intro u
      dsimp only [h, cycleCirc]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single (finPrev t₀)]
        · simp [finNext_finPrev]
        · intro t _ ht
          have hne_t : finNext t ≠ t₀ := fun hEq => ht (by rw [← hEq, finPrev_finNext])
          simp [(cyc j₀).injective.ne hne_t.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro j _ hj
        refine Finset.sum_eq_zero fun t _ => by simp [hdisj j₀ j hj.symm t₀ (finNext t)]
      · intro hm; exact (hm (Finset.mem_univ j₀)).elim
    have hsup_eq : ∀ k : V, ¬ T.rel (cyc j₀ t₀) k →
        localSupply T w p h (cyc j₀ t₀) k =
          c j₀ * (if ¬ T.rel (cyc j₀ (finNext t₀)) k then w k else 0) := by
      intro k hnk
      have hk_ne_p : k ≠ cyc j₀ (finNext t₀) := fun hEq => hnk (hEq ▸ (hbal j₀).2.1 t₀)
      dsimp only [localSupply]
      rw [hh_out_eq_p, sub_self, zero_add]
      have hsum1 : (∑ a : V, if a ≠ cyc j₀ t₀ ∧ T.rel (cyc j₀ t₀) a ∧ T.rel k a then
          h (cyc j₀ t₀) a else 0) =
          if T.rel k (cyc j₀ (finNext t₀)) then c j₀ else 0 := by
        rw [Finset.sum_eq_single (cyc j₀ (finNext t₀))]
        · simp [hvp_ne, (hbal j₀).2.1 t₀, hh_out_val]
        · intro a _ ha; simp [hh_out_val a, ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsum1, hT k (cyc j₀ (finNext t₀)) hk_ne_p]
      split_ifs <;> ring
    have hdem_eq : ∀ b : V,
        localDemand T w p h (cyc j₀ t₀) b =
          c j₀ * (if T.rel (cyc j₀ (finPrev t₀)) b then w b else 0) := by
      intro b
      dsimp only [localDemand]
      rw [hh_out_eq_p, sub_self, zero_add]
      have hsum1 : (∑ i : V, if i ≠ cyc j₀ t₀ ∧ T.rel i (cyc j₀ t₀) ∧ T.rel i b then
          h i (cyc j₀ t₀) else 0) =
          if T.rel (cyc j₀ (finPrev t₀)) b then c j₀ else 0 := by
        rw [Finset.sum_eq_single (cyc j₀ (finPrev t₀))]
        · have hTm : T.rel (cyc j₀ (finPrev t₀)) (cyc j₀ t₀) := by
            simpa [finNext_finPrev] using (hbal j₀).2.1 (finPrev t₀)
          simp [hvm_ne, hTm, hh_in_val]
        · intro i _ hi; simp [hh_in_val i, hi]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsum1]
      split_ifs <;> ring
    refine ⟨fun k hnk => ?_, fun B hB => ?_⟩
    · rw [hsup_eq k hnk]
      by_cases hcond : ¬ T.rel (cyc j₀ (finNext t₀)) k
      · rw [ite_eq_left hcond]; exact mul_nonneg (hc_nn j₀) (hw k)
      · rw [ite_eq_right hcond, mul_zero]
    · let B' : Finset V := B.filter fun b => T.rel (cyc j₀ (finPrev t₀)) b
      have hB'_props : ∀ b ∈ B',
          b ≠ cyc j₀ t₀ ∧ T.rel (cyc j₀ t₀) b ∧ T.rel (cyc j₀ (finPrev t₀)) b := fun b hb =>
        ⟨(hB b (Finset.mem_filter.mp hb).1).1, (hB b (Finset.mem_filter.mp hb).1).2,
          (Finset.mem_filter.mp hb).2⟩
      have hlhs : ∑ b ∈ B, localDemand T w p h (cyc j₀ t₀) b = c j₀ * ∑ b ∈ B', w b := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => by rw [hdem_eq b]; split_ifs <;> ring
      let N' : Finset V := Finset.univ.filter fun k =>
        ¬ T.rel (cyc j₀ t₀) k ∧ ¬ T.rel (cyc j₀ (finNext t₀)) k ∧ ∃ b ∈ B', T.rel b k
      let NB : Finset V := Finset.univ.filter fun k =>
        ¬ T.rel (cyc j₀ t₀) k ∧ ∃ b ∈ B, T.rel b k
      have hN'_sub : N' ⊆ NB := by
        intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨h1, _, b, hb', hTbk⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, b, (Finset.mem_filter.mp hb').1, hTbk⟩
      have hhall_j := (hbal j₀).2.2.2 t₀ B' hB'_props
      rw [hlhs]
      calc c j₀ * ∑ b ∈ B', w b
          ≤ c j₀ * ∑ k ∈ N', w k := mul_le_mul_of_nonneg_left hhall_j (hc_nn j₀)
        _ = ∑ k ∈ N', localSupply T w p h (cyc j₀ t₀) k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2, _⟩
            rw [hsup_eq k h1, ite_eq_left h2]
        _ ≤ ∑ k ∈ NB, localSupply T w p h (cyc j₀ t₀) k :=
            Finset.sum_le_sum_of_subset_of_nonneg hN'_sub fun k hk _ => by
              rw [hsup_eq k (Finset.mem_filter.mp hk).2.1]
              by_cases hcond : ¬ T.rel (cyc j₀ (finNext t₀)) k
              · rw [ite_eq_left hcond]; exact mul_nonneg (hc_nn j₀) (hw k)
              · rw [ite_eq_right hcond, mul_zero]
  · push Not at hon
    have hp0 : p v = 0 := Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun t _ => by simp [hon j t]
    exact (eulerFactT2_vertex_decoupling hT w p h hh_nn hh_supp hh_euler).2 v hp0
      (by rw [hh_out_eq_p v, hp0])

/--
info: 'DATG.Core.CrossingPolymatroidIDP.bt_disjoint_cycles_conic_pooling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bt_disjoint_cycles_conic_pooling

end ActiveDualTransportAndEulerFactT2

end DATG.Core.CrossingPolymatroidIDP
