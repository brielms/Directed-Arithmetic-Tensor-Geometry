/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# High-Girth Obstructions, Shell-Disjoint `(M_single)`, Eulerian Refutations, Universal Cycles,
and All-`d` Symplectic-Lift No-Go Theorems

This self-contained, pure-Mathlib Lean 4.35.0 module formalizes five structural pillars of
Directed Arithmetic Tensor Geometry (DATG):

## Section 1: General-Girth Acyclic Local-Sink/Source Obstruction
* `HighGirthAndEulerCirculation.girth_lt_acyclic`: every vertex subset of size `< g` in a digraph
  of directed girth at least `g` is acyclic.
* `HighGirthAndEulerCirculation.acyclic_has_sink_and_source` and
  `HighGirthAndEulerCirculation.girth_lt_has_sink_and_source`: every nonempty acyclic subset
  (hence every nonempty subset of size `< g`) has both a local sink and a local source.
* `HighGirthAndEulerCirculation.girth_ge_five_square_antisymm`: directed girth `≥ 5` implies
  antisymmetry of the relational square `A^2`.

## Section 2: Shell-Disjoint Unconditional `(M_single)` Theorem
* `HighGirthAndEulerCirculation.shellDisjoint_minOutDeg_payoff_nonpos`: direct fractional proof
  that every finite nonempty sinkless shell-disjoint reflexive `C_3`-free digraph admits a
  single minimum-out-degree vertex `i*` satisfying `payoff A w z i* ≤ 0` for all `z ∈ [0, 1]^{V×V}`.
* `HighGirthAndEulerCirculation.statementM_implies_weighted_SNC3` and
  `HighGirthAndEulerCirculation.shellDisjoint_statementM_and_SNC3`: unconditional Statement `(M)`
  and real-weighted `SNC_3` for all shell-disjoint hosts.

## Section 3: Exact Potential Obstruction, Minimal Refutations, and `UnivCFZ` Circulation Bound
* `HighGirthAndEulerCirculation.eulerian_circulation_payoff_bound` and
  `HighGirthAndEulerCirculation.directed_cycle_certifies_statementM`: exact Eulerian circulation
  upper bound and directed-cycle sufficiency for Statement `(M)`.
* `HighGirthAndEulerCirculation.potential_refutes_euler_bound` and
  `HighGirthAndEulerCirculation.potential_refutes_euler_support`: telescoping potential criterion
  ruling out all Eulerian circulations for `(M_Euler_bound)` and `(M_Euler_support)`.
* `HighGirthAndEulerCirculation.g6_bip_refutes_euler_bound_and_support`: exact `Fin 6` witness
  `G6_bip` with `w = ![1, 1, 1, 2, 2, 2]` refuting both `(M_Euler_bound)` and `(M_Euler_support)`
  while certifying `payoff ≤ -1` at singleton vertex `3`.
* `HighGirthAndEulerCirculation.g7_unw_eb_refutes_euler_bound_unweighted`: exact `Fin 7`
  unweighted refutation of `(M_Euler_bound)`.
* `HighGirthAndEulerCirculation.univCFZ_eulerian_circulation_bound` and
  `HighGirthAndEulerCirculation.univCFZ_zero_gap_cycle_certifies`: unrestricted Eulerian
  circulation bound and zero-gap cycle criterion for `UniversalCoupledCFZ`.

## Section 4: Universal All-`w` Single-Cycle Theorems
* `HighGirthAndEulerCirculation.g8_marc_universal_4cycle_all_w`: exact `-w 5` 4-cycle identity
  on `G8_marc`, certifying both `StatementM` and `UniversalCoupledCFZ` for all `w ≥ 0`.
* `HighGirthAndEulerCirculation.circulant1s_girth_ge_five` and
  `HighGirthAndEulerCirculation.circulant_g5_universal_cycle`: infinite family of circulants
  `C_n(1, s)` (`s ≥ 3`, `n ≥ 3s + 1`) with exact `-∑ w` step-`s` circulation identity certifying
  `StatementM` for all `w ≥ 0`, and girth `≥ 5` whenever `n ≥ 3s + 2` and `n ≠ 4s`.

## Section 5: Unconditional All-`d` Symplectic-Lift No-Go Theorems
* `HighGirthAndEulerCirculation.gl_d_gauge_equivalence`: exact all-`d` `GL_d(K)` gauge reduction
  of any pairing matrix `M` to standard `I_d`.
* `HighGirthAndEulerCirculation.det_toBlockMat_eq_pow`,
  `HighGirthAndEulerCirculation.frobenius_Rd_nilpotent_perturbation_const_det`,
  `HighGirthAndEulerCirculation.toBlockMat_mul_inv_diag_block`, and
  `HighGirthAndEulerCirculation.frobenius_Rd_degree0_tight_kills_odd_support`: all-`d` Frobenius
  `K[ε]/(ε^d)` determinant power law, nilpotent perturbation invariance, and normalized odd-support
  collapse at degree-0 tight rows.
* `HighGirthAndEulerCirculation.skew_gamma_trace_kill`: exact trace kill of skew `X`-`X` pairing
  `γ` over any field with `(n : K) ≠ 0`.
-/

namespace HighGirthAndEulerCirculation

open Finset
open scoped BigOperators Matrix

/-! ## Section 1: General-Girth Acyclic Local-Sink/Source Obstruction -/

section Section1Girth

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- The opposite (arc-reversed) reflexive relation. -/
def ReflRel.op {V : Type*} (A : ReflRel V) : ReflRel V where
  rel u v := A.rel v u
  refl := A.refl

/-- A reflexive relation `A` has directed girth at least `g` if it admits no nonempty closed
strict directed walk of length strictly less than `g`. -/
def HasDirectedGirthAtLeast {V : Type*} (A : ReflRel V) (g : ℕ) : Prop :=
  ∀ (m : ℕ) (_ : NeZero m), m < g →
    ¬ ∃ c : Fin m → V, ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))

/-- A finite vertex subset `K` is acyclic in `A` if it contains no nonempty closed strict
directed walk. -/
def IsAcyclicSet {V : Type*} (A : ReflRel V) (K : Finset V) : Prop :=
  ¬ ∃ (m : ℕ) (_ : NeZero m) (c : Fin m → V),
      (∀ t : Fin m, c t ∈ K) ∧ ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))

private lemma fin_add_one_val_of_lt {m : ℕ} [NeZero m] (x : Fin m) (hx : x.val + 1 < m) :
    (x + 1 : Fin m).val = x.val + 1 := by
  have hm : 1 < m := by omega
  change (x.val + (1 % m)) % m = x.val + 1
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hx]

private lemma fin_add_one_eq_zero_of_eq {m : ℕ} [NeZero m] (x : Fin m) (hx : x.val + 1 = m) :
    (x + 1 : Fin m) = 0 := by
  apply Fin.ext
  by_cases hm1 : m = 1
  · subst hm1
    change (x.val + (1 % 1)) % 1 = 0
    simp
  · have hm : 1 < m := by omega
    change (x.val + (1 % m)) % m = 0
    rw [Nat.mod_eq_of_lt hm, hx, Nat.mod_self]

/-- **General-Girth Acyclicity (`girth_lt_acyclic`):** every vertex subset `K` of cardinality
strictly less than `g` in a reflexive relation of directed girth at least `g` is acyclic. -/
theorem girth_lt_acyclic {V : Type*} (A : ReflRel V) {g : ℕ}
    (hg : HasDirectedGirthAtLeast A g) (K : Finset V) (hK : K.card < g) :
    IsAcyclicSet A K := by
  classical
  intro hex
  let P : ℕ → Prop := fun m =>
    ∃ (_ : NeZero m) (c : Fin m → V),
      (∀ t : Fin m, c t ∈ K) ∧ ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))
  have hP : ∃ m, P m := hex
  let m := Nat.find hP
  obtain ⟨hm, c, hcK, hc⟩ := Nat.find_spec hP
  have hmin : ∀ l < m, ¬ P l := fun l hl => Nat.find_min hP hl
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact Or.inl h
      · exact Or.inr h
    suffices hshort : ∀ (a b : Fin m), a.val < b.val → c a = c b → False by
      rcases hlt_or with h | h
      · exact hshort i j h hij
      · exact hshort j i h hij.symm
    intro a b hab hcab
    let L := b.val - a.val
    have hLpos : 0 < L := by omega
    have hLlt : L < m := by omega
    have : NeZero L := ⟨by omega⟩
    let c' : Fin L → V := fun k => c ⟨a.val + k.val, by omega⟩
    refine hmin L hLlt ⟨inferInstance, c', fun k => hcK _, fun k => ?_⟩
    let idx : Fin m := ⟨a.val + k.val, by omega⟩
    have hidx_lt : idx.val + 1 < m := by
      change a.val + k.val + 1 < m
      have hkl : k.val < L := k.isLt
      have hbm : b.val < m := b.isLt
      omega
    have hstep := hc idx
    by_cases hk : k.val + 1 < L
    · have hk1 : (k + 1 : Fin L).val = k.val + 1 := fin_add_one_val_of_lt k hk
      have hx1 : idx + 1 = ⟨a.val + (k + 1).val, by omega⟩ := by
        apply Fin.ext
        rw [fin_add_one_val_of_lt idx hidx_lt]
        change a.val + k.val + 1 = a.val + (k + 1).val
        rw [hk1]
        omega
      simpa only [c', idx, hx1] using hstep
    · have hk_eq : k.val + 1 = L := by omega
      have hk1 : (k + 1 : Fin L) = 0 := fin_add_one_eq_zero_of_eq k hk_eq
      have hx1 : idx + 1 = b := by
        apply Fin.ext
        rw [fin_add_one_val_of_lt idx hidx_lt]
        change a.val + k.val + 1 = b.val
        omega
      rw [hx1, ← hcab] at hstep
      have hc'0 : c' (k + 1) = c a := by
        rw [hk1]
        change c ⟨a.val + 0, _⟩ = c a
        exact congrArg c (Fin.ext (by simp))
      simpa only [c', idx, hc'0] using hstep
  have hsub : (Finset.univ : Finset (Fin m)).image c ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hcK t
  have hcard : m ≤ K.card := by
    have himg : ((Finset.univ : Finset (Fin m)).image c).card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← himg]
    exact Finset.card_le_card hsub
  exact hg m hm (lt_of_le_of_lt hcard hK) ⟨c, hc⟩

private lemma isAcyclicSet_op {V : Type*} {A : ReflRel V} {K : Finset V}
    (hacyc : IsAcyclicSet A K) : IsAcyclicSet A.op K := by
  rintro ⟨m, hm, c, hcK, hc⟩
  apply hacyc
  refine ⟨m, hm, fun t => c (-t), fun t => hcK (-t), fun t => ?_⟩
  have hstep := hc (-(t + 1))
  have hidx : -(t + 1) + 1 = -t := by
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  rw [hidx] at hstep
  exact ⟨hstep.1.symm, hstep.2⟩

private lemma acyclic_has_sink {V : Type*} (A : ReflRel V) (K : Finset V)
    (hK : K.Nonempty) (hacyc : IsAcyclicSet A K) :
    ∃ s ∈ K, ∀ v ∈ K, v ≠ s → ¬ A.rel s v := by
  by_contra hnosink
  push Not at hnosink
  have hstep : ∀ x : {x // x ∈ K}, ∃ y : {x // x ∈ K}, y.1 ≠ x.1 ∧ A.rel x.1 y.1 := by
    intro x
    rcases hnosink x.1 x.2 with ⟨y, hyK, hyne, hxy⟩
    exact ⟨⟨y, hyK⟩, hyne, hxy⟩
  choose f hfne hfrel using hstep
  obtain ⟨x₀, hx₀⟩ := hK
  let seq : Fin (K.card + 1) → {x // x ∈ K} := fun k => f^[k.val] ⟨x₀, hx₀⟩
  have hcard : Fintype.card {x // x ∈ K} < Fintype.card (Fin (K.card + 1)) := by
    simp
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with h | h
    · exact Or.inl h
    · exact Or.inr h
  suffices hwalk : ∀ (a b : Fin (K.card + 1)), a.val < b.val → seq a = seq b → False by
    rcases hlt_or with h | h
    · exact hwalk i j h hij_eq
    · exact hwalk j i h hij_eq.symm
  intro a b hab hseq
  let m := b.val - a.val
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let c : Fin m → V := fun t => (f^[a.val + t.val] ⟨x₀, hx₀⟩).1
  apply hacyc
  refine ⟨m, inferInstance, c, fun t => (f^[a.val + t.val] ⟨x₀, hx₀⟩).2, fun t => ?_⟩
  have hsucc : f (f^[a.val + t.val] ⟨x₀, hx₀⟩) = f^[a.val + (t + 1).val] ⟨x₀, hx₀⟩ := by
    by_cases ht : t.val + 1 < m
    · rw [fin_add_one_val_of_lt t ht, ← Nat.add_assoc, Function.iterate_succ_apply']
    · have ht_eq : t.val + 1 = m := by omega
      rw [fin_add_one_eq_zero_of_eq t ht_eq]
      change f (f^[a.val + t.val] ⟨x₀, hx₀⟩) = f^[a.val + 0] ⟨x₀, hx₀⟩
      have h1 : f (f^[a.val + t.val] ⟨x₀, hx₀⟩) = f^[b.val] ⟨x₀, hx₀⟩ := by
        rw [← Function.iterate_succ_apply' f (a.val + t.val)]
        have hba : (a.val + t.val).succ = b.val := by omega
        rw [hba]
      have h2 : f^[a.val + 0] ⟨x₀, hx₀⟩ = f^[a.val] ⟨x₀, hx₀⟩ := by simp
      rw [h2]
      exact h1.trans hseq.symm
  have hne_t : (f (f^[a.val + t.val] ⟨x₀, hx₀⟩)).1 ≠ (f^[a.val + t.val] ⟨x₀, hx₀⟩).1 :=
    hfne _
  have hrel_t : A.rel (f^[a.val + t.val] ⟨x₀, hx₀⟩).1 (f (f^[a.val + t.val] ⟨x₀, hx₀⟩)).1 :=
    hfrel _
  rw [hsucc] at hne_t hrel_t
  exact ⟨hne_t.symm, hrel_t⟩

/-- **Acyclic Local-Sink and Local-Source Obstruction (`acyclic_has_sink_and_source`):**
every finite nonempty acyclic subset `K` of a reflexive relation `A` has both a local sink
and a local source. -/
theorem acyclic_has_sink_and_source {V : Type*} (A : ReflRel V) (K : Finset V)
    (hK : K.Nonempty) (hacyc : IsAcyclicSet A K) :
    (∃ s ∈ K, ∀ v ∈ K, v ≠ s → ¬ A.rel s v) ∧
    (∃ r ∈ K, ∀ u ∈ K, u ≠ r → ¬ A.rel u r) := by
  refine ⟨acyclic_has_sink A K hK hacyc, ?_⟩
  simpa only [ReflRel.op] using acyclic_has_sink A.op K hK (isAcyclicSet_op hacyc)

/-- **High-Girth Local-Sink and Local-Source Obstruction (`girth_lt_has_sink_and_source`):**
every nonempty subset `K` with `K.card < g` in a digraph of directed girth at least `g` has both
a local sink and a local source. -/
theorem girth_lt_has_sink_and_source {V : Type*} (A : ReflRel V) {g : ℕ}
    (hg : HasDirectedGirthAtLeast A g) (K : Finset V) (hK : K.Nonempty) (hcard : K.card < g) :
    (∃ s ∈ K, ∀ v ∈ K, v ≠ s → ¬ A.rel s v) ∧
    (∃ r ∈ K, ∀ u ∈ K, u ≠ r → ¬ A.rel u r) :=
  acyclic_has_sink_and_source A K hK (girth_lt_acyclic A hg K hcard)

/-- **Girth-5 Square Antisymmetry (`girth_ge_five_square_antisymm`):** if `A` has directed girth
at least `5`, then its relational square `A^2` is antisymmetric. -/
theorem girth_ge_five_square_antisymm {V : Type*} (A : ReflRel V)
    (hg : HasDirectedGirthAtLeast A 5) {u v : V}
    (huv : ∃ x : V, A.rel u x ∧ A.rel x v)
    (hvu : ∃ y : V, A.rel v y ∧ A.rel y u) : u = v := by
  by_contra hne
  rcases huv with ⟨x, hux, hxv⟩
  rcases hvu with ⟨y, hvy, hyu⟩
  have h2 : ∀ a b : V, a ≠ b → A.rel a b → A.rel b a → False := by
    intro a b hab h1 h2
    refine hg 2 inferInstance (by decide) ⟨![a, b], fun t => ?_⟩
    fin_cases t
    · exact ⟨hab, h1⟩
    · exact ⟨hab.symm, h2⟩
  have h3 : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
      A.rel a b → A.rel b c → A.rel c a → False := by
    intro a b c hab hbc hca h1 h2 h3
    refine hg 3 inferInstance (by decide) ⟨![a, b, c], fun t => ?_⟩
    fin_cases t
    · exact ⟨hab, h1⟩
    · exact ⟨hbc, h2⟩
    · exact ⟨hca, h3⟩
  have h4 : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
      A.rel a b → A.rel b c → A.rel c d → A.rel d a → False := by
    intro a b c d hab hbc hcd hda h1 h2 h3 h4
    refine hg 4 inferInstance (by decide) ⟨![a, b, c, d], fun t => ?_⟩
    fin_cases t
    · exact ⟨hab, h1⟩
    · exact ⟨hbc, h2⟩
    · exact ⟨hcd, h3⟩
    · exact ⟨hda, h4⟩
  by_cases hxu : x = u
  · subst x
    by_cases hyv : y = v
    · subst y; exact h2 u v hne hxv hyu
    · by_cases hyu' : y = u
      · subst y; exact h2 u v hne hxv hvy
      · exact h3 u v y hne (Ne.symm hyv) hyu' hxv hvy hyu
  · by_cases hxv' : x = v
    · subst x
      by_cases hyv : y = v
      · subst y; exact h2 u v hne hux hyu
      · by_cases hyu' : y = u
        · subst y; exact h2 u v hne hux hvy
        · exact h3 u v y hne (Ne.symm hyv) hyu' hux hvy hyu
    · by_cases hyv : y = v
      · subst y; exact h3 u x v (Ne.symm hxu) hxv' (Ne.symm hne) hux hxv hyu
      · by_cases hyu' : y = u
        · subst y; exact h3 u x v (Ne.symm hxu) hxv' (Ne.symm hne) hux hxv hvy
        · exact h4 u x v y (Ne.symm hxu) hxv' (Ne.symm hyv) hyu' hux hxv hvy hyu

end Section1Girth

/-! ## Section 2: Shell-Disjoint Unconditional `(M_single)` Theorem -/

section Section2ShellDisjoint

/-- A reflexive `C_3`-free binary relation on a vertex type `V`. -/
structure ReflexiveC3Free (V : Type*) extends ReflRel V where
  /-- `C_3`-freeness: every closed directed `3`-walk collapses to a single vertex. -/
  c3Free : ∀ u v w : V, rel u v → rel v w → rel w u → u = v ∧ v = w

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
/-- Two-sided covering `S`-edge set `Γ_{i, k}` for `k ∈ T_i`. -/
noncomputable def Gamma (A : ReflexiveC3Free V) (i k : V) : Finset (V × V) :=
  ((S A i).filter (fun j => A.rel j k)).image (fun j => (i, j)) ∪
    ((N A i).filter (fun j => k ∈ S A j)).image (fun j => (j, k))

/-- Concave piecewise-linear fractional row payoff of Eq. (12). -/
noncomputable def payoff (A : ReflexiveC3Free V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)

/-- Statement `(M)`: for every fractional `z ∈ [0, 1]^{V×V}`, some vertex has nonpositive
Eq. (12) payoff. -/
def StatementM (A : ReflexiveC3Free V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, payoff A w z i ≤ 0

private lemma mem_N {A : ReflexiveC3Free V} {i j : V} :
    j ∈ N A i ↔ j ≠ i ∧ A.rel i j := by
  simp [N]

private lemma mem_gamma_of_mem_S_rel {A : ReflexiveC3Free V} {i j k : V}
    (hj : j ∈ S A i) (hjk : A.rel j k) : (i, j) ∈ Gamma A i k := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩, rfl⟩)

private lemma mem_gamma_of_mem_N_mem_S {A : ReflexiveC3Free V} {u v j : V}
    (hv : v ∈ N A u) (hj : j ∈ S A v) : (v, j) ∈ Gamma A u j := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hj⟩, rfl⟩)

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

private lemma nonneg_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} (hz : ∀ e, 0 ≤ z e) :
    0 ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  by_cases hne : s.Nonempty
  · simp only [hne, ↓reduceDIte]
    obtain ⟨e, he⟩ := hne
    exact le_trans (hz e) (Finset.le_sup' z he)
  · simp only [hne, ↓reduceDIte, le_rfl]

private lemma le_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} {e : α} (he : e ∈ s) :
    z e ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  have hne : s.Nonempty := ⟨e, he⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' z he

/-- **Shell-Disjoint Unconditional `(M_single)` Theorem (`shellDisjoint_minOutDeg_payoff_nonpos`):**
for any finite nonempty sinkless shell-disjoint reflexive `C_3`-free digraph `A` and any
nonnegative vertex weight `w`, there exists a single minimum-out-degree vertex `i*` satisfying
`payoff A w z i* ≤ 0` for EVERY `z ∈ [0, 1]^{V×V}`. -/
theorem shellDisjoint_minOutDeg_payoff_nonpos [Nonempty V] (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hsinkless : ∀ v : V, (N A v).Nonempty)
    (hNS : ∀ i a : V, a ∈ N A i → N A a ⊆ S A i)
    (hST : ∀ i j : V, j ∈ S A i → N A j ⊆ T A i) :
    ∃ iStar : V, ∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → payoff A w z iStar ≤ 0 := by
  obtain ⟨iStar, _, hiStar_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ∑ j ∈ N A i, w j) Finset.univ_nonempty
  refine ⟨iStar, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hsinkless iStar
  obtain ⟨b, hb⟩ := hsinkless a
  have hS_ne : (S A iStar).Nonempty := ⟨b, hNS iStar a ha hb⟩
  obtain ⟨jStar, hjStar, hjStar_max⟩ :=
    Finset.exists_max_image (S A iStar) (fun j => z (iStar, j)) hS_ne
  let m : ℝ := z (iStar, jStar)
  have hm0 : 0 ≤ m := (hz (iStar, jStar)).1
  have hm1 : m ≤ 1 := (hz (iStar, jStar)).2
  have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm1
  have hS_bound :
      (1 - m) * ∑ j ∈ N A iStar, w j ≤ ∑ j ∈ S A iStar, w j * (1 - z (iStar, j)) := by
    calc
      (1 - m) * ∑ j ∈ N A iStar, w j
          ≤ (1 - m) * ∑ j ∈ N A a, w j :=
            mul_le_mul_of_nonneg_left (hiStar_min a (Finset.mem_univ a)) h1m
      _ ≤ (1 - m) * ∑ j ∈ S A iStar, w j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (hNS iStar a ha) fun j _ _ => hw j) h1m
      _ = ∑ j ∈ S A iStar, w j * (1 - m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ S A iStar, w j * (1 - z (iStar, j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hjStar_max j hj) 1) (hw j)
  have hT_bound :
      m * ∑ j ∈ N A iStar, w j ≤
        ∑ k ∈ T A iStar,
          w k * (if h : (Gamma A iStar k).Nonempty then (Gamma A iStar k).sup' h z else 0) := by
    calc
      m * ∑ j ∈ N A iStar, w j
          ≤ m * ∑ k ∈ N A jStar, w k :=
            mul_le_mul_of_nonneg_left (hiStar_min jStar (Finset.mem_univ jStar)) hm0
      _ = ∑ k ∈ N A jStar, w k * m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ N A jStar,
            w k * (if h : (Gamma A iStar k).Nonempty then (Gamma A iStar k).sup' h z else 0) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hmem : (iStar, jStar) ∈ Gamma A iStar k :=
              mem_gamma_of_mem_S_rel hjStar (mem_N.mp hk).2
            exact mul_le_mul_of_nonneg_left (le_dite_sup' hmem) (hw k)
      _ ≤ ∑ k ∈ T A iStar,
            w k * (if h : (Gamma A iStar k).Nonempty then (Gamma A iStar k).sup' h z else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (hST iStar jStar hjStar) fun k _ _ => ?_
            exact mul_nonneg (hw k) (nonneg_dite_sup' fun e => (hz e).1)
  rw [payoff_eq_sub_sub]
  linarith

/-- Statement `(M)` immediately implies real-weighted `SNC_3` by evaluating at `z ≡ 1/2`. -/
theorem statementM_implies_weighted_SNC3 (A : ReflexiveC3Free V) (w : V → ℝ)
    (hM : StatementM A w) :
    ∃ i : V, 2 * (∑ j ∈ N A i, w j) ≤ (∑ j ∈ S A i, w j) + ∑ k ∈ T A i, w k := by
  classical
  have hz : ∀ _e : V × V, (0 : ℝ) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := fun _ => by norm_num
  obtain ⟨i, hi⟩ := hM (fun _ => (1 / 2 : ℝ)) hz
  refine ⟨i, ?_⟩
  have hS : ∑ j ∈ S A i, w j * (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) * ∑ j ∈ S A i, w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hT :
      ∑ k ∈ T A i,
        w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (1 / 2 : ℝ)) else 0) =
        (1 / 2 : ℝ) * ∑ k ∈ T A i, w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkT := (Finset.mem_filter.mp hk).2
    obtain ⟨j, hjS, hjk⟩ := hkT.2.2.2
    have hne : (Gamma A i k).Nonempty := ⟨(i, j), mem_gamma_of_mem_S_rel hjS hjk⟩
    simp only [hne, ↓reduceDIte]
    have hsup : (Gamma A i k).sup' hne (fun _ => (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ fun _ _ => le_rfl
      · exact Finset.le_sup' (fun _ => (1 / 2 : ℝ)) (mem_gamma_of_mem_S_rel hjS hjk)
    rw [hsup]
    ring
  rw [payoff_eq_sub_sub, hS, hT] at hi
  linarith

/-- **Shell-Disjoint Statement `(M)` and Weighted `SNC_3` (`shellDisjoint_statementM_and_SNC3`):**
every finite nonempty sinkless shell-disjoint reflexive `C_3`-free digraph satisfies both
`StatementM A w` and real-weighted `SNC_3` for every nonnegative weight `w`. -/
theorem shellDisjoint_statementM_and_SNC3 [Nonempty V] (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hsinkless : ∀ v : V, (N A v).Nonempty)
    (hNS : ∀ i a : V, a ∈ N A i → N A a ⊆ S A i)
    (hST : ∀ i j : V, j ∈ S A i → N A j ⊆ T A i) :
    StatementM A w ∧
      ∃ i : V, 2 * (∑ j ∈ N A i, w j) ≤ (∑ j ∈ S A i, w j) + ∑ k ∈ T A i, w k := by
  obtain ⟨iStar, hiStar⟩ :=
    shellDisjoint_minOutDeg_payoff_nonpos A w hw hsinkless hNS hST
  have hM : StatementM A w := fun z hz => ⟨iStar, hiStar z hz⟩
  exact ⟨hM, statementM_implies_weighted_SNC3 A w hM⟩

end Section2ShellDisjoint

/-! ## Section 3: Exact Potential Obstruction, Minimal Refutations, and `UnivCFZ` Circulation -/

section Section3EulerCirculation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonzero nonnegative Eulerian circulation `f` supported on strict arcs of `A`. -/
def IsCirculation (A : ReflRel V) (f : V → V → ℝ) : Prop :=
  (∀ u v : V, 0 ≤ f u v) ∧
  (∀ u v : V, f u v ≠ 0 → u ≠ v ∧ A.rel u v) ∧
  (∀ u : V, ∑ v : V, f u v = ∑ v : V, f v u) ∧
  0 < ∑ u : V, ∑ v : V, f u v

/-- Out-flow marginal `λ_f(u) = ∑ v, f u v` of a circulation `f`. -/
def circMarg (f : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, f u v

/-- Eulerian arc cost `c_w(u, v) = w(N_u) - w(S_v ∩ T_u)` on a strict arc `u → v`. -/
noncomputable def eulerArcCost (A : ReflexiveC3Free V) (w : V → ℝ) (u v : V) : ℝ :=
  (∑ j ∈ N A u, w j) - ∑ j ∈ S A v ∩ T A u, w j

/-- **Exact Eulerian Circulation Payoff Bound (`eulerian_circulation_payoff_bound`):**
for any reflexive `C_3`-free `A`, nonnegative weight `w`, Eulerian circulation `f`, and
fractional `z ∈ [0, 1]^{V×V}`,
`∑ u, circMarg f u * payoff A w z u ≤ ∑ u, ∑ v, f u v * eulerArcCost A w u v`. -/
theorem eulerian_circulation_payoff_bound (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (f : V → V → ℝ) (hf : IsCirculation A.toReflRel f)
    (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    ∑ u : V, circMarg f u * payoff A w z u ≤
      ∑ u : V, ∑ v : V, f u v * eulerArcCost A w u v := by
  rcases hf with ⟨hf_nonneg, hf_supp, hf_cons, _⟩
  let M : V → V → ℝ := fun u k =>
    if h : (Gamma A u k).Nonempty then (Gamma A u k).sup' h z else 0
  have hLHS :
      ∑ u : V, circMarg f u * payoff A w z u =
        ∑ u : V, ∑ v : V, f u v *
          ((∑ j ∈ N A u, w j) - (∑ j ∈ S A v, w j * (1 - z (v, j))) -
            ∑ k ∈ T A u, w k * M u k) := by
    have hsplit :
        ∑ u : V, circMarg f u * payoff A w z u =
          (∑ u : V, circMarg f u * ∑ j ∈ N A u, w j) -
          (∑ u : V, circMarg f u * ∑ j ∈ S A u, w j * (1 - z (u, j))) -
          (∑ u : V, circMarg f u * ∑ k ∈ T A u, w k * M u k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [payoff_eq_sub_sub]
      dsimp only [M]
      ring
    have h1 :
        (∑ u : V, circMarg f u * ∑ j ∈ N A u, w j) =
          ∑ u : V, ∑ v : V, f u v * ∑ j ∈ N A u, w j := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    have h2 :
        (∑ v : V, circMarg f v * ∑ j ∈ S A v, w j * (1 - z (v, j))) =
          ∑ u : V, ∑ v : V, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
      calc
        ∑ v : V, circMarg f v * ∑ j ∈ S A v, w j * (1 - z (v, j))
            = ∑ v : V, (∑ u : V, f u v) * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [circMarg, hf_cons v]
        _ = ∑ v : V, ∑ u : V, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
        _ = ∑ u : V, ∑ v : V, f u v * ∑ j ∈ S A v, w j * (1 - z (v, j)) := Finset.sum_comm
    have h3 :
        (∑ u : V, circMarg f u * ∑ k ∈ T A u, w k * M u k) =
          ∑ u : V, ∑ v : V, f u v * ∑ k ∈ T A u, w k * M u k := by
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
    have hT_sub :
        ∑ j ∈ S A v ∩ T A u, w j * z (v, j) ≤ ∑ k ∈ T A u, w k * M u k := by
      calc
        ∑ j ∈ S A v ∩ T A u, w j * z (v, j)
            ≤ ∑ j ∈ S A v ∩ T A u, w j * M u j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjS : j ∈ S A v := (Finset.mem_inter.mp hj).1
              exact mul_le_mul_of_nonneg_left
                (le_dite_sup' (mem_gamma_of_mem_N_mem_S hvN hjS)) (hw j)
        _ ≤ ∑ k ∈ T A u, w k * M u k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => ?_
              exact mul_nonneg (hw k) (nonneg_dite_sup' fun e => (hz e).1)
    have hsum_eq :
        (∑ j ∈ S A v ∩ T A u, w j * (1 - z (v, j))) + (∑ j ∈ S A v ∩ T A u, w j * z (v, j)) =
          ∑ j ∈ S A v ∩ T A u, w j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    unfold eulerArcCost
    linarith

/-- Helper: any nonempty closed strict walk `c : Fin m → V` induces a valid circulation `f`
counting how many steps traverse each directed arc `(u, v)`. -/
private noncomputable def walkCirc {m : ℕ} [NeZero m] (c : Fin m → V) (u v : V) : ℝ :=
  ((Finset.univ.filter fun t : Fin m => c t = u ∧ c (t + 1) = v).card : ℝ)

private lemma walkCirc_isCirculation {A : ReflRel V} {m : ℕ} [NeZero m]
    (c : Fin m → V) (hc : ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))) :
    IsCirculation A (walkCirc c) := by
  refine ⟨fun u v => Nat.cast_nonneg _, fun u v huv => ?_, fun u => ?_, ?_⟩
  · unfold walkCirc at huv
    have hne : (Finset.univ.filter fun t : Fin m => c t = u ∧ c (t + 1) = v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply huv
      simp [hemp]
    obtain ⟨t, ht⟩ := hne
    rcases (Finset.mem_filter.mp ht).2 with ⟨rfl, rfl⟩
    exact hc t
  · have hsum_out :
        ∑ v : V, walkCirc c u v =
          ((Finset.univ.filter fun t : Fin m => c t = u).card : ℝ) := by
      unfold walkCirc
      rw [← Nat.cast_sum]
      congr 1
      have hcard :
          ∑ v : V, (Finset.univ.filter fun t : Fin m => c t = u ∧ c (t + 1) = v).card =
            ∑ t : Fin m, if c t = u then 1 else 0 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases htu : c t = u
        · simp [htu]
        · simp [htu]
      rw [hcard, Finset.card_filter]
    have hsum_in :
        ∑ v : V, walkCirc c v u =
          ((Finset.univ.filter fun t : Fin m => c (t + 1) = u).card : ℝ) := by
      unfold walkCirc
      rw [← Nat.cast_sum]
      congr 1
      have hcard :
          ∑ v : V, (Finset.univ.filter fun t : Fin m => c t = v ∧ c (t + 1) = u).card =
            ∑ t : Fin m, if c (t + 1) = u then 1 else 0 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases htu : c (t + 1) = u
        · simp [htu]
        · simp [htu]
      rw [hcard, Finset.card_filter]
    rw [hsum_out, hsum_in]
    congr 1
    refine Finset.card_bij (fun t _ => t - 1) (fun t ht => ?_) (fun t₁ _ t₂ _ h => ?_)
      (fun t ht => ?_)
    · rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, by simpa [sub_add_cancel] using ht.2⟩
    · exact sub_left_inj.mp h
    · refine ⟨t + 1, ?_, by abel⟩
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, ht.2⟩
  · have htot : ∑ u : V, ∑ v : V, walkCirc c u v = (m : ℝ) := by
      unfold walkCirc
      simp_rw [← Nat.cast_sum]
      norm_cast
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc
        ∑ x : V, ∑ y : V, ∑ t : Fin m, (if c t = y ∧ c (t + 1) = x then 1 else 0)
            = ∑ x : V, ∑ t : Fin m, ∑ y : V, (if c t = y ∧ c (t + 1) = x then 1 else 0) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ t : Fin m, ∑ x : V, ∑ y : V, (if c t = y ∧ c (t + 1) = x then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ t : Fin m, 1 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              have hinner :
                  ∀ x : V, (∑ y : V, if c t = y ∧ c (t + 1) = x then 1 else 0) =
                    if c (t + 1) = x then 1 else 0 := by
                intro x
                by_cases hx : c (t + 1) = x
                · simp [hx]
                · simp [hx]
              simp_rw [hinner]
              simp
        _ = m := by simp
    rw [htot]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

private lemma walkCirc_sum_eq {m : ℕ} [NeZero m] (c : Fin m → V) (g : V → V → ℝ) :
    ∑ u : V, ∑ v : V, walkCirc c u v * g u v = ∑ t : Fin m, g (c t) (c (t + 1)) := by
  unfold walkCirc
  have h1 :
      ∀ u v : V,
        ((Finset.univ.filter fun t : Fin m => c t = u ∧ c (t + 1) = v).card : ℝ) * g u v =
          ∑ t : Fin m, if c t = u ∧ c (t + 1) = v then g u v else 0 := by
    intro u v
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : c t = u ∧ c (t + 1) = v <;> simp [h]
  simp_rw [h1]
  calc
    ∑ u : V, ∑ v : V, ∑ t : Fin m, (if c t = u ∧ c (t + 1) = v then g u v else 0)
        = ∑ u : V, ∑ t : Fin m, ∑ v : V, (if c t = u ∧ c (t + 1) = v then g u v else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ t : Fin m, ∑ u : V, ∑ v : V, (if c t = u ∧ c (t + 1) = v then g u v else 0) :=
          Finset.sum_comm
    _ = ∑ t : Fin m, g (c t) (c (t + 1)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hinner :
              ∀ u : V, (∑ v : V, if c t = u ∧ c (t + 1) = v then g u v else 0) =
                if c t = u then g u (c (t + 1)) else 0 := by
            intro u
            by_cases hu : c t = u
            · simp [hu]
            · simp [hu]
          simp_rw [hinner]
          simp

omit [DecidableEq V] in
private lemma exists_nonpos_of_circMarg_sum_nonpos {A : ReflRel V} {f : V → V → ℝ}
    (hf : IsCirculation A f) {r : V → ℝ} (hsum : ∑ u : V, circMarg f u * r u ≤ 0) :
    ∃ i : V, r i ≤ 0 := by
  by_contra hall
  push Not at hall
  rcases hf with ⟨hf_nonneg, _, _, hf_pos⟩
  have hmarg_nonneg : ∀ u : V, 0 ≤ circMarg f u := fun u =>
    Finset.sum_nonneg fun v _ => hf_nonneg u v
  have hmarg_pos : ∃ u : V, 0 < circMarg f u := by
    by_contra hno
    push Not at hno
    have hzero : ∑ u : V, ∑ v : V, f u v = 0 :=
      Finset.sum_eq_zero fun u _ => le_antisymm (hno u) (hmarg_nonneg u)
    linarith
  obtain ⟨u₀, hu₀⟩ := hmarg_pos
  have hpos : 0 < ∑ u : V, circMarg f u * r u :=
    Finset.sum_pos' (fun u _ => mul_nonneg (hmarg_nonneg u) (le_of_lt (hall u)))
      ⟨u₀, Finset.mem_univ u₀, mul_pos hu₀ (hall u₀)⟩
  linarith

/-- **Directed-Cycle Sufficiency for Statement `(M)` (`directed_cycle_certifies_statementM`):**
any nonempty closed strict walk whose Eulerian arc costs sum to `≤ 0` certifies `StatementM A w`. -/
theorem directed_cycle_certifies_statementM (A : ReflexiveC3Free V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {m : ℕ} [NeZero m] (c : Fin m → V)
    (hc : ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1)))
    (hsum : ∑ t : Fin m, eulerArcCost A w (c t) (c (t + 1)) ≤ 0) :
    StatementM A w := by
  intro z hz
  have hf := walkCirc_isCirculation c hc
  have hbound := eulerian_circulation_payoff_bound A w hw (walkCirc c) hf z hz
  rw [walkCirc_sum_eq] at hbound
  exact exists_nonpos_of_circMarg_sum_nonpos hf (le_trans hbound hsum)

omit [DecidableEq V] in
private lemma circulation_potential_pos {A : ReflRel V} {c : V → V → ℝ} {φ : V → ℝ}
    (hpot : ∀ u v : V, u ≠ v → A.rel u v → 0 < c u v + φ v - φ u)
    {f : V → V → ℝ} (hf : IsCirculation A f) :
    0 < ∑ u : V, ∑ v : V, f u v * c u v := by
  rcases hf with ⟨hf_nonneg, hf_supp, hf_cons, hf_pos⟩
  have htel : ∑ u : V, ∑ v : V, f u v * (φ v - φ u) = 0 := by
    have hsplit :
        ∑ u : V, ∑ v : V, f u v * (φ v - φ u) =
          (∑ u : V, ∑ v : V, f u v * φ v) - ∑ u : V, ∑ v : V, f u v * φ u := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hfirst :
        ∑ u : V, ∑ v : V, f u v * φ v = ∑ v : V, (∑ u : V, f v u) * φ v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul, hf_cons v]
    have hsecond :
        ∑ u : V, ∑ v : V, f u v * φ u = ∑ u : V, (∑ v : V, f u v) * φ u := by
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]
    rw [hsplit, hfirst, hsecond, sub_self]
  have hrewrite :
      ∑ u : V, ∑ v : V, f u v * (c u v + φ v - φ u) =
        ∑ u : V, ∑ v : V, f u v * c u v := by
    have hadd :
        ∑ u : V, ∑ v : V, f u v * (c u v + φ v - φ u) =
          (∑ u : V, ∑ v : V, f u v * c u v) + ∑ u : V, ∑ v : V, f u v * (φ v - φ u) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hadd, htel, add_zero]
  have hex : ∃ u₀ v₀ : V, 0 < f u₀ v₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ u : V, ∑ v : V, f u v = 0 :=
      Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun v _ => le_antisymm (hno u v) (hf_nonneg u v)
    linarith
  obtain ⟨u₀, v₀, huv₀⟩ := hex
  have hterm_nonneg : ∀ u v : V, 0 ≤ f u v * (c u v + φ v - φ u) := by
    intro u v
    by_cases h0 : f u v = 0
    · simp [h0]
    · have hstep := hf_supp u v h0
      exact mul_nonneg (hf_nonneg u v) (le_of_lt (hpot u v hstep.1 hstep.2))
  have hstep₀ := hf_supp u₀ v₀ (ne_of_gt huv₀)
  have hterm_pos : 0 < f u₀ v₀ * (c u₀ v₀ + φ v₀ - φ u₀) :=
    mul_pos huv₀ (hpot u₀ v₀ hstep₀.1 hstep₀.2)
  rw [← hrewrite]
  refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ => hterm_nonneg u v) ?_
  refine ⟨u₀, Finset.mem_univ u₀, ?_⟩
  exact Finset.sum_pos' (fun v _ => hterm_nonneg u₀ v) ⟨v₀, Finset.mem_univ v₀, hterm_pos⟩

/-- **Exact Potential Obstruction for `(M_Euler_bound)` (`potential_refutes_euler_bound`):**
if there exists a vertex potential `φ` making `eulerArcCost A w u v + φ v - φ u > 0` on every
strict arc `u → v`, then EVERY Eulerian circulation has strictly positive Eulerian arc-cost sum. -/
theorem potential_refutes_euler_bound (A : ReflexiveC3Free V) (w : V → ℝ)
    (hpot : ∃ φ : V → ℝ, ∀ u v : V, u ≠ v → A.rel u v →
      0 < eulerArcCost A w u v + φ v - φ u) :
    ∀ f : V → V → ℝ, IsCirculation A.toReflRel f →
      0 < ∑ u : V, ∑ v : V, f u v * eulerArcCost A w u v := by
  obtain ⟨φ, hφ⟩ := hpot
  exact fun f hf => circulation_potential_pos hφ hf

/-- **Exact Potential Obstruction for `(M_Euler_support)` (`potential_refutes_euler_support`):**
if there exist `z ∈ [0, 1]^{V×V}` and a potential `φ` making `payoff A w z u + φ v - φ u > 0` on
every strict arc `u → v`, then EVERY Eulerian circulation marginal fails at `z`. -/
theorem potential_refutes_euler_support (A : ReflexiveC3Free V) (w : V → ℝ)
    (z : V × V → ℝ)
    (hpot : ∃ φ : V → ℝ, ∀ u v : V, u ≠ v → A.rel u v →
      0 < payoff A w z u + φ v - φ u) :
    ∀ f : V → V → ℝ, IsCirculation A.toReflRel f →
      0 < ∑ u : V, circMarg f u * payoff A w z u := by
  obtain ⟨φ, hφ⟩ := hpot
  intro f hf
  have hpos := circulation_potential_pos (c := fun u _ => payoff A w z u) hφ hf
  have heq :
      ∑ u : V, circMarg f u * payoff A w z u =
        ∑ u : V, ∑ v : V, f u v * payoff A w z u := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
  rwa [heq]

/-! ### Minimal Certified Refutation `G6_bip` (`n = 6`, `w = ![1, 1, 1, 2, 2, 2]`) -/

/-- Decidable strict adjacency of the 6-vertex bipartite host `G6_bip`. -/
def g6BipAdj : Fin 6 → Fin 6 → Bool
  | 0, 3 | 0, 4 | 5, 0 | 1, 4 | 1, 5 | 3, 1 | 2, 5 | 2, 3 | 4, 2 => true
  | _, _ => false

/-- The 6-vertex bipartite reflexive `C_3`-free host `G6_bip`. -/
def g6Bip : ReflexiveC3Free (Fin 6) where
  rel u v := u = v ∨ g6BipAdj u v = true
  refl u := Or.inl rfl
  c3Free := by decide

/-- Minimal-sum integer weights `w = ![1, 1, 1, 2, 2, 2]` on `G6_bip`. -/
def g6BipW : Fin 6 → ℝ := ![1, 1, 1, 2, 2, 2]

private def g6BipWInt : Fin 6 → ℤ := ![1, 1, 1, 2, 2, 2]
private def g6BipPhi2Int : Fin 6 → ℤ := ![0, 0, 0, -3, -3, -3]

private def g6N (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun j => j ≠ i ∧ g6BipAdj i j = true

private def g6S (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun j =>
    j ≠ i ∧ g6BipAdj i j = false ∧ ∃ u ∈ g6N i, g6BipAdj u j = true

private def g6T (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ g6N i ∧ k ∉ g6S i ∧ ∃ j ∈ g6S i, g6BipAdj j k = true

private lemma g6_N_eq (i : Fin 6) : N g6Bip i = g6N i := by
  classical
  ext j
  unfold N g6N
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (j ≠ i ∧ (i = j ∨ g6BipAdj i j = true)) ↔ (j ≠ i ∧ g6BipAdj i j = true)
  constructor
  · rintro ⟨hne, rfl | h⟩
    · exact (hne rfl).elim
    · exact ⟨hne, h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inr h⟩

private lemma g6_S_eq (i : Fin 6) : S g6Bip i = g6S i := by
  classical
  ext j
  unfold S g6S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g6_N_eq]
  change (j ≠ i ∧ ¬ (i = j ∨ g6BipAdj i j = true) ∧
      ∃ u ∈ g6N i, u = j ∨ g6BipAdj u j = true) ↔
    (j ≠ i ∧ g6BipAdj i j = false ∧ ∃ u ∈ g6N i, g6BipAdj u j = true)
  constructor
  · rintro ⟨hne, hnot, u, hu, rfl | huj⟩
    · exact (hnot (Or.inr (Finset.mem_filter.mp hu).2.2)).elim
    · refine ⟨hne, ?_, u, hu, huj⟩
      cases h : g6BipAdj i j
      · rfl
      · exact (hnot (Or.inr h)).elim
  · rintro ⟨hne, hf, u, hu, huj⟩
    refine ⟨hne, ?_, u, hu, Or.inr huj⟩
    rintro (rfl | ht)
    · exact hne rfl
    · rw [ht] at hf; exact Bool.noConfusion hf

private lemma g6_T_eq (i : Fin 6) : T g6Bip i = g6T i := by
  classical
  ext k
  unfold T g6T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g6_N_eq, g6_S_eq]
  change (k ≠ i ∧ k ∉ g6N i ∧ k ∉ g6S i ∧ ∃ j ∈ g6S i, j = k ∨ g6BipAdj j k = true) ↔
    (k ≠ i ∧ k ∉ g6N i ∧ k ∉ g6S i ∧ ∃ j ∈ g6S i, g6BipAdj j k = true)
  constructor
  · rintro ⟨hne, hnN, hnS, j, hj, rfl | hjk⟩
    · exact (hnS hj).elim
    · exact ⟨hne, hnN, hnS, j, hj, hjk⟩
  · rintro ⟨hne, hnN, hnS, j, hj, hjk⟩
    exact ⟨hne, hnN, hnS, j, hj, Or.inr hjk⟩

private lemma g6_w_cast (x : Fin 6) : g6BipW x = (g6BipWInt x : ℝ) := by
  fin_cases x <;> norm_num [g6BipW, g6BipWInt]

private lemma g6_eb_int_check :
    ∀ u v : Fin 6, g6BipAdj u v = true →
      2 * ((∑ j ∈ g6N u, g6BipWInt j) - ∑ j ∈ g6S v ∩ g6T u, g6BipWInt j) +
        g6BipPhi2Int v - g6BipPhi2Int u = 1 := by
  decide

private lemma g6_es_int_check :
    ∀ u v : Fin 6, g6BipAdj u v = true →
      2 * ((∑ j ∈ g6N u, g6BipWInt j) - ∑ k ∈ g6T u, g6BipWInt k) +
        g6BipPhi2Int v - g6BipPhi2Int u = 1 := by
  decide

/-- **Minimal Simultaneous Refutation of `(M_Euler_bound)` and `(M_Euler_support)` (`G6_bip`):**
on `G6_bip` with `w = ![1, 1, 1, 2, 2, 2]`:
1. Every Eulerian circulation has strictly positive Eulerian arc-cost sum (refuting
   `(M_Euler_bound)`).
2. At `z ≡ 1`, every Eulerian circulation marginal has strictly positive weighted payoff
   (refuting `(M_Euler_support)`).
3. Yet singleton vertex `3` satisfies `payoff g6Bip g6BipW z 3 ≤ -1` for ALL `z ∈ [0, 1]^{V×V}`,
   certifying both `(M_single)` and `StatementM g6Bip g6BipW`. -/
theorem g6_bip_refutes_euler_bound_and_support :
    (∀ f : Fin 6 → Fin 6 → ℝ, IsCirculation g6Bip.toReflRel f →
      0 < ∑ u : Fin 6, ∑ v : Fin 6, f u v * eulerArcCost g6Bip g6BipW u v) ∧
    (∃ z : Fin 6 × Fin 6 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧
      ∀ f : Fin 6 → Fin 6 → ℝ, IsCirculation g6Bip.toReflRel f →
        0 < ∑ u : Fin 6, circMarg f u * payoff g6Bip g6BipW z u) ∧
    (∀ z : Fin 6 × Fin 6 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
      payoff g6Bip g6BipW z 3 ≤ -1) := by
  let φ : Fin 6 → ℝ := fun x => (g6BipPhi2Int x : ℝ) / 2
  have hEB :
      ∀ f : Fin 6 → Fin 6 → ℝ, IsCirculation g6Bip.toReflRel f →
        0 < ∑ u : Fin 6, ∑ v : Fin 6, f u v * eulerArcCost g6Bip g6BipW u v := by
    refine potential_refutes_euler_bound g6Bip g6BipW ⟨φ, fun u v hne hrel => ?_⟩
    have hadj : g6BipAdj u v = true := by
      rcases hrel with rfl | h
      · exact (hne rfl).elim
      · exact h
    have hint := g6_eb_int_check u v hadj
    have hreal :
        (2 : ℝ) * (((∑ j ∈ g6N u, g6BipWInt j) - ∑ j ∈ g6S v ∩ g6T u, g6BipWInt j : ℤ) : ℝ) +
          (g6BipPhi2Int v : ℝ) - (g6BipPhi2Int u : ℝ) = 1 := by
      exact_mod_cast hint
    have hcost :
        eulerArcCost g6Bip g6BipW u v =
          (((∑ j ∈ g6N u, g6BipWInt j) - ∑ j ∈ g6S v ∩ g6T u, g6BipWInt j : ℤ) : ℝ) := by
      simp only [eulerArcCost, g6_N_eq, g6_S_eq, g6_T_eq, g6_w_cast, Int.cast_sub, Int.cast_sum]
    rw [hcost]
    dsimp only [φ]
    linarith
  have hES :
      ∃ z : Fin 6 × Fin 6 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧
        ∀ f : Fin 6 → Fin 6 → ℝ, IsCirculation g6Bip.toReflRel f →
          0 < ∑ u : Fin 6, circMarg f u * payoff g6Bip g6BipW z u := by
    refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
    refine potential_refutes_euler_support g6Bip g6BipW (fun _ => 1) ⟨φ, fun u v hne hrel => ?_⟩
    have hadj : g6BipAdj u v = true := by
      rcases hrel with rfl | h
      · exact (hne rfl).elim
      · exact h
    have hpay :
        payoff g6Bip g6BipW (fun _ => 1) u =
          (((∑ j ∈ g6N u, g6BipWInt j) - ∑ k ∈ g6T u, g6BipWInt k : ℤ) : ℝ) := by
      classical
      rw [payoff_eq_sub_sub]
      have hS0 : ∑ j ∈ S g6Bip u, g6BipW j * (1 - (1 : ℝ)) = 0 := by simp
      have hT1 :
          ∑ k ∈ T g6Bip u,
            g6BipW k * (if h : (Gamma g6Bip u k).Nonempty then
              (Gamma g6Bip u k).sup' h (fun _ => (1 : ℝ)) else 0) =
            ∑ k ∈ T g6Bip u, g6BipW k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ∈ g6T u := by rwa [← g6_T_eq]
        obtain ⟨j, hjS', hjk'⟩ := (Finset.mem_filter.mp hk').2.2.2.2
        have hjS : j ∈ S g6Bip u := by rwa [g6_S_eq]
        have hjk : g6Bip.rel j k := Or.inr hjk'
        have hneG : (Gamma g6Bip u k).Nonempty := ⟨(u, j), mem_gamma_of_mem_S_rel hjS hjk⟩
        simp only [hneG, ↓reduceDIte]
        have hsup : (Gamma g6Bip u k).sup' hneG (fun _ => (1 : ℝ)) = 1 :=
          le_antisymm (Finset.sup'_le hneG _ fun _ _ => le_rfl)
            (Finset.le_sup' (fun _ => (1 : ℝ)) (mem_gamma_of_mem_S_rel hjS hjk))
        rw [hsup, mul_one]
      rw [hS0, hT1, sub_zero, g6_N_eq, g6_T_eq]
      simp only [g6_w_cast, Int.cast_sub, Int.cast_sum]
    have hint := g6_es_int_check u v hadj
    have hreal :
        (2 : ℝ) * (((∑ j ∈ g6N u, g6BipWInt j) - ∑ k ∈ g6T u, g6BipWInt k : ℤ) : ℝ) +
          (g6BipPhi2Int v : ℝ) - (g6BipPhi2Int u : ℝ) = 1 := by
      exact_mod_cast hint
    rw [hpay]
    dsimp only [φ]
    linarith
  have hSingle :
      ∀ z : Fin 6 × Fin 6 → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
        payoff g6Bip g6BipW z 3 ≤ -1 := by
    intro z hz
    have hN3 : N g6Bip 3 = {1} := by rw [g6_N_eq]; decide
    have hS3 : S g6Bip 3 = {4, 5} := by rw [g6_S_eq]; decide
    have hT3 : T g6Bip 3 = {0, 2} := by rw [g6_T_eq]; decide
    have h4S : (4 : Fin 6) ∈ S g6Bip 3 := by rw [hS3]; decide
    have h5S : (5 : Fin 6) ∈ S g6Bip 3 := by rw [hS3]; decide
    have h42 : g6Bip.rel 4 2 := Or.inr rfl
    have h50 : g6Bip.rel 5 0 := Or.inr rfl
    have hM2 :
        z (3, 4) ≤ if h : (Gamma g6Bip 3 2).Nonempty then (Gamma g6Bip 3 2).sup' h z else 0 :=
      le_dite_sup' (mem_gamma_of_mem_S_rel h4S h42)
    have hM0 :
        z (3, 5) ≤ if h : (Gamma g6Bip 3 0).Nonempty then (Gamma g6Bip 3 0).sup' h z else 0 :=
      le_dite_sup' (mem_gamma_of_mem_S_rel h5S h50)
    have hw0 : g6BipW 0 = 1 := by norm_num [g6BipW]
    have hw1 : g6BipW 1 = 1 := by norm_num [g6BipW]
    have hw2 : g6BipW 2 = 1 := by norm_num [g6BipW]
    have hw4 : g6BipW 4 = 2 := by norm_num [g6BipW]
    have hw5 : g6BipW 5 = 2 := by norm_num [g6BipW]
    rw [payoff_eq_sub_sub, hN3, hS3, hT3]
    rw [Finset.sum_singleton, Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5),
      Finset.sum_pair (by decide : (0 : Fin 6) ≠ 2)]
    rw [hw0, hw1, hw2, hw4, hw5]
    have hz4 := (hz (3, 4)).2
    have hz5 := (hz (3, 5)).2
    linarith
  exact ⟨hEB, hES, hSingle⟩

/-! ### Minimal Unweighted `(M_Euler_bound)` Refutation `G7_unw_eb` (`n = 7`, `w ≡ 1`) -/

/-- Decidable strict adjacency of the minimal 7-vertex unweighted `(M_Euler_bound)` counterexample
`G7_unw_eb`. -/
def g7UnwEbAdj : Fin 7 → Fin 7 → Bool
  | 0, 1 | 0, 4 | 0, 5 | 0, 6
  | 1, 2 | 1, 6
  | 2, 3
  | 3, 0
  | 4, 2 | 4, 5
  | 5, 1 | 5, 2
  | 6, 4 => true
  | _, _ => false

/-- The 7-vertex reflexive `C_3`-free host `G7_unw_eb`. -/
def g7UnwEb : ReflexiveC3Free (Fin 7) where
  rel u v := u = v ∨ g7UnwEbAdj u v = true
  refl u := Or.inl rfl
  c3Free := by decide

private def g7Phi6Int : Fin 7 → ℤ := ![0, -17, -20, -1, -15, -17, -22]

private def g7N (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun j => j ≠ i ∧ g7UnwEbAdj i j = true

private def g7S (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun j =>
    j ≠ i ∧ g7UnwEbAdj i j = false ∧ ∃ u ∈ g7N i, g7UnwEbAdj u j = true

private def g7T (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ g7N i ∧ k ∉ g7S i ∧ ∃ j ∈ g7S i, g7UnwEbAdj j k = true

private lemma g7_N_eq (i : Fin 7) : N g7UnwEb i = g7N i := by
  classical
  ext j
  unfold N g7N
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (j ≠ i ∧ (i = j ∨ g7UnwEbAdj i j = true)) ↔ (j ≠ i ∧ g7UnwEbAdj i j = true)
  constructor
  · rintro ⟨hne, rfl | h⟩
    · exact (hne rfl).elim
    · exact ⟨hne, h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inr h⟩

private lemma g7_S_eq (i : Fin 7) : S g7UnwEb i = g7S i := by
  classical
  ext j
  unfold S g7S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g7_N_eq]
  change (j ≠ i ∧ ¬ (i = j ∨ g7UnwEbAdj i j = true) ∧
      ∃ u ∈ g7N i, u = j ∨ g7UnwEbAdj u j = true) ↔
    (j ≠ i ∧ g7UnwEbAdj i j = false ∧ ∃ u ∈ g7N i, g7UnwEbAdj u j = true)
  constructor
  · rintro ⟨hne, hnot, u, hu, rfl | huj⟩
    · exact (hnot (Or.inr (Finset.mem_filter.mp hu).2.2)).elim
    · refine ⟨hne, ?_, u, hu, huj⟩
      cases h : g7UnwEbAdj i j
      · rfl
      · exact (hnot (Or.inr h)).elim
  · rintro ⟨hne, hf, u, hu, huj⟩
    refine ⟨hne, ?_, u, hu, Or.inr huj⟩
    rintro (rfl | ht)
    · exact hne rfl
    · rw [ht] at hf; exact Bool.noConfusion hf

private lemma g7_T_eq (i : Fin 7) : T g7UnwEb i = g7T i := by
  classical
  ext k
  unfold T g7T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g7_N_eq, g7_S_eq]
  change (k ≠ i ∧ k ∉ g7N i ∧ k ∉ g7S i ∧ ∃ j ∈ g7S i, j = k ∨ g7UnwEbAdj j k = true) ↔
    (k ≠ i ∧ k ∉ g7N i ∧ k ∉ g7S i ∧ ∃ j ∈ g7S i, g7UnwEbAdj j k = true)
  constructor
  · rintro ⟨hne, hnN, hnS, j, hj, rfl | hjk⟩
    · exact (hnS hj).elim
    · exact ⟨hne, hnN, hnS, j, hj, hjk⟩
  · rintro ⟨hne, hnN, hnS, j, hj, hjk⟩
    exact ⟨hne, hnN, hnS, j, hj, Or.inr hjk⟩

private lemma g7_eb_int_check :
    ∀ u v : Fin 7, g7UnwEbAdj u v = true →
      1 ≤ 6 * (((g7N u).card : ℤ) - ((g7S v ∩ g7T u).card : ℤ)) +
        g7Phi6Int v - g7Phi6Int u := by
  decide

/-- **Minimal Unweighted `(M_Euler_bound)` Refutation
(`g7_unw_eb_refutes_euler_bound_unweighted`):**
on the 7-vertex reflexive `C_3`-free digraph `G7_unw_eb` with uniform weight `w ≡ 1`, EVERY
Eulerian circulation has strictly positive Eulerian arc-cost sum (certified by the exact
potential `φ = ![0, -17/6, -10/3, -1/6, -5/2, -17/6, -11/3]` with margin `≥ 1/6 > 0` on all 13
arcs). -/
theorem g7_unw_eb_refutes_euler_bound_unweighted :
    ∀ f : Fin 7 → Fin 7 → ℝ, IsCirculation g7UnwEb.toReflRel f →
      0 < ∑ u : Fin 7, ∑ v : Fin 7, f u v * eulerArcCost g7UnwEb (fun _ => 1) u v := by
  let φ : Fin 7 → ℝ := fun x => (g7Phi6Int x : ℝ) / 6
  refine potential_refutes_euler_bound g7UnwEb (fun _ => 1) ⟨φ, fun u v hne hrel => ?_⟩
  have hadj : g7UnwEbAdj u v = true := by
    rcases hrel with rfl | h
    · exact (hne rfl).elim
    · exact h
  have hint := g7_eb_int_check u v hadj
  have hreal :
      (1 : ℝ) ≤ (6 : ℝ) * ((((g7N u).card : ℤ) - ((g7S v ∩ g7T u).card : ℤ) : ℤ) : ℝ) +
        (g7Phi6Int v : ℝ) - (g7Phi6Int u : ℝ) := by
    exact_mod_cast hint
  have hcost :
      eulerArcCost g7UnwEb (fun _ => 1) u v =
        ((((g7N u).card : ℤ) - ((g7S v ∩ g7T u).card : ℤ) : ℤ) : ℝ) := by
    simp [eulerArcCost, g7_N_eq, g7_S_eq, g7_T_eq]
  rw [hcost]
  dsimp only [φ]
  linarith

/-! ### Unrestricted `UniversalCoupledCFZ` Eulerian Circulation Bound & Zero-Gap Cycle Criterion -/

open Classical in
/-- Compatible out-neighbors of `i`: `{j | j ≠ i ∧ ¬ A.rel j i}`. -/
noncomputable def compatEdges (A : ReflRel V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A.rel j i)

open Classical in
/-- Closed out-neighborhood of `u`: `{j | A.rel u j}`. -/
noncomputable def closedOut (A : ReflRel V) (u : V) : Finset V :=
  Finset.univ.filter (fun j => A.rel u j)

open Classical in
/-- Two-sided universal covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def univGamma (A : ReflRel V) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 ∧ ((A.rel i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A.rel e.2 k)))

open Classical in
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

/-- The Universal Coupled CFZ property for `(A, w)`: every fractional `z ∈ [0, 1]^{V×V}` admits
a vertex with nonpositive `univCFZRow`. -/
def UniversalCoupledCFZ (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, univCFZRow A w z i ≤ 0

/-- **Unrestricted `UnivCFZ` Eulerian Circulation Bound (`univCFZ_eulerian_circulation_bound`):**
for ANY finite reflexive relation `A` (with no `C_3`-freeness or antisymmetry required!), any
nonnegative weight `w`, any Eulerian circulation `f` on `A°`, and any `z ∈ [0, 1]^{V×V}`,
`∑ u, circMarg f u * univCFZRow A w z u ≤`
`∑ u, ∑ v, f u v * ∑ j ∈ compatEdges A v ∩ closedOut A u, w j`. -/
theorem univCFZ_eulerian_circulation_bound (A : ReflRel V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (f : V → V → ℝ) (hf : IsCirculation A f)
    (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) :
    ∑ u : V, circMarg f u * univCFZRow A w z u ≤
      ∑ u : V, ∑ v : V, f u v * ∑ j ∈ compatEdges A v ∩ closedOut A u, w j := by
  classical
  rcases hf with ⟨hf_nonneg, hf_supp, hf_cons, _⟩
  let M : V → V → ℝ := fun u k =>
    if h : (univGamma A u k).Nonempty then (univGamma A u k).sup' h z else 0
  let nonOut : V → Finset V := fun u => Finset.univ.filter (fun k => ¬ A.rel u k)
  have hLHS :
      ∑ u : V, circMarg f u * univCFZRow A w z u =
        ∑ u : V, ∑ v : V, f u v *
          ((∑ j ∈ compatEdges A v, w j * z (v, j)) - ∑ k ∈ nonOut u, w k * M u k) := by
    have hsplit :
        ∑ u : V, circMarg f u * univCFZRow A w z u =
          (∑ u : V, circMarg f u * ∑ j ∈ compatEdges A u, w j * z (u, j)) -
          (∑ u : V, circMarg f u * ∑ k ∈ nonOut u, w k * M u k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [univCFZRow, nonOut, M, mul_sub]
    have h1 :
        (∑ v : V, circMarg f v * ∑ j ∈ compatEdges A v, w j * z (v, j)) =
          ∑ u : V, ∑ v : V, f u v * ∑ j ∈ compatEdges A v, w j * z (v, j) := by
      calc
        ∑ v : V, circMarg f v * ∑ j ∈ compatEdges A v, w j * z (v, j)
            = ∑ v : V, (∑ u : V, f u v) * ∑ j ∈ compatEdges A v, w j * z (v, j) := by
                refine Finset.sum_congr rfl fun v _ => by rw [circMarg, hf_cons v]
        _ = ∑ v : V, ∑ u : V, f u v * ∑ j ∈ compatEdges A v, w j * z (v, j) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
        _ = ∑ u : V, ∑ v : V, f u v * ∑ j ∈ compatEdges A v, w j * z (v, j) := Finset.sum_comm
    have h2 :
        (∑ u : V, circMarg f u * ∑ k ∈ nonOut u, w k * M u k) =
          ∑ u : V, ∑ v : V, f u v * ∑ k ∈ nonOut u, w k * M u k := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    rw [hsplit, h1, h2]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hLHS]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases hf0 : f u v = 0
  · simp [hf0]
  · have hstep := hf_supp u v hf0
    refine mul_le_mul_of_nonneg_left ?_ (hf_nonneg u v)
    have hpart :
        ∑ j ∈ compatEdges A v, w j * z (v, j) =
          (∑ j ∈ compatEdges A v ∩ closedOut A u, w j * z (v, j)) +
            ∑ j ∈ compatEdges A v ∩ nonOut u, w j * z (v, j) := by
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_inter, closedOut, nonOut,
          Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj1).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).2).2
        exact h2 h1
    have hpart1 :
        ∑ j ∈ compatEdges A v ∩ closedOut A u, w j * z (v, j) ≤
          ∑ j ∈ compatEdges A v ∩ closedOut A u, w j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        w j * z (v, j) ≤ w j * 1 := mul_le_mul_of_nonneg_left (hz (v, j)).2 (hw j)
        _ = w j := mul_one _
    have hpart2 :
        ∑ j ∈ compatEdges A v ∩ nonOut u, w j * z (v, j) ≤
          ∑ k ∈ nonOut u, w k * M u k := by
      calc
        ∑ j ∈ compatEdges A v ∩ nonOut u, w j * z (v, j)
            ≤ ∑ j ∈ compatEdges A v ∩ nonOut u, w j * M u j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjc := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
              have hmem : (v, j) ∈ univGamma A u j := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  and_true, true_and]
                exact ⟨hjc.1.symm, hjc.2, Or.inl hstep.2⟩
              exact mul_le_mul_of_nonneg_left (le_dite_sup' hmem) (hw j)
        _ ≤ ∑ k ∈ nonOut u, w k * M u k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => ?_
              exact mul_nonneg (hw k) (nonneg_dite_sup' fun e => (hz e).1)
    linarith

/-- **Zero-Gap Cycle Criterion for `UniversalCoupledCFZ` (`univCFZ_zero_gap_cycle_certifies`):**
any nonempty closed strict walk in `A` whose every arc `(u, v)` satisfies the zero-gap condition
`compatEdges A v ∩ closedOut A u = ∅` certifies `UniversalCoupledCFZ A w` for ALL `w ≥ 0`. -/
theorem univCFZ_zero_gap_cycle_certifies (A : ReflRel V)
    {m : ℕ} [NeZero m] (c : Fin m → V)
    (hc : ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1)))
    (hgap : ∀ t : Fin m, compatEdges A (c (t + 1)) ∩ closedOut A (c t) = ∅)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    UniversalCoupledCFZ A w := by
  intro z hz
  have hf := walkCirc_isCirculation c hc
  have hbound := univCFZ_eulerian_circulation_bound A w hw (walkCirc c) hf z hz
  rw [walkCirc_sum_eq] at hbound
  have hzero :
      ∑ t : Fin m, ∑ j ∈ compatEdges A (c (t + 1)) ∩ closedOut A (c t), w j = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hgap t, Finset.sum_empty]
  rw [hzero] at hbound
  exact exists_nonpos_of_circMarg_sum_nonpos hf hbound

end Section3EulerCirculation

/-! ## Section 4: Universal All-`w` Single-Cycle Theorems (`G8_marc` and Circulants `C_n(1, s)`) -/

section Section4UniversalCycles

/-! ### `G8_marc` Universal 4-Cycle `0 → 2 → 1 → 6 → 0` -/

/-- Decidable strict adjacency of the 8-vertex host `G8_marc`. -/
def g8MarcAdj : Fin 8 → Fin 8 → Bool
  | 0, 2
  | 1, 3 | 1, 6
  | 2, 1 | 2, 4
  | 3, 0 | 3, 6
  | 4, 1 | 4, 3 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3
  | 6, 0 | 6, 7
  | 7, 0 | 7, 5 => true
  | _, _ => false

/-- The 8-vertex reflexive `C_3`-free host `G8_marc`. -/
def g8Marc : ReflexiveC3Free (Fin 8) where
  rel u v := u = v ∨ g8MarcAdj u v = true
  refl u := Or.inl rfl
  c3Free := by decide

private def g8N (i : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun j => j ≠ i ∧ g8MarcAdj i j = true

private def g8S (i : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun j =>
    j ≠ i ∧ g8MarcAdj i j = false ∧ ∃ u ∈ g8N i, g8MarcAdj u j = true

private def g8T (i : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ g8N i ∧ k ∉ g8S i ∧ ∃ j ∈ g8S i, g8MarcAdj j k = true

private lemma g8_N_eq (i : Fin 8) : N g8Marc i = g8N i := by
  classical
  ext j
  unfold N g8N
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (j ≠ i ∧ (i = j ∨ g8MarcAdj i j = true)) ↔ (j ≠ i ∧ g8MarcAdj i j = true)
  constructor
  · rintro ⟨hne, rfl | h⟩
    · exact (hne rfl).elim
    · exact ⟨hne, h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inr h⟩

private lemma g8_S_eq (i : Fin 8) : S g8Marc i = g8S i := by
  classical
  ext j
  unfold S g8S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g8_N_eq]
  change (j ≠ i ∧ ¬ (i = j ∨ g8MarcAdj i j = true) ∧
      ∃ u ∈ g8N i, u = j ∨ g8MarcAdj u j = true) ↔
    (j ≠ i ∧ g8MarcAdj i j = false ∧ ∃ u ∈ g8N i, g8MarcAdj u j = true)
  constructor
  · rintro ⟨hne, hnot, u, hu, rfl | huj⟩
    · exact (hnot (Or.inr (Finset.mem_filter.mp hu).2.2)).elim
    · refine ⟨hne, ?_, u, hu, huj⟩
      cases h : g8MarcAdj i j
      · rfl
      · exact (hnot (Or.inr h)).elim
  · rintro ⟨hne, hf, u, hu, huj⟩
    refine ⟨hne, ?_, u, hu, Or.inr huj⟩
    rintro (rfl | ht)
    · exact hne rfl
    · rw [ht] at hf; exact Bool.noConfusion hf

private lemma g8_T_eq (i : Fin 8) : T g8Marc i = g8T i := by
  classical
  ext k
  unfold T g8T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g8_N_eq, g8_S_eq]
  change (k ≠ i ∧ k ∉ g8N i ∧ k ∉ g8S i ∧ ∃ j ∈ g8S i, j = k ∨ g8MarcAdj j k = true) ↔
    (k ≠ i ∧ k ∉ g8N i ∧ k ∉ g8S i ∧ ∃ j ∈ g8S i, g8MarcAdj j k = true)
  constructor
  · rintro ⟨hne, hnN, hnS, j, hj, rfl | hjk⟩
    · exact (hnS hj).elim
    · exact ⟨hne, hnN, hnS, j, hj, hjk⟩
  · rintro ⟨hne, hnN, hnS, j, hj, hjk⟩
    exact ⟨hne, hnN, hnS, j, hj, Or.inr hjk⟩

/-- **Universal All-`w` 4-Cycle Theorem on `G8_marc` (`g8_marc_universal_4cycle_all_w`):**
along the directed 4-cycle `0 → 2 → 1 → 6 → 0` of `G8_marc`:
1. The exact Eulerian arc-cost sum equals `-w 5` identically for EVERY weight function
   `w : Fin 8 → ℝ`.
2. Hence `StatementM g8Marc w` holds for ALL nonnegative `w : Fin 8 → ℝ`.
3. Moreover, every arc of the 4-cycle is zero-gap (`compatEdges v ∩ closedOut u = ∅`),
   certifying `UniversalCoupledCFZ g8Marc.toReflRel w` for ALL nonnegative `w : Fin 8 → ℝ`. -/
theorem g8_marc_universal_4cycle_all_w (w : Fin 8 → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (eulerArcCost g8Marc w 0 2 + eulerArcCost g8Marc w 2 1 +
      eulerArcCost g8Marc w 1 6 + eulerArcCost g8Marc w 6 0 = -w 5) ∧
    StatementM g8Marc w ∧
    UniversalCoupledCFZ g8Marc.toReflRel w := by
  let cyc : Fin 4 → Fin 8 := ![0, 2, 1, 6]
  have hcyc : ∀ t : Fin 4, cyc t ≠ cyc (t + 1) ∧ g8Marc.rel (cyc t) (cyc (t + 1)) := by
    intro t
    fin_cases t <;> exact ⟨by decide, Or.inr rfl⟩
  have hN0 : N g8Marc 0 = {2} := by rw [g8_N_eq]; decide
  have hN2 : N g8Marc 2 = {1, 4} := by rw [g8_N_eq]; decide
  have hN1 : N g8Marc 1 = {3, 6} := by rw [g8_N_eq]; decide
  have hN6 : N g8Marc 6 = {0, 7} := by rw [g8_N_eq]; decide
  have hI02 : S g8Marc 2 ∩ T g8Marc 0 = {3, 6, 7} := by rw [g8_S_eq, g8_T_eq]; decide
  have hI21 : S g8Marc 1 ∩ T g8Marc 2 = {0} := by rw [g8_S_eq, g8_T_eq]; decide
  have hI16 : S g8Marc 6 ∩ T g8Marc 1 = {2, 5} := by rw [g8_S_eq, g8_T_eq]; decide
  have hI60 : S g8Marc 0 ∩ T g8Marc 6 = {1, 4} := by rw [g8_S_eq, g8_T_eq]; decide
  have hsum_id :
      eulerArcCost g8Marc w 0 2 + eulerArcCost g8Marc w 2 1 +
        eulerArcCost g8Marc w 1 6 + eulerArcCost g8Marc w 6 0 = -w 5 := by
    simp only [eulerArcCost, hN0, hN2, hN1, hN6, hI02, hI21, hI16, hI60]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have hM : StatementM g8Marc w := by
    refine directed_cycle_certifies_statementM g8Marc w hw cyc hcyc ?_
    have hfin4 :
        ∑ t : Fin 4, eulerArcCost g8Marc w (cyc t) (cyc (t + 1)) =
          eulerArcCost g8Marc w 0 2 + eulerArcCost g8Marc w 2 1 +
            eulerArcCost g8Marc w 1 6 + eulerArcCost g8Marc w 6 0 := by
      rw [Fin.sum_univ_four]
      rfl
    rw [hfin4, hsum_id]
    linarith [hw 5]
  have hUCFZ : UniversalCoupledCFZ g8Marc.toReflRel w := by
    classical
    refine univCFZ_zero_gap_cycle_certifies g8Marc.toReflRel cyc hcyc ?_ w hw
    intro t
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hj2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    have hcheck :
        ∀ t' : Fin 4, ∀ j' : Fin 8,
          ¬ (j' ≠ cyc (t' + 1) ∧ ¬ (j' = cyc (t' + 1) ∨ g8MarcAdj j' (cyc (t' + 1)) = true) ∧
            (cyc t' = j' ∨ g8MarcAdj (cyc t') j' = true)) := by
      decide
    exact hcheck t j ⟨hj1.1, hj1.2, hj2⟩
  exact ⟨hsum_id, hM, hUCFZ⟩

/-! ### Infinite Family of Girth-5 Circulants `C_n(1, s)` (`s ≥ 3`, `n ≥ 3s + 1`) -/

private lemma circ1s_step_nat {n s : ℕ} {u v : ZMod n}
    (h : u = v ∨ v = u + 1 ∨ v = u + (s : ZMod n)) :
    ∃ a : ℕ, (a = 0 ∨ a = 1 ∨ a = s) ∧ v = u + (a : ZMod n) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, by simp⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨s, Or.inr (Or.inr rfl), rfl⟩

private lemma zmod_natCast_ne_of_lt {n a b : ℕ} [NeZero n]
    (ha : a < n) (hb : b < n) (hab : a ≠ b) : (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

/-- The reflexive `C_3`-free circulant digraph `C_n(1, s)` on `ZMod n` for any `s ≥ 3` and
`n ≥ 3s + 1`. -/
def circulant1s (n s : ℕ) [NeZero n] (hs : 3 ≤ s) (hn : 3 * s + 1 ≤ n) :
    ReflexiveC3Free (ZMod n) where
  rel u v := u = v ∨ v = u + 1 ∨ v = u + (s : ZMod n)
  refl u := Or.inl rfl
  c3Free u v w huv hvw hwu := by
    obtain ⟨a, ha, rfl⟩ := circ1s_step_nat huv
    obtain ⟨b, hb, rfl⟩ := circ1s_step_nat hvw
    obtain ⟨c, hc, hcu⟩ := circ1s_step_nat hwu
    have hsum0 : ((a + b + c : ℕ) : ZMod n) = 0 := by
      have h1 : u + ((a + b + c : ℕ) : ZMod n) = u := by
        push_cast
        linear_combination -hcu
      exact add_left_cancel (h1.trans (add_zero u).symm)
    have hle : a + b + c < n := by
      have ha' : a ≤ s := by rcases ha with rfl | rfl | rfl <;> omega
      have hb' : b ≤ s := by rcases hb with rfl | rfl | rfl <;> omega
      have hc' : c ≤ s := by rcases hc with rfl | rfl | rfl <;> omega
      omega
    have hv := congrArg ZMod.val hsum0
    rw [ZMod.val_natCast_of_lt hle, ZMod.val_zero] at hv
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp

/-- **Girth-5 Certificate for `C_n(1, s)` (`circulant1s_girth_ge_five`):**
for all `s ≥ 3` and `n ≥ 3s + 2` with `n ≠ 4s`, the circulant `C_n(1, s)` has directed girth
at least `5`. -/
theorem circulant1s_girth_ge_five (n s : ℕ) [NeZero n] (hs : 3 ≤ s)
    (hn : 3 * s + 2 ≤ n) (hn4 : n ≠ 4 * s) :
    HasDirectedGirthAtLeast (circulant1s n s hs (by omega)).toReflRel 5 := by
  intro m hm hlt ⟨c, hc⟩
  have hstep : ∀ t : Fin m, ∃ a : ℕ, (a = 1 ∨ a = s) ∧ c (t + 1) = c t + (a : ZMod n) := by
    intro t
    obtain ⟨hne, hrel⟩ := hc t
    rcases hrel with heq | h1 | hs'
    · exact (hne heq).elim
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨s, Or.inr rfl, hs'⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · exact (hc 0).1 (by simp)
  · obtain ⟨a0, ha0, h0⟩ := hstep 0
    obtain ⟨a1, ha1, h1⟩ := hstep 1
    have hsum0 : ((a0 + a1 : ℕ) : ZMod n) = 0 := by
      have htot : c 0 + ((a0 + a1 : ℕ) : ZMod n) = c 0 := by
        push_cast
        have h01 : (0 : Fin 2) + 1 = 1 := Fin.ext (by change (0 % 2 + 1 % 2) % 2 = 1 % 2; decide)
        have h10 : (1 : Fin 2) + 1 = 0 := Fin.ext (by change (1 % 2 + 1 % 2) % 2 = 0 % 2; decide)
        rw [h01] at h0; rw [h10] at h1
        linear_combination -h0 - h1
      exact add_left_cancel (htot.trans (add_zero (c 0)).symm)
    have hlt' : a0 + a1 < n := by rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> omega
    have hpos' : 0 < a0 + a1 := by rcases ha0 with rfl | rfl <;> omega
    have hv := congrArg ZMod.val hsum0
    rw [ZMod.val_natCast_of_lt hlt', ZMod.val_zero] at hv
    omega
  · obtain ⟨a0, ha0, h0⟩ := hstep 0
    obtain ⟨a1, ha1, h1⟩ := hstep 1
    obtain ⟨a2, ha2, h2⟩ := hstep 2
    have hsum0 : ((a0 + a1 + a2 : ℕ) : ZMod n) = 0 := by
      have htot : c 0 + ((a0 + a1 + a2 : ℕ) : ZMod n) = c 0 := by
        push_cast
        have h01 : (0 : Fin 3) + 1 = 1 := Fin.ext (by change (0 % 3 + 1 % 3) % 3 = 1 % 3; decide)
        have h12 : (1 : Fin 3) + 1 = 2 := Fin.ext (by change (1 % 3 + 1 % 3) % 3 = 2 % 3; decide)
        have h20 : (2 : Fin 3) + 1 = 0 := Fin.ext (by change (2 % 3 + 1 % 3) % 3 = 0 % 3; decide)
        rw [h01] at h0; rw [h12] at h1; rw [h20] at h2
        linear_combination -h0 - h1 - h2
      exact add_left_cancel (htot.trans (add_zero (c 0)).symm)
    have hlt' : a0 + a1 + a2 < n := by
      rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
        rcases ha2 with rfl | rfl <;> omega
    have hpos' : 0 < a0 + a1 + a2 := by rcases ha0 with rfl | rfl <;> omega
    have hv := congrArg ZMod.val hsum0
    rw [ZMod.val_natCast_of_lt hlt', ZMod.val_zero] at hv
    omega
  · obtain ⟨a0, ha0, h0⟩ := hstep 0
    obtain ⟨a1, ha1, h1⟩ := hstep 1
    obtain ⟨a2, ha2, h2⟩ := hstep 2
    obtain ⟨a3, ha3, h3⟩ := hstep 3
    have hsum0 : ((a0 + a1 + a2 + a3 : ℕ) : ZMod n) = 0 := by
      have htot : c 0 + ((a0 + a1 + a2 + a3 : ℕ) : ZMod n) = c 0 := by
        push_cast
        have h01 : (0 : Fin 4) + 1 = 1 := Fin.ext (by change (0 % 4 + 1 % 4) % 4 = 1 % 4; decide)
        have h12 : (1 : Fin 4) + 1 = 2 := Fin.ext (by change (1 % 4 + 1 % 4) % 4 = 2 % 4; decide)
        have h23 : (2 : Fin 4) + 1 = 3 := Fin.ext (by change (2 % 4 + 1 % 4) % 4 = 3 % 4; decide)
        have h30 : (3 : Fin 4) + 1 = 0 := Fin.ext (by change (3 % 4 + 1 % 4) % 4 = 0 % 4; decide)
        rw [h01] at h0; rw [h12] at h1; rw [h23] at h2; rw [h30] at h3
        linear_combination -h0 - h1 - h2 - h3
      exact add_left_cancel (htot.trans (add_zero (c 0)).symm)
    have hdvd : n ∣ a0 + a1 + a2 + a3 := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
    obtain ⟨q, hq⟩ := hdvd
    have hrange : 0 < a0 + a1 + a2 + a3 ∧ a0 + a1 + a2 + a3 ≤ 4 * s := by
      rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
        rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> omega
    have hq1 : q = 1 := by
      have hq_ge : 1 ≤ q := by
        by_contra h0q
        have hq0 : q = 0 := by omega
        subst hq0; omega
      have hq_lt : q < 2 := by
        by_contra h2q
        have h2n : 2 * n ≤ n * q := by nlinarith
        omega
      omega
    subst hq1
    have hne4s : a0 + a1 + a2 + a3 ≠ n := by
      rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
        rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> omega
    omega

/-- **Universal All-`w` Step-`s` Circulation Theorem on `C_n(1, s)`
(`circulant_g5_universal_cycle`):**
for EVERY `s ≥ 3`, EVERY `n ≥ 3s + 1`, and EVERY nonnegative weight `w : ZMod n → ℝ`:
1. The step-`s` Eulerian arc-cost sum satisfies the exact universal identity
   `∑ u : ZMod n, eulerArcCost (circulant1s n s hs hn) w u (u + s) = - ∑ u : ZMod n, w u`.
2. Hence `StatementM (circulant1s n s hs hn) w` holds unconditionally for ALL `w ≥ 0`. -/
theorem circulant_g5_universal_cycle (n s : ℕ) [NeZero n] (hs : 3 ≤ s)
    (hn : 3 * s + 1 ≤ n) (w : ZMod n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ u : ZMod n, eulerArcCost (circulant1s n s hs hn) w u (u + (s : ZMod n)) =
      - ∑ u : ZMod n, w u) ∧
    StatementM (circulant1s n s hs hn) w := by
  let A := circulant1s n s hs hn
  have hcast_ne : ∀ a b : ℕ, a < n → b < n → a ≠ b →
      ∀ u : ZMod n, u + (a : ZMod n) ≠ u + (b : ZMod n) := by
    intro a b ha hb hab u h
    exact zmod_natCast_ne_of_lt ha hb hab (add_left_cancel h)
  have hN_eq : ∀ u : ZMod n, N A u = {u + 1, u + (s : ZMod n)} := by
    intro u
    ext j
    simp only [N, A, circulant1s, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | h1 | hs'⟩
      · exact (hne rfl).elim
      · exact Or.inl h1
      · exact Or.inr hs'
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inr (Or.inl rfl)⟩
        simpa using hcast_ne 1 0 (by omega) (by omega) (by omega) u
      · refine ⟨?_, Or.inr (Or.inr rfl)⟩
        simpa using hcast_ne s 0 (by omega) (by omega) (by omega) u
  have hS_eq : ∀ u : ZMod n,
      S A u = {u + (2 : ℕ), u + ((s + 1 : ℕ) : ZMod n), u + ((2 * s : ℕ) : ZMod n)} := by
    intro u
    ext j
    simp only [S, hN_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hnot, x, rfl | rfl, hxj⟩
      · rcases hxj with rfl | rfl | rfl
        · exact (hnot (Or.inr (Or.inl rfl))).elim
        · left; push_cast; ring
        · right; left; push_cast; ring
      · rcases hxj with rfl | rfl | rfl
        · exact (hnot (Or.inr (Or.inr rfl))).elim
        · right; left; push_cast; ring
        · right; right; push_cast; ring
    · rintro (rfl | rfl | rfl)
      · refine ⟨by simpa using hcast_ne 2 0 (by omega) (by omega) (by omega) u, ?_,
          u + 1, Or.inl rfl, Or.inr (Or.inl (by push_cast; ring))⟩
        rintro (h0 | h1 | hs')
        · exact hcast_ne 0 2 (by omega) (by omega) (by omega) u (by simpa using h0)
        · exact hcast_ne 2 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne 2 s (by omega) (by omega) (by omega) u hs'
      · refine ⟨by simpa using hcast_ne (s + 1) 0 (by omega) (by omega) (by omega) u, ?_,
          u + 1, Or.inl rfl, Or.inr (Or.inr (by push_cast; ring))⟩
        rintro (h0 | h1 | hs')
        · exact hcast_ne 0 (s + 1) (by omega) (by omega) (by omega) u (by simpa using h0)
        · exact hcast_ne (s + 1) 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne (s + 1) s (by omega) (by omega) (by omega) u hs'
      · refine ⟨by simpa using hcast_ne (2 * s) 0 (by omega) (by omega) (by omega) u, ?_,
          u + (s : ZMod n), Or.inr rfl, Or.inr (Or.inr (by push_cast; ring))⟩
        rintro (h0 | h1 | hs')
        · exact hcast_ne 0 (2 * s) (by omega) (by omega) (by omega) u (by simpa using h0)
        · exact hcast_ne (2 * s) 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne (2 * s) s (by omega) (by omega) (by omega) u hs'
  have hS_sub_T : ∀ u : ZMod n, S A (u + (s : ZMod n)) ⊆ T A u := by
    intro u k hk
    rw [hS_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [T, hN_eq, hS_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hk with rfl | rfl | rfl
    · have hk_eq : u + (s : ZMod n) + (2 : ℕ) = u + ((s + 2 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [hk_eq]
      refine ⟨by simpa using hcast_ne (s + 2) 0 (by omega) (by omega) (by omega) u,
        ?_, ?_, u + (2 : ℕ), Or.inl rfl, Or.inr (Or.inr (by push_cast; ring))⟩
      · rintro (h1 | hs')
        · exact hcast_ne (s + 2) 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne (s + 2) s (by omega) (by omega) (by omega) u hs'
      · rintro (h2 | hs1 | h2s)
        · exact hcast_ne (s + 2) 2 (by omega) (by omega) (by omega) u h2
        · exact hcast_ne (s + 2) (s + 1) (by omega) (by omega) (by omega) u hs1
        · exact hcast_ne (s + 2) (2 * s) (by omega) (by omega) (by omega) u h2s
    · have hk_eq : u + (s : ZMod n) + ((s + 1 : ℕ) : ZMod n) = u + ((2 * s + 1 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [hk_eq]
      refine ⟨by simpa using hcast_ne (2 * s + 1) 0 (by omega) (by omega) (by omega) u,
        ?_, ?_, u + ((s + 1 : ℕ) : ZMod n), Or.inr (Or.inl rfl),
        Or.inr (Or.inr (by push_cast; ring))⟩
      · rintro (h1 | hs')
        · exact hcast_ne (2 * s + 1) 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne (2 * s + 1) s (by omega) (by omega) (by omega) u hs'
      · rintro (h2 | hs1 | h2s)
        · exact hcast_ne (2 * s + 1) 2 (by omega) (by omega) (by omega) u h2
        · exact hcast_ne (2 * s + 1) (s + 1) (by omega) (by omega) (by omega) u hs1
        · exact hcast_ne (2 * s + 1) (2 * s) (by omega) (by omega) (by omega) u h2s
    · have hk_eq : u + (s : ZMod n) + ((2 * s : ℕ) : ZMod n) = u + ((3 * s : ℕ) : ZMod n) := by
        push_cast; ring
      rw [hk_eq]
      refine ⟨by simpa using hcast_ne (3 * s) 0 (by omega) (by omega) (by omega) u,
        ?_, ?_, u + ((2 * s : ℕ) : ZMod n), Or.inr (Or.inr rfl),
        Or.inr (Or.inr (by push_cast; ring))⟩
      · rintro (h1 | hs')
        · exact hcast_ne (3 * s) 1 (by omega) (by omega) (by omega) u (by simpa using h1)
        · exact hcast_ne (3 * s) s (by omega) (by omega) (by omega) u hs'
      · rintro (h2 | hs1 | h2s)
        · exact hcast_ne (3 * s) 2 (by omega) (by omega) (by omega) u h2
        · exact hcast_ne (3 * s) (s + 1) (by omega) (by omega) (by omega) u hs1
        · exact hcast_ne (3 * s) (2 * s) (by omega) (by omega) (by omega) u h2s
  have hcost_eq : ∀ u : ZMod n,
      eulerArcCost A w u (u + (s : ZMod n)) =
        w (u + 1) + w (u + (s : ZMod n)) -
          (w (u + ((s + 2 : ℕ) : ZMod n)) + w (u + ((2 * s + 1 : ℕ) : ZMod n)) +
            w (u + ((3 * s : ℕ) : ZMod n))) := by
    intro u
    have hinter : S A (u + (s : ZMod n)) ∩ T A u = S A (u + (s : ZMod n)) :=
      Finset.inter_eq_left.mpr (hS_sub_T u)
    unfold eulerArcCost
    rw [hN_eq u, hinter, hS_eq (u + (s : ZMod n))]
    have h1ne : u + 1 ≠ u + (s : ZMod n) := by
      simpa using hcast_ne 1 s (by omega) (by omega) (by omega) u
    have h2ne1 : u + (s : ZMod n) + (2 : ℕ) ≠ u + (s : ZMod n) + ((s + 1 : ℕ) : ZMod n) :=
      hcast_ne 2 (s + 1) (by omega) (by omega) (by omega) (u + (s : ZMod n))
    have h2ne2 : u + (s : ZMod n) + (2 : ℕ) ≠ u + (s : ZMod n) + ((2 * s : ℕ) : ZMod n) :=
      hcast_ne 2 (2 * s) (by omega) (by omega) (by omega) (u + (s : ZMod n))
    have h3ne :
        u + (s : ZMod n) + ((s + 1 : ℕ) : ZMod n) ≠
          u + (s : ZMod n) + ((2 * s : ℕ) : ZMod n) :=
      hcast_ne (s + 1) (2 * s) (by omega) (by omega) (by omega) (u + (s : ZMod n))
    rw [Finset.sum_pair h1ne]
    have hnotmem :
        u + (s : ZMod n) + (2 : ℕ) ∉
          ({u + (s : ZMod n) + ((s + 1 : ℕ) : ZMod n),
            u + (s : ZMod n) + ((2 * s : ℕ) : ZMod n)} : Finset (ZMod n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2ne1, h2ne2⟩
    rw [Finset.sum_insert hnotmem, Finset.sum_pair h3ne]
    have ha : u + (s : ZMod n) + (2 : ℕ) = u + ((s + 2 : ℕ) : ZMod n) := by push_cast; ring
    have hb : u + (s : ZMod n) + ((s + 1 : ℕ) : ZMod n) = u + ((2 * s + 1 : ℕ) : ZMod n) := by
      push_cast; ring
    have hc : u + (s : ZMod n) + ((2 * s : ℕ) : ZMod n) = u + ((3 * s : ℕ) : ZMod n) := by
      push_cast; ring
    rw [ha, hb, hc]
    ring
  have hshift : ∀ c : ZMod n, ∑ u : ZMod n, w (u + c) = ∑ u : ZMod n, w u := fun c =>
    Equiv.sum_comp (Equiv.addRight c) w
  have hsum_id :
      ∑ u : ZMod n, eulerArcCost A w u (u + (s : ZMod n)) = - ∑ u : ZMod n, w u := by
    simp_rw [hcost_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift]
    ring
  refine ⟨hsum_id, fun z hz => ?_⟩
  let f : ZMod n → ZMod n → ℝ := fun u v => if v = u + (s : ZMod n) then 1 else 0
  have hf : IsCirculation A.toReflRel f := by
    refine ⟨fun u v => by dsimp [f]; split_ifs <;> norm_num, fun u v huv => ?_, fun u => ?_, ?_⟩
    · dsimp [f] at huv
      split_ifs at huv with h
      · subst h
        refine ⟨?_, Or.inr (Or.inr rfl)⟩
        simpa using hcast_ne 0 s (by omega) (by omega) (by omega) u
      · exact (huv rfl).elim
    · have hlhs : ∑ v : ZMod n, f u v = 1 := by
        simp [f]
      have hrhs : ∑ v : ZMod n, f v u = 1 := by
        have hpred : ∀ v : ZMod n, (u = v + (s : ZMod n)) ↔ v = u - (s : ZMod n) := by
          intro v
          constructor <;> intro h
          · rw [h]; abel
          · rw [h]; abel
        simp only [f, hpred, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hlhs, hrhs]
    · have htot : ∑ u : ZMod n, ∑ v : ZMod n, f u v = (n : ℝ) := by
        simp [f]
      rw [htot]
      exact Nat.cast_pos.mpr (by omega)
  have hbound := eulerian_circulation_payoff_bound A w hw f hf z hz
  have hrhs_eq :
      ∑ u : ZMod n, ∑ v : ZMod n, f u v * eulerArcCost A w u v =
        ∑ u : ZMod n, eulerArcCost A w u (u + (s : ZMod n)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [f]
  rw [hrhs_eq, hsum_id] at hbound
  have hnonpos : ∑ u : ZMod n, circMarg f u * payoff A w z u ≤ 0 := by
    have hwsum : 0 ≤ ∑ u : ZMod n, w u := Finset.sum_nonneg fun u _ => hw u
    linarith
  exact exists_nonpos_of_circMarg_sum_nonpos hf hnonpos

end Section4UniversalCycles

/-! ## Section 5: Unconditional All-`d` Symplectic-Lift No-Go Theorems -/

section Section5SymplecticNoGo

/-! ### Theorem 1.1: All-`d` `GL_d(K)` Gauge Equivalence -/

/-- Left linear action of a `d × d` scalar matrix `M` on a `d`-tuple of `n × n` matrices. -/
def mulLeftMat {K : Type*} [CommRing K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (X : Fin d → Matrix (Fin n) (Fin n) K) :
    Fin d → Matrix (Fin n) (Fin n) K :=
  fun k => ∑ j : Fin d, M k j • X j

/-- The general alternating bilinear matrix bracket `[u, v]_M` parameterized by a pairing matrix
`M : Matrix (Fin d) (Fin d) K`. -/
def bracketM {K : Type*} [CommRing K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K)
    (u v : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K :=
  ∑ j : Fin d, ∑ k : Fin d, M j k • (u.1 j * v.2 k - u.2 k * v.1 j)

/-- The standard diagonal `I_d` alternating bilinear matrix bracket `[u, v]_{I_d}`. -/
def bracketI {K : Type*} [CommRing K] {d n : ℕ}
    (u v : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K :=
  ∑ k : Fin d, (u.1 k * v.2 k - u.2 k * v.1 k)

/-- The `GL_d(K)` gauge transformation `T_M(X, Y) = (Mᵀ X, Y)`. -/
def gaugeTransform {K : Type*} [CommRing K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K)
    (u : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K) :=
  (mulLeftMat Mᵀ u.1, u.2)

private lemma mulLeftMat_mul {K : Type*} [CommRing K] {d n : ℕ}
    (M₁ M₂ : Matrix (Fin d) (Fin d) K) (X : Fin d → Matrix (Fin n) (Fin n) K) :
    mulLeftMat M₁ (mulLeftMat M₂ X) = mulLeftMat (M₁ * M₂) X := by
  funext k
  simp only [mulLeftMat, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma mulLeftMat_one {K : Type*} [CommRing K] {d n : ℕ}
    (X : Fin d → Matrix (Fin n) (Fin n) K) :
    mulLeftMat (1 : Matrix (Fin d) (Fin d) K) X = X := by
  funext k
  simp [mulLeftMat, Matrix.one_apply]

/-- **All-`d` `GL_d(K)` Gauge Equivalence Theorem (`gl_d_gauge_equivalence`):**
for ANY commutative ring `K`, ANY `d, n : ℕ`, and ANY invertible `M : Matrix (Fin d) (Fin d) K`
(with two-sided inverse `M_inv`):
1. `bracketM M u v = bracketI (gaugeTransform M u) (gaugeTransform M v)` identically;
2. `gaugeTransform M` is a two-sided bijection with inverse `gaugeTransform M_inv`;
3. `mulLeftMat Mᵀ` commutes with left and right multiplication by any
   `A : Matrix (Fin n) (Fin n) K`;
4. `mulLeftMat Mᵀ` preserves any shared matrix support predicate `S : Fin n → Fin n → Prop`. -/
theorem gl_d_gauge_equivalence {K : Type*} [CommRing K] {d n : ℕ}
    (M M_inv : Matrix (Fin d) (Fin d) K)
    (hMR : M * M_inv = 1) (hML : M_inv * M = 1) :
    (∀ u v : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      bracketM M u v = bracketI (gaugeTransform M u) (gaugeTransform M v)) ∧
    (∀ u : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      gaugeTransform M (gaugeTransform M_inv u) = u) ∧
    (∀ u : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      gaugeTransform M_inv (gaugeTransform M u) = u) ∧
    (∀ (A : Matrix (Fin n) (Fin n) K) (X : Fin d → Matrix (Fin n) (Fin n) K) (k : Fin d),
      mulLeftMat Mᵀ (fun j => A * X j) k = A * mulLeftMat Mᵀ X k ∧
      mulLeftMat Mᵀ (fun j => X j * A) k = mulLeftMat Mᵀ X k * A) ∧
    (∀ (S : Fin n → Fin n → Prop) (X : Fin d → Matrix (Fin n) (Fin n) K),
      (∀ j a b, ¬ S a b → X j a b = 0) →
      ∀ k a b, ¬ S a b → mulLeftMat Mᵀ X k a b = 0) := by
  refine ⟨fun u v => ?_, fun u => ?_, fun u => ?_, fun A X k => ?_, fun S X hX k a b hS => ?_⟩
  · simp only [bracketM, bracketI, gaugeTransform, mulLeftMat, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  · simp only [gaugeTransform, mulLeftMat_mul, ← Matrix.transpose_mul, hML,
      Matrix.transpose_one, mulLeftMat_one]
  · simp only [gaugeTransform, mulLeftMat_mul, ← Matrix.transpose_mul, hMR,
      Matrix.transpose_one, mulLeftMat_one]
  · refine ⟨?_, ?_⟩
    · simp only [mulLeftMat, Finset.mul_sum, Matrix.mul_smul]
    · simp only [mulLeftMat, Finset.sum_mul, Matrix.smul_mul]
  · simp only [mulLeftMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [hX j a b hS, mul_zero]

/-! ### Theorem 1.2: All-`d` Frobenius `R_d = K[ε]/(ε^d)` Determinant & Nilpotent No-Go -/

/-- Exact block-lower-triangular Toeplitz matrix representation of a truncated matrix polynomial
`P(ε) = ∑_{s=0}^{d-1} P_s ε^s ∈ Mat_n(K[ε]/(ε^d))`. -/
def toBlockMat {K : Type*} [CommRing K] {d n : ℕ}
    (P : Fin d → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  fun p q =>
    if h : q.1.val ≤ p.1.val then P ⟨p.1.val - q.1.val, by omega⟩ p.2 q.2 else 0

private lemma toBlockMat_blockTriangular {K : Type*} [CommRing K] {d n : ℕ}
    (P : Fin d → Matrix (Fin n) (Fin n) K) :
    (toBlockMat P).BlockTriangular (fun p : Fin d × Fin n => OrderDual.toDual p.1) := by
  intro p q hlt
  have hgt : p.1.val < q.1.val := hlt
  have hnot : ¬ q.1.val ≤ p.1.val := by omega
  simp only [toBlockMat, hnot, ↓reduceDIte]

/-- **Frobenius `R_d` Determinant Power Law (`det_toBlockMat_eq_pow`):**
for ANY commutative ring `K`, ANY `d ≥ 1`, `n : ℕ`, and ANY `P : Fin d → Matrix (Fin n) (Fin n) K`,
`Matrix.det (toBlockMat P) = (Matrix.det (P 0)) ^ d`. -/
theorem det_toBlockMat_eq_pow {K : Type*} [CommRing K] {d n : ℕ} [NeZero d]
    (P : Fin d → Matrix (Fin n) (Fin n) K) :
    (toBlockMat P).det = (P 0).det ^ d := by
  have hbt := toBlockMat_blockTriangular P
  rw [hbt.det_fintype]
  have hblock :
      ∀ k : (Fin d)ᵒᵈ,
        ((toBlockMat P).toSquareBlock (fun p : Fin d × Fin n => OrderDual.toDual p.1) k).det =
          (P 0).det := by
    intro k
    let a : Fin d := OrderDual.ofDual k
    let e : Fin n ≃ {p : Fin d × Fin n // OrderDual.toDual p.1 = k} :=
      { toFun := fun i => ⟨(a, i), rfl⟩
        invFun := fun p => p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨b, j⟩, hb⟩ => by
          have hba : b = a := congrArg OrderDual.ofDual hb
          subst hba
          rfl }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.toSquareBlock_def, Matrix.of_apply, e, Equiv.coe_fn_mk, toBlockMat,
      le_rfl, ↓reduceDIte]
    have h0 : (⟨a.val - a.val, by omega⟩ : Fin d) = 0 := Fin.ext (by simp)
    rw [h0]
  simp_rw [hblock]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_orderDual, Fintype.card_fin]

/-- **Nilpotent Perturbation Determinant Invariance
(`frobenius_Rd_nilpotent_perturbation_const_det`):**
every nilpotent perturbation `Δ` with `Δ 0 = 0` leaves `Matrix.det (toBlockMat (P + Δ))` identically
equal to `Matrix.det (toBlockMat P)`. -/
theorem frobenius_Rd_nilpotent_perturbation_const_det {K : Type*} [CommRing K]
    {d n : ℕ} [NeZero d] (P Δ : Fin d → Matrix (Fin n) (Fin n) K) (hΔ : Δ 0 = 0) :
    (toBlockMat (P + Δ)).det = (toBlockMat P).det := by
  rw [det_toBlockMat_eq_pow, det_toBlockMat_eq_pow, Pi.add_apply, hΔ, add_zero]

/-- **Normalized-Support Diagonal-Channel Identity (`toBlockMat_mul_inv_diag_block`):**
whenever the degree-0 slice `P 0` is invertible (`IsUnit (P 0).det`), for EVERY `X`, EVERY channel
`a : Fin d`, and EVERY `(i, j)`, the diagonal block `(a, ·), (a, ·)` of
`(toBlockMat X) * (toBlockMat P)⁻¹` equals `(X 0 * (P 0)⁻¹) i j` identically. -/
theorem toBlockMat_mul_inv_diag_block {K : Type*} [CommRing K] {d n : ℕ} [NeZero d]
    (X P : Fin d → Matrix (Fin n) (Fin n) K) (hP0 : IsUnit (P 0).det)
    (a : Fin d) (i j : Fin n) :
    (toBlockMat X * (toBlockMat P)⁻¹) (a, i) (a, j) = (X 0 * (P 0)⁻¹) i j := by
  have hPdet : IsUnit (toBlockMat P).det := by
    rw [det_toBlockMat_eq_pow]
    exact hP0.pow d
  let _ : Invertible (toBlockMat P) := Matrix.invertibleOfIsUnitDet (toBlockMat P) hPdet
  have hbtP := toBlockMat_blockTriangular P
  have hbtInv := Matrix.blockTriangular_inv_of_blockTriangular hbtP
  have hmul_diag :
      ∀ Y : Fin d → Matrix (Fin n) (Fin n) K, ∀ i' j' : Fin n,
        (toBlockMat Y * (toBlockMat P)⁻¹) (a, i') (a, j') =
          ∑ k : Fin n, Y 0 i' k * (toBlockMat P)⁻¹ (a, k) (a, j') := by
    intro Y i' j'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [toBlockMat, le_rfl, ↓reduceDIte]
      have h0 : (⟨a.val - a.val, by omega⟩ : Fin d) = 0 := Fin.ext (by simp)
      rw [h0]
    · intro c _ hca
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_gt_of_ne hca with hlt | hgt
      · have hinv0 : (toBlockMat P)⁻¹ (c, k) (a, j') = 0 := hbtInv hlt
        rw [hinv0, mul_zero]
      · have hY0 : toBlockMat Y (a, i') (c, k) = 0 := toBlockMat_blockTriangular Y hgt
        rw [hY0, zero_mul]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hinv_diag :
      (fun k j' : Fin n => (toBlockMat P)⁻¹ (a, k) (a, j')) = (P 0)⁻¹ := by
    let Q : Matrix (Fin n) (Fin n) K := fun k j' => (toBlockMat P)⁻¹ (a, k) (a, j')
    have hPQ : P 0 * Q = 1 := by
      ext i' j'
      have h1 : (toBlockMat P * (toBlockMat P)⁻¹) (a, i') (a, j') =
          (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) (a, i') (a, j') := by
        rw [Matrix.mul_inv_of_invertible]
      rw [hmul_diag P i' j'] at h1
      simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h1
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact h1
    calc
      Q = 1 * Q := (Matrix.one_mul Q).symm
      _ = ((P 0)⁻¹ * P 0) * Q := by rw [Matrix.nonsing_inv_mul (P 0) hP0]
      _ = (P 0)⁻¹ * (P 0 * Q) := Matrix.mul_assoc _ _ _
      _ = (P 0)⁻¹ := by rw [hPQ, Matrix.mul_one]
  rw [hmul_diag X i j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkj : (toBlockMat P)⁻¹ (a, k) (a, j) = (P 0)⁻¹ k j :=
    congrFun (congrFun hinv_diag k) j
  rw [hkj]

/-- **Degree-0 Tight Row Kills Odd Support (`frobenius_Rd_degree0_tight_kills_odd_support`):**
if the degree-0 slice `P 0` is invertible and row `i₀` of `X 0` vanishes, then for EVERY channel
`a : Fin d` and EVERY column `j : Fin n`, the diagonal `(a, i₀), (a, j)` entry of
`(toBlockMat X) * (toBlockMat P)⁻¹` vanishes identically. -/
theorem frobenius_Rd_degree0_tight_kills_odd_support {K : Type*} [CommRing K]
    {d n : ℕ} [NeZero d] (X P : Fin d → Matrix (Fin n) (Fin n) K)
    (hP0 : IsUnit (P 0).det) (i₀ : Fin n) (hrow : X 0 i₀ = 0) :
    ∀ (a : Fin d) (j : Fin n), (toBlockMat X * (toBlockMat P)⁻¹) (a, i₀) (a, j) = 0 := by
  intro a j
  rw [toBlockMat_mul_inv_diag_block X P hP0 a i₀ j, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : X 0 i₀ k = 0 := congrFun hrow k
  rw [hk, zero_mul]

/-! ### Theorem 1.3: Exact Trace Kill of Skew `X`-`X` Pairing `γ` -/

/-- **Skew-`Γ` Trace Kill Theorem (`skew_gamma_trace_kill`):**
over ANY field `K` with `(n : K) ≠ 0`, for ANY invertible `E₀ : Matrix (Fin n) (Fin n) K`,
ANY `F₀₁ : Matrix (Fin n) (Fin n) K`, and ANY `γ : K`:
if `γ • (E₀ * E₀) + (E₀ * F₀₁ - F₀₁ * E₀) = 0`, then `γ = 0`. -/
theorem skew_gamma_trace_kill {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (E₀ F₀₁ : Matrix (Fin n) (Fin n) K) (hE₀ : IsUnit E₀) (γ : K)
    (hcomm : γ • (E₀ * E₀) + (E₀ * F₀₁ - F₀₁ * E₀) = 0) : γ = 0 := by
  have hdet : IsUnit E₀.det := (Matrix.isUnit_iff_isUnit_det E₀).mp hE₀
  have hinvL : E₀⁻¹ * E₀ = 1 := Matrix.nonsing_inv_mul E₀ hdet
  have hinvR : E₀ * E₀⁻¹ = 1 := Matrix.mul_nonsing_inv E₀ hdet
  have hmul : (E₀⁻¹ * E₀⁻¹) * (γ • (E₀ * E₀) + (E₀ * F₀₁ - F₀₁ * E₀)) = 0 := by
    rw [hcomm, Matrix.mul_zero]
  have hsimp :
      (E₀⁻¹ * E₀⁻¹) * (γ • (E₀ * E₀) + (E₀ * F₀₁ - F₀₁ * E₀)) =
        γ • (1 : Matrix (Fin n) (Fin n) K) + E₀⁻¹ * F₀₁ - (E₀⁻¹ * E₀⁻¹) * F₀₁ * E₀ := by
    have h1 : (E₀⁻¹ * E₀⁻¹) * (E₀ * E₀) = 1 := by
      calc
        (E₀⁻¹ * E₀⁻¹) * (E₀ * E₀) = E₀⁻¹ * ((E₀⁻¹ * E₀) * E₀) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hinvL, Matrix.one_mul, hinvL]
    have h2 : (E₀⁻¹ * E₀⁻¹) * (E₀ * F₀₁) = E₀⁻¹ * F₀₁ := by
      calc
        (E₀⁻¹ * E₀⁻¹) * (E₀ * F₀₁) = E₀⁻¹ * ((E₀⁻¹ * E₀) * F₀₁) := by simp [Matrix.mul_assoc]
        _ = E₀⁻¹ * F₀₁ := by rw [hinvL, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_smul, h1, Matrix.mul_sub, h2, ← Matrix.mul_assoc, add_sub_assoc]
  rw [hsimp] at hmul
  have htr0 :
      Matrix.trace (γ • (1 : Matrix (Fin n) (Fin n) K) + E₀⁻¹ * F₀₁ -
        (E₀⁻¹ * E₀⁻¹) * F₀₁ * E₀) = 0 := by
    rw [hmul, Matrix.trace_zero]
  have hcyc : Matrix.trace ((E₀⁻¹ * E₀⁻¹) * F₀₁ * E₀) = Matrix.trace (E₀⁻¹ * F₀₁) := by
    rw [Matrix.trace_mul_cycle]
    have hE : E₀ * (E₀⁻¹ * E₀⁻¹) = E₀⁻¹ := by
      rw [← Matrix.mul_assoc, hinvR, Matrix.one_mul]
    rw [hE]
  rw [Matrix.trace_sub, Matrix.trace_add, hcyc, add_sub_cancel_right, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr0
  exact (mul_eq_zero.mp htr0).resolve_right hn

end Section5SymplecticNoGo

end HighGirthAndEulerCirculation

/-! ## Axiom Verification Guards -/

section AxiomChecks

/--
info: 'HighGirthAndEulerCirculation.girth_lt_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.girth_lt_acyclic

/--
info: 'HighGirthAndEulerCirculation.acyclic_has_sink_and_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.acyclic_has_sink_and_source

/--
info: 'HighGirthAndEulerCirculation.girth_lt_has_sink_and_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.girth_lt_has_sink_and_source

/--
info: 'HighGirthAndEulerCirculation.girth_ge_five_square_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.girth_ge_five_square_antisymm

/--
info: 'HighGirthAndEulerCirculation.shellDisjoint_minOutDeg_payoff_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.shellDisjoint_minOutDeg_payoff_nonpos

/--
info: 'HighGirthAndEulerCirculation.statementM_implies_weighted_SNC3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.statementM_implies_weighted_SNC3

/--
info: 'HighGirthAndEulerCirculation.shellDisjoint_statementM_and_SNC3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.shellDisjoint_statementM_and_SNC3

/--
info: 'HighGirthAndEulerCirculation.eulerian_circulation_payoff_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.eulerian_circulation_payoff_bound

/--
info: 'HighGirthAndEulerCirculation.directed_cycle_certifies_statementM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.directed_cycle_certifies_statementM

/--
info: 'HighGirthAndEulerCirculation.potential_refutes_euler_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.potential_refutes_euler_bound

/--
info: 'HighGirthAndEulerCirculation.potential_refutes_euler_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.potential_refutes_euler_support

/--
info: 'HighGirthAndEulerCirculation.g6_bip_refutes_euler_bound_and_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.g6_bip_refutes_euler_bound_and_support

/--
info: 'HighGirthAndEulerCirculation.g7_unw_eb_refutes_euler_bound_unweighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.g7_unw_eb_refutes_euler_bound_unweighted

/--
info: 'HighGirthAndEulerCirculation.univCFZ_eulerian_circulation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.univCFZ_eulerian_circulation_bound

/--
info: 'HighGirthAndEulerCirculation.univCFZ_zero_gap_cycle_certifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.univCFZ_zero_gap_cycle_certifies

/--
info: 'HighGirthAndEulerCirculation.g8_marc_universal_4cycle_all_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.g8_marc_universal_4cycle_all_w

/--
info: 'HighGirthAndEulerCirculation.circulant1s_girth_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.circulant1s_girth_ge_five

/--
info: 'HighGirthAndEulerCirculation.circulant_g5_universal_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.circulant_g5_universal_cycle

/--
info: 'HighGirthAndEulerCirculation.gl_d_gauge_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.gl_d_gauge_equivalence

/--
info: 'HighGirthAndEulerCirculation.det_toBlockMat_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.det_toBlockMat_eq_pow

/--
info: 'HighGirthAndEulerCirculation.frobenius_Rd_nilpotent_perturbation_const_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.frobenius_Rd_nilpotent_perturbation_const_det

/--
info: 'HighGirthAndEulerCirculation.toBlockMat_mul_inv_diag_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.toBlockMat_mul_inv_diag_block

/--
info: 'HighGirthAndEulerCirculation.frobenius_Rd_degree0_tight_kills_odd_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.frobenius_Rd_degree0_tight_kills_odd_support

/--
info: 'HighGirthAndEulerCirculation.skew_gamma_trace_kill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HighGirthAndEulerCirculation.skew_gamma_trace_kill

end AxiomChecks
