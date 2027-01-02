/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.AsymmetricBCCTAndKemperman
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# DATG.Core.DirectedModularAndSemicomplete — `A_asym`-Dominated Transshipment, Semicomplete & Quasi-Transitive Modular Closures, Tournament Closures, Self-Dual SCC-Isolation, & Skew-Cauchy Sylvester Operators

Sovereign Core Engine #89 of Directed Arithmetic Tensor Geometry (`DATG`), built cleanly on top of
`DATG.Core.AsymmetricBCCTAndKemperman` (#88) and pure Mathlib 4.35 with zero proof holes and zero
custom axioms, formalizing four unconditional conjecture-free pillars at maximum generality:

1. **Section 1 — `A_asym`-Dominated Bilateral Transshipment, Semicomplete Median-Order Closure,
   Bang-Jensen–Huang Quasi-Transitive Modular Decomposition, Lexicographic Prime Reduction,
   `Δ±(A_asym) ≤ 1` Closure, Digon-Symmetrization Separation, & Residual Endomorphism:**
   - `AsymDomTransshipment`, `AsymDomHallFlowCert`,
     `asymDomHallFlowCert_implies_asymDomTransshipment`, `asymDomHallFlowCert_transpose_duality`,
     and `asymDomTransshipment_implies_qStepExpansion` (all `q ≥ 2`).
   - `medianOrder_interval_asymmetry`, `semicomplete_asymDomHallFlowCert_singleVertex`, and
     `semicomplete_asymDomTransshipment` (all finite semicomplete reflexive relations with
     arbitrary digons and all `w ≥ 0`).
   - `asymDomTransshipment_of_asymOutClosed`, `asymDomHallFlowCert_lexProduct`,
     `asymDomTransshipment_of_lexProduct`, `indepBlowup_preserves_girth`, and
     `unweighted_iff_realWeighted_oriented_and_asymDom`.
   - Bang-Jensen–Huang modular decomposition (`esymComp_isModule`,
     `esymQuotient_isSemicomplete`, `stronglyConnected_quasiTransitive_esym_disconnected`) and
     unconditional closure `quasiTransitive_asymDomTransshipment`.
   - `maxOutDeg_asym_le_one_asymDomTransshipment` &
     `maxInDeg_asym_le_one_asymDomTransshipment`.
   - `n4_digonSym_polytope_disjoint` & `allReflexive_residual_endomorphism_isExtPair`.

2. **Section 2 — Tournament Bilateral Closures (`δ^+ ≤ 4`, `|V| ≤ 10`, Locally Out-Sink / Locally
   Transitive), `F_good / F_bad` Girth-`≥ 5`, & Regular-Tournament Product-Block AM-GM:**
   - `minOutDeg_arcCount_lowerBound`, `minOutDeg_le_four_singleVertex_T1_transshipment`, and
     `all_unweighted_tournaments_card_le_ten_transshipment`.
   - `sinkArcCycle_weighted_transshipment`, `locallyTransitive_implies_locallyOutSink`, and
     `locallyOutSink_and_locallyTransitive_weighted_transshipment`.
   - `fBad_girth_ge_five`, `regular_tournament_fBad_degree_bounds`, and
     `regular_tournament_productBlock_amgm`.

3. **Section 3 — Self-Dual Supply-Demand Balance, Unconditional SCC-Isolation, & Exact
   Transpose-Weight Duality for Three-Shell Concave Payoffs:**
   - `selfDual_supply_eq_demand`, `scc_isolation_of_selfDual_binary`, and
     `scc_isolation_of_selfDual_transshipment` (for all reflexive `A` and all `w > 0`,
     `w / W` self-duality forces zero arcs from `V \ S` into every out-closed `S`).
   - `shell_bijection_transpose`, `statementM_transpose_sum_eq`, and
     `statementM_transpose_duality`.

4. **Section 4 — Skew-Cauchy Operator Lyapunov Identity & Rank-1 Regular-Tournament Sylvester
   Elimination:**
   - `skewCauchy_sylvester_lyapunov_identity`: over any field `K` and any distinct vertex parameters
     `α : V → K`, for `E_{u, v} = 1_{A°}(u, v) / (α u - α v)` and reversed coupled Sylvester
     operator `(Φ_E X) a b = (E X + X E) b a`, proves the exact Lyapunov identity
     `(α a - α b) * Φ_E X a b + Φ_E (commDiag α X) a b = - Φ_{A°} X a b` and quadratic isotropy
     `tr(X (A° X + X A°)) = 0` on `ker Φ_E`.
   - `regular_tournament_exists_rankOneFree_sylvester_poly` &
     `regular_tournament_no_rankOne_sylvester_kernel`: combining
     `regular_tournament_productBlock_amgm` with Hall's Marriage Theorem and Edmonds' Lemma proves
     unconditionally for every `k`-regular tournament and every infinite field `K` that a nonempty
     Zariski-open set of arc-supported operators `(E, F)` has zero nonzero rank-1 matrices in
     `ker Φ_{E, F}` (and `ker Φ_{E, E}`).
-/

namespace DATG.Core.DirectedModularAndSemicomplete

open Finset
open scoped BigOperators Matrix Classical
open DATG.Core.AsymmetricBCCTAndKemperman

/-! ## Section 1: `A_asym`-Dominated Bilateral Transshipment, Semicomplete Median-Order Closure,
Quasi-Transitive Modular Decomposition, Lexicographic Prime Reduction, & `Δ±(A_asym) ≤ 1` Closure -/

section Section1AsymDomAndModular

/-- Strict asymmetric part `A_asym(u, v) ↔ A u v ∧ ¬ A v u` of a binary relation `A`. -/
def asymRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  A u v ∧ ¬ A v u

/-- Canonical compatible asymmetric closure `B_0(A) = Δ ∪ E_asym(A)`. -/
def b0Rel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ asymRel A u v

/-- Reflexive relation `B_0(A) = Δ ∪ E_asym(A)` built from `A`. -/
def b0ReflRel {V : Type*} (A : ReflRel V) : ReflRel V where
  rel := b0Rel A.rel
  refl _ := Or.inl rfl

/-- Digon relation `D_2(A) = {(u, v) | u ≠ v ∧ A u v ∧ A v u}`. -/
def digonRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ A u v ∧ A v u

/-- Symmetric non-edge relation `E_sym(A) = {(u, v) | u ≠ v ∧ ¬ A u v ∧ ¬ A v u}`. -/
def esymRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ A u v ∧ ¬ A v u

/-- Admissible `A_asym`-dominated fractional test vector: `z ∈ [0, 1]` and
`z ≡ 1` on `E_asym(A)`. -/
def IsAsymDomZ {V : Type*} (A : ReflRel V) (z : V × V → ℝ) : Prop :=
  (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) ∧ ∀ u v : V, asymRel A.rel u v → z (u, v) = 1

/-- The `A_asym`-dominated bilateral transshipment property for `(A, w)`: every
`z ∈ [0, 1]^{V×V}` satisfying `z|_{E_asym(A)} ≡ 1` has a vertex with nonpositive
`transshipmentRow` payoff. -/
def AsymDomTransshipment {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, IsAsymDomZ A z → ∃ i : V, transshipmentRow A w z i ≤ 0

/-- Set of asymmetric arcs `E_asym(A) = {(u, v) | A u v ∧ ¬ A v u}`. -/
noncomputable def asymArcs {V : Type*} [Fintype V] (A : ReflRel V) : Finset (V × V) :=
  open Classical in (Finset.univ ×ˢ Finset.univ).filter fun e => asymRel A.rel e.1 e.2

/-- Asymmetric out-neighborhood `N^+_asym(i) = {j | A i j ∧ ¬ A j i}` of vertex `i`. -/
noncomputable def asymOut {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => asymRel A.rel i j

/-- Asymmetric in-neighborhood `N^-_asym(i) = {j | A j i ∧ ¬ A i j}` of vertex `i`. -/
noncomputable def asymIn {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => asymRel A.rel j i

/-- Set of symmetric non-edges `E_sym(A) = {(u, v) | u ≠ v ∧ ¬ A u v ∧ ¬ A v u}`. -/
noncomputable def symNonEdges {V : Type*} [Fintype V] (A : ReflRel V) : Finset (V × V) :=
  open Classical in (Finset.univ ×ˢ Finset.univ).filter fun e => esymRel A.rel e.1 e.2

/-- Symmetric non-edge neighbors of vertex `i`: `{j | j ≠ i ∧ ¬ A i j ∧ ¬ A j i}`. -/
noncomputable def symNonEdgesAt {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => esymRel A.rel i j

/-- Symmetric covering edge neighborhood `Γ^{sym}_{i, k} = Γ^A_{i, k} ∩ E_sym(A)`. -/
noncomputable def symGamma {V : Type*} [Fintype V] (A : ReflRel V) (i k : V) : Finset (V × V) :=
  open Classical in (coveringGamma A i k).filter fun e => ¬ A.rel e.1 e.2

/-- Predicate that non-arc `(i, k)` is covered by at least one asymmetric arc in `Γ^A_{i, k}`. -/
def IsAsymCovered {V : Type*} [Fintype V] (A : ReflRel V) (i k : V) : Prop :=
  ¬ A.rel i k ∧ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2

/-- Asymmetric-covered non-arcs `C_asym(A) = {(i, k) ∈ N_non(A) | Γ^A_{i, k} ∩ E_asym(A) ≠ ∅}`. -/
noncomputable def asymCoveredNonArcs {V : Type*} [Fintype V] (A : ReflRel V) : Finset (V × V) :=
  open Classical in (nonArcs A).filter fun ik => ∃ e ∈ coveringGamma A ik.1 ik.2, asymRel A.rel e.1 e.2

/-- Asymmetric-covered non-arcs out of vertex `i`: `C_asym(i)`. -/
noncomputable def asymCoveredAt {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun k => IsAsymCovered A i k

/-- Asymmetric-uncovered non-arcs `U_asym(A) = N_non(A) \ C_asym(A)`. -/
noncomputable def asymUncoveredNonArcs {V : Type*} [Fintype V] (A : ReflRel V) : Finset (V × V) :=
  open Classical in
  (nonArcs A).filter fun ik => ¬ ∃ e ∈ coveringGamma A ik.1 ik.2, asymRel A.rel e.1 e.2

/-- Asymmetric-uncovered non-arcs out of vertex `i`: `U_asym(i)`. -/
noncomputable def asymUncoveredAt {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun k => ¬ A.rel i k ∧ ¬ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2

/-- Exact dual certificate `AsymDomHallFlowCert(A, w, p) = (f, u)` with `(S_sym)`, `(D_sym)`,
and Global Asymmetric-Pool Balance `(Pool)`. -/
structure AsymDomHallFlowCert {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative flow from uncovered non-arc `(i, k) ∈ U_asym(A)` to `e ∈ Γ^{sym}_{i, k}`. -/
  f : (V × V) → (V × V) → ℝ
  /-- Nonnegative overflow drawn from the global asymmetric pool onto `e ∈ E_sym(A)`. -/
  u : (V × V) → ℝ
  /-- Nonnegativity of `f`. -/
  f_nonneg : ∀ ik e : V × V, 0 ≤ f ik e
  /-- Nonnegativity of `u`. -/
  u_nonneg : ∀ e : V × V, 0 ≤ u e
  /-- `(S_sym)` — Supply bound at every uncovered non-arc `(i, k) ∈ U_asym(A)`. -/
  supply_sym_le : ∀ i k : V, (i, k) ∈ asymUncoveredNonArcs A →
    ∑ e ∈ symGamma A i k, f (i, k) e ≤ p i * w k
  /-- `(D_sym)` — Demand plus overflow satisfaction at every symmetric non-edge `(a, b) ∈ E_sym`. -/
  demand_sym_ge : ∀ a b : V, (a, b) ∈ symNonEdges A →
    p a * w b ≤ u (a, b) +
      ∑ ik ∈ (asymUncoveredNonArcs A).filter (fun ik => (a, b) ∈ symGamma A ik.1 ik.2),
        f ik (a, b)
  /-- `(Pool)` — Global asymmetric-pool balance. -/
  pool_le :
    (∑ e ∈ asymArcs A, p e.1 * w e.2) + (∑ e ∈ symNonEdges A, u e) ≤
      ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2

private lemma mem_compatEdges {V : Type*} [Fintype V]
    (A : ReflRel V) (i j : V) :
    j ∈ compatEdges A i ↔ j ≠ i ∧ ¬ A.rel j i := by
  classical simp [compatEdges]

private lemma mem_nonArcs {V : Type*} [Fintype V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ nonArcs A ↔ ¬ A.rel ik.1 ik.2 := by
  classical simp [nonArcs]

private lemma mem_coveringGamma {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ coveringGamma A i k ↔
      e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 ∧ ((A.rel i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A.rel e.2 k)) := by
  classical simp [coveringGamma]

private lemma mem_strictOut {V : Type*} [Fintype V]
    (A : ReflRel V) (i j : V) :
    j ∈ strictOut A i ↔ j ≠ i ∧ A.rel i j := by
  classical simp [strictOut]

private lemma mem_asymArcs {V : Type*} [Fintype V]
    (A : ReflRel V) (e : V × V) :
    e ∈ asymArcs A ↔ asymRel A.rel e.1 e.2 := by
  classical simp [asymArcs]

private lemma mem_asymOut {V : Type*} [Fintype V]
    (A : ReflRel V) (i j : V) :
    j ∈ asymOut A i ↔ asymRel A.rel i j := by
  classical simp [asymOut]

private lemma mem_asymIn {V : Type*} [Fintype V]
    (A : ReflRel V) (i j : V) :
    j ∈ asymIn A i ↔ asymRel A.rel j i := by
  classical simp [asymIn]

private lemma mem_symNonEdges {V : Type*} [Fintype V]
    (A : ReflRel V) (e : V × V) :
    e ∈ symNonEdges A ↔ esymRel A.rel e.1 e.2 := by
  classical simp [symNonEdges]

private lemma mem_symNonEdgesAt {V : Type*} [Fintype V]
    (A : ReflRel V) (i j : V) :
    j ∈ symNonEdgesAt A i ↔ esymRel A.rel i j := by
  classical simp [symNonEdgesAt]

private lemma mem_symGamma {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ symGamma A i k ↔ e ∈ coveringGamma A i k ∧ ¬ A.rel e.1 e.2 := by
  classical simp [symGamma]

private lemma mem_asymCoveredNonArcs {V : Type*} [Fintype V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymCoveredNonArcs A ↔
      ¬ A.rel ik.1 ik.2 ∧ ∃ e ∈ coveringGamma A ik.1 ik.2, asymRel A.rel e.1 e.2 := by
  classical simp [asymCoveredNonArcs, mem_nonArcs]

private lemma mem_asymCoveredAt {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) :
    k ∈ asymCoveredAt A i ↔ IsAsymCovered A i k := by
  classical simp [asymCoveredAt]

private lemma mem_asymUncoveredNonArcs {V : Type*} [Fintype V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymUncoveredNonArcs A ↔
      ¬ A.rel ik.1 ik.2 ∧ ¬ ∃ e ∈ coveringGamma A ik.1 ik.2, asymRel A.rel e.1 e.2 := by
  classical simp [asymUncoveredNonArcs, mem_nonArcs]

private lemma mem_asymUncoveredAt {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) :
    k ∈ asymUncoveredAt A i ↔
      ¬ A.rel i k ∧ ¬ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2 := by
  classical simp [asymUncoveredAt]

private lemma nonneg_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} (hz : ∀ e, 0 ≤ z e) :
    0 ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  by_cases hne : s.Nonempty
  · rw [dite_eq_left hne]
    obtain ⟨e, he⟩ := hne
    exact le_trans (hz e) (Finset.le_sup' z he)
  · rw [dite_eq_right hne]

private lemma le_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} {e : α} (he : e ∈ s) :
    z e ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  have hne : s.Nonempty := ⟨e, he⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' z he

private lemma relPow_zero_eq {V : Type*} (A : ReflRel V) : relPow A 0 = ReflRel.id := rfl

private lemma relPow_one_eq {V : Type*} (A : ReflRel V) : relPow A 1 = A := by
  ext u v
  simp [relPow, relComp, ReflRel.id]

private lemma relPow_mono_le {V : Type*} (A : ReflRel V) {a b : ℕ} (hab : a ≤ b) :
    RelSub (relPow A a) (relPow A b) := by
  induction hab with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun u v huv => ⟨v, ih u v huv, A.refl v⟩

private lemma relPow_add_eq {V : Type*} (A : ReflRel V) (a b : ℕ) :
    relComp (relPow A a) (relPow A b) = relPow A (a + b) := by
  induction b with
  | zero =>
    ext u v
    simp [relPow, relComp, ReflRel.id]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    ext u v
    simp only [relPow, ← ih, relComp]
    constructor
    · rintro ⟨x, hux, y, hxy, hyv⟩
      exact ⟨y, ⟨x, hux, hxy⟩, hyv⟩
    · rintro ⟨y, ⟨x, hux, hxy⟩, hyv⟩
      exact ⟨x, hux, y, hxy, hyv⟩

private lemma shell_one_eq_strictOut {V : Type*} [Fintype V] (A : ReflRel V) (i : V) :
    shell A 1 i = strictOut A i := by
  classical
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add,
    relPow_one_eq, relPow_zero_eq, ReflRel.id]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

private lemma sum_shells_eq_strictOut {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (i : V) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ j ∈ shell A 1 i, w j) +
        (∑ r : Fin (k - 1), ∑ u ∈ shell A (r.1 + 2) i, w u) =
      ∑ u ∈ strictOut (relPow A k) i, w u
  | 0, h => by omega
  | 1, _ => by
    have h0 : ∑ r : Fin (1 - 1), ∑ u ∈ shell A (r.1 + 2) i, w u = 0 :=
      Finset.sum_eq_zero fun r _ => Fin.elim0 r
    rw [h0, add_zero, shell_one_eq_strictOut, relPow_one_eq]
  | k + 2, _ => by
    classical
    have ih := sum_shells_eq_strictOut A w i (k + 1) (by omega)
    have hsplit :
        ∑ r : Fin (k + 1), ∑ u ∈ shell A (r.1 + 2) i, w u =
          (∑ r : Fin k, ∑ u ∈ shell A (r.1 + 2) i, w u) + ∑ u ∈ shell A (k + 2) i, w u := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hstep :
        ∑ u ∈ strictOut (relPow A (k + 2)) i, w u =
          (∑ u ∈ strictOut (relPow A (k + 1)) i, w u) + ∑ u ∈ shell A (k + 2) i, w u := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : (relPow A (k + 1)).rel i u
      · have h2 : (relPow A (k + 2)).rel i u := ⟨u, h1, A.refl u⟩
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ (relPow A (k + 1)).refl i)
        by_cases h2 : (relPow A (k + 2)).rel i u <;> simp [h1, h2, hui]
    have hsub1 : k + 2 - 1 = k + 1 := rfl
    have hsub2 : k + 1 - 1 = k := rfl
    rw [hsub1, hsplit]
    rw [hsub2] at ih
    linarith


/-- Exact relational characterization of `C_asym`: `(i, k)` is asymmetric-covered iff
`(i, k) ∈ ((A · B_0) ∪ (B_0 · A)) \ A` where `B_0 = Δ ∪ E_asym(A)`. -/
theorem isAsymCovered_iff_b0 {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) :
    IsAsymCovered A i k ↔
      ¬ A.rel i k ∧
        ((∃ x : V, A.rel i x ∧ b0Rel A.rel x k) ∨ (∃ x : V, b0Rel A.rel i x ∧ A.rel x k)) := by
  classical
  constructor
  · rintro ⟨hnik, ⟨a, b⟩, he, hab⟩
    simp only [coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
    refine ⟨hnik, ?_⟩
    rcases he.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨a, h1, Or.inr hab⟩
    · exact Or.inr ⟨b, Or.inr hab, h2⟩
  · rintro ⟨hnik, ⟨x, hix, hxk⟩ | ⟨x, hix, hxk⟩⟩
    · rcases hxk with rfl | hxk_asym
      · exact False.elim (hnik hix)
      · refine ⟨hnik, (x, k), ?_, hxk_asym⟩
        have hxk_ne : x ≠ k := fun h => hxk_asym.2 (h ▸ A.refl k)
        simp [coveringGamma, hxk_ne, hxk_asym.2, hix]
    · rcases hix with rfl | hix_asym
      · exact False.elim (hnik hxk)
      · refine ⟨hnik, (i, x), ?_, hix_asym⟩
        have hix_ne : i ≠ x := fun h => hix_asym.2 (h ▸ A.refl i)
        simp [coveringGamma, hix_ne, hix_asym.2, hxk]


private lemma symGamma_eq_coveringGamma_of_uncovered {V : Type*} [Fintype V]
    (A : ReflRel V) {i k : V} (hunc : ¬ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2) :
    symGamma A i k = coveringGamma A i k := by
  classical
  ext e
  simp only [symGamma, Finset.mem_filter, and_iff_left_iff_imp]
  intro he hAe
  have hrev : ¬ A.rel e.2 e.1 := (Finset.mem_filter.mp he).2.2.1
  exact hunc ⟨e, he, hAe, hrev⟩

/-- **Theorem 1 (Lemma 1.1 — Exact Simplified Payoff Formula, `transshipmentRow_asymDom_eq`):**
For every reflexive `A`, every `w : V → ℝ`, and every `z` with `IsAsymDomZ A z`, digons
cancel identically and `transshipmentRow` simplifies to the exact `C_asym / U_asym / E_sym` form. -/
theorem transshipmentRow_asymDom_eq {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) {z : V × V → ℝ} (hz : IsAsymDomZ A z) (i : V) :
    transshipmentRow A w z i =
      (∑ j ∈ asymOut A i, w j) - (∑ k ∈ asymCoveredAt A i, w k) +
      (∑ j ∈ symNonEdgesAt A i, w j * z (i, j)) -
      ∑ k ∈ asymUncoveredAt A i,
        w k * (if h : (symGamma A i k).Nonempty then (symGamma A i k).sup' h z else 0) := by
  classical
  have hpos :
      ∑ j ∈ compatEdges A i, w j * z (i, j) =
        (∑ j ∈ asymOut A i, w j) + ∑ j ∈ symNonEdgesAt A i, w j * z (i, j) := by
    have hsplit :
        ∑ j ∈ compatEdges A i, w j * z (i, j) =
          (∑ j ∈ (compatEdges A i).filter (fun j => A.rel i j), w j * z (i, j)) +
            ∑ j ∈ (compatEdges A i).filter (fun j => ¬ A.rel i j), w j * z (i, j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · have heq : (compatEdges A i).filter (fun j => A.rel i j) = asymOut A i := by
        ext j
        simp only [Finset.mem_filter, mem_compatEdges, mem_asymOut, asymRel]
        constructor
        · rintro ⟨⟨_, hnji⟩, hij⟩
          exact ⟨hij, hnji⟩
        · rintro ⟨hij, hnji⟩
          exact ⟨⟨fun h => hnji (h ▸ A.refl i), hnji⟩, hij⟩
      rw [heq]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hasym : asymRel A.rel i j := (mem_asymOut A i j).mp hj
      rw [hz.2 i j hasym, mul_one]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, mem_compatEdges, mem_symNonEdgesAt, esymRel]
      constructor
      · rintro ⟨⟨hji, hnji⟩, hnij⟩
        exact ⟨hji.symm, hnij, hnji⟩
      · rintro ⟨hij, hnij, hnji⟩
        exact ⟨⟨hij.symm, hnji⟩, hnij⟩
  have hneg :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0) =
        (∑ k ∈ asymCoveredAt A i, w k) +
          ∑ k ∈ asymUncoveredAt A i,
            w k * (if h : (symGamma A i k).Nonempty then
              (symGamma A i k).sup' h z else 0) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k => ¬ A.rel i k))
      (fun k => ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2)
      (fun k => w k * (if h : (coveringGamma A i k).Nonempty then
        (coveringGamma A i k).sup' h z else 0))).symm
    rw [hsplit]
    congr 1
    · have heq :
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter
            (fun k => ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2) =
          asymCoveredAt A i := by
        ext k
        simp [asymCoveredAt, IsAsymCovered]
      rw [heq]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      obtain ⟨_, e₀, he₀, hasym⟩ := (Finset.mem_filter.mp hk).2
      have hne : (coveringGamma A i k).Nonempty := ⟨e₀, he₀⟩
      have hsup_eq : (coveringGamma A i k).sup' hne z = 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le hne _ (fun e _ => (hz.1 e).2)
        · rw [← hz.2 e₀.1 e₀.2 hasym]
          exact Finset.le_sup' z he₀
      rw [dite_eq_left hne, hsup_eq, mul_one]
    · have heq :
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter
            (fun k => ¬ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2) =
          asymUncoveredAt A i := by
        ext k
        simp [asymUncoveredAt]
      rw [heq]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hunc := (Finset.mem_filter.mp hk).2.2
      rw [symGamma_eq_coveringGamma_of_uncovered A hunc]
  simp only [transshipmentRow]
  rw [hpos, hneg]
  ring


private lemma transshipmentRow_congr_compat {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) {z₁ z₂ : V × V → ℝ}
    (heq : ∀ e : V × V, e.1 ≠ e.2 → ¬ A.rel e.2 e.1 → z₁ e = z₂ e) (i : V) :
    transshipmentRow A w z₁ i = transshipmentRow A w z₂ i := by
  classical
  simp only [transshipmentRow]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    obtain ⟨hji, hnji⟩ := (Finset.mem_filter.mp hj).2
    rw [heq (i, j) hji.symm hnji]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    by_cases hne : (coveringGamma A i k).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
      refine Finset.sup'_congr hne rfl (fun e he => ?_)
      obtain ⟨hne_e, hrev, _⟩ := (Finset.mem_filter.mp he).2
      exact heq e hne_e hrev
    · rw [dite_eq_right hne, dite_eq_right hne]

/-- **Theorem 1 (Lemma 1.2 — 1-Homogeneous Cone Equivalence, `asymDomTransshipment_iff_homogCone`):**
`AsymDomTransshipment` holds iff every nonnegative `z` that is constant `M ≥ 0` on `E_asym(A)` and
bounded by `M` on `E_sym(A)` has a vertex with `transshipmentRow ≤ 0`. -/
theorem asymDomTransshipment_iff_homogCone {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) :
    AsymDomTransshipment A w ↔
      ∀ (z : V × V → ℝ) (M : ℝ), 0 ≤ M → (∀ e : V × V, 0 ≤ z e) →
        (∀ u v : V, asymRel A.rel u v → z (u, v) = M) →
        (∀ e ∈ symNonEdges A, z e ≤ M) →
        ∃ i : V, transshipmentRow A w z i ≤ 0 := by
  classical
  constructor
  · intro hA z M hM hz_nn hz_asym hz_sym
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · refine ⟨Classical.arbitrary V, ?_⟩
      have hzero : ∀ e : V × V, e.1 ≠ e.2 → ¬ A.rel e.2 e.1 → z e = 0 := by
        intro e hne hrev
        by_cases hfwd : A.rel e.1 e.2
        · exact hz_asym e.1 e.2 ⟨hfwd, hrev⟩
        · have hmem : e ∈ symNonEdges A := (mem_symNonEdges A e).mpr ⟨hne, hfwd, hrev⟩
          exact le_antisymm (hz_sym e hmem) (hz_nn e)
      rw [transshipmentRow_congr_compat A w hzero]
      have h0 : transshipmentRow A w (fun _ => (0 : ℝ)) (Classical.arbitrary V) = 0 := by
        have h := transshipmentRow_homog A w (fun _ => (0 : ℝ)) (Classical.arbitrary V) le_rfl
        simpa using h
      rw [h0]
    · let z' : V × V → ℝ := fun e => min (z e / M) 1
      have hz' : IsAsymDomZ A z' := by
        refine ⟨fun e => ⟨le_min (div_nonneg (hz_nn e) hM_pos.le) zero_le_one, min_le_right _ _⟩,
          fun u v huv => ?_⟩
        simp only [z', hz_asym u v huv, div_self hM_pos.ne', min_self]
      obtain ⟨i, hi⟩ := hA z' hz'
      refine ⟨i, ?_⟩
      have hmatch : ∀ e : V × V, e.1 ≠ e.2 → ¬ A.rel e.2 e.1 → z e = M * z' e := by
        intro e hne hrev
        by_cases hfwd : A.rel e.1 e.2
        · rw [hz_asym e.1 e.2 ⟨hfwd, hrev⟩, hz'.2 e.1 e.2 ⟨hfwd, hrev⟩, mul_one]
        · have hmem : e ∈ symNonEdges A := (mem_symNonEdges A e).mpr ⟨hne, hfwd, hrev⟩
          have hdiv_le : z e / M ≤ 1 := (div_le_one hM_pos).mpr (hz_sym e hmem)
          simp only [z', min_eq_left hdiv_le]
          exact (mul_div_cancel₀ (z e) hM_pos.ne').symm
      rw [transshipmentRow_congr_compat A w hmatch, transshipmentRow_homog A w z' i hM_pos.le]
      exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le hi
  · intro hcone z hz
    exact hcone z 1 zero_le_one (fun e => (hz.1 e).1) hz.2 (fun e _ => (hz.1 e).2)

/-- **Theorem 1.3 (Zero-LP Algebraic Sufficiency, Weighted Sum Form):**
For any `AsymDomHallFlowCert A w p` and any admissible `z` (`IsAsymDomZ A z`), the
`p`-weighted sum of `transshipmentRow` is `≤ 0`. -/
theorem asymDomHallFlowCert_implies_weighted_sum_le_zero {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) (cert : AsymDomHallFlowCert A w p)
    {z : V × V → ℝ} (hz : IsAsymDomZ A z) :
    ∑ i : V, p i * transshipmentRow A w z i ≤ 0 := by
  classical
  let M : V → V → ℝ := fun i k =>
    if h : (symGamma A i k).Nonempty then (symGamma A i k).sup' h z else 0
  have h_expand :
      ∑ i : V, p i * transshipmentRow A w z i =
        (∑ e ∈ asymArcs A, p e.1 * w e.2) -
        (∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2) +
        (∑ e ∈ symNonEdges A, (p e.1 * w e.2) * z e) -
        (∑ ik ∈ asymUncoveredNonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2) := by
    have h1 :
        ∑ i : V, p i * (∑ j ∈ asymOut A i, w j) = ∑ e ∈ asymArcs A, p e.1 * w e.2 := by
      calc
        ∑ i : V, p i * (∑ j ∈ asymOut A i, w j)
            = ∑ i : V, ∑ j : V, if asymRel A.rel i j then p i * w j else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymOut, Finset.sum_filter]
        _ = ∑ e ∈ asymArcs A, p e.1 * w e.2 := by
          rw [asymArcs, Finset.sum_filter, Finset.sum_product]
    have h2 :
        ∑ i : V, p i * (∑ k ∈ asymCoveredAt A i, w k) =
          ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2 := by
      calc
        ∑ i : V, p i * (∑ k ∈ asymCoveredAt A i, w k)
            = ∑ i : V, ∑ k : V, if IsAsymCovered A i k then p i * w k else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymCoveredAt, Finset.sum_filter]
        _ = ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2 := by
          rw [asymCoveredNonArcs, nonArcs, Finset.filter_filter, Finset.sum_filter,
            Finset.sum_product]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          by_cases h : IsAsymCovered A i k <;> simp [IsAsymCovered] at h ⊢
    have h3 :
        ∑ i : V, p i * (∑ j ∈ symNonEdgesAt A i, w j * z (i, j)) =
          ∑ e ∈ symNonEdges A, (p e.1 * w e.2) * z e := by
      calc
        ∑ i : V, p i * (∑ j ∈ symNonEdgesAt A i, w j * z (i, j))
            = ∑ i : V, ∑ j : V, if esymRel A.rel i j then (p i * w j) * z (i, j) else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, symNonEdgesAt, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
        _ = ∑ e ∈ symNonEdges A, (p e.1 * w e.2) * z e := by
          rw [symNonEdges, Finset.sum_filter, Finset.sum_product]
    have h4 :
        ∑ i : V, p i * (∑ k ∈ asymUncoveredAt A i, w k * M i k) =
          ∑ ik ∈ asymUncoveredNonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
      calc
        ∑ i : V, p i * (∑ k ∈ asymUncoveredAt A i, w k * M i k)
            = ∑ i : V, ∑ k : V,
                if ¬ A.rel i k ∧ ¬ ∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2 then
                  (p i * w k) * M i k
                else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymUncoveredAt, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
        _ = ∑ ik ∈ asymUncoveredNonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
          rw [asymUncoveredNonArcs, nonArcs, Finset.filter_filter, Finset.sum_filter,
            Finset.sum_product]
    have hrow :
        ∑ i : V, p i * transshipmentRow A w z i =
          (∑ i : V, p i * (∑ j ∈ asymOut A i, w j)) -
          (∑ i : V, p i * (∑ k ∈ asymCoveredAt A i, w k)) +
          (∑ i : V, p i * (∑ j ∈ symNonEdgesAt A i, w j * z (i, j))) -
          (∑ i : V, p i * (∑ k ∈ asymUncoveredAt A i, w k * M i k)) := by
      simp only [transshipmentRow_asymDom_eq A w hz, M, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [hrow, h1, h2, h3, h4]
  have h_dem :
      ∑ e ∈ symNonEdges A, (p e.1 * w e.2) * z e ≤
        (∑ e ∈ symNonEdges A, cert.u e) +
          ∑ ik ∈ asymUncoveredNonArcs A, ∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e * z e := by
    calc
      ∑ e ∈ symNonEdges A, (p e.1 * w e.2) * z e
          ≤ ∑ e ∈ symNonEdges A,
              (cert.u e +
                ∑ ik ∈ (asymUncoveredNonArcs A).filter (fun ik => e ∈ symGamma A ik.1 ik.2),
                  cert.f ik e) * z e := by
        refine Finset.sum_le_sum (fun e he => ?_)
        rcases e with ⟨a, b⟩
        exact mul_le_mul_of_nonneg_right (cert.demand_sym_ge a b he) (hz.1 (a, b)).1
      _ = (∑ e ∈ symNonEdges A, cert.u e * z e) +
            ∑ e ∈ symNonEdges A,
              ∑ ik ∈ (asymUncoveredNonArcs A).filter (fun ik => e ∈ symGamma A ik.1 ik.2),
                cert.f ik e * z e := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (∑ e ∈ symNonEdges A, cert.u e) +
            ∑ e ∈ symNonEdges A,
              ∑ ik ∈ asymUncoveredNonArcs A,
                if e ∈ symGamma A ik.1 ik.2 then cert.f ik e * z e else 0 := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum (fun e _ => ?_)
          simpa using mul_le_mul_of_nonneg_left (hz.1 e).2 (cert.u_nonneg e)
        · refine le_of_eq (Finset.sum_congr rfl (fun e _ => Finset.sum_filter _ _))
      _ = (∑ e ∈ symNonEdges A, cert.u e) +
            ∑ ik ∈ asymUncoveredNonArcs A,
              ∑ e ∈ symNonEdges A,
                if e ∈ symGamma A ik.1 ik.2 then cert.f ik e * z e else 0 := by
        rw [Finset.sum_comm]
      _ = (∑ e ∈ symNonEdges A, cert.u e) +
            ∑ ik ∈ asymUncoveredNonArcs A,
              ∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e * z e := by
        congr 1
        refine Finset.sum_congr rfl (fun ik _ => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, mem_symNonEdges, mem_symGamma, mem_coveringGamma, esymRel]
        tauto
  have h_sup :
      ∑ ik ∈ asymUncoveredNonArcs A, ∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e * z e ≤
        ∑ ik ∈ asymUncoveredNonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    refine Finset.sum_le_sum (fun ik hik => ?_)
    calc
      ∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e * z e
          ≤ ∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e * M ik.1 ik.2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        exact mul_le_mul_of_nonneg_left (le_dite_sup' he) (cert.f_nonneg ik e)
      _ = (∑ e ∈ symGamma A ik.1 ik.2, cert.f ik e) * M ik.1 ik.2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (p ik.1 * w ik.2) * M ik.1 ik.2 :=
        mul_le_mul_of_nonneg_right (cert.supply_sym_le ik.1 ik.2 hik)
          (nonneg_dite_sup' (fun e => (hz.1 e).1))
  have hpool := cert.pool_le
  linarith

/-- **Theorem 1.3 (`asymDomHallFlowCert_implies_asymDomTransshipment`):**
Any `AsymDomHallFlowCert A w p` with `p ≥ 0` and `∑ i, p i > 0` certifies
`AsymDomTransshipment A w`. -/
theorem asymDomHallFlowCert_implies_asymDomTransshipment {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ)
    (hp : ∀ i : V, 0 ≤ p i) (hp_pos : 0 < ∑ i : V, p i)
    (cert : AsymDomHallFlowCert A w p) :
    AsymDomTransshipment A w := by
  intro z hz
  have hsum : ∑ i : V, p i * transshipmentRow A w z i ≤ 0 :=
    asymDomHallFlowCert_implies_weighted_sum_le_zero A w p cert hz
  by_contra h
  push Not at h
  have hpos_ex : ∃ i₀ : V, 0 < p i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : V, p i = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hp i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_ex
  have hterm : 0 < p i₀ * transshipmentRow A w z i₀ := mul_pos hi₀ (h i₀)
  have hle : p i₀ * transshipmentRow A w z i₀ ≤ ∑ i : V, p i * transshipmentRow A w z i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i) (h i).le) (Finset.mem_univ i₀)
  linarith

/-! ### Theorem 1.4: Exact Transpose-Weight Duality -/

private lemma mem_coveringGamma_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ coveringGamma A.transpose k i ↔ e.swap ∈ coveringGamma A i k := by
  simp only [mem_coveringGamma, ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩

private lemma mem_symGamma_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ symGamma A.transpose k i ↔ e.swap ∈ symGamma A i k := by
  simp only [mem_symGamma, mem_coveringGamma_transpose_iff]
  rfl

private lemma asymCovered_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) :
    (∃ e ∈ coveringGamma A.transpose k i, asymRel A.transpose.rel e.1 e.2) ↔
      (∃ e ∈ coveringGamma A i k, asymRel A.rel e.1 e.2) := by
  constructor
  · rintro ⟨e, he, hasym⟩
    exact ⟨e.swap, (mem_coveringGamma_transpose_iff A i k e).mp he, hasym⟩
  · rintro ⟨e, he, hasym⟩
    refine ⟨e.swap, (mem_coveringGamma_transpose_iff A i k e.swap).mpr (by simpa using he), hasym⟩

private lemma mem_asymUncoveredNonArcs_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymUncoveredNonArcs A.transpose ↔ ik.swap ∈ asymUncoveredNonArcs A := by
  rw [mem_asymUncoveredNonArcs, mem_asymUncoveredNonArcs, Prod.fst_swap, Prod.snd_swap,
    asymCovered_transpose_iff A ik.2 ik.1]
  rfl

private lemma mem_asymCoveredNonArcs_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymCoveredNonArcs A.transpose ↔ ik.swap ∈ asymCoveredNonArcs A := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, Prod.fst_swap, Prod.snd_swap,
    asymCovered_transpose_iff A ik.2 ik.1]
  rfl

private def asymDomHallFlowCertTransposeMap {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) (cert : AsymDomHallFlowCert A w p) :
    AsymDomHallFlowCert A.transpose p w where
  f ik e := cert.f ik.swap e.swap
  u e := cert.u e.swap
  f_nonneg ik e := cert.f_nonneg ik.swap e.swap
  u_nonneg e := cert.u_nonneg e.swap
  supply_sym_le k i hki := by
    classical
    have hik : (i, k) ∈ asymUncoveredNonArcs A :=
      (mem_asymUncoveredNonArcs_transpose_iff A (k, i)).mp hki
    have hsum :
        ∑ e ∈ symGamma A.transpose k i, cert.f (k, i).swap e.swap =
          ∑ e ∈ symGamma A i k, cert.f (i, k) e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        exact mem_symGamma_transpose_iff A i k e
      · intro _ _
        rfl
    rw [hsum, mul_comm]
    exact cert.supply_sym_le i k hik
  demand_sym_ge b a hba := by
    classical
    have hab : (a, b) ∈ symNonEdges A := by
      rw [mem_symNonEdges] at hba ⊢
      exact ⟨hba.1.symm, hba.2.1, hba.2.2⟩
    have hsum :
        ∑ ik ∈ (asymUncoveredNonArcs A.transpose).filter
            (fun ik => (b, a) ∈ symGamma A.transpose ik.1 ik.2),
          cert.f ik.swap (b, a).swap =
        ∑ ik ∈ (asymUncoveredNonArcs A).filter
            (fun ik => (a, b) ∈ symGamma A ik.1 ik.2),
          cert.f ik (a, b) := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro ik
        simp only [Finset.mem_filter, Equiv.prodComm_apply,
          mem_asymUncoveredNonArcs_transpose_iff]
        rw [mem_symGamma_transpose_iff A ik.2 ik.1 (b, a)]
        rfl
      · intro _ _
        rfl
    rw [hsum, mul_comm]
    exact cert.demand_sym_ge a b hab
  pool_le := by
    classical
    have h1 :
        ∑ e ∈ asymArcs A.transpose, w e.1 * p e.2 =
          ∑ e ∈ asymArcs A, p e.1 * w e.2 := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        simp only [mem_asymArcs, asymRel, ReflRel.transpose, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap]
      · intro e _
        simp [mul_comm]
    have h2 :
        ∑ e ∈ symNonEdges A.transpose, cert.u e.swap =
          ∑ e ∈ symNonEdges A, cert.u e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        simp only [mem_symNonEdges, esymRel, ReflRel.transpose, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap]
        tauto
      · intro _ _
        rfl
    have h3 :
        ∑ ik ∈ asymCoveredNonArcs A.transpose, w ik.1 * p ik.2 =
          ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2 := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro ik
        exact mem_asymCoveredNonArcs_transpose_iff A ik
      · intro ik _
        simp [mul_comm]
    rw [h1, h2, h3]
    exact cert.pool_le

/-- **Theorem 1.4 (Exact Transpose-Weight Duality, `asymDomHallFlowCert_transpose_duality`):**
For every finite reflexive relation `A` and every pair of weight vectors `(w, p)`, an
`AsymDomHallFlowCert` exists for `(A, w, p)` if and only if one exists for `(A.transpose, p, w)`. -/
theorem asymDomHallFlowCert_transpose_duality {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) :
    Nonempty (AsymDomHallFlowCert A w p) ↔ Nonempty (AsymDomHallFlowCert A.transpose p w) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨asymDomHallFlowCertTransposeMap A w p c⟩
  · rintro ⟨c⟩
    exact ⟨asymDomHallFlowCertTransposeMap A.transpose p w c⟩



/-! ### All-`q` (`q ≥ 2`) Expansion Reduction from `AsymDomTransshipment` -/

private lemma nestedChainZ_isAsymDomZ {V : Type*} (A : ReflRel V) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) :
    IsAsymDomZ A (nestedChainZ A q α) := by
  classical
  refine ⟨fun e => ?_, fun u v huv => ?_⟩
  · simp only [nestedChainZ]
    constructor
    · refine Finset.sum_nonneg fun r _ => mul_nonneg (hα_nonneg r) ?_
      split_ifs <;> norm_num
    · calc
        ∑ r : Fin (q - 1), α r * (if (relPow A (r.1 + 1)).rel e.1 e.2 then (1 : ℝ) else 0)
            ≤ ∑ r : Fin (q - 1), α r := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · simp
          · simp [hα_nonneg r]
        _ = 1 := hα_sum
  · simp only [nestedChainZ]
    have h1 : ∀ r : Fin (q - 1), (relPow A (r.1 + 1)).rel u v := fun r => by
      have hu : (relPow A 1).rel u v := by rw [relPow_one_eq]; exact huv.1
      exact relPow_mono_le A (by omega) u v hu
    calc
      ∑ r : Fin (q - 1), α r * (if (relPow A (r.1 + 1)).rel u v then (1 : ℝ) else 0)
          = ∑ r : Fin (q - 1), α r := by
        refine Finset.sum_congr rfl fun r _ => by simp [h1 r]
      _ = 1 := hα_sum

/-- Simplex-weighted all-`q` (`2 ≤ q`) shell expansion from `AsymDomTransshipment`. -/
theorem asymDomTransshipment_implies_simplexShellExpansion {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1)
    (hU : AsymDomTransshipment A w) :
    ∃ i : V,
      (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
  obtain ⟨i, hi⟩ := hU (nestedChainZ A q α) (nestedChainZ_isAsymDomZ A q α hα_nonneg hα_sum)
  rw [transshipmentRow_nested_chain_eq A hq hns w α hα_nonneg hα_sum i] at hi
  exact ⟨i, by linarith⟩

/-- **All-`q` Master Reduction (`asymDomTransshipment_implies_qStepExpansion`):**
For EVERY `q ≥ 2`, EVERY reflexive `A` satisfying `NoShortReturn q A`, and EVERY nonnegative
weight `w ≥ 0`, `AsymDomTransshipment A w` implies the simultaneous `q`-step shell, `q`-ball,
and global degree expansion inequalities at a single vertex `i`:
1. `((q - 1 : ℕ) : ℝ) * w(N_1(i)) ≤ ∑_{r : Fin (q - 1)} w(N_{r+2}(i))`;
2. `(q : ℝ) * w(A°(i)) ≤ w((A^q)°(i))`;
3. `w i + (q : ℝ) * w(A°(i)) ≤ ∑ u, w u`. -/
theorem asymDomTransshipment_implies_qStepExpansion {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hU : AsymDomTransshipment A w) :
    ∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u ∈ strictOut (relPow A q) i, w u) ∧
      (w i + (q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u : V, w u) := by
  classical
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := hqm1_pos.ne'
  let α : Fin (q - 1) → ℝ := fun _ => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
  have hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r := fun _ => by positivity
  have hα_sum : ∑ r : Fin (q - 1), α r = 1 := by
    simp [α, Fintype.card_fin, hqm1_ne]
  obtain ⟨i, hi⟩ :=
    asymDomTransshipment_implies_simplexShellExpansion A hq hns w α hα_nonneg hα_sum hU
  have hsum_eq :
      ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k =
        (1 / ((q - 1 : ℕ) : ℝ)) * ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k := by
    rw [Finset.mul_sum]
  rw [hsum_eq] at hi
  have hShell :
      ((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k := by
    have hmul := mul_le_mul_of_nonneg_left hi hqm1_pos.le
    field_simp [hqm1_ne] at hmul
    linarith
  have hq_cast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
    have : q = (q - 1) + 1 := by omega
    exact_mod_cast this
  have hshells := sum_shells_eq_strictOut A w i q (by omega)
  have hShell1 : ∑ j ∈ shell A 1 i, w j = ∑ j ∈ strictOut A i, w j := by
    rw [shell_one_eq_strictOut]
  have hBall :
      (q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u ∈ strictOut (relPow A q) i, w u := by
    rw [hq_cast, add_mul, one_mul, ← hShell1]
    linarith
  have hsub : strictOut (relPow A q) i ⊆ Finset.univ.erase i := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨((mem_strictOut (relPow A q) i u).mp hu).1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hShell, hBall, ?_⟩
  linarith

/-- Unweighted degree specialization of `asymDomTransshipment_implies_qStepExpansion`. -/
theorem asymDomTransshipment_implies_unweighted_qStepExpansion {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (hU : AsymDomTransshipment A (fun _ => (1 : ℝ))) :
    ∃ i : V, q * (strictOut A i).card ≤ Fintype.card V - 1 := by
  obtain ⟨i, _, _, hDeg⟩ :=
    asymDomTransshipment_implies_qStepExpansion A hq hns (fun _ => 1) (fun _ => zero_le_one) hU
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hDeg
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hnat : ((q * (strictOut A i).card : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    linarith
  exact ⟨i, by exact_mod_cast hnat⟩


/-- A reflexive relation `A` is semicomplete if every pair of vertices has at least one arc
between them (tournaments + arbitrary digons; equivalently `E_sym(A) = ∅`). -/
def IsSemicomplete {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, A.rel u v ∨ A.rel v u

/-- Weighted forward-arc score of a linear ordering `σ : Fin n ≃ V`. -/
noncomputable def medianScore {V : Type*} [Fintype V] (A : ReflRel V) (w : V → ℝ)
    (σ : Fin (Fintype.card V) ≃ V) : ℝ :=
  open Classical in
  ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) => p.1 < p.2),
    if A.rel (σ p.1) (σ p.2) then w (σ p.1) * w (σ p.2) else 0

private def moveLeftFun {n : ℕ} (r k : Fin n) (t : Fin n) : Fin n :=
  if t = r then k
  else if h : r < t ∧ t ≤ k then ⟨t.1 - 1, by omega⟩
  else t

private def moveLeftInv {n : ℕ} (r k : Fin n) (t : Fin n) : Fin n :=
  if t = k then r
  else if h : r ≤ t ∧ t < k then ⟨t.1 + 1, by omega⟩
  else t

private lemma moveLeftFun_val {n : ℕ} (r k t : Fin n) :
    (moveLeftFun r k t).1 =
      if t = r then k.1 else if r < t ∧ t ≤ k then t.1 - 1 else t.1 := by
  simp only [moveLeftFun]
  split_ifs <;> rfl

private lemma moveLeftInv_val {n : ℕ} (r k t : Fin n) :
    (moveLeftInv r k t).1 =
      if t = k then r.1 else if r ≤ t ∧ t < k then t.1 + 1 else t.1 := by
  simp only [moveLeftInv]
  split_ifs <;> rfl

private def moveLeftPerm {n : ℕ} (r k : Fin n) (hrk : r ≤ k) : Equiv.Perm (Fin n) where
  toFun := moveLeftFun r k
  invFun := moveLeftInv r k
  left_inv t := by
    apply Fin.ext
    rw [moveLeftInv_val]
    have hfv := moveLeftFun_val r k t
    have hrk' : r.1 ≤ k.1 := hrk
    split_ifs at hfv ⊢ with h1 h2 h3 h4 <;>
      simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega
  right_inv t := by
    apply Fin.ext
    rw [moveLeftFun_val]
    have hiv := moveLeftInv_val r k t
    have hrk' : r.1 ≤ k.1 := hrk
    split_ifs at hiv ⊢ with h1 h2 h3 h4 <;>
      simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

private lemma moveLeftInv_lt_iff {n : ℕ} {r k : Fin n} (hrk : r ≤ k) (a b : Fin n) :
    (moveLeftInv r k a < moveLeftInv r k b ↔ a < b) ↔
      ¬ ((a = k ∧ r ≤ b ∧ b < k) ∨ (b = k ∧ r ≤ a ∧ a < k)) := by
  rw [Fin.lt_def, Fin.lt_def, moveLeftInv_val, moveLeftInv_val]
  have hrk' : r.1 ≤ k.1 := hrk
  simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

open Classical in
/-- **Weighted Median Order Interval Asymmetry Lemma (`medianOrder_interval_asymmetry`):**
For EVERY finite reflexive relation `A` (arbitrary digons & non-edges!) and every strictly
positive weight `w > 0`, any ordering `σ : Fin |V| ≃ V` maximizing `medianScore A w` satisfies
the exact interval asymmetry inequality on every interval `[r, k)` (digons cancel identically). -/
theorem medianOrder_interval_asymmetry {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (σ : Fin (Fintype.card V) ≃ V)
    (hmax : ∀ τ : Fin (Fintype.card V) ≃ V, medianScore A w τ ≤ medianScore A w σ)
    {r k : Fin (Fintype.card V)} (hrk : r ≤ k) :
    ∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ k) (σ t)), w (σ t) ≤
      ∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ t) (σ k)), w (σ t) := by
  classical
  let n := Fintype.card V
  let π := moveLeftPerm r k hrk
  let σ' : Fin n ≃ V := π.trans σ
  let f : Fin n × Fin n → ℝ := fun p =>
    if A.rel (σ p.1) (σ p.2) then w (σ p.1) * w (σ p.2) else 0
  have hscore' :
      medianScore A w σ' =
        ∑ p : Fin n × Fin n, if moveLeftInv r k p.1 < moveLeftInv r k p.2 then f p else 0 := by
    simp only [medianScore, Finset.sum_filter]
    rw [← Finset.univ_product_univ]
    refine Finset.sum_equiv (Equiv.prodCongr π π) (fun _ => by simp) (fun p _ => ?_)
    simp only [Equiv.prodCongr_apply, σ', Equiv.trans_apply, f, π]
    have h1 : moveLeftInv r k (moveLeftFun r k p.1) = p.1 := (moveLeftPerm r k hrk).left_inv p.1
    have h2 : moveLeftInv r k (moveLeftFun r k p.2) = p.2 := (moveLeftPerm r k hrk).left_inv p.2
    change (if p.1 < p.2 then f (moveLeftFun r k p.1, moveLeftFun r k p.2) else 0) =
      if moveLeftInv r k (moveLeftFun r k p.1) < moveLeftInv r k (moveLeftFun r k p.2) then
        f (moveLeftFun r k p.1, moveLeftFun r k p.2) else 0
    rw [h1, h2]
  have hscore :
      medianScore A w σ = ∑ p : Fin n × Fin n, if p.1 < p.2 then f p else 0 := by
    simp only [medianScore, Finset.sum_filter, Finset.univ_product_univ, f]
    rfl
  have hdiff_le : medianScore A w σ' - medianScore A w σ ≤ 0 := sub_nonpos.mpr (hmax σ')
  rw [hscore', hscore, ← Finset.sum_sub_distrib] at hdiff_le
  have hdiff_eq :
      ∑ p : Fin n × Fin n,
          ((if moveLeftInv r k p.1 < moveLeftInv r k p.2 then f p else 0) -
            (if p.1 < p.2 then f p else 0)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), (f (k, t) - f (t, k)) := by
    rw [Fintype.sum_prod_type]
    have hrow :
        ∀ a : Fin n,
          ∑ b : Fin n,
              ((if moveLeftInv r k a < moveLeftInv r k b then f (a, b) else 0) -
                (if a < b then f (a, b) else 0)) =
            (if a = k then
              ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), f (k, t)
            else 0) -
            (if r ≤ a ∧ a < k then f (a, k) else 0) := by
      intro a
      by_cases ha : a = k
      · rcases ha with rfl
        have hnot : ¬ (r ≤ a ∧ a < a) := by simp
        simp only [↓reduceIte, hnot, sub_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hbr : r ≤ b ∧ b < a
        · have hlt_new : moveLeftInv r a a < moveLeftInv r a b := by
            rw [Fin.lt_def, moveLeftInv_val, moveLeftInv_val]
            have hne : b ≠ a := ne_of_lt hbr.2
            have hrb : r.1 ≤ b.1 := hbr.1
            simp only [↓reduceIte, hne, hbr, and_self]
            omega
          have hnot_old : ¬ a < b := not_lt_of_ge (le_of_lt hbr.2)
          simp [hbr, hlt_new, hnot_old]
        · have hiff := (moveLeftInv_lt_iff hrk a b).mpr (by simp [hbr])
          by_cases hlt : a < b <;> simp [hbr, hiff, hlt]
      · simp only [ha, ↓reduceIte, zero_sub]
        by_cases har : r ≤ a ∧ a < k
        · rw [ite_eq_left har]
          rw [Finset.sum_eq_single k]
          · have hnot_new : ¬ moveLeftInv r k a < moveLeftInv r k k := by
              rw [Fin.lt_def, moveLeftInv_val, moveLeftInv_val]
              have hra : r.1 ≤ a.1 := har.1
              simp only [ha, ↓reduceIte, har, and_self]
              omega
            simp [hnot_new, har.2]
          · intro b _ hbk
            have hiff := (moveLeftInv_lt_iff hrk a b).mpr (by simp [ha, hbk])
            by_cases hlt : a < b <;> simp [hiff, hlt]
          · intro hk_mem
            exact False.elim (hk_mem (Finset.mem_univ k))
        · simp only [har, ↓reduceIte, neg_zero]
          refine Finset.sum_eq_zero (fun b _ => ?_)
          have hiff := (moveLeftInv_lt_iff hrk a b).mpr (by simp [ha, har])
          by_cases hlt : a < b <;> simp [hiff, hlt]
    simp_rw [hrow, Finset.sum_sub_distrib]
    have h1 :
        ∑ a : Fin n,
          (if a = k then ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), f (k, t)
          else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), f (k, t) := by
      simp
    have h2 :
        ∑ a : Fin n, (if r ≤ a ∧ a < k then f (a, k) else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), f (t, k) := by
      rw [Finset.sum_filter]
    rw [h1, h2, ← Finset.sum_sub_distrib]
  rw [hdiff_eq] at hdiff_le
  have hcancel :
      ∀ t : Fin n,
        f (k, t) - f (t, k) =
          w (σ k) * ((if asymRel A.rel (σ k) (σ t) then w (σ t) else 0) -
            (if asymRel A.rel (σ t) (σ k) then w (σ t) else 0)) := by
    intro t
    simp only [f, asymRel]
    by_cases h1 : A.rel (σ k) (σ t) <;> by_cases h2 : A.rel (σ t) (σ k) <;>
      simp [h1, h2] <;> ring
  have hfactor :
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), (f (k, t) - f (t, k)) =
        w (σ k) *
          ((∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ k) (σ t)),
              w (σ t)) -
            ∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ t) (σ k)),
              w (σ t)) := by
    calc
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k), (f (k, t) - f (t, k))
          = ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k),
              w (σ k) * ((if asymRel A.rel (σ k) (σ t) then w (σ t) else 0) -
                (if asymRel A.rel (σ t) (σ k) then w (σ t) else 0)) :=
        Finset.sum_congr rfl (fun t _ => hcancel t)
      _ = w (σ k) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k),
              ((if asymRel A.rel (σ k) (σ t) then w (σ t) else 0) -
                (if asymRel A.rel (σ t) (σ k) then w (σ t) else 0)) :=
        (Finset.mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        rw [Finset.sum_sub_distrib]
        congr 1 <;>
          · rw [← Finset.sum_filter, Finset.filter_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t
            simp [and_assoc]
  rw [hfactor] at hdiff_le
  have hsub_le :
      (∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ k) (σ t)), w (σ t)) -
        (∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ asymRel A.rel (σ t) (σ k)), w (σ t)) ≤
      0 :=
    nonpos_of_mul_nonpos_right hdiff_le (hw (σ k))
  linarith

private lemma semicomplete_exists_asymCovered_ge_pos {V : Type*} [Fintype V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 < w v) :
    ∃ v : V, ∑ j ∈ asymOut A v, w j ≤ ∑ k ∈ asymCoveredAt A v, w k := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr inferInstance
  have hne_equiv : (Finset.univ : Finset (Fin n ≃ V)).Nonempty :=
    ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (medianScore A w) hne_equiv
  let last : Fin n := ⟨n - 1, by omega⟩
  let vstar : V := σ last
  let X : Finset V := asymOut A vstar
  let G : Finset V := asymCoveredAt A vstar
  let B : Finset V := asymUncoveredAt A vstar
  -- Fact 1: Every `b ∈ B` beats every `x ∈ X` asymmetrically (uses `C_2` + semicompleteness).
  have hFact1 : ∀ b ∈ B, ∀ x ∈ X, asymRel A.rel b x := by
    intro b hb x hx
    have hnb : ¬ A.rel vstar b := (Finset.mem_filter.mp hb).2.1
    have hunc : ¬ ∃ e ∈ coveringGamma A vstar b, asymRel A.rel e.1 e.2 :=
      (Finset.mem_filter.mp hb).2.2
    have hx_asym : asymRel A.rel vstar x := (Finset.mem_filter.mp hx).2
    have hnxb : ¬ A.rel x b := by
      intro hxb
      apply hunc
      refine ⟨(vstar, x), ?_, hx_asym⟩
      have hvx : vstar ≠ x := fun h => hx_asym.2 (h ▸ A.refl vstar)
      simp [coveringGamma, hvx, hx_asym.2, hxb]
    rcases hsemi b x with hbx | hxb
    · exact ⟨hbx, hnxb⟩
    · exact False.elim (hnxb hxb)
  -- Fact 2: Every asymmetric in-neighbor of `b ∈ B` has `¬ A vstar y` (uses `C_1`, digon-aware).
  have hFact2 : ∀ b ∈ B, ∀ y : V, asymRel A.rel y b → y ∈ G ∨ y ∈ B := by
    intro b hb y hyb
    have hunc : ¬ ∃ e ∈ coveringGamma A vstar b, asymRel A.rel e.1 e.2 :=
      (Finset.mem_filter.mp hb).2.2
    have hnvy : ¬ A.rel vstar y := by
      intro hvy
      apply hunc
      refine ⟨(y, b), ?_, hyb⟩
      have hyb_ne : y ≠ b := fun h => hyb.2 (h ▸ A.refl b)
      simp [coveringGamma, hyb_ne, hyb.2, hvy]
    by_cases hcov : ∃ e ∈ coveringGamma A vstar y, asymRel A.rel e.1 e.2
    · left
      exact (mem_asymCoveredAt A vstar y).mpr ⟨hnvy, hcov⟩
    · right
      exact (mem_asymUncoveredAt A vstar y).mpr ⟨hnvy, hcov⟩
  -- Interval step: if `[r, k)` avoids `B` and `k = last ∨ σ k ∈ B`, then `X ≤ G` on `[r, k)`.
  have hinterval :
      ∀ (r k : Fin n), r ≤ k → (k = last ∨ σ k ∈ B) →
        (∀ t : Fin n, r ≤ t → t < k → σ t ∉ B) →
        ∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ σ t ∈ X), w (σ t) ≤
          ∑ t ∈ Finset.univ.filter (fun t => r ≤ t ∧ t < k ∧ σ t ∈ G), w (σ t) := by
    intro r k hrk hk hnoB
    have hstar := medianOrder_interval_asymmetry A w hw σ (fun τ => hmax τ (Finset.mem_univ τ)) hrk
    have hsub1 :
        Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ σ t ∈ X) ⊆
          Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ asymRel A.rel (σ k) (σ t)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨ht.1, ht.2.1, ?_⟩
      rcases hk with rfl | hb
      · exact (mem_asymOut A vstar (σ t)).mp ht.2.2
      · exact hFact1 (σ k) hb (σ t) ht.2.2
    have hsub2 :
        Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ asymRel A.rel (σ t) (σ k)) ⊆
          Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ σ t ∈ G) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨ht.1, ht.2.1, ?_⟩
      rcases hk with rfl | hb
      · have hnvt : ¬ A.rel vstar (σ t) := ht.2.2.2
        by_cases hcov : ∃ e ∈ coveringGamma A vstar (σ t), asymRel A.rel e.1 e.2
        · exact (mem_asymCoveredAt A vstar (σ t)).mpr ⟨hnvt, hcov⟩
        · exact False.elim (hnoB t ht.1 ht.2.1
            ((mem_asymUncoveredAt A vstar (σ t)).mpr ⟨hnvt, hcov⟩))
      · rcases hFact2 (σ k) hb (σ t) ht.2.2 with hG | hB
        · exact hG
        · exact False.elim (hnoB t ht.1 ht.2.1 hB)
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun t _ _ => (hw (σ t)).le))
      (le_trans hstar
        (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun t _ _ => (hw (σ t)).le)))
  -- Prefix strong induction on `m < n`.
  have hprefix :
      ∀ m : ℕ, ∀ hm : m < n,
        (⟨m, hm⟩ = last ∨ σ ⟨m, hm⟩ ∈ B) →
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < ⟨m, hm⟩ ∧ σ t ∈ X), w (σ t) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < ⟨m, hm⟩ ∧ σ t ∈ G), w (σ t) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmk
      let k : Fin n := ⟨m, hm⟩
      let S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ B)
      by_cases hS : S.Nonempty
      · let m' : Fin n := S.max' hS
        have hm'_mem : m' ∈ S := Finset.max'_mem S hS
        have hm'_lt : m' < k := (Finset.mem_filter.mp hm'_mem).2.1
        have hm'_B : σ m' ∈ B := (Finset.mem_filter.mp hm'_mem).2.2
        have hih := ih m'.1 hm'_lt m'.2 (Or.inr hm'_B)
        let r : Fin n := ⟨m'.1 + 1, by omega⟩
        have hrk : r ≤ k := by
          simp only [r, k, Fin.le_def, Fin.lt_def] at hm'_lt ⊢
          omega
        have hnoB : ∀ t : Fin n, r ≤ t → t < k → σ t ∉ B := by
          intro t hrt htk htB
          have htS : t ∈ S := by simp [S, htk, htB]
          have hle_max : t ≤ m' := Finset.le_max' S t htS
          simp only [r, Fin.le_def] at hrt hle_max
          omega
        have htail := hinterval r k hrk hmk hnoB
        have hm'_notX : σ m' ∉ X := by
          intro hX
          exact (mem_asymUncoveredAt A vstar (σ m')).mp hm'_B |>.1
            ((mem_asymOut A vstar (σ m')).mp hX).1
        have hm'_notG : σ m' ∉ G := by
          intro hG
          exact (mem_asymUncoveredAt A vstar (σ m')).mp hm'_B |>.2
            ((mem_asymCoveredAt A vstar (σ m')).mp hG).2
        have hsplitX :
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ X), w (σ t) =
              (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < m' ∧ σ t ∈ X), w (σ t)) +
                ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ σ t ∈ X), w (σ t) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨htk, htX⟩
              rcases lt_trichotomy t m' with hlt | rfl | hgt
              · exact Or.inl ⟨hlt, htX⟩
              · exact False.elim (hm'_notX htX)
              · exact Or.inr ⟨by simp only [r, Fin.le_def, Fin.lt_def] at hgt ⊢; omega, htk, htX⟩
            · rintro (⟨hlt, htX⟩ | ⟨_, htk, htX⟩)
              · exact ⟨lt_trans hlt hm'_lt, htX⟩
              · exact ⟨htk, htX⟩
          · rw [Finset.disjoint_left]
            intro t ht1 ht2
            have h1 := (Finset.mem_filter.mp ht1).2.1
            have h2 := (Finset.mem_filter.mp ht2).2.1
            simp only [r, Fin.le_def, Fin.lt_def] at h1 h2
            omega
        have hsplitG :
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ G), w (σ t) =
              (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < m' ∧ σ t ∈ G), w (σ t)) +
                ∑ t ∈ Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ σ t ∈ G), w (σ t) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨htk, htG⟩
              rcases lt_trichotomy t m' with hlt | rfl | hgt
              · exact Or.inl ⟨hlt, htG⟩
              · exact False.elim (hm'_notG htG)
              · exact Or.inr ⟨by simp only [r, Fin.le_def, Fin.lt_def] at hgt ⊢; omega, htk, htG⟩
            · rintro (⟨hlt, htG⟩ | ⟨_, htk, htG⟩)
              · exact ⟨lt_trans hlt hm'_lt, htG⟩
              · exact ⟨htk, htG⟩
          · rw [Finset.disjoint_left]
            intro t ht1 ht2
            have h1 := (Finset.mem_filter.mp ht1).2.1
            have h2 := (Finset.mem_filter.mp ht2).2.1
            simp only [r, Fin.le_def, Fin.lt_def] at h1 h2
            omega
        change ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ X), w (σ t) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ G), w (σ t)
        rw [hsplitX, hsplitG]
        linarith
      · have hnoB : ∀ t : Fin n, (⟨0, hn⟩ : Fin n) ≤ t → t < k → σ t ∉ B := by
          intro t _ htk htB
          exact hS ⟨t, by simp [S, htk, htB]⟩
        have h0le : (⟨0, hn⟩ : Fin n) ≤ k := Fin.zero_le k
        have hint := hinterval ⟨0, hn⟩ k h0le hmk hnoB
        change ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ X), w (σ t) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < k ∧ σ t ∈ G), w (σ t)
        convert hint using 2 <;>
          · ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨Fin.zero_le t, h⟩, fun h => h.2⟩
  -- Evaluate at `last = ⟨n - 1, _⟩` and reindex along `σ : Fin n ≃ V`.
  have hlast := hprefix (n - 1) (by omega) (Or.inl rfl)
  have hX_eq :
      ∑ j ∈ X, w j =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < last ∧ σ t ∈ X), w (σ t) := by
    refine (Finset.sum_equiv σ ?_ (fun _ _ => rfl)).symm
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro htX
    have hne : t ≠ last := by
      rintro rfl
      have := (Finset.mem_filter.mp htX).2.2
      exact this (A.refl vstar)
    exact lt_of_le_of_ne (by simp only [last, Fin.le_def]; omega) hne
  have hG_eq :
      ∑ k ∈ G, w k =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < last ∧ σ t ∈ G), w (σ t) := by
    refine (Finset.sum_equiv σ ?_ (fun _ _ => rfl)).symm
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro htG
    have hne : t ≠ last := by
      rintro rfl
      have := (Finset.mem_filter.mp htG).2.1
      exact this (A.refl vstar)
    exact lt_of_le_of_ne (by simp only [last, Fin.le_def]; omega) hne
  refine ⟨vstar, ?_⟩
  change ∑ j ∈ X, w j ≤ ∑ k ∈ G, w k
  rw [hX_eq, hG_eq]
  exact hlast

/-- **Theorem 2A (Weighted Semicomplete Feed Vertex, `semicomplete_exists_asymCovered_ge_nonneg`):**
For EVERY finite nonempty semicomplete reflexive digraph `A` (tournaments + arbitrary digons) and
EVERY nonnegative real weight `w ≥ 0`, there exists a vertex `v` with
`w(N^+_asym(v)) ≤ w(C_asym(v))` (proved via topology-free `ε`-perturbation from the `w > 0`
Weighted Median Order theorem). -/
theorem semicomplete_exists_asymCovered_ge_nonneg {V : Type*} [Fintype V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, ∑ j ∈ asymOut A v, w j ≤ ∑ k ∈ asymCoveredAt A v, w k := by
  classical
  by_contra hall
  push Not at hall
  let d : V → ℝ := fun i => (∑ j ∈ asymOut A i, w j) - ∑ k ∈ asymCoveredAt A i, w k
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  set δ : ℝ := d i₀
  have hδ_pos : 0 < δ := sub_pos.mpr (hall i₀)
  let N : ℝ := (Fintype.card V : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let ε : ℝ := δ / (2 * N)
  have hε_pos : 0 < ε := by positivity
  let w' : V → ℝ := fun v => w v + ε
  have hw'_pos : ∀ v : V, 0 < w' v := fun v => by linarith [hw v]
  obtain ⟨v, hv⟩ := semicomplete_exists_asymCovered_ge_pos A hsemi w' hw'_pos
  have hv_exp :
      (∑ j ∈ asymOut A v, w j) + ((asymOut A v).card : ℝ) * ε ≤
        (∑ k ∈ asymCoveredAt A v, w k) + ((asymCoveredAt A v).card : ℝ) * ε := by
    simpa [w', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hv
  have hcard_le : ((asymCoveredAt A v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ (asymCoveredAt A v)
  have hcard_nn : (0 : ℝ) ≤ ((asymOut A v).card : ℝ) := Nat.cast_nonneg _
  have hdv_ge : δ ≤ d v := hmin v (Finset.mem_univ v)
  have hdv_le : d v ≤ (Fintype.card V : ℝ) * ε := by
    have h1 : d v ≤ ((asymCoveredAt A v).card : ℝ) * ε := by
      have : 0 ≤ ((asymOut A v).card : ℝ) * ε := mul_nonneg hcard_nn hε_pos.le
      dsimp only [d]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le hε_pos.le)
  have hε_bound : (Fintype.card V : ℝ) * ε < δ := by
    have hlt : (Fintype.card V : ℝ) < 2 * N := by
      dsimp only [N]
      have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      (Fintype.card V : ℝ) * ε = (Fintype.card V : ℝ) * (δ / (2 * N)) := rfl
      _ < (2 * N) * (δ / (2 * N)) :=
        mul_lt_mul_of_pos_right hlt (div_pos hδ_pos (by linarith))
      _ = δ := mul_div_cancel₀ δ (by linarith)
  linarith

/-- **Theorem 2A (Single-Vertex Certificate for Semicomplete Digraphs,
`semicomplete_asymDomHallFlowCert_singleVertex`):**
Every finite nonempty semicomplete reflexive digraph `A` with `w ≥ 0` admits a single-vertex
`AsymDomHallFlowCert A w (e_v)` with `f = 0` and `u = 0`. -/
theorem semicomplete_asymDomHallFlowCert_singleVertex {V : Type*} [Fintype V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨v, hv⟩ := semicomplete_exists_asymCovered_ge_nonneg A hsemi w hw
  have hsym_empty : symNonEdges A = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_symNonEdges, esymRel, Finset.notMem_empty, iff_false]
    rintro ⟨_, hnab, hnba⟩
    rcases hsemi a b with hab | hba
    · exact hnab hab
    · exact hnba hba
  refine ⟨v, ⟨{
    f := fun _ _ => 0
    u := fun _ => 0
    f_nonneg := fun _ _ => le_rfl
    u_nonneg := fun _ => le_rfl
    supply_sym_le := fun i k _ => by
      simp only [Finset.sum_const_zero]
      split_ifs
      · simpa using hw k
      · simp
    demand_sym_ge := fun a b hab => by
      rw [hsym_empty] at hab
      exact False.elim (Finset.notMem_empty _ hab)
    pool_le := by
      rw [hsym_empty, Finset.sum_empty, add_zero]
      have h1 :
          ∑ e ∈ asymArcs A, (if e.1 = v then (1 : ℝ) else 0) * w e.2 =
            ∑ j ∈ asymOut A v, w j := by
        rw [asymArcs, Finset.sum_filter, Finset.sum_product, asymOut, Finset.sum_filter]
        rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl (fun j _ => by simp)
        · intro i _ hiv
          exact Finset.sum_eq_zero (fun j _ => by simp [hiv])
        · intro hv_mem
          exact False.elim (hv_mem (Finset.mem_univ v))
      have h2 :
          ∑ ik ∈ asymCoveredNonArcs A, (if ik.1 = v then (1 : ℝ) else 0) * w ik.2 =
            ∑ k ∈ asymCoveredAt A v, w k := by
        rw [asymCoveredNonArcs, nonArcs, Finset.filter_filter, Finset.sum_filter,
          Finset.sum_product, asymCoveredAt, Finset.sum_filter]
        rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl (fun k _ => by simp [IsAsymCovered])
        · intro i _ hiv
          exact Finset.sum_eq_zero (fun k _ => by simp [hiv])
        · intro hv_mem
          exact False.elim (hv_mem (Finset.mem_univ v))
      rw [h1, h2]
      exact hv
  }⟩⟩

/-- **Theorem 2A (FLAGSHIP #1 — Unconditional All-Order Semicomplete Closure,
`semicomplete_asymDomTransshipment`):**
Every finite nonempty semicomplete reflexive digraph (tournaments + arbitrary digons) satisfies
`AsymDomTransshipment A w` unconditionally for every `w ≥ 0`. -/
theorem semicomplete_asymDomTransshipment {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    AsymDomTransshipment A w := by
  classical
  obtain ⟨v, ⟨cert⟩⟩ := semicomplete_asymDomHallFlowCert_singleVertex A hsemi w hw
  refine asymDomHallFlowCert_implies_asymDomTransshipment A w
    (fun i => if i = v then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp


/-- Induced subrelation of `A` on a vertex subset `S`. -/
def restrictRel {V : Type*} (A : ReflRel V) (S : Finset V) : ReflRel {x : V // x ∈ S} where
  rel u v := A.rel u.1 v.1
  refl u := A.refl u.1

/-- **Theorem 3A (Row Dominance, `transshipmentRow_le_induced_of_asymOutClosed`):**
If `S : Finset V` has no asymmetric arc leaving `S` (`∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u`),
then for every `i ∈ S`, every `w ≥ 0`, and every `z ≥ 0`, the row payoff in `A` is bounded above
by the induced row payoff in `restrictRel A S`. -/
theorem transshipmentRow_le_induced_of_asymOutClosed {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    {i : V} (hi : i ∈ S) :
    transshipmentRow A w z i ≤
      transshipmentRow (restrictRel A S) (fun x : S => w x.1)
        (fun e : S × S => z (e.1.1, e.2.1)) ⟨i, hi⟩ := by
  classical
  let AS := restrictRel A S
  let wS : S → ℝ := fun x => w x.1
  let zS : S × S → ℝ := fun e => z (e.1.1, e.2.1)
  let MA : V → ℝ := fun k =>
    if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0
  let MS : S → ℝ := fun k =>
    if h : (coveringGamma AS ⟨i, hi⟩ k).Nonempty then
      (coveringGamma AS ⟨i, hi⟩ k).sup' h zS else 0
  have hpos_split :
      ∑ j ∈ compatEdges A i, w j * z (i, j) =
        (∑ j ∈ (compatEdges A i).filter (· ∈ S), w j * z (i, j)) +
          ∑ j ∈ (compatEdges A i).filter (· ∉ S), w j * z (i, j) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hpos_in :
      ∑ j ∈ (compatEdges A i).filter (· ∈ S), w j * z (i, j) =
        ∑ j ∈ compatEdges AS ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j) := by
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hcomp, _⟩ := Finset.mem_filter.mp hj
      obtain ⟨hji, hnAji⟩ := (mem_compatEdges A i j).mp hcomp
      exact (mem_compatEdges AS ⟨i, hi⟩ _).mpr ⟨fun h => hji (congrArg Subtype.val h), hnAji⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro j hj
      obtain ⟨hji, hnAji⟩ := (mem_compatEdges AS ⟨i, hi⟩ j).mp hj
      refine ⟨j.1, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(mem_compatEdges A i j.1).mpr ⟨fun h => hji (Subtype.ext h), hnAji⟩, j.2⟩
    · intro _ _
      rfl
  have hneg_split :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k =
        (∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k) +
          ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hout_le :
      ∑ j ∈ (compatEdges A i).filter (· ∉ S), w j * z (i, j) ≤
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    have hsub :
        (compatEdges A i).filter (· ∉ S) ⊆
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S) := by
      intro j hj
      obtain ⟨hcomp, hjS⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hnAji⟩ := (mem_compatEdges A i j).mp hcomp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hAij => hnAji (hclosed i hi j hjS hAij), hjS⟩
    calc
      ∑ j ∈ (compatEdges A i).filter (· ∉ S), w j * z (i, j)
          ≤ ∑ j ∈ (compatEdges A i).filter (· ∉ S), w j * MA j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hcomp, _⟩ := Finset.mem_filter.mp hj
        obtain ⟨hji, hnAji⟩ := (mem_compatEdges A i j).mp hcomp
        have hmem : (i, j) ∈ coveringGamma A i j :=
          (mem_coveringGamma A i j (i, j)).mpr ⟨hji.symm, hnAji, Or.inl ⟨A.refl i, rfl⟩⟩
        exact mul_le_mul_of_nonneg_left (le_dite_sup' hmem) (hw j)
      _ ≤ ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => mul_nonneg (hw k) (nonneg_dite_sup' hz))
  have hin_le :
      ∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MS k ≤
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k := by
    have hbij :
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k =
          ∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MA k.1 := by
      refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hnA, _⟩ := Finset.mem_filter.mp hk
        simp only [AS, restrictRel, Finset.mem_filter, Finset.mem_univ, true_and] at hnA ⊢
        exact hnA
      · intro _ _ _ _ h
        exact congrArg Subtype.val h
      · intro k hk
        simp only [AS, restrictRel, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨k.1, by simp [hk, k.2], rfl⟩
      · intro _ _
        rfl
    rw [hbij]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hw k.1)
    by_cases hne : (coveringGamma AS ⟨i, hi⟩ k).Nonempty
    · simp only [MS, dite_eq_left hne]
      refine Finset.sup'_le hne _ (fun e he => ?_)
      have he' := (mem_coveringGamma AS ⟨i, hi⟩ k e).mp he
      have heA : (e.1.1, e.2.1) ∈ coveringGamma A i k.1 := by
        refine (mem_coveringGamma A i k.1 (e.1.1, e.2.1)).mpr
          ⟨fun h => he'.1 (Subtype.ext h), he'.2.1, ?_⟩
        rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
      exact le_dite_sup' heA
    · simp only [MS, dite_eq_right hne]
      exact nonneg_dite_sup' hz
  simp only [transshipmentRow]
  change (∑ j ∈ compatEdges A i, w j * z (i, j)) -
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k) ≤
    (∑ j ∈ compatEdges AS ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j)) -
      (∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MS k)
  linarith

/-- **Theorem 3A (`asymDomTransshipment_of_asymOutClosed`):**
If a nonempty `A_asym`-out-closed subset `S` satisfies `AsymDomTransshipment`, then so does `A`. -/
theorem asymDomTransshipment_of_asymOutClosed {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    (hUS : AsymDomTransshipment (restrictRel A S) (fun x : S => w x.1)) :
    AsymDomTransshipment A w := by
  intro z hz
  have hzS : IsAsymDomZ (restrictRel A S) (fun e : S × S => z (e.1.1, e.2.1)) :=
    ⟨fun e => hz.1 (e.1.1, e.2.1), fun u v huv => hz.2 u.1 v.1 huv⟩
  obtain ⟨⟨i, hi⟩, hrow⟩ := hUS (fun e : S × S => z (e.1.1, e.2.1)) hzS
  exact ⟨i, le_trans (transshipmentRow_le_induced_of_asymOutClosed A w hw z (fun e => (hz.1 e).1)
    S hclosed hi) hrow⟩

/-- Asymmetric-sink closure of `AsymDomTransshipment`. -/
theorem asymDomTransshipment_of_asymSink {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsink : ∃ i : V, ∀ j : V, A.rel i j → A.rel j i) :
    AsymDomTransshipment A w := by
  classical
  obtain ⟨i, hi⟩ := hsink
  refine asymDomTransshipment_of_asymOutClosed A w hw {i} ?_ ?_
  · intro u hu v _ huv
    rw [Finset.mem_singleton.mp hu] at huv ⊢
    exact hi v huv
  · intro z hz
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, ?_⟩
    have hcomp_empty :
        compatEdges (restrictRel A {i}) ⟨i, Finset.mem_singleton_self i⟩ = ∅ := by
      ext ⟨x, hx⟩
      simp only [mem_compatEdges, Finset.notMem_empty, iff_false, not_and]
      intro hne
      exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hx)))
    simp only [transshipmentRow, hcomp_empty, Finset.sum_empty, zero_sub, neg_nonpos]
    refine Finset.sum_nonneg (fun k _ => mul_nonneg (hw k.1)
      (nonneg_dite_sup' (fun e => (hz.1 e).1)))

/-- Symmetric reflexive closure of `AsymDomTransshipment`. -/
theorem asymDomTransshipment_of_symmetric {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsym : ∀ u v : V, A.rel u v → A.rel v u) :
    AsymDomTransshipment A w :=
  asymDomTransshipment_of_asymSink A w hw ⟨Classical.arbitrary V, fun j h => hsym _ j h⟩

/-- Acyclic-asymmetric closure of `AsymDomTransshipment`. -/
theorem asymDomTransshipment_of_acyclic_asym {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hacyc : ∀ v : V, ¬ Relation.TransGen (asymRel A.rel) v v) :
    AsymDomTransshipment A w := by
  classical
  let lt : V → V → Prop := Relation.TransGen (asymRel A.rel)
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun u : V => (Finset.univ.filter (fun v => lt v u)).card)
      Finset.univ_nonempty
  refine asymDomTransshipment_of_asymSink A w hw ⟨i, ?_⟩
  intro j hij
  by_contra hnji
  have hlt_ij : lt i j := Relation.TransGen.single ⟨hij, hnji⟩
  have hssub :
      Finset.univ.filter (fun v => lt v i) ⊂ Finset.univ.filter (fun v => lt v j) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Relation.TransGen.trans hv hlt_ij
    · intro heq
      have hi_mem : i ∈ Finset.univ.filter (fun v => lt v j) := by simp [hlt_ij]
      rw [← heq] at hi_mem
      exact hacyc i (Finset.mem_filter.mp hi_mem).2
  have hcard_lt := Finset.card_lt_card hssub
  have hcard_le := hmax j (Finset.mem_univ j)
  omega

/-- Preorder (reflexive & transitive) closure of `AsymDomTransshipment`. -/
theorem asymDomTransshipment_of_preorder {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (htrans : ∀ u v x : V, A.rel u v → A.rel v x → A.rel u x) :
    AsymDomTransshipment A w := by
  refine asymDomTransshipment_of_acyclic_asym A w hw ?_
  have htrans_asym : ∀ u v : V, Relation.TransGen (asymRel A.rel) u v → asymRel A.rel u v := by
    intro u v h
    induction h with
    | single h1 => exact h1
    | tail _ hbc ih =>
      exact ⟨htrans _ _ _ ih.1 hbc.1, fun hca => ih.2 (htrans _ _ _ hbc.1 hca)⟩
  intro v hvv
  have h := htrans_asym v v hvv
  exact h.2 h.1

/-- **Theorem 3A (Constructive Dual Lifting, `asymDomHallFlowCert_lift_of_asymOutClosed`):**
Any `AsymDomHallFlowCert` on an `A_asym`-out-closed subset `S` lifts constructively to a dual
certificate on `A` (extending `p` by `0` outside `S`), routing newly covered intra-`S` flow and
external symmetric non-edges cleanly into overflow `u` or Type-0 self-matches. -/
noncomputable def asymDomHallFlowCert_lift_of_asymOutClosed {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    (pS : S → ℝ) (hpS : ∀ x : S, 0 ≤ pS x)
    (certS : AsymDomHallFlowCert (restrictRel A S) (fun x : S => w x.1) pS) :
    AsymDomHallFlowCert A w (fun v => if h : v ∈ S then pS ⟨v, h⟩ else 0) := by
  classical
  let AS := restrictRel A S
  let p : V → ℝ := fun v => if h : v ∈ S then pS ⟨v, h⟩ else 0
  have hgam_sub : ∀ (i k : S) (e : S × S),
      e ∈ coveringGamma AS i k → (e.1.1, e.2.1) ∈ coveringGamma A i.1 k.1 := by
    intro i k e he
    have he' := (mem_coveringGamma AS i k e).mp he
    refine (mem_coveringGamma A i.1 k.1 (e.1.1, e.2.1)).mpr
      ⟨fun h => he'.1 (Subtype.ext h), he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
  have hsymgam_sub : ∀ (i k : S) (e : S × S),
      e ∈ symGamma AS i k → (e.1.1, e.2.1) ∈ symGamma A i.1 k.1 := by
    intro i k e he
    have he' := (mem_symGamma AS i k e).mp he
    exact (mem_symGamma A i.1 k.1 (e.1.1, e.2.1)).mpr ⟨hgam_sub i k e he'.1, he'.2⟩
  have hsymgam_back : ∀ (i k a b : S),
      (a.1, b.1) ∈ symGamma A i.1 k.1 → (a, b) ∈ symGamma AS i k := by
    intro i k a b he
    have he' := (mem_symGamma A i.1 k.1 (a.1, b.1)).mp he
    have hg := (mem_coveringGamma A i.1 k.1 (a.1, b.1)).mp he'.1
    refine (mem_symGamma AS i k (a, b)).mpr ⟨(mem_coveringGamma AS i k (a, b)).mpr ?_, he'.2⟩
    refine ⟨fun h => hg.1 (congrArg Subtype.val h), hg.2.1, ?_⟩
    rcases hg.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, h2⟩
  have hunc_sub : ∀ (i k : S),
      (i.1, k.1) ∈ asymUncoveredNonArcs A → (i, k) ∈ asymUncoveredNonArcs AS := by
    intro i k hik
    obtain ⟨hnik, hunc⟩ := (mem_asymUncoveredNonArcs A (i.1, k.1)).mp hik
    refine (mem_asymUncoveredNonArcs AS (i, k)).mpr ⟨hnik, fun ⟨e, he, hasym⟩ => ?_⟩
    exact hunc ⟨(e.1.1, e.2.1), hgam_sub i k e he, hasym⟩
  have hcov_sub : ∀ (i k : S),
      (i, k) ∈ asymCoveredNonArcs AS → (i.1, k.1) ∈ asymCoveredNonArcs A := by
    intro i k hik
    obtain ⟨hnik, e, he, hasym⟩ := (mem_asymCoveredNonArcs AS (i, k)).mp hik
    exact (mem_asymCoveredNonArcs A (i.1, k.1)).mpr
      ⟨hnik, (e.1.1, e.2.1), hgam_sub i k e he, hasym⟩
  let fLift : (V × V) → (V × V) → ℝ := fun ik e =>
    if h1 : ik.1 ∈ S then
      if h2 : ik.2 ∈ S then
        if h3 : e.1 ∈ S then
          if h4 : e.2 ∈ S then
            if ik ∈ asymUncoveredNonArcs A then
              certS.f (⟨ik.1, h1⟩, ⟨ik.2, h2⟩) (⟨e.1, h3⟩, ⟨e.2, h4⟩)
            else 0
          else 0
        else 0
      else
        if e = ik ∧ ik ∈ symNonEdges A ∧ ik ∈ asymUncoveredNonArcs A then
          pS ⟨ik.1, h1⟩ * w ik.2
        else 0
    else 0
  let uLift : (V × V) → ℝ := fun e =>
    if h1 : e.1 ∈ S then
      if h2 : e.2 ∈ S then
        certS.u (⟨e.1, h1⟩, ⟨e.2, h2⟩) +
          ∑ ik ∈ (asymUncoveredNonArcs AS).filter
              (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A ∧
                (⟨e.1, h1⟩, ⟨e.2, h2⟩) ∈ symGamma AS ik.1 ik.2),
            certS.f ik (⟨e.1, h1⟩, ⟨e.2, h2⟩)
      else
        if e ∈ symNonEdges A ∧ e ∈ asymCoveredNonArcs A then
          pS ⟨e.1, h1⟩ * w e.2
        else 0
    else 0
  have hf_nn : ∀ ik e : V × V, 0 ≤ fLift ik e := by
    intro ik e
    simp only [fLift]
    split_ifs
    · exact certS.f_nonneg _ _
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (hpS _) (hw _)
    · exact le_rfl
    · exact le_rfl
  have hu_nn : ∀ e : V × V, 0 ≤ uLift e := by
    intro e
    simp only [uLift]
    split_ifs
    · exact add_nonneg (certS.u_nonneg _) (Finset.sum_nonneg (fun _ _ => certS.f_nonneg _ _))
    · exact mul_nonneg (hpS _) (hw _)
    · exact le_rfl
    · exact le_rfl
  refine
    { f := fLift
      u := uLift
      f_nonneg := hf_nn
      u_nonneg := hu_nn
      supply_sym_le := fun i k hik => ?_
      demand_sym_ge := fun a b hab => ?_
      pool_le := ?_ }
  · -- `(S_sym)` at `(i, k) ∈ U_asym(A)`.
    by_cases hi : i ∈ S
    · by_cases hk : k ∈ S
      · have hikS : (⟨i, hi⟩, ⟨k, hk⟩) ∈ asymUncoveredNonArcs AS :=
          hunc_sub ⟨i, hi⟩ ⟨k, hk⟩ hik
        have hle :
            ∑ e ∈ symGamma A i k, fLift (i, k) e ≤
              ∑ e ∈ symGamma AS ⟨i, hi⟩ ⟨k, hk⟩, certS.f (⟨i, hi⟩, ⟨k, hk⟩) e := by
          have hfilter :
              ∑ e ∈ symGamma A i k, fLift (i, k) e =
                ∑ e ∈ (symGamma A i k).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S),
                  fLift (i, k) e := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            by_cases he : e.1 ∈ S ∧ e.2 ∈ S
            · simp [he]
            · rw [ite_eq_right he]
              simp only [fLift, hi, hk, ↓reduceDIte]
              split_ifs with h3 h4
              · exact False.elim (he ⟨h3, h4⟩)
              · rfl
              · rfl
          rw [hfilter]
          have hbij :
              ∑ e ∈ (symGamma A i k).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), fLift (i, k) e =
                ∑ e ∈ symGamma AS ⟨i, hi⟩ ⟨k, hk⟩, certS.f (⟨i, hi⟩, ⟨k, hk⟩) e := by
            refine Finset.sum_bij (fun e he =>
              let hm := (Finset.mem_filter.mp he).2
              (⟨e.1, hm.1⟩, ⟨e.2, hm.2⟩)) ?_ ?_ ?_ ?_
            · intro e he
              obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.mp he
              exact hsymgam_back ⟨i, hi⟩ ⟨k, hk⟩ ⟨e.1, h1⟩ ⟨e.2, h2⟩ hg
            · intro e₁ _ e₂ _ h
              exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
            · intro e he
              refine ⟨(e.1.1, e.2.1), Finset.mem_filter.mpr
                ⟨hsymgam_sub ⟨i, hi⟩ ⟨k, hk⟩ e he, e.1.2, e.2.2⟩, rfl⟩
            · intro e he
              obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
              simp [fLift, hi, hk, h1, h2, hik]
          exact le_of_eq hbij
        have hsup := certS.supply_sym_le ⟨i, hi⟩ ⟨k, hk⟩ hikS
        have hpi : (if h : i ∈ S then pS ⟨i, h⟩ else 0) = pS ⟨i, hi⟩ := by simp [hi]
        rw [hpi]
        exact le_trans hle hsup
      · -- `i ∈ S, k ∉ S`: only `e = (i, k)` can be nonzero in `fLift (i, k) e`.
        have hpi : (if h : i ∈ S then pS ⟨i, h⟩ else 0) = pS ⟨i, hi⟩ := by simp [hi]
        rw [hpi]
        by_cases hmem : (i, k) ∈ symGamma A i k
        · rw [Finset.sum_eq_single (i, k)]
          · simp only [fLift, hi, hk, ↓reduceDIte]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hpS _) (hw k)
          · intro e _ hne
            simp [fLift, hi, hk, hne]
          · intro hnm
            exact False.elim (hnm hmem)
        · have hzero : ∑ e ∈ symGamma A i k, fLift (i, k) e = 0 := by
            refine Finset.sum_eq_zero (fun e he => ?_)
            have hne : e ≠ (i, k) := fun h => hmem (h ▸ he)
            simp [fLift, hi, hk, hne]
          rw [hzero]
          exact mul_nonneg (hpS _) (hw k)
    · have hzero : ∑ e ∈ symGamma A i k, fLift (i, k) e = 0 :=
        Finset.sum_eq_zero (fun e _ => by simp [fLift, hi])
      rw [hzero]
      simp [hi]
  · -- `(D_sym)` at `(a, b) ∈ symNonEdges A`.
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have habS : (⟨a, ha⟩, ⟨b, hb⟩) ∈ symNonEdges AS := by
          have h := (mem_symNonEdges A (a, b)).mp hab
          exact (mem_symNonEdges AS _).mpr ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩
        have hdemS := certS.demand_sym_ge ⟨a, ha⟩ ⟨b, hb⟩ habS
        have hsplit :
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) =
            (∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩)) +
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext ik
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hikU, hgam⟩
              have hnik : ¬ A.rel ik.1.1 ik.2.1 := (mem_asymUncoveredNonArcs AS ik).mp hikU |>.1
              by_cases hcov : ∃ e ∈ coveringGamma A ik.1.1 ik.2.1, asymRel A.rel e.1 e.2
              · exact Or.inl ⟨hikU, (mem_asymCoveredNonArcs A _).mpr ⟨hnik, hcov⟩, hgam⟩
              · exact Or.inr ⟨hikU, (mem_asymUncoveredNonArcs A _).mpr ⟨hnik, hcov⟩, hgam⟩
            · rintro (⟨hikU, _, hgam⟩ | ⟨hikU, _, hgam⟩)
              · exact ⟨hikU, hgam⟩
              · exact ⟨hikU, hgam⟩
          · rw [Finset.disjoint_left]
            intro ik h1 h2
            have hc := (mem_asymCoveredNonArcs A _).mp (Finset.mem_filter.mp h1).2.1
            have hu := (mem_asymUncoveredNonArcs A _).mp (Finset.mem_filter.mp h2).2.1
            exact hu.2 hc.2
        have hflow_le :
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) ≤
            ∑ ik ∈ (asymUncoveredNonArcs A).filter
                (fun ik => (a, b) ∈ symGamma A ik.1 ik.2),
              fLift ik (a, b) := by
          have hinj :
              ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                  (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A ∧
                    (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
                certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) =
              ∑ ik ∈ ((asymUncoveredNonArcs A).filter
                  (fun ik => (a, b) ∈ symGamma A ik.1 ik.2)).filter
                  (fun ik => ik.1 ∈ S ∧ ik.2 ∈ S),
                fLift ik (a, b) := by
            refine Finset.sum_bij (fun ik _ => (ik.1.1, ik.2.1)) ?_ ?_ ?_ ?_
            · intro ik hik
              obtain ⟨_, hikUA, hgamS⟩ := Finset.mem_filter.mp hik
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hikUA, hsymgam_sub ik.1 ik.2 (⟨a, ha⟩, ⟨b, hb⟩) hgamS⟩,
                  ik.1.2, ik.2.2⟩
            · intro ik₁ _ ik₂ _ h
              exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
                (Subtype.ext (congrArg Prod.snd h))
            · intro ik hik
              obtain ⟨hmain, h1, h2⟩ := Finset.mem_filter.mp hik
              obtain ⟨hikUA, hgamA⟩ := Finset.mem_filter.mp hmain
              refine ⟨(⟨ik.1, h1⟩, ⟨ik.2, h2⟩), Finset.mem_filter.mpr
                ⟨hunc_sub ⟨ik.1, h1⟩ ⟨ik.2, h2⟩ hikUA, hikUA,
                  hsymgam_back ⟨ik.1, h1⟩ ⟨ik.2, h2⟩ ⟨a, ha⟩ ⟨b, hb⟩ hgamA⟩, rfl⟩
            · intro ik hik
              have hikUA := (Finset.mem_filter.mp hik).2.1
              simp [fLift, ik.1.2, ik.2.2, ha, hb, hikUA]
          rw [hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ik _ _ => hf_nn ik (a, b))
        have hu_eq :
            uLift (a, b) = certS.u (⟨a, ha⟩, ⟨b, hb⟩) +
              ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                  (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A ∧
                    (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
                certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) := by
          simp [uLift, ha, hb]
        simp only [ha, ↓reduceDIte]
        rw [hu_eq]
        have hdemS' : pS ⟨a, ha⟩ * w b ≤ certS.u (⟨a, ha⟩, ⟨b, hb⟩) +
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
              (fun ik => (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) := by
          convert hdemS
        linarith
      · -- `a ∈ S, b ∉ S`: `(a, b) ∈ symNonEdges A`, so `¬ A.rel a b`.
        have hab_esym := (mem_symNonEdges A (a, b)).mp hab
        simp only [ha, ↓reduceDIte]
        by_cases hcov : ∃ e ∈ coveringGamma A a b, asymRel A.rel e.1 e.2
        · have hcov_mem : (a, b) ∈ asymCoveredNonArcs A :=
            (mem_asymCoveredNonArcs A (a, b)).mpr ⟨hab_esym.2.1, hcov⟩
          have hu_eq : uLift (a, b) = pS ⟨a, ha⟩ * w b := by
            simp [uLift, ha, hb, hab, hcov_mem]
          have hnn : 0 ≤ ∑ ik ∈ (asymUncoveredNonArcs A).filter
              (fun ik => (a, b) ∈ symGamma A ik.1 ik.2), fLift ik (a, b) :=
            Finset.sum_nonneg (fun ik _ => hf_nn ik (a, b))
          linarith
        · have hunc_mem : (a, b) ∈ asymUncoveredNonArcs A :=
            (mem_asymUncoveredNonArcs A (a, b)).mpr ⟨hab_esym.2.1, hcov⟩
          have hself : (a, b) ∈ symGamma A a b :=
            (mem_symGamma A a b (a, b)).mpr
              ⟨(mem_coveringGamma A a b (a, b)).mpr
                ⟨hab_esym.1, hab_esym.2.2, Or.inl ⟨A.refl a, rfl⟩⟩, hab_esym.2.1⟩
          have hmem_filt : (a, b) ∈ (asymUncoveredNonArcs A).filter
              (fun ik => (a, b) ∈ symGamma A ik.1 ik.2) :=
            Finset.mem_filter.mpr ⟨hunc_mem, hself⟩
          have hsingle :
              fLift (a, b) (a, b) ≤
                ∑ ik ∈ (asymUncoveredNonArcs A).filter
                  (fun ik => (a, b) ∈ symGamma A ik.1 ik.2), fLift ik (a, b) :=
            Finset.single_le_sum (fun ik _ => hf_nn ik (a, b)) hmem_filt
          have hf_eq : fLift (a, b) (a, b) = pS ⟨a, ha⟩ * w b := by
            simp [fLift, ha, hb, hab, hunc_mem]
          linarith [hu_nn (a, b)]
    · simp only [ha, ↓reduceDIte, zero_mul]
      exact add_nonneg (hu_nn (a, b)) (Finset.sum_nonneg (fun ik _ => hf_nn ik (a, b)))
  · -- `(Pool)` balance verification.
    have hp_nn : ∀ v : V, 0 ≤ p v := by
      intro v
      dsimp only [p]
      split_ifs with hv
      · exact hpS ⟨v, hv⟩
      · exact le_rfl
    have hasym_eq :
        ∑ e ∈ asymArcs A, p e.1 * w e.2 =
          ∑ e ∈ asymArcs AS, pS e.1 * w e.2.1 := by
      have hfilt :
          ∑ e ∈ asymArcs A, p e.1 * w e.2 =
            ∑ e ∈ (asymArcs A).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), p e.1 * w e.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he_a := (mem_asymArcs A e).mp he
        by_cases h1 : e.1 ∈ S
        · have h2 : e.2 ∈ S := by
            by_contra h2
            exact he_a.2 (hclosed e.1 h1 e.2 h2 he_a.1)
          simp [h1, h2]
        · have hnot : ¬ (e.1 ∈ S ∧ e.2 ∈ S) := fun h => h1 h.1
          rw [ite_eq_right hnot]
          simp [p, h1]
      rw [hfilt]
      refine Finset.sum_bij (fun e he =>
        let hm := (Finset.mem_filter.mp he).2
        (⟨e.1, hm.1⟩, ⟨e.2, hm.2⟩)) ?_ ?_ ?_ ?_
      · intro e he
        exact (mem_asymArcs AS _).mpr ((mem_asymArcs A e).mp (Finset.mem_filter.mp he).1)
      · intro _ _ _ _ h
        exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
      · intro e he
        refine ⟨(e.1.1, e.2.1), Finset.mem_filter.mpr
          ⟨(mem_asymArcs A _).mpr ((mem_asymArcs AS e).mp he), e.1.2, e.2.2⟩, rfl⟩
      · intro e he
        have h1 := (Finset.mem_filter.mp he).2.1
        simp [p, h1]
    have hu_split :
        ∑ e ∈ symNonEdges A, uLift e =
          (∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e) +
            ∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (symNonEdges A)
        (fun e => e.1 ∈ S) uLift).symm
      have hzero : ∑ e ∈ (symNonEdges A).filter (fun e => ¬ e.1 ∈ S), uLift e = 0 :=
        Finset.sum_eq_zero (fun e he => by simp [uLift, (Finset.mem_filter.mp he).2])
      rw [h1, hzero, add_zero]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((symNonEdges A).filter (fun e => e.1 ∈ S)) (fun e => e.2 ∈ S) uLift).symm
      rw [h2, Finset.filter_filter, Finset.filter_filter]
    have hu_in_le :
        ∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e ≤
          (∑ e ∈ symNonEdges AS, certS.u e) +
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
              pS ik.1 * w ik.2.1 := by
      have hbij :
          ∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e =
            ∑ e ∈ symNonEdges AS,
              (certS.u e +
                ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                    (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A ∧
                      e ∈ symGamma AS ik.1 ik.2),
                  certS.f ik e) := by
        refine Finset.sum_bij (fun e he =>
          let hm := (Finset.mem_filter.mp he).2
          (⟨e.1, hm.1⟩, ⟨e.2, hm.2⟩)) ?_ ?_ ?_ ?_
        · intro e he
          have h := (mem_symNonEdges A e).mp (Finset.mem_filter.mp he).1
          exact (mem_symNonEdges AS _).mpr ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩
        · intro _ _ _ _ h
          exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
        · intro e he
          have h := (mem_symNonEdges AS e).mp he
          refine ⟨(e.1.1, e.2.1), Finset.mem_filter.mpr
            ⟨(mem_symNonEdges A _).mpr ⟨fun heq => h.1 (Subtype.ext heq), h.2⟩,
              e.1.2, e.2.2⟩, rfl⟩
        · intro e he
          have hm := (Finset.mem_filter.mp he).2
          simp [uLift, hm.1, hm.2]
      rw [hbij, Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      calc
        ∑ e ∈ symNonEdges AS,
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A ∧
                  e ∈ symGamma AS ik.1 ik.2),
              certS.f ik e
            = ∑ e ∈ symNonEdges AS,
                ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                    (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
                  if e ∈ symGamma AS ik.1 ik.2 then certS.f ik e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [← Finset.sum_filter, Finset.filter_filter]
        _ = ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
              ∑ e ∈ symNonEdges AS,
                if e ∈ symGamma AS ik.1 ik.2 then certS.f ik e else 0 := Finset.sum_comm
        _ = ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
              ∑ e ∈ symGamma AS ik.1 ik.2, certS.f ik e := by
          refine Finset.sum_congr rfl (fun ik _ => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_filter, mem_symNonEdges, mem_symGamma, mem_coveringGamma, esymRel]
          tauto
        _ ≤ ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
              pS ik.1 * w ik.2.1 :=
          Finset.sum_le_sum (fun ik hik => certS.supply_sym_le ik.1 ik.2
            (Finset.mem_filter.mp hik).1)
    have hu_out_le :
        ∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e ≤
          ∑ ik ∈ (asymCoveredNonArcs A).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∉ S),
            p ik.1 * w ik.2 := by
      have hfilt :
          ∑ e ∈ (symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e =
            ∑ e ∈ ((symNonEdges A).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)).filter
                (fun e => e ∈ asymCoveredNonArcs A),
              p e.1 * w e.2 := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e he => ?_)
        obtain ⟨hsym, h1, h2⟩ := Finset.mem_filter.mp he
        by_cases hc : e ∈ asymCoveredNonArcs A
        · simp [uLift, p, h1, h2, hsym, hc]
        · simp [uLift, h1, h2, hc]
      rw [hfilt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => mul_nonneg (hp_nn _) (hw _))
      intro e he
      obtain ⟨hmain, hc⟩ := Finset.mem_filter.mp he
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmain
      exact Finset.mem_filter.mpr ⟨hc, h1, h2⟩
    have hcov_split :
        ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2 =
          (∑ ik ∈ (asymCoveredNonArcs A).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∈ S),
              p ik.1 * w ik.2) +
            ∑ ik ∈ (asymCoveredNonArcs A).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∉ S),
              p ik.1 * w ik.2 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (asymCoveredNonArcs A)
        (fun ik => ik.1 ∈ S) (fun ik => p ik.1 * w ik.2)).symm
      have hzero :
          ∑ ik ∈ (asymCoveredNonArcs A).filter (fun ik => ¬ ik.1 ∈ S), p ik.1 * w ik.2 = 0 :=
        Finset.sum_eq_zero (fun ik hik => by simp [p, (Finset.mem_filter.mp hik).2])
      rw [h1, hzero, add_zero]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((asymCoveredNonArcs A).filter (fun ik => ik.1 ∈ S)) (fun ik => ik.2 ∈ S)
        (fun ik => p ik.1 * w ik.2)).symm
      rw [h2, Finset.filter_filter, Finset.filter_filter]
    have hcov_in_eq :
        ∑ ik ∈ (asymCoveredNonArcs A).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∈ S), p ik.1 * w ik.2 =
          (∑ ik ∈ asymCoveredNonArcs AS, pS ik.1 * w ik.2.1) +
            ∑ ik ∈ (asymUncoveredNonArcs AS).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A),
              pS ik.1 * w ik.2.1 := by
      rw [← Finset.sum_union]
      · refine Finset.sum_bij (fun ik hik =>
          let hm := (Finset.mem_filter.mp hik).2
          (⟨ik.1, hm.1⟩, ⟨ik.2, hm.2⟩)) ?_ ?_ ?_ ?_
        · intro ik hik
          obtain ⟨hcA, h1, h2⟩ := Finset.mem_filter.mp hik
          have hnik : ¬ AS.rel ⟨ik.1, h1⟩ ⟨ik.2, h2⟩ :=
            (mem_asymCoveredNonArcs A ik).mp hcA |>.1
          by_cases hcS : ∃ e ∈ coveringGamma AS ⟨ik.1, h1⟩ ⟨ik.2, h2⟩, asymRel AS.rel e.1 e.2
          · exact Finset.mem_union_left _
              ((mem_asymCoveredNonArcs AS _).mpr ⟨hnik, hcS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨(mem_asymUncoveredNonArcs AS _).mpr ⟨hnik, hcS⟩, hcA⟩)
        · intro _ _ _ _ h
          exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
        · intro ik hik
          refine ⟨(ik.1.1, ik.2.1), Finset.mem_filter.mpr ⟨?_, ik.1.2, ik.2.2⟩, rfl⟩
          rcases Finset.mem_union.mp hik with hcS | huS
          · exact hcov_sub ik.1 ik.2 hcS
          · exact (Finset.mem_filter.mp huS).2
        · intro ik hik
          have h1 := (Finset.mem_filter.mp hik).2.1
          simp [p, h1]
      · rw [Finset.disjoint_left]
        intro ik hcS huS
        exact (mem_asymUncoveredNonArcs AS ik).mp (Finset.mem_filter.mp huS).1 |>.2
          ((mem_asymCoveredNonArcs AS ik).mp hcS).2
    have hpoolS := certS.pool_le
    change (∑ e ∈ asymArcs A, p e.1 * w e.2) + (∑ e ∈ symNonEdges A, uLift e) ≤
      ∑ ik ∈ asymCoveredNonArcs A, p ik.1 * w ik.2
    linarith

/-- Transport an `AsymDomHallFlowCert` along a relational equivalence `e : V ≃ W`. -/
noncomputable def asymDomHallFlowCert_transport_equiv {V W : Type*}
    [Fintype V] [Fintype W]
    (A : ReflRel V) (B : ReflRel W) (e : V ≃ W)
    (hrel : ∀ u v : V, A.rel u v ↔ B.rel (e u) (e v))
    (w p : W → ℝ)
    (cert : AsymDomHallFlowCert A (fun u => w (e u)) (fun u => p (e u))) :
    AsymDomHallFlowCert B w p := by
  classical
  have hrel_symm : ∀ x y : W, B.rel x y ↔ A.rel (e.symm x) (e.symm y) := by
    intro x y
    have h := hrel (e.symm x) (e.symm y)
    simpa using h.symm
  have hgam_iff : ∀ (i k : W) (ab : W × W),
      ab ∈ coveringGamma B i k ↔
        (e.symm ab.1, e.symm ab.2) ∈ coveringGamma A (e.symm i) (e.symm k) := by
    intro i k ab
    simp only [mem_coveringGamma, hrel_symm, ne_eq, Equiv.apply_eq_iff_eq]
  have hsymgam_iff : ∀ (i k : W) (ab : W × W),
      ab ∈ symGamma B i k ↔
        (e.symm ab.1, e.symm ab.2) ∈ symGamma A (e.symm i) (e.symm k) := by
    intro i k ab
    simp only [mem_symGamma, hgam_iff, hrel_symm]
  have hcov_iff : ∀ i k : W,
      (∃ ab ∈ coveringGamma B i k, asymRel B.rel ab.1 ab.2) ↔
        (∃ ab ∈ coveringGamma A (e.symm i) (e.symm k), asymRel A.rel ab.1 ab.2) := by
    intro i k
    constructor
    · rintro ⟨ab, hab, hasym⟩
      exact ⟨(e.symm ab.1, e.symm ab.2), (hgam_iff i k ab).mp hab,
        (hrel_symm ab.1 ab.2).mp hasym.1, fun h => hasym.2 ((hrel_symm ab.2 ab.1).mpr h)⟩
    · rintro ⟨ab, hab, hasym⟩
      refine ⟨(e ab.1, e ab.2), (hgam_iff i k (e ab.1, e ab.2)).mpr (by simpa using hab),
        (hrel ab.1 ab.2).mp hasym.1, fun h => hasym.2 ((hrel ab.2 ab.1).mpr h)⟩
  have hunc_iff : ∀ ik : W × W,
      ik ∈ asymUncoveredNonArcs B ↔
        (e.symm ik.1, e.symm ik.2) ∈ asymUncoveredNonArcs A := by
    intro ik
    simp only [mem_asymUncoveredNonArcs, hrel_symm, hcov_iff]
  have hcovN_iff : ∀ ik : W × W,
      ik ∈ asymCoveredNonArcs B ↔
        (e.symm ik.1, e.symm ik.2) ∈ asymCoveredNonArcs A := by
    intro ik
    simp only [mem_asymCoveredNonArcs, hrel_symm, hcov_iff]
  have hasym_iff : ∀ ab : W × W,
      ab ∈ asymArcs B ↔ (e.symm ab.1, e.symm ab.2) ∈ asymArcs A := by
    intro ab
    simp only [mem_asymArcs, asymRel, hrel_symm]
  have hsym_iff : ∀ ab : W × W,
      ab ∈ symNonEdges B ↔ (e.symm ab.1, e.symm ab.2) ∈ symNonEdges A := by
    intro ab
    simp only [mem_symNonEdges, esymRel, hrel_symm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (e.symm.injective h), h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun h => h1 (congrArg e.symm h), h2⟩⟩
  let eqP : (W × W) ≃ (V × V) := Equiv.prodCongr e.symm e.symm
  refine
    { f := fun ik ab => cert.f (eqP ik) (eqP ab)
      u := fun ab => cert.u (eqP ab)
      f_nonneg := fun ik ab => cert.f_nonneg _ _
      u_nonneg := fun ab => cert.u_nonneg _
      supply_sym_le := fun i k hik => ?_
      demand_sym_ge := fun a b hab => ?_
      pool_le := ?_ }
  · have hsum :
        ∑ ab ∈ symGamma B i k, cert.f (eqP (i, k)) (eqP ab) =
          ∑ ab ∈ symGamma A (e.symm i) (e.symm k), cert.f (e.symm i, e.symm k) ab :=
      Finset.sum_equiv eqP (fun ab => hsymgam_iff i k ab) (fun _ _ => rfl)
    rw [hsum]
    simpa using cert.supply_sym_le (e.symm i) (e.symm k) ((hunc_iff (i, k)).mp hik)
  · have hsum :
        ∑ ik ∈ (asymUncoveredNonArcs B).filter (fun ik => (a, b) ∈ symGamma B ik.1 ik.2),
            cert.f (eqP ik) (eqP (a, b)) =
          ∑ ik ∈ (asymUncoveredNonArcs A).filter
              (fun ik => (e.symm a, e.symm b) ∈ symGamma A ik.1 ik.2),
            cert.f ik (e.symm a, e.symm b) := by
      refine Finset.sum_equiv eqP ?_ (fun _ _ => rfl)
      rintro ⟨i', k'⟩
      simp only [Finset.mem_filter, eqP, Equiv.prodCongr_apply, Prod.map_apply, hunc_iff,
        hsymgam_iff]
    rw [hsum]
    simpa [eqP] using cert.demand_sym_ge (e.symm a) (e.symm b) ((hsym_iff (a, b)).mp hab)
  · have h1 :
        ∑ ab ∈ asymArcs B, p ab.1 * w ab.2 =
          ∑ ab ∈ asymArcs A, p (e ab.1) * w (e ab.2) :=
      Finset.sum_equiv eqP hasym_iff (fun ab _ => by simp [eqP])
    have h2 :
        ∑ ab ∈ symNonEdges B, cert.u (eqP ab) = ∑ ab ∈ symNonEdges A, cert.u ab :=
      Finset.sum_equiv eqP hsym_iff (fun _ _ => rfl)
    have h3 :
        ∑ ik ∈ asymCoveredNonArcs B, p ik.1 * w ik.2 =
          ∑ ik ∈ asymCoveredNonArcs A, p (e ik.1) * w (e ik.2) :=
      Finset.sum_equiv eqP hcovN_iff (fun ik _ => by simp [eqP])
    rw [h1, h2, h3]
    exact cert.pool_le

/-! ### Theorem 3B: Exact Lexicographic Substitution / Prime Reduction -/

/-- Lexicographic substitution `A[H_i]` of reflexive relations `H i` into a base reflexive
relation `A`. -/
def lexRel {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) : ReflRel (Σ i : I, F i) where
  rel u v := (∃ h : u.1 = v.1, (H v.1).rel (h ▸ u.2) v.2) ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl u := Or.inl ⟨rfl, (H u.1).refl u.2⟩

private lemma lexRel_same {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (x y : F i) :
    (lexRel A H).rel ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).rel x y := by
  simp [lexRel]

private lemma lexRel_ne {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i j : I} (hij : i ≠ j)
    (x : F i) (y : F j) :
    (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ ↔ A.rel i j := by
  simp [lexRel, hij]

private lemma sum_le_sum_of_support_subset {α : Type*}
    {s t : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hsub : ∀ x ∈ s, f x ≠ 0 → x ∈ t) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  classical
  calc
    ∑ x ∈ s, f x = ∑ x ∈ s.filter (fun x => f x ≠ 0), f x := (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ x ∈ t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => hsub x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
        (fun x _ _ => hf x)

private lemma coveringGamma_lexRel_same_implies_same {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩) :
    e.1.1 = i ∧ e.2.1 = i := by
  have he' := (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ e).mp he
  rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : e.2.1 = i := congrArg Sigma.fst h2
    refine ⟨?_, hb⟩
    by_contra hai
    have hAia : A.rel i e.1.1 := by
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact False.elim (hai heq.symm)
      · exact hA
    apply he'.2.1
    rw [h2]
    exact Or.inr ⟨Ne.symm hai, hAia⟩
  · have ha : e.1.1 = i := congrArg Sigma.fst h1
    refine ⟨ha, ?_⟩
    by_contra hbi
    have hAbi : A.rel e.2.1 i := by
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact False.elim (hbi heq)
      · exact hA
    apply he'.2.1
    rw [h1]
    exact Or.inr ⟨hbi, hAbi⟩

private lemma coveringGamma_lexRel_ne_implies_ne {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) (hnAik : ¬ A.rel i k)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ coveringGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩) :
    e.1.1 ≠ e.2.1 ∧ (e.1.1, e.2.1) ∈ coveringGamma A i k := by
  have he' := (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩ e).mp he
  have hab : e.1.1 ≠ e.2.1 := by
    intro hsame
    rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb : e.2.1 = k := congrArg Sigma.fst h2
      have ha : e.1.1 = k := hsame.trans hb
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact hik (heq.trans ha)
      · exact hnAik (ha ▸ hA)
    · have ha : e.1.1 = i := congrArg Sigma.fst h1
      have hb : e.2.1 = i := hsame.symm.trans ha
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact hik (hb.symm.trans heq)
      · exact hnAik (hb ▸ hA)
  refine ⟨hab, (mem_coveringGamma A i k (e.1.1, e.2.1)).mpr ⟨hab, ?_, ?_⟩⟩
  · intro hba
    exact he'.2.1 (Or.inr ⟨Ne.symm hab, hba⟩)
  · rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, congrArg Sigma.fst h2⟩
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact heq ▸ A.refl i
      · exact hA
    · right
      refine ⟨congrArg Sigma.fst h1, ?_⟩
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact heq ▸ A.refl e.2.1
      · exact hA

private lemma asymCovered_lexRel_same_iff {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i) :
    (⟨i, u⟩, ⟨i, v⟩) ∈ asymCoveredNonArcs (lexRel A H) ↔
      (u, v) ∈ asymCoveredNonArcs (H i) := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_same]
  constructor
  · rintro ⟨hnuv, ⟨⟨a, x⟩, ⟨b, y⟩⟩, he, hasym⟩
    have h := coveringGamma_lexRel_same_implies_same A H i u v he
    dsimp only at h
    rcases h with ⟨ha, hb⟩
    subst a b
    have he' := (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mp he
    refine ⟨hnuv, (x, y), (mem_coveringGamma (H i) u v (x, y)).mpr ?_,
      (lexRel_same A H i x y).mp hasym.1, (lexRel_same A H i y x).not.mp hasym.2⟩
    refine ⟨fun h => he'.1 (by dsimp only at h ⊢; rw [h]),
      (lexRel_same A H i y x).not.mp he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(lexRel_same A H i u x).mp h1, eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩
    · exact Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2, (lexRel_same A H i y v).mp h2⟩
  · rintro ⟨hnuv, ⟨x, y⟩, he, hasym⟩
    have he' := (mem_coveringGamma (H i) u v (x, y)).mp he
    refine ⟨hnuv, (⟨i, x⟩, ⟨i, y⟩),
      (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mpr ?_,
      (lexRel_same A H i x y).mpr hasym.1, (lexRel_same A H i y x).not.mpr hasym.2⟩
    refine ⟨fun h => he'.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
      (lexRel_same A H i y x).not.mpr he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨(lexRel_same A H i u x).mpr h1, rfl⟩
    · exact Or.inr ⟨rfl, (lexRel_same A H i y v).mpr h2⟩

private lemma asymCovered_lexRel_ne_iff {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (hF : ∀ i : I, Nonempty (F i))
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) :
    (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H) ↔
      (i, k) ∈ asymCoveredNonArcs A := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_ne A H hik]
  constructor
  · rintro ⟨hnAik, e, he, hasym⟩
    obtain ⟨hne, hproj⟩ := coveringGamma_lexRel_ne_implies_ne A H hik u v hnAik he
    refine ⟨hnAik, (e.1.1, e.2.1), hproj, ?_, ?_⟩
    · exact (lexRel_ne A H hne e.1.2 e.2.2).mp hasym.1
    · exact (lexRel_ne A H hne.symm e.2.2 e.1.2).not.mp hasym.2
  · rintro ⟨hnAik, ⟨a, b⟩, hab, hasym⟩
    have hab' := (mem_coveringGamma A i k (a, b)).mp hab
    rcases hab'.2.2 with ⟨hAia, hbk⟩ | ⟨hai, hAbk⟩
    · dsimp only at hbk
      subst b
      have hai : a ≠ i := fun h => hnAik (h ▸ hasym.1)
      obtain ⟨x⟩ := hF a
      refine ⟨hnAik, (⟨a, x⟩, ⟨k, v⟩),
        (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩ _).mpr ?_,
        (lexRel_ne A H hab'.1 x v).mpr hasym.1,
        (lexRel_ne A H hab'.1.symm v x).not.mpr hasym.2⟩
      refine ⟨fun h => hab'.1 (congrArg Sigma.fst h),
        (lexRel_ne A H hab'.1.symm v x).not.mpr hab'.2.1,
        Or.inl ⟨(lexRel_ne A H hai.symm u x).mpr hAia, rfl⟩⟩
    · dsimp only at hai
      subst a
      have hbk : b ≠ k := fun h => hnAik (h ▸ hasym.1)
      obtain ⟨y⟩ := hF b
      refine ⟨hnAik, (⟨i, u⟩, ⟨b, y⟩),
        (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩ _).mpr ?_,
        (lexRel_ne A H hab'.1 u y).mpr hasym.1,
        (lexRel_ne A H hab'.1.symm y u).not.mpr hasym.2⟩
      refine ⟨fun h => hab'.1 (congrArg Sigma.fst h),
        (lexRel_ne A H hab'.1.symm y u).not.mpr hab'.2.1,
        Or.inr ⟨rfl, (lexRel_ne A H hbk y v).mpr hAbk⟩⟩

private lemma asymUncovered_lexRel_same_iff {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i) :
    (⟨i, u⟩, ⟨i, v⟩) ∈ asymUncoveredNonArcs (lexRel A H) ↔
      (u, v) ∈ asymUncoveredNonArcs (H i) := by
  have hcov := asymCovered_lexRel_same_iff A H i u v
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_same] at hcov
  rw [mem_asymUncoveredNonArcs, mem_asymUncoveredNonArcs, lexRel_same]
  dsimp only at hcov ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mpr ⟨h1, hc⟩).2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mp ⟨h1, hc⟩).2⟩

private lemma asymUncovered_lexRel_ne_iff {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (hF : ∀ i : I, Nonempty (F i))
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) :
    (⟨i, u⟩, ⟨k, v⟩) ∈ asymUncoveredNonArcs (lexRel A H) ↔
      (i, k) ∈ asymUncoveredNonArcs A := by
  have hcov := asymCovered_lexRel_ne_iff hF A H hik u v
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_ne A H hik] at hcov
  rw [mem_asymUncoveredNonArcs, mem_asymUncoveredNonArcs, lexRel_ne A H hik]
  dsimp only at hcov ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mpr ⟨h1, hc⟩).2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mp ⟨h1, hc⟩).2⟩

/-- **Theorem 3B (`asymDomHallFlowCert_lexProduct`):**
Given a quotient certificate `cA : AsymDomHallFlowCert A W pA` (with fiber sums
`W i = ∑ x : F i, w ⟨i, x⟩`) and fiber certificates `cH i : AsymDomHallFlowCert (H i) (w_i) (pH i)`
with `pH i ∈ Δ(F i)`, construct the explicit product certificate `(P, F, U)` on `lexRel A H`. -/
noncomputable def asymDomHallFlowCert_lexProduct {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i))
    (w : (Σ i : I, F i) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (pA : I → ℝ) (hpA : ∀ i : I, 0 ≤ pA i)
    (pH : ∀ i : I, F i → ℝ) (hpH : ∀ i x, 0 ≤ pH i x)
    (hpH_sum : ∀ i : I, ∑ x : F i, pH i x = 1)
    (cA : AsymDomHallFlowCert A (fun i => ∑ x : F i, w ⟨i, x⟩) pA)
    (cH : ∀ i : I, AsymDomHallFlowCert (H i) (fun x => w ⟨i, x⟩) (pH i)) :
    AsymDomHallFlowCert (lexRel A H) w (fun u => pA u.1 * pH u.1 u.2) := by
  classical
  have hF_ne : ∀ i : I, Nonempty (F i) := by
    intro i
    by_contra h
    have h0 : ∑ x : F i, pH i x = 0 := Finset.sum_eq_zero (fun x _ => False.elim (h ⟨x⟩))
    linarith [hpH_sum i]
  let W : I → ℝ := fun i => ∑ x : F i, w ⟨i, x⟩
  let wNorm : ∀ i : I, F i → ℝ := fun i x => if W i = 0 then 0 else w ⟨i, x⟩ / W i
  have hW_nonneg : ∀ i : I, 0 ≤ W i := fun i => Finset.sum_nonneg (fun x _ => hw ⟨i, x⟩)
  have hwNorm_nonneg : ∀ i x, 0 ≤ wNorm i x := by
    intro i x
    simp only [wNorm]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hw ⟨i, x⟩) (hW_nonneg i)
  have hwNorm_mul_W : ∀ i x, wNorm i x * W i = w ⟨i, x⟩ := by
    intro i x
    simp only [wNorm]
    split_ifs with h0
    · rw [zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw ⟨i, y⟩)).mp h0 x
        (Finset.mem_univ x)).symm
    · exact div_mul_cancel₀ _ h0
  have hwNorm_sum : ∀ i : I, ∑ x : F i, wNorm i x = if W i = 0 then 0 else 1 := by
    intro i
    simp only [wNorm]
    split_ifs with h0
    · simp
    · rw [← Finset.sum_div]
      exact div_self h0
  have hwNorm_sum_le : ∀ i : I, ∑ x : F i, wNorm i x ≤ 1 := by
    intro i
    rw [hwNorm_sum i]
    split_ifs <;> norm_num
  let Flex : ((Σ i, F i) × (Σ i, F i)) → ((Σ i, F i) × (Σ i, F i)) → ℝ :=
    fun ik e =>
      if h1 : ik.1.1 = ik.2.1 then
        if h2 : e.1.1 = ik.1.1 then
          if h3 : e.2.1 = ik.1.1 then
            pA ik.1.1 * (cH ik.1.1).f (ik.1.2, h1.symm ▸ ik.2.2) (h2 ▸ e.1.2, h3 ▸ e.2.2)
          else 0
        else 0
      else if e.1.1 = ik.1.1 ∧ e.2.1 = ik.2.1 then
        if e.1 = ik.1 ∧ e.2 = ik.2 then
          cA.f (ik.1.1, ik.2.1) (ik.1.1, ik.2.1) * pH ik.1.1 ik.1.2 * wNorm ik.2.1 ik.2.2
        else 0
      else if e.1.1 = ik.1.1 ∧ e.2.1 ≠ ik.2.1 then
        if e.1 = ik.1 then
          cA.f (ik.1.1, ik.2.1) (ik.1.1, e.2.1) * pH ik.1.1 ik.1.2 *
            wNorm e.2.1 e.2.2 * wNorm ik.2.1 ik.2.2
        else 0
      else if e.1.1 ≠ ik.1.1 ∧ e.2.1 = ik.2.1 then
        if e.2 = ik.2 then
          cA.f (ik.1.1, ik.2.1) (e.1.1, ik.2.1) * pH ik.1.1 ik.1.2 *
            pH e.1.1 e.1.2 * wNorm ik.2.1 ik.2.2
        else 0
      else 0
  let Ulex : ((Σ i, F i) × (Σ i, F i)) → ℝ :=
    fun e =>
      if h : e.1.1 = e.2.1 then
        pA e.1.1 * (cH e.1.1).u (e.1.2, h.symm ▸ e.2.2)
      else
        cA.u (e.1.1, e.2.1) * pH e.1.1 e.1.2 * wNorm e.2.1 e.2.2
  have hFlex_nonneg : ∀ ik e, 0 ≤ Flex ik e := by
    intro ik e
    simp only [Flex]
    split_ifs
    · exact mul_nonneg (hpA _) ((cH _).f_nonneg _ _)
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _))
        (hwNorm_nonneg _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _))
        (hpH _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact le_rfl
  have hUlex_nonneg : ∀ e, 0 ≤ Ulex e := by
    intro e
    simp only [Ulex]
    split_ifs
    · exact mul_nonneg (hpA _) ((cH _).u_nonneg _)
    · exact mul_nonneg (mul_nonneg (cA.u_nonneg _) (hpH _ _)) (hwNorm_nonneg _ _)
  refine
    { f := Flex
      u := Ulex
      f_nonneg := hFlex_nonneg
      u_nonneg := hUlex_nonneg
      supply_sym_le := fun ⟨i, u⟩ ⟨k, v⟩ hik => ?_
      demand_sym_ge := fun ⟨a, x⟩ ⟨b, y⟩ hab => ?_
      pool_le := ?_ }
  · -- `(S_sym)` at `(⟨i, u⟩, ⟨k, v⟩) ∈ U_asym(lexRel A H)`.
    by_cases hik_eq : i = k
    · rcases hik_eq with rfl
      have huncH : (u, v) ∈ asymUncoveredNonArcs (H i) :=
        (asymUncovered_lexRel_same_iff A H i u v).mp hik
      have hsum :
          ∑ e ∈ symGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩, Flex (⟨i, u⟩, ⟨i, v⟩) e =
            pA i * ∑ e' ∈ symGamma (H i) u v, (cH i).f (u, v) e' := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e he =>
          have h := coveringGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he).1
          (h.1 ▸ e.1.2, h.2 ▸ e.2.2)) ?_ ?_ ?_ ?_
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have he_s := (mem_symGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mp he
          have h := coveringGamma_lexRel_same_implies_same A H i u v he_s.1
          dsimp only at h
          rcases h with ⟨ha, hb⟩
          subst a b
          have he' := (mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mp he_s.1
          refine (mem_symGamma (H i) u v (x, y)).mpr
            ⟨(mem_coveringGamma (H i) u v (x, y)).mpr ?_, (lexRel_same A H i x y).not.mp he_s.2⟩
          refine ⟨fun h => he'.1 (by dsimp only at h ⊢; rw [h]),
            (lexRel_same A H i y x).not.mp he'.2.1, ?_⟩
          rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(lexRel_same A H i u x).mp h1, eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩
          · exact Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2, (lexRel_same A H i y v).mp h2⟩
        · intro ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ he₁ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩ he₂ hEq
          have h₁ := coveringGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he₁).1
          have h₂ := coveringGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he₂).1
          dsimp only at h₁ h₂
          rcases h₁ with ⟨rfl, rfl⟩
          rcases h₂ with ⟨rfl, rfl⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          rfl
        · intro ⟨x, y⟩ hxy
          have hxy_s := (mem_symGamma (H i) u v (x, y)).mp hxy
          have hxy' := (mem_coveringGamma (H i) u v (x, y)).mp hxy_s.1
          refine ⟨(⟨i, x⟩, ⟨i, y⟩), (mem_symGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mpr
            ⟨(mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨i, v⟩ _).mpr ?_,
              (lexRel_same A H i x y).not.mpr hxy_s.2⟩, rfl⟩
          refine ⟨fun h => hxy'.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
            (lexRel_same A H i y x).not.mpr hxy'.2.1, ?_⟩
          rcases hxy'.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨(lexRel_same A H i u x).mpr h1, rfl⟩
          · exact Or.inr ⟨rfl, (lexRel_same A H i y v).mpr h2⟩
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have h := coveringGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he).1
          dsimp only at h
          rcases h with ⟨rfl, rfl⟩
          simp [Flex]
      rw [hsum]
      calc
        pA i * ∑ e' ∈ symGamma (H i) u v, (cH i).f (u, v) e'
            ≤ pA i * (pH i u * w ⟨i, v⟩) :=
          mul_le_mul_of_nonneg_left ((cH i).supply_sym_le u v huncH) (hpA i)
        _ = (pA i * pH i u) * w ⟨i, v⟩ := by ring
    · -- Inter-fiber supply: `i ≠ k`.
      have huncA : (i, k) ∈ asymUncoveredNonArcs A :=
        (asymUncovered_lexRel_ne_iff hF_ne A H hik_eq u v).mp hik
      have hnAik : ¬ A.rel i k := (mem_asymUncoveredNonArcs A (i, k)).mp huncA |>.1
      have hmaps :
          ∀ e ∈ symGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩,
            (e.1.1, e.2.1) ∈ symGamma A i k := by
        intro e he
        have he_s := (mem_symGamma _ _ _ _).mp he
        obtain ⟨hne, hproj⟩ := coveringGamma_lexRel_ne_implies_ne A H hik_eq u v hnAik he_s.1
        exact (mem_symGamma A i k _).mpr
          ⟨hproj, (lexRel_ne A H hne e.1.2 e.2.2).not.mp he_s.2⟩
      have hgroup := (Finset.sum_fiberwise_of_maps_to hmaps
        (fun e => Flex (⟨i, u⟩, ⟨k, v⟩) e)).symm
      rw [hgroup]
      have hfiber_le :
          ∀ ab ∈ symGamma A i k,
            ∑ e ∈ (symGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩).filter
                (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
              cA.f (i, k) ab * pH i u * wNorm k v := by
        rintro ⟨a, b⟩ hab
        have hbase := (mem_coveringGamma A i k (a, b)).mp ((mem_symGamma A i k (a, b)).mp hab).1
        by_cases ha : a = i
        · rcases ha with rfl
          by_cases hb : b = k
          · rcases hb with rfl
            have hle :
                ∑ e ∈ (symGamma (lexRel A H) ⟨a, u⟩ ⟨b, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨a, u⟩, ⟨b, v⟩) e ≤
                  ∑ e ∈ ({(⟨a, u⟩, ⟨b, v⟩)} : Finset ((Σ j, F j) × (Σ j, F j))),
                    Flex (⟨a, u⟩, ⟨b, v⟩) e := by
              refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e)
                (fun e hmem hne => ?_)
              have hproj := (Finset.mem_filter.mp hmem).2
              simp only [Prod.mk.injEq] at hproj
              simp only [Flex, hik_eq, hproj.1, hproj.2, ↓reduceDIte, and_self, ↓reduceIte] at hne
              split_ifs at hne with h2
              · exact Finset.mem_singleton.mpr (Prod.ext h2.1 h2.2)
              · exact False.elim (hne rfl)
            refine le_trans hle ?_
            simp [Flex, hik_eq]
          · have hle :
                ∑ e ∈ (symGamma (lexRel A H) ⟨a, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨a, u⟩, ⟨k, v⟩) e ≤
                  ∑ y : F b, cA.f (a, k) (a, b) * pH a u * wNorm b y * wNorm k v := by
              calc
                ∑ e ∈ (symGamma (lexRel A H) ⟨a, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨a, u⟩, ⟨k, v⟩) e
                    ≤ ∑ e ∈ Finset.univ.image
                        (fun y : F b => ((⟨a, u⟩ : Σ j, F j), (⟨b, y⟩ : Σ j, F j))),
                      Flex (⟨a, u⟩, ⟨k, v⟩) e := by
                  refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e) ?_
                  rintro ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne
                  have hproj := (Finset.mem_filter.mp hmem).2
                  simp only [Prod.mk.injEq] at hproj
                  rcases hproj with ⟨rfl, rfl⟩
                  simp only [Flex, hik_eq, hb, ne_eq, not_false_eq_true, and_false, and_true,
                    ↓reduceDIte, ↓reduceIte] at hne
                  split_ifs at hne with h1
                  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨y', by rw [h1]⟩
                  · exact False.elim (hne rfl)
                _ = ∑ y : F b, Flex (⟨a, u⟩, ⟨k, v⟩) (⟨a, u⟩, ⟨b, y⟩) := by
                  rw [Finset.sum_image]
                  intro _ _ _ _ h
                  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2
                _ = ∑ y : F b, cA.f (a, k) (a, b) * pH a u * wNorm b y * wNorm k v := by
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  simp [Flex, hik_eq, hb]
            refine le_trans hle ?_
            have hfac :
                ∑ y : F b, cA.f (a, k) (a, b) * pH a u * wNorm b y * wNorm k v =
                  (cA.f (a, k) (a, b) * pH a u * wNorm k v) * ∑ y : F b, wNorm b y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => by ring)
            rw [hfac]
            have hnn : 0 ≤ cA.f (a, k) (a, b) * pH a u * wNorm k v :=
              mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH a u)) (hwNorm_nonneg k v)
            simpa using mul_le_mul_of_nonneg_left (hwNorm_sum_le b) hnn
        · have hb : b = k := by
            rcases hbase.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact False.elim (ha h1)
          rcases hb with rfl
          have hle :
              ∑ e ∈ (symGamma (lexRel A H) ⟨i, u⟩ ⟨b, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨i, u⟩, ⟨b, v⟩) e ≤
                ∑ x : F a, cA.f (i, b) (a, b) * pH i u * pH a x * wNorm b v := by
            calc
              ∑ e ∈ (symGamma (lexRel A H) ⟨i, u⟩ ⟨b, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨i, u⟩, ⟨b, v⟩) e
                  ≤ ∑ e ∈ Finset.univ.image
                      (fun x : F a => ((⟨a, x⟩ : Σ j, F j), (⟨b, v⟩ : Σ j, F j))),
                    Flex (⟨i, u⟩, ⟨b, v⟩) e := by
                refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e) ?_
                rintro ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne
                have hproj := (Finset.mem_filter.mp hmem).2
                simp only [Prod.mk.injEq] at hproj
                rcases hproj with ⟨rfl, rfl⟩
                simp only [Flex, hik_eq, ha, ne_eq, not_false_eq_true, false_and, and_true,
                  ↓reduceDIte, ↓reduceIte] at hne
                split_ifs at hne with h1
                · simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨x', by rw [h1]⟩
                · exact False.elim (hne rfl)
              _ = ∑ x : F a, Flex (⟨i, u⟩, ⟨b, v⟩) (⟨a, x⟩, ⟨b, v⟩) := by
                rw [Finset.sum_image]
                intro _ _ _ _ h
                exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2
              _ = ∑ x : F a, cA.f (i, b) (a, b) * pH i u * pH a x * wNorm b v := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                simp [Flex, hik_eq, ha]
          refine le_trans hle ?_
          have hfac :
              ∑ x : F a, cA.f (i, b) (a, b) * pH i u * pH a x * wNorm b v =
                (cA.f (i, b) (a, b) * pH i u * wNorm b v) * ∑ x : F a, pH a x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          rw [hfac, hpH_sum a, mul_one]
      calc
        ∑ ab ∈ symGamma A i k,
            ∑ e ∈ (symGamma (lexRel A H) ⟨i, u⟩ ⟨k, v⟩).filter
              (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e
            ≤ ∑ ab ∈ symGamma A i k, cA.f (i, k) ab * pH i u * wNorm k v :=
          Finset.sum_le_sum hfiber_le
        _ = (∑ ab ∈ symGamma A i k, cA.f (i, k) ab) * (pH i u * wNorm k v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (pA i * W k) * (pH i u * wNorm k v) :=
          mul_le_mul_of_nonneg_right (cA.supply_sym_le i k huncA)
            (mul_nonneg (hpH i u) (hwNorm_nonneg k v))
        _ = (pA i * pH i u) * (wNorm k v * W k) := by ring
        _ = (pA i * pH i u) * w ⟨k, v⟩ := by rw [hwNorm_mul_W k v]
  · -- `(D_sym)` at `(⟨a, x⟩, ⟨b, y⟩) ∈ symNonEdges (lexRel A H)`.
    by_cases hab_eq : a = b
    · rcases hab_eq with rfl
      have hsymH : (x, y) ∈ symNonEdges (H a) := by
        have h := (mem_symNonEdges (lexRel A H) _).mp hab
        dsimp only at h
        exact (mem_symNonEdges (H a) (x, y)).mpr
          ⟨fun hxy => h.1 (by dsimp only at hxy; rw [hxy]), (lexRel_same A H a x y).not.mp h.2.1,
            (lexRel_same A H a y x).not.mp h.2.2⟩
      have hdemH := cH a |>.demand_sym_ge x y hsymH
      have hu_eq : Ulex (⟨a, x⟩, ⟨a, y⟩) = pA a * (cH a).u (x, y) := by simp [Ulex]
      have hflow_ge :
          pA a * ∑ ik ∈ (asymUncoveredNonArcs (H a)).filter
              (fun ik => (x, y) ∈ symGamma (H a) ik.1 ik.2), (cH a).f ik (x, y) ≤
            ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
              (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
              Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
        rw [Finset.mul_sum]
        have hbij :
            ∑ ik ∈ (asymUncoveredNonArcs (H a)).filter
                (fun ik => (x, y) ∈ symGamma (H a) ik.1 ik.2),
              pA a * (cH a).f ik (x, y) =
            ∑ ik ∈ ((asymUncoveredNonArcs (lexRel A H)).filter
                (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2)).filter
                (fun ik => ik.1.1 = a ∧ ik.2.1 = a),
              Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
          refine Finset.sum_bij (fun ik _ => (⟨a, ik.1⟩, ⟨a, ik.2⟩)) ?_ ?_ ?_ ?_
          · intro ⟨u, v⟩ huv
            obtain ⟨huncH, hgamH⟩ := Finset.mem_filter.mp huv
            have hgamH_s := (mem_symGamma (H a) u v (x, y)).mp hgamH
            have hgamH' := (mem_coveringGamma (H a) u v (x, y)).mp hgamH_s.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(asymUncovered_lexRel_same_iff A H a u v).mpr huncH,
                (mem_symGamma (lexRel A H) ⟨a, u⟩ ⟨a, v⟩ _).mpr
                  ⟨(mem_coveringGamma (lexRel A H) ⟨a, u⟩ ⟨a, v⟩ _).mpr ?_,
                    (lexRel_same A H a x y).not.mpr hgamH_s.2⟩⟩, rfl, rfl⟩
            refine ⟨fun h => hgamH'.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
              (lexRel_same A H a y x).not.mpr hgamH'.2.1, ?_⟩
            rcases hgamH'.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
            · exact Or.inl ⟨(lexRel_same A H a u x).mpr h1, rfl⟩
            · exact Or.inr ⟨rfl, (lexRel_same A H a y v).mpr h2⟩
          · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
            exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2)
              (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2)
          · intro ⟨⟨i₁, u⟩, ⟨i₂, v⟩⟩ hik
            obtain ⟨hmain, h1, h2⟩ := Finset.mem_filter.mp hik
            dsimp only at h1 h2
            subst i₁ i₂
            obtain ⟨huncG, hgamG⟩ := Finset.mem_filter.mp hmain
            have hgamG_s := (mem_symGamma (lexRel A H) ⟨a, u⟩ ⟨a, v⟩ _).mp hgamG
            have hgamG' := (mem_coveringGamma (lexRel A H) ⟨a, u⟩ ⟨a, v⟩ _).mp hgamG_s.1
            refine ⟨(u, v), Finset.mem_filter.mpr
              ⟨(asymUncovered_lexRel_same_iff A H a u v).mp huncG,
                (mem_symGamma (H a) u v (x, y)).mpr
                  ⟨(mem_coveringGamma (H a) u v (x, y)).mpr ?_,
                    (lexRel_same A H a x y).not.mp hgamG_s.2⟩⟩, rfl⟩
            refine ⟨fun h => hgamG'.1 (by dsimp only at h ⊢; rw [h]),
              (lexRel_same A H a y x).not.mp hgamG'.2.1, ?_⟩
            rcases hgamG'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(lexRel_same A H a u x).mp h1,
                eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩
            · exact Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2,
                (lexRel_same A H a y v).mp h2⟩
          · intro ⟨u, v⟩ _
            simp [Flex]
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ik _ _ => hFlex_nonneg ik _)
      rw [hu_eq]
      have hmul := mul_le_mul_of_nonneg_left hdemH (hpA a)
      rw [mul_add] at hmul
      have hres : pA a * pH a x * w ⟨a, y⟩ ≤ pA a * (cH a).u (x, y) +
          ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
            (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
            Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
        calc
          pA a * pH a x * w ⟨a, y⟩ = pA a * (pH a x * w ⟨a, y⟩) := by ring
          _ ≤ pA a * (cH a).u (x, y) +
                pA a * ∑ ik ∈ (asymUncoveredNonArcs (H a)).filter
                  (fun ik => (x, y) ∈ symGamma (H a) ik.1 ik.2), (cH a).f ik (x, y) := by
              convert hmul using 2
          _ ≤ pA a * (cH a).u (x, y) +
                ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
                  (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
                  Flex ik (⟨a, x⟩, ⟨a, y⟩) :=
              add_le_add le_rfl hflow_ge
      convert hres
    · -- Inter-fiber demand: `a ≠ b`.
      by_cases hWb : W b = 0
      · have hwby : w ⟨b, y⟩ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw ⟨b, z⟩)).mp hWb y (Finset.mem_univ y)
        rw [hwby, mul_zero]
        exact add_nonneg (hUlex_nonneg _) (Finset.sum_nonneg (fun ik _ => hFlex_nonneg ik _))
      · have hsymA : (a, b) ∈ symNonEdges A := by
          have h := (mem_symNonEdges (lexRel A H) _).mp hab
          exact (mem_symNonEdges A (a, b)).mpr
            ⟨hab_eq, (lexRel_ne A H hab_eq x y).not.mp h.2.1,
              (lexRel_ne A H (Ne.symm hab_eq) y x).not.mp h.2.2⟩
        have hdemA := cA.demand_sym_ge a b hsymA
        have hu_eq : Ulex (⟨a, x⟩, ⟨b, y⟩) = cA.u (a, b) * pH a x * wNorm b y := by
          simp [Ulex, hab_eq]
        have hflow_ge :
            (∑ ik ∈ (asymUncoveredNonArcs A).filter
                (fun ik => (a, b) ∈ symGamma A ik.1 ik.2),
                cA.f ik (a, b)) * (pH a x * wNorm b y) ≤
              ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
                  (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
                Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
          rw [Finset.sum_mul]
          have hmaps :
              ∀ ik ∈ ((asymUncoveredNonArcs (lexRel A H)).filter
                  (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2)),
                (ik.1.1, ik.2.1) ∈ (asymUncoveredNonArcs A).filter
                  (fun ik => (a, b) ∈ symGamma A ik.1 ik.2) := by
            rintro ⟨⟨i₁, u₁⟩, ⟨i₂, u₂⟩⟩ hik
            obtain ⟨huncG, hgamG⟩ := Finset.mem_filter.mp hik
            have hgamG_s := (mem_symGamma _ _ _ _).mp hgamG
            have hne_ik : i₁ ≠ i₂ := by
              intro hsame
              subst hsame
              have h := coveringGamma_lexRel_same_implies_same A H i₁ u₁ u₂ hgamG_s.1
              exact hab_eq (h.1.trans h.2.symm)
            have huncA := (asymUncovered_lexRel_ne_iff hF_ne A H hne_ik u₁ u₂).mp huncG
            have hnAik := (mem_asymUncoveredNonArcs A (i₁, i₂)).mp huncA |>.1
            have hproj := (coveringGamma_lexRel_ne_implies_ne A H hne_ik u₁ u₂ hnAik hgamG_s.1).2
            exact Finset.mem_filter.mpr ⟨huncA, (mem_symGamma A _ _ (a, b)).mpr
              ⟨hproj, ((mem_symNonEdges A (a, b)).mp hsymA).2.1⟩⟩
          rw [(Finset.sum_fiberwise_of_maps_to hmaps
            (fun ik => Flex ik (⟨a, x⟩, ⟨b, y⟩))).symm]
          refine Finset.sum_le_sum (fun ⟨i, k⟩ hik => ?_)
          obtain ⟨huncA, hgamA⟩ := Finset.mem_filter.mp hik
          have hgamA' :=
            (mem_coveringGamma A i k (a, b)).mp ((mem_symGamma A i k (a, b)).mp hgamA).1
          have hik_ne : i ≠ k := fun h =>
            (mem_asymUncoveredNonArcs A (i, k)).mp huncA |>.1 (h ▸ A.refl i)
          by_cases ha_i : a = i
          · rcases ha_i with rfl
            by_cases hb_k : b = k
            · rcases hb_k with rfl
              have hmem : (⟨a, x⟩, ⟨b, y⟩) ∈
                  ((asymUncoveredNonArcs (lexRel A H)).filter
                    (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2)).filter
                    (fun ik => (ik.1.1, ik.2.1) = (a, b)) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨(asymUncovered_lexRel_ne_iff hF_ne A H hik_ne x y).mpr huncA,
                    (mem_symGamma (lexRel A H) ⟨a, x⟩ ⟨b, y⟩ _).mpr
                      ⟨(mem_coveringGamma (lexRel A H) ⟨a, x⟩ ⟨b, y⟩ _).mpr
                        ⟨fun h => hab_eq (congrArg Sigma.fst h),
                          (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                          Or.inl ⟨(lexRel A H).refl _, rfl⟩⟩,
                        (lexRel_ne A H hab_eq x y).not.mpr
                          ((mem_symNonEdges A (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
              calc
                cA.f (a, b) (a, b) * (pH a x * wNorm b y)
                    = Flex (⟨a, x⟩, ⟨b, y⟩) (⟨a, x⟩, ⟨b, y⟩) := by simp [Flex, hab_eq]; ring
                _ ≤ _ := Finset.single_le_sum (fun ik _ => hFlex_nonneg ik _) hmem
            · -- Type 1: `i = a, k ≠ b`, sum over `v : F k`.
              have hAbk : A.rel b k := by
                rcases hgamA'.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact False.elim (hb_k h2)
                · exact h2
              have hsum_k :
                  cA.f (a, k) (a, b) * (pH a x * wNorm b y) ≤
                    ∑ v : F k, Flex (⟨a, x⟩, ⟨k, v⟩) (⟨a, x⟩, ⟨b, y⟩) := by
                have hWk_sum :
                    ∑ v : F k, Flex (⟨a, x⟩, ⟨k, v⟩) (⟨a, x⟩, ⟨b, y⟩) =
                      cA.f (a, k) (a, b) * (pH a x * wNorm b y) * ∑ v : F k, wNorm k v := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  simp only [Flex, hik_ne, hb_k, ne_eq, not_false_eq_true, and_false, and_true,
                    ↓reduceDIte, ↓reduceIte]
                  ring
                rw [hWk_sum, hwNorm_sum k]
                by_cases hWk : W k = 0
                · have hsupply0 := cA.supply_sym_le a k huncA
                  change ∑ e ∈ symGamma A a k, cA.f (a, k) e ≤ pA a * W k at hsupply0
                  rw [hWk, mul_zero] at hsupply0
                  have hcf_le : cA.f (a, k) (a, b) ≤ 0 :=
                    le_trans (Finset.single_le_sum (fun e _ => cA.f_nonneg (a, k) e) hgamA) hsupply0
                  have hcf0 : cA.f (a, k) (a, b) = 0 := le_antisymm hcf_le (cA.f_nonneg _ _)
                  simp [hcf0]
                · simp [hWk]
              refine le_trans hsum_k ?_
              have hbij :
                  ∑ v : F k, Flex (⟨a, x⟩, ⟨k, v⟩) (⟨a, x⟩, ⟨b, y⟩) =
                    ∑ ik ∈ Finset.univ.image
                        (fun v : F k => ((⟨a, x⟩ : Σ j, F j), (⟨k, v⟩ : Σ j, F j))),
                      Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
                rw [Finset.sum_image]
                intro _ _ _ _ h
                exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2
              rw [hbij]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => hFlex_nonneg ik _)
              intro ik hik_im
              rcases Finset.mem_image.mp hik_im with ⟨v, _, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨(asymUncovered_lexRel_ne_iff hF_ne A H hik_ne x v).mpr huncA,
                  (mem_symGamma (lexRel A H) ⟨a, x⟩ ⟨k, v⟩ _).mpr
                    ⟨(mem_coveringGamma (lexRel A H) ⟨a, x⟩ ⟨k, v⟩ _).mpr
                      ⟨fun h => hab_eq (congrArg Sigma.fst h),
                        (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                        Or.inr ⟨rfl, (lexRel_ne A H hb_k y v).mpr hAbk⟩⟩,
                      (lexRel_ne A H hab_eq x y).not.mpr
                        ((mem_symNonEdges A (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
          · -- Type 2: `a ≠ i`, hence `b = k`, sum over `u : F i`.
            have hb_k : b = k := by
              rcases hgamA'.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exact False.elim (ha_i h1)
            rcases hb_k with rfl
            have hAia : A.rel i a := by
              rcases hgamA'.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact h1
              · exact False.elim (ha_i h1)
            have hsum_i :
                cA.f (i, b) (a, b) * (pH a x * wNorm b y) =
                  ∑ u : F i, Flex (⟨i, u⟩, ⟨b, y⟩) (⟨a, x⟩, ⟨b, y⟩) := by
              have hfac :
                  ∑ u : F i, Flex (⟨i, u⟩, ⟨b, y⟩) (⟨a, x⟩, ⟨b, y⟩) =
                    cA.f (i, b) (a, b) * (pH a x * wNorm b y) * ∑ u : F i, pH i u := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                simp only [Flex, hik_ne, ha_i, ne_eq, not_false_eq_true, false_and, and_true,
                  ↓reduceDIte, ↓reduceIte]
                ring
              rw [hfac, hpH_sum i, mul_one]
            rw [hsum_i]
            have hbij :
                ∑ u : F i, Flex (⟨i, u⟩, ⟨b, y⟩) (⟨a, x⟩, ⟨b, y⟩) =
                  ∑ ik ∈ Finset.univ.image
                      (fun u : F i => ((⟨i, u⟩ : Σ j, F j), (⟨b, y⟩ : Σ j, F j))),
                    Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
              rw [Finset.sum_image]
              intro _ _ _ _ h
              exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2
            rw [hbij]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => hFlex_nonneg ik _)
            intro ik hik_im
            rcases Finset.mem_image.mp hik_im with ⟨u, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(asymUncovered_lexRel_ne_iff hF_ne A H hik_ne u y).mpr huncA,
                (mem_symGamma (lexRel A H) ⟨i, u⟩ ⟨b, y⟩ _).mpr
                  ⟨(mem_coveringGamma (lexRel A H) ⟨i, u⟩ ⟨b, y⟩ _).mpr
                    ⟨fun h => hab_eq (congrArg Sigma.fst h),
                      (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                      Or.inl ⟨(lexRel_ne A H (Ne.symm ha_i) u x).mpr hAia, rfl⟩⟩,
                    (lexRel_ne A H hab_eq x y).not.mpr
                      ((mem_symNonEdges A (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
        have hmul := mul_le_mul_of_nonneg_right hdemA (mul_nonneg (hpH a x) (hwNorm_nonneg b y))
        have hLHS : (pA a * W b) * (pH a x * wNorm b y) = (pA a * pH a x) * w ⟨b, y⟩ := by
          calc
            (pA a * W b) * (pH a x * wNorm b y) = (pA a * pH a x) * (wNorm b y * W b) := by ring
            _ = (pA a * pH a x) * w ⟨b, y⟩ := by rw [hwNorm_mul_W b y]
        rw [hLHS, add_mul] at hmul
        rw [hu_eq]
        have hres : pA a * pH a x * w ⟨b, y⟩ ≤ cA.u (a, b) * pH a x * wNorm b y +
            ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
              (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
              Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
          calc
            pA a * pH a x * w ⟨b, y⟩ ≤ cA.u (a, b) * (pH a x * wNorm b y) +
                (∑ ik ∈ (asymUncoveredNonArcs A).filter
                  (fun ik => (a, b) ∈ symGamma A ik.1 ik.2), cA.f ik (a, b)) *
                  (pH a x * wNorm b y) := by
                convert hmul using 2
            _ = cA.u (a, b) * pH a x * wNorm b y +
                (∑ ik ∈ (asymUncoveredNonArcs A).filter
                  (fun ik => (a, b) ∈ symGamma A ik.1 ik.2), cA.f ik (a, b)) *
                  (pH a x * wNorm b y) := by ring
            _ ≤ cA.u (a, b) * pH a x * wNorm b y +
                ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H)).filter
                  (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H) ik.1 ik.2),
                  Flex ik (⟨a, x⟩, ⟨b, y⟩) :=
                add_le_add le_rfl hflow_ge
        convert hres
  · -- `(Pool)` balance verification for `lexRel A H`.
    have hasym_split :
        ∑ e ∈ asymArcs (lexRel A H), (pA e.1.1 * pH e.1.1 e.1.2) * w e.2 =
          (∑ i : I, pA i * ∑ e ∈ asymArcs (H i), pH i e.1 * w ⟨i, e.2⟩) +
            ∑ e ∈ asymArcs A, pA e.1 * W e.2 := by
      rw [asymArcs, Finset.sum_filter, Finset.sum_product]
      simp_rw [Fintype.sum_sigma]
      have hsplit :
          ∀ i : I,
            ∑ x : F i, ∑ j : I, ∑ y : F j,
                (if asymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then
                  pA i * pH i x * w ⟨j, y⟩ else 0) =
              (pA i * ∑ e ∈ asymArcs (H i), pH i e.1 * w ⟨i, e.2⟩) +
                ∑ j : I, if asymRel A.rel i j then pA i * W j else 0 := by
        intro i
        rw [Finset.sum_comm]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (· = i)
          (fun j => ∑ x : F i, ∑ y : F j,
            if asymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then
              pA i * pH i x * w ⟨j, y⟩ else 0)).symm
        rw [hpart]
        congr 1
        · have hsing : (Finset.univ : Finset I).filter (· = i) = {i} := by ext j; simp
          rw [hsing, Finset.sum_singleton, asymArcs, Finset.sum_filter, Finset.sum_product,
            Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : asymRel (lexRel A H).rel ⟨i, x⟩ ⟨i, y⟩ ↔ asymRel (H i).rel x y := by
            simp [asymRel, lexRel_same]
          by_cases h : asymRel (H i).rel x y
          · simp only [hiff, h, ↓reduceIte]; ring
          · simp [hiff, h]
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hji : j = i
          · rcases hji with rfl
            have hnot : ¬ asymRel A.rel j j := fun h => h.2 h.1
            simp [hnot]
          · simp only [hji, not_false_eq_true, ↓reduceIte]
            have hiff : ∀ (x : F i) (y : F j),
                asymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ ↔ asymRel A.rel i j := fun x y => by
              simp [asymRel, lexRel_ne A H (Ne.symm hji), lexRel_ne A H hji]
            by_cases h : asymRel A.rel i j
            · simp only [h, hiff, ↓reduceIte]
              calc
                ∑ x : F i, ∑ y : F j, pA i * pH i x * w ⟨j, y⟩
                    = ∑ x : F i, (pA i * pH i x) * ∑ y : F j, w ⟨j, y⟩ :=
                  Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
                _ = (∑ x : F i, pA i * pH i x) * ∑ y : F j, w ⟨j, y⟩ := (Finset.sum_mul ..).symm
                _ = (pA i * ∑ x : F i, pH i x) * W j := by rw [← Finset.mul_sum]
                _ = pA i * W j := by rw [hpH_sum i, mul_one]
            · simp [h, hiff]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [asymArcs, Finset.sum_filter, Finset.sum_product]
    have hcov_split :
        ∑ ik ∈ asymCoveredNonArcs (lexRel A H), (pA ik.1.1 * pH ik.1.1 ik.1.2) * w ik.2 =
          (∑ i : I, pA i * ∑ ik ∈ asymCoveredNonArcs (H i), pH i ik.1 * w ⟨i, ik.2⟩) +
            ∑ ik ∈ asymCoveredNonArcs A, pA ik.1 * W ik.2 := by
      have h1 :
          ∑ ik ∈ asymCoveredNonArcs (lexRel A H), (pA ik.1.1 * pH ik.1.1 ik.1.2) * w ik.2 =
            ∑ i : I, ∑ k : I, ∑ u : F i, ∑ v : F k,
              if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H) then
                pA i * pH i u * w ⟨k, v⟩ else 0 := by
        have hsub : asymCoveredNonArcs (lexRel A H) =
            (Finset.univ ×ˢ Finset.univ).filter
              (fun ik => ik ∈ asymCoveredNonArcs (lexRel A H)) := by
          ext ik; simp
        conv_lhs => rw [hsub]
        rw [Finset.sum_filter, Finset.sum_product]
        simp_rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
      rw [h1]
      have hinner :
          ∀ i : I,
            ∑ k : I, ∑ u : F i, ∑ v : F k,
                (if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H) then
                  pA i * pH i u * w ⟨k, v⟩ else 0) =
              (pA i * ∑ ik ∈ asymCoveredNonArcs (H i), pH i ik.1 * w ⟨i, ik.2⟩) +
                ∑ k : I, if (i, k) ∈ asymCoveredNonArcs A then pA i * W k else 0 := by
        intro i
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (· = i)
          (fun k => ∑ u : F i, ∑ v : F k,
            if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H) then
              pA i * pH i u * w ⟨k, v⟩ else 0)).symm
        rw [hpart]
        congr 1
        · have hsing : (Finset.univ : Finset I).filter (· = i) = {i} := by ext k; simp
          rw [hsing, Finset.sum_singleton]
          have hsubH : asymCoveredNonArcs (H i) =
              (Finset.univ ×ˢ Finset.univ).filter
                (fun ik => ik ∈ asymCoveredNonArcs (H i)) := by ext ik; simp
          conv_rhs => rw [hsubH]
          rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases hc : (u, v) ∈ asymCoveredNonArcs (H i)
          · have hc' : (⟨i, u⟩, ⟨i, v⟩) ∈ asymCoveredNonArcs (lexRel A H) :=
              (asymCovered_lexRel_same_iff A H i u v).mpr hc
            simp only [hc, hc', ↓reduceIte]
            ring
          · have hc' : (⟨i, u⟩, ⟨i, v⟩) ∉ asymCoveredNonArcs (lexRel A H) :=
              fun h => hc ((asymCovered_lexRel_same_iff A H i u v).mp h)
            simp [hc, hc']
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hki : k = i
          · rcases hki with rfl
            have hnot : (k, k) ∉ asymCoveredNonArcs A := fun h =>
              ((mem_asymCoveredNonArcs A (k, k)).mp h).1 (A.refl k)
            simp [hnot]
          · simp only [hki, not_false_eq_true, ↓reduceIte]
            by_cases hc : (i, k) ∈ asymCoveredNonArcs A
            · simp only [hc, ↓reduceIte]
              have hiff : ∀ (u : F i) (v : F k),
                  (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H) := fun u v =>
                (asymCovered_lexRel_ne_iff hF_ne A H (Ne.symm hki) u v).mpr hc
              simp only [hiff, ↓reduceIte]
              calc
                ∑ u : F i, ∑ v : F k, pA i * pH i u * w ⟨k, v⟩
                    = ∑ u : F i, (pA i * pH i u) * ∑ v : F k, w ⟨k, v⟩ :=
                  Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
                _ = (∑ u : F i, pA i * pH i u) * ∑ v : F k, w ⟨k, v⟩ := (Finset.sum_mul ..).symm
                _ = (pA i * ∑ u : F i, pH i u) * W k := by rw [← Finset.mul_sum]
                _ = pA i * W k := by rw [hpH_sum i, mul_one]
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
              have hnot : (⟨i, u⟩, ⟨k, v⟩) ∉ asymCoveredNonArcs (lexRel A H) := fun h =>
                hc ((asymCovered_lexRel_ne_iff hF_ne A H (Ne.symm hki) u v).mp h)
              simp [hnot]
      simp_rw [hinner, Finset.sum_add_distrib]
      congr 1
      have hsubA : asymCoveredNonArcs A =
          (Finset.univ ×ˢ Finset.univ).filter (fun ik => ik ∈ asymCoveredNonArcs A) := by
        ext ik; simp
      conv_rhs => rw [hsubA]
      rw [Finset.sum_filter, Finset.sum_product]
    have hu_le :
        ∑ e ∈ symNonEdges (lexRel A H), Ulex e ≤
          (∑ i : I, pA i * ∑ e ∈ symNonEdges (H i), (cH i).u e) +
            ∑ e ∈ symNonEdges A, cA.u e := by
      have h1 :
          ∑ e ∈ symNonEdges (lexRel A H), Ulex e =
            ∑ i : I, ∑ j : I, ∑ x : F i, ∑ y : F j,
              if esymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then Ulex (⟨i, x⟩, ⟨j, y⟩) else 0 := by
        rw [symNonEdges, Finset.sum_filter, Finset.sum_product]
        simp_rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
      rw [h1]
      have hinner :
          ∀ i : I,
            ∑ j : I, ∑ x : F i, ∑ y : F j,
                (if esymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then Ulex (⟨i, x⟩, ⟨j, y⟩) else 0) ≤
              (pA i * ∑ e ∈ symNonEdges (H i), (cH i).u e) +
                ∑ j : I, if esymRel A.rel i j then cA.u (i, j) else 0 := by
        intro i
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (· = i)
          (fun j => ∑ x : F i, ∑ y : F j,
            if esymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then Ulex (⟨i, x⟩, ⟨j, y⟩) else 0)).symm
        rw [hpart]
        refine add_le_add ?_ ?_
        · have hsing : (Finset.univ : Finset I).filter (· = i) = {i} := by ext j; simp
          rw [hsing, Finset.sum_singleton, symNonEdges, Finset.sum_filter, Finset.sum_product,
            Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl (fun x _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : esymRel (lexRel A H).rel ⟨i, x⟩ ⟨i, y⟩ ↔ esymRel (H i).rel x y := by
            simp only [esymRel, lexRel_same]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h]), h2⟩,
              fun ⟨h1, h2⟩ => ⟨fun h => h1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2), h2⟩⟩
          by_cases h : esymRel (H i).rel x y
          · simp [hiff, h, Ulex]
          · simp [hiff, h]
        · rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun j _ => ?_)
          by_cases hji : j = i
          · rcases hji with rfl
            have hnot : ¬ esymRel A.rel j j := fun h => h.1 rfl
            simp [hnot]
          · simp only [hji, not_false_eq_true, ↓reduceIte]
            have hiff : ∀ (x : F i) (y : F j),
                esymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ ↔ esymRel A.rel i j := fun x y => by
              simp only [esymRel, lexRel_ne A H (Ne.symm hji), lexRel_ne A H hji]
              exact ⟨fun ⟨_, h2⟩ => ⟨Ne.symm hji, h2⟩,
                fun ⟨_, h2⟩ => ⟨fun h => hji (congrArg Sigma.fst h).symm, h2⟩⟩
            by_cases h : esymRel A.rel i j
            · simp only [h, hiff, ↓reduceIte, Ulex, Ne.symm hji, ↓reduceDIte]
              have hfac :
                  ∑ x : F i, ∑ y : F j, cA.u (i, j) * pH i x * wNorm j y =
                    cA.u (i, j) * (∑ x : F i, pH i x) * (∑ y : F j, wNorm j y) := by
                calc
                  ∑ x : F i, ∑ y : F j, cA.u (i, j) * pH i x * wNorm j y
                      = ∑ x : F i, (cA.u (i, j) * pH i x) * ∑ y : F j, wNorm j y :=
                    Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
                  _ = (∑ x : F i, cA.u (i, j) * pH i x) * ∑ y : F j, wNorm j y :=
                    (Finset.sum_mul ..).symm
                  _ = cA.u (i, j) * (∑ x : F i, pH i x) * ∑ y : F j, wNorm j y := by
                    rw [← Finset.mul_sum]
              rw [hfac, hpH_sum i, mul_one]
              simpa using mul_le_mul_of_nonneg_left (hwNorm_sum_le j) (cA.u_nonneg (i, j))
            · simp [h, hiff]
      calc
        ∑ i : I, ∑ j : I, ∑ x : F i, ∑ y : F j,
            (if esymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then Ulex (⟨i, x⟩, ⟨j, y⟩) else 0)
            ≤ ∑ i : I, ((pA i * ∑ e ∈ symNonEdges (H i), (cH i).u e) +
                ∑ j : I, if esymRel A.rel i j then cA.u (i, j) else 0) :=
          Finset.sum_le_sum (fun i _ => hinner i)
        _ = (∑ i : I, pA i * ∑ e ∈ symNonEdges (H i), (cH i).u e) +
              ∑ e ∈ symNonEdges A, cA.u e := by
          rw [Finset.sum_add_distrib, symNonEdges, Finset.sum_filter, Finset.sum_product]
    have hfib_pool :
        ∑ i : I, pA i * ((∑ e ∈ asymArcs (H i), pH i e.1 * w ⟨i, e.2⟩) +
            (∑ e ∈ symNonEdges (H i), (cH i).u e)) ≤
          ∑ i : I, pA i * ∑ ik ∈ asymCoveredNonArcs (H i), pH i ik.1 * w ⟨i, ik.2⟩ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cH i).pool_le (hpA i))
    simp only [mul_add, Finset.sum_add_distrib] at hfib_pool
    have hpoolA := cA.pool_le
    linarith

/-- **Theorem 3B (`asymDomTransshipment_of_lexProduct`):**
If `A` and every fiber `H i` admit `AsymDomHallFlowCert`s (with `pA ≥ 0, ∑ pA > 0` and
`pH i ∈ Δ(F i)`), then `lexRel A H` satisfies `AsymDomTransshipment`. -/
theorem asymDomTransshipment_of_lexProduct {I : Type*} {F : I → Type*}
    [Fintype I] [∀ i, Fintype (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i))
    (w : (Σ i : I, F i) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (pA : I → ℝ) (hpA : ∀ i : I, 0 ≤ pA i) (hpA_pos : 0 < ∑ i : I, pA i)
    (pH : ∀ i : I, F i → ℝ) (hpH : ∀ i x, 0 ≤ pH i x)
    (hpH_sum : ∀ i : I, ∑ x : F i, pH i x = 1)
    (cA : AsymDomHallFlowCert A (fun i => ∑ x : F i, w ⟨i, x⟩) pA)
    (cH : ∀ i : I, AsymDomHallFlowCert (H i) (fun x => w ⟨i, x⟩) (pH i)) :
    AsymDomTransshipment (lexRel A H) w := by
  refine asymDomHallFlowCert_implies_asymDomTransshipment (lexRel A H) w
    (fun u => pA u.1 * pH u.1 u.2) (fun u => mul_nonneg (hpA u.1) (hpH u.1 u.2)) ?_
    (asymDomHallFlowCert_lexProduct A H w hw pA hpA pH hpH hpH_sum cA cH)
  rw [Fintype.sum_sigma]
  have heq : ∑ i : I, ∑ x : F i, pA i * pH i x = ∑ i : I, pA i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hpH_sum i, mul_one]
  rw [heq]
  exact hpA_pos


/-- A reflexive relation `A` is oriented if it has no digons. -/
def IsOriented {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → A.rel u v → ¬ A.rel v u


/-- Lifted fractional vector `z'` on the independent-set blowup: `0` inside fibers and
`z(i, j)` between distinct fibers. -/
noncomputable def liftBlowupZ {V : Type*} {m : V → ℕ} (z : V × V → ℝ) :
    (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ :=
  open Classical in fun e => if e.1.1 = e.2.1 then 0 else z (e.1.1, e.2.1)

/-- Independent-set blowup preserves orientedness (digon-freeness). -/
theorem indepBlowup_preserves_oriented {V : Type*} {A : ReflRel V} (hO : IsOriented A)
    (m : V → ℕ) : IsOriented (indepBlowupRel A m) := by
  intro u v huv h1 h2
  rcases h1 with rfl | ⟨hne, hA1⟩
  · exact huv rfl
  · rcases h2 with rfl | ⟨_, hA2⟩
    · exact huv rfl
    · exact hO u.1 v.1 hne hA1 hA2

private lemma indepBlowup_relPow_proj {V : Type*} (A : ReflRel V) (m : V → ℕ) :
    ∀ k : ℕ, ∀ u v : Σ i : V, Fin (m i),
      (relPow (indepBlowupRel A m) k).rel u v → (relPow A k).rel u.1 v.1
  | 0, _, _, h => congrArg Sigma.fst h
  | k + 1, u, v, ⟨x, hux, hxv⟩ => by
    refine ⟨x.1, indepBlowup_relPow_proj A m k u x hux, ?_⟩
    rcases hxv with rfl | ⟨_, hA⟩
    · exact A.refl _
    · exact hA

/-- **Girth Preservation (`indepBlowup_preserves_girth`):**
For EVERY `q ≥ 2`, independent-set blowup preserves directed girth `> q` (`NoShortReturn q A`). -/
theorem indepBlowup_preserves_girth {V : Type*} {A : ReflRel V} {q : ℕ}
    (hgirth : NoShortReturn q A) (m : V → ℕ) :
    NoShortReturn q (indepBlowupRel A m) := by
  intro u v huv hvu
  rcases huv with rfl | ⟨hne, hA⟩
  · rfl
  · have hproj : (relPow A (q - 1)).rel v.1 u.1 := indepBlowup_relPow_proj A m (q - 1) v u hvu
    exact False.elim (hne (hgirth u.1 v.1 hA hproj))

/-- Independent-set blowup preserves bipartiteness. -/
theorem indepBlowup_preserves_bipartite {V : Type*} {A : ReflRel V} (hB : IsBipartite A)
    (m : V → ℕ) : IsBipartite (indepBlowupRel A m) := by
  obtain ⟨c, hc⟩ := hB
  refine ⟨fun u => c u.1, fun u v huv hrel => ?_⟩
  rcases hrel with rfl | ⟨hne, hA⟩
  · exact False.elim (huv rfl)
  · exact hc u.1 v.1 hne hA

/-- Lifting preserves `IsAsymDomZ`: `z|_{E_asym(A)} ≡ 1` implies
`(liftBlowupZ z)|_{E_asym(A[Δ_m])} ≡ 1`. -/
theorem indepBlowup_liftZ_isAsymDomZ {V : Type*}
    (A : ReflRel V) (m : V → ℕ) {z : V × V → ℝ} (hz : IsAsymDomZ A z) :
    IsAsymDomZ (indepBlowupRel A m) (liftBlowupZ (m := m) z) := by
  refine ⟨fun e => ?_, fun u v huv => ?_⟩
  · simp only [liftBlowupZ]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hz.1 _
  · rcases huv.1 with rfl | ⟨hne, hA⟩
    · exact False.elim (huv.2 (Or.inl rfl))
    · have hrev : ¬ A.rel v.1 u.1 := fun h => huv.2 (Or.inr ⟨hne.symm, h⟩)
      simp only [liftBlowupZ, hne, ↓reduceIte]
      exact hz.2 u.1 v.1 ⟨hA, hrev⟩

/-- **Theorem 3C (Universal Independent-Set Blowup Row Identity, `indepBlowup_transshipmentRow_eq`):**
For **EVERY** finite reflexive relation `A` (arbitrary digons and arbitrary non-edges!), every
positive integer weight vector `m : V → ℕ` (`m i > 0`), and every nonnegative `z`, the unweighted
row payoff on `A[Δ_{m_1}, ..., Δ_{m_n}]` at `liftBlowupZ z` equals the weighted row payoff on `A`
with weights `m`. -/
theorem indepBlowup_transshipmentRow_eq {V : Type*} [Fintype V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e) (x : Σ i : V, Fin (m i)) :
    transshipmentRow (indepBlowupRel A m) (fun _ => (1 : ℝ)) (liftBlowupZ (m := m) z) x =
      transshipmentRow A (fun i => (m i : ℝ)) z x.1 := by
  classical
  let A' := indepBlowupRel A m
  let z' := liftBlowupZ (m := m) z
  have hfirst :
      ∑ y ∈ compatEdges A' x, (1 : ℝ) * z' (x, y) =
        ∑ j ∈ compatEdges A x.1, (m j : ℝ) * z (x.1, j) := by
    calc
      ∑ y ∈ compatEdges A' x, (1 : ℝ) * z' (x, y)
          = ∑ y : Σ j : V, Fin (m j),
              if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
        simp only [compatEdges, one_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
      _ = ∑ j : V, ∑ b : Fin (m j),
            if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then
              z' (x, ⟨j, b⟩)
            else 0 := Fintype.sum_sigma _
      _ = ∑ j : V,
            if j ≠ x.1 ∧ ¬ A.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = x.1
        · rcases hj with rfl
          simp [z', liftBlowupZ]
        · have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
            fun b h => hj (congrArg Sigma.fst h)
          have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ A.rel j x.1 := by
            intro b
            simp [A', indepBlowupRel, hj, hne b]
          have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := by
            intro b
            simp [z', liftBlowupZ, Ne.symm hj]
          by_cases hAj : A.rel j x.1
          · simp [hj, hAj, hne, hrel]
          · simp [hj, hAj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
      _ = ∑ j ∈ compatEdges A x.1, (m j : ℝ) * z (x.1, j) := by
        rw [compatEdges, Finset.sum_filter]
  -- Intra-fiber non-arcs `(x, y)` (`y.1 = x.1`) only see intra-fiber edges, all carrying `0`.
  have hintra :
      ∀ y : Σ j : V, Fin (m j), y.1 = x.1 → ¬ A'.rel x y →
        (if h : (coveringGamma A' x y).Nonempty then (coveringGamma A' x y).sup' h z' else 0) =
          0 := by
    intro y hyx _
    have hzero : ∀ e ∈ coveringGamma A' x y, z' e = 0 := by
      rintro ⟨a, b⟩ he
      have he' := (mem_coveringGamma A' x y (a, b)).mp he
      suffices h : a.1 = b.1 by simp [z', liftBlowupZ, h]
      by_contra hab
      rcases he'.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · have hax : a.1 ≠ x.1 := by rw [← hyx]; exact hab
        have hAxa : A.rel x.1 a.1 := by
          rcases hxa with h1 | ⟨_, h2⟩
          · exact False.elim (hax (congrArg Sigma.fst h1).symm)
          · exact h2
        apply he'.2.1
        exact Or.inr ⟨by rw [hyx]; exact hax.symm, by rw [hyx]; exact hAxa⟩
      · have hby_ne : b.1 ≠ y.1 := by rw [hyx]; exact Ne.symm hab
        have hAby : A.rel b.1 y.1 := by
          rcases hby with h1 | ⟨_, h2⟩
          · exact False.elim (hby_ne (congrArg Sigma.fst h1))
          · exact h2
        apply he'.2.1
        exact Or.inr ⟨Ne.symm hab, by rw [← hyx]; exact hAby⟩
    by_cases hne : (coveringGamma A' x y).Nonempty
    · rw [dite_eq_left hne]
      refine le_antisymm (Finset.sup'_le hne _ (fun e he => (hzero e he).le)) ?_
      obtain ⟨e, he⟩ := hne
      rw [← hzero e he]
      exact Finset.le_sup' z' he
    · rw [dite_eq_right hne]
  -- Inter-fiber non-arcs `(x, y)` (`y.1 ≠ x.1`) have exact equality of `sup'`.
  have hinter :
      ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
        (if h : (coveringGamma A' x y).Nonempty then (coveringGamma A' x y).sup' h z' else 0) =
          (if h : (coveringGamma A x.1 y.1).Nonempty then
            (coveringGamma A x.1 y.1).sup' h z else 0) := by
    intro y hyx _
    refine le_antisymm ?_ ?_
    · by_cases hne : (coveringGamma A' x y).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        by_cases heq : e.1.1 = e.2.1
        · simp only [z', liftBlowupZ, heq, ↓reduceIte]
          exact nonneg_dite_sup' hz
        · have he' := (mem_coveringGamma A' x y e).mp he
          have hproj : (e.1.1, e.2.1) ∈ coveringGamma A x.1 y.1 := by
            refine (mem_coveringGamma A x.1 y.1 (e.1.1, e.2.1)).mpr
              ⟨heq, fun hrev => he'.2.1 (Or.inr ⟨Ne.symm heq, hrev⟩), ?_⟩
            rcases he'.2.2 with ⟨hxa, hby⟩ | ⟨hax, hby⟩
            · left
              refine ⟨?_, congrArg Sigma.fst hby⟩
              rcases hxa with h1 | ⟨_, h2⟩
              · rw [congrArg Sigma.fst h1]; exact A.refl _
              · exact h2
            · right
              refine ⟨congrArg Sigma.fst hax, ?_⟩
              rcases hby with h1 | ⟨_, h2⟩
              · rw [congrArg Sigma.fst h1]; exact A.refl _
              · exact h2
          simp only [z', liftBlowupZ, heq, ↓reduceIte]
          exact le_dite_sup' hproj
      · rw [dite_eq_right hne]
        exact nonneg_dite_sup' hz
    · by_cases hne : (coveringGamma A x.1 y.1).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun ⟨a, b⟩ he => ?_)
        have he' := (mem_coveringGamma A x.1 y.1 (a, b)).mp he
        rcases he'.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · by_cases hax : a = x.1
          · rcases hax with rfl
            have hmem : (x, y) ∈ coveringGamma A' x y := by
              refine (mem_coveringGamma A' x y (x, y)).mpr
                ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, rfl⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact hyx (congrArg Sigma.fst h1)
              · exact he'.2.1 h2
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftBlowupZ, Ne.symm hyx]
            rw [← hval]
            exact le_dite_sup' hmem
          · let a' : Σ j : V, Fin (m j) := ⟨a, ⟨0, hm a⟩⟩
            have hmem : (a', y) ∈ coveringGamma A' x y := by
              refine (mem_coveringGamma A' x y (a', y)).mpr
                ⟨fun h => he'.1 (congrArg Sigma.fst h), ?_,
                  Or.inl ⟨Or.inr ⟨Ne.symm hax, hxa⟩, rfl⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact he'.1 (congrArg Sigma.fst h1).symm
              · exact he'.2.1 h2
            have hval : z' (a', y) = z (a, y.1) := by simp [z', liftBlowupZ, a', he'.1]
            rw [← hval]
            exact le_dite_sup' hmem
        · by_cases hby_eq : b = y.1
          · rcases hby_eq with rfl
            have hmem : (x, y) ∈ coveringGamma A' x y := by
              refine (mem_coveringGamma A' x y (x, y)).mpr
                ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, rfl⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact hyx (congrArg Sigma.fst h1)
              · exact he'.2.1 h2
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftBlowupZ, Ne.symm hyx]
            rw [← hval]
            exact le_dite_sup' hmem
          · let b' : Σ j : V, Fin (m j) := ⟨b, ⟨0, hm b⟩⟩
            have hmem : (x, b') ∈ coveringGamma A' x y := by
              refine (mem_coveringGamma A' x y (x, b')).mpr
                ⟨fun h => he'.1 (congrArg Sigma.fst h), ?_,
                  Or.inr ⟨rfl, Or.inr ⟨hby_eq, hby⟩⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact he'.1 (congrArg Sigma.fst h1).symm
              · exact he'.2.1 h2
            have hval : z' (x, b') = z (x.1, b) := by simp [z', liftBlowupZ, b', he'.1]
            rw [← hval]
            exact le_dite_sup' hmem
      · rw [dite_eq_right hne]
        exact nonneg_dite_sup' (fun e => by
          simp only [z', liftBlowupZ]
          split_ifs
          · exact le_rfl
          · exact hz _)
  have hsecond :
      ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
          (1 : ℝ) * (if h : (coveringGamma A' x y).Nonempty then
            (coveringGamma A' x y).sup' h z' else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
          (m k : ℝ) * (if h : (coveringGamma A x.1 k).Nonempty then
            (coveringGamma A x.1 k).sup' h z else 0) := by
    calc
      ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
          (1 : ℝ) * (if h : (coveringGamma A' x y).Nonempty then
            (coveringGamma A' x y).sup' h z' else 0)
          = ∑ y : Σ k : V, Fin (m k),
              if ¬ A'.rel x y then
                if h : (coveringGamma A' x y).Nonempty then
                  (coveringGamma A' x y).sup' h z' else 0
              else 0 := by
        simp only [one_mul, Finset.sum_filter]
      _ = ∑ k : V, ∑ v : Fin (m k),
            if ¬ A'.rel x ⟨k, v⟩ then
              if h : (coveringGamma A' x ⟨k, v⟩).Nonempty then
                (coveringGamma A' x ⟨k, v⟩).sup' h z' else 0
            else 0 := Fintype.sum_sigma _
      _ = ∑ k : V,
            if ¬ A.rel x.1 k then
              (m k : ℝ) * (if h : (coveringGamma A x.1 k).Nonempty then
                (coveringGamma A x.1 k).sup' h z else 0)
            else 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hkx : k = x.1
        · rcases hkx with rfl
          simp only [A.refl, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero (fun v _ => ?_)
          by_cases hrel : ¬ A'.rel x ⟨x.1, v⟩
          · rw [ite_eq_left hrel, hintra ⟨x.1, v⟩ rfl hrel]
          · rw [ite_eq_right hrel]
        · have hne : ∀ v : Fin (m k), x ≠ (⟨k, v⟩ : Σ j, Fin (m j)) :=
            fun v h => hkx (congrArg Sigma.fst h).symm
          have hrel_iff : ∀ v : Fin (m k), A'.rel x ⟨k, v⟩ ↔ A.rel x.1 k := by
            intro v
            simp [A', indepBlowupRel, Ne.symm hkx, hne v]
          by_cases hAk : A.rel x.1 k
          · simp [hAk, hrel_iff]
          · simp only [hAk, not_false_eq_true, ↓reduceIte]
            calc
              (∑ v : Fin (m k),
                  if ¬ A'.rel x ⟨k, v⟩ then
                    if h : (coveringGamma A' x ⟨k, v⟩).Nonempty then
                      (coveringGamma A' x ⟨k, v⟩).sup' h z' else 0
                  else 0)
                  = ∑ _v : Fin (m k),
                      (if h : (coveringGamma A x.1 k).Nonempty then
                        (coveringGamma A x.1 k).sup' h z else 0) := by
                refine Finset.sum_congr rfl (fun v _ => ?_)
                have hn : ¬ A'.rel x ⟨k, v⟩ := by rwa [hrel_iff v]
                rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
              _ = (m k : ℝ) * (if h : (coveringGamma A x.1 k).Nonempty then
                    (coveringGamma A x.1 k).sup' h z else 0) := by
                simp [Finset.sum_const, Fintype.card_fin]
      _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
            (m k : ℝ) * (if h : (coveringGamma A x.1 k).Nonempty then
              (coveringGamma A x.1 k).sup' h z else 0) := by
        rw [Finset.sum_filter]
  simp only [transshipmentRow]
  change (∑ y ∈ compatEdges A' x, (1 : ℝ) * z' (x, y)) -
      (∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
        (1 : ℝ) * (if h : (coveringGamma A' x y).Nonempty then
          (coveringGamma A' x y).sup' h z' else 0)) = _
  rw [hfirst, hsecond]

private lemma transshipmentRow_scale_weight {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V) (c : ℝ) :
    transshipmentRow A (fun v => c * w v) z i = c * transshipmentRow A w z i := by
  classical
  simp only [transshipmentRow, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => by ring)

private lemma transshipmentRow_lipschitz_weight {V : Type*} [Fintype V]
    (A : ReflRel V) (w₁ w₂ : V → ℝ) {z : V × V → ℝ}
    (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) (i : V) {ε : ℝ}
    (hdiff : ∀ v : V, |w₁ v - w₂ v| ≤ ε) :
    transshipmentRow A w₁ z i - transshipmentRow A w₂ z i ≤ 2 * (Fintype.card V : ℝ) * ε := by
  classical
  have hM_le : ∀ k : V,
      0 ≤ (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0) ∧
        (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0) ≤ 1 := by
    intro k
    refine ⟨nonneg_dite_sup' (fun e => (hz e).1), ?_⟩
    by_cases hne : (coveringGamma A i k).Nonempty
    · rw [dite_eq_left hne]
      exact Finset.sup'_le hne _ (fun e _ => (hz e).2)
    · rw [dite_eq_right hne]
      exact zero_le_one
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hdiff i)
  have h1 :
      (∑ j ∈ compatEdges A i, w₁ j * z (i, j)) -
        (∑ j ∈ compatEdges A i, w₂ j * z (i, j)) ≤ (Fintype.card V : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ j ∈ compatEdges A i, (w₁ j * z (i, j) - w₂ j * z (i, j))
          ≤ ∑ _j ∈ compatEdges A i, ε := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hsub : w₁ j * z (i, j) - w₂ j * z (i, j) = (w₁ j - w₂ j) * z (i, j) := by ring
        rw [hsub]
        calc
          (w₁ j - w₂ j) * z (i, j) ≤ |w₁ j - w₂ j| * z (i, j) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hz (i, j)).1
          _ ≤ ε * 1 := mul_le_mul (hdiff j) (hz (i, j)).2 (hz (i, j)).1 hε
          _ = ε := mul_one ε
      _ = ((compatEdges A i).card : ℝ) * ε := by simp [Finset.sum_const]
      _ ≤ (Fintype.card V : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact_mod_cast Finset.card_le_univ (compatEdges A i)
  have h2 :
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w₂ k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0)) -
        (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w₁ k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0)) ≤
        (Fintype.card V : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          (w₂ k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0) -
            w₁ k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0))
          ≤ ∑ _k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), ε := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        set M := if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0
        have hsub : w₂ k * M - w₁ k * M = (w₂ k - w₁ k) * M := by ring
        rw [hsub]
        have habs : w₂ k - w₁ k ≤ |w₁ k - w₂ k| := by
          rw [abs_sub_comm]; exact le_abs_self _
        calc
          (w₂ k - w₁ k) * M ≤ |w₁ k - w₂ k| * M :=
            mul_le_mul_of_nonneg_right habs (hM_le k).1
          _ ≤ ε * 1 := mul_le_mul (hdiff k) (hM_le k).2 (hM_le k).1 hε
          _ = ε := mul_one ε
      _ = ((Finset.univ.filter (fun k => ¬ A.rel i k)).card : ℝ) * ε := by simp [Finset.sum_const]
      _ ≤ (Fintype.card V : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact_mod_cast Finset.card_le_univ _
  simp only [transshipmentRow]
  linarith

private lemma blowup_rational_approx {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1)
    (hpos : ∀ i : V, 0 < transshipmentRow A w z i) :
    ∃ (m : V → ℕ), (∀ v : V, 0 < m v) ∧
      ∀ x : Σ i : V, Fin (m i),
        0 < transshipmentRow (indepBlowupRel A m) (fun _ => (1 : ℝ)) (liftBlowupZ (m := m) z) x := by
  classical
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i : V => transshipmentRow A w z i) Finset.univ_nonempty
  set δ : ℝ := transshipmentRow A w z i₀
  have hδ_pos : 0 < δ := hpos i₀
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  let ε : ℝ := δ / (4 * (Fintype.card V : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hrat_ex : ∀ v : V, ∃ q : ℚ, w v < (q : ℝ) ∧ (q : ℝ) < w v + ε :=
    fun v => exists_rat_btwn (by linarith : w v < w v + ε)
  choose q hq_gt hq_lt using hrat_ex
  have hq_pos : ∀ v : V, (0 : ℚ) < q v := by
    intro v
    have : (0 : ℝ) < (q v : ℝ) := lt_of_le_of_lt (hw v) (hq_gt v)
    exact_mod_cast this
  let D : ℕ := ∏ v : V, (q v).den
  have hD_pos : 0 < D := Finset.prod_pos (fun v _ => (q v).pos)
  let m : V → ℕ := fun v => (q v).num.toNat * (D / (q v).den)
  have hm_pos : ∀ v : V, 0 < m v := by
    intro v
    have hnum_pos : 0 < (q v).num := Rat.num_pos.mpr (hq_pos v)
    have htoNat_pos : 0 < (q v).num.toNat := by omega
    have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hdiv_pos : 0 < D / (q v).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (q v).pos
    exact Nat.mul_pos htoNat_pos hdiv_pos
  have hm_eq : ∀ v : V, (m v : ℝ) = (D : ℝ) * (q v : ℝ) := by
    intro v
    have hnum_nonneg : 0 ≤ (q v).num := le_of_lt (Rat.num_pos.mpr (hq_pos v))
    have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hD_eq : ((D / (q v).den : ℕ) : ℝ) * ((q v).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((q v).den : ℝ) ≠ 0 := by exact_mod_cast (q v).pos.ne'
    have hrat_cast : (q v : ℝ) = ((q v).num : ℝ) / ((q v).den : ℝ) := Rat.cast_def (q v)
    have hnum_cast : (((q v).num.toNat : ℕ) : ℝ) = ((q v).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    rw [Nat.cast_mul, hnum_cast, hrat_cast]
    field_simp [hden_ne]
    rw [mul_assoc, hD_eq]
  refine ⟨m, hm_pos, fun x => ?_⟩
  rw [indepBlowup_transshipmentRow_eq A m hm_pos z (fun e => (hz e).1) x]
  have hfun : (fun v : V => (m v : ℝ)) = (fun v : V => (D : ℝ) * (q v : ℝ)) := funext hm_eq
  rw [hfun, transshipmentRow_scale_weight]
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hdiff : ∀ v : V, |w v - (q v : ℝ)| ≤ ε := by
    intro v
    rw [abs_le]
    constructor <;> linarith [hq_gt v, hq_lt v]
  have hlip := transshipmentRow_lipschitz_weight A w (fun v => (q v : ℝ)) hz x.1 hdiff
  have hbound : 2 * (Fintype.card V : ℝ) * ε = δ / 2 := by
    simp only [ε]
    field_simp [hcard_pos.ne']
    ring
  have hx_ge : δ ≤ transshipmentRow A w z x.1 := hmin x.1 (Finset.mem_univ x.1)
  have hq_pos_row : 0 < transshipmentRow A (fun v => (q v : ℝ)) z x.1 := by linarith
  exact mul_pos hD_pos_r hq_pos_row

/-- Generic unweighted ↔ real-weighted equivalence for `AsymDomTransshipment` on any class `P` closed
under independent-set blowups (including all reflexive, oriented, girth `> q`, and bipartite). -/
theorem unweighted_iff_realWeighted_asymDom_of_closed
    (P : ∀ (V : Type) [Fintype V], ReflRel V → Prop)
    (hP_closed : ∀ (V : Type) [Fintype V] (A : ReflRel V) (m : V → ℕ),
      P V A → P (Σ i : V, Fin (m i)) (indepBlowupRel A m)) :
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
      P V A → AsymDomTransshipment A (fun _ => (1 : ℝ))) ↔
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
      P V A → (∀ v : V, 0 ≤ w v) → AsymDomTransshipment A w) := by
  constructor
  · intro hunw V _ _ A w hPA hw z hz
    by_contra hpos
    push Not at hpos
    obtain ⟨m, hm_pos, hbl_pos⟩ := blowup_rational_approx A w hw z hz.1 hpos
    have : Nonempty (Σ i : V, Fin (m i)) := ⟨⟨Classical.arbitrary V, ⟨0, hm_pos _⟩⟩⟩
    obtain ⟨x, hx⟩ :=
      hunw (Σ i : V, Fin (m i)) (indepBlowupRel A m) (hP_closed V A m hPA)
        (liftBlowupZ (m := m) z) (indepBlowup_liftZ_isAsymDomZ A m hz)
    linarith [hbl_pos x]
  · intro hreal V _ _ A hPA
    exact hreal V A (fun _ => 1) hPA (fun _ => zero_le_one)

/-- Generic unweighted ↔ real-weighted equivalence for full `BilateralTransshipment` on any class `P`
closed under independent-set blowups (including all oriented, girth `> q`, and bipartite). -/
theorem unweighted_iff_realWeighted_bilateral_of_closed
    (P : ∀ (V : Type) [Fintype V], ReflRel V → Prop)
    (hP_closed : ∀ (V : Type) [Fintype V] (A : ReflRel V) (m : V → ℕ),
      P V A → P (Σ i : V, Fin (m i)) (indepBlowupRel A m)) :
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
      P V A → BilateralTransshipment A (fun _ => (1 : ℝ))) ↔
    (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
      P V A → (∀ v : V, 0 ≤ w v) → BilateralTransshipment A w) := by
  constructor
  · intro hunw V _ _ A w hPA hw z hz
    by_contra hpos
    push Not at hpos
    obtain ⟨m, hm_pos, hbl_pos⟩ := blowup_rational_approx A w hw z hz hpos
    have : Nonempty (Σ i : V, Fin (m i)) := ⟨⟨Classical.arbitrary V, ⟨0, hm_pos _⟩⟩⟩
    have hz' : ∀ e, 0 ≤ liftBlowupZ (m := m) z e ∧ liftBlowupZ (m := m) z e ≤ 1 := by
      intro e
      simp only [liftBlowupZ]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hz _
    obtain ⟨x, hx⟩ :=
      hunw (Σ i : V, Fin (m i)) (indepBlowupRel A m) (hP_closed V A m hPA)
        (liftBlowupZ (m := m) z) hz'
    linarith [hbl_pos x]
  · intro hreal V _ _ A hPA
    exact hreal V A (fun _ => 1) hPA (fun _ => zero_le_one)

/-- **Theorem 3C (`unweighted_iff_realWeighted_oriented_and_asymDom`):**
Simultaneous unweighted ↔ real-weighted equivalence via Universal Independent-Set Blowup for:
1. `AsymDomTransshipment` across ALL finite reflexive digraphs (arbitrary digons & non-edges);
2. `BilateralTransshipment` across ALL finite oriented digraphs;
3. `AsymDomTransshipment` across ALL finite girth-`> q` digraphs (for every `q ≥ 2`);
4. `AsymDomTransshipment` across ALL finite bipartite digraphs. -/
theorem unweighted_iff_realWeighted_oriented_and_asymDom :
    ((∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
        AsymDomTransshipment A (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        (∀ v : V, 0 ≤ w v) → AsymDomTransshipment A w)) ∧
    ((∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
        IsOriented A → BilateralTransshipment A (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        IsOriented A → (∀ v : V, 0 ≤ w v) → BilateralTransshipment A w)) ∧
    (∀ q : ℕ,
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
        NoShortReturn q A → AsymDomTransshipment A (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        NoShortReturn q A → (∀ v : V, 0 ≤ w v) → AsymDomTransshipment A w)) ∧
    ((∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V),
        IsBipartite A → AsymDomTransshipment A (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        IsBipartite A → (∀ v : V, 0 ≤ w v) → AsymDomTransshipment A w)) := by
  refine ⟨?_, ?_, fun q => ?_, ?_⟩
  · have h := unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    simpa using h
  · exact unweighted_iff_realWeighted_bilateral_of_closed
      (fun _ _ A => IsOriented A)
      (fun _ _ _ m hO => indepBlowup_preserves_oriented hO m)
  · exact unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ A => NoShortReturn q A)
      (fun _ _ _ m hg => indepBlowup_preserves_girth hg m)
  · exact unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ A => IsBipartite A)
      (fun _ _ _ m hB => indepBlowup_preserves_bipartite hB m)


/-- A reflexive relation `A` is quasi-transitive if every directed 2-path induces an arc in at
least one direction (`A u v → A v w → A u w ∨ A w u`). -/
def IsQuasiTransitive {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v w : V, A.rel u v → A.rel v w → A.rel u w ∨ A.rel w u

/-- Strong connectivity of a reflexive relation `A`. -/
def IsStronglyConnected {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen A.rel u v

/-- Connectedness of the undirected symmetric non-edge graph `G = (V, E_sym(A))`. -/
def IsEsymConnected {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (esymRel A.rel) u v

private lemma esymRel_symm {V : Type*} {A : V → V → Prop} {u v : V} (h : esymRel A u v) :
    esymRel A v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma reflTransGen_esymRel_symm {V : Type*} {A : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen (esymRel A) u v) :
    Relation.ReflTransGen (esymRel A) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (esymRel_symm hbc) ih

/-- Connected-component setoid of the undirected symmetric non-edge graph `(V, E_sym(A))`. -/
def esymSetoid {V : Type*} (A : ReflRel V) : Setoid V where
  r u v := Relation.ReflTransGen (esymRel A.rel) u v
  iseqv :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := reflTransGen_esymRel_symm
      trans := Relation.ReflTransGen.trans }

/-- Quotient relation on the connected components of `(V, E_sym(A))`. -/
noncomputable def esymQuotient {V : Type*} (A : ReflRel V) :
    ReflRel (Quotient (esymSetoid A)) where
  rel q₁ q₂ := q₁ = q₂ ∨ A.rel q₁.out q₂.out
  refl _ := Or.inl rfl

private lemma esymStep_module {V : Type*} {A : ReflRel V} (hQT : IsQuasiTransitive A)
    {x x' y : V} (hxx' : esymRel A.rel x x')
    (hxy_ncomp : ¬ Relation.ReflTransGen (esymRel A.rel) x y) :
    (A.rel x y ↔ A.rel x' y) ∧ (A.rel y x ↔ A.rel y x') := by
  have hx'y_ncomp : ¬ Relation.ReflTransGen (esymRel A.rel) x' y :=
    fun h => hxy_ncomp (Relation.ReflTransGen.head hxx' h)
  have hxy_comp : A.rel x y ∨ A.rel y x := by
    by_contra h
    push Not at h
    have hne : x ≠ y := fun heq => hxy_ncomp (heq ▸ Relation.ReflTransGen.refl)
    exact hxy_ncomp (Relation.ReflTransGen.single ⟨hne, h.1, h.2⟩)
  have hx'y_comp : A.rel x' y ∨ A.rel y x' := by
    by_contra h
    push Not at h
    have hne : x' ≠ y := fun heq => hx'y_ncomp (heq ▸ Relation.ReflTransGen.refl)
    exact hx'y_ncomp (Relation.ReflTransGen.single ⟨hne, h.1, h.2⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hxy
    by_contra hnx'y
    have hyx' : A.rel y x' := hx'y_comp.resolve_left hnx'y
    rcases hQT x y x' hxy hyx' with h1 | h2
    · exact hxx'.2.1 h1
    · exact hxx'.2.2 h2
  · intro hx'y
    by_contra hnxy
    have hyx : A.rel y x := hxy_comp.resolve_left hnxy
    rcases hQT x' y x hx'y hyx with h1 | h2
    · exact hxx'.2.2 h1
    · exact hxx'.2.1 h2
  · intro hyx
    by_contra hnyx'
    have hx'y : A.rel x' y := hx'y_comp.resolve_right hnyx'
    rcases hQT x' y x hx'y hyx with h1 | h2
    · exact hxx'.2.2 h1
    · exact hxx'.2.1 h2
  · intro hyx'
    by_contra hnyx
    have hxy : A.rel x y := hxy_comp.resolve_right hnyx
    rcases hQT x y x' hxy hyx' with h1 | h2
    · exact hxx'.2.1 h1
    · exact hxx'.2.2 h2

private lemma esymPath_module {V : Type*} {A : ReflRel V} (hQT : IsQuasiTransitive A)
    {x x' y : V} (hpath : Relation.ReflTransGen (esymRel A.rel) x x')
    (hxy : ¬ Relation.ReflTransGen (esymRel A.rel) x y) :
    (A.rel x y ↔ A.rel x' y) ∧ (A.rel y x ↔ A.rel y x') := by
  induction hpath with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | @tail b c hab hbc ih =>
    have hby : ¬ Relation.ReflTransGen (esymRel A.rel) b y :=
      fun h => hxy (Relation.ReflTransGen.trans hab h)
    have hstep := esymStep_module hQT hbc hby
    exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

/-- **Lemma QT.1(a) (`esymComp_isModule`):**
In any quasi-transitive reflexive digraph `A`, every connected component of `(V, E_sym(A))` is a
module: for vertices in distinct components, `A.rel x y` depends only on their components. -/
theorem esymComp_isModule {V : Type*} {A : ReflRel V} (hQT : IsQuasiTransitive A)
    {x x' y y' : V}
    (hx : Quotient.mk (esymSetoid A) x = Quotient.mk (esymSetoid A) x')
    (hy : Quotient.mk (esymSetoid A) y = Quotient.mk (esymSetoid A) y')
    (hne : Quotient.mk (esymSetoid A) x ≠ Quotient.mk (esymSetoid A) y) :
    A.rel x y ↔ A.rel x' y' := by
  have hxx' : Relation.ReflTransGen (esymRel A.rel) x x' := Quotient.exact hx
  have hyy' : Relation.ReflTransGen (esymRel A.rel) y y' := Quotient.exact hy
  have hxy : ¬ Relation.ReflTransGen (esymRel A.rel) x y := fun h => hne (Quotient.sound h)
  have hx'y : ¬ Relation.ReflTransGen (esymRel A.rel) y x' :=
    fun h => hxy (Relation.ReflTransGen.trans hxx' (reflTransGen_esymRel_symm h))
  exact (esymPath_module hQT hxx' hxy).1.trans (esymPath_module hQT hyy' hx'y).2

/-- **Lemma QT.1(b) (`esymQuotient_isSemicomplete`):**
The quotient `esymQuotient A` of a quasi-transitive reflexive digraph by its `E_sym`-components is
semicomplete, and coincides with `A` between distinct components. -/
theorem esymQuotient_isSemicomplete {V : Type*} {A : ReflRel V} (hQT : IsQuasiTransitive A) :
    IsSemicomplete (esymQuotient A) ∧
      ∀ x y : V, Quotient.mk (esymSetoid A) x ≠ Quotient.mk (esymSetoid A) y →
        ((esymQuotient A).rel (Quotient.mk (esymSetoid A) x) (Quotient.mk (esymSetoid A) y) ↔
          A.rel x y) := by
  refine ⟨fun q₁ q₂ => ?_, fun x y hne => ?_⟩
  · by_cases hq : q₁ = q₂
    · exact Or.inl (Or.inl hq)
    · have hnot : ¬ Relation.ReflTransGen (esymRel A.rel) q₁.out q₂.out := by
        intro h
        apply hq
        have h1 : Quotient.mk (esymSetoid A) q₁.out = Quotient.mk (esymSetoid A) q₂.out :=
          Quotient.sound h
        simpa [Quotient.out_eq] using h1
      by_contra h
      push Not at h
      have hne_out : q₁.out ≠ q₂.out := fun heq => hnot (heq ▸ Relation.ReflTransGen.refl)
      have h1 : ¬ A.rel q₁.out q₂.out := fun hA => h.1 (Or.inr hA)
      have h2 : ¬ A.rel q₂.out q₁.out := fun hA => h.2 (Or.inr hA)
      exact hnot (Relation.ReflTransGen.single ⟨hne_out, h1, h2⟩)
  · simp only [esymQuotient, hne, false_or]
    have h1 : Quotient.mk (esymSetoid A) (Quotient.mk (esymSetoid A) x).out =
        Quotient.mk (esymSetoid A) x := Quotient.out_eq _
    have h2 : Quotient.mk (esymSetoid A) (Quotient.mk (esymSetoid A) y).out =
        Quotient.mk (esymSetoid A) y := Quotient.out_eq _
    exact esymComp_isModule hQT h1 h2 (by rwa [h1, h2])

private def relPowRaw {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0 => Eq
  | k + 1 => fun u v => ∃ x : V, relPowRaw R k u x ∧ R x v

private lemma reflTransGen_iff_exists_relPow {V : Type*} (R : V → V → Prop) (u v : V) :
    Relation.ReflTransGen R u v ↔ ∃ d : ℕ, relPowRaw R d u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d + 1, _, hd, hbc⟩
  · rintro ⟨d, hd⟩
    induction d generalizing v with
    | zero =>
      cases hd
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      obtain ⟨x, hux, hxv⟩ := hd
      exact Relation.ReflTransGen.tail (ih x hux) hxv

/-- Every connected finite undirected graph on `|V| ≥ 2` vertices has a non-cut vertex `x`
(any vertex at maximum graph distance from a fixed root `r`). -/
private lemma connected_exists_nonCutVertex {V : Type*} [Fintype V]
    (R : V → V → Prop) (hR_symm : ∀ u v : V, R u v → R v u)
    (hcard : 2 ≤ Fintype.card V)
    (hconn : ∀ u v : V, Relation.ReflTransGen R u v) :
    ∃ x : V, ∀ u v : V, u ≠ x → v ≠ x →
      Relation.ReflTransGen (fun a b => a ≠ x ∧ b ≠ x ∧ R a b) u v := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  have hreach : ∀ u : V, ∃ d : ℕ, relPowRaw R d r u :=
    fun u => (reflTransGen_iff_exists_relPow R r u).mp (hconn r u)
  let dist : V → ℕ := fun u => Nat.find (hreach u)
  obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image Finset.univ dist ⟨r, Finset.mem_univ r⟩
  have hdist_r : dist r = 0 := by
    have hle : dist r ≤ 0 := Nat.find_min' (hreach r) rfl
    omega
  have hx_ne_r : x ≠ r := by
    intro hxr
    have hcard_er : 0 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_er
    have hyr : y ≠ r := (Finset.mem_erase.mp hy).1
    have hdy_pos : 0 < dist y := by
      by_contra h0
      have hd0 : dist y = 0 := by omega
      have hspec := Nat.find_spec (hreach y)
      change relPowRaw R (dist y) r y at hspec
      rw [hd0] at hspec
      exact hyr hspec.symm
    have hle : dist y ≤ dist x := hx_max y (Finset.mem_univ y)
    rw [hxr, hdist_r] at hle
    omega
  let Rx : V → V → Prop := fun a b => a ≠ x ∧ b ≠ x ∧ R a b
  have hRx_symm : ∀ a b : V, Rx a b → Rx b a := fun a b ⟨h1, h2, h3⟩ => ⟨h2, h1, hR_symm a b h3⟩
  have hpath_r :
      ∀ d : ℕ, ∀ u : V, u ≠ x → relPowRaw R d r u → d = dist u → Relation.ReflTransGen Rx r u := by
    intro d
    induction d with
    | zero =>
      intro u _ h0 _
      cases h0
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro u hux hdu hdist_u
      obtain ⟨v, hrv, hvu⟩ := hdu
      have hdv_le : dist v ≤ d := Nat.find_min' (hreach v) hrv
      have hdv_eq : d = dist v := by
        by_contra hne_d
        have hlt : dist v < d := by omega
        have hv_spec : relPowRaw R (dist v) r v := Nat.find_spec (hreach v)
        have hu_reach : relPowRaw R (dist v + 1) r u := ⟨v, hv_spec, hvu⟩
        have hdu_le : dist u ≤ dist v + 1 := Nat.find_min' (hreach u) hu_reach
        omega
      have hvx : v ≠ x := by
        intro hveq
        have hle_max : dist u ≤ dist x := hx_max u (Finset.mem_univ u)
        rw [← hveq] at hle_max
        omega
      have hr_v : Relation.ReflTransGen Rx r v := ih v hvx hrv hdv_eq
      exact Relation.ReflTransGen.tail hr_v ⟨hvx, hux, hvu⟩
  have hRx_rt_symm : ∀ {a b : V}, Relation.ReflTransGen Rx a b → Relation.ReflTransGen Rx b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hRx_symm _ _ hbc) ih
  refine ⟨x, fun u v hux hvx => ?_⟩
  have hru : Relation.ReflTransGen Rx r u := hpath_r (dist u) u hux (Nat.find_spec (hreach u)) rfl
  have hrv : Relation.ReflTransGen Rx r v := hpath_r (dist v) v hvx (Nat.find_spec (hreach v)) rfl
  exact Relation.ReflTransGen.trans (hRx_rt_symm hru) hrv

/-- **Lemma QT.2a (All-or-Nothing + Reachability = Direct Arc in Quasi-Transitive Digraphs):**
In any quasi-transitive reflexive digraph `A`, whenever `u` reaches `v` without `v` reaching `u`,
the direct arc `A.rel u v` holds. -/
private lemma reach_not_rev_imp_rel {V : Type*} {A : ReflRel V} (hQT : IsQuasiTransitive A) :
    ∀ {u v : V}, Relation.ReflTransGen A.rel u v → ¬ Relation.ReflTransGen A.rel v u →
      A.rel u v := by
  have hback :
      ∀ {a b : V}, Relation.ReflTransGen A.rel a b → Relation.ReflTransGen A.rel b a →
        ∀ c : V, A.rel b c → ¬ Relation.ReflTransGen A.rel c b → A.rel a c := by
    intro a b hab
    refine Relation.ReflTransGen.head_induction_on hab (fun _ c hbc _ => hbc) ?_
    intro a d had hdb ih hba c hbc hncb
    have hbd : Relation.ReflTransGen A.rel b d := Relation.ReflTransGen.tail hba had
    have hdc : A.rel d c := ih hbd c hbc hncb
    rcases hQT a d c had hdc with hac | hca
    · exact hac
    · exact False.elim (hncb (Relation.ReflTransGen.head hca (Relation.ReflTransGen.head had hdb)))
  intro u v huv
  induction huv with
  | refl =>
    intro hnu
    exact False.elim (hnu Relation.ReflTransGen.refl)
  | @tail y v huy hyv ih =>
    intro hnvu
    by_cases hyu : Relation.ReflTransGen A.rel y u
    · have hnvy : ¬ Relation.ReflTransGen A.rel v y :=
        fun hvy => hnvu (Relation.ReflTransGen.trans hvy hyu)
      exact hback huy hyu v hyv hnvy
    · have hAuy : A.rel u y := ih hyu
      rcases hQT u y v hAuy hyv with huv_rel | hvu_rel
      · exact huv_rel
      · exact False.elim (hnvu (Relation.ReflTransGen.single hvu_rel))

private lemma exists_min_scc {V : Type*} [Finite V] (A : ReflRel V) (u : V) :
    ∃ s : V, Relation.ReflTransGen A.rel s u ∧
      ∀ w : V, Relation.ReflTransGen A.rel w s → Relation.ReflTransGen A.rel s w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let pred : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen A.rel w u)
  have hne : pred.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩⟩
  obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image pred
    (fun w => (Finset.univ.filter (fun z => Relation.ReflTransGen A.rel z w)).card) hne
  refine ⟨s, (Finset.mem_filter.mp hs_mem).2, fun w hws => ?_⟩
  by_contra hnsw
  have hwu : Relation.ReflTransGen A.rel w u :=
    Relation.ReflTransGen.trans hws (Finset.mem_filter.mp hs_mem).2
  have hw_mem : w ∈ pred := by simp [pred, hwu]
  have hssub :
      Finset.univ.filter (fun z => Relation.ReflTransGen A.rel z w) ⊂
        Finset.univ.filter (fun z => Relation.ReflTransGen A.rel z s) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Relation.ReflTransGen.trans hz hws, fun heq => ?_⟩
    have hs_in : s ∈ Finset.univ.filter (fun z => Relation.ReflTransGen A.rel z s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
    rw [← heq] at hs_in
    exact hnsw (Finset.mem_filter.mp hs_in).2
  have hlt := Finset.card_lt_card hssub
  have hle := hs_min w hw_mem
  omega

private lemma exists_max_scc {V : Type*} [Finite V] (A : ReflRel V) (u : V) :
    ∃ t : V, Relation.ReflTransGen A.rel u t ∧
      ∀ w : V, Relation.ReflTransGen A.rel t w → Relation.ReflTransGen A.rel w t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let succ : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen A.rel u w)
  have hne : succ.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩⟩
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image succ
    (fun w => (Finset.univ.filter (fun z => Relation.ReflTransGen A.rel w z)).card) hne
  refine ⟨t, (Finset.mem_filter.mp ht_mem).2, fun w htw => ?_⟩
  by_contra hnwt
  have huw : Relation.ReflTransGen A.rel u w :=
    Relation.ReflTransGen.trans (Finset.mem_filter.mp ht_mem).2 htw
  have hw_mem : w ∈ succ := by simp [succ, huw]
  have hssub :
      Finset.univ.filter (fun z => Relation.ReflTransGen A.rel w z) ⊂
        Finset.univ.filter (fun z => Relation.ReflTransGen A.rel t z) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Relation.ReflTransGen.trans htw hz, fun heq => ?_⟩
    have ht_in : t ∈ Finset.univ.filter (fun z => Relation.ReflTransGen A.rel t z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, .refl⟩
    rw [← heq] at ht_in
    exact hnwt (Finset.mem_filter.mp ht_in).2
  have hlt := Finset.card_lt_card hssub
  have hle := ht_min w hw_mem
  omega

private lemma stronglyConnected_qt_esym_disconnected_aux :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (A : ReflRel V), IsQuasiTransitive A → IsStronglyConnected A → ¬ IsEsymConnected A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2 V _ hcard A hQT hSC hEC
    classical
    by_cases hn_eq : n = 2
    · -- Step 1: `n = 2` forces a digon, so `E_sym = ∅` cannot be connected.
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a⟩ := hne
      have hcard_er : (Finset.univ.erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hba : b ≠ a := by
        have hb_mem : b ∈ Finset.univ.erase a := hb_eq ▸ Finset.mem_singleton_self b
        exact (Finset.mem_erase.mp hb_mem).1
      have hall_ab : ∀ z : V, z = a ∨ z = b := by
        intro z
        by_cases hza : z = a
        · exact Or.inl hza
        · right
          have hz_mem : z ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩
          rw [hb_eq] at hz_mem
          exact Finset.mem_singleton.mp hz_mem
      have hreach_two : ∀ x y : V, x ≠ y → Relation.ReflTransGen A.rel x y → A.rel x y := by
        intro x y hxy h
        induction h with
        | refl => exact False.elim (hxy rfl)
        | @tail c d hxc hcd ihp =>
          rcases hall_ab c with rfl | rfl <;> rcases hall_ab x with rfl | rfl <;>
            rcases hall_ab d with rfl | rfl
          all_goals first | exact hcd | exact False.elim (hxy rfl) | exact ihp hxy
      have hAab : A.rel a b := hreach_two a b hba.symm (hSC a b)
      have hAba : A.rel b a := hreach_two b a hba (hSC b a)
      have hpath : Relation.ReflTransGen (esymRel A.rel) a b := hEC a b
      have hstep : ∃ c : V, esymRel A.rel a c := by
        cases hpath using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (hba.symm rfl)
        | head h _ _ => exact ⟨_, h⟩
      obtain ⟨c, hc⟩ := hstep
      rcases hall_ab c with rfl | rfl
      · exact hc.1 rfl
      · exact hc.2.1 hAab
    · -- Steps 2–9: `n ≥ 3`. Extract non-cut vertex `x` of `(V, E_sym(A))`.
      obtain ⟨x, hx_noncut⟩ := connected_exists_nonCutVertex (esymRel A.rel)
        (fun _ _ h => esymRel_symm h) (by omega) hEC
      let V' := {u : V // u ≠ x}
      let A' : ReflRel V' := { rel := fun u v => A.rel u.1 v.1, refl := fun u => A.refl u.1 }
      have hcard' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card V' = (Finset.univ.erase x).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext u
          simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have hQT' : IsQuasiTransitive A' := fun u v w h1 h2 => hQT u.1 v.1 w.1 h1 h2
      have hEC' : IsEsymConnected A' := by
        intro u v
        have h := hx_noncut u.1 v.1 u.2 v.2
        have hl :
            ∀ a b : V,
              Relation.ReflTransGen (fun p q => p ≠ x ∧ q ≠ x ∧ esymRel A.rel p q) a b →
                ∀ (ha : a ≠ x) (hb : b ≠ x),
                  Relation.ReflTransGen (esymRel A'.rel) ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b hp
          induction hp with
          | refl => intro ha hb; exact Relation.ReflTransGen.refl
          | @tail c d hac hcd ihp =>
            intro ha hd
            have hstep : esymRel A'.rel ⟨c, hcd.1⟩ ⟨d, hd⟩ :=
              ⟨fun heq => hcd.2.2.1 (congrArg Subtype.val heq), hcd.2.2.2.1, hcd.2.2.2.2⟩
            exact Relation.ReflTransGen.tail (ihp ha hcd.1) hstep
        exact hl u.1 v.1 h u.2 v.2
      -- Step 3: By strong IH, `A'` is NOT strongly connected.
      have hnotSC' : ¬ IsStronglyConnected A' :=
        fun hSC' => ih (n - 1) (by omega) (by omega) hcard' A' hQT' hSC' hEC'
      -- Step 4: SCC reachability & strict order on `V'`.
      let reach : V' → V' → Prop := Relation.ReflTransGen A'.rel
      let sameSCC : V' → V' → Prop := fun u v => reach u v ∧ reach v u
      let sccLt : V' → V' → Prop := fun u v => reach u v ∧ ¬ reach v u
      let isMin : V' → Prop := fun u => ∀ w : V', reach w u → reach u w
      let isMax : V' → Prop := fun u => ∀ w : V', reach u w → reach w u
      -- Last step out of `x` to any `u : V'` and first step into `x` from any `u : V'`.
      have hfrom_x : ∀ u : V', ∃ s' : V', A.rel x s'.1 ∧ reach s' u := by
        intro u
        have hpath := hSC x u.1
        have hgen : ∀ a b : V, Relation.ReflTransGen A.rel a b → a = x → ∀ hb : b ≠ x,
            ∃ s' : V', A.rel x s'.1 ∧ reach s' ⟨b, hb⟩ := by
          intro a b hp
          induction hp with
          | refl => intro hax hb; exact False.elim (hb hax)
          | @tail c d hac hcd ihp =>
            intro hax hd
            by_cases hc : c = x
            · subst hc
              exact ⟨⟨d, hd⟩, hcd, Relation.ReflTransGen.refl⟩
            · obtain ⟨s', hxs', hs'c⟩ := ihp hax hc
              exact ⟨s', hxs', Relation.ReflTransGen.tail hs'c hcd⟩
        exact hgen x u.1 hpath rfl u.2
      have hto_x : ∀ u : V', ∃ t' : V', A.rel t'.1 x ∧ reach u t' := by
        intro u
        have hpath := hSC u.1 x
        have hgen : ∀ a b : V, Relation.ReflTransGen A.rel a b → b = x → ∀ ha : a ≠ x,
            ∃ t' : V', A.rel t'.1 x ∧ reach ⟨a, ha⟩ t' := by
          intro a b hp
          refine Relation.ReflTransGen.head_induction_on hp (fun hbx ha => False.elim (ha hbx)) ?_
          intro c d hcd hdb ihp hbx hc
          by_cases hd : d = x
          · subst hd
            exact ⟨⟨c, hc⟩, hcd, Relation.ReflTransGen.refl⟩
          · obtain ⟨t', ht'x, hdt'⟩ := ihp hbx hd
            exact ⟨t', ht'x, Relation.ReflTransGen.head hcd hdt'⟩
        exact hgen u.1 x hpath rfl u.2
      -- Step 7: Complete comparability `isMin s → isMax t → ¬ sameSCC s t → sccLt s t`.
      have hcomp : ∀ s t : V', isMin s → isMax t → ¬ sameSCC s t → sccLt s t := by
        intro s t hs_min ht_max hne_scc
        obtain ⟨s', hxs', hs's⟩ := hfrom_x s
        have hss' : reach s s' := hs_min s' hs's
        obtain ⟨t', ht'x, htt'⟩ := hto_x t
        have ht't : reach t' t := ht_max t' htt'
        rcases hQT t'.1 x s'.1 ht'x hxs' with ht's' | hs't'
        · have hts : reach t s :=
            Relation.ReflTransGen.trans htt' (Relation.ReflTransGen.head ht's' hs's)
          have hst : reach s t := ht_max s hts
          exact False.elim (hne_scc ⟨hst, hts⟩)
        · have hst : reach s t :=
            Relation.ReflTransGen.trans hss' (Relation.ReflTransGen.head hs't' ht't)
          exact ⟨hst, fun hts => hne_scc ⟨hst, hts⟩⟩
      -- Step 8: Disjointness `¬ (isMin u ∧ isMax u)`.
      have hdisj : ∀ u : V', ¬ (isMin u ∧ isMax u) := by
        intro u ⟨hu_min, hu_max⟩
        have hex_other : ∃ w : V', ¬ sameSCC w u := by
          by_contra hall
          push Not at hall
          apply hnotSC'
          intro a b
          exact Relation.ReflTransGen.trans (hall a).1 (hall b).2
        obtain ⟨w, hwu⟩ := hex_other
        obtain ⟨t, hwt, ht_max⟩ := exists_max_scc A' w
        have hne_ut : ¬ sameSCC u t := by
          intro hut
          have hwu_r : reach w u := Relation.ReflTransGen.trans hwt hut.2
          exact hwu ⟨hwu_r, hu_min w hwu_r⟩
        have hlt := hcomp u t hu_min ht_max hne_ut
        exact hlt.2 (hu_max t hlt.1)
      -- Step 9: Every `u : V'` is comparable to `x` in `A`.
      have hx_comp : ∀ u : V', A.rel x u.1 ∨ A.rel u.1 x := by
        intro u
        by_cases hu_min : isMin u
        · have hnot_max : ¬ isMax u := fun hmax => hdisj u ⟨hu_min, hmax⟩
          obtain ⟨t, hut, ht_max⟩ := exists_max_scc A' u
          have hn_tu : ¬ reach t u := by
            intro htu
            apply hnot_max
            intro w huw
            exact Relation.ReflTransGen.trans
              (ht_max w (Relation.ReflTransGen.trans htu huw)) htu
          obtain ⟨t', ht'x, htt'⟩ := hto_x t
          have ht't : reach t' t := ht_max t' htt'
          have hut' : reach u t' := Relation.ReflTransGen.trans hut htt'
          have hnt'u : ¬ reach t' u := fun h => hn_tu (Relation.ReflTransGen.trans htt' h)
          have hAut' : A.rel u.1 t'.1 := reach_not_rev_imp_rel hQT' hut' hnt'u
          rcases hQT u.1 t'.1 x hAut' ht'x with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        · obtain ⟨s, hsu, hs_min⟩ := exists_min_scc A' u
          have hn_us : ¬ reach u s := by
            intro hus
            apply hu_min
            intro w hwu
            exact Relation.ReflTransGen.trans hus
              (hs_min w (Relation.ReflTransGen.trans hwu hus))
          obtain ⟨s', hxs', hs's⟩ := hfrom_x s
          have hss' : reach s s' := hs_min s' hs's
          have hs'u : reach s' u := Relation.ReflTransGen.trans hs's hsu
          have hnus' : ¬ reach u s' := fun h => hn_us (Relation.ReflTransGen.trans h hs's)
          have hAs'u : A.rel s'.1 u.1 := reach_not_rev_imp_rel hQT' hs'u hnus'
          exact hQT x s'.1 u.1 hxs' hAs'u
      -- Contradiction: `x` is isolated in `E_sym(A)` while `G` is connected on `n ≥ 3` vertices.
      have hV'_ne : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨y⟩ := hV'_ne
      have hpath : Relation.ReflTransGen (esymRel A.rel) x y.1 := hEC x y.1
      have hstep : ∃ z : V, esymRel A.rel x z := by
        have hgen : ∀ a : V, Relation.ReflTransGen (esymRel A.rel) x a → a ≠ x →
            ∃ z : V, esymRel A.rel x z := by
          intro a hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => intro hne; exact False.elim (hne rfl)
          | head h _ _ => intro _; exact ⟨_, h⟩
        exact hgen y.1 hpath y.2
      obtain ⟨z, hz⟩ := hstep
      rcases hx_comp ⟨z, hz.1.symm⟩ with h1 | h2
      · exact hz.2.1 h1
      · exact hz.2.2 h2

/-- **Lemma QT.2 (Bang-Jensen–Huang 1995, `stronglyConnected_quasiTransitive_esym_disconnected`):**
Every strongly connected finite quasi-transitive reflexive digraph on `|V| ≥ 2` vertices has a
disconnected symmetric non-edge graph `(V, E_sym(A))`. -/
theorem stronglyConnected_quasiTransitive_esym_disconnected {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (A : ReflRel V)
    (hQT : IsQuasiTransitive A) (hSC : IsStronglyConnected A) :
    ¬ IsEsymConnected A :=
  stronglyConnected_qt_esym_disconnected_aux (Fintype.card V) hcard rfl A hQT hSC

private lemma quasiTransitive_asymDomHallFlowCert_aux :
    ∀ n : ℕ, 1 ≤ n →
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (A : ReflRel V), IsQuasiTransitive A →
          ∀ (w : V → ℝ), (∀ v : V, 0 ≤ w v) →
            ∃ v : V,
              Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 V _ hcard A hQT w hw
    classical
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hn_eq : n = 1
    · -- Base case `|V| = 1`: trivial single-vertex certificate (`f = 0, u = 0`).
      obtain ⟨v⟩ := hV_ne
      have hall_v : ∀ u : V, u = v := by
        intro u
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim u v
      have hasym_e : asymArcs A = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_asymArcs, asymRel, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        rw [hall_v a, hall_v b] at h2
        exact h2 (A.refl v)
      have hsym_e : symNonEdges A = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_symNonEdges, esymRel, Finset.notMem_empty, iff_false]
        rintro ⟨hne, _⟩
        exact hne ((hall_v a).trans (hall_v b).symm)
      refine ⟨v, ⟨{
        f := fun _ _ => 0
        u := fun _ => 0
        f_nonneg := fun _ _ => le_rfl
        u_nonneg := fun _ => le_rfl
        supply_sym_le := fun i k _ => by
          simp only [Finset.sum_const_zero]
          split_ifs
          · simpa using hw k
          · simp
        demand_sym_ge := fun a b hab => by
          rw [hsym_e] at hab
          exact False.elim (Finset.notMem_empty _ hab)
        pool_le := by
          rw [hasym_e, hsym_e, Finset.sum_empty, Finset.sum_empty, add_zero]
          refine Finset.sum_nonneg (fun ik _ => mul_nonneg ?_ (hw ik.2))
          split_ifs <;> norm_num
      }⟩⟩
    · -- `n ≥ 2`: split on strong connectivity of `A`.
      by_cases hSC : IsStronglyConnected A
      · -- Case 2 (`IsStronglyConnected A`): decompose by `E_sym`-components (Lemmas QT.1 & QT.2).
        have hnotEC : ¬ IsEsymConnected A :=
          stronglyConnected_quasiTransitive_esym_disconnected (by omega) A hQT hSC
        let Q := Quotient (esymSetoid A)
        let F : Q → Type _ := fun q => {x : V // Quotient.mk (esymSetoid A) x = q}
        let H : ReflRel Q := esymQuotient A
        let fibRel : ∀ q : Q, ReflRel (F q) := fun q =>
          { rel := fun u v => A.rel u.1 v.1, refl := fun u => A.refl u.1 }
        have hQ_ne : Nonempty Q := ⟨Quotient.mk (esymSetoid A) (Classical.arbitrary V)⟩
        have hQ_ge2 : ∃ q₁ q₂ : Q, q₁ ≠ q₂ := by
          by_contra hall
          push Not at hall
          apply hnotEC
          intro u v
          exact Quotient.exact (hall (Quotient.mk (esymSetoid A) u) (Quotient.mk (esymSetoid A) v))
        have hF_card_lt : ∀ q : Q, Fintype.card (F q) < n := by
          intro q
          obtain ⟨q₁, q₂, hq12⟩ := hQ_ge2
          have hex_out : ∃ q' : Q, q' ≠ q := by
            by_cases h1 : q₁ = q
            · exact ⟨q₂, fun h => hq12 (h1.trans h.symm)⟩
            · exact ⟨q₁, h1⟩
          obtain ⟨q', hq'⟩ := hex_out
          have hsub : Finset.univ.filter (fun x : V => Quotient.mk (esymSetoid A) x = q) ⊂
              Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            have hmem :
                q'.out ∈ Finset.univ.filter (fun x : V => Quotient.mk (esymSetoid A) x = q) := by
              rw [heq]; exact Finset.mem_univ _
            have hqeq : Quotient.mk (esymSetoid A) q'.out = q := (Finset.mem_filter.mp hmem).2
            rw [Quotient.out_eq] at hqeq
            exact hq' hqeq
          have hlt := Finset.card_lt_card hsub
          rw [Finset.card_univ, hcard] at hlt
          rwa [Fintype.card_subtype]
        have hF_card_pos : ∀ q : Q, 1 ≤ Fintype.card (F q) := by
          intro q
          exact Fintype.card_pos_iff.mpr ⟨⟨q.out, Quotient.out_eq q⟩⟩
        -- Apply Theorem 2A on the semicomplete quotient `(H, W)`.
        let W : Q → ℝ := fun q => ∑ x : F q, w x.1
        have hW_nn : ∀ q : Q, 0 ≤ W q := fun q => Finset.sum_nonneg (fun x _ => hw x.1)
        have hH_semi : IsSemicomplete H := (esymQuotient_isSemicomplete hQT).1
        obtain ⟨qstar, ⟨cH_q⟩⟩ := semicomplete_asymDomHallFlowCert_singleVertex H hH_semi W hW_nn
        -- Apply strong IH on every fiber `F q`.
        have hfib_ex : ∀ q : Q, ∃ x : F q,
            Nonempty (AsymDomHallFlowCert (fibRel q) (fun u : F q => w u.1)
              (fun u : F q => if u = x then (1 : ℝ) else 0)) := by
          intro q
          obtain ⟨x, ⟨cx⟩⟩ := ih (Fintype.card (F q)) (hF_card_lt q) (hF_card_pos q) rfl (fibRel q)
            (fun u v z h1 h2 => hQT u.1 v.1 z.1 h1 h2) (fun u => w u.1) (fun u => hw u.1)
          refine ⟨x, ⟨?_⟩⟩
          convert cx using 1
          funext u; split_ifs <;> rfl
        choose xFib hxFib using hfib_ex
        let cFib : ∀ q : Q, AsymDomHallFlowCert (fibRel q) (fun u : F q => w u.1)
            (fun u : F q => if u = xFib q then (1 : ℝ) else 0) :=
          fun q => Classical.choice (hxFib q)
        -- Combine via Theorem 3B (`asymDomHallFlowCert_lexProduct`).
        let cLex := asymDomHallFlowCert_lexProduct H fibRel (fun p => w p.2.1)
          (fun p => hw p.2.1)
          (fun q => if q = qstar then (1 : ℝ) else 0)
          (fun q => by split_ifs <;> norm_num)
          (fun q u => if u = xFib q then (1 : ℝ) else 0)
          (fun q u => by split_ifs <;> norm_num)
          (fun q => by
            rw [Finset.sum_eq_single (xFib q)]
            · simp
            · intro u _ hu; simp [hu]
            · intro h; exact False.elim (h (Finset.mem_univ _)))
          (by convert cH_q using 1; funext q; split_ifs <;> rfl) cFib
        -- Transport along the canonical equivalence `e : (Σ q : Q, F q) ≃ V`.
        let e : (Σ q : Q, F q) ≃ V :=
          { toFun := fun p => p.2.1
            invFun := fun v => ⟨Quotient.mk (esymSetoid A) v, ⟨v, rfl⟩⟩
            left_inv := fun ⟨q, ⟨v, hv⟩⟩ => by
              subst hv; rfl
            right_inv := fun _ => rfl }
        have hrel_e : ∀ u v : Σ q : Q, F q, (lexRel H fibRel).rel u v ↔ A.rel (e u) (e v) := by
          rintro ⟨q₁, ⟨x, hx⟩⟩ ⟨q₂, ⟨y, hy⟩⟩
          by_cases hq : q₁ = q₂
          · rcases hq with rfl
            rw [lexRel_same]
            rfl
          · rw [lexRel_ne H fibRel hq]
            have hqxy : Quotient.mk (esymSetoid A) x ≠ Quotient.mk (esymSetoid A) y := by
              rw [hx, hy]; exact hq
            have h := (esymQuotient_isSemicomplete hQT).2 x y hqxy
            simpa [H, e, hx, hy] using h
        let vstar : V := (xFib qstar).1
        have hp_eq : (fun u : Σ q : Q, F q =>
            (if u.1 = qstar then (1 : ℝ) else 0) * (if u.2 = xFib u.1 then (1 : ℝ) else 0)) =
            (fun u : Σ q : Q, F q => if e u = vstar then (1 : ℝ) else 0) := by
          funext ⟨q, u⟩
          dsimp only [e, vstar]
          by_cases hq : q = qstar
          · rcases hq with rfl
            by_cases hu : u = xFib q
            · subst hu; simp
            · have hne : u.1 ≠ (xFib q).1 := fun h => hu (Subtype.ext h)
              simp [hu, hne]
          · have hne : u.1 ≠ (xFib qstar).1 := by
              intro h
              have h1 : Quotient.mk (esymSetoid A) u.1 = q := u.2
              have h2 : Quotient.mk (esymSetoid A) (xFib qstar).1 = qstar := (xFib qstar).2
              rw [h] at h1
              exact hq (h1.symm.trans h2)
            simp [hq, hne]
        rw [hp_eq] at cLex
        exact ⟨vstar, ⟨asymDomHallFlowCert_transport_equiv (lexRel H fibRel) A e hrel_e w
          (fun i => if i = vstar then (1 : ℝ) else 0) cLex⟩⟩
      · -- Case 1 (`¬ IsStronglyConnected A`): extract a proper sink SCC `S` and lift via Thm 3A.
        obtain ⟨t, _, ht_max⟩ := exists_max_scc A (Classical.arbitrary V)
        let S : Finset V := Finset.univ.filter (fun u => Relation.ReflTransGen A.rel t u)
        have hS_ne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, .refl⟩⟩
        have hS_closed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u := by
          intro u hu v hv huv
          have htu : Relation.ReflTransGen A.rel t u := (Finset.mem_filter.mp hu).2
          have htv : Relation.ReflTransGen A.rel t v := Relation.ReflTransGen.tail htu huv
          exact False.elim (hv (by simp [S, htv]))
        have hS_lt : S.card < n := by
          by_contra hge
          have hle := Finset.card_le_univ S
          rw [hcard] at hle
          have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
          apply hSC
          intro a b
          have ha : Relation.ReflTransGen A.rel t a := by
            have : a ∈ S := hSeq ▸ Finset.mem_univ a
            exact (Finset.mem_filter.mp this).2
          have hb : Relation.ReflTransGen A.rel t b := by
            have : b ∈ S := hSeq ▸ Finset.mem_univ b
            exact (Finset.mem_filter.mp this).2
          exact Relation.ReflTransGen.trans (ht_max a ha) hb
        have hS_card : Fintype.card S = S.card := Fintype.card_coe S
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
        obtain ⟨⟨v, hvS⟩, ⟨certS⟩⟩ := ih S.card hS_lt hS_pos hS_card (restrictRel A S)
          (fun u y z h1 h2 => hQT u.1 y.1 z.1 h1 h2) (fun u => w u.1) (fun u => hw u.1)
        let cLift := asymDomHallFlowCert_lift_of_asymOutClosed A w hw S hS_closed
          (fun u : S => if u = ⟨v, hvS⟩ then (1 : ℝ) else 0)
          (fun u => by split_ifs <;> norm_num) (by convert certS using 1; funext u; split_ifs <;> rfl)
        have hp_eq :
            (fun u : V =>
              if h : u ∈ S then (if (⟨u, h⟩ : S) = ⟨v, hvS⟩ then (1 : ℝ) else 0) else 0) =
            (fun u : V => if u = v then (1 : ℝ) else 0) := by
          funext u
          by_cases hu : u = v
          · subst hu; simp [hvS]
          · by_cases hmem : u ∈ S
            · have hne : (⟨u, hmem⟩ : S) ≠ ⟨v, hvS⟩ := fun h => hu (congrArg Subtype.val h)
              simp [hmem, hne, hu]
            · simp [hmem, hu]
        rw [hp_eq] at cLift
        exact ⟨v, ⟨cLift⟩⟩

/-- **Theorem 4 (FLAGSHIP #2 — Single-Vertex Dual Certificate for Quasi-Transitive Digraphs,
`quasiTransitive_asymDomHallFlowCert_singleVertex`):**
Every finite nonempty quasi-transitive reflexive digraph `A` (with arbitrary digons!) and every
nonnegative weight `w ≥ 0` admits a single-vertex `AsymDomHallFlowCert A w (e_v)`. -/
theorem quasiTransitive_asymDomHallFlowCert_singleVertex {V : Type*} [Fintype V]
    [Nonempty V] (A : ReflRel V) (hQT : IsQuasiTransitive A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) :=
  quasiTransitive_asymDomHallFlowCert_aux (Fintype.card V)
    (Fintype.card_pos_iff.mpr inferInstance) rfl A hQT w hw

/-- **Theorem 4 (FLAGSHIP #2 — Unconditional All-Order Quasi-Transitive Closure,
`quasiTransitive_asymDomTransshipment`):**
Every finite nonempty quasi-transitive reflexive digraph `A` (strictly generalizing tournaments,
semicomplete digraphs, preorders, extended semicomplete digraphs, and iterated compositions,
with arbitrary digons!) satisfies `AsymDomTransshipment A w` unconditionally for every `w ≥ 0`
(with single-vertex support). -/
theorem quasiTransitive_asymDomTransshipment {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (hQT : IsQuasiTransitive A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    AsymDomTransshipment A w := by
  classical
  obtain ⟨v, ⟨cert⟩⟩ := quasiTransitive_asymDomHallFlowCert_singleVertex A hQT w hw
  refine asymDomHallFlowCert_implies_asymDomTransshipment A w
    (fun i => if i = v then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp


section MaxAsymDegLeOneClosure

/-- Closed-form single-vertex `AsymDomHallFlowCert` at vertex `0` on a chordal-digon directed cycle
`C_L` (`L ≥ 3`) when `w 1 = min_t w t`. -/
private noncomputable def chordalCycle_asymDomHallFlowCert_zero
    {L : ℕ} (hL : 3 ≤ L) (A : ReflRel (Fin L))
    (hcyc : ∀ t s : Fin L, asymRel A.rel t s ↔ s.1 = (t.1 + 1) % L)
    (w : Fin L → ℝ) (hw : ∀ t : Fin L, 0 ≤ w t)
    (hmin : ∀ t : Fin L, w ⟨1, by omega⟩ ≤ w t) :
    AsymDomHallFlowCert A w (fun t : Fin L => if t = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
  classical
  let v0 : Fin L := ⟨0, by omega⟩
  let v1 : Fin L := ⟨1, by omega⟩
  let vLast : Fin L := ⟨L - 1, by omega⟩
  let wmin : ℝ := w v1
  have hwmin_nn : 0 ≤ wmin := hw v1
  have hwmin_le : ∀ t : Fin L, wmin ≤ w t := hmin
  have hasym_step : ∀ t : Fin L, (ht : t.1 + 1 < L) → asymRel A.rel t ⟨t.1 + 1, ht⟩ := by
    intro t ht
    rw [hcyc]
    exact (Nat.mod_eq_of_lt ht).symm
  have hasym_01 : asymRel A.rel v0 v1 := hasym_step v0 (by change 0 + 1 < L; omega)
  have hasym_last0 : asymRel A.rel vLast v0 := by
    rw [hcyc]
    change 0 = (L - 1 + 1) % L
    have hEq : L - 1 + 1 = L := by omega
    rw [hEq, Nat.mod_self]
  have hasym_from0 : ∀ t : Fin L, asymRel A.rel v0 t ↔ t = v1 := by
    intro t
    rw [hcyc, Fin.ext_iff]
    change t.1 = (0 + 1) % L ↔ t.1 = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  have hesym_from0 : ∀ j : Fin L, esymRel A.rel v0 j ↔ ¬ A.rel v0 j ∧ j.1 < L - 1 := by
    intro j
    constructor
    · rintro ⟨_, hn1, hn2⟩
      refine ⟨hn1, ?_⟩
      by_contra hge
      have hj : j = vLast := Fin.ext (by change j.1 = L - 1; omega)
      subst hj
      exact hn2 hasym_last0.1
    · rintro ⟨hn1, hlt⟩
      refine ⟨fun h => hn1 (h ▸ A.refl v0), hn1, fun hAj0 => ?_⟩
      have hasym_j0 : asymRel A.rel j v0 := ⟨hAj0, hn1⟩
      have hmod := (hcyc j v0).mp hasym_j0
      change 0 = (j.1 + 1) % L at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  -- Pick `pmax = max {t | t.1 < L - 1 ∧ A.rel v0 t}` (nonempty since `v1` belongs to it).
  let Pset : Finset (Fin L) := Finset.univ.filter (fun t : Fin L => t.1 < L - 1 ∧ A.rel v0 t)
  have hv1_P : v1 ∈ Pset :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v1, by change 1 < L - 1; omega, hasym_01.1⟩
  have hex_pmax := Finset.exists_max_image Pset (fun t : Fin L => t.1) ⟨v1, hv1_P⟩
  let pmax : Fin L := Classical.choose hex_pmax
  have hpmax_mem : pmax ∈ Pset := (Classical.choose_spec hex_pmax).1
  have hpmax_ge : ∀ t ∈ Pset, t.1 ≤ pmax.1 := (Classical.choose_spec hex_pmax).2
  have hpmax_lt : pmax.1 < L - 1 := (Finset.mem_filter.mp hpmax_mem).2.1
  have hpmax_rel : A.rel v0 pmax := (Finset.mem_filter.mp hpmax_mem).2.2
  have hpmax_ge1 : 1 ≤ pmax.1 := hpmax_ge v1 hv1_P
  let a : ℕ := pmax.1 + 1
  have ha_ge2 : 2 ≤ a := by omega
  have ha_le : a ≤ L - 1 := by omega
  let va : Fin L := ⟨a, by omega⟩
  have hnonarc_ge_a : ∀ t : Fin L, a ≤ t.1 → ¬ A.rel v0 t := by
    intro t ht hAt
    by_cases htl : t.1 < L - 1
    · have ht_P : t ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ t, htl, hAt⟩
      have hle := hpmax_ge t ht_P
      omega
    · have hteq : t = vLast := Fin.ext (by change t.1 = L - 1; omega)
      subst hteq
      exact hasym_last0.2 hAt
  have hva_cov : (v0, va) ∈ asymCoveredNonArcs A := by
    refine (mem_asymCoveredNonArcs A (v0, va)).mpr ⟨hnonarc_ge_a va (le_refl a), ?_⟩
    have hasym_pa : asymRel A.rel pmax va := hasym_step pmax (by omega)
    refine ⟨(pmax, va), (mem_coveringGamma A v0 va (pmax, va)).mpr ?_, hasym_pa⟩
    exact ⟨fun h => by have := congrArg Fin.val h; change pmax.1 = a at this; omega,
      hasym_pa.2, Or.inl ⟨hpmax_rel, rfl⟩⟩
  -- Unified nonnegative raw flow `g k j` from non-arc `(v0, k)` to symmetric non-edge `(v0, j)`.
  let g : Fin L → Fin L → ℝ := fun k j =>
    if ¬ A.rel v0 k then
      if k.1 < a then
        if j = k then w k else 0
      else if k.1 = a then
        if a < L - 1 ∧ j = k then w k - wmin else 0
      else if k.1 < L - 1 then
        (if j.1 + 1 = k.1 then wmin else 0) + (if j = k then w k - wmin else 0)
      else
        if j.1 + 1 = k.1 then wmin else 0
    else 0
  have hg_nn : ∀ k j : Fin L, 0 ≤ g k j := by
    intro k j
    dsimp only [g]
    have hdiff : 0 ≤ w k - wmin := sub_nonneg.mpr (hwmin_le k)
    split_ifs <;> linarith [hw k, hwmin_nn, hdiff]
  have hg_supp : ∀ k j : Fin L, g k j ≠ 0 → (v0, j) ∈ symGamma A v0 k := by
    intro k j hne
    dsimp only [g] at hne
    by_cases hnk : A.rel v0 k
    · simp [hnk] at hne
    · simp only [hnk, not_false_eq_true, ↓reduceIte] at hne
      have htype0 : j = k → j.1 < L - 1 → (v0, j) ∈ symGamma A v0 k := by
        rintro rfl hjlt
        have hes : esymRel A.rel v0 j := (hesym_from0 j).mpr ⟨hnk, hjlt⟩
        exact (mem_symGamma A v0 j (v0, j)).mpr
          ⟨(mem_coveringGamma A v0 j (v0, j)).mpr
            ⟨hes.1, hes.2.2, Or.inl ⟨A.refl v0, rfl⟩⟩, hes.2.1⟩
      have htype1 : a < k.1 → j.1 + 1 = k.1 → (v0, j) ∈ symGamma A v0 k := by
        intro hak hjk
        have hjlt : j.1 < L - 1 := by omega
        have hnj : ¬ A.rel v0 j := hnonarc_ge_a j (by omega)
        have hes : esymRel A.rel v0 j := (hesym_from0 j).mpr ⟨hnj, hjlt⟩
        have hAjk : A.rel j k := by
          have hk_eq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext hjk.symm
          rw [hk_eq]
          exact (hasym_step j (by omega)).1
        exact (mem_symGamma A v0 k (v0, j)).mpr
          ⟨(mem_coveringGamma A v0 k (v0, j)).mpr
            ⟨hes.1, hes.2.2, Or.inr ⟨rfl, hAjk⟩⟩, hes.2.1⟩
      by_cases h1 : k.1 < a
      · simp only [h1, ↓reduceIte] at hne
        split_ifs at hne with hjk
        · exact htype0 hjk (by omega)
        · exact False.elim (hne rfl)
      · by_cases h2 : k.1 = a
        · split_ifs at hne with hcond
          · exact htype0 hcond.2 (by omega)
          · exact False.elim (hne rfl)
        · by_cases h3 : k.1 < L - 1
          · simp only [h1, h2, h3, ↓reduceIte] at hne
            by_cases hjk : j = k
            · exact htype0 hjk (by omega)
            · by_cases hstep : j.1 + 1 = k.1
              · exact htype1 (by omega) hstep
              · simp [hjk, hstep] at hne
          · simp only [h1, h2, h3, ↓reduceIte] at hne
            split_ifs at hne with hstep
            · exact htype1 (by omega) hstep
            · exact False.elim (hne rfl)
  -- Helper: sum of `if j.1 + 1 = m then c else 0` over `j : Fin L` equals `c` for `1 ≤ m < L`.
  have hsum_pred : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m < L) (c : ℝ),
      ∑ j : Fin L, (if j.1 + 1 = m then c else 0) = c := by
    intro m hm1 hmL c
    rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin L)]
    · have h : m - 1 + 1 = m := by omega
      simp [h]
    · intro j _ hjne
      have hne : j.1 + 1 ≠ m := fun h => hjne (Fin.ext (by change j.1 = m - 1; omega))
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  -- Row sum bounds: `∑ j, g k j ≤ w k` for all `k`, and `∑ j, g va j ≤ w va - wmin`.
  have hrow_va : ∑ j : Fin L, g va j ≤ w va - wmin := by
    have hnk : ¬ A.rel v0 va := hnonarc_ge_a va (le_refl a)
    have hterm : ∀ j : Fin L, g va j = if a < L - 1 ∧ j = va then w va - wmin else 0 := by
      intro j
      simp only [g, hnk, not_false_eq_true, ↓reduceIte]
      change (if a < a then _ else if a = a then _ else _) = _
      simp only [lt_irrefl, ↓reduceIte]
    simp_rw [hterm]
    by_cases hal : a < L - 1
    · rw [Finset.sum_eq_single va]
      · simp [hal]
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hal, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact sub_nonneg.mpr (hwmin_le va)
  have hrow_le : ∀ k : Fin L, ∑ j : Fin L, g k j ≤ w k := by
    intro k
    by_cases hnk : A.rel v0 k
    · have h0 : ∀ j : Fin L, g k j = 0 := fun j => by simp [g, hnk]
      simp_rw [h0, Finset.sum_const_zero]
      exact hw k
    · by_cases h1 : k.1 < a
      · have hterm : ∀ j : Fin L, g k j = if j = k then w k else 0 := fun j => by
          simp [g, hnk, h1]
        simp_rw [hterm]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · by_cases h2 : k.1 = a
        · have hka : k = va := Fin.ext h2
          subst hka
          linarith [hrow_va, hwmin_nn]
        · by_cases h3 : k.1 < L - 1
          · have hterm : ∀ j : Fin L, g k j =
                (if j.1 + 1 = k.1 then wmin else 0) + (if j = k then w k - wmin else 0) :=
              fun j => by simp [g, hnk, h1, h2, h3]
            simp_rw [hterm, Finset.sum_add_distrib]
            rw [hsum_pred k.1 (by omega) k.2 wmin]
            have h2nd : ∑ j : Fin L, (if j = k then w k - wmin else 0) = w k - wmin := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [h2nd]
            linarith
          · have hterm : ∀ j : Fin L, g k j = if j.1 + 1 = k.1 then wmin else 0 := fun j => by
              simp [g, hnk, h1, h2, h3]
            simp_rw [hterm]
            rw [hsum_pred k.1 (by omega) k.2 wmin]
            exact hwmin_le k
  -- Column sum lower bound: for every `(v0, j) ∈ symNonEdges A`, `w j ≤ ∑ k, g k j`.
  have hcol_ge : ∀ j : Fin L, (v0, j) ∈ symNonEdges A → w j ≤ ∑ k : Fin L, g k j := by
    intro j hj
    have hes := (hesym_from0 j).mp ((mem_symNonEdges A (v0, j)).mp hj)
    have hnj : ¬ A.rel v0 j := hes.1
    have hjlt : j.1 < L - 1 := hes.2
    by_cases h1 : j.1 < a
    · have hgj : g j j = w j := by simp [g, hnj, h1]
      rw [← hgj]
      exact Finset.single_le_sum (fun k _ => hg_nn k j) (Finset.mem_univ j)
    · let jsucc : Fin L := ⟨j.1 + 1, by omega⟩
      have hne_js : j ≠ jsucc := fun h => by
        have := congrArg Fin.val h; change j.1 = j.1 + 1 at this; omega
      have hpair : g j j + g jsucc j ≤ ∑ k : Fin L, g k j := by
        have hsub : ({j, jsucc} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hg_nn k j)
        rwa [Finset.sum_pair hne_js] at hle
      have hgj : g j j = w j - wmin := by
        by_cases hja : j.1 = a
        · simp [g, hnj, hja, show a < L - 1 by omega]
        · simp [g, hnj, h1, hja, hjlt]
      have hgjs : wmin ≤ g jsucc j := by
        have hnjs : ¬ A.rel v0 jsucc := hnonarc_ge_a jsucc (by change a ≤ j.1 + 1; omega)
        have hlt1 : ¬ jsucc.1 < a := by change ¬ j.1 + 1 < a; omega
        have hne2 : jsucc.1 ≠ a := by change j.1 + 1 ≠ a; omega
        have hstep : j.1 + 1 = jsucc.1 := rfl
        by_cases h3 : jsucc.1 < L - 1
        · simp only [g, hnjs, not_false_eq_true, ↓reduceIte, hlt1, hne2, h3, hstep]
          have hnn : 0 ≤ (if j = jsucc then w jsucc - wmin else 0) := by
            split_ifs
            · exact sub_nonneg.mpr (hwmin_le jsucc)
            · exact le_rfl
          linarith
        · simp [g, hnjs, hlt1, hne2, h3, hstep]
      linarith
  -- Construct `f` and `u` by routing `asymCoveredAt A v0` into global-pool overflow `u`.
  let f : (Fin L × Fin L) → (Fin L × Fin L) → ℝ := fun ik e =>
    if ik.1 = v0 ∧ e.1 = v0 ∧ ik ∈ asymUncoveredNonArcs A then g ik.2 e.2 else 0
  let u : Fin L × Fin L → ℝ := fun e =>
    if e.1 = v0 then ∑ k ∈ asymCoveredAt A v0, g k e.2 else 0
  have hf_nn : ∀ ik e, 0 ≤ f ik e := fun ik e => by
    dsimp only [f]
    split_ifs
    · exact hg_nn ik.2 e.2
    · exact le_rfl
  have hu_nn : ∀ e, 0 ≤ u e := fun e => by
    dsimp only [u]; split_ifs
    · exact Finset.sum_nonneg (fun k _ => hg_nn k e.2)
    · exact le_rfl
  refine
    { f := f
      u := u
      f_nonneg := hf_nn
      u_nonneg := hu_nn
      supply_sym_le := fun i k hik => ?_
      demand_sym_ge := fun a' b' hab => ?_
      pool_le := ?_ }
  · -- `(S_sym)` at `(i, k) ∈ asymUncoveredNonArcs A`.
    by_cases hi : i = v0
    · subst hi
      simp only [v0, ↓reduceIte, one_mul]
      calc
        ∑ e ∈ symGamma A v0 k, f (v0, k) e
            = ∑ e ∈ (symGamma A v0 k).filter (fun e => e.1 = v0), g k e.2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases he : e.1 = v0 <;> simp [f, hik, he]
        _ = ∑ j ∈ ((symGamma A v0 k).filter (fun e => e.1 = v0)).image Prod.snd, g k j := by
              symm
              rw [Finset.sum_image]
              intro e₁ he₁ e₂ he₂ heq
              exact Prod.ext
                ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
        _ ≤ ∑ j : Fin L, g k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg_nn k j)
        _ ≤ w k := hrow_le k
    · have h0 : ∑ e ∈ symGamma A i k, f (i, k) e = 0 :=
        Finset.sum_eq_zero (fun e _ => by simp [f, hi])
      rw [h0]
      simp only [v0] at hi
      simp [hi]
  · -- `(D_sym)` at `(a', b') ∈ symNonEdges A`.
    by_cases ha' : a' = v0
    · subst ha'
      simp only [v0, ↓reduceIte, one_mul]
      have hu_eq : u (v0, b') = ∑ k ∈ asymCoveredAt A v0, g k b' := by simp [u]
      have hunc_le :
          ∑ k ∈ asymUncoveredAt A v0, g k b' ≤
            ∑ ik ∈ (asymUncoveredNonArcs A).filter
                (fun ik => (v0, b') ∈ symGamma A ik.1 ik.2),
              f ik (v0, b') := by
        calc
          ∑ k ∈ asymUncoveredAt A v0, g k b'
              = ∑ k ∈ (asymUncoveredAt A v0).filter (fun k => g k b' ≠ 0), g k b' := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                by_cases h0 : g k b' = 0 <;> simp [h0]
          _ = ∑ ik ∈ ((asymUncoveredAt A v0).filter (fun k => g k b' ≠ 0)).image
                (fun k => (v0, k)), f ik (v0, b') := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl (fun k hk => ?_)
                  have hkU : (v0, k) ∈ asymUncoveredNonArcs A := by
                    have h := (mem_asymUncoveredAt A v0 k).mp (Finset.mem_filter.mp hk).1
                    exact (mem_asymUncoveredNonArcs A (v0, k)).mpr h
                  simp [f, hkU]
                · intro _ _ _ _ h; exact congrArg Prod.snd h
          _ ≤ ∑ ik ∈ (asymUncoveredNonArcs A).filter
                (fun ik => (v0, b') ∈ symGamma A ik.1 ik.2),
              f ik (v0, b') := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => hf_nn ik _)
                intro ik hik
                rcases Finset.mem_image.mp hik with ⟨k, hk, rfl⟩
                obtain ⟨hkU, hne0⟩ := Finset.mem_filter.mp hk
                refine Finset.mem_filter.mpr ⟨?_, hg_supp k b' hne0⟩
                exact (mem_asymUncoveredNonArcs A (v0, k)).mpr
                  ((mem_asymUncoveredAt A v0 k).mp hkU)
      have htot :
          ∑ k : Fin L, g k b' =
            (∑ k ∈ asymCoveredAt A v0, g k b') + ∑ k ∈ asymUncoveredAt A v0, g k b' := by
        rw [← Finset.sum_union]
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk_not => ?_)
          by_contra hne0
          have hnk : ¬ A.rel v0 k := by
            intro hAk; apply hne0; simp [g, hAk]
          apply hk_not
          by_cases hcov : ∃ e ∈ coveringGamma A v0 k, asymRel A.rel e.1 e.2
          · exact Finset.mem_union_left _ ((mem_asymCoveredAt A v0 k).mpr ⟨hnk, hcov⟩)
          · exact Finset.mem_union_right _ ((mem_asymUncoveredAt A v0 k).mpr ⟨hnk, hcov⟩)
        · rw [Finset.disjoint_left]
          intro k h1 h2
          exact ((mem_asymUncoveredAt A v0 k).mp h2).2 ((mem_asymCoveredAt A v0 k).mp h1).2
      linarith [hcol_ge b' hab, hu_eq, hunc_le, htot]
    · simp only [v0] at ha'
      simp only [ha', ↓reduceIte, zero_mul]
      exact add_nonneg (hu_nn _) (Finset.sum_nonneg (fun ik _ => hf_nn ik _))
  · -- `(Pool)` balance verification.
    have hasym_sum :
        ∑ e ∈ asymArcs A, (if e.1 = v0 then (1 : ℝ) else 0) * w e.2 = wmin := by
      rw [Finset.sum_eq_single (v0, v1)]
      · simp [wmin]
      · rintro ⟨i, j⟩ hij hne
        by_cases hi : i = v0
        · subst hi
          have hj : j = v1 := (hasym_from0 j).mp ((mem_asymArcs A (v0, j)).mp hij)
          exact False.elim (hne (Prod.ext rfl hj))
        · simp [hi]
      · intro hnot
        exact False.elim (hnot ((mem_asymArcs A (v0, v1)).mpr hasym_01))
    have hu_sum_le :
        ∑ e ∈ symNonEdges A, u e ≤
          ∑ k ∈ asymCoveredAt A v0, ∑ j : Fin L, g k j := by
      calc
        ∑ e ∈ symNonEdges A, u e
            = ∑ e ∈ (symNonEdges A).filter (fun e => e.1 = v0), u e := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases he : e.1 = v0 <;> simp [u, he]
        _ = ∑ j ∈ ((symNonEdges A).filter (fun e => e.1 = v0)).image Prod.snd,
              ∑ k ∈ asymCoveredAt A v0, g k j := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl (fun e he => ?_)
                have h1 := (Finset.mem_filter.mp he).2
                simp [u, h1]
              · intro e₁ he₁ e₂ he₂ heq
                exact Prod.ext
                  ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
        _ ≤ ∑ j : Fin L, ∑ k ∈ asymCoveredAt A v0, g k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => Finset.sum_nonneg (fun k _ => hg_nn k j))
        _ = ∑ k ∈ asymCoveredAt A v0, ∑ j : Fin L, g k j := Finset.sum_comm
    have hva_at : va ∈ asymCoveredAt A v0 :=
      (mem_asymCoveredAt A v0 va).mpr ((mem_asymCoveredNonArcs A (v0, va)).mp hva_cov)
    have hcov_bound :
        wmin + ∑ k ∈ asymCoveredAt A v0, ∑ j : Fin L, g k j ≤
          ∑ k ∈ asymCoveredAt A v0, w k := by
      rw [← Finset.add_sum_erase _ _ hva_at, ← Finset.add_sum_erase _ _ hva_at]
      have hrest :
          ∑ k ∈ (asymCoveredAt A v0).erase va, ∑ j : Fin L, g k j ≤
            ∑ k ∈ (asymCoveredAt A v0).erase va, w k :=
        Finset.sum_le_sum (fun k _ => hrow_le k)
      linarith [hrow_va, hrest]
    have hcov_eq :
        ∑ ik ∈ asymCoveredNonArcs A, (if ik.1 = v0 then (1 : ℝ) else 0) * w ik.2 =
          ∑ k ∈ asymCoveredAt A v0, w k := by
      rw [← Finset.sum_filter_of_ne (p := fun ik => ik.1 = v0)]
      · refine Finset.sum_bij (fun ik _ => ik.2) ?_ ?_ ?_ ?_
        · intro ik hik
          obtain ⟨hc, h1⟩ := Finset.mem_filter.mp hik
          rw [← h1]
          exact (mem_asymCoveredAt A ik.1 ik.2).mpr ((mem_asymCoveredNonArcs A ik).mp hc)
        · intro ik₁ h₁ ik₂ h₂ heq
          exact Prod.ext
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        · intro k hk
          refine ⟨(v0, k), Finset.mem_filter.mpr
            ⟨(mem_asymCoveredNonArcs A (v0, k)).mpr ((mem_asymCoveredAt A v0 k).mp hk),
              rfl⟩, rfl⟩
        · intro ik hik
          simp [(Finset.mem_filter.mp hik).2]
      · intro ik _ hne; by_contra h; exact hne (by simp [h])
    linarith [hasym_sum, hu_sum_le, hcov_bound, hcov_eq]

/-- Closed-form single-vertex `AsymDomHallFlowCert` on any chordal-digon directed cycle `C_L`
(`L ≥ 3`) with arbitrary nonnegative weights `w ≥ 0` (at the predecessor of `argmin w`). -/
private lemma chordalCycle_asymDomHallFlowCert_singleVertex
    {L : ℕ} (hL : 3 ≤ L) (A : ReflRel (Fin L))
    (hcyc : ∀ t s : Fin L, asymRel A.rel t s ↔ s.1 = (t.1 + 1) % L)
    (w : Fin L → ℝ) (hw : ∀ t : Fin L, 0 ≤ w t) :
    ∃ r : Fin L, Nonempty (AsymDomHallFlowCert A w (fun t => if t = r then (1 : ℝ) else 0)) := by
  classical
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ w hne
  let rot : Fin L ≃ Fin L :=
    { toFun := fun t => ⟨(m.1 + L - 1 + t.1) % L, Nat.mod_lt _ (by omega)⟩
      invFun := fun s => ⟨(s.1 + L + 1 - m.1) % L, Nat.mod_lt _ (by omega)⟩
      left_inv := fun t => by
        apply Fin.ext
        dsimp only
        have h1 : (m.1 + L - 1 + t.1) % L + L + 1 - m.1 =
            ((m.1 + L - 1 + t.1) % L + (L + 1 - m.1)) := by omega
        rw [h1, Nat.mod_add_mod]
        have h2 : m.1 + L - 1 + t.1 + (L + 1 - m.1) = t.1 + 2 * L := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
      right_inv := fun s => by
        apply Fin.ext
        dsimp only
        have h1 : m.1 + L - 1 + (s.1 + L + 1 - m.1) % L =
            ((s.1 + L + 1 - m.1) % L + (m.1 + L - 1)) := by omega
        rw [h1, Nat.mod_add_mod]
        have h2 : s.1 + L + 1 - m.1 + (m.1 + L - 1) = s.1 + 2 * L := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2] }
  let Arot : ReflRel (Fin L) :=
    { rel := fun t s => A.rel (rot t) (rot s)
      refl := fun t => A.refl (rot t) }
  have hrot_val : ∀ t : Fin L, (rot t).1 = (m.1 + L - 1 + t.1) % L := fun _ => rfl
  have hcyc_rot : ∀ t s : Fin L, asymRel Arot.rel t s ↔ s.1 = (t.1 + 1) % L := by
    intro t s
    change asymRel A.rel (rot t) (rot s) ↔ s.1 = (t.1 + 1) % L
    rw [hcyc]
    have hstep : ((rot t).1 + 1) % L = (m.1 + L - 1 + (t.1 + 1)) % L := by
      rw [hrot_val, Nat.mod_add_mod, Nat.add_assoc]
    rw [hstep, hrot_val]
    constructor
    · intro h
      have hadd := congrArg (fun z => (z + (L + 1 - m.1)) % L) h
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
      have hl : m.1 + L - 1 + s.1 + (L + 1 - m.1) = s.1 + 2 * L := by omega
      have hr : m.1 + L - 1 + (t.1 + 1) + (L + 1 - m.1) = (t.1 + 1) + 2 * L := by omega
      rw [hl, hr, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt s.2] at hadd
      exact hadd
    · intro h
      rw [h, Nat.add_mod_mod]
  have hrot1 : rot ⟨1, by omega⟩ = m := by
    apply Fin.ext
    rw [hrot_val]
    have h : m.1 + L - 1 + 1 = m.1 + L := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  have hmin_rot : ∀ t : Fin L, w (rot ⟨1, by omega⟩) ≤ w (rot t) := by
    intro t
    rw [hrot1]
    exact hm_min (rot t) (Finset.mem_univ _)
  let cert0 := chordalCycle_asymDomHallFlowCert_zero hL Arot hcyc_rot (fun t => w (rot t))
    (fun t => hw (rot t)) hmin_rot
  let r : Fin L := rot ⟨0, by omega⟩
  have hp_eq : (fun t : Fin L => if t = (⟨0, by omega⟩ : Fin L) then (1 : ℝ) else 0) =
      (fun t : Fin L => if rot t = r then (1 : ℝ) else 0) := by
    funext t
    simp [r]
  rw [hp_eq] at cert0
  exact ⟨r, ⟨asymDomHallFlowCert_transport_equiv Arot A rot (fun _ _ => Iff.rfl) w
    (fun t => if t = r then (1 : ℝ) else 0) cert0⟩⟩

/-- **Theorem 5 (FLAGSHIP #3 — Single-Vertex Closure of `Δ^+(A_asym) ≤ 1`,
`maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex`):**
For every finite nonempty reflexive digraph `A` (allowing arbitrary digons and arbitrary non-edges)
with maximum asymmetric out-degree `≤ 1` and every `w ≥ 0`, there exists a single vertex `r`
admitting an explicit closed-form `AsymDomHallFlowCert A w (e_r)`. -/
theorem maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex {V : Type*}
    [Fintype V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymOut A u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    ∃ r : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = r then (1 : ℝ) else 0)) := by
  classical
  by_cases hsink : ∃ r : V, asymOut A r = ∅
  · obtain ⟨r, hr⟩ := hsink
    let S : Finset V := {r}
    have hS_closed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u := by
      intro u hu v hv huv
      have hur : u = r := Finset.mem_singleton.mp hu
      subst hur
      by_contra hvu
      have hv_mem : v ∈ asymOut A u := (mem_asymOut A u v).mpr ⟨huv, hvu⟩
      rw [hr] at hv_mem
      exact Finset.notMem_empty v hv_mem
    have hrS : r ∈ S := Finset.mem_singleton_self r
    let AS := restrictRel A S
    have hsub_u : ∀ x : S, x = ⟨r, hrS⟩ := fun x =>
      Subtype.ext (Finset.mem_singleton.mp x.2)
    have hasym_e : asymArcs AS = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_asymArcs, asymRel, Finset.notMem_empty, iff_false]
      rintro ⟨_, h2⟩
      rw [hsub_u a, hsub_u b] at h2
      exact h2 (AS.refl _)
    have hsym_e : symNonEdges AS = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_symNonEdges, esymRel, Finset.notMem_empty, iff_false]
      rintro ⟨hne, _⟩
      exact hne ((hsub_u a).trans (hsub_u b).symm)
    let certS : AsymDomHallFlowCert AS (fun x : S => w x.1) (fun _ : S => (1 : ℝ)) :=
      { f := fun _ _ => 0
        u := fun _ => 0
        f_nonneg := fun _ _ => le_rfl
        u_nonneg := fun _ => le_rfl
        supply_sym_le := fun _ k _ => by simpa using hw k.1
        demand_sym_ge := fun _ _ hab => by
          rw [hsym_e] at hab; exact False.elim (Finset.notMem_empty _ hab)
        pool_le := by
          rw [hasym_e, hsym_e, Finset.sum_empty, Finset.sum_empty, add_zero]
          exact Finset.sum_nonneg (fun ik _ => by simpa using hw ik.2.1) }
    let cLift := asymDomHallFlowCert_lift_of_asymOutClosed A w hw S hS_closed
      (fun _ : S => (1 : ℝ)) (fun _ => by norm_num) certS
    have hp_eq : (fun i : V => if _ : i ∈ S then (1 : ℝ) else 0) =
        (fun i : V => if i = r then (1 : ℝ) else 0) := by
      funext i
      by_cases hi : i = r
      · subst hi; simp [S]
      · have hnot : i ∉ S := fun h => hi (Finset.mem_singleton.mp h)
        simp [hnot, hi]
    rw [hp_eq] at cLift
    exact ⟨r, ⟨cLift⟩⟩
  · -- Every vertex has a unique asymmetric out-neighbor `nxt u`.
    push Not at hsink
    have hex_nxt : ∀ u : V, ∃ v : V, asymRel A.rel u v ∧ ∀ z : V, asymRel A.rel u z → z = v := by
      intro u
      have hne : (asymOut A u).Nonempty := hsink u
      have hcard1 : (asymOut A u).card = 1 := le_antisymm (hdeg u) (Finset.card_pos.mpr hne)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ asymOut A u := hv ▸ Finset.mem_singleton_self v
      refine ⟨v, (mem_asymOut A u v).mp hv_mem, fun z hz => ?_⟩
      have hz_mem : z ∈ asymOut A u := (mem_asymOut A u z).mpr hz
      rw [hv] at hz_mem
      exact Finset.mem_singleton.mp hz_mem
    choose nxt hnxt_rel hnxt_uniq using hex_nxt
    -- Pigeonhole yields a periodic orbit `nxt^[L] x = x` with `L > 0`.
    have hex_per : ∃ L : ℕ, 0 < L ∧ ∃ x : V, nxt^[L] x = x := by
      let x0 : V := Classical.arbitrary V
      have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card V + 1) => nxt^[k.1] x0) hlt
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hij | hji
      · refine ⟨j.1 - i.1, by omega, nxt^[i.1] x0, ?_⟩
        rw [← Function.iterate_add_apply]
        have hadd : j.1 - i.1 + i.1 = j.1 := by omega
        rw [hadd, ← heq]
      · refine ⟨i.1 - j.1, by omega, nxt^[j.1] x0, ?_⟩
        rw [← Function.iterate_add_apply]
        have hadd : i.1 - j.1 + j.1 = i.1 := by omega
        rw [hadd, heq]
    let L : ℕ := Nat.find hex_per
    have hL_spec := Nat.find_spec hex_per
    have hL_pos : 0 < L := hL_spec.1
    obtain ⟨x, hx_per⟩ := hL_spec.2
    change nxt^[L] x = x at hx_per
    -- Minimality of `L` ensures `t ↦ nxt^[t.1] x` is injective on `Fin L`.
    have hinj : Function.Injective (fun t : Fin L => nxt^[t.1] x) := by
      intro i j heq
      dsimp only at heq
      by_contra hne
      have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hij | hji
      · have hmin := Nat.find_min hex_per (m := j.1 - i.1) (by omega)
        apply hmin
        refine ⟨by omega, nxt^[i.1] x, ?_⟩
        rw [← Function.iterate_add_apply]
        have hadd : j.1 - i.1 + i.1 = j.1 := by omega
        rw [hadd, ← heq]
      · have hmin := Nat.find_min hex_per (m := i.1 - j.1) (by omega)
        apply hmin
        refine ⟨by omega, nxt^[j.1] x, ?_⟩
        rw [← Function.iterate_add_apply]
        have hadd : i.1 - j.1 + j.1 = i.1 := by omega
        rw [hadd, heq]
    -- `L ≥ 3` because `asymRel` is irreflexive (`L ≠ 1`) and asymmetric (`L ≠ 2`).
    have hL3 : 3 ≤ L := by
      have hne1 : L ≠ 1 := by
        intro h1
        rw [h1, Function.iterate_one] at hx_per
        have h := hnxt_rel x
        rw [hx_per] at h
        exact h.2 (A.refl x)
      have hne2 : L ≠ 2 := by
        intro h2
        rw [h2, Function.iterate_succ_apply', Function.iterate_one] at hx_per
        have h1 := hnxt_rel x
        have h2' := hnxt_rel (nxt x)
        rw [hx_per] at h2'
        exact h1.2 h2'.1
      omega
    have hmod_iter : ∀ t : Fin L, nxt (nxt^[t.1] x) = nxt^[(t.1 + 1) % L] x := by
      intro t
      rw [← Function.iterate_succ_apply' nxt t.1 x]
      change nxt^[t.1 + 1] x = nxt^[(t.1 + 1) % L] x
      by_cases hlt : t.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : t.1 + 1 = L := by omega
        rw [heq, Nat.mod_self, Function.iterate_zero_apply]
        exact hx_per
    -- Extract the `A_asym`-out-closed cycle `S = {nxt^[t] x | t : Fin L}`.
    let S : Finset V := Finset.univ.image (fun t : Fin L => nxt^[t.1] x)
    have hS_closed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
      by_contra hvu
      have hv_eq : v = nxt (nxt^[t.1] x) := hnxt_uniq (nxt^[t.1] x) v ⟨huv, hvu⟩
      rw [hmod_iter t] at hv_eq
      apply hv
      rw [hv_eq]
      exact Finset.mem_image.mpr
        ⟨⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, rfl⟩
    let eS : Fin L ≃ S := Equiv.ofBijective
      (fun t : Fin L => ⟨nxt^[t.1] x, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩)
      ⟨fun i j h => hinj (congrArg Subtype.val h),
       fun ⟨u, hu⟩ => by
         rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
         exact ⟨t, rfl⟩⟩
    let Acyc : ReflRel (Fin L) :=
      { rel := fun t s => A.rel (eS t).1 (eS s).1
        refl := fun t => A.refl (eS t).1 }
    have hcyc : ∀ t s : Fin L, asymRel Acyc.rel t s ↔ s.1 = (t.1 + 1) % L := by
      intro t s
      change asymRel A.rel (nxt^[t.1] x) (nxt^[s.1] x) ↔ s.1 = (t.1 + 1) % L
      constructor
      · intro hasym
        have heq := hnxt_uniq (nxt^[t.1] x) (nxt^[s.1] x) hasym
        rw [hmod_iter t] at heq
        let nextT : Fin L := ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        exact congrArg Fin.val (hinj (a₁ := s) (a₂ := nextT) heq)
      · intro hs
        have hstep : nxt^[s.1] x = nxt (nxt^[t.1] x) := by rw [hmod_iter t, hs]
        rw [hstep]
        exact hnxt_rel (nxt^[t.1] x)
    obtain ⟨t0, ⟨certC⟩⟩ := chordalCycle_asymDomHallFlowCert_singleVertex hL3 Acyc hcyc
      (fun t => w (eS t).1) (fun t => hw (eS t).1)
    let rS : S := eS t0
    have hpS_eq : (fun t : Fin L => if t = t0 then (1 : ℝ) else 0) =
        (fun t : Fin L => if eS t = rS then (1 : ℝ) else 0) := by
      funext t; simp [rS]
    rw [hpS_eq] at certC
    let certS := asymDomHallFlowCert_transport_equiv Acyc (restrictRel A S) eS
      (fun _ _ => Iff.rfl) (fun u : S => w u.1) (fun u : S => if u = rS then (1 : ℝ) else 0) certC
    let cLift := asymDomHallFlowCert_lift_of_asymOutClosed A w hw S hS_closed
      (fun u : S => if u = rS then (1 : ℝ) else 0)
      (fun u => by split_ifs <;> norm_num) certS
    have hp_eq :
        (fun i : V => if h : i ∈ S then (if (⟨i, h⟩ : S) = rS then (1 : ℝ) else 0) else 0) =
        (fun i : V => if i = rS.1 then (1 : ℝ) else 0) := by
      funext i
      by_cases hi : i = rS.1
      · subst hi
        have hmem : rS.1 ∈ S := rS.2
        simp [hmem]
      · by_cases hmem : i ∈ S
        · have hne : (⟨i, hmem⟩ : S) ≠ rS := fun h => hi (congrArg Subtype.val h)
          simp [hmem, hne, hi]
        · simp [hmem, hi]
    rw [hp_eq] at cLift
    exact ⟨rS.1, ⟨cLift⟩⟩

/-- **Theorem 5 (`maxOutDeg_asym_le_one_asymDomTransshipment`):**
Every finite nonempty reflexive digraph `A` with `Δ^+(A_asym) ≤ 1` (arbitrary digons & non-edges!)
satisfies `AsymDomTransshipment A w` for every `w ≥ 0`. -/
theorem maxOutDeg_asym_le_one_asymDomTransshipment {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymOut A u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    AsymDomTransshipment A w := by
  classical
  obtain ⟨r, ⟨cert⟩⟩ := maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex A hdeg w hw
  refine asymDomHallFlowCert_implies_asymDomTransshipment A w
    (fun i => if i = r then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

/-- **Theorem 5 (FLAGSHIP #3 — Single-Vertex Closure of `Δ^-(A_asym) ≤ 1`,
`maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex`):**
For every finite nonempty reflexive digraph `A` (allowing arbitrary digons and arbitrary non-edges)
with maximum asymmetric in-degree `≤ 1` and every `w ≥ 0`, there exists a single vertex `r`
admitting an explicit single-vertex `AsymDomHallFlowCert A w (e_r)`. -/
theorem maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex {V : Type*}
    [Fintype V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    ∃ r : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = r then (1 : ℝ) else 0)) := by
  classical
  -- Extract a sink SCC `S` of the asymmetric subgraph `A_asym`.
  let Aasym : ReflRel V :=
    { rel := fun u v => u = v ∨ asymRel A.rel u v
      refl := fun _ => Or.inl rfl }
  obtain ⟨t, _, ht_max⟩ := exists_max_scc Aasym (Classical.arbitrary V)
  let S : Finset V := Finset.univ.filter (fun u => Relation.ReflTransGen Aasym.rel t u)
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, .refl⟩
  have hS_ne : Nonempty S := ⟨⟨t, htS⟩⟩
  have hS_closed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u := by
    intro u hu v hv huv
    by_contra hvu
    have htu : Relation.ReflTransGen Aasym.rel t u := (Finset.mem_filter.mp hu).2
    have htv : Relation.ReflTransGen Aasym.rel t v :=
      Relation.ReflTransGen.tail htu (Or.inr ⟨huv, hvu⟩)
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, htv⟩)
  let AS := restrictRel A S
  -- Prove `Δ^+(AS_asym) ≤ 1` via double counting on the strongly connected sink component `S`.
  have hdegS_out : ∀ u : S, (asymOut AS u).card ≤ 1 := by
    by_cases hcard1 : Fintype.card S ≤ 1
    · intro u
      have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard1
      have hemp : asymOut AS u = ∅ := by
        ext v
        simp only [mem_asymOut, asymRel, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩
        rw [Subsingleton.elim u v] at h2
        exact h2 (AS.refl v)
      rw [hemp, Finset.card_empty]
      omega
    · have hcard2 : 2 ≤ Fintype.card S := by omega
      have hge1 : ∀ u : S, 1 ≤ (asymOut AS u).card := by
        intro u
        have her_pos : 0 < (Finset.univ.erase u).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
        obtain ⟨v, hv_er⟩ := Finset.card_pos.mp her_pos
        have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
        have htu : Relation.ReflTransGen Aasym.rel t u.1 := (Finset.mem_filter.mp u.2).2
        have htv : Relation.ReflTransGen Aasym.rel t v.1 := (Finset.mem_filter.mp v.2).2
        have huv_path : Relation.ReflTransGen Aasym.rel u.1 v.1 :=
          Relation.ReflTransGen.trans (ht_max u.1 htu) htv
        have hstep : ∃ y : V, asymRel A.rel u.1 y := by
          have hgen : ∀ a b : V, Relation.ReflTransGen Aasym.rel a b → a ≠ b →
              ∃ y : V, asymRel A.rel a y := by
            intro a b hp
            induction hp using Relation.ReflTransGen.head_induction_on with
            | refl => intro hne; exact False.elim (hne rfl)
            | @head a c hac hcb ih =>
              intro hab
              rcases hac with rfl | hasym
              · exact ih hab
              · exact ⟨c, hasym⟩
          exact hgen u.1 v.1 huv_path (fun h => hvu (Subtype.ext h.symm))
        obtain ⟨y, hy_asym⟩ := hstep
        have hyS : y ∈ S := by
          by_contra hy_not
          exact hy_asym.2 (hS_closed u.1 u.2 y hy_not hy_asym.1)
        exact Finset.card_pos.mpr ⟨⟨y, hyS⟩, (mem_asymOut AS u ⟨y, hyS⟩).mpr hy_asym⟩
      have hin_le : ∀ v : S, (asymIn AS v).card ≤ 1 := by
        intro v
        have hsub : (asymIn AS v).image Subtype.val ⊆ asymIn A v.1 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (mem_asymIn A v.1 u.1).mpr ((mem_asymIn AS v u).mp hu)
        have hcard_eq : ((asymIn AS v).image Subtype.val).card = (asymIn AS v).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        rw [← hcard_eq]
        exact le_trans (Finset.card_le_card hsub) (hdeg v.1)
      have hdouble :
          ∑ u : S, (asymOut AS u).card = ∑ v : S, (asymIn AS v).card := by
        have h1 : ∀ u : S, (asymOut AS u).card =
            ∑ v : S, if asymRel AS.rel u v then (1 : ℕ) else 0 := by
          intro u
          rw [asymOut, Finset.card_filter]
        have h2 : ∀ v : S, (asymIn AS v).card =
            ∑ u : S, if asymRel AS.rel u v then (1 : ℕ) else 0 := by
          intro v
          rw [asymIn, Finset.card_filter]
        simp_rw [h1, h2]
        exact Finset.sum_comm
      have hsum_le : ∑ u : S, (asymOut AS u).card ≤ Fintype.card S := by
        calc
          ∑ u : S, (asymOut AS u).card = ∑ v : S, (asymIn AS v).card := hdouble
          _ ≤ ∑ _v : S, (1 : ℕ) := Finset.sum_le_sum (fun v _ => hin_le v)
          _ = Fintype.card S := by simp
      intro u0
      by_contra hgt
      have hge2 : 2 ≤ (asymOut AS u0).card := by omega
      have hsplit : ∑ u : S, (asymOut AS u).card =
          (asymOut AS u0).card + ∑ u ∈ Finset.univ.erase u0, (asymOut AS u).card :=
        (Finset.add_sum_erase Finset.univ (fun u => (asymOut AS u).card)
          (Finset.mem_univ u0)).symm
      have hrest : (Finset.univ.erase u0).card ≤
          ∑ u ∈ Finset.univ.erase u0, (asymOut AS u).card := by
        calc
          (Finset.univ.erase u0).card = ∑ _u ∈ Finset.univ.erase u0, (1 : ℕ) := by simp
          _ ≤ ∑ u ∈ Finset.univ.erase u0, (asymOut AS u).card :=
            Finset.sum_le_sum (fun u _ => hge1 u)
      have her_card : (Finset.univ.erase u0).card = Fintype.card S - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ]
      omega
  obtain ⟨rS, ⟨certS⟩⟩ := maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex AS hdegS_out
    (fun u : S => w u.1) (fun u : S => hw u.1)
  let cLift := asymDomHallFlowCert_lift_of_asymOutClosed A w hw S hS_closed
    (fun u : S => if u = rS then (1 : ℝ) else 0)
    (fun u => by split_ifs <;> norm_num) (by convert certS using 1; funext u; split_ifs <;> rfl)
  have hp_eq :
      (fun i : V => if h : i ∈ S then (if (⟨i, h⟩ : S) = rS then (1 : ℝ) else 0) else 0) =
      (fun i : V => if i = rS.1 then (1 : ℝ) else 0) := by
    funext i
    by_cases hi : i = rS.1
    · subst hi
      have hmem : rS.1 ∈ S := rS.2
      simp [hmem]
    · by_cases hmem : i ∈ S
      · have hne : (⟨i, hmem⟩ : S) ≠ rS := fun h => hi (congrArg Subtype.val h)
        simp [hmem, hne, hi]
      · simp [hmem, hi]
  rw [hp_eq] at cLift
  exact ⟨rS.1, ⟨cLift⟩⟩

/-- **Theorem 5 (`maxInDeg_asym_le_one_asymDomTransshipment`):**
Every finite nonempty reflexive digraph `A` with `Δ^-(A_asym) ≤ 1` (arbitrary digons & non-edges!)
satisfies `AsymDomTransshipment A w` for every `w ≥ 0`. -/
theorem maxInDeg_asym_le_one_asymDomTransshipment {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    AsymDomTransshipment A w := by
  classical
  obtain ⟨r, ⟨cert⟩⟩ := maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex A hdeg w hw
  refine asymDomHallFlowCert_implies_asymDomTransshipment A w
    (fun i => if i = r then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

/-- **Theorem 5 Transpose-Duality Link (`maxInDeg_asym_le_one_dual_transpose`):**
If `Δ^-(A_asym) ≤ 1`, then `A.transpose` has `Δ^+(A_asym^T) ≤ 1` and for every `p ≥ 0` there
exists a single vertex `r` such that `AsymDomHallFlowCert A (e_r) p` is nonempty (via
`asymDomHallFlowCert_transpose_duality`). -/
theorem maxInDeg_asym_le_one_dual_transpose {V : Type*} [Fintype V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A u).card ≤ 1)
    (p : V → ℝ) (hp : ∀ u : V, 0 ≤ p u) :
    ∃ r : V, Nonempty (AsymDomHallFlowCert A (fun i => if i = r then (1 : ℝ) else 0) p) := by
  classical
  have hdegT : ∀ u : V, (asymOut A.transpose u).card ≤ 1 := by
    intro u
    have heq : asymOut A.transpose u = asymIn A u := by
      ext v
      simp only [mem_asymOut, mem_asymIn, asymRel, ReflRel.transpose]
    rw [heq]
    exact hdeg u
  obtain ⟨r, hcertT⟩ :=
    maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex A.transpose hdegT p hp
  exact ⟨r, (asymDomHallFlowCert_transpose_duality A
    (fun i => if i = r then (1 : ℝ) else 0) p).mpr hcertT⟩

end MaxAsymDegLeOneClosure

open Classical in
/-- Helper bounding `transshipmentRow` from below via an explicit pointwise upper bound `ub` on `z` over
`coveringGamma A i k`. -/
private lemma transshipmentRow_ge_of_ub {n : ℕ} (A : ReflRel (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 ≤ w j) (z : Fin n × Fin n → ℝ) (i : Fin n)
    (ub : Fin n → ℝ) (hub0 : ∀ k : Fin n, 0 ≤ ub k)
    (hub : ∀ k : Fin n, ¬ A.rel i k → ∀ e ∈ coveringGamma A i k, z e ≤ ub k) :
    (∑ j ∈ compatEdges A i, w j * z (i, j)) -
        (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * ub k) ≤
      transshipmentRow A w z i := by
  rw [transshipmentRow]
  refine sub_le_sub_left ?_ _
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hnik : ¬ A.rel i k := (Finset.mem_filter.mp hk).2
  refine mul_le_mul_of_nonneg_left ?_ (hw k)
  split_ifs with hne
  · exact Finset.sup'_le hne z (fun e he => hub k hnik e he)
  · exact hub0 k


/-- Adjacency matrix of `A = C_4 + (2 → 3)` (`0→3, 1→2, 2→0, 2→3, 3→1`) on `Fin 4`. -/
def n4DisjointAMat : Fin 4 → Fin 4 → Bool :=
  ![![true, false, false, true],
    ![false, true, true, false],
    ![true, false, true, true],
    ![false, true, false, true]]

/-- Adjacency matrix of `A' = A ∪ {(3, 2)}` (digon-symmetrization of `(2, 3)`). -/
def n4DisjointA'Mat : Fin 4 → Fin 4 → Bool :=
  ![![true, false, false, true],
    ![false, true, true, false],
    ![true, false, true, true],
    ![false, true, true, true]]

/-- Reflexive relation `A = C_4 + (2 → 3)` on `Fin 4`. -/
def n4DisjointARel : ReflRel (Fin 4) where
  rel i j := n4DisjointAMat i j = true
  refl i := by fin_cases i <;> decide

/-- Reflexive relation `A' = A ∪ {(3, 2)}` on `Fin 4`. -/
def n4DisjointA'Rel : ReflRel (Fin 4) where
  rel i j := n4DisjointA'Mat i j = true
  refl i := by fin_cases i <;> decide

/-- Exact integer weights `w = ![2, 4, 7, 6]` on `n4DisjointARel` / `n4DisjointA'Rel`. -/
def n4DisjointW : Fin 4 → ℝ := ![2, 4, 7, 6]

/-- **Theorem 6B (`n4_digonSym_polytope_disjoint` — Sharp `n = 4` Digon-Symmetrization No-Go):**
On `A = C_4 + (2 → 3)` with `w = ![2, 4, 7, 6]` and its digon-symmetrization `A' = A ∪ {(3, 2)}`:
1. `(2, 3) ∈ E_asym(A)` and `A' = A ∪ {(3, 2)}`;
2. `e_3` certifies `AsymDomHallFlowCert A w (e_3)` (balance `-3`) and `e_2` certifies
   `AsymDomHallFlowCert A' w (e_2)` (balance `-2`), so both polytopes are nonempty;
3. At `z_A = 1_{E_asym(A)}` (`row_A = ![2, -1, 4, -3]`) and `z_{A'} = 1`
   (`row_{A'} = ![-1, 1, -2, 2]`), `4 · row_A + 7 · row_{A'} = ![1, 3, 2, 2] ≥ 1 > 0` at every
   vertex;
4. Consequently `P_univ^{asym}(A, w) ∩ P_univ^{asym}(A', w) = ∅`: NO nonzero nonnegative vector
   `p : Fin 4 → ℝ` can simultaneously satisfy `AsymDomTransshipment` (or `AsymDomHallFlowCert`) for both
   `(A, w)` and `(A', w)`. -/
theorem n4_digonSym_polytope_disjoint :
    asymRel n4DisjointARel.rel 2 3 ∧
    (∀ u v : Fin 4, n4DisjointA'Rel.rel u v ↔ n4DisjointARel.rel u v ∨ (u = 3 ∧ v = 2)) ∧
    Nonempty (AsymDomHallFlowCert n4DisjointARel n4DisjointW
      (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0)) ∧
    Nonempty (AsymDomHallFlowCert n4DisjointA'Rel n4DisjointW
      (fun i : Fin 4 => if i = 2 then (1 : ℝ) else 0)) ∧
    (¬ ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ (0 < ∑ i : Fin 4, p i) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointARel z →
        ∑ i : Fin 4, p i * transshipmentRow n4DisjointARel n4DisjointW z i ≤ 0) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointA'Rel z →
        ∑ i : Fin 4, p i * transshipmentRow n4DisjointA'Rel n4DisjointW z i ≤ 0)) := by
  classical
  have hw_nn : ∀ i : Fin 4, 0 ≤ n4DisjointW i := by
    intro i; fin_cases i <;> norm_num [n4DisjointW]
  -- (1) Exact digon-symmetrization relation.
  have h1 : asymRel n4DisjointARel.rel 2 3 := by dsimp only [n4DisjointARel, asymRel]; decide
  have h2 : ∀ u v : Fin 4, n4DisjointA'Rel.rel u v ↔ n4DisjointARel.rel u v ∨ (u = 3 ∧ v = 2) := by
    intro u v; dsimp only [n4DisjointA'Rel, n4DisjointARel]
    fin_cases u <;> fin_cases v <;> decide
  -- (2a) Single-vertex cert `e_3` on `A` (`f = 0, u = 0`, balance `4 - 7 = -3 ≤ 0`).
  have hcertA : Nonempty (AsymDomHallFlowCert n4DisjointARel n4DisjointW
      (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0)) := by
    refine ⟨{
      f := fun _ _ => 0, u := fun _ => 0
      f_nonneg := fun _ _ => le_rfl, u_nonneg := fun _ => le_rfl
      supply_sym_le := fun i k _ => by
        simp only [Finset.sum_const_zero]
        split_ifs
        · simpa using hw_nn k
        · simp
      demand_sym_ge := fun a b hab => by
        by_cases ha : a = 3
        · subst ha
          have h3b := (mem_symNonEdges n4DisjointARel (3, b)).mp hab
          dsimp only [n4DisjointARel, esymRel] at h3b
          exfalso; fin_cases b <;> revert h3b <;> decide
        · simp [ha]
      pool_le := by
        have hasym :
            ∑ e ∈ asymArcs n4DisjointARel,
              (if e.1 = 3 then (1 : ℝ) else 0) * n4DisjointW e.2 = 4 := by
          rw [Finset.sum_eq_single (3, 1)]
          · norm_num [n4DisjointW]
          · rintro ⟨a, b⟩ hab hne
            by_cases ha : a = 3
            · subst ha
              have h3b := (mem_asymArcs n4DisjointARel (3, b)).mp hab
              dsimp only [n4DisjointARel, asymRel] at h3b
              fin_cases b
              · exfalso; exact absurd h3b.1 (by decide)
              · exact False.elim (hne rfl)
              · exfalso; exact absurd h3b.1 (by decide)
              · exfalso; exact h3b.2 (by decide)
            · simp [ha]
          · intro hnot
            exfalso; apply hnot
            exact (mem_asymArcs n4DisjointARel (3, 1)).mpr
              (by dsimp only [n4DisjointARel, asymRel]; decide)
        have hcov32 : (3, 2) ∈ asymCoveredNonArcs n4DisjointARel := by
          refine (mem_asymCoveredNonArcs n4DisjointARel (3, 2)).mpr
            ⟨by dsimp [n4DisjointARel]; decide, ?_⟩
          refine ⟨(3, 1), (mem_coveringGamma n4DisjointARel 3 2 (3, 1)).mpr ?_, ?_⟩
          · dsimp only [n4DisjointARel]; exact ⟨by decide, by decide, Or.inr ⟨rfl, by decide⟩⟩
          · dsimp only [n4DisjointARel, asymRel]; decide
        have hcov_ge : (7 : ℝ) ≤
            ∑ ik ∈ asymCoveredNonArcs n4DisjointARel,
              (if ik.1 = 3 then (1 : ℝ) else 0) * n4DisjointW ik.2 := by
          have h := Finset.single_le_sum
            (f := fun ik : Fin 4 × Fin 4 => (if ik.1 = 3 then (1 : ℝ) else 0) * n4DisjointW ik.2)
            (fun ik _ => mul_nonneg (by split_ifs <;> norm_num) (hw_nn ik.2)) hcov32
          have hval :
              (if ((3 : Fin 4), (2 : Fin 4)).1 = 3 then (1 : ℝ) else 0) * n4DisjointW 2 = 7 := by
            norm_num [n4DisjointW]
          linarith
        simp only [Finset.sum_const_zero, add_zero]
        linarith
    }⟩
  -- (2b) Single-vertex cert `e_2` on `A'` (`f = 0, u = 0`, balance `2 - 4 = -2 ≤ 0`).
  have hcertA' : Nonempty (AsymDomHallFlowCert n4DisjointA'Rel n4DisjointW
      (fun i : Fin 4 => if i = 2 then (1 : ℝ) else 0)) := by
    refine ⟨{
      f := fun _ _ => 0, u := fun _ => 0
      f_nonneg := fun _ _ => le_rfl, u_nonneg := fun _ => le_rfl
      supply_sym_le := fun i k _ => by
        simp only [Finset.sum_const_zero]
        split_ifs
        · simpa using hw_nn k
        · simp
      demand_sym_ge := fun a b hab => by
        by_cases ha : a = 2
        · subst ha
          have h2b := (mem_symNonEdges n4DisjointA'Rel (2, b)).mp hab
          dsimp only [n4DisjointA'Rel, esymRel] at h2b
          exfalso; fin_cases b <;> revert h2b <;> decide
        · simp [ha]
      pool_le := by
        have hasym :
            ∑ e ∈ asymArcs n4DisjointA'Rel,
              (if e.1 = 2 then (1 : ℝ) else 0) * n4DisjointW e.2 = 2 := by
          rw [Finset.sum_eq_single (2, 0)]
          · norm_num [n4DisjointW]
          · rintro ⟨a, b⟩ hab hne
            by_cases ha : a = 2
            · subst ha
              have h2b := (mem_asymArcs n4DisjointA'Rel (2, b)).mp hab
              dsimp only [n4DisjointA'Rel, asymRel] at h2b
              fin_cases b
              · exact False.elim (hne rfl)
              · exfalso; exact absurd h2b.1 (by decide)
              · exfalso; exact h2b.2 (by decide)
              · exfalso; exact h2b.2 (by decide)
            · simp [ha]
          · intro hnot
            exfalso; apply hnot
            exact (mem_asymArcs n4DisjointA'Rel (2, 0)).mpr
              (by dsimp only [n4DisjointA'Rel, asymRel]; decide)
        have hcov21 : (2, 1) ∈ asymCoveredNonArcs n4DisjointA'Rel := by
          refine (mem_asymCoveredNonArcs n4DisjointA'Rel (2, 1)).mpr
            ⟨by dsimp [n4DisjointA'Rel]; decide, ?_⟩
          refine ⟨(3, 1), (mem_coveringGamma n4DisjointA'Rel 2 1 (3, 1)).mpr ?_, ?_⟩
          · dsimp only [n4DisjointA'Rel]; exact ⟨by decide, by decide, Or.inl ⟨by decide, rfl⟩⟩
          · dsimp only [n4DisjointA'Rel, asymRel]; decide
        have hcov_ge : (4 : ℝ) ≤
            ∑ ik ∈ asymCoveredNonArcs n4DisjointA'Rel,
              (if ik.1 = 2 then (1 : ℝ) else 0) * n4DisjointW ik.2 := by
          have h := Finset.single_le_sum
            (f := fun ik : Fin 4 × Fin 4 => (if ik.1 = 2 then (1 : ℝ) else 0) * n4DisjointW ik.2)
            (fun ik _ => mul_nonneg (by split_ifs <;> norm_num) (hw_nn ik.2)) hcov21
          have hval :
              (if ((2 : Fin 4), (1 : Fin 4)).1 = 2 then (1 : ℝ) else 0) * n4DisjointW 1 = 4 := by
            norm_num [n4DisjointW]
          linarith
        simp only [Finset.sum_const_zero, add_zero]
        linarith
    }⟩
  -- (3) Exact Farkas separation via `zA = 1_{E_asym(A)}` and `zA' ≡ 1`.
  have hdisj : ¬ ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ (0 < ∑ i : Fin 4, p i) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointARel z →
        ∑ i : Fin 4, p i * transshipmentRow n4DisjointARel n4DisjointW z i ≤ 0) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointA'Rel z →
        ∑ i : Fin 4, p i * transshipmentRow n4DisjointA'Rel n4DisjointW z i ≤ 0) := by
    rintro ⟨p, hp_nn, hp_pos, hA_ok, hA'_ok⟩
    let zA : Fin 4 × Fin 4 → ℝ := fun e => if asymRel n4DisjointARel.rel e.1 e.2 then (1 : ℝ) else 0
    have hzA : IsAsymDomZ n4DisjointARel zA :=
      ⟨fun e => by dsimp only [zA]; split_ifs <;> norm_num,
       fun u v h => by simp [zA, h]⟩
    let zA' : Fin 4 × Fin 4 → ℝ := fun _ => (1 : ℝ)
    have hzA' : IsAsymDomZ n4DisjointA'Rel zA' :=
      ⟨fun _ => ⟨by norm_num, le_rfl⟩, fun _ _ _ => rfl⟩
    -- Evaluate `transshipmentRow n4DisjointARel n4DisjointW zA i` using `transshipmentRow_asymDom_eq`.
    have hrowA_eq : ∀ i : Fin 4,
        transshipmentRow n4DisjointARel n4DisjointW zA i = (![2, -1, 4, -3] : Fin 4 → ℝ) i := by
      intro i
      rw [transshipmentRow_asymDom_eq n4DisjointARel n4DisjointW hzA i]
      have hz0_sym : ∑ j ∈ symNonEdgesAt n4DisjointARel i, n4DisjointW j * zA (i, j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hes := (mem_symNonEdgesAt n4DisjointARel i j).mp hj
        have hna : ¬ asymRel n4DisjointARel.rel i j := fun h => hes.2.1 h.1
        simp [zA, hna]
      have hz0_unc :
          ∑ k ∈ asymUncoveredAt n4DisjointARel i, n4DisjointW k *
            (if h : (symGamma n4DisjointARel i k).Nonempty then
              (symGamma n4DisjointARel i k).sup' h zA else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        split_ifs with hne
        · have hsup0 : (symGamma n4DisjointARel i k).sup' hne zA = 0 := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le hne zA (fun e he => ?_)
              have hna : ¬ asymRel n4DisjointARel.rel e.1 e.2 :=
                fun h => ((mem_symGamma n4DisjointARel i k e).mp he).2 h.1
              simp [zA, hna]
            · obtain ⟨e0, he0⟩ := hne
              exact le_trans (hzA.1 e0).1 (Finset.le_sup' zA he0)
          rw [hsup0, mul_zero]
        · rw [mul_zero]
      rw [hz0_sym, hz0_unc, add_zero, sub_zero]
      have hout_eq :
          ∑ j ∈ asymOut n4DisjointARel i, n4DisjointW j =
            ∑ j : Fin 4, if n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false then
              n4DisjointW j else 0 := by
        rw [asymOut, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hiff : asymRel n4DisjointARel.rel i j ↔
            (n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false) := by
          simp [asymRel, n4DisjointARel]
        by_cases h : n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false <;> simp [hiff, h]
      have hcov_eq :
          ∑ k ∈ asymCoveredAt n4DisjointARel i, n4DisjointW k =
            ∑ k : Fin 4,
              if (n4DisjointAMat i k = false ∧
                ∃ x : Fin 4,
                  (n4DisjointAMat i x = true ∧
                    n4DisjointAMat x k = true ∧ n4DisjointAMat k x = false) ∨
                  (n4DisjointAMat i x = true ∧ n4DisjointAMat x i = false ∧
                    n4DisjointAMat x k = true)) then n4DisjointW k else 0 := by
        rw [asymCoveredAt, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hiff :
            (¬ n4DisjointARel.rel i k ∧
              ∃ e ∈ coveringGamma n4DisjointARel i k, asymRel n4DisjointARel.rel e.1 e.2) ↔
            (n4DisjointAMat i k = false ∧
              ∃ x : Fin 4,
                (n4DisjointAMat i x = true ∧
                  n4DisjointAMat x k = true ∧ n4DisjointAMat k x = false) ∨
                (n4DisjointAMat i x = true ∧ n4DisjointAMat x i = false ∧
                  n4DisjointAMat x k = true)) := by
          have hb := isAsymCovered_iff_b0 n4DisjointARel i k
          dsimp only [IsAsymCovered, n4DisjointARel, b0Rel, asymRel] at hb ⊢
          constructor
          · rintro ⟨hn, hex⟩
            have h1 := hb.mp ⟨hn, hex⟩
            refine ⟨by simpa using hn, ?_⟩
            rcases h1.2 with ⟨x, hix, rfl | hx⟩ | ⟨x, rfl | hx, hxk⟩
            · exact False.elim (hn hix)
            · exact ⟨x, Or.inl ⟨hix, hx.1, by simpa using hx.2⟩⟩
            · exact False.elim (hn hxk)
            · exact ⟨x, Or.inr ⟨hx.1, by simpa using hx.2, hxk⟩⟩
          · rintro ⟨hn, x, ⟨hix, hxk, hnkx⟩ | ⟨hix, hnxi, hxk⟩⟩
            · exact hb.mpr ⟨by simp [hn], Or.inl ⟨x, hix, Or.inr ⟨hxk, by simp [hnkx]⟩⟩⟩
            · exact hb.mpr ⟨by simp [hn], Or.inr ⟨x, Or.inr ⟨hix, by simp [hnxi]⟩, hxk⟩⟩
        exact if_congr hiff rfl rfl
      have hex4 : ∀ P : Fin 4 → Prop, (∃ x : Fin 4, P x) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := fun P =>
        ⟨fun ⟨x, hx⟩ => by fin_cases x <;> tauto,
         fun h => by
           rcases h with h | h | h | h
           · exact ⟨0, h⟩
           · exact ⟨1, h⟩
           · exact ⟨2, h⟩
           · exact ⟨3, h⟩⟩
      rw [hout_eq, hcov_eq]
      fin_cases i <;>
        simp only [Fin.sum_univ_four, Fin.isValue, hex4, n4DisjointAMat, n4DisjointW,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    -- Bound `transshipmentRow n4DisjointA'Rel n4DisjointW zA' i ≥ ![-1, 1, -2, 2] i`.
    have hrowA'_ge : ∀ i : Fin 4,
        (![-1, 1, -2, 2] : Fin 4 → ℝ) i ≤ transshipmentRow n4DisjointA'Rel n4DisjointW zA' i := by
      intro i
      have hge := transshipmentRow_ge_of_ub n4DisjointA'Rel n4DisjointW hw_nn zA' i
        (fun _ => (1 : ℝ)) (fun _ => by norm_num) (fun _ _ _ _ => le_rfl)
      have hcompat :
          ∑ j ∈ compatEdges n4DisjointA'Rel i, n4DisjointW j * zA' (i, j) =
            ∑ j : Fin 4, if j ≠ i ∧ n4DisjointA'Mat j i = false then n4DisjointW j else 0 := by
        rw [compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [n4DisjointA'Rel, zA', mul_one, Bool.not_eq_true]
      have hnon :
          ∑ k ∈ Finset.univ.filter (fun k => ¬ n4DisjointA'Rel.rel i k),
              n4DisjointW k * (1 : ℝ) =
            ∑ k : Fin 4, if n4DisjointA'Mat i k = false then n4DisjointW k else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [n4DisjointA'Rel, mul_one, Bool.not_eq_true]
      rw [hcompat, hnon] at hge
      have hval :
          (![-1, 1, -2, 2] : Fin 4 → ℝ) i ≤
            (∑ j : Fin 4, if j ≠ i ∧ n4DisjointA'Mat j i = false then n4DisjointW j else 0) -
            (∑ k : Fin 4, if n4DisjointA'Mat i k = false then n4DisjointW k else 0) := by
        fin_cases i <;>
          simp only [Fin.sum_univ_four, Fin.isValue, n4DisjointA'Mat, n4DisjointW,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          norm_num
      linarith
    -- Farkas combination: `4 · row_A(zA) + 7 · row_{A'}(zA') ≥ ![1, 3, 2, 2] ≥ 1` at every vertex!
    have hfarkas : ∀ i : Fin 4,
        (1 : ℝ) ≤ 4 * transshipmentRow n4DisjointARel n4DisjointW zA i +
          7 * transshipmentRow n4DisjointA'Rel n4DisjointW zA' i := by
      intro i
      have h1i := hrowA_eq i
      have h2i := hrowA'_ge i
      fin_cases i <;> norm_num at h1i h2i ⊢ <;> linarith
    have hcomb_pos :
        0 < 4 * (∑ i : Fin 4, p i * transshipmentRow n4DisjointARel n4DisjointW zA i) +
          7 * (∑ i : Fin 4, p i * transshipmentRow n4DisjointA'Rel n4DisjointW zA' i) := by
      calc
        0 < ∑ i : Fin 4, p i := hp_pos
        _ = ∑ i : Fin 4, p i * (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 4, p i * (4 * transshipmentRow n4DisjointARel n4DisjointW zA i +
              7 * transshipmentRow n4DisjointA'Rel n4DisjointW zA' i) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfarkas i) (hp_nn i))
        _ = 4 * (∑ i : Fin 4, p i * transshipmentRow n4DisjointARel n4DisjointW zA i) +
              7 * (∑ i : Fin 4, p i * transshipmentRow n4DisjointA'Rel n4DisjointW zA' i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith [hA_ok zA hzA, hA'_ok zA' hzA']
  exact ⟨h1, h2, hcertA, hcertA', hdisj⟩



/-- Left-Galois residual `(S \ H)(u, v) := ∀ x, S x u → H x v`. -/
def leftRes {V : Type*} (S H : V → V → Prop) (u v : V) : Prop :=
  ∀ x : V, S x u → H x v

/-- First component `H₁' := A ∪ ((A \ H₁) · B_0(A))` of the all-reflexive residual endomorphism. -/
def endoH1 {V : Type*} (A H₁ : ReflRel V) : ReflRel V where
  rel u v := A.rel u v ∨ ∃ x : V, leftRes A.rel H₁.rel u x ∧ b0Rel A.rel x v
  refl u := Or.inl (A.refl u)

/-- Second component `H₂' := Δ ∪ (((B_0(A) \ H₂) · A) \ D_2(A))` of the all-reflexive residual
endomorphism. -/
def endoH2 {V : Type*} (A H₂ : ReflRel V) : ReflRel V where
  rel u v :=
    u = v ∨ ((∃ x : V, leftRes (b0Rel A.rel) H₂.rel u x ∧ A.rel x v) ∧ ¬ digonRel A.rel u v)
  refl _ := Or.inl rfl

/-- **All-Reflexive Residual Endomorphism (`allReflexive_residual_endomorphism_isExtPair`):**
For EVERY reflexive relation `A` (arbitrary digons, arbitrary non-edges, even infinite `V`) and
EVERY compatible extension pair `(H₁, H₂) ∈ Ext(A, B_0(A))`, the residual endomorphism
`(endoH1 A H₁, endoH2 A H₂)` lies in `Ext(A, B_0(A))`. -/
theorem allReflexive_residual_endomorphism_isExtPair {V : Type*} (A H₁ H₂ : ReflRel V)
    (hExt : IsExtPair A (b0ReflRel A) H₁ H₂) :
    IsExtPair A (b0ReflRel A) (endoH1 A H₁) (endoH2 A H₂) := by
  obtain ⟨hA, hB0, hComp⟩ := hExt
  have hb0_to_A : ∀ {u v : V}, b0Rel A.rel u v → A.rel u v := by
    rintro u v (rfl | h)
    · exact A.refl u
    · exact h.1
  have hb0_not_digon : ∀ {u v : V}, b0Rel A.rel u v → ¬ digonRel A.rel u v := by
    rintro u v (rfl | h) hd
    · exact hd.1 rfl
    · exact h.2 hd.2.2
  have hB0_to_H2' : RelSub (b0ReflRel A) (endoH2 A H₂) := fun u v hb0 =>
    Or.inr ⟨⟨u, fun x hx => hB0 x u hx, hb0_to_A hb0⟩, hb0_not_digon hb0⟩
  refine ⟨fun u v huv => Or.inl huv, hB0_to_H2', ?_⟩
  intro u v h1 h2
  by_contra hne
  rcases h2 with hEq | ⟨⟨y, hR2vy, hAyu⟩, hndig⟩
  · exact hne hEq.symm
  have hcomp1 : ∃ x : V, leftRes A.rel H₁.rel u x ∧ b0Rel A.rel x v := by
    rcases h1 with hAuv | hc
    · have hnAvu : ¬ A.rel v u := fun hAvu => hndig ⟨Ne.symm hne, hAvu, hAuv⟩
      exact ⟨u, fun x hx => hA x u hx, Or.inr ⟨hAuv, hnAvu⟩⟩
    · exact hc
  obtain ⟨x, hR1ux, hB0xv⟩ := hcomp1
  have hH1yx : H₁.rel y x := hR1ux y hAyu
  have hH2xy : H₂.rel x y := hR2vy x hB0xv
  have hyx : y = x := hComp y x hH1yx hH2xy
  subst hyx
  have hH1xv : H₁.rel y v := hA y v (hb0_to_A hB0xv)
  have hH2vy : H₂.rel v y := hR2vy v (Or.inl rfl)
  have hyv : y = v := hComp y v hH1xv hH2vy
  subst hyv
  have hH1uv : H₁.rel u y := hR1ux u (A.refl u)
  have hAuv : A.rel u y := by
    by_contra hnAuv
    exact hne (hComp u y hH1uv (hB0 y u (Or.inr ⟨hAyu, hnAuv⟩)))
  exact hndig ⟨Ne.symm hne, hAyu, hAuv⟩

end Section1AsymDomAndModular



/-! ## Section 2: Tournament Bilateral Closures (`δ^+ ≤ 4`, `|V| ≤ 10`, Locally Out-Sink /
Locally Transitive), `F_good / F_bad` Girth-`≥ 5`, & Regular-Tournament Product-Block AM-GM -/

section Section2TournamentClosures

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

/-- Strict in-neighborhood `{j | j ≠ i ∧ R j i}` of `i` under relation `R`. -/
noncomputable def strictIn {V : Type*} [Fintype V] (R : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => j ≠ i ∧ R.rel j i

/-- A `k`-regular tournament: a reflexive tournament in which every vertex has strict out-degree
exactly `k`. -/
def IsRegularTournament {V : Type*} [Fintype V] (T : ReflRel V) (k : ℕ) : Prop :=
  IsTournament T ∧ ∀ v : V, (strictOut T v).card = k


/-- Internal arc count inside a subset `X` of a tournament `T`:
`2 * ∑ x ∈ X, |N^+(x) ∩ X| = |X| * (|X| - 1)`. -/
private lemma two_mul_sum_out_in_subset {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (X : Finset V) :
    2 * (∑ x ∈ X, (strictOut T x ∩ X).card) = X.card * (X.card - 1) := by
  classical
  let A : Finset (V × V) := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ T.rel p.1 p.2)
  let B : Finset (V × V) := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ T.rel p.2 p.1)
  have hsum : ∑ x ∈ X, (strictOut T x ∩ X).card = A.card := by
    rw [Finset.card_eq_sum_ones]
    dsimp only [A]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.card_eq_sum_ones]
    have heq :
        ∑ y ∈ X, (if x ≠ y ∧ T.rel x y then (1 : ℕ) else 0) =
          ∑ y ∈ X.filter (fun y => x ≠ y ∧ T.rel x y), 1 := by
      rw [Finset.sum_filter]
    rw [heq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hyx, hxy⟩, hyX⟩
      exact ⟨hyX, hyx.symm, hxy⟩
    · rintro ⟨hyX, hxy, hTxy⟩
      exact ⟨⟨hxy.symm, hTxy⟩, hyX⟩
  have hB_eq : B = A.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, huv, hvu⟩
      exact ⟨v, u, ⟨⟨hv, hu⟩, huv.symm, hvu⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hTab⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hab.symm, hTab⟩
  have hB_card : B.card = A.card := by
    rw [hB_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hA := (Finset.mem_filter.mp hpA).2
    have hB := (Finset.mem_filter.mp hpB).2
    exact ((hT p.1 p.2 hA.1).mp hA.2) hB.2
  have hunion : A ∪ B = (X ×ˢ X).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨huv, hne, _⟩ | ⟨huv, hne, _⟩) <;> exact ⟨huv, hne⟩
    · rintro ⟨huv, hne⟩
      by_cases hTu : T.rel u v
      · exact Or.inl ⟨huv, hne, hTu⟩
      · exact Or.inr ⟨huv, hne, (hT v u hne.symm).mpr hTu⟩
  have hoff : ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).card = X.card * (X.card - 1) := by
    have hdiag : ((X ×ˢ X).filter (fun p => p.1 = p.2)).card = X.card := by
      have heq : (X ×ˢ X).filter (fun p => p.1 = p.2) = X.image (fun x => (x, x)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have htot := card_filter_add_card_filter_not
      (s := X ×ˢ X) (p := fun p : V × V => p.1 = p.2)
    rw [Finset.card_product, hdiag] at htot
    have hsub : X.card * (X.card - 1) + X.card = X.card * X.card := by
      cases hc : X.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    have hfilt : (X ×ˢ X).filter (fun p : V × V => ¬ p.1 = p.2) =
        (X ×ˢ X).filter (fun p : V × V => p.1 ≠ p.2) := rfl
    rw [hfilt] at htot
    omega
  rw [hsum]
  have hcu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, hoff, hB_card] at hcu
  omega

/-- Forward neighborhood of a subset `X ⊆ N^+(u)` inside `N^-(u)`:
`Y(u, X) = {y ∈ N^-(u) | ∃ x ∈ X, x → y}`. -/
noncomputable def fwdInNbhd {V : Type*} [Fintype V]
    (T : ReflRel V) (u : V) (X : Finset V) : Finset V :=
  open Classical in (strictIn T u).filter (fun y => ∃ x ∈ X, T.rel x y)

private lemma strictOut_subset_partition {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (v₀ : V) {X : Finset V}
    (hX : X ⊆ strictOut T v₀) {x : V} (hx : x ∈ X) :
    strictOut T x ⊆
      (strictOut T x ∩ X) ∪ (strictOut T x ∩ (strictOut T v₀ \ X)) ∪
        (strictOut T x ∩ fwdInNbhd T v₀ X) := by
  classical
  intro w hw
  have hwx : w ≠ x ∧ T.rel x w := by
    simpa only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] using hw
  have hxv₀ : x ≠ v₀ ∧ T.rel v₀ x := by
    simpa only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] using hX hx
  have hw_ne_v₀ : w ≠ v₀ := by
    intro hEq
    rw [hEq] at hwx
    exact ((hT v₀ x hxv₀.1.symm).mp hxv₀.2) hwx.2
  by_cases hwX : w ∈ X
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwX⟩))
  · by_cases hwOut : w ∈ strictOut T v₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwOut, hwX⟩⟩))
    · have hwIn : w ∈ strictIn T v₀ := by
        have hnv₀w : ¬ T.rel v₀ w := fun h =>
          hwOut (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ne_v₀, h⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, hw_ne_v₀, (hT w v₀ hw_ne_v₀).mpr hnv₀w⟩
      have hwY : w ∈ fwdInNbhd T v₀ X :=
        Finset.mem_filter.mpr ⟨hwIn, ⟨x, hx, hwx.2⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwY⟩)

private lemma strictOut_card_eq_three_parts {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (v₀ : V) {X : Finset V}
    (hX : X ⊆ strictOut T v₀) {x : V} (hx : x ∈ X) :
    (strictOut T x).card =
      (strictOut T x ∩ X).card +
      (strictOut T x ∩ (strictOut T v₀ \ X)).card +
      (strictOut T x ∩ fwdInNbhd T v₀ X).card := by
  classical
  have hsub := strictOut_subset_partition hT v₀ hX hx
  have hsup :
      (strictOut T x ∩ X) ∪ (strictOut T x ∩ (strictOut T v₀ \ X)) ∪
        (strictOut T x ∩ fwdInNbhd T v₀ X) ⊆ strictOut T x := by
    refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left) Finset.inter_subset_left
  have heq : strictOut T x =
      (strictOut T x ∩ X) ∪ (strictOut T x ∩ (strictOut T v₀ \ X)) ∪
        (strictOut T x ∩ fwdInNbhd T v₀ X) := Finset.Subset.antisymm hsub hsup
  have hd1 : Disjoint (strictOut T x ∩ X) (strictOut T x ∩ (strictOut T v₀ \ X)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (Finset.mem_inter.mp hw1).2
  have hd2 : Disjoint ((strictOut T x ∩ X) ∪ (strictOut T x ∩ (strictOut T v₀ \ X)))
      (strictOut T x ∩ fwdInNbhd T v₀ X) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwIn : w ∈ strictIn T v₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).1
    have hwOut : w ∈ strictOut T v₀ := by
      rcases Finset.mem_union.mp hw1 with h | h
      · exact hX (Finset.mem_inter.mp h).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
    have h1 := (Finset.mem_filter.mp hwOut).2
    have h2 := (Finset.mem_filter.mp hwIn).2
    exact ((hT v₀ w h1.1.symm).mp h1.2) h2.2
  conv_lhs => rw [heq]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- **Lemma 1.1 (`minOutDeg_arcCount_lowerBound`):**
At any minimum-outdegree vertex `v₀` of a finite tournament `T`, every nonempty subset
`X ⊆ N^+(v₀)` satisfies `|X| + 1 ≤ 2 * |N^+(X) ∩ N^-(v₀)|` (i.e. `r ≥ ⌈(m + 1) / 2⌉`). -/
theorem minOutDeg_arcCount_lowerBound {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T v₀).card ≤ (strictOut T v).card)
    {X : Finset V} (hX : X ⊆ strictOut T v₀) (hXne : X.Nonempty) :
    X.card + 1 ≤ 2 * (fwdInNbhd T v₀ X).card := by
  classical
  set δ := (strictOut T v₀).card
  set m := X.card
  set r := (fwdInNbhd T v₀ X).card
  have hm_pos : 0 < m := Finset.card_pos.mpr hXne
  have hm_le : m ≤ δ := Finset.card_le_card hX
  have hsum_ge : m * δ ≤ ∑ x ∈ X, (strictOut T x).card := by
    calc
      m * δ = ∑ _x ∈ X, δ := by simp [m]
      _ ≤ ∑ x ∈ X, (strictOut T x).card := Finset.sum_le_sum (fun x _ => hmin x)
  have hsum_split :
      ∑ x ∈ X, (strictOut T x).card =
        (∑ x ∈ X, (strictOut T x ∩ X).card) +
        (∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card) +
        (∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => strictOut_card_eq_three_parts hT v₀ hX hx)
  have hrest_le :
      ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card ≤ m * (δ - m) := by
    calc
      ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card
          ≤ ∑ _x ∈ X, (strictOut T v₀ \ X).card :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * (δ - m) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
  have hY_le : ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card ≤ m * r := by
    calc
      ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card
          ≤ ∑ _x ∈ X, r :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * r := by simp [m]
  have hint : 2 * ∑ x ∈ X, (strictOut T x ∩ X).card = m * (m - 1) :=
    two_mul_sum_out_in_subset hT X
  have h2 : 2 * (m * δ) ≤ m * (m - 1) + 2 * (m * (δ - m)) + 2 * (m * r) := by
    omega
  have hmd : m * δ = m * m + m * (δ - m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have hcancel : m * (m + 1) ≤ m * (2 * r) := by
    have hm1 : 2 * (m * m) = m * (m - 1) + m * (m + 1) := by
      cases m with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcancel hm_pos

/-- Exact equality characterization of Lemma 1.1: when `2 * |Y| = |X| + 1`, every `x ∈ X` attains
minimum out-degree `δ`, beats all of `N^+(v₀) \ X`, beats all of `Y`, and has internal out-degree
`(m - 1) / 2` in `X`. -/
private lemma minOutDeg_arcCount_eq_characterization {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T v₀).card ≤ (strictOut T v).card)
    {X : Finset V} (hX : X ⊆ strictOut T v₀) (hXne : X.Nonempty)
    (heq : 2 * (fwdInNbhd T v₀ X).card = X.card + 1) :
    (∀ x ∈ X, (strictOut T x).card = (strictOut T v₀).card) ∧
    (∀ x ∈ X, ∀ d ∈ strictOut T v₀ \ X, T.rel x d) ∧
    (∀ x ∈ X, ∀ y ∈ fwdInNbhd T v₀ X, T.rel x y) ∧
    (∀ x ∈ X, (strictOut T x ∩ X).card + (strictOut T v₀).card =
      (strictOut T v₀).card + (X.card - (fwdInNbhd T v₀ X).card)) := by
  classical
  set δ := (strictOut T v₀).card
  set m := X.card
  set r := (fwdInNbhd T v₀ X).card
  have hm_le : m ≤ δ := Finset.card_le_card hX
  have hm_pos : 0 < m := Finset.card_pos.mpr hXne
  have hsum_ge : m * δ ≤ ∑ x ∈ X, (strictOut T x).card := by
    calc
      m * δ = ∑ _x ∈ X, δ := by simp [m]
      _ ≤ ∑ x ∈ X, (strictOut T x).card := Finset.sum_le_sum (fun x _ => hmin x)
  have hsum_split :
      ∑ x ∈ X, (strictOut T x).card =
        (∑ x ∈ X, (strictOut T x ∩ X).card) +
        (∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card) +
        (∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => strictOut_card_eq_three_parts hT v₀ hX hx)
  have hrest_le :
      ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card ≤ m * (δ - m) := by
    calc
      ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card
          ≤ ∑ _x ∈ X, (strictOut T v₀ \ X).card :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * (δ - m) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
  have hY_le : ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card ≤ m * r := by
    calc
      ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card
          ≤ ∑ _x ∈ X, r :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * r := by simp [m]
  have hint : 2 * ∑ x ∈ X, (strictOut T x ∩ X).card = m * (m - 1) :=
    two_mul_sum_out_in_subset hT X
  have hmd : m * δ = m * m + m * (δ - m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have hmr : m * (m - 1) + 2 * (m * r) = 2 * (m * m) := by
    have : 2 * (m * r) = m * (2 * r) := by ring
    rw [this, heq]
    cases m with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hdeg_sum_eq : ∑ x ∈ X, (strictOut T x).card = ∑ _x ∈ X, δ := by
    rw [Finset.sum_const, smul_eq_mul]
    change ∑ x ∈ X, (strictOut T x).card = m * δ
    omega
  have hrest_eq :
      ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card =
        ∑ _x ∈ X, (strictOut T v₀ \ X).card := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
    change ∑ x ∈ X, (strictOut T x ∩ (strictOut T v₀ \ X)).card = m * (δ - m)
    omega
  have hY_eq :
      ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card =
        ∑ _x ∈ X, (fwdInNbhd T v₀ X).card := by
    rw [Finset.sum_const, smul_eq_mul]
    change ∑ x ∈ X, (strictOut T x ∩ fwdInNbhd T v₀ X).card = m * r
    omega
  have hdeg_all : ∀ x ∈ X, (strictOut T x).card = δ := by
    intro x hx
    exact ((Finset.sum_eq_sum_iff_of_le (fun y _ => hmin y)).mp hdeg_sum_eq.symm x hx).symm
  have hrest_card_all : ∀ x ∈ X,
      (strictOut T x ∩ (strictOut T v₀ \ X)).card = (strictOut T v₀ \ X).card := by
    intro x hx
    exact (Finset.sum_eq_sum_iff_of_le
      (fun y _ => Finset.card_le_card Finset.inter_subset_right)).mp hrest_eq x hx
  have hY_card_all : ∀ x ∈ X,
      (strictOut T x ∩ fwdInNbhd T v₀ X).card = (fwdInNbhd T v₀ X).card := by
    intro x hx
    exact (Finset.sum_eq_sum_iff_of_le
      (fun y _ => Finset.card_le_card Finset.inter_subset_right)).mp hY_eq x hx
  refine ⟨hdeg_all, ?_, ?_, ?_⟩
  · intro x hx d hd
    have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (hrest_card_all x hx).ge
    have hd' : d ∈ strictOut T x ∩ (strictOut T v₀ \ X) := hsub.symm ▸ hd
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hd').1).2.2
  · intro x hx y hy
    have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (hY_card_all x hx).ge
    have hy' : y ∈ strictOut T x ∩ fwdInNbhd T v₀ X := hsub.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  · intro x hx
    have hpart := strictOut_card_eq_three_parts hT v₀ hX hx
    rw [hdeg_all x hx, hrest_card_all x hx, hY_card_all x hx,
      Finset.card_sdiff_of_subset hX] at hpart
    omega

/-- Hall-condition predicate at vertex `u`: every subset `X ⊆ N^+(u)` satisfies
`|X| ≤ |N^+(X) ∩ N^-(u)|`. -/
private def HallAt {V : Type*} [Fintype V] (T : ReflRel V) (u : V) : Prop :=
  ∀ X : Finset V, X ⊆ strictOut T u → X.card ≤ (fwdInNbhd T u X).card

/-- No 3-subset `X' ⊆ N^+(a)` can violate Hall at a minimum-outdegree vertex `a` whenever
`N^+(a)` has a source vertex `b`. -/
private lemma no_size3_hall_fail_of_source {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {a b : V}
    (hmin : ∀ v : V, (strictOut T a).card ≤ (strictOut T v).card)
    (hb : b ∈ strictOut T a)
    (hsrc : ∀ w ∈ strictOut T a, w ≠ b → T.rel b w)
    {X' : Finset V} (hX' : X' ⊆ strictOut T a) (hcard3 : X'.card = 3) :
    3 ≤ (fwdInNbhd T a X').card := by
  classical
  by_contra hlt
  push Not at hlt
  have hX'ne : X'.Nonempty := Finset.card_pos.mp (by omega)
  have hlb := minOutDeg_arcCount_lowerBound hT hmin hX' hX'ne
  have heq2 : 2 * (fwdInNbhd T a X').card = X'.card + 1 := by omega
  obtain ⟨_, hbeats_rest, _, hint_deg⟩ :=
    minOutDeg_arcCount_eq_characterization hT hmin hX' hX'ne heq2
  by_cases hbX' : b ∈ X'
  · have hdegb := hint_deg b hbX'
    have hsub_b : X'.erase b ⊆ strictOut T b ∩ X' := by
      intro w hw
      obtain ⟨hwb, hwX'⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwb, hsrc w (hX' hwX') hwb⟩, hwX'⟩
    have hge2 : 2 ≤ (strictOut T b ∩ X').card := by
      have hc := Finset.card_le_card hsub_b
      rw [Finset.card_erase_of_mem hbX', hcard3] at hc
      exact hc
    omega
  · have hb_rest : b ∈ strictOut T a \ X' := Finset.mem_sdiff.mpr ⟨hb, hbX'⟩
    obtain ⟨x, hx⟩ := hX'ne
    have hxb_ne : x ≠ b := fun h => hbX' (h ▸ hx)
    have hxb : T.rel x b := hbeats_rest x hx b hb_rest
    have hbx : T.rel b x := hsrc x (hX' hx) hxb_ne
    exact ((hT b x hxb_ne.symm).mp hbx) hxb

/-- Mode-1 switch: if `d^+(v₀) = δ ∈ {3, 4}` and some `X ⊆ N^+(v₀)` has `|X| = 3`, `|Y| = 2`,
then any `a ∈ X` satisfies `HallAt T a`. -/
private lemma hallAt_of_mode1 {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T v₀).card ≤ (strictOut T v).card)
    (hd_le : (strictOut T v₀).card ≤ 4)
    {X : Finset V} (hX : X ⊆ strictOut T v₀)
    (hX3 : X.card = 3) (hY2 : (fwdInNbhd T v₀ X).card = 2) :
    ∃ a : V, HallAt T a := by
  classical
  set δ := (strictOut T v₀).card
  set Y := fwdInNbhd T v₀ X
  set Z := strictIn T v₀ \ Y
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hδ_ge : 3 ≤ δ := by
    have := Finset.card_le_card hX
    omega
  have heq : 2 * Y.card = X.card + 1 := by omega
  obtain ⟨hdegX, hX_rest, hX_Y, hintX⟩ :=
    minOutDeg_arcCount_eq_characterization hT hmin hX hXne heq
  -- Pick any `a ∈ X`; since `d_X^+(a) = 1`, `a` has a unique out-neighbor `b ∈ X` and third
  -- vertex `c ∈ X` with `b → c → a`.
  obtain ⟨a, haX⟩ := hXne
  have ha_deg : (strictOut T a).card = δ := hdegX a haX
  have hmin_a : ∀ v : V, (strictOut T a).card ≤ (strictOut T v).card := by
    intro v; rw [ha_deg]; exact hmin v
  have ha_int : (strictOut T a ∩ X).card = 1 := by
    have h := hintX a haX; rw [hX3, hY2] at h; omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha_int
  have hb_mem : b ∈ strictOut T a ∩ X := hb_eq.symm ▸ Finset.mem_singleton_self b
  have hbX : b ∈ X := (Finset.mem_inter.mp hb_mem).2
  have hab : b ≠ a ∧ T.rel a b := (Finset.mem_filter.mp (Finset.mem_inter.mp hb_mem).1).2
  have hb_int : (strictOut T b ∩ X).card = 1 := by
    have h := hintX b hbX; rw [hX3, hY2] at h; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hb_int
  have hc_mem : c ∈ strictOut T b ∩ X := hc_eq.symm ▸ Finset.mem_singleton_self c
  have hcX : c ∈ X := (Finset.mem_inter.mp hc_mem).2
  have hbc : c ≠ b ∧ T.rel b c := (Finset.mem_filter.mp (Finset.mem_inter.mp hc_mem).1).2
  have hca_ne : c ≠ a := by
    intro hEq; rw [hEq] at hbc
    exact ((hT a b hab.1.symm).mp hab.2) hbc.2
  have hca : T.rel c a := by
    by_contra hnca
    have hac : T.rel a c := (hT a c hca_ne.symm).mpr hnca
    have hc_in : c ∈ strictOut T a ∩ X :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hca_ne, hac⟩, hcX⟩
    rw [hb_eq, Finset.mem_singleton] at hc_in
    exact hbc.1 hc_in
  -- Identify `N^+(a) = {b} ∪ (N^+(v₀) \ X) ∪ Y`.
  have ha_out_eq : strictOut T a = {b} ∪ (strictOut T v₀ \ X) ∪ Y := by
    ext w
    constructor
    · intro hw
      have hsub := strictOut_subset_partition hT v₀ hX haX hw
      rcases Finset.mem_union.mp hsub with h1 | hY
      · rcases Finset.mem_union.mp h1 with hInX | hRest
        · rw [hb_eq] at hInX
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hInX)
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_inter.mp hRest).2)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp hY).2
    · intro hw
      rcases Finset.mem_union.mp hw with h1 | hwY
      · rcases Finset.mem_union.mp h1 with hwb | hwR
        · rw [Finset.mem_singleton.mp hwb]
          exact (Finset.mem_inter.mp hb_mem).1
        · have hwa : w ≠ a := fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ haX)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa, hX_rest a haX w hwR⟩
      · have hwa : w ≠ a := by
          intro hEq; subst hEq
          have hwIn := (Finset.mem_filter.mp hwY).1
          have hwOut := hX haX
          exact ((hT v₀ w (Finset.mem_filter.mp hwOut).2.1.symm).mp
            (Finset.mem_filter.mp hwOut).2.2) (Finset.mem_filter.mp hwIn).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa, hX_Y a haX w hwY⟩
  -- `b` is a source of `N^+(a)`!
  have hb_src : ∀ w ∈ strictOut T a, w ≠ b → T.rel b w := by
    intro w hw hwb
    rw [ha_out_eq] at hw
    rcases Finset.mem_union.mp hw with h1 | hwY
    · rcases Finset.mem_union.mp h1 with hEq | hwR
      · exact False.elim (hwb (Finset.mem_singleton.mp hEq))
      · exact hX_rest b hbX w hwR
    · exact hX_Y b hbX w hwY
  -- Inside `Y` (`|Y| = 2`), pick the sink `y₂` beaten by the other vertex `y₁ ∈ Y`.
  obtain ⟨y₁, y₂, hy₁₂, hY_eq⟩ := Finset.card_eq_two.mp hY2
  have hsinkY : ∃ y ∈ Y, ∃ y' ∈ Y, y' ≠ y ∧ T.rel y' y := by
    have hy₁Y : y₁ ∈ Y := hY_eq.symm ▸ Finset.mem_insert_self y₁ {y₂}
    have hy₂Y : y₂ ∈ Y :=
      hY_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    by_cases h12 : T.rel y₁ y₂
    · exact ⟨y₂, hy₂Y, y₁, hy₁Y, hy₁₂, h12⟩
    · exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂.symm, (hT y₂ y₁ hy₁₂.symm).mpr h12⟩
  obtain ⟨y₂, hy₂Y, y₁, hy₁Y, hy₁₂, hy₁y₂⟩ := hsinkY
  -- Every out-neighbor of `y₂` lies in `{v₀} ∪ (N^+(v₀) \ X) ∪ (N^+(y₂) ∩ Z)`.
  have hy₂_out_sub :
      strictOut T y₂ ⊆ {v₀} ∪ (strictOut T v₀ \ X) ∪ (strictOut T y₂ ∩ Z) := by
    intro w hw
    have hwy₂ := (Finset.mem_filter.mp hw).2
    by_cases hwv₀ : w = v₀
    · subst hwv₀
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · by_cases hwOut : w ∈ strictOut T v₀
      · have hwNotX : w ∉ X := fun hwX =>
          ((hT w y₂ hwy₂.1).mp (hX_Y w hwX y₂ hy₂Y)) hwy₂.2
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwOut, hwNotX⟩))
      · have hwIn : w ∈ strictIn T v₀ := by
          have hnv₀w : ¬ T.rel v₀ w := fun h =>
            hwOut (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, h⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, (hT w v₀ hwv₀).mpr hnv₀w⟩
        have hwNotY : w ∉ Y := by
          intro hwY
          have hw_or : w = y₁ ∨ w = y₂ := by
            have hsub2 : ({y₁, y₂} : Finset V) ⊆ Y := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hy₁Y
              · rw [Finset.mem_singleton.mp hu']; exact hy₂Y
            have hcard2 : ({y₁, y₂} : Finset V).card = 2 := Finset.card_pair hy₁₂
            have hEqY : ({y₁, y₂} : Finset V) = Y :=
              Finset.eq_of_subset_of_card_le hsub2 (by omega)
            rw [← hEqY] at hwY
            simpa using hwY
          rcases hw_or with hEq | hEq
          · rw [hEq] at hwy₂
            exact ((hT y₁ y₂ hy₁₂).mp hy₁y₂) hwy₂.2
          · exact hwy₂.1 hEq
        exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwIn, hwNotY⟩⟩)
  have hy₂Z_ge2 : 2 ≤ (strictOut T y₂ ∩ Z).card := by
    have hcard_le := Finset.card_le_card hy₂_out_sub
    have hu1 := Finset.card_union_le ({v₀} ∪ (strictOut T v₀ \ X)) (strictOut T y₂ ∩ Z)
    have hu2 := Finset.card_union_le ({v₀} : Finset V) (strictOut T v₀ \ X)
    have hrest : (strictOut T v₀ \ X).card = δ - 3 := by
      rw [Finset.card_sdiff_of_subset hX, hX3]
    have hmin_y₂ : δ ≤ (strictOut T y₂).card := hmin y₂
    simp only [Finset.card_singleton] at hu2
    omega
  -- Verify `HallAt T a`!
  refine ⟨a, fun X' hX' => ?_⟩
  by_cases hX'ne : X'.Nonempty
  · have hle_δ : X'.card ≤ δ := by rw [← ha_deg]; exact Finset.card_le_card hX'
    have hlb := minOutDeg_arcCount_lowerBound hT hmin_a hX' hX'ne
    by_cases hlt3 : X'.card ≤ 2
    · omega
    · by_cases hEq3 : X'.card = 3 ∧ δ = 4
      · rw [hEq3.1]
        have hb_out_a : b ∈ strictOut T a := (Finset.mem_inter.mp hb_mem).1
        exact no_size3_hall_fail_of_source hT hmin_a hb_out_a hb_src hX' hEq3.1
      · -- Here `X'.card = δ`, so `X' = strictOut T a`!
        have hX'_eq : X' = strictOut T a :=
          Finset.eq_of_subset_of_card_le hX' (by omega)
        rw [hX'_eq, ha_deg]
        -- Show `{c, v₀} ∪ (N^+(y₂) ∩ Z) ⊆ fwdInNbhd T a (strictOut T a)` and has card ≥ 4 ≥ δ.
        have hc_in : c ∈ fwdInNbhd T a (strictOut T a) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hca_ne, hca⟩,
            ⟨b, (Finset.mem_inter.mp hb_mem).1, hbc.2⟩⟩
        have hav₀ : a ≠ v₀ ∧ T.rel v₀ a := (Finset.mem_filter.mp (hX haX)).2
        have hy₂_out_a : y₂ ∈ strictOut T a := by
          rw [ha_out_eq]; exact Finset.mem_union_right _ hy₂Y
        have hv₀_in : v₀ ∈ fwdInNbhd T a (strictOut T a) := by
          have hy₂v₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂Y).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hav₀.1.symm, hav₀.2⟩,
              ⟨y₂, hy₂_out_a, hy₂v₀.2⟩⟩
        have hZ_sub : strictOut T y₂ ∩ Z ⊆ fwdInNbhd T a (strictOut T a) := by
          intro z hz
          have hz_out := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
          have hzZ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2
          have hz_ne_a : z ≠ a := by
            intro hEq; subst hEq
            exact ((hT v₀ z hav₀.1.symm).mp hav₀.2) (Finset.mem_filter.mp hzZ.1).2.2
          have hnaz : ¬ T.rel a z := fun haz =>
            hzZ.2 (Finset.mem_filter.mpr ⟨hzZ.1, ⟨a, haX, haz⟩⟩)
          have hza : T.rel z a := (hT z a hz_ne_a).mpr hnaz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ne_a, hza⟩, ⟨y₂, hy₂_out_a, hz_out.2⟩⟩
        have hcv₀ : c ≠ v₀ := (Finset.mem_filter.mp (hX hcX)).2.1
        have hdisj : Disjoint ({c, v₀} : Finset V) (strictOut T y₂ ∩ Z) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have huIn := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).1
          have huIn' := (Finset.mem_filter.mp huIn).2
          rcases Finset.mem_insert.mp hu1 with rfl | hu1'
          · have hcOut := (Finset.mem_filter.mp (hX hcX)).2
            exact ((hT v₀ u hcOut.1.symm).mp hcOut.2) huIn'.2
          · rw [Finset.mem_singleton.mp hu1'] at huIn'
            exact huIn'.1 rfl
        have hsub_all : ({c, v₀} : Finset V) ∪ (strictOut T y₂ ∩ Z) ⊆
            fwdInNbhd T a (strictOut T a) := by
          refine Finset.union_subset ?_ hZ_sub
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hc_in
          · rw [Finset.mem_singleton.mp hu']; exact hv₀_in
        have hcard_all := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hcv₀] at hcard_all
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX'ne]
    simp

/-- Mode-2 switch: if `d^+(v₀) = 4`, `X = N^+(v₀)`, and `|Y| = 3`, then there exist `x₁, x₂ ∈ X`
with `d_X^+(x₁) = d_X^+(x₂) = 1` and `x₁ → x₂`, and `HallAt T x₁` holds. -/
private lemma hallAt_of_mode2 {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T v₀).card ≤ (strictOut T v).card)
    (hd4 : (strictOut T v₀).card = 4)
    (hY3 : (fwdInNbhd T v₀ (strictOut T v₀)).card = 3) :
    ∃ u : V, HallAt T u := by
  classical
  set X := strictOut T v₀
  set Y := fwdInNbhd T v₀ X
  set Z := strictIn T v₀ \ Y
  have hXsub : X ⊆ strictOut T v₀ := Finset.Subset.refl _
  -- Step 1: Every `x ∈ X` has `d^+(x) = d_X^+(x) + |N^+(x) ∩ Y|` and hence `d_X^+(x) ≥ 1`.
  have hpartX : ∀ x ∈ X, (strictOut T x).card =
      (strictOut T x ∩ X).card + (strictOut T x ∩ Y).card := by
    intro x hx
    have h := strictOut_card_eq_three_parts hT v₀ hXsub hx
    rw [show strictOut T v₀ \ X = ∅ from Finset.sdiff_self X] at h
    simp only [Finset.inter_empty, Finset.card_empty, add_zero] at h
    exact h
  have hdX_ge1 : ∀ x ∈ X, 1 ≤ (strictOut T x ∩ X).card := by
    intro x hx
    have hp := hpartX x hx
    have h4 : 4 ≤ (strictOut T x).card := by rw [← hd4]; exact hmin x
    have hle3 : (strictOut T x ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  -- Step 2: `∑ x ∈ X, d_X^+(x) = 6`, so `e(X, Y) ≥ 10` and `e(Y, X) ≤ 2`.
  have hsum_dX : ∑ x ∈ X, (strictOut T x ∩ X).card = 6 := by
    have h2 := two_mul_sum_out_in_subset hT X
    rw [hd4] at h2
    omega
  have heXY_ge10 : 10 ≤ ∑ x ∈ X, (strictOut T x ∩ Y).card := by
    have hsum_ge16 : 16 ≤ ∑ x ∈ X, (strictOut T x).card := by
      calc
        16 = ∑ _x ∈ X, 4 := by simp [hd4]
        _ ≤ ∑ x ∈ X, (strictOut T x).card :=
          Finset.sum_le_sum (fun x _ => by rw [← hd4]; exact hmin x)
    have hsum_eq : ∑ x ∈ X, (strictOut T x).card =
        (∑ x ∈ X, (strictOut T x ∩ X).card) + ∑ x ∈ X, (strictOut T x ∩ Y).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x hx => hpartX x hx)
    omega
  -- Double counting `e(X, Y) + e(Y, X) = 12`.
  have hXY_tot :
      (∑ x ∈ X, (strictOut T x ∩ Y).card) + (∑ y ∈ Y, (strictOut T y ∩ X).card) = 12 := by
    have hdisjXY : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro u huX huY
      have h1 := (Finset.mem_filter.mp huX).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp huY).1).2
      exact ((hT v₀ u h1.1.symm).mp h1.2) h2.2
    have h1 : ∑ x ∈ X, (strictOut T x ∩ Y).card =
        ((X ×ˢ Y).filter (fun p => T.rel p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hxy⟩, hyY⟩; exact ⟨hyY, hxy⟩
      · rintro ⟨hyY, hxy⟩
        have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisjXY hx (h ▸ hyY)
        exact ⟨⟨hyx, hxy⟩, hyY⟩
    have h2 : ∑ y ∈ Y, (strictOut T y ∩ X).card =
        ((X ×ˢ Y).filter (fun p => ¬ T.rel p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hxy, hyx⟩, hxX⟩
        exact ⟨hxX, (hT y x hxy.symm).mp hyx⟩
      · rintro ⟨hxX, hnxy⟩
        have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisjXY hxX (h ▸ hy)
        exact ⟨⟨hxy, (hT y x hxy.symm).mpr hnxy⟩, hxX⟩
    rw [h1, h2, card_filter_add_card_filter_not, Finset.card_product, hd4, hY3]
  -- Step 3: Summing `d^+(y)` over `Y` gives `e(Y, Z) ≥ 4`, hence `|N^+(Y) ∩ Z| ≥ 2`.
  have hY_part : ∀ y ∈ Y, (strictOut T y).card ≤
      (strictOut T y ∩ Y).card + 1 + (strictOut T y ∩ X).card +
        (strictOut T y ∩ Z).card := by
    intro y hy
    have hsub : strictOut T y ⊆
        (strictOut T y ∩ Y) ∪ {v₀} ∪ (strictOut T y ∩ X) ∪ (strictOut T y ∩ Z) := by
      intro w hw
      have hwy := (Finset.mem_filter.mp hw).2
      by_cases hwv₀ : w = v₀
      · subst hwv₀
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · by_cases hwX : w ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwX⟩))
        · have hwIn : w ∈ strictIn T v₀ := by
            have hnv₀w : ¬ T.rel v₀ w := fun h =>
              hwX (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, h⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, (hT w v₀ hwv₀).mpr hnv₀w⟩
          by_cases hwY : w ∈ Y
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwY⟩)))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwIn, hwY⟩⟩)
    calc
      (strictOut T y).card
          ≤ ((strictOut T y ∩ Y) ∪ {v₀} ∪ (strictOut T y ∩ X) ∪
              (strictOut T y ∩ Z)).card := Finset.card_le_card hsub
      _ ≤ ((strictOut T y ∩ Y) ∪ {v₀} ∪ (strictOut T y ∩ X)).card +
            (strictOut T y ∩ Z).card := Finset.card_union_le _ _
      _ ≤ ((strictOut T y ∩ Y) ∪ {v₀}).card + (strictOut T y ∩ X).card +
            (strictOut T y ∩ Z).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (strictOut T y ∩ Y).card + 1 + (strictOut T y ∩ X).card +
            (strictOut T y ∩ Z).card := by
        have h1 := Finset.card_union_le (strictOut T y ∩ Y) {v₀}
        simp only [Finset.card_singleton] at h1
        omega
  have hsum_YZ_ge4 : 4 ≤ ∑ y ∈ Y, (strictOut T y ∩ Z).card := by
    have hsumY_ge12 : 12 ≤ ∑ y ∈ Y, (strictOut T y).card := by
      calc
        12 = ∑ _y ∈ Y, 4 := by simp [hY3]
        _ ≤ ∑ y ∈ Y, (strictOut T y).card :=
          Finset.sum_le_sum (fun y _ => by rw [← hd4]; exact hmin y)
    have hsum_dY : ∑ y ∈ Y, (strictOut T y ∩ Y).card = 3 := by
      have h2 := two_mul_sum_out_in_subset hT Y
      rw [hY3] at h2
      omega
    have hle := Finset.sum_le_sum hY_part
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hY3] at hle
    omega
  set YZ := Z.filter (fun z => ∃ y ∈ Y, T.rel y z)
  have hYZ_ge2 : 2 ≤ YZ.card := by
    have hle_YZ : ∑ y ∈ Y, (strictOut T y ∩ Z).card ≤ 3 * YZ.card := by
      calc
        ∑ y ∈ Y, (strictOut T y ∩ Z).card
            ≤ ∑ _y ∈ Y, YZ.card := by
          refine Finset.sum_le_sum (fun y hy => Finset.card_le_card (fun z hz => ?_))
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_inter.mp hz).2,
              ⟨y, hy, (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2.2⟩⟩
        _ = 3 * YZ.card := by simp [hY3]
    omega
  -- Step 4: Since `|X| = 4`, `d_X^+(x) ≥ 1`, and `∑ d_X^+ = 6`, at least 2 vertices in `X`
  -- have `d_X^+(x) = 1`.
  set X1 := X.filter (fun x => (strictOut T x ∩ X).card = 1)
  have hX1_ge2 : 2 ≤ X1.card := by
    by_contra hlt2
    push Not at hlt2
    have hsum_ge7 : 7 ≤ ∑ x ∈ X, (strictOut T x ∩ X).card := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not X
        (fun x => (strictOut T x ∩ X).card = 1)
        (fun x => (strictOut T x ∩ X).card)).symm
      have hge2_rest : ∀ x ∈ X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1),
          2 ≤ (strictOut T x ∩ X).card := by
        intro x hx
        have hxX := (Finset.mem_filter.mp hx).1
        have hne1 := (Finset.mem_filter.mp hx).2
        have hge1 := hdX_ge1 x hxX
        omega
      have h1 : ∑ x ∈ X1, (strictOut T x ∩ X).card = X1.card := by
        calc
          ∑ x ∈ X1, (strictOut T x ∩ X).card = ∑ _x ∈ X1, 1 :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = X1.card := by simp
      have h2 : 2 * (X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1)).card ≤
          ∑ x ∈ X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1),
            (strictOut T x ∩ X).card := by
        calc
          2 * (X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1)).card
              = ∑ _x ∈ X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1), 2 := by
            simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum hge2_rest
      have htot := card_filter_add_card_filter_not
        (s := X) (p := fun x => (strictOut T x ∩ X).card = 1)
      rw [hd4] at htot
      change X1.card + (X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1)).card = 4 at htot
      rw [hsplit]
      change 7 ≤ (∑ x ∈ X1, (strictOut T x ∩ X).card) +
        ∑ x ∈ X.filter (fun x => ¬ (strictOut T x ∩ X).card = 1),
          (strictOut T x ∩ X).card
      rw [h1]
      omega
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < X1.card)
  -- Orient `{u₁, u₂}` so `x₁ → x₂` with both in `X1`.
  have hpair : ∃ x₁ ∈ X1, ∃ x₂ ∈ X1, x₁ ≠ x₂ ∧ T.rel x₁ x₂ := by
    by_cases h12 : T.rel u₁ u₂
    · exact ⟨u₁, hu₁, u₂, hu₂, hu₁₂, h12⟩
    · exact ⟨u₂, hu₂, u₁, hu₁, hu₁₂.symm, (hT u₂ u₁ hu₁₂.symm).mpr h12⟩
  obtain ⟨x₁, hx₁X1, x₂, hx₂X1, hx₁₂, hx₁x₂⟩ := hpair
  have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp hx₁X1).1
  have hx₂X : x₂ ∈ X := (Finset.mem_filter.mp hx₂X1).1
  have hdX₁ : (strictOut T x₁ ∩ X).card = 1 := (Finset.mem_filter.mp hx₁X1).2
  have hdX₂ : (strictOut T x₂ ∩ X).card = 1 := (Finset.mem_filter.mp hx₂X1).2
  -- Both `x₁` and `x₂` have `d^+ = 4` and beat all of `Y`.
  have hdeg₁ : (strictOut T x₁).card = 4 := by
    have hp := hpartX x₁ hx₁X
    have h4 : 4 ≤ (strictOut T x₁).card := by rw [← hd4]; exact hmin x₁
    have hle3 : (strictOut T x₁ ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hx₁_Y_card : (strictOut T x₁ ∩ Y).card = Y.card := by
    have hp := hpartX x₁ hx₁X; omega
  have hx₁_Y : ∀ y ∈ Y, T.rel x₁ y := by
    intro y hy
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hx₁_Y_card.ge
    have hy' : y ∈ strictOut T x₁ ∩ Y := hEq.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  have hx₂_Y_card : (strictOut T x₂ ∩ Y).card = Y.card := by
    have hp := hpartX x₂ hx₂X
    have h4 : 4 ≤ (strictOut T x₂).card := by rw [← hd4]; exact hmin x₂
    have hle3 : (strictOut T x₂ ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hx₂_Y : ∀ y ∈ Y, T.rel x₂ y := by
    intro y hy
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hx₂_Y_card.ge
    have hy' : y ∈ strictOut T x₂ ∩ Y := hEq.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  -- Identify `N^+(x₁) ∩ X = {x₂}` and `N^+(x₁) = {x₂} ∪ Y`, so `x₂` is a source of `N^+(x₁)`!
  have hx₂_in_x₁X : x₂ ∈ strictOut T x₁ ∩ X :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₁₂.symm, hx₁x₂⟩, hx₂X⟩
  have hx₁X_eq : strictOut T x₁ ∩ X = {x₂} := by
    have hsub : ({x₂} : Finset V) ⊆ strictOut T x₁ ∩ X :=
      Finset.singleton_subset_iff.mpr hx₂_in_x₁X
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hdX₁])).symm
  have hx₁_out_eq : strictOut T x₁ = {x₂} ∪ Y := by
    ext w
    constructor
    · intro hw
      have hsub := strictOut_subset_partition hT v₀ hXsub hx₁X hw
      rw [show strictOut T v₀ \ X = ∅ from Finset.sdiff_self X] at hsub
      simp only [Finset.inter_empty, Finset.union_empty] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · rw [hx₁X_eq] at h1; exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
    · intro hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact (Finset.mem_inter.mp hx₂_in_x₁X).1
      · have hwx₁ : w ≠ x₁ := by
          intro hEq; subst hEq
          have h1 := (Finset.mem_filter.mp hx₁X).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact ((hT v₀ w h1.1.symm).mp h1.2) h2'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx₁, hx₁_Y w h2⟩
  have hx₂_src : ∀ w ∈ strictOut T x₁, w ≠ x₂ → T.rel x₂ w := by
    intro w hw hwx₂
    rw [hx₁_out_eq] at hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact False.elim (hwx₂ (Finset.mem_singleton.mp h1))
    · exact hx₂_Y w h2
  -- Pick the unique out-neighbor `x₃ ∈ N^+(x₂) ∩ X`; since `x₃ ∉ {x₁, x₂}`, `x₃ ∈ N^-(x₁)`!
  obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hdX₂
  have hx₃_mem : x₃ ∈ strictOut T x₂ ∩ X := hx₃_eq.symm ▸ Finset.mem_singleton_self x₃
  have hx₃X : x₃ ∈ X := (Finset.mem_inter.mp hx₃_mem).2
  have hx₂x₃ : x₃ ≠ x₂ ∧ T.rel x₂ x₃ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₃_mem).1).2
  have hx₃_ne_x₁ : x₃ ≠ x₁ := by
    intro hEq; rw [hEq] at hx₂x₃
    exact ((hT x₁ x₂ hx₁₂).mp hx₁x₂) hx₂x₃.2
  have hx₃x₁ : T.rel x₃ x₁ := by
    by_contra hnx₃x₁
    have hx₁x₃ : T.rel x₁ x₃ := (hT x₁ x₃ hx₃_ne_x₁.symm).mpr hnx₃x₁
    have hmem : x₃ ∈ strictOut T x₁ ∩ X :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₃, hx₃_ne_x₁, hx₁x₃⟩, hx₃X⟩
    rw [hx₁X_eq, Finset.mem_singleton] at hmem
    exact hx₂x₃.1 hmem
  -- Check `HallAt T x₁`!
  have hmin_x₁ : ∀ v : V, (strictOut T x₁).card ≤ (strictOut T v).card := by
    intro v; rw [hdeg₁, ← hd4]; exact hmin v
  refine ⟨x₁, fun X' hX' => ?_⟩
  by_cases hX'ne : X'.Nonempty
  · have hle4 : X'.card ≤ 4 := by rw [← hdeg₁]; exact Finset.card_le_card hX'
    have hlb := minOutDeg_arcCount_lowerBound hT hmin_x₁ hX' hX'ne
    by_cases hlt3 : X'.card ≤ 2
    · omega
    · by_cases hEq3 : X'.card = 3
      · rw [hEq3]
        exact no_size3_hall_fail_of_source hT hmin_x₁
          (Finset.mem_inter.mp hx₂_in_x₁X).1 hx₂_src hX' hEq3
      · have hX'_eq : X' = strictOut T x₁ :=
          Finset.eq_of_subset_of_card_le hX' (by omega)
        rw [hX'_eq, hdeg₁]
        have hx₃_in : x₃ ∈ fwdInNbhd T x₁ (strictOut T x₁) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₃, hx₃_ne_x₁, hx₃x₁⟩,
              ⟨x₂, (Finset.mem_inter.mp hx₂_in_x₁X).1, hx₂x₃.2⟩⟩
        obtain ⟨y₀, hy₀Y⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        have hy₀_out : y₀ ∈ strictOut T x₁ := by
          rw [hx₁_out_eq]; exact Finset.mem_union_right _ hy₀Y
        have hx₁v₀ := (Finset.mem_filter.mp hx₁X).2
        have hv₀_in : v₀ ∈ fwdInNbhd T x₁ (strictOut T x₁) := by
          have hy₀v₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀Y).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hx₁v₀.1.symm, hx₁v₀.2⟩,
              ⟨y₀, hy₀_out, hy₀v₀.2⟩⟩
        have hYZ_sub : YZ ⊆ fwdInNbhd T x₁ (strictOut T x₁) := by
          intro z hz
          obtain ⟨hzZ, y, hyY, hyz⟩ := Finset.mem_filter.mp hz
          have hzZ' := Finset.mem_sdiff.mp hzZ
          have hzx₁_ne : z ≠ x₁ := by
            intro hEq; subst hEq
            exact ((hT v₀ z hx₁v₀.1.symm).mp hx₁v₀.2) (Finset.mem_filter.mp hzZ'.1).2.2
          have hnx₁z : ¬ T.rel x₁ z := fun h =>
            hzZ'.2 (Finset.mem_filter.mpr ⟨hzZ'.1, ⟨x₁, hx₁X, h⟩⟩)
          have hzx₁ : T.rel z x₁ := (hT z x₁ hzx₁_ne).mpr hnx₁z
          have hy_out : y ∈ strictOut T x₁ := by
            rw [hx₁_out_eq]; exact Finset.mem_union_right _ hyY
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx₁_ne, hzx₁⟩, ⟨y, hy_out, hyz⟩⟩
        have hx₃v₀ : x₃ ≠ v₀ := (Finset.mem_filter.mp hx₃X).2.1
        have hdisj : Disjoint ({x₃, v₀} : Finset V) YZ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have huIn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).1
          have huIn' := (Finset.mem_filter.mp huIn).2
          rcases Finset.mem_insert.mp hu1 with rfl | hu1'
          · have hx₃Out := (Finset.mem_filter.mp hx₃X).2
            exact ((hT v₀ u hx₃Out.1.symm).mp hx₃Out.2) huIn'.2
          · rw [Finset.mem_singleton.mp hu1'] at huIn'
            exact huIn'.1 rfl
        have hsub_all : ({x₃, v₀} : Finset V) ∪ YZ ⊆ fwdInNbhd T x₁ (strictOut T x₁) := by
          refine Finset.union_subset ?_ hYZ_sub
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hx₃_in
          · rw [Finset.mem_singleton.mp hu']; exact hv₀_in
        have hcard_all := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hx₃v₀] at hcard_all
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX'ne]
    simp

/-- **Theorem 1A (`minOutDeg_le_four_exists_t1_matching`):**
Every finite tournament `T` with `∃ v₀, |N^+(v₀)| ≤ 4` has a vertex `u` admitting an injective
forward matching `φ : N^+(u) ↪ N^-(u)` along arcs of `T`. -/
theorem minOutDeg_le_four_exists_t1_matching {V : Type*} [Fintype V] [Nonempty V]
    {T : ReflRel V} (hT : IsTournament T)
    (hδ : ∃ v₀ : V, (strictOut T v₀).card ≤ 4) :
    ∃ u : V, ∃ φ : {b : V // b ∈ strictOut T u} → V,
      Function.Injective φ ∧
      ∀ b : {b : V // b ∈ strictOut T u}, φ b ∈ strictIn T u ∧ T.rel b.1 (φ b) := by
  classical
  -- First obtain a vertex `u` satisfying `HallAt T u`.
  have hHall_ex : ∃ u : V, HallAt T u := by
    obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun v => (strictOut T v).card) Finset.univ_nonempty
    have hmin : ∀ v : V, (strictOut T v₀).card ≤ (strictOut T v).card :=
      fun v => hv₀_min v (Finset.mem_univ v)
    obtain ⟨v₁, hv₁⟩ := hδ
    have hd_le : (strictOut T v₀).card ≤ 4 := le_trans (hmin v₁) hv₁
    by_cases hH : HallAt T v₀
    · exact ⟨v₀, hH⟩
    · simp only [HallAt] at hH
      push Not at hH
      obtain ⟨X, hX, hlt⟩ := hH
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hlb := minOutDeg_arcCount_lowerBound hT hmin hX hXne
      have hXle : X.card ≤ (strictOut T v₀).card := Finset.card_le_card hX
      by_cases hX3 : X.card = 3
      · have hY2 : (fwdInNbhd T v₀ X).card = 2 := by omega
        exact hallAt_of_mode1 hT hmin hd_le hX hX3 hY2
      · have hX4 : X.card = 4 := by omega
        have hd4 : (strictOut T v₀).card = 4 := by omega
        have hXeq : X = strictOut T v₀ := Finset.eq_of_subset_of_card_le hX (by omega)
        have hY3 : (fwdInNbhd T v₀ (strictOut T v₀)).card = 3 := by rw [← hXeq]; omega
        exact hallAt_of_mode2 hT hmin hd4 hY3
  obtain ⟨u, hu⟩ := hHall_ex
  let t : {b : V // b ∈ strictOut T u} → Finset V :=
    fun b => (strictIn T u).filter (fun k => T.rel b.1 k)
  have hhall : ∀ s : Finset {b : V // b ∈ strictOut T u}, s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hXsub : X ⊆ strictOut T u := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact b.2
    have hXcard : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi : s.biUnion t = fwdInNbhd T u X := by
      ext k
      simp only [Finset.mem_biUnion, t, fwdInNbhd, Finset.mem_filter, X, Finset.mem_image]
      constructor
      · rintro ⟨b, hbs, hkIn, hbk⟩
        exact ⟨hkIn, b.1, ⟨b, hbs, rfl⟩, hbk⟩
      · rintro ⟨hkIn, x, ⟨b, hbs, rfl⟩, hbk⟩
        exact ⟨b, hbs, hkIn, hbk⟩
    rw [← hXcard, hbi]
    exact hu X hXsub
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨u, φ, hφ_inj, fun b => ?_⟩
  have hb := Finset.mem_filter.mp (hφ_mem b)
  exact ⟨hb.1, hb.2⟩

/-- **Theorem 1 (FLAGSHIP #1 — `minOutDeg_le_four_singleVertex_T1_transshipment`):**
Every finite unweighted tournament `T` of ANY order `n` with `∃ v₀, |N^+(v₀)| ≤ 4` admits a single
vertex `u` (`p = e_u`, pure Type-1 Hall matching!) certifying full `BilateralTransshipment T 1`. -/
theorem minOutDeg_le_four_singleVertex_T1_transshipment {V : Type*} [Fintype V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T)
    (hδ : ∃ v₀ : V, (strictOut T v₀).card ≤ 4) :
    (∃ u : V, Nonempty (HallFlowCert T (fun _ => (1 : ℝ)) (fun v => if v = u then 1 else 0))) ∧
      BilateralTransshipment T (fun _ => (1 : ℝ)) := by
  classical
  obtain ⟨u, φ, hφ_inj, hφ_mem⟩ := minOutDeg_le_four_exists_t1_matching hT hδ
  let p : V → ℝ := fun v => if v = u then 1 else 0
  let f : (V × V) → (V × V) → ℝ := fun ik e =>
    if h : ik.1 = u ∧ e.1 = u ∧ e.2 ∈ strictOut T u then
      if ik.2 = φ ⟨e.2, h.2.2⟩ then 1 else 0
    else 0
  have hcert : HallFlowCert T (fun _ => (1 : ℝ)) p :=
    { f := f
      f_nonneg := fun ik e => by
        dsimp only [f]
        split_ifs <;> norm_num
      supply_le := fun i k _ => by
        by_cases hi : i = u
        · subst hi
          simp only [p, ↓reduceIte, mul_one]
          by_cases hex : ∃ b : {b : V // b ∈ strictOut T i}, φ b = k
          · obtain ⟨b₀, hb₀⟩ := hex
            have hle :
                ∑ e ∈ coveringGamma T i k, f (i, k) e ≤
                  ∑ e ∈ coveringGamma T i k, if e = (i, b₀.1) then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2 h3
              · exact le_rfl
              · exfalso
                apply h3
                have heq : (⟨e.2, h1.2.2⟩ : {b : V // b ∈ strictOut T i}) = b₀ :=
                  hφ_inj (h2.symm.trans hb₀.symm)
                exact Prod.ext h1.2.1 (congrArg Subtype.val heq)
              · norm_num
              · norm_num
              · norm_num
              · norm_num
            refine le_trans hle ?_
            rw [Finset.sum_ite_eq']
            split_ifs <;> norm_num
          · have hzero : ∑ e ∈ coveringGamma T i k, f (i, k) e = 0 := by
              refine Finset.sum_eq_zero (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2
              · exact False.elim (hex ⟨⟨e.2, h1.2.2⟩, h2.symm⟩)
              · rfl
              · rfl
            rw [hzero]
            norm_num
        · simp only [p, hi, ↓reduceIte, zero_mul]
          have hzero : ∑ e ∈ coveringGamma T i k, f (i, k) e = 0 := by
            refine Finset.sum_eq_zero (fun e _ => ?_)
            dsimp only [f]
            rw [dite_eq_right (fun h => hi h.1)]
          rw [hzero]
      demand_ge := fun a b hab hnba => by
        by_cases ha : a = u
        · subst ha
          simp only [p, ↓reduceIte, mul_one]
          have hb_out : b ∈ strictOut T a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
          let k : V := φ ⟨b, hb_out⟩
          have hk_prop := hφ_mem ⟨b, hb_out⟩
          have hk_in := (Finset.mem_filter.mp hk_prop.1).2
          have hnak : ¬ T.rel a k := (hT k a hk_in.1).mp hk_in.2
          have hmem : (a, k) ∈
              (nonArcs T).filter (fun ik => (a, b) ∈ coveringGamma T ik.1 ik.2) := by
            simp only [nonArcs, coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and]
            exact ⟨hnak, hab, hnba, Or.inr hk_prop.2⟩
          have hval : f (a, k) (a, b) = 1 := by
            dsimp only [f, k]
            rw [dite_eq_left ⟨rfl, rfl, hb_out⟩, ite_eq_left rfl]
          calc
            (1 : ℝ) = f (a, k) (a, b) := hval.symm
            _ ≤ _ := Finset.single_le_sum (f := fun ik => f ik (a, b))
                (fun ik _ => by dsimp only [f]; split_ifs <;> norm_num) hmem
        · simp only [p, ha, ↓reduceIte, zero_mul]
          exact Finset.sum_nonneg (fun ik _ => by dsimp only [f]; split_ifs <;> norm_num) }
  refine ⟨⟨u, ⟨hcert⟩⟩, ?_⟩
  refine hallFlowCert_implies_bilateralTransshipment T (fun _ => 1) p
    (fun v => by dsimp only [p]; split_ifs <;> norm_num) ?_ hcert
  have hsum : ∑ i : V, p i = 1 := by
    simp [p]
  linarith

/-- **Corollary 1.2 (`all_unweighted_tournaments_card_le_ten_transshipment`):**
EVERY finite unweighted tournament on `|V| ≤ 10` vertices satisfies `BilateralTransshipment T 1`
unconditionally (via a single-vertex pure Type-1 Hall matching!). -/
theorem all_unweighted_tournaments_card_le_ten_transshipment {V : Type*} [Fintype V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T) (hcard : Fintype.card V ≤ 10) :
    BilateralTransshipment T (fun _ => (1 : ℝ)) := by
  have hδ : ∃ v₀ : V, (strictOut T v₀).card ≤ 4 := by
    by_contra hall
    push Not at hall
    have hsum := two_mul_sum_out_in_subset hT (Finset.univ : Finset V)
    have hge5 : ∑ v : V, (strictOut T v ∩ Finset.univ).card ≥ 5 * Fintype.card V := by
      calc
        5 * Fintype.card V = ∑ _v : V, 5 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : V, (strictOut T v ∩ Finset.univ).card := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [Finset.inter_univ]
          exact hall v
    rw [Finset.card_univ] at hsum
    have hn_pos : 0 < Fintype.card V := Fintype.card_pos
    cases hn : Fintype.card V with
    | zero => omega
    | succ k =>
      rw [hn] at hsum hge5 hcard
      simp only [Nat.add_sub_cancel] at hsum
      nlinarith
  exact (minOutDeg_le_four_singleVertex_T1_transshipment hT hδ).2

/-! ### All-Order Real-Weighted Sink-Arc Cycle & Locally Out-Sink / Locally Transitive
Tournament Closure -/

section Theorem2SinkArcCycle

/-- A directed arc `(u, v)` of `T` is a **sink arc** (`(u, v) ∈ D_sink(T)`) iff `u → v` and
`N^+(u) ∩ N^+(v) = ∅` (equivalently `v` is a sink of `T[N^+(u)]`). -/
def IsSinkArc {V : Type*} (T : ReflRel V) (u v : V) : Prop :=
  u ≠ v ∧ T.rel u v ∧ ∀ x : V, x ≠ u → x ≠ v → T.rel u x → ¬ T.rel v x

/-- A tournament is **locally out-sink** if every nonempty strict out-neighborhood `T[N^+(u)]`
contains a sink. -/
def IsLocallyOutSink {V : Type*} [Fintype V] (T : ReflRel V) : Prop :=
  ∀ u : V, (strictOut T u).Nonempty → ∃ v ∈ strictOut T u, IsSinkArc T u v

/-- A tournament is **locally transitive** if every strict out-neighborhood `T[N^+(u)]` is
transitive. -/
def IsLocallyTransitive {V : Type*} [Fintype V] (T : ReflRel V) : Prop :=
  ∀ u a b c : V, a ∈ strictOut T u → b ∈ strictOut T u → c ∈ strictOut T u →
    T.rel a b → T.rel b c → T.rel a c

/-- Cyclic successor on `Fin L` for `0 < L`. -/
private def cycNext {L : ℕ} (hL : 0 < L) (r : Fin L) : Fin L :=
  ⟨(r.val + 1) % L, Nat.mod_lt _ hL⟩

/-- Cyclic predecessor on `Fin L` for `0 < L`. -/
private def cycPrev {L : ℕ} (hL : 0 < L) (r : Fin L) : Fin L :=
  ⟨(r.val + L - 1) % L, Nat.mod_lt _ hL⟩

private lemma cycNext_cycPrev {L : ℕ} (hL : 0 < L) (r : Fin L) :
    cycNext hL (cycPrev hL r) = r := by
  ext
  dsimp only [cycNext, cycPrev]
  have hr : r.val < L := r.isLt
  by_cases h0 : r.val = 0
  · rw [h0, zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (r.val + L - 1) % L = r.val - 1 := by
      have hsplit : r.val + L - 1 = (r.val - 1) + L := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : r.val - 1 + 1 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

/-- **Theorem 2 (FLAGSHIP #2 — `sinkArcCycle_weighted_transshipment`):**
If a finite tournament `T` has EITHER a global sink `s` (`strictOut T s = ∅`) OR a directed
cycle `C = (v_0 → v_1 → ⋯ → v_{L-1} → v_0)` in `D_sink(T)`, then there exists a
**weight-independent** probability distribution `p ≥ 0` (`∑ p = 1`) such that for EVERY nonnegative
real weight vector
`w : V → ℝ_{\ge 0}`, `(T, w, p)` admits an explicit pure-Type-2 `HallFlowCert` and hence
satisfies full real-weighted `BilateralTransshipment T w`. -/
theorem sinkArcCycle_weighted_transshipment {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T)
    (hSinkOrCyc :
      (∃ s : V, strictOut T s = ∅) ∨
      (∃ L : ℕ, ∃ hL : 0 < L, ∃ cyc : Fin L → V, Function.Injective cyc ∧
        ∀ r : Fin L, IsSinkArc T (cyc r) (cyc (cycNext hL r)))) :
    ∃ p : V → ℝ, (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        Nonempty (HallFlowCert T w p) ∧ BilateralTransshipment T w := by
  classical
  rcases hSinkOrCyc with ⟨s, hs⟩ | ⟨L, hL, cyc, hcyc_inj, hcyc_arc⟩
  · -- Case 1: Global sink `s`: `p = e_s`, zero flow!
    let p : V → ℝ := fun v => if v = s then 1 else 0
    refine ⟨p, fun v => by dsimp only [p]; split_ifs <;> norm_num, by simp [p], fun w hw => ?_⟩
    have hcert : HallFlowCert T w p :=
      { f := fun _ _ => 0
        f_nonneg := fun _ _ => le_rfl
        supply_le := fun i k _ => by
          rw [Finset.sum_const_zero]
          exact mul_nonneg (by dsimp only [p]; split_ifs <;> norm_num) (hw k)
        demand_ge := fun a b hab hnba => by
          by_cases ha : a = s
          · subst ha
            have hb_mem : b ∈ strictOut T a :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
            rw [hs] at hb_mem
            exact False.elim (Finset.notMem_empty b hb_mem)
          · simp [p, ha] }
    exact ⟨⟨hcert⟩, hallFlowCert_implies_bilateralTransshipment T w p
      (fun v => by dsimp only [p]; split_ifs <;> norm_num) (by simp [p]) hcert⟩
  · -- Case 2: Directed sink-arc cycle `cyc : Fin L → V`, `p = (1/L) · 1_C`, pure Type-2 cycle flow!
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    let p : V → ℝ := fun v => if ∃ r : Fin L, cyc r = v then (1 : ℝ) / (L : ℝ) else 0
    have hp_nn : ∀ v : V, 0 ≤ p v := fun v => by
      dsimp only [p]; split_ifs <;> positivity
    have hp_sum : ∑ v : V, p v = 1 := by
      have hfilt : (Finset.univ.filter (fun v : V => ∃ r : Fin L, cyc r = v)) =
          Finset.univ.image cyc := by
        ext v; simp
      calc
        ∑ v : V, p v
            = ∑ _v ∈ Finset.univ.filter (fun v : V => ∃ r : Fin L, cyc r = v),
                ((1 : ℝ) / (L : ℝ)) := by
          simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        _ = ((Finset.univ.image cyc).card : ℝ) * ((1 : ℝ) / (L : ℝ)) := by
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        _ = (L : ℝ) * ((1 : ℝ) / (L : ℝ)) := by
          rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
        _ = 1 := mul_one_div_cancel hL_pos.ne'
    refine ⟨p, hp_nn, hp_sum, fun w hw => ?_⟩
    let f : (V × V) → (V × V) → ℝ := fun ik e =>
      if ∃ r : Fin L, ik.1 = cyc r ∧ e.1 = cyc (cycNext hL r) ∧ ik.2 = e.2 ∧
          e.2 ≠ e.1 ∧ T.rel e.1 e.2 then
        ((1 : ℝ) / (L : ℝ)) * w e.2
      else 0
    have hf_nn : ∀ ik e : V × V, 0 ≤ f ik e := fun ik e => by
      dsimp only [f]
      split_ifs
      · exact mul_nonneg (by positivity) (hw e.2)
      · exact le_rfl
    have hcert : HallFlowCert T w p :=
      { f := f
        f_nonneg := hf_nn
        supply_le := fun i k _ => by
          by_cases hi : ∃ r : Fin L, cyc r = i
          · obtain ⟨r₀, hr₀⟩ := hi
            have hpi : p i = (1 : ℝ) / (L : ℝ) := by
              dsimp only [p]; rw [ite_eq_left ⟨r₀, hr₀⟩]
            rw [hpi]
            have hle :
                ∑ e ∈ coveringGamma T i k, f (i, k) e ≤
                  ∑ e ∈ coveringGamma T i k,
                    if e = (cyc (cycNext hL r₀), k) then ((1 : ℝ) / (L : ℝ)) * w k else 0 := by
              refine Finset.sum_le_sum (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2
              · subst h2; exact le_rfl
              · exfalso
                apply h2
                obtain ⟨r, hr1, hr2, hr3, _, _⟩ := h1
                have hrr : r = r₀ := hcyc_inj (hr1.symm.trans hr₀.symm)
                subst hrr
                exact Prod.ext hr2 hr3.symm
              · exact mul_nonneg (by positivity) (hw k)
              · exact le_rfl
            refine le_trans hle ?_
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (hw k)
          · have hpi : p i = 0 := by dsimp only [p]; rw [ite_eq_right hi]
            rw [hpi, zero_mul]
            have hzero : ∑ e ∈ coveringGamma T i k, f (i, k) e = 0 := by
              refine Finset.sum_eq_zero (fun e _ => ?_)
              dsimp only [f]
              rw [ite_eq_right]
              rintro ⟨r, hr1, _⟩
              exact hi ⟨r, hr1.symm⟩
            rw [hzero]
        demand_ge := fun a b hab hnba => by
          by_cases ha : ∃ r : Fin L, cyc r = a
          · obtain ⟨r₁, hr₁⟩ := ha
            have hpa : p a = (1 : ℝ) / (L : ℝ) := by
              dsimp only [p]; rw [ite_eq_left ⟨r₁, hr₁⟩]
            rw [hpa]
            let r₀ : Fin L := cycPrev hL r₁
            have hnext : cyc (cycNext hL r₀) = a := by
              rw [cycNext_cycPrev, hr₁]
            have hsink := hcyc_arc r₀
            rw [hnext] at hsink
            have habT : T.rel a b := (hT a b hab).mpr hnba
            have hbu_ne : b ≠ cyc r₀ := by
              intro hEq; subst hEq
              exact ((hT (cyc r₀) a hsink.1).mp hsink.2.1) habT
            have hnot_ub : ¬ T.rel (cyc r₀) b := fun hub =>
              hsink.2.2 b hbu_ne hab.symm hub habT
            have hmem : (cyc r₀, b) ∈
                (nonArcs T).filter (fun ik => (a, b) ∈ coveringGamma T ik.1 ik.2) := by
              simp only [nonArcs, coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and]
              exact ⟨hnot_ub, hab, hnba, Or.inl ⟨hsink.2.1, trivial⟩⟩
            have hval : f (cyc r₀, b) (a, b) = ((1 : ℝ) / (L : ℝ)) * w b := by
              dsimp only [f]
              rw [ite_eq_left ⟨r₀, rfl, hnext.symm, rfl, hab.symm, habT⟩]
            calc
              ((1 : ℝ) / (L : ℝ)) * w b = f (cyc r₀, b) (a, b) := hval.symm
              _ ≤ _ := Finset.single_le_sum (f := fun ik => f ik (a, b))
                  (fun ik _ => hf_nn ik (a, b)) hmem
          · have hpa : p a = 0 := by dsimp only [p]; rw [ite_eq_right ha]
            rw [hpa, zero_mul]
            exact Finset.sum_nonneg (fun ik _ => hf_nn ik (a, b)) }
    exact ⟨⟨hcert⟩, hallFlowCert_implies_bilateralTransshipment T w p hp_nn (by linarith) hcert⟩

/-- Every locally transitive tournament is locally out-sink. -/
theorem locallyTransitive_implies_locallyOutSink {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (hLT : IsLocallyTransitive T) :
    IsLocallyOutSink T := by
  classical
  intro u hne
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (strictOut T u)
    (fun w => (strictOut T w ∩ strictOut T u).card) hne
  refine ⟨v, hv_mem, ?_⟩
  have hvu := (Finset.mem_filter.mp hv_mem).2
  refine ⟨hvu.1.symm, hvu.2, fun x hxu hxv hux hvx => ?_⟩
  have hx_mem : x ∈ strictOut T u := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hux⟩
  have hsub : strictOut T x ∩ strictOut T u ⊆
      (strictOut T v ∩ strictOut T u).erase x := by
    intro y hy
    obtain ⟨hyx, hyu⟩ := Finset.mem_inter.mp hy
    have hyx' := (Finset.mem_filter.mp hyx).2
    have hvy : T.rel v y := hLT u v x y hv_mem hx_mem hyu hvx hyx'.2
    have hyv_ne : y ≠ v := by
      intro hEq; rw [hEq] at hyx'
      exact ((hT v x hxv.symm).mp hvx) hyx'.2
    exact Finset.mem_erase.mpr
      ⟨hyx'.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv_ne, hvy⟩, hyu⟩⟩
  have hx_in : x ∈ strictOut T v ∩ strictOut T u :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hvx⟩, hx_mem⟩
  have hlt : (strictOut T x ∩ strictOut T u).card <
      (strictOut T v ∩ strictOut T u).card := by
    calc
      (strictOut T x ∩ strictOut T u).card
          ≤ ((strictOut T v ∩ strictOut T u).erase x).card := Finset.card_le_card hsub
      _ < (strictOut T v ∩ strictOut T u).card := Finset.card_erase_lt_of_mem hx_in
  have hle := hv_min x hx_mem
  omega

/-- **Corollary 2.1 (`locallyOutSink_and_locallyTransitive_weighted_transshipment`):**
ALL locally out-sink tournaments and ALL locally transitive (round/local) tournaments of EVERY
order `n` satisfy full real-weighted `BilateralTransshipment T w` for ALL `w ≥ 0` (with a
weight-independent `p`!). -/
theorem locallyOutSink_and_locallyTransitive_weighted_transshipment {V : Type*} [Fintype V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T)
    (hLoc : IsLocallyOutSink T ∨ IsLocallyTransitive T) :
    ∃ p : V → ℝ, (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        Nonempty (HallFlowCert T w p) ∧ BilateralTransshipment T w := by
  classical
  have hLOS : IsLocallyOutSink T :=
    hLoc.elim id (locallyTransitive_implies_locallyOutSink hT)
  refine sinkArcCycle_weighted_transshipment hT ?_
  by_cases hsink : ∃ s : V, strictOut T s = ∅
  · exact Or.inl hsink
  · right
    push Not at hsink
    have hstep : ∀ u : V, ∃ v : V, IsSinkArc T u v := fun u => by
      obtain ⟨v, _, hv⟩ := hLOS u (hsink u)
      exact ⟨v, hv⟩
    let nextV : V → V := fun u => Classical.choose (hstep u)
    have hnextV : ∀ u : V, IsSinkArc T u (nextV u) := fun u => Classical.choose_spec (hstep u)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    -- Pigeonhole on `n + 1` iterates gives a repeat `nextV^[s + d] v₀ = nextV^[s] v₀` with `d ≥ 1`.
    have hex_period : ∃ d : ℕ, 0 < d ∧ ∃ s : ℕ, nextV^[s + d] v₀ = nextV^[s] v₀ := by
      have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) => nextV^[k.val] v₀)
          hcard
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨j.val - i.val, by omega, i.val, ?_⟩
        rw [Nat.add_sub_cancel' hlt.le]
        exact heq.symm
      · refine ⟨i.val - j.val, by omega, j.val, ?_⟩
        rw [Nat.add_sub_cancel' hgt.le]
        exact heq
    let L : ℕ := Nat.find hex_period
    have hL_spec : 0 < L ∧ ∃ s : ℕ, nextV^[s + L] v₀ = nextV^[s] v₀ := Nat.find_spec hex_period
    obtain ⟨hL_pos, s, hs_eq⟩ := hL_spec
    let cyc : Fin L → V := fun r => nextV^[s + r.val] v₀
    have hcyc_inj : Function.Injective cyc := by
      intro r₁ r₂ hr
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hltL : r₂.val - r₁.val < L := by omega
        have hbad : 0 < r₂.val - r₁.val ∧ ∃ s', nextV^[s' + (r₂.val - r₁.val)] v₀ = nextV^[s'] v₀ :=
          ⟨by omega, s + r₁.val, by
            have hadd : s + r₁.val + (r₂.val - r₁.val) = s + r₂.val := by omega
            rw [hadd]; exact hr.symm⟩
        exact Nat.find_min hex_period hltL hbad
      · have hltL : r₁.val - r₂.val < L := by omega
        have hbad : 0 < r₁.val - r₂.val ∧ ∃ s', nextV^[s' + (r₁.val - r₂.val)] v₀ = nextV^[s'] v₀ :=
          ⟨by omega, s + r₂.val, by
            have hadd : s + r₂.val + (r₁.val - r₂.val) = s + r₁.val := by omega
            rw [hadd]; exact hr⟩
        exact Nat.find_min hex_period hltL hbad
    refine ⟨L, hL_pos, cyc, hcyc_inj, fun r => ?_⟩
    have hstep_r : IsSinkArc T (nextV^[s + r.val] v₀) (nextV^[s + r.val + 1] v₀) := by
      rw [Function.iterate_succ_apply']
      exact hnextV (nextV^[s + r.val] v₀)
    by_cases hlast : r.val + 1 < L
    · have hnext_val : (cycNext hL_pos r).val = r.val + 1 := Nat.mod_eq_of_lt hlast
      dsimp only [cyc]
      rw [hnext_val, ← Nat.add_assoc]
      exact hstep_r
    · have hEqL : r.val + 1 = L := by omega
      have hnext_val : (cycNext hL_pos r).val = 0 := by
        dsimp only [cycNext]; rw [hEqL, Nat.mod_self]
      have hidx : s + L = s + r.val + 1 := by omega
      dsimp only [cyc]
      rw [hnext_val, add_zero, ← hs_eq, hidx]
      exact hstep_r

end Theorem2SinkArcCycle

open Classical in
/-- Type-1 backward neighborhood `N₁(F) = {(a, c) ∈ E(T)ᵀ | ∃ b, (a, b) ∈ F ∧ b → c}`. -/
noncomputable def nbhd1 {V : Type*} [Fintype V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p =>
    p.1 ≠ p.2 ∧ T.rel p.2 p.1 ∧ ∃ b : V, (p.1, b) ∈ F ∧ T.rel b p.2)

open Classical in
/-- Type-2 backward neighborhood `N₂(F) = {(c, b) ∈ E(T)ᵀ | ∃ a, (a, b) ∈ F ∧ c → a}`. -/
noncomputable def nbhd2 {V : Type*} [Fintype V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p =>
    p.1 ≠ p.2 ∧ T.rel p.2 p.1 ∧ ∃ a : V, (a, p.2) ∈ F ∧ T.rel p.1 a)

open Classical in
/-- Bad arcs `F_bad = {(a, b) ∈ F | (b, a) ∉ N₁(F) ∪ N₂(F)}`. -/
noncomputable def fBad {V : Type*} [Fintype V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  F.filter (fun e => (e.2, e.1) ∉ nbhd1 T F ∪ nbhd2 T F)

open Classical in
/-- Good arcs `F_good = {(a, b) ∈ F | (b, a) ∈ N₁(F) ∪ N₂(F)}`. -/
noncomputable def fGood {V : Type*} [Fintype V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  F.filter (fun e => (e.2, e.1) ∈ nbhd1 T F ∪ nbhd2 T F)

/-- **Theorem 4A (`fBad_girth_ge_five`):**
For any tournament `T` and any set `F ⊆ E(T)` of strict forward arcs:
1. `F_bad` contains NO directed 3-cycle;
2. `F_bad` contains NO directed 4-cycle;
3. `(N₁(F_bad) ∪ N₂(F_bad)) ∩ F_goodᵀ = ∅`;
4. `|F_good| + |N₁(F_bad) ∪ N₂(F_bad)| ≤ |N₁(F) ∪ N₂(F)|`. -/
theorem fBad_girth_ge_five {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) {F : Finset (V × V)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2 ∧ T.rel e.1 e.2) :
    (∀ v₀ v₁ v₂ : V, (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F → (v₂, v₀) ∉ fBad T F) ∧
    (∀ v₀ v₁ v₂ v₃ : V, (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F →
      (v₂, v₃) ∈ fBad T F → (v₃, v₀) ∉ fBad T F) ∧
    Disjoint (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)) ((fGood T F).image Prod.swap) ∧
    (fGood T F).card + (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)).card ≤
      (nbhd1 T F ∪ nbhd2 T F).card := by
  classical
  have hno3 : ∀ v₀ v₁ v₂ : V,
      (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F → (v₂, v₀) ∉ fBad T F := by
    intro v₀ v₁ v₂ h01 h12 h20
    have h01' := Finset.mem_filter.mp h01
    have h12F := (Finset.mem_filter.mp h12).1
    have h20F := (Finset.mem_filter.mp h20).1
    have h01T := hF (v₀, v₁) h01'.1
    have h20T := hF (v₂, v₀) h20F
    have hmem : (v₁, v₀) ∈ nbhd1 T F := by
      simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨h01T.1.symm, h01T.2, ⟨v₂, h12F, h20T.2⟩⟩
    exact h01'.2 (Finset.mem_union_left _ hmem)
  have hno4 : ∀ v₀ v₁ v₂ v₃ : V,
      (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F →
      (v₂, v₃) ∈ fBad T F → (v₃, v₀) ∉ fBad T F := by
    intro v₀ v₁ v₂ v₃ h01 h12 h23 h30
    have h01' := Finset.mem_filter.mp h01
    have h12F := (Finset.mem_filter.mp h12).1
    have h23' := Finset.mem_filter.mp h23
    have h30F := (Finset.mem_filter.mp h30).1
    have h01T := hF (v₀, v₁) h01'.1
    have h12T := hF (v₁, v₂) h12F
    have h23T := hF (v₂, v₃) h23'.1
    have hv₁₃ : v₁ ≠ v₃ := by
      intro hEq; subst hEq
      exact ((hT v₁ v₂ h12T.1).mp h12T.2) h23T.2
    by_cases h13 : T.rel v₁ v₃
    · have hmem : (v₁, v₀) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨h01T.1.symm, h01T.2, ⟨v₃, h30F, h13⟩⟩
      exact h01'.2 (Finset.mem_union_right _ hmem)
    · have h31 : T.rel v₃ v₁ := (hT v₃ v₁ hv₁₃.symm).mpr h13
      have hmem : (v₃, v₂) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨h23T.1.symm, h23T.2, ⟨v₁, h12F, h31⟩⟩
      exact h23'.2 (Finset.mem_union_right _ hmem)
  have hdisj : Disjoint (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F))
      ((fGood T F).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ hN hG
    obtain ⟨⟨u, v⟩, huvG, huv_eq⟩ := Finset.mem_image.mp hG
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at huv_eq
    have hcaF : (c, a) ∈ F := by
      rw [← huv_eq.2, ← huv_eq.1]
      exact (Finset.mem_filter.mp huvG).1
    rcases Finset.mem_union.mp hN with hN1 | hN2
    · obtain ⟨_, _, b, hab_bad, hbc⟩ := (Finset.mem_filter.mp hN1).2
      have hab' := Finset.mem_filter.mp hab_bad
      have habT := hF (a, b) hab'.1
      have hmem : (b, a) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨habT.1.symm, habT.2, ⟨c, hcaF, hbc⟩⟩
      exact hab'.2 (Finset.mem_union_right _ hmem)
    · obtain ⟨_, _, x, hxc_bad, hax⟩ := (Finset.mem_filter.mp hN2).2
      have hxc' := Finset.mem_filter.mp hxc_bad
      have hxcT := hF (x, c) hxc'.1
      have hmem : (c, x) ∈ nbhd1 T F := by
        simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hxcT.1.symm, hxcT.2, ⟨a, hcaF, hax⟩⟩
      exact hxc'.2 (Finset.mem_union_left _ hmem)
  have hsub_bad : nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F) ⊆ nbhd1 T F ∪ nbhd2 T F := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨hne, hrev, b, hb, hbc⟩ := (Finset.mem_filter.mp h1).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hne, hrev, ⟨b, (Finset.mem_filter.mp hb).1, hbc⟩⟩)
    · obtain ⟨hne, hrev, a, ha, hca⟩ := (Finset.mem_filter.mp h2).2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hne, hrev, ⟨a, (Finset.mem_filter.mp ha).1, hca⟩⟩)
  have hsub_good : (fGood T F).image Prod.swap ⊆ nbhd1 T F ∪ nbhd2 T F := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp he).2
  have hcard_le :
      (fGood T F).card + (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)).card ≤
        (nbhd1 T F ∪ nbhd2 T F).card := by
    have hcard_img : ((fGood T F).image Prod.swap).card = (fGood T F).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hu := Finset.card_le_card (Finset.union_subset hsub_bad hsub_good)
    rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hu
    omega
  exact ⟨hno3, hno4, hdisj, hcard_le⟩

private lemma regularTournament_transpose {V : Type*} [Fintype V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) :
    IsRegularTournament T.transpose k := by
  classical
  have hT_tr : IsTournament T.transpose := fun u v huv => by
    simp only [ReflRel.transpose]
    exact hreg.1 v u huv.symm
  have hsum := two_mul_sum_out_in_subset hreg.1 (Finset.univ : Finset V)
  have hlhs : ∑ v : V, (strictOut T v ∩ Finset.univ).card = Fintype.card V * k := by
    calc
      ∑ v : V, (strictOut T v ∩ Finset.univ).card = ∑ _v : V, k := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.inter_univ]
        exact hreg.2 v
      _ = Fintype.card V * k := by simp
  rw [hlhs, Finset.card_univ] at hsum
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have h2k : 2 * k = Fintype.card V - 1 := by
    have hmul : Fintype.card V * (2 * k) = Fintype.card V * (Fintype.card V - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hn_pos hmul
  refine ⟨hT_tr, fun v => ?_⟩
  have hdisj : Disjoint (strictOut T v) (strictOut T.transpose v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (Finset.mem_filter.mp hw1).2
    have h2 := (Finset.mem_filter.mp hw2).2
    exact ((hreg.1 v w h1.1.symm).mp h1.2) h2.2
  have hunion : strictOut T v ∪ strictOut T.transpose v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, strictOut, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true]
    simp only [ReflRel.transpose]
    constructor
    · rintro (⟨hwv, _⟩ | ⟨hwv, _⟩) <;> exact hwv
    · intro hwv
      by_cases hvw : T.rel v w
      · exact Or.inl ⟨hwv, hvw⟩
      · exact Or.inr ⟨hwv, (hreg.1 w v hwv).mpr hvw⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hreg.2 v] at hcard
  omega

/-- **Theorem 4B (`regular_tournament_fBad_degree_bounds`):**
On any `k`-regular tournament `T` and any set `F ⊆ E(T)` of strict forward arcs,
`F.card + (F.image Prod.fst).card ≤ 2 * (nbhd1 T F).card` and
`F.card + (F.image Prod.snd).card ≤ 2 * (nbhd2 T F).card`. -/
theorem regular_tournament_fBad_degree_bounds {V : Type*} [Fintype V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) {F : Finset (V × V)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2 ∧ T.rel e.1 e.2) :
    F.card + (F.image Prod.fst).card ≤ 2 * (nbhd1 T F).card ∧
    F.card + (F.image Prod.snd).card ≤ 2 * (nbhd2 T F).card := by
  classical
  have hbound1 :
      ∀ {T' : ReflRel V}, IsRegularTournament T' k →
        ∀ {G : Finset (V × V)}, (∀ e ∈ G, e.1 ≠ e.2 ∧ T'.rel e.1 e.2) →
          G.card + (G.image Prod.fst).card ≤ 2 * (nbhd1 T' G).card := by
    intro T' hreg' G hG
    have hGcard : G.card = ∑ a ∈ G.image Prod.fst, (G.filter (fun e => e.1 = a)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := G) (t := G.image Prod.fst)
        (f := Prod.fst) (fun e he => Finset.mem_image_of_mem Prod.fst he)
      exact hpart
    have hN1card :
        ∑ a ∈ G.image Prod.fst, ((nbhd1 T' G).filter (fun p => p.1 = a)).card ≤
          (nbhd1 T' G).card := by
      calc
        ∑ a ∈ G.image Prod.fst, ((nbhd1 T' G).filter (fun p => p.1 = a)).card
            ≤ ∑ a ∈ (nbhd1 T' G).image Prod.fst ∪ G.image Prod.fst,
                ((nbhd1 T' G).filter (fun p => p.1 = a)).card :=
          Finset.sum_le_sum_of_subset Finset.subset_union_right
        _ = (nbhd1 T' G).card := by
          symm
          exact Finset.card_eq_sum_card_fiberwise (s := nbhd1 T' G)
            (t := (nbhd1 T' G).image Prod.fst ∪ G.image Prod.fst) (f := Prod.fst)
            (fun p hp => Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    have hper : ∀ a ∈ G.image Prod.fst,
        (G.filter (fun e => e.1 = a)).card + 1 ≤
          2 * ((nbhd1 T' G).filter (fun p => p.1 = a)).card := by
      intro a ha
      let X : Finset V := (G.filter (fun e => e.1 = a)).image Prod.snd
      have hX_card : X.card = (G.filter (fun e => e.1 = a)).card := by
        refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ h => ?_)
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext (h1.trans h2.symm) h
      have hX_sub : X ⊆ strictOut T' a := by
        intro b hb
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨huvG, rfl⟩ := Finset.mem_filter.mp huv
        have hTuv := hG (u, v) huvG
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hTuv.1.symm, hTuv.2⟩
      have hX_ne : X.Nonempty := by
        obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨e.2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heG, rfl⟩, rfl⟩⟩
      have hmin : ∀ v : V, (strictOut T' a).card ≤ (strictOut T' v).card := by
        intro v; rw [hreg'.2 a, hreg'.2 v]
      have hlb := minOutDeg_arcCount_lowerBound hreg'.1 hmin hX_sub hX_ne
      have hY_le : (fwdInNbhd T' a X).card ≤ ((nbhd1 T' G).filter (fun p => p.1 = a)).card := by
        have hsub : (fwdInNbhd T' a X).image (fun c => (a, c)) ⊆
            (nbhd1 T' G).filter (fun p => p.1 = a) := by
          intro p hp
          obtain ⟨c, hcY, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hcIn, b, hbX, hTbc⟩ := Finset.mem_filter.mp hcY
          have hcIn' := (Finset.mem_filter.mp hcIn).2
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hbX
          obtain ⟨huvG, rfl⟩ := Finset.mem_filter.mp huv
          simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hcIn'.1.symm, hcIn'.2, ⟨v, huvG, hTbc⟩⟩, trivial⟩
        calc
          (fwdInNbhd T' a X).card = ((fwdInNbhd T' a X).image (fun c => (a, c))).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
          _ ≤ ((nbhd1 T' G).filter (fun p => p.1 = a)).card := Finset.card_le_card hsub
      rw [hX_card] at hlb
      omega
    have hsum_per := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hGcard,
      ← Finset.mul_sum] at hsum_per
    omega
  refine ⟨hbound1 hreg hF, ?_⟩
  have hreg_tr := regularTournament_transpose hreg
  have hF_tr : ∀ e ∈ F.image Prod.swap, e.1 ≠ e.2 ∧ T.transpose.rel e.1 e.2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpT := hF p hp
    exact ⟨hpT.1.symm, hpT.2⟩
  have h2 := hbound1 hreg_tr hF_tr
  have hcard_F : (F.image Prod.swap).card = F.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hfst_eq : (F.image Prod.swap).image Prod.fst = F.image Prod.snd := by
    ext v; simp
  have hN2_eq : nbhd2 T F = (nbhd1 T.transpose (F.image Prod.swap)).image Prod.swap := by
    ext ⟨c, b⟩
    simp only [nbhd2, nbhd1, ReflRel.transpose, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hcb, hTbc, a, hab, hTca⟩
      exact ⟨b, c, ⟨hcb.symm, hTbc, a, ⟨a, b, hab, rfl, rfl⟩, hTca⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨hxy, hTyx, a, ⟨u, v, huv, rfl, rfl⟩, hTya⟩, rfl, rfl⟩
      exact ⟨hxy.symm, hTyx, u, huv, hTya⟩
  rw [hcard_F, hfst_eq] at h2
  rw [hN2_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  exact h2

open Classical in
/-- **Theorem 4C (`regular_tournament_productBlock_amgm`):**
On any `k`-regular tournament `T`, for every complete arc-block `A × B ⊆ E(T)` with `A, B`
nonempty, letting `Y := {y ∉ A ∪ B | ∃ b ∈ B, ∃ a ∈ A, b → y ∧ y → a}`:
1. `|A| + |B| ≤ 2 * |Y|`, and
2. `2 * (A ×ˢ B).card ≤ (A.card + B.card) * Y.card` (exact AM-GM super-expansion!). -/
theorem regular_tournament_productBlock_amgm {V : Type*} [Fintype V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ T.rel a b) :
    let Y : Finset V :=
      (Finset.univ \ (A ∪ B)).filter (fun y => ∃ b ∈ B, ∃ a ∈ A, T.rel b y ∧ T.rel y a)
    A.card + B.card ≤ 2 * Y.card ∧
      2 * (A ×ˢ B).card ≤ (A.card + B.card) * Y.card := by
  classical
  intro Y
  set R := Finset.univ \ (A ∪ B)
  set Z₁ := (R \ Y).filter (fun z => ∃ b ∈ B, T.rel b z)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (hAB x hxA x hxB).1 rfl
  -- Every `z ∈ Z₁` is beaten by EVERY `a ∈ A`.
  have hA_to_Z₁ : ∀ a ∈ A, ∀ z ∈ Z₁, a ≠ z ∧ T.rel a z := by
    intro a ha z hz
    obtain ⟨hzRY, b, hbB, hbz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzR, hzNotY⟩ := Finset.mem_sdiff.mp hzRY
    have hza : a ≠ z := fun h =>
      (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_left _ (h ▸ ha))
    refine ⟨hza, ?_⟩
    by_contra hnaz
    have hzaT : T.rel z a := (hreg.1 z a hza.symm).mpr hnaz
    exact hzNotY (Finset.mem_filter.mpr ⟨hzR, b, hbB, a, ha, hbz, hzaT⟩)
  -- Out-degrees of `B`: `strictOut T b ⊆ (strictOut T b ∩ B) ∪ Y ∪ Z₁`.
  have hB_out : ∀ b ∈ B, (strictOut T b).card ≤
      (strictOut T b ∩ B).card + Y.card + Z₁.card := by
    intro b hb
    have hsub : strictOut T b ⊆ (strictOut T b ∩ B) ∪ Y ∪ Z₁ := by
      intro w hw
      have hwb := (Finset.mem_filter.mp hw).2
      by_cases hwB : w ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwB⟩))
      · have hwNotA : w ∉ A := fun hwA =>
          ((hreg.1 w b (hAB w hwA b hb).1).mp (hAB w hwA b hb).2) hwb.2
        have hwR : w ∈ R := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ w, by simp [hwNotA, hwB]⟩
        by_cases hwY : w ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwY)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwR, hwY⟩, ⟨b, hb, hwb.2⟩⟩)
    calc
      (strictOut T b).card
          ≤ ((strictOut T b ∩ B) ∪ Y ∪ Z₁).card := Finset.card_le_card hsub
      _ ≤ ((strictOut T b ∩ B) ∪ Y).card + Z₁.card := Finset.card_union_le _ _
      _ ≤ (strictOut T b ∩ B).card + Y.card + Z₁.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hB_ineq : 2 * k + 1 ≤ B.card + 2 * Y.card + 2 * Z₁.card := by
    have hsum := Finset.sum_le_sum hB_out
    have hlhs : ∑ b ∈ B, (strictOut T b).card = B.card * k := by
      calc
        ∑ b ∈ B, (strictOut T b).card = ∑ _b ∈ B, k :=
          Finset.sum_congr rfl (fun b _ => hreg.2 b)
        _ = B.card * k := by simp
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at hsum
    have hint := two_mul_sum_out_in_subset hreg.1 B
    have hm2_pos : 0 < B.card := Finset.card_pos.mpr hB
    have hmul : B.card * (2 * k + 1) ≤ B.card * (B.card + 2 * Y.card + 2 * Z₁.card) := by
      cases hc : B.card with
      | zero => omega
      | succ t =>
        rw [hc] at hint hsum
        simp only [Nat.add_sub_cancel] at hint
        nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hm2_pos
  -- Out-degrees of `A`: `(strictOut T a ∩ A) ∪ B ∪ Z₁ ⊆ strictOut T a` (disjoint!).
  have hA_out : ∀ a ∈ A,
      (strictOut T a ∩ A).card + B.card + Z₁.card ≤ (strictOut T a).card := by
    intro a ha
    have hsub : (strictOut T a ∩ A) ∪ B ∪ Z₁ ⊆ strictOut T a := by
      refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left ?_) ?_
      · intro b hb
        have h := hAB a ha b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, h.1.symm, h.2⟩
      · intro z hz
        have h := hA_to_Z₁ a ha z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.1.symm, h.2⟩
    have hd1 : Disjoint (strictOut T a ∩ A) B :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right hdisjAB
    have hd2 : Disjoint ((strictOut T a ∩ A) ∪ B) Z₁ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).1
      have hwNotAB := (Finset.mem_sdiff.mp hwR).2
      rcases Finset.mem_union.mp hw1 with h | h
      · exact hwNotAB (Finset.mem_union_left _ (Finset.mem_inter.mp h).2)
      · exact hwNotAB (Finset.mem_union_right _ h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard
    exact hcard
  have hA_ineq : A.card + 2 * B.card + 2 * Z₁.card ≤ 2 * k + 1 := by
    have hsum := Finset.sum_le_sum hA_out
    have hrhs : ∑ a ∈ A, (strictOut T a).card = A.card * k := by
      calc
        ∑ a ∈ A, (strictOut T a).card = ∑ _a ∈ A, k :=
          Finset.sum_congr rfl (fun a _ => hreg.2 a)
        _ = A.card * k := by simp
    rw [hrhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at hsum
    have hint := two_mul_sum_out_in_subset hreg.1 A
    have hm1_pos : 0 < A.card := Finset.card_pos.mpr hA
    have hmul : A.card * (A.card + 2 * B.card + 2 * Z₁.card) ≤ A.card * (2 * k + 1) := by
      cases hc : A.card with
      | zero => omega
      | succ t =>
        rw [hc] at hint hsum
        simp only [Nat.add_sub_cancel] at hint
        nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hm1_pos
  have hY_lb : A.card + B.card ≤ 2 * Y.card := by omega
  refine ⟨hY_lb, ?_⟩
  rw [Finset.card_product]
  have hsq : 4 * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
    have hZ : (0 : ℤ) ≤ ((A.card : ℤ) - (B.card : ℤ)) ^ 2 := sq_nonneg _
    have hZ' : (4 : ℤ) * ((A.card : ℤ) * (B.card : ℤ)) ≤
        ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) := by linarith
    exact_mod_cast hZ'
  have hmul : (A.card + B.card) * (A.card + B.card) ≤ (A.card + B.card) * (2 * Y.card) :=
    Nat.mul_le_mul_left _ hY_lb
  have hassoc : (A.card + B.card) * (2 * Y.card) = 2 * ((A.card + B.card) * Y.card) := by ring
  omega



end Section2TournamentClosures



/-! ## Section 3: Self-Dual Supply-Demand Balance, Unconditional SCC-Isolation, & Exact
Transpose-Weight Duality for Three-Shell Concave Payoffs -/

section Section3SelfDualAndTranspose

/-- Set of compatible directed pairs `{(a, b) | a ≠ b ∧ ¬ A b a}` of a reflexive relation `A`. -/
noncomputable def compatPairs {V : Type*} [Fintype V] (A : ReflRel V) : Finset (V × V) :=
  open Classical in (Finset.univ ×ˢ Finset.univ).filter fun e => e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1

/-- Reachability in a reflexive relation `A`: `∃ k, (A^k) u v`. -/
def Reachable {V : Type*} (A : ReflRel V) (u v : V) : Prop :=
  ∃ k : ℕ, (relPow A k).rel u v

/-- A vertex subset `S` is out-closed under `A` (`S A = S`) if no arc leaves `S`. -/
def IsOutClosed {V : Type*} (A : ReflRel V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v : V, A.rel u v → v ∈ S

/-- Membership `p ∈ P_univ(A, w)` in the fractional bilateral transshipment dual cone:
every `z ∈ [0, 1]^{V×V}` has nonpositive `p`-weighted `transshipmentRow` sum. -/
def InTransshipmentDual {V : Type*} [Fintype V] (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) →
    ∑ i : V, p i * transshipmentRow A w z i ≤ 0

/-- Binary transshipment dual condition: every compatible reflexive relation `B` has nonpositive
`p`-weighted `bilateralRow` sum. -/
def BinaryTransshipmentDual {V : Type*} [Fintype V] (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ B : ReflRel V, Compatible A B → ∑ i : V, p i * bilateralRow A B w i ≤ 0

/-- Binary indicator `1_{B°}` of the strict edges of a reflexive relation `B`. -/
noncomputable def indicatorB {V : Type*} (B : ReflRel V) (e : V × V) : ℝ :=
  open Classical in if e.1 ≠ e.2 ∧ B.rel e.1 e.2 then (1 : ℝ) else 0

private lemma indicatorB_mem_Icc {V : Type*} (B : ReflRel V) (e : V × V) :
    0 ≤ indicatorB B e ∧ indicatorB B e ≤ 1 := by
  classical
  simp only [indicatorB]
  split_ifs <;> norm_num

private lemma dite_sup'_indicatorB {V : Type*} (G : Finset (V × V)) (B : ReflRel V) :
    (if h : G.Nonempty then G.sup' h (indicatorB B) else 0) =
      open Classical in if ∃ e ∈ G, e.1 ≠ e.2 ∧ B.rel e.1 e.2 then (1 : ℝ) else 0 := by
  classical
  by_cases h1 : ∃ e ∈ G, e.1 ≠ e.2 ∧ B.rel e.1 e.2
  · obtain ⟨e₀, he₀, hne, hB⟩ := h1
    have hG : G.Nonempty := ⟨e₀, he₀⟩
    rw [dite_eq_left hG, ite_eq_left ⟨e₀, he₀, hne, hB⟩]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hG _ fun e _ => (indicatorB_mem_Icc B e).2
    · have hv : indicatorB B e₀ = 1 := by simp [indicatorB, hne, hB]
      exact hv ▸ Finset.le_sup' (indicatorB B) he₀
  · rw [ite_eq_right h1]
    by_cases hG : G.Nonempty
    · rw [dite_eq_left hG]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hG _ fun e he => ?_
        have hn : ¬ (e.1 ≠ e.2 ∧ B.rel e.1 e.2) := fun h => h1 ⟨e, he, h⟩
        simp [indicatorB, hn]
      · obtain ⟨e₀, he₀⟩ := hG
        exact le_trans (indicatorB_mem_Icc B e₀).1 (Finset.le_sup' (indicatorB B) he₀)
    · rw [dite_eq_right hG]

private lemma bilateralRow_eq_strictOut_sub_symCompDiff' {V : Type*} [Fintype V]
    (A B : ReflRel V) (w : V → ℝ) (i : V) :
    bilateralRow A B w i =
      (∑ j ∈ strictOut B i, w j) -
        ∑ k ∈ (open Classical in Finset.univ.filter fun k => ¬ A.rel i k ∧ (symComp A B).rel i k),
          w k := by
  classical
  simp only [bilateralRow, bilateralMat, strictOut, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [A.refl]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hA : A.rel i j
    · have hC : (symComp A B).rel i j := Or.inl ⟨j, hA, B.refl j⟩
      by_cases hB : B.rel i j <;> simp [hij, hji, hA, hB, hC]
    · by_cases hB : B.rel i j
      · have hC : (symComp A B).rel i j := Or.inr ⟨j, hB, A.refl j⟩
        simp [hij, hji, hA, hB, hC]
      · by_cases hC : (symComp A B).rel i j <;> simp [hij, hji, hA, hB, hC]

/-- Exact binary evaluation bridge: for any reflexive `B` compatible with `A`,
`transshipmentRow A w (indicatorB B) i = bilateralRow A B w i`. -/
theorem transshipmentRow_indicator_eq_bilateralRow {V : Type*} [Fintype V]
    (A B : ReflRel V) (hB : Compatible A B) (w : V → ℝ) (i : V) :
    transshipmentRow A w (indicatorB B) i = bilateralRow A B w i := by
  classical
  rw [bilateralRow_eq_strictOut_sub_symCompDiff']
  simp only [transshipmentRow]
  have hpos :
      ∑ j ∈ compatEdges A i, w j * indicatorB B (i, j) = ∑ j ∈ strictOut B i, w j := by
    simp only [compatEdges, strictOut, indicatorB, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≠ i
    · have hij : i ≠ j := hji.symm
      by_cases hBij : B.rel i j
      · have hnAji : ¬ A.rel j i := fun hAji => hji (hB j i hAji hBij)
        simp [hji, hij, hBij, hnAji]
      · simp [hji, hij, hBij]
    · simp [hji]
  have hneg :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then
            (coveringGamma A i k).sup' h (indicatorB B) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ (symComp A B).rel i k), w k := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hnik : ¬ A.rel i k
    · rw [ite_eq_left hnik, dite_sup'_indicatorB]
      have hiff :
          (∃ e ∈ coveringGamma A i k, e.1 ≠ e.2 ∧ B.rel e.1 e.2) ↔ (symComp A B).rel i k := by
        constructor
        · rintro ⟨⟨a, b⟩, he, _, hBab⟩
          have he' := (mem_coveringGamma A i k (a, b)).mp he
          rcases he'.2.2 with ⟨hAia, rfl⟩ | ⟨rfl, hAbk⟩
          · exact Or.inl ⟨a, hAia, hBab⟩
          · exact Or.inr ⟨b, hBab, hAbk⟩
        · rintro (⟨a, hAia, hBak⟩ | ⟨b, hBib, hAbk⟩)
          · have hak : a ≠ k := by rintro rfl; exact hnik hAia
            have hnAka : ¬ A.rel k a := fun hAka => hak.symm (hB k a hAka hBak)
            exact ⟨(a, k), (mem_coveringGamma A i k (a, k)).mpr ⟨hak, hnAka, Or.inl ⟨hAia, rfl⟩⟩,
              hak, hBak⟩
          · have hib : i ≠ b := by rintro rfl; exact hnik hAbk
            have hnAbi : ¬ A.rel b i := fun hAbi => hib.symm (hB b i hAbi hBib)
            exact ⟨(i, b), (mem_coveringGamma A i k (i, b)).mpr ⟨hib, hnAbi, Or.inr ⟨rfl, hAbk⟩⟩,
              hib, hBib⟩
      by_cases hc : (symComp A B).rel i k
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left ⟨hnik, hc⟩, mul_one]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right (fun h => hc h.2), mul_zero]
    · simp [hnik]
  rw [hpos, hneg]

private lemma inTransshipmentDual_implies_binary {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) (h : InTransshipmentDual A w p) :
    BinaryTransshipmentDual A w p := by
  intro B hB
  have hz := h (indicatorB B) (indicatorB_mem_Icc B)
  have heq :
      ∑ i : V, p i * transshipmentRow A w (indicatorB B) i =
        ∑ i : V, p i * bilateralRow A B w i :=
    Finset.sum_congr rfl fun i _ => by rw [transshipmentRow_indicator_eq_bilateralRow A B hB w i]
  linarith

private lemma inTransshipmentDual_scale_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) {c : ℝ} (hc : 0 < c) :
    InTransshipmentDual A w (fun i => p i / c) ↔ InTransshipmentDual A w p := by
  have hsum : ∀ z : V × V → ℝ,
      ∑ i : V, (p i / c) * transshipmentRow A w z i =
        (∑ i : V, p i * transshipmentRow A w z i) / c := by
    intro z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro h z hz
    have hle := h z hz
    rw [hsum, div_le_iff₀ hc, zero_mul] at hle
    exact hle
  · intro h z hz
    rw [hsum]
    exact div_nonpos_of_nonpos_of_nonneg (h z hz) hc.le

private lemma reachable_refl {V : Type*} (A : ReflRel V) (u : V) : Reachable A u u :=
  ⟨0, rfl⟩

private lemma reachable_trans {V : Type*} (A : ReflRel V) {u v w : V}
    (h1 : Reachable A u v) (h2 : Reachable A v w) : Reachable A u w := by
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [← relPow_add_eq]
  exact ⟨v, hk₁, hk₂⟩

/-- **Self-Dual Supply-Demand Balance (`selfDual_supply_eq_demand`):** for every finite
reflexive relation `A` and weight vector `w`, total compatible demand equals total non-arc
supply identically at `p = w`. -/
theorem selfDual_supply_eq_demand {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) :
    ∑ e ∈ compatPairs A, w e.1 * w e.2 = ∑ ik ∈ nonArcs A, w ik.1 * w ik.2 := by
  classical
  refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
  · intro e
    simp only [compatPairs, nonArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => h (heq ▸ A.refl e.1), h⟩⟩
  · intro e _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring

/-- **Unconditional SCC-Isolation Theorem (Binary Dual Form, `scc_isolation_of_selfDual_binary`):**
For EVERY finite reflexive relation `A` and EVERY strictly positive weight vector `w > 0`, if
`BinaryTransshipmentDual A w w` holds, then:
1. every out-closed subset `S` has zero incoming arcs from `V \ S`;
2. every arc `u → v` has a directed return path `v ↝ u`; and
3. reachability is symmetric (`Reachable A u v ↔ Reachable A v u`). -/
theorem scc_isolation_of_selfDual_binary {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hbin : BinaryTransshipmentDual A w w) :
    (∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v) ∧
      (∀ u v : V, A.rel u v → Reachable A v u) ∧
      (∀ u v : V, Reachable A u v ↔ Reachable A v u) := by
  classical
  have hcut :
      ∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v := by
    intro S hS
    let B : ReflRel V :=
      { rel := fun x y => x = y ∨ (x ∉ S ∧ y ∈ S)
        refl := fun _ => Or.inl rfl }
    have hB_compat : Compatible A B := by
      intro x y hAxy hByx
      rcases hByx with h | ⟨hyS, hxS⟩
      · exact h.symm
      · exact False.elim (hyS (hS x hxS y hAxy))
    have hrow :
        ∀ i : V,
          bilateralRow A B w i =
            if i ∉ S then ∑ k ∈ S.filter (fun k => A.rel i k), w k else 0 := by
      intro i
      rw [bilateralRow_eq_strictOut_sub_symCompDiff']
      by_cases hiS : i ∈ S
      · rw [ite_eq_right (not_not.mpr hiS)]
        have hst : strictOut B i = ∅ := by
          ext j
          rw [mem_strictOut]
          simp only [B, Finset.notMem_empty, iff_false]
          rintro ⟨hji, rfl | ⟨hi, _⟩⟩
          · exact hji rfl
          · exact hi hiS
        have hneg :
            Finset.univ.filter (fun k => ¬ A.rel i k ∧ (symComp A B).rel i k) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hnik, ⟨a, hAia, rfl | ⟨haS, _⟩⟩ | ⟨b, rfl | ⟨hi, _⟩, hAbk⟩⟩
          · exact hnik hAia
          · exact haS (hS i hiS a hAia)
          · exact hnik hAbk
          · exact hi hiS
        simp [hst, hneg]
      · rw [ite_eq_left hiS]
        have hst : strictOut B i = S := by
          ext j
          rw [mem_strictOut]
          constructor
          · rintro ⟨hji, rfl | ⟨_, hjS⟩⟩
            · exact False.elim (hji rfl)
            · exact hjS
          · intro hjS
            exact ⟨fun h => hiS (h ▸ hjS), Or.inr ⟨hiS, hjS⟩⟩
        have hneg :
            Finset.univ.filter (fun k => ¬ A.rel i k ∧ (symComp A B).rel i k) =
            S.filter (fun k => ¬ A.rel i k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hnik, ⟨a, hAia, rfl | ⟨_, hkS⟩⟩ | ⟨b, rfl | ⟨_, hbS⟩, hAbk⟩⟩
            · exact False.elim (hnik hAia)
            · exact ⟨hkS, hnik⟩
            · exact False.elim (hnik hAbk)
            · exact ⟨hS b hbS k hAbk, hnik⟩
          · rintro ⟨hkS, hnik⟩
            exact ⟨hnik, Or.inl ⟨i, A.refl i, Or.inr ⟨hiS, hkS⟩⟩⟩
        rw [hst, hneg]
        have hpart := (Finset.sum_filter_add_sum_filter_not S (fun k => A.rel i k) w).symm
        linarith
    have hsum_le := hbin B hB_compat
    have hsum_eq :
        ∑ i : V, w i * bilateralRow A B w i =
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
            w i * ∑ k ∈ S.filter (fun k => A.rel i k), w k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow i]
      split_ifs <;> ring
    rw [hsum_eq] at hsum_le
    intro u huS v hvS hAuv
    have hterm_pos : 0 < w u * ∑ k ∈ S.filter (fun k => A.rel u k), w k := by
      have hinner_pos : 0 < ∑ k ∈ S.filter (fun k => A.rel u k), w k := by
        have hv_mem : v ∈ S.filter (fun k => A.rel u k) := Finset.mem_filter.mpr ⟨hvS, hAuv⟩
        have hle := Finset.single_le_sum (fun k _ => (hw_pos k).le) hv_mem
        linarith [hw_pos v]
      exact mul_pos (hw_pos u) hinner_pos
    have hall_nonneg :
        ∀ i ∈ Finset.univ.filter (fun i => i ∉ S),
          0 ≤ w i * ∑ k ∈ S.filter (fun k => A.rel i k), w k := by
      intro i _
      exact mul_nonneg (hw_pos i).le (Finset.sum_nonneg fun k _ => (hw_pos k).le)
    have hle := Finset.single_le_sum hall_nonneg
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)
    linarith
  have harc_ret : ∀ u v : V, A.rel u v → Reachable A v u := by
    intro u v hAuv
    let S : Finset V := Finset.univ.filter fun x => Reachable A v x
    have hS : IsOutClosed A S := by
      intro x hxS y hAxy
      have hvx : Reachable A v x := (Finset.mem_filter.mp hxS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        reachable_trans A hvx ⟨1, by rwa [relPow_one_eq]⟩⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachable_refl A v⟩
    by_contra hnot
    have hu_notS : u ∉ S := fun huS => hnot (Finset.mem_filter.mp huS).2
    exact hcut S hS u hu_notS v hvS hAuv
  have hsymm : ∀ u v : V, Reachable A u v ↔ Reachable A v u := by
    have hrev : ∀ k : ℕ, ∀ u v : V, (relPow A k).rel u v → Reachable A v u := by
      intro k
      induction k with
      | zero =>
        intro u v h
        cases h
        exact reachable_refl A u
      | succ k ih =>
        intro u v ⟨x, hux, hxv⟩
        exact reachable_trans A (harc_ret x v hxv) (ih u x hux)
    intro u v
    exact ⟨fun ⟨k, hk⟩ => hrev k u v hk, fun ⟨k, hk⟩ => hrev k v u hk⟩
  exact ⟨hcut, harc_ret, hsymm⟩

/-- **Unconditional SCC-Isolation Theorem (`scc_isolation_of_selfDual_transshipment`):**
For ALL reflexive `A` and ALL strictly positive weights `w > 0`, if `w / W` satisfies self-dual
bilateral transshipment (`InTransshipmentDual A w (fun i => w i / ∑ j, w j)`), then every
out-closed subset `S` has zero incoming arcs from `V \ S`, every arc has a return path, and every
weakly connected component is strongly connected. -/
theorem scc_isolation_of_selfDual_transshipment {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hP : InTransshipmentDual A w (fun i => w i / ∑ j : V, w j)) :
    (∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v) ∧
      (∀ u v : V, A.rel u v → Reachable A v u) ∧
      (∀ u v : V, Reachable A u v ↔ Reachable A v u) := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hW_pos : 0 < ∑ j : V, w j := by
      have hle := Finset.single_le_sum (fun j _ => (hw_pos j).le) (Finset.mem_univ v₀)
      linarith [hw_pos v₀]
    rw [inTransshipmentDual_scale_iff A w w hW_pos] at hP
    exact scc_isolation_of_selfDual_binary A w hw_pos (inTransshipmentDual_implies_binary A w w hP)
  · refine ⟨fun S _ u _ v _ => False.elim (hne ⟨u⟩),
      fun u _ _ => False.elim (hne ⟨u⟩), fun u _ => False.elim (hne ⟨u⟩)⟩

/-! ### Exact Transpose-Weight Duality for Three-Shell Concave Payoffs (`Statement (M)`) -/

/-- Strict distance-1 out-neighborhood `N_i = A°(i)`. -/
noncomputable def shellN {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => j ≠ i ∧ A.rel i j

/-- Strict distance-2 shell `S_i = (A^2)°(i) \ A°(i)`. -/
noncomputable def shellS {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ shellN A i, A.rel u j

/-- Strict distance-3 shell `T_i = (A^3)°(i) \ (A^2)°(i)`. -/
noncomputable def shellT {V : Type*} [Fintype V] (A : ReflRel V) (i : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun k => k ≠ i ∧ k ∉ shellN A i ∧ k ∉ shellS A i ∧ ∃ j ∈ shellS A i, A.rel j k

/-- Two-sided covering `S`-edge set `Γ_{i, k}` for `k ∈ T_i`. -/
noncomputable def shellGamma {V : Type*} [Fintype V] (A : ReflRel V) (i k : V) : Finset (V × V) :=
  open Classical in
  ((shellS A i).filter fun j => A.rel j k).image (fun j => (i, j)) ∪
    ((shellN A i).filter fun j => k ∈ shellS A j).image (fun j => (j, k))

/-- Three-shell concave piecewise-linear fractional row payoff. -/
noncomputable def threeShellPayoff {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ shellN A i, w j) - (∑ j ∈ shellS A i, w j) + (∑ j ∈ shellS A i, w j * z (i, j)) -
    ∑ k ∈ shellT A i,
      w k * (if h : (shellGamma A i k).Nonempty then (shellGamma A i k).sup' h z else 0)

/-- Dual closure of the three-shell concave payoff by row weighting `p`. -/
def ClosesStatementM {V : Type*} [Fintype V] (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) →
    ∑ i : V, p i * threeShellPayoff A w z i ≤ 0

private lemma mem_shellN {V : Type*} [Fintype V] {A : ReflRel V} {i j : V} :
    j ∈ shellN A i ↔ j ≠ i ∧ A.rel i j := by
  classical simp [shellN]

private lemma mem_shellS {V : Type*} [Fintype V] {A : ReflRel V} {i j : V} :
    j ∈ shellS A i ↔ j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ shellN A i, A.rel u j := by
  classical simp [shellS]

private lemma mem_shellT {V : Type*} [Fintype V] {A : ReflRel V} {i k : V} :
    k ∈ shellT A i ↔ k ≠ i ∧ k ∉ shellN A i ∧ k ∉ shellS A i ∧ ∃ j ∈ shellS A i, A.rel j k := by
  classical simp [shellT]

private lemma mem_shellGamma {V : Type*} [Fintype V] {A : ReflRel V} {i k : V} {e : V × V} :
    e ∈ shellGamma A i k ↔
      (∃ j ∈ shellS A i, A.rel j k ∧ (i, j) = e) ∨ (∃ u ∈ shellN A i, k ∈ shellS A u ∧ (u, k) = e) := by
  classical simp [shellGamma, and_assoc]

private lemma noShortReturn3_antisymm {V : Type*} {A : ReflRel V} (h3 : NoShortReturn 3 A)
    {u v : V} (huv : A.rel u v) (hvu : A.rel v u) : u = v :=
  h3 u v huv ⟨u, ⟨v, rfl, hvu⟩, A.refl u⟩

private lemma noShortReturn3_transpose {V : Type*} {A : ReflRel V} (h3 : NoShortReturn 3 A) :
    NoShortReturn 3 A.transpose := by
  intro u v huv hret
  rcases hret with ⟨x, ⟨y, rfl, hxy⟩, hyu⟩
  exact (h3 v u huv ⟨x, ⟨u, rfl, hyu⟩, hxy⟩).symm

private lemma sum_eq_sum_ite_mem {V : Type*} [Fintype V]
    (s : Finset V) (f : V → ℝ) (P : V → Prop) [DecidablePred P]
    (hiff : ∀ x : V, x ∈ s ↔ P x) :
    ∑ x ∈ s, f x = ∑ x : V, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [hiff x]

private lemma sup'_equiv_swap {V : Type*}
    {G₁ G₂ : Finset (V × V)} (hiff : ∀ e : V × V, e ∈ G₁ ↔ e.swap ∈ G₂)
    (z : V × V → ℝ) :
    (if h : G₁.Nonempty then G₁.sup' h z else 0) =
      (if h : G₂.Nonempty then G₂.sup' h (fun e => z e.swap) else 0) := by
  by_cases h1 : G₁.Nonempty
  · obtain ⟨e₀, he₀⟩ := h1
    have h2 : G₂.Nonempty := ⟨e₀.swap, (hiff e₀).mp he₀⟩
    rw [dite_eq_left ⟨e₀, he₀⟩, dite_eq_left h2]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun e he => ?_
      have hswap : e.swap ∈ G₂ := (hiff e).mp he
      have hle : z e.swap.swap ≤ G₂.sup' h2 (fun e' => z e'.swap) :=
        Finset.le_sup' (fun e' => z e'.swap) hswap
      simpa using hle
    · refine Finset.sup'_le _ _ fun e he => ?_
      have hswap : e.swap ∈ G₁ := (hiff e.swap).mpr (by simpa using he)
      exact Finset.le_sup' z hswap
  · have h2 : ¬ G₂.Nonempty := by
      rintro ⟨e, he⟩
      exact h1 ⟨e.swap, (hiff e.swap).mpr (by simpa using he)⟩
    rw [dite_eq_right h1, dite_eq_right h2]

/-- **Exact Shell & Covering-Graph Bijection Under Transpose (`shell_bijection_transpose`):**
For any reflexive relation `A` satisfying `NoShortReturn 3 A`, swapping coordinates identifies
`shellN A ↔ shellN Aᵀ`, `shellS A ↔ shellS Aᵀ`, `shellT A ↔ shellT Aᵀ`, and
`shellGamma A i k ↔ shellGamma Aᵀ k i` for `k ∈ shellT A i`. -/
theorem shell_bijection_transpose {V : Type*} [Fintype V]
    (A : ReflRel V) (h3 : NoShortReturn 3 A) :
    (∀ i j : V, j ∈ shellN A i ↔ i ∈ shellN A.transpose j) ∧
      (∀ i j : V, j ∈ shellS A i ↔ i ∈ shellS A.transpose j) ∧
      (∀ i k : V, k ∈ shellT A i ↔ i ∈ shellT A.transpose k) ∧
      (∀ i k : V, k ∈ shellT A i →
        ∀ e : V × V, e ∈ shellGamma A i k ↔ e.swap ∈ shellGamma A.transpose k i) := by
  have hN : ∀ i j : V, j ∈ shellN A i ↔ i ∈ shellN A.transpose j := by
    intro i j
    rw [mem_shellN, mem_shellN]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  have hS : ∀ i j : V, j ∈ shellS A i ↔ i ∈ shellS A.transpose j := by
    intro i j
    rw [mem_shellS, mem_shellS]
    constructor
    · rintro ⟨hji, hnij, u, huN, huj⟩
      rcases mem_shellN.mp huN with ⟨_, hiu⟩
      have huj_ne : u ≠ j := by rintro rfl; exact hnij hiu
      exact ⟨hji.symm, hnij, u, mem_shellN.mpr ⟨huj_ne, huj⟩, hiu⟩
    · rintro ⟨hij, hnij, u, huN, hiuA⟩
      rcases mem_shellN.mp huN with ⟨_, hujA⟩
      have hui_ne : u ≠ i := by rintro rfl; exact hnij hujA
      exact ⟨hij.symm, hnij, u, mem_shellN.mpr ⟨hui_ne, hiuA⟩, hujA⟩
  have hT_fwd : ∀ (R : ReflRel V), NoShortReturn 3 R →
      ∀ i k : V, k ∈ shellT R i → i ∈ shellT R.transpose k := by
    intro R hR i k hk
    have hNR : ∀ a b : V, b ∈ shellN R a ↔ a ∈ shellN R.transpose b := by
      intro a b
      rw [mem_shellN, mem_shellN]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
    have hSR : ∀ a b : V, b ∈ shellS R a ↔ a ∈ shellS R.transpose b := by
      intro a b
      rw [mem_shellS, mem_shellS]
      constructor
      · rintro ⟨hba, hnab, u, huN, hub⟩
        rcases mem_shellN.mp huN with ⟨_, hau⟩
        have hub_ne : u ≠ b := by rintro rfl; exact hnab hau
        exact ⟨hba.symm, hnab, u, mem_shellN.mpr ⟨hub_ne, hub⟩, hau⟩
      · rintro ⟨hab, hnab, u, huN, hauR⟩
        rcases mem_shellN.mp huN with ⟨_, hubR⟩
        have hua_ne : u ≠ a := by rintro rfl; exact hnab hubR
        exact ⟨hab.symm, hnab, u, mem_shellN.mpr ⟨hua_ne, hauR⟩, hubR⟩
    rcases mem_shellT.mp hk with ⟨hki, hkN, hkS, j, hjS, hjk⟩
    have hiNT : i ∉ shellN R.transpose k := fun h => hkN ((hNR i k).mpr h)
    have hiST : i ∉ shellS R.transpose k := fun h => hkS ((hSR i k).mpr h)
    rcases mem_shellS.mp hjS with ⟨_, hnij, u, huN, huj⟩
    rcases mem_shellN.mp huN with ⟨_, hiu⟩
    have hju_ne : j ≠ u := by rintro rfl; exact hnij hiu
    have hku_ne : k ≠ u := by rintro rfl; exact hju_ne (noShortReturn3_antisymm hR huj hjk).symm
    have hnik : ¬ R.rel i k := fun h => hkN (mem_shellN.mpr ⟨hki, h⟩)
    have hnuk : ¬ R.rel u k := fun h => hkS (mem_shellS.mpr ⟨hki, hnik, u, huN, h⟩)
    have hkSu : k ∈ shellS R u := mem_shellS.mpr ⟨hku_ne, hnuk, j, mem_shellN.mpr ⟨hju_ne, huj⟩, hjk⟩
    exact mem_shellT.mpr ⟨hki.symm, hiNT, hiST, u, (hSR u k).mp hkSu, hiu⟩
  have hT : ∀ i k : V, k ∈ shellT A i ↔ i ∈ shellT A.transpose k :=
    fun i k => ⟨hT_fwd A h3 i k, hT_fwd A.transpose (noShortReturn3_transpose h3) k i⟩
  have hGamma :
      ∀ i k : V, k ∈ shellT A i →
        ∀ e : V × V, e ∈ shellGamma A i k ↔ e.swap ∈ shellGamma A.transpose k i := by
    intro i k hk ⟨a, b⟩
    rw [mem_shellGamma, mem_shellGamma]
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, ReflRel.transpose]
    have hkT' := mem_shellT.mp hk
    constructor
    · rintro (⟨j, hjS, hjk, rfl, rfl⟩ | ⟨u, huN, hkSu, rfl, rfl⟩)
      · right
        have hjk_ne : j ≠ k := by rintro rfl; exact hkT'.2.2.1 hjS
        have hjNk : j ∈ shellN A.transpose k := (hN j k).mp (mem_shellN.mpr ⟨hjk_ne.symm, hjk⟩)
        exact ⟨j, hjNk, (hS i j).mp hjS, rfl, rfl⟩
      · left
        exact ⟨u, (hS u k).mp hkSu, (mem_shellN.mp huN).2, rfl, rfl⟩
    · rintro (⟨u, huSk, hiu, rfl, rfl⟩ | ⟨j, hjNk, hiSj, rfl, rfl⟩)
      · right
        have hkSu : k ∈ shellS A u := (hS u k).mpr huSk
        have hui_ne : u ≠ i := by rintro rfl; exact hkT'.2.2.1 hkSu
        exact ⟨u, mem_shellN.mpr ⟨hui_ne, hiu⟩, hkSu, rfl, rfl⟩
      · left
        exact ⟨j, (hS i j).mpr hiSj, (mem_shellN.mp hjNk).2, rfl, rfl⟩
  exact ⟨hN, hS, hT, hGamma⟩

/-- **Pointwise Transpose-Weight Identity (`statementM_transpose_sum_eq`):**
For every reflexive `A` satisfying `NoShortReturn 3 A`, any weight vectors `w, p`, and any
`z : V × V → ℝ`,
`∑ i, p i * threeShellPayoff A w z i = ∑ i, w i * threeShellPayoff A.transpose p (fun e => z e.swap) i`. -/
theorem statementM_transpose_sum_eq {V : Type*} [Fintype V]
    (A : ReflRel V) (h3 : NoShortReturn 3 A) (w p : V → ℝ) (z : V × V → ℝ) :
    ∑ i : V, p i * threeShellPayoff A w z i =
      ∑ i : V, w i * threeShellPayoff A.transpose p (fun e => z e.swap) i := by
  classical
  obtain ⟨hN, hS, hT, hGamma⟩ := shell_bijection_transpose A h3
  have htermN :
      ∑ i : V, p i * (∑ j ∈ shellN A i, w j) =
        ∑ j : V, w j * (∑ i ∈ shellN A.transpose j, p i) := by
    calc
      ∑ i : V, p i * (∑ j ∈ shellN A i, w j)
          = ∑ i : V, ∑ j : V, if j ∈ shellN A i then p i * w j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellN A i) (fun j => p i * w j)
          (fun j => j ∈ shellN A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ shellN A.transpose j then w j * p i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j ∈ shellN A i
        · rw [ite_eq_left h, ite_eq_left ((hN i j).mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hN i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ shellN A.transpose j, p i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellN A.transpose j) (fun i => w j * p i)
          (fun i => i ∈ shellN A.transpose j) (fun _ => Iff.rfl)]
  have htermS :
      ∑ i : V, p i * (∑ j ∈ shellS A i, w j) =
        ∑ j : V, w j * (∑ i ∈ shellS A.transpose j, p i) := by
    calc
      ∑ i : V, p i * (∑ j ∈ shellS A i, w j)
          = ∑ i : V, ∑ j : V, if j ∈ shellS A i then p i * w j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellS A i) (fun j => p i * w j)
          (fun j => j ∈ shellS A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ shellS A.transpose j then w j * p i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j ∈ shellS A i
        · rw [ite_eq_left h, ite_eq_left ((hS i j).mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hS i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ shellS A.transpose j, p i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellS A.transpose j) (fun i => w j * p i)
          (fun i => i ∈ shellS A.transpose j) (fun _ => Iff.rfl)]
  have htermSz :
      ∑ i : V, p i * (∑ j ∈ shellS A i, w j * z (i, j)) =
        ∑ j : V, w j * (∑ i ∈ shellS A.transpose j, p i * z (j, i).swap) := by
    calc
      ∑ i : V, p i * (∑ j ∈ shellS A i, w j * z (i, j))
          = ∑ i : V, ∑ j : V, if j ∈ shellS A i then p i * (w j * z (i, j)) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellS A i) (fun j => p i * (w j * z (i, j)))
          (fun j => j ∈ shellS A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ shellS A.transpose j then w j * (p i * z (j, i).swap) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : j ∈ shellS A i
        · rw [ite_eq_left h, ite_eq_left ((hS i j).mp h)]
          simp only [Prod.swap_prod_mk]
          ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hS i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ shellS A.transpose j, p i * z (j, i).swap) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellS A.transpose j)
          (fun i => w j * (p i * z (j, i).swap))
          (fun i => i ∈ shellS A.transpose j) (fun _ => Iff.rfl)]
  have htermT :
      ∑ i : V, p i * (∑ k ∈ shellT A i,
          w k * (if h : (shellGamma A i k).Nonempty then (shellGamma A i k).sup' h z else 0)) =
        ∑ k : V, w k * (∑ i ∈ shellT A.transpose k,
          p i * (if h : (shellGamma A.transpose k i).Nonempty then
            (shellGamma A.transpose k i).sup' h (fun e => z e.swap) else 0)) := by
    calc
      ∑ i : V, p i * (∑ k ∈ shellT A i,
          w k * (if h : (shellGamma A i k).Nonempty then (shellGamma A i k).sup' h z else 0))
          = ∑ i : V, ∑ k : V,
              if k ∈ shellT A i then
                p i * (w k * (if h : (shellGamma A i k).Nonempty then
                  (shellGamma A i k).sup' h z else 0))
              else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellT A i)
          (fun k => p i * (w k * (if h : (shellGamma A i k).Nonempty then
            (shellGamma A i k).sup' h z else 0)))
          (fun k => k ∈ shellT A i) (fun _ => Iff.rfl)]
      _ = ∑ k : V, ∑ i : V,
            if i ∈ shellT A.transpose k then
              w k * (p i * (if h : (shellGamma A.transpose k i).Nonempty then
                (shellGamma A.transpose k i).sup' h (fun e => z e.swap) else 0))
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hk : k ∈ shellT A i
        · have hi : i ∈ shellT A.transpose k := (hT i k).mp hk
          rw [ite_eq_left hk, ite_eq_left hi, sup'_equiv_swap (hGamma i k hk) z]
          ring
        · have hi : i ∉ shellT A.transpose k := fun h => hk ((hT i k).mpr h)
          rw [ite_eq_right hk, ite_eq_right hi]
      _ = ∑ k : V, w k * (∑ i ∈ shellT A.transpose k,
            p i * (if h : (shellGamma A.transpose k i).Nonempty then
              (shellGamma A.transpose k i).sup' h (fun e => z e.swap) else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (shellT A.transpose k)
          (fun i => w k * (p i * (if h : (shellGamma A.transpose k i).Nonempty then
            (shellGamma A.transpose k i).sup' h (fun e => z e.swap) else 0)))
          (fun i => i ∈ shellT A.transpose k) (fun _ => Iff.rfl)]
  simp only [threeShellPayoff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- **Exact Transpose-Weight Duality (`statementM_transpose_duality`):**
For any reflexive `A` satisfying `NoShortReturn 3 A` and any weight vectors `w, p`, the
three-shell concave payoff closure condition (and every uniform upper bound `≤ c` over
`[0, 1]^{V×V}`) on `(A, w, p)` is equivalent to that on `(Aᵀ, p, w)`. -/
theorem statementM_transpose_duality {V : Type*} [Fintype V]
    (A : ReflRel V) (h3 : NoShortReturn 3 A) (w p : V → ℝ) :
    (ClosesStatementM A w p ↔ ClosesStatementM A.transpose p w) ∧
      (∀ c : ℝ,
        (∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
          ∑ i : V, p i * threeShellPayoff A w z i ≤ c) ↔
        (∀ z' : V × V → ℝ, (∀ e, 0 ≤ z' e ∧ z' e ≤ 1) →
          ∑ i : V, w i * threeShellPayoff A.transpose p z' i ≤ c)) := by
  have hbound :
      ∀ c : ℝ,
        (∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
          ∑ i : V, p i * threeShellPayoff A w z i ≤ c) ↔
        (∀ z' : V × V → ℝ, (∀ e, 0 ≤ z' e ∧ z' e ≤ 1) →
          ∑ i : V, w i * threeShellPayoff A.transpose p z' i ≤ c) := by
    intro c
    constructor
    · intro h z' hz'
      have hswap := h (fun e => z' e.swap) (fun e => hz' e.swap)
      rw [statementM_transpose_sum_eq A h3 w p (fun e => z' e.swap)] at hswap
      simpa using hswap
    · intro h z hz
      rw [statementM_transpose_sum_eq A h3 w p z]
      exact h (fun e => z e.swap) (fun e => hz e.swap)
  exact ⟨hbound 0, hbound⟩

end Section3SelfDualAndTranspose



/-! ## Section 4: Skew-Cauchy Operator Lyapunov Identity & Rank-1 Regular-Tournament
Sylvester Elimination -/

section Section4SkewCauchyAndSylvester

/-- Strict `0`-`1` adjacency matrix `A°` of a reflexive relation `A` over a ring `K`. -/
noncomputable def strictAdjMat {V K : Type*} [Zero K] [One K] (A : ReflRel V) : Matrix V V K :=
  open Classical in Matrix.of fun u v => if u ≠ v ∧ A.rel u v then (1 : K) else 0

/-- `n`-parameter Skew-Cauchy operator matrix `E_{u, v} = 1_{A°}(u, v) / (α u - α v)`. -/
noncomputable def skewCauchyMat {V K : Type*} [Field K] (A : ReflRel V) (α : V → K) :
    Matrix V V K :=
  open Classical in Matrix.of fun u v => if u ≠ v ∧ A.rel u v then (α u - α v)⁻¹ else 0

/-- Diagonal commutator operator `(commDiag α X)_{a, b} = (α a - α b) * X_{a, b}` (`[D, X]`). -/
def commDiag {V K : Type*} [Ring K] (α : V → K) (X : Matrix V V K) : Matrix V V K :=
  Matrix.of fun a b => (α a - α b) * X a b

/-- Coupled bilateral Sylvester operator `sylvesterOp E F X = E * X + X * F`. -/
def sylvesterOp {V K : Type*} [Fintype V] [Semiring K] (E F X : Matrix V V K) : Matrix V V K :=
  E * X + X * F

/-- Reversed coupled Sylvester projection `(revSylvesterOp E F X)_{a, b} = (E * X + X * F)_{b, a}`
identifying `(b, a) ∈ D_1^T` with `(a, b) ∈ D_1`. -/
def revSylvesterOp {V K : Type*} [Fintype V] [Semiring K] (E F X : Matrix V V K) : Matrix V V K :=
  Matrix.of fun a b => sylvesterOp E F X b a

/-- Support predicate: `X` vanishes outside the strict arc set `D_1(A) = {(u, v) | u ≠ v ∧ A u v}`. -/
def IsArcSupported {V K : Type*} [Zero K] (A : ReflRel V) (X : Matrix V V K) : Prop :=
  ∀ u v : V, ¬ (u ≠ v ∧ A.rel u v) → X u v = 0

/-- Fundamental commutator identity `[D, E] = A°` for the Skew-Cauchy matrix `E`. -/
theorem skewCauchy_commDiag_eq_strictAdjMat {V K : Type*} [Field K]
    (A : ReflRel V) (α : V → K) (hα : ∀ u v : V, u ≠ v → α u ≠ α v) :
    commDiag α (skewCauchyMat A α) = strictAdjMat A := by
  classical
  ext u v
  simp only [commDiag, skewCauchyMat, strictAdjMat, Matrix.of_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (sub_ne_zero.mpr (hα u v h.1))
  · exact mul_zero _

/-- **Skew-Cauchy Operator Lyapunov Identity (`skewCauchy_sylvester_lyapunov_identity`):**
For ANY finite reflexive relation `A`, ANY field `K`, ANY injective parameter vector `α : V → K`
(`∀ u v, u ≠ v → α u ≠ α v`), setting `E = skewCauchyMat A α` and `A° = strictAdjMat A`:
1. *(Unprojected commutator identity):* for every `X : Matrix V V K`,
   `commDiag α (E * X + X * E) = (A° * X + X * A°) + (E * commDiag α X + commDiag α X * E)`;
2. *(Exact Reversal-Projected Lyapunov Identity):* for every `X : Matrix V V K` and all `a b : V`,
   `(α a - α b) * revSylvesterOp E E X a b + revSylvesterOp E E (commDiag α X) a b = - revSylvesterOp A° A° X a b`;
3. *(Kernel Equation & `A(H_3)`-Isotropy):* for every `X` supported on `D_1(A)` satisfying
   `∀ a b, a ≠ b ∧ A.rel a b → revSylvesterOp E E X a b = 0`:
   - `∀ a b, a ≠ b ∧ A.rel a b → revSylvesterOp E E (commDiag α X) a b = - revSylvesterOp A° A° X a b`, and
   - `Matrix.trace (X * (A° * X + X * A°)) = 0`. -/
theorem skewCauchy_sylvester_lyapunov_identity {V K : Type*} [Fintype V] [Field K]
    (A : ReflRel V) (α : V → K) (hα : ∀ u v : V, u ≠ v → α u ≠ α v) :
    let E : Matrix V V K := skewCauchyMat A α
    let A₀ : Matrix V V K := strictAdjMat A
    (∀ X : Matrix V V K,
      commDiag α (sylvesterOp E E X) =
        sylvesterOp A₀ A₀ X + sylvesterOp E E (commDiag α X)) ∧
    (∀ (X : Matrix V V K) (a b : V),
      (α a - α b) * revSylvesterOp E E X a b + revSylvesterOp E E (commDiag α X) a b =
        - revSylvesterOp A₀ A₀ X a b) ∧
    (∀ X : Matrix V V K, IsArcSupported A X →
      (∀ a b : V, a ≠ b ∧ A.rel a b → revSylvesterOp E E X a b = 0) →
      (∀ a b : V, a ≠ b ∧ A.rel a b →
        revSylvesterOp E E (commDiag α X) a b = - revSylvesterOp A₀ A₀ X a b) ∧
      Matrix.trace (X * sylvesterOp A₀ A₀ X) = 0) := by
  dsimp only
  set E : Matrix V V K := skewCauchyMat A α
  set A₀ : Matrix V V K := strictAdjMat A
  have hDE : ∀ u v : V, (α u - α v) * E u v = A₀ u v := fun u v => by
    have h := congrFun (congrFun (skewCauchy_commDiag_eq_strictAdjMat A α hα) u) v
    simpa [commDiag, E, A₀] using h
  have hcomm : ∀ X : Matrix V V K,
      commDiag α (sylvesterOp E E X) =
        sylvesterOp A₀ A₀ X + sylvesterOp E E (commDiag α X) := by
    intro X
    ext u k
    simp only [commDiag, sylvesterOp, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : (α u - α k) * (E u v * X v k) =
        A₀ u v * X v k + E u v * ((α v - α k) * X v k) := by
      rw [← hDE u v]
      ring
    have h2 : (α u - α k) * (X u v * E v k) =
        X u v * A₀ v k + ((α u - α v) * X u v) * E v k := by
      rw [← hDE v k]
      ring
    calc
      (α u - α k) * (E u v * X v k + X u v * E v k)
          = (α u - α k) * (E u v * X v k) + (α u - α k) * (X u v * E v k) := by ring
      _ = (A₀ u v * X v k + E u v * ((α v - α k) * X v k)) +
            (X u v * A₀ v k + ((α u - α v) * X u v) * E v k) := by rw [h1, h2]
      _ = A₀ u v * X v k + X u v * A₀ v k +
            (E u v * ((α v - α k) * X v k) + (α u - α v) * X u v * E v k) := by ring
  have hlyap : ∀ (X : Matrix V V K) (a b : V),
      (α a - α b) * revSylvesterOp E E X a b + revSylvesterOp E E (commDiag α X) a b =
        - revSylvesterOp A₀ A₀ X a b := by
    intro X a b
    have hba := congrFun (congrFun (hcomm X) b) a
    change (α b - α a) * sylvesterOp E E X b a =
      sylvesterOp A₀ A₀ X b a + sylvesterOp E E (commDiag α X) b a at hba
    simp only [revSylvesterOp, Matrix.of_apply]
    rw [eq_neg_iff_add_eq_zero]
    calc
      (α a - α b) * sylvesterOp E E X b a + sylvesterOp E E (commDiag α X) b a +
          sylvesterOp A₀ A₀ X b a
          = (α a - α b) * sylvesterOp E E X b a +
              (sylvesterOp A₀ A₀ X b a + sylvesterOp E E (commDiag α X) b a) := by ring
      _ = (α a - α b) * sylvesterOp E E X b a +
            (α b - α a) * sylvesterOp E E X b a := by rw [← hba]
      _ = 0 := by ring
  refine ⟨hcomm, hlyap, fun X hXsupp hXker => ?_⟩
  have hker_eq : ∀ a b : V, a ≠ b ∧ A.rel a b →
      revSylvesterOp E E (commDiag α X) a b = - revSylvesterOp A₀ A₀ X a b := by
    intro a b hab
    have h := hlyap X a b
    rw [hXker a b hab, mul_zero, zero_add] at h
    exact h
  refine ⟨hker_eq, ?_⟩
  have htr_expand : ∀ M : Matrix V V K,
      Matrix.trace (X * M) = ∑ a : V, ∑ b : V, X a b * M b a := by
    intro M
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have htr_neg : Matrix.trace (X * sylvesterOp A₀ A₀ X) =
      - Matrix.trace (X * sylvesterOp E E (commDiag α X)) := by
    rw [htr_expand, htr_expand, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a ≠ b ∧ A.rel a b
    · have h := hker_eq a b hab
      simp only [revSylvesterOp, Matrix.of_apply] at h
      rw [h]
      ring
    · rw [hXsupp a b hab]
      ring
  have htr_cyc : Matrix.trace (X * sylvesterOp E E (commDiag α X)) =
      Matrix.trace (commDiag α X * sylvesterOp E E X) := by
    simp only [sylvesterOp, mul_add, Matrix.trace_add]
    have h1 : Matrix.trace (X * (E * commDiag α X)) =
        Matrix.trace (commDiag α X * (X * E)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h2 : Matrix.trace (X * (commDiag α X * E)) =
        Matrix.trace (commDiag α X * (E * X)) := by
      rw [Matrix.trace_mul_comm X (commDiag α X * E), Matrix.mul_assoc]
    rw [h1, h2, add_comm]
  have htr_zero : Matrix.trace (commDiag α X * sylvesterOp E E X) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a ≠ b ∧ A.rel a b
    · have h := hXker a b hab
      simp only [revSylvesterOp, Matrix.of_apply] at h
      rw [h, mul_zero]
    · simp [commDiag, hXsupp a b hab]
  rw [htr_neg, htr_cyc, htr_zero, neg_zero]

/-- **Zariski-Open Polynomial Elimination of Rank-1 Sylvester Syzygies on Every Regular Tournament
(`regular_tournament_exists_rankOneFree_sylvester_poly`):**
For EVERY finite `k`-regular tournament `T` and EVERY field `K`, there exists a **nonzero**
multivariate polynomial `P : MvPolynomial (V × V) K` such that for ANY arc-supported operator pair
`(E, F)` on `D_1(T)` whose coordinates satisfy `MvPolynomial.eval E P ≠ 0` and
`MvPolynomial.eval F P ≠ 0`, `ker (revSylvesterOp E F)` contains ZERO nonzero rank-1 arc-supported
matrices `X = Matrix.vecMulVec u₀ v₀`. -/
theorem regular_tournament_exists_rankOneFree_sylvester_poly {V K : Type*} [Fintype V] [Field K]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) :
    ∃ P : MvPolynomial (V × V) K, P ≠ 0 ∧
      ∀ (eVec fVec : V × V → K),
        MvPolynomial.eval eVec P ≠ 0 → MvPolynomial.eval fVec P ≠ 0 →
        let E : Matrix V V K :=
          open Classical in Matrix.of fun u v => if u ≠ v ∧ T.rel u v then eVec (u, v) else 0
        let F : Matrix V V K :=
          open Classical in Matrix.of fun u v => if u ≠ v ∧ T.rel u v then fVec (u, v) else 0
        ∀ (u₀ v₀ : V → K),
          IsArcSupported T (Matrix.vecMulVec u₀ v₀) →
          (∀ a b : V, a ≠ b ∧ T.rel a b → revSylvesterOp E F (Matrix.vecMulVec u₀ v₀) a b = 0) →
          Matrix.vecMulVec u₀ v₀ = 0 := by
  classical
  let Pairs : Finset (Finset V × Finset V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p =>
      p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a ≠ b ∧ T.rel a b
  have hPairPoly :
      ∀ p ∈ Pairs, ∃ Pp : MvPolynomial (V × V) K, Pp ≠ 0 ∧
        ∀ (eVec fVec : V × V → K),
          MvPolynomial.eval eVec Pp ≠ 0 → MvPolynomial.eval fVec Pp ≠ 0 →
          let E : Matrix V V K :=
            Matrix.of fun u v => if u ≠ v ∧ T.rel u v then eVec (u, v) else 0
          let F : Matrix V V K :=
            Matrix.of fun u v => if u ≠ v ∧ T.rel u v then fVec (u, v) else 0
          ∀ (u₀ v₀ : V → K),
            (∀ a : V, u₀ a ≠ 0 ↔ a ∈ p.1) →
            (∀ b : V, v₀ b ≠ 0 ↔ b ∈ p.2) →
            (∀ a b : V, a ≠ b ∧ T.rel a b →
              revSylvesterOp E F (Matrix.vecMulVec u₀ v₀) a b = 0) →
            False := by
    rintro ⟨A, B⟩ hp
    obtain ⟨hAne, hBne, hAB⟩ := (Finset.mem_filter.mp hp).2
    let Y : Finset V :=
      (Finset.univ \ (A ∪ B)).filter fun y => ∃ b ∈ B, ∃ a ∈ A, T.rel b y ∧ T.rel y a
    by_cases hcard : A.card ≤ B.card
    · -- Case 1: `|A| ≤ |B|`, Hall matching `φ : A ↪ Y` with `φ a → a`.
      let t : {a : V // a ∈ A} → Finset V := fun a => Y.filter fun y => T.rel y a.1
      have hhall : ∀ s : Finset {a : V // a ∈ A}, s.card ≤ (s.biUnion t).card := by
        intro s
        by_cases hs : s.Nonempty
        · let A' : Finset V := s.image Subtype.val
          have hA'ne : A'.Nonempty := hs.image _
          have hA'card : A'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
          have hA'sub : A' ⊆ A := fun x hx => by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
            exact a.2
          have hA'B : ∀ a ∈ A', ∀ b ∈ B, a ≠ b ∧ T.rel a b := fun a ha b hb => hAB a (hA'sub ha) b hb
          have hamgm := (regular_tournament_productBlock_amgm hreg hA'ne hBne hA'B).1
          let Y' : Finset V :=
            (Finset.univ \ (A' ∪ B)).filter fun y => ∃ b ∈ B, ∃ a ∈ A', T.rel b y ∧ T.rel y a
          have hY'sub : Y' ⊆ s.biUnion t := by
            intro y hy
            obtain ⟨hyNotA'B, b, hbB, a, haA', hby, hya⟩ := Finset.mem_filter.mp hy
            have hyNotB : y ∉ B := fun hyB =>
              (Finset.mem_sdiff.mp hyNotA'B).2 (Finset.mem_union_right _ hyB)
            have hyNotA : y ∉ A := fun hyA =>
              ((hreg.1 y b (hAB y hyA b hbB).1).mp (hAB y hyA b hbB).2) hby
            have hyY : y ∈ Y := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyNotA, hyNotB]⟩,
                ⟨b, hbB, a, hA'sub haA', hby, hya⟩⟩
            obtain ⟨aSub, haSub_s, rfl⟩ := Finset.mem_image.mp haA'
            exact Finset.mem_biUnion.mpr ⟨aSub, haSub_s, Finset.mem_filter.mpr ⟨hyY, hya⟩⟩
          have hle1 : A'.card ≤ A.card := Finset.card_le_card hA'sub
          have hle2 : Y'.card ≤ (s.biUnion t).card := Finset.card_le_card hY'sub
          change A'.card + B.card ≤ 2 * Y'.card at hamgm
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          simp
      obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
      let Mpoly : Matrix {a : V // a ∈ A} {a : V // a ∈ A} (MvPolynomial (V × V) K) :=
        Matrix.of fun i j =>
          if φ i ≠ j.1 ∧ T.rel (φ i) j.1 then MvPolynomial.X (φ i, j.1) else 0
      refine ⟨Mpoly.det, ?_, ?_⟩
      · let e0 : V × V → K := fun q => if ∃ i : {a : V // a ∈ A}, q = (φ i, i.1) then 1 else 0
        intro h0
        have heval0 : MvPolynomial.eval e0 Mpoly.det = 0 := by rw [h0, map_zero]
        have hmat1 : (MvPolynomial.eval e0).mapMatrix Mpoly = 1 := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
            Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            have hmem := Finset.mem_filter.mp (hφ_mem i)
            have hnotA : φ i ∉ A := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem.1).1).2 (Finset.mem_union_left _ h)
            have hne : φ i ≠ i.1 := fun h => hnotA (h ▸ i.2)
            have hcond : φ i ≠ i.1 ∧ T.rel (φ i) i.1 := ⟨hne, hmem.2⟩
            simp [hcond, e0]
          · simp only [hij, ↓reduceIte]
            split_ifs with h
            · simp [e0]
              exact fun h => hij (hφ_inj h)
            · simp
        have hdet1 : MvPolynomial.eval e0 Mpoly.det = 1 := by
          rw [RingHom.map_det, hmat1, Matrix.det_one]
        exact one_ne_zero (hdet1.symm.trans heval0)
      · intro eVec _ heP _ E F u₀ v₀ hu₀ hv₀ hker
        let ME : Matrix {a : V // a ∈ A} {a : V // a ∈ A} K :=
          Matrix.of fun i j => E (φ i) j.1
        have hME_eq : ME = (MvPolynomial.eval eVec).mapMatrix Mpoly := by
          ext i j
          simp only [ME, E, Mpoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
          split_ifs <;> simp
        have hdet_ne : ME.det ≠ 0 := by
          rw [hME_eq, ← RingHom.map_det]
          exact heP
        have hmul0 : ME *ᵥ (fun j : {a : V // a ∈ A} => u₀ j.1) = 0 := by
          ext i
          have hyY : φ i ∈ Y := (Finset.mem_filter.mp (hφ_mem i)).1
          have hyNotAB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyY).1).2
          have hyNotA : φ i ∉ A := fun h => hyNotAB (Finset.mem_union_left _ h)
          have hyNotB : φ i ∉ B := fun h => hyNotAB (Finset.mem_union_right _ h)
          obtain ⟨b, hbB, _, _, hby, _⟩ := (Finset.mem_filter.mp hyY).2
          have hby_ne : b ≠ φ i := fun h => hyNotB (h ▸ hbB)
          have h0 := hker b (φ i) ⟨hby_ne, hby⟩
          simp only [revSylvesterOp, sylvesterOp, Matrix.of_apply, Matrix.add_apply,
            Matrix.mul_apply, Matrix.vecMulVec_apply] at h0
          have hu_y : u₀ (φ i) = 0 := by
            by_contra hne
            exact hyNotA ((hu₀ (φ i)).mp hne)
          have hvb : v₀ b ≠ 0 := (hv₀ b).mpr hbB
          have hsum2 : ∑ x : V, u₀ (φ i) * v₀ x * F x b = 0 := by
            refine Finset.sum_eq_zero fun x _ => by simp [hu_y]
          rw [hsum2, add_zero] at h0
          have hfac :
              (∑ x : V, E (φ i) x * (u₀ x * v₀ b)) =
                (∑ j : {a : V // a ∈ A}, ME i j * u₀ j.1) * v₀ b := by
            rw [Finset.sum_mul]
            calc
              ∑ x : V, E (φ i) x * (u₀ x * v₀ b)
                  = ∑ x ∈ A, E (φ i) x * (u₀ x * v₀ b) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ A) fun x _ hxA => ?_
                have hux : u₀ x = 0 := by
                  by_contra hne
                  exact hxA ((hu₀ x).mp hne)
                simp [hux]
              _ = ∑ j : {a : V // a ∈ A}, E (φ i) j.1 * (u₀ j.1 * v₀ b) := by
                rw [← Finset.sum_attach A (fun x => E (φ i) x * (u₀ x * v₀ b))]
                rfl
              _ = ∑ j : {a : V // a ∈ A}, ME i j * u₀ j.1 * v₀ b := by
                refine Finset.sum_congr rfl fun j _ => by simp [ME, mul_assoc]
          rw [hfac] at h0
          exact (mul_eq_zero.mp h0).resolve_right hvb
        have hu_zero : (fun j : {a : V // a ∈ A} => u₀ j.1) = 0 := by
          have h1 := congrArg (fun v => ME⁻¹ *ᵥ v) hmul0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ME (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        obtain ⟨a₀, ha₀⟩ := hAne
        exact (hu₀ a₀).mpr ha₀ (congrFun hu_zero ⟨a₀, ha₀⟩)
    · -- Case 2: `|B| < |A|`, symmetric Hall matching `ψ : B ↪ Y` with `b → ψ b`.
      let t : {b : V // b ∈ B} → Finset V := fun b => Y.filter fun y => T.rel b.1 y
      have hhall : ∀ s : Finset {b : V // b ∈ B}, s.card ≤ (s.biUnion t).card := by
        intro s
        by_cases hs : s.Nonempty
        · let B' : Finset V := s.image Subtype.val
          have hB'ne : B'.Nonempty := hs.image _
          have hB'card : B'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
          have hB'sub : B' ⊆ B := fun x hx => by
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
            exact b.2
          have hAB' : ∀ a ∈ A, ∀ b ∈ B', a ≠ b ∧ T.rel a b := fun a ha b hb => hAB a ha b (hB'sub hb)
          have hamgm := (regular_tournament_productBlock_amgm hreg hAne hB'ne hAB').1
          let Y' : Finset V :=
            (Finset.univ \ (A ∪ B')).filter fun y => ∃ b ∈ B', ∃ a ∈ A, T.rel b y ∧ T.rel y a
          have hY'sub : Y' ⊆ s.biUnion t := by
            intro y hy
            obtain ⟨hyNotAB', b, hbB', a, haA, hby, hya⟩ := Finset.mem_filter.mp hy
            have hyNotA : y ∉ A := fun hyA =>
              (Finset.mem_sdiff.mp hyNotAB').2 (Finset.mem_union_left _ hyA)
            have hyNotB : y ∉ B := fun hyB =>
              ((hreg.1 a y (hAB a haA y hyB).1).mp (hAB a haA y hyB).2) hya
            have hyY : y ∈ Y := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyNotA, hyNotB]⟩,
                ⟨b, hB'sub hbB', a, haA, hby, hya⟩⟩
            obtain ⟨bSub, hbSub_s, rfl⟩ := Finset.mem_image.mp hbB'
            exact Finset.mem_biUnion.mpr ⟨bSub, hbSub_s, Finset.mem_filter.mpr ⟨hyY, hby⟩⟩
          have hle1 : B'.card ≤ B.card := Finset.card_le_card hB'sub
          have hle2 : Y'.card ≤ (s.biUnion t).card := Finset.card_le_card hY'sub
          change A.card + B'.card ≤ 2 * Y'.card at hamgm
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          simp
      obtain ⟨ψ, hψ_inj, hψ_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
      let Mpoly : Matrix {b : V // b ∈ B} {b : V // b ∈ B} (MvPolynomial (V × V) K) :=
        Matrix.of fun i j =>
          if j.1 ≠ ψ i ∧ T.rel j.1 (ψ i) then MvPolynomial.X (j.1, ψ i) else 0
      refine ⟨Mpoly.det, ?_, ?_⟩
      · let f0 : V × V → K := fun q => if ∃ i : {b : V // b ∈ B}, q = (i.1, ψ i) then 1 else 0
        intro h0
        have heval0 : MvPolynomial.eval f0 Mpoly.det = 0 := by rw [h0, map_zero]
        have hmat1 : (MvPolynomial.eval f0).mapMatrix Mpoly = 1 := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
            Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            have hmem := Finset.mem_filter.mp (hψ_mem i)
            have hnotB : ψ i ∉ B := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem.1).1).2 (Finset.mem_union_right _ h)
            have hne : i.1 ≠ ψ i := fun h => hnotB (h ▸ i.2)
            have hcond : i.1 ≠ ψ i ∧ T.rel i.1 (ψ i) := ⟨hne, hmem.2⟩
            simp [hcond, f0]
          · simp only [hij, ↓reduceIte]
            split_ifs with h
            · simp [f0]
              exact fun h => hij (hψ_inj h)
            · simp
        have hdet1 : MvPolynomial.eval f0 Mpoly.det = 1 := by
          rw [RingHom.map_det, hmat1, Matrix.det_one]
        exact one_ne_zero (hdet1.symm.trans heval0)
      · intro _ fVec _ hfP E F u₀ v₀ hu₀ hv₀ hker
        let MF : Matrix {b : V // b ∈ B} {b : V // b ∈ B} K :=
          Matrix.of fun i j => F j.1 (ψ i)
        have hMF_eq : MF = (MvPolynomial.eval fVec).mapMatrix Mpoly := by
          ext i j
          simp only [MF, F, Mpoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
          split_ifs <;> simp
        have hdet_ne : MF.det ≠ 0 := by
          rw [hMF_eq, ← RingHom.map_det]
          exact hfP
        have hmul0 : MF *ᵥ (fun j : {b : V // b ∈ B} => v₀ j.1) = 0 := by
          ext i
          have hyY : ψ i ∈ Y := (Finset.mem_filter.mp (hψ_mem i)).1
          have hyNotAB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyY).1).2
          have hyNotA : ψ i ∉ A := fun h => hyNotAB (Finset.mem_union_left _ h)
          have hyNotB : ψ i ∉ B := fun h => hyNotAB (Finset.mem_union_right _ h)
          obtain ⟨_, _, a, haA, _, hya⟩ := (Finset.mem_filter.mp hyY).2
          have hya_ne : ψ i ≠ a := fun h => hyNotA (h ▸ haA)
          have h0 := hker (ψ i) a ⟨hya_ne, hya⟩
          simp only [revSylvesterOp, sylvesterOp, Matrix.of_apply, Matrix.add_apply,
            Matrix.mul_apply, Matrix.vecMulVec_apply] at h0
          have hv_y : v₀ (ψ i) = 0 := by
            by_contra hne
            exact hyNotB ((hv₀ (ψ i)).mp hne)
          have hua : u₀ a ≠ 0 := (hu₀ a).mpr haA
          have hsum1 : ∑ x : V, E a x * (u₀ x * v₀ (ψ i)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => by simp [hv_y]
          rw [hsum1, zero_add] at h0
          have hfac :
              (∑ x : V, u₀ a * v₀ x * F x (ψ i)) =
                u₀ a * ∑ j : {b : V // b ∈ B}, MF i j * v₀ j.1 := by
            rw [Finset.mul_sum]
            calc
              ∑ x : V, u₀ a * v₀ x * F x (ψ i)
                  = ∑ x ∈ B, u₀ a * v₀ x * F x (ψ i) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ B) fun x _ hxB => ?_
                have hvx : v₀ x = 0 := by
                  by_contra hne
                  exact hxB ((hv₀ x).mp hne)
                simp [hvx]
              _ = ∑ j : {b : V // b ∈ B}, u₀ a * v₀ j.1 * F j.1 (ψ i) := by
                rw [← Finset.sum_attach B (fun x => u₀ a * v₀ x * F x (ψ i))]
                rfl
              _ = ∑ j : {b : V // b ∈ B}, u₀ a * (MF i j * v₀ j.1) := by
                refine Finset.sum_congr rfl fun j _ => by simp [MF]; ring
          rw [hfac] at h0
          exact (mul_eq_zero.mp h0).resolve_left hua
        have hv_zero : (fun j : {b : V // b ∈ B} => v₀ j.1) = 0 := by
          have h1 := congrArg (fun v => MF⁻¹ *ᵥ v) hmul0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MF (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        obtain ⟨b₀, hb₀⟩ := hBne
        exact (hv₀ b₀).mpr hb₀ (congrFun hv_zero ⟨b₀, hb₀⟩)
  choose poly hpoly_ne hpoly_elim using hPairPoly
  let Ptotal : MvPolynomial (V × V) K := ∏ p ∈ Pairs.attach, poly p.1 p.2
  refine ⟨Ptotal, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p _ => hpoly_ne p.1 p.2
  · intro eVec fVec heTotal hfTotal E F u₀ v₀ hsupp hker
    by_contra hXne
    have hXex : ∃ a b : V, u₀ a * v₀ b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hXne
      ext a b
      exact hall a b
    obtain ⟨a₀, b₀, hab₀⟩ := hXex
    let A : Finset V := Finset.univ.filter fun a => u₀ a ≠ 0
    let B : Finset V := Finset.univ.filter fun b => v₀ b ≠ 0
    have hAne : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hab₀⟩⟩
    have hBne : B.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hab₀⟩⟩
    have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ T.rel a b := by
      intro a ha b hb
      by_contra hnot
      have h0 := hsupp a b hnot
      simp only [Matrix.vecMulVec_apply] at h0
      exact mul_ne_zero (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h0
    have hpMem : (A, B) ∈ Pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hAne, hBne, hAB⟩
    have heP : MvPolynomial.eval eVec (poly (A, B) hpMem) ≠ 0 := by
      intro h0
      apply heTotal
      simp only [Ptotal, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach Pairs ⟨(A, B), hpMem⟩) h0
    have hfP : MvPolynomial.eval fVec (poly (A, B) hpMem) ≠ 0 := by
      intro h0
      apply hfTotal
      simp only [Ptotal, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach Pairs ⟨(A, B), hpMem⟩) h0
    exact hpoly_elim (A, B) hpMem eVec fVec heP hfP u₀ v₀
      (fun a => by simp [A]) (fun b => by simp [B]) hker

/-- **Unconditional All-`N` Elimination of Rank-1 Sylvester Syzygies on All Regular Tournaments
(`regular_tournament_no_rankOne_sylvester_kernel`):**
For EVERY finite `k`-regular tournament `T` and EVERY infinite field `K`, there exists an
arc-supported operator `E : Matrix V V K` (`IsArcSupported T E`) such that `ker (revSylvesterOp E E)`
contains zero nonzero rank-1 arc-supported matrices `Matrix.vecMulVec u₀ v₀`. -/
theorem regular_tournament_no_rankOne_sylvester_kernel {V K : Type*} [Fintype V] [Field K]
    [Infinite K] {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) :
    ∃ E : Matrix V V K, IsArcSupported T E ∧
      ∀ (u₀ v₀ : V → K),
        IsArcSupported T (Matrix.vecMulVec u₀ v₀) →
        (∀ a b : V, a ≠ b ∧ T.rel a b → revSylvesterOp E E (Matrix.vecMulVec u₀ v₀) a b = 0) →
        Matrix.vecMulVec u₀ v₀ = 0 := by
  classical
  obtain ⟨P, hPne, hPelim⟩ := regular_tournament_exists_rankOneFree_sylvester_poly (K := K) hreg
  have hex : ∃ eVec : V × V → K, MvPolynomial.eval eVec P ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  obtain ⟨eVec, heVec⟩ := hex
  refine ⟨Matrix.of fun u v => if u ≠ v ∧ T.rel u v then eVec (u, v) else 0, ?_, ?_⟩
  · intro u v hnot
    simp [hnot]
  · exact hPelim eVec eVec heVec heVec

end Section4SkewCauchyAndSylvester

end DATG.Core.DirectedModularAndSemicomplete

/-! ## Axiom Verification (`#guard_msgs in #print axioms`) -/

section AxiomChecks

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_implies_asymDomTransshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_implies_asymDomTransshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_transpose_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_transpose_duality

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_implies_qStepExpansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_implies_qStepExpansion

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.medianOrder_interval_asymmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.medianOrder_interval_asymmetry

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.semicomplete_asymDomHallFlowCert_singleVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.semicomplete_asymDomHallFlowCert_singleVertex

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.semicomplete_asymDomTransshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.semicomplete_asymDomTransshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_of_asymOutClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_of_asymOutClosed

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_lexProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomHallFlowCert_lexProduct

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_of_lexProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.asymDomTransshipment_of_lexProduct

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.indepBlowup_preserves_girth' does not depend on any axioms
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.indepBlowup_preserves_girth

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.unweighted_iff_realWeighted_oriented_and_asymDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.unweighted_iff_realWeighted_oriented_and_asymDom

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.esymComp_isModule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.esymComp_isModule

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.esymQuotient_isSemicomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.esymQuotient_isSemicomplete

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.stronglyConnected_quasiTransitive_esym_disconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.stronglyConnected_quasiTransitive_esym_disconnected

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.quasiTransitive_asymDomTransshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.quasiTransitive_asymDomTransshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.maxOutDeg_asym_le_one_asymDomTransshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.maxOutDeg_asym_le_one_asymDomTransshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.maxInDeg_asym_le_one_asymDomTransshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.maxInDeg_asym_le_one_asymDomTransshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.n4_digonSym_polytope_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.n4_digonSym_polytope_disjoint

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.allReflexive_residual_endomorphism_isExtPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.allReflexive_residual_endomorphism_isExtPair

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.minOutDeg_arcCount_lowerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.minOutDeg_arcCount_lowerBound

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.minOutDeg_le_four_singleVertex_T1_transshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.minOutDeg_le_four_singleVertex_T1_transshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.all_unweighted_tournaments_card_le_ten_transshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.all_unweighted_tournaments_card_le_ten_transshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.sinkArcCycle_weighted_transshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.sinkArcCycle_weighted_transshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.locallyTransitive_implies_locallyOutSink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.locallyTransitive_implies_locallyOutSink

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.locallyOutSink_and_locallyTransitive_weighted_transshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.locallyOutSink_and_locallyTransitive_weighted_transshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.fBad_girth_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.fBad_girth_ge_five

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.regular_tournament_fBad_degree_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.regular_tournament_fBad_degree_bounds

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.regular_tournament_productBlock_amgm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.regular_tournament_productBlock_amgm

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.selfDual_supply_eq_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.selfDual_supply_eq_demand

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.scc_isolation_of_selfDual_transshipment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.scc_isolation_of_selfDual_transshipment

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.statementM_transpose_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.statementM_transpose_duality

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.skewCauchy_sylvester_lyapunov_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.skewCauchy_sylvester_lyapunov_identity

/--
info: 'DATG.Core.DirectedModularAndSemicomplete.regular_tournament_no_rankOne_sylvester_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DATG.Core.DirectedModularAndSemicomplete.regular_tournament_no_rankOne_sylvester_kernel

end AxiomChecks

