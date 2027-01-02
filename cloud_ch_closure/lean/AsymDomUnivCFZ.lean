/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# `A_asym`-Dominated Universal Coupled CFZ (`AsymDomUnivCFZ`):
Exact Dual Polytope, Semicomplete / Quasi-Transitive / Degree-1 All-Order Closures,
Universal Independent-Set Blowup, and Sharp `n = 4` Digon-Symmetrization No-Go

This completely self-contained, pure-Mathlib module formalizes all six unrestricted all-order
theorems and exact separations from `W4-M1B-BLUE`:

1. **Section 1 (Core `AsymDomUnivCFZ` & Theorem 1 — Dual, Transpose Duality, All-`q` Bridge):**
   - `AsymDomUnivCFZ.univCFZRow_asymDom_eq`: exact simplified payoff formula with digon
     cancellation (`B_0 = Δ ∪ E_asym(A)`, `C_asym`, `U_asym`).
   - `AsymDomUnivCFZ.univCFZRow_homog` and `AsymDomUnivCFZ.asymDomUnivCFZ_iff_homogCone`:
     positive 1-homogeneity and cone equivalence.
   - `AsymDomUnivCFZ.AsymDomHallFlowCert`,
     `AsymDomUnivCFZ.asymDomHallFlowCert_implies_weighted_sum_le_zero`, and
     `AsymDomUnivCFZ.asymDomHallFlowCert_implies_asymDomUnivCFZ`: zero-LP algebraic sufficiency.
   - `AsymDomUnivCFZ.asymDomHallFlowCert_transpose_duality`: exact transpose-weight duality
     `Nonempty (AsymDomHallFlowCert A w p) ↔ Nonempty (AsymDomHallFlowCert A.transpose p w)`.
   - `AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_alpha`,
     `AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_and_CHq`, and
     `AsymDomUnivCFZ.asymDomUnivCFZ_implies_unweighted_CHq`: all-`q` (`q ≥ 2`) master reduction.

2. **Section 2 (Theorem 2 — FLAGSHIP #1: Unconditional All-Order Semicomplete Closure & One-Sided
   Sharpness):**
   - `AsymDomUnivCFZ.medianOrder_interval_asymmetry`: general weighted median-order interval
     asymmetry lemma with digon cancellation.
   - `AsymDomUnivCFZ.semicomplete_exists_asymCovered_ge_nonneg`,
     `AsymDomUnivCFZ.semicomplete_asymDomHallFlowCert_singleVertex`, and
     `AsymDomUnivCFZ.semicomplete_asymDomUnivCFZ`: unconditional single-vertex `AsymDomUnivCFZ`
     closure for every finite semicomplete reflexive digraph (tournaments + arbitrary digons)
     and every nonnegative weight `w ≥ 0`.
   - `AsymDomUnivCFZ.reflN5_refutes_C1`, `AsymDomUnivCFZ.semiN6_refutes_C1`, and
     `AsymDomUnivCFZ.semiN6_refutes_C2`: exact in-kernel witnesses proving both one-sided halves
     `C_1` and `C_2` fail in the presence of digons.

3. **Section 3 (Theorem 3 — All-Order Structural Reductions & Universal Independent-Set Blowup):**
   - `AsymDomUnivCFZ.asymDomUnivCFZ_of_asymOutClosed` and
     `AsymDomUnivCFZ.asymDomHallFlowCert_lift_of_asymOutClosed`: `A_asym`-out-closed reduction
     and constructive dual certificate lifting (closing sinks, symmetric relations, acyclic
     asymmetric relations, and preorders).
   - `AsymDomUnivCFZ.asymDomHallFlowCert_lexProduct` and
     `AsymDomUnivCFZ.asymDomUnivCFZ_of_lexProduct`: exact lexicographic product certificate
     lifting (prime reduction).
   - `AsymDomUnivCFZ.indepBlowup_univCFZRow_eq`, `AsymDomUnivCFZ.indepBlowup_preserves_girth`,
     and `AsymDomUnivCFZ.unweighted_iff_realWeighted_oriented_and_asymDom`: universal
     independent-set blowup `A[Δ_{w_1}, ..., Δ_{w_n}]` preserving orientedness, girth `> q`,
     bipartiteness, and `z|_{E_asym} ≡ 1`.

4. **Section 4 (Theorem 4 — FLAGSHIP #2: Unconditional All-Order Quasi-Transitive Closure):**
   - Bang-Jensen–Huang modular decomposition (`esymComp_isModule`, `esymQuotient_isSemicomplete`,
     `stronglyConnected_quasiTransitive_esym_disconnected`) combined with Theorems 2 and 3 to
     prove `AsymDomUnivCFZ.quasiTransitive_asymDomHallFlowCert_singleVertex` and
     `AsymDomUnivCFZ.quasiTransitive_asymDomUnivCFZ` for every finite quasi-transitive reflexive
     digraph with arbitrary digons and every `w ≥ 0`.

5. **Section 5 (Theorem 5 — FLAGSHIP #3: Unconditional All-Order `Δ^+(A_asym) ≤ 1` &
   `Δ^-(A_asym) ≤ 1` Closure):**
   - Closed-form single-vertex certificate on cycles with arbitrary chordal digons, yielding
     `AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex`,
     `AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomUnivCFZ`,
     `AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex`, and
     `AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomUnivCFZ`.

6. **Section 6 (Theorem 6 — Atomic Separations, Sharp `n = 4` Digon-Symmetrization Polytope
   No-Go, & All-Reflexive Residual Endomorphism):**
   - `AsymDomUnivCFZ.ce5_asymDomHallFlowCert_v3` and `AsymDomUnivCFZ.ce5_asymDomUnivCFZ`.
   - `AsymDomUnivCFZ.n4_digonSym_polytope_disjoint`: exact in-kernel Farkas proof that on
     `C_4 + (2 → 3)` with `w = ![2, 4, 7, 6]`, `P(A)` contains `e_3` and `P(A')` contains `e_2`,
     yet `P(A) ∩ P(A') = ∅` via `4 * row_A + 7 * row_{A'} = ![1, 3, 2, 2] > 0`.
   - `AsymDomUnivCFZ.allReflexive_residual_endomorphism_isExtPair`: unconditional all-reflexive
     residual endomorphism `(A ∪ R_1 · B_0, (R_2 · A) \ D_2(A)) ∈ Ext(A, B_0)`.
-/

namespace AsymDomUnivCFZ

open Finset
open scoped BigOperators

/-! ## Section 1: Core Definitions, Exact Dual Polytope, Transpose Duality, & All-`q` Bridge -/

section CoreAndTheorem1

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- The transpose (converse) of a reflexive relation. -/
def ReflRel.transpose {V : Type*} (A : ReflRel V) : ReflRel V where
  rel u v := A.rel v u
  refl v := A.refl v

/-- Compatibility of a reflexive relation `B` with `A`: `B` is reflexive and `A ∩ Bᵀ ⊆ Δ`. -/
def IsCompat {V : Type*} (A B : V → V → Prop) : Prop :=
  (∀ v : V, B v v) ∧ ∀ u v : V, A u v → B v u → u = v

/-- The `k`-th relational power `A^k` of a binary relation `A`. -/
def relPow {V : Type*} (A : V → V → Prop) : ℕ → V → V → Prop
  | 0 => Eq
  | k + 1 => fun u v => ∃ x : V, relPow A k u x ∧ A x v

/-- Strict asymmetric part `A_asym(u, v) ↔ A u v ∧ ¬ A v u` of a binary relation `A`. -/
def asymRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  A u v ∧ ¬ A v u

/-- Canonical compatible asymmetric closure `B_0(A) = Δ ∪ E_asym(A)`. -/
def b0Rel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ asymRel A u v

/-- Digon relation `D_2(A) = {(u, v) | u ≠ v ∧ A u v ∧ A v u}`. -/
def digonRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ A u v ∧ A v u

/-- Symmetric non-edge relation `E_sym(A) = {(u, v) | u ≠ v ∧ ¬ A u v ∧ ¬ A v u}`. -/
def esymRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ A u v ∧ ¬ A v u

open Classical in
/-- Strict out-neighborhood `{j | j ≠ i ∧ R i j}` of `i` under relation `R`. -/
noncomputable def strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

open Classical in
/-- Exact distance-`k` shell `N_k(i) = A^k(i) \ A^{k-1}(i)` (with `N_0(i) = {i}`). -/
noncomputable def shell {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (k : ℕ) (i : V) : Finset V :=
  match k with
  | 0 => {i}
  | m + 1 => Finset.univ.filter (fun u => relPow A (m + 1) i u ∧ ¬ relPow A m i u)

open Classical in
/-- Compatible out-neighbors of `i`: `{j | j ≠ i ∧ ¬ A j i}`. -/
noncomputable def compatEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A j i)

open Classical in
/-- Set of non-arcs `{(i, k) | ¬ A i k}` of a relation `A`. -/
noncomputable def nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => ¬ A p.1 p.2)

open Classical in
/-- Two-sided covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)))

open Classical in
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

/-- The unrestricted Universal Coupled CFZ property for `(A, w)`. -/
def UniversalCoupledCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, univCFZRow A w z i ≤ 0

/-- Admissible `A_asym`-dominated fractional test vector: `z ∈ [0, 1]` and
`z ≡ 1` on `E_asym(A)`. -/
def IsAsymDomZ {V : Type*} (A : V → V → Prop) (z : V × V → ℝ) : Prop :=
  (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) ∧ ∀ u v : V, asymRel A u v → z (u, v) = 1

set_option linter.dupNamespace false in
/-- The `A_asym`-dominated Universal Coupled CFZ property for `(A, w)`: every `z ∈ [0, 1]^{V×V}`
satisfying `z|_{E_asym(A)} ≡ 1` has a vertex with nonpositive `univCFZRow` payoff. -/
def AsymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, IsAsymDomZ A z → ∃ i : V, univCFZRow A w z i ≤ 0

open Classical in
/-- Set of asymmetric arcs `E_asym(A) = {(u, v) | A u v ∧ ¬ A v u}`. -/
noncomputable def asymArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => asymRel A e.1 e.2)

open Classical in
/-- Asymmetric out-neighborhood `N^+_asym(i) = {j | A i j ∧ ¬ A j i}` of vertex `i`. -/
noncomputable def asymOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => asymRel A i j)

open Classical in
/-- Asymmetric in-neighborhood `N^-_asym(i) = {j | A j i ∧ ¬ A i j}` of vertex `i`. -/
noncomputable def asymIn {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => asymRel A j i)

open Classical in
/-- Set of symmetric non-edges `E_sym(A) = {(u, v) | u ≠ v ∧ ¬ A u v ∧ ¬ A v u}`. -/
noncomputable def symNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => esymRel A e.1 e.2)

open Classical in
/-- Symmetric non-edge neighbors of vertex `i`: `{j | j ≠ i ∧ ¬ A i j ∧ ¬ A j i}`. -/
noncomputable def symNonEdgesAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => esymRel A i j)

open Classical in
/-- Symmetric covering edge neighborhood `Γ^{sym}_{i, k} = Γ^A_{i, k} ∩ E_sym(A)`. -/
noncomputable def symGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (univGamma A i k).filter (fun e => ¬ A e.1 e.2)

open Classical in
/-- Predicate that non-arc `(i, k)` is covered by at least one asymmetric arc in `Γ^A_{i, k}`. -/
def IsAsymCovered {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Prop :=
  ¬ A i k ∧ ∃ e ∈ univGamma A i k, asymRel A e.1 e.2

open Classical in
/-- Asymmetric-covered non-arcs `C_asym(A) = {(i, k) ∈ N_non(A) | Γ^A_{i, k} ∩ E_asym(A) ≠ ∅}`. -/
noncomputable def asymCoveredNonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (nonArcs A).filter (fun ik => ∃ e ∈ univGamma A ik.1 ik.2, asymRel A e.1 e.2)

open Classical in
/-- Asymmetric-covered non-arcs out of vertex `i`: `C_asym(i)`. -/
noncomputable def asymCoveredAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun k => IsAsymCovered A i k)

open Classical in
/-- Asymmetric-uncovered non-arcs `U_asym(A) = N_non(A) \ C_asym(A)`. -/
noncomputable def asymUncoveredNonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (nonArcs A).filter (fun ik => ¬ ∃ e ∈ univGamma A ik.1 ik.2, asymRel A e.1 e.2)

open Classical in
/-- Asymmetric-uncovered non-arcs out of vertex `i`: `U_asym(i)`. -/
noncomputable def asymUncoveredAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun k => ¬ A i k ∧ ¬ ∃ e ∈ univGamma A i k, asymRel A e.1 e.2)

/-- Exact dual certificate `AsymDomHallFlowCert(A, w, p) = (f, u)` with `(S_sym)`, `(D_sym)`,
and Global Asymmetric-Pool Balance `(Pool)`. -/
structure AsymDomHallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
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
  supply_sym_le : ∀ i k : V, (i, k) ∈ asymUncoveredNonArcs A.rel →
    ∑ e ∈ symGamma A.rel i k, f (i, k) e ≤ p i * w k
  /-- `(D_sym)` — Demand plus overflow satisfaction at every symmetric non-edge `(a, b) ∈ E_sym`. -/
  demand_sym_ge : ∀ a b : V, (a, b) ∈ symNonEdges A.rel →
    p a * w b ≤ u (a, b) +
      ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2),
        f ik (a, b)
  /-- `(Pool)` — Global asymmetric-pool balance. -/
  pool_le :
    (∑ e ∈ asymArcs A.rel, p e.1 * w e.2) + (∑ e ∈ symNonEdges A.rel, u e) ≤
      ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2

private lemma mem_compatEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i j : V) :
    j ∈ compatEdges A i ↔ j ≠ i ∧ ¬ A j i := by
  simp [compatEdges]

private lemma mem_nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (ik : V × V) :
    ik ∈ nonArcs A ↔ ¬ A ik.1 ik.2 := by
  simp [nonArcs]

private lemma mem_univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) (e : V × V) :
    e ∈ univGamma A i k ↔
      e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)) := by
  simp [univGamma]

private lemma mem_asymArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (e : V × V) :
    e ∈ asymArcs A ↔ asymRel A e.1 e.2 := by
  simp [asymArcs]

private lemma mem_asymOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i j : V) :
    j ∈ asymOut A i ↔ asymRel A i j := by
  simp [asymOut]

private lemma mem_asymIn {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i j : V) :
    j ∈ asymIn A i ↔ asymRel A j i := by
  simp [asymIn]

private lemma mem_symNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (e : V × V) :
    e ∈ symNonEdges A ↔ esymRel A e.1 e.2 := by
  simp [symNonEdges]

private lemma mem_symNonEdgesAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i j : V) :
    j ∈ symNonEdgesAt A i ↔ esymRel A i j := by
  simp [symNonEdgesAt]

private lemma mem_symGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) (e : V × V) :
    e ∈ symGamma A i k ↔ e ∈ univGamma A i k ∧ ¬ A e.1 e.2 := by
  simp [symGamma]

private lemma mem_asymCoveredNonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (ik : V × V) :
    ik ∈ asymCoveredNonArcs A ↔
      ¬ A ik.1 ik.2 ∧ ∃ e ∈ univGamma A ik.1 ik.2, asymRel A e.1 e.2 := by
  simp [asymCoveredNonArcs, mem_nonArcs]

private lemma mem_asymCoveredAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) :
    k ∈ asymCoveredAt A i ↔ IsAsymCovered A i k := by
  simp [asymCoveredAt]

private lemma mem_asymUncoveredNonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (ik : V × V) :
    ik ∈ asymUncoveredNonArcs A ↔
      ¬ A ik.1 ik.2 ∧ ¬ ∃ e ∈ univGamma A ik.1 ik.2, asymRel A e.1 e.2 := by
  simp [asymUncoveredNonArcs, mem_nonArcs]

private lemma mem_asymUncoveredAt {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) :
    k ∈ asymUncoveredAt A i ↔
      ¬ A i k ∧ ¬ ∃ e ∈ univGamma A i k, asymRel A e.1 e.2 := by
  simp [asymUncoveredAt]

/-- Exact relational characterization of `C_asym`: `(i, k)` is asymmetric-covered iff
`(i, k) ∈ ((A · B_0) ∪ (B_0 · A)) \ A` where `B_0 = Δ ∪ E_asym(A)`. -/
theorem isAsymCovered_iff_b0 {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) :
    IsAsymCovered A.rel i k ↔
      ¬ A.rel i k ∧
        ((∃ x : V, A.rel i x ∧ b0Rel A.rel x k) ∨ (∃ x : V, b0Rel A.rel i x ∧ A.rel x k)) := by
  classical
  constructor
  · rintro ⟨hnik, ⟨a, b⟩, he, hab⟩
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
    refine ⟨hnik, ?_⟩
    rcases he.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨a, h1, Or.inr hab⟩
    · exact Or.inr ⟨b, Or.inr hab, h2⟩
  · rintro ⟨hnik, ⟨x, hix, hxk⟩ | ⟨x, hix, hxk⟩⟩
    · rcases hxk with rfl | hxk_asym
      · exact False.elim (hnik hix)
      · refine ⟨hnik, (x, k), ?_, hxk_asym⟩
        have hxk_ne : x ≠ k := fun h => hxk_asym.2 (h ▸ A.refl k)
        simp [univGamma, hxk_ne, hxk_asym.2, hix]
    · rcases hix with rfl | hix_asym
      · exact False.elim (hnik hxk)
      · refine ⟨hnik, (i, x), ?_, hix_asym⟩
        have hix_ne : i ≠ x := fun h => hix_asym.2 (h ▸ A.refl i)
        simp [univGamma, hix_ne, hix_asym.2, hxk]

private lemma sup'_mul_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (z : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun e => c * z e) = c * s.sup' hs z := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ (fun e he => ?_)
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' z he) hc
  · obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_mem_eq_sup' hs z
    rw [hmax]
    exact Finset.le_sup' (fun e => c * z e) he₀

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

private lemma symGamma_eq_univGamma_of_uncovered {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) {i k : V} (hunc : ¬ ∃ e ∈ univGamma A i k, asymRel A e.1 e.2) :
    symGamma A i k = univGamma A i k := by
  classical
  ext e
  simp only [symGamma, Finset.mem_filter, and_iff_left_iff_imp]
  intro he hAe
  have hrev : ¬ A e.2 e.1 := (Finset.mem_filter.mp he).2.2.1
  exact hunc ⟨e, he, hAe, hrev⟩

/-- **Theorem 1 (Lemma 1.1 — Exact Simplified Payoff Formula, `univCFZRow_asymDom_eq`):**
For every reflexive `A`, every `w : V → ℝ`, and every `z` with `IsAsymDomZ A.rel z`, digons
cancel identically and `univCFZRow` simplifies to the exact `C_asym / U_asym / E_sym` form. -/
theorem univCFZRow_asymDom_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) {z : V × V → ℝ} (hz : IsAsymDomZ A.rel z) (i : V) :
    univCFZRow A.rel w z i =
      (∑ j ∈ asymOut A.rel i, w j) - (∑ k ∈ asymCoveredAt A.rel i, w k) +
      (∑ j ∈ symNonEdgesAt A.rel i, w j * z (i, j)) -
      ∑ k ∈ asymUncoveredAt A.rel i,
        w k * (if h : (symGamma A.rel i k).Nonempty then (symGamma A.rel i k).sup' h z else 0) := by
  classical
  have hpos :
      ∑ j ∈ compatEdges A.rel i, w j * z (i, j) =
        (∑ j ∈ asymOut A.rel i, w j) + ∑ j ∈ symNonEdgesAt A.rel i, w j * z (i, j) := by
    have hsplit :
        ∑ j ∈ compatEdges A.rel i, w j * z (i, j) =
          (∑ j ∈ (compatEdges A.rel i).filter (fun j => A.rel i j), w j * z (i, j)) +
            ∑ j ∈ (compatEdges A.rel i).filter (fun j => ¬ A.rel i j), w j * z (i, j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · have heq : (compatEdges A.rel i).filter (fun j => A.rel i j) = asymOut A.rel i := by
        ext j
        simp only [Finset.mem_filter, mem_compatEdges, mem_asymOut, asymRel]
        constructor
        · rintro ⟨⟨_, hnji⟩, hij⟩
          exact ⟨hij, hnji⟩
        · rintro ⟨hij, hnji⟩
          exact ⟨⟨fun h => hnji (h ▸ A.refl i), hnji⟩, hij⟩
      rw [heq]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hasym : asymRel A.rel i j := (mem_asymOut A.rel i j).mp hj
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
          w k * (if h : (univGamma A.rel i k).Nonempty then (univGamma A.rel i k).sup' h z else 0) =
        (∑ k ∈ asymCoveredAt A.rel i, w k) +
          ∑ k ∈ asymUncoveredAt A.rel i,
            w k * (if h : (symGamma A.rel i k).Nonempty then
              (symGamma A.rel i k).sup' h z else 0) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k => ¬ A.rel i k))
      (fun k => ∃ e ∈ univGamma A.rel i k, asymRel A.rel e.1 e.2)
      (fun k => w k * (if h : (univGamma A.rel i k).Nonempty then
        (univGamma A.rel i k).sup' h z else 0))).symm
    rw [hsplit]
    congr 1
    · have heq :
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter
            (fun k => ∃ e ∈ univGamma A.rel i k, asymRel A.rel e.1 e.2) =
          asymCoveredAt A.rel i := by
        ext k
        simp [asymCoveredAt, IsAsymCovered]
      rw [heq]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      obtain ⟨_, e₀, he₀, hasym⟩ := (Finset.mem_filter.mp hk).2
      have hne : (univGamma A.rel i k).Nonempty := ⟨e₀, he₀⟩
      have hsup_eq : (univGamma A.rel i k).sup' hne z = 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le hne _ (fun e _ => (hz.1 e).2)
        · rw [← hz.2 e₀.1 e₀.2 hasym]
          exact Finset.le_sup' z he₀
      rw [dite_eq_left hne, hsup_eq, mul_one]
    · have heq :
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter
            (fun k => ¬ ∃ e ∈ univGamma A.rel i k, asymRel A.rel e.1 e.2) =
          asymUncoveredAt A.rel i := by
        ext k
        simp [asymUncoveredAt]
      rw [heq]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hunc := (Finset.mem_filter.mp hk).2.2
      rw [symGamma_eq_univGamma_of_uncovered A.rel hunc]
  simp only [univCFZRow]
  rw [hpos, hneg]
  ring

/-- **Positive 1-Homogeneity (`univCFZRow_homog`):** scaling `z` by any `c ≥ 0` scales
`univCFZRow` by `c`. -/
theorem univCFZRow_homog {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V)
    {c : ℝ} (hc : 0 ≤ c) :
    univCFZRow A w (fun e => c * z e) i = c * univCFZRow A w z i := by
  classical
  simp only [univCFZRow]
  have h1 :
      ∑ j ∈ compatEdges A i, w j * (c * z (i, j)) =
        c * ∑ j ∈ compatEdges A i, w j * z (i, j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have h2 :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then
            (univGamma A i k).sup' h (fun e => c * z e) else 0) =
        c * ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then
            (univGamma A i k).sup' h z else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hne : (univGamma A i k).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne, sup'_mul_const hne z hc]
      ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      ring
  rw [h1, h2]
  ring

private lemma univCFZRow_congr_compat {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) {z₁ z₂ : V × V → ℝ}
    (heq : ∀ e : V × V, e.1 ≠ e.2 → ¬ A e.2 e.1 → z₁ e = z₂ e) (i : V) :
    univCFZRow A w z₁ i = univCFZRow A w z₂ i := by
  classical
  simp only [univCFZRow]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    obtain ⟨hji, hnji⟩ := (Finset.mem_filter.mp hj).2
    rw [heq (i, j) hji.symm hnji]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    by_cases hne : (univGamma A i k).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
      refine Finset.sup'_congr hne rfl (fun e he => ?_)
      obtain ⟨hne_e, hrev, _⟩ := (Finset.mem_filter.mp he).2
      exact heq e hne_e hrev
    · rw [dite_eq_right hne, dite_eq_right hne]

/-- **Theorem 1 (Lemma 1.2 — 1-Homogeneous Cone Equivalence, `asymDomUnivCFZ_iff_homogCone`):**
`AsymDomUnivCFZ` holds iff every nonnegative `z` that is constant `M ≥ 0` on `E_asym(A)` and
bounded by `M` on `E_sym(A)` has a vertex with `univCFZRow ≤ 0`. -/
theorem asymDomUnivCFZ_iff_homogCone {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) :
    AsymDomUnivCFZ A.rel w ↔
      ∀ (z : V × V → ℝ) (M : ℝ), 0 ≤ M → (∀ e : V × V, 0 ≤ z e) →
        (∀ u v : V, asymRel A.rel u v → z (u, v) = M) →
        (∀ e ∈ symNonEdges A.rel, z e ≤ M) →
        ∃ i : V, univCFZRow A.rel w z i ≤ 0 := by
  classical
  constructor
  · intro hA z M hM hz_nn hz_asym hz_sym
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · refine ⟨Classical.arbitrary V, ?_⟩
      have hzero : ∀ e : V × V, e.1 ≠ e.2 → ¬ A.rel e.2 e.1 → z e = 0 := by
        intro e hne hrev
        by_cases hfwd : A.rel e.1 e.2
        · exact hz_asym e.1 e.2 ⟨hfwd, hrev⟩
        · have hmem : e ∈ symNonEdges A.rel := (mem_symNonEdges A.rel e).mpr ⟨hne, hfwd, hrev⟩
          exact le_antisymm (hz_sym e hmem) (hz_nn e)
      rw [univCFZRow_congr_compat A.rel w hzero]
      have h0 : univCFZRow A.rel w (fun _ => (0 : ℝ)) (Classical.arbitrary V) = 0 := by
        have h := univCFZRow_homog A.rel w (fun _ => (0 : ℝ)) (Classical.arbitrary V) le_rfl
        simpa using h
      rw [h0]
    · let z' : V × V → ℝ := fun e => min (z e / M) 1
      have hz' : IsAsymDomZ A.rel z' := by
        refine ⟨fun e => ⟨le_min (div_nonneg (hz_nn e) hM_pos.le) zero_le_one, min_le_right _ _⟩,
          fun u v huv => ?_⟩
        simp only [z', hz_asym u v huv, div_self hM_pos.ne', min_self]
      obtain ⟨i, hi⟩ := hA z' hz'
      refine ⟨i, ?_⟩
      have hmatch : ∀ e : V × V, e.1 ≠ e.2 → ¬ A.rel e.2 e.1 → z e = M * z' e := by
        intro e hne hrev
        by_cases hfwd : A.rel e.1 e.2
        · rw [hz_asym e.1 e.2 ⟨hfwd, hrev⟩, hz'.2 e.1 e.2 ⟨hfwd, hrev⟩, mul_one]
        · have hmem : e ∈ symNonEdges A.rel := (mem_symNonEdges A.rel e).mpr ⟨hne, hfwd, hrev⟩
          have hdiv_le : z e / M ≤ 1 := (div_le_one hM_pos).mpr (hz_sym e hmem)
          simp only [z', min_eq_left hdiv_le]
          exact (mul_div_cancel₀ (z e) hM_pos.ne').symm
      rw [univCFZRow_congr_compat A.rel w hmatch, univCFZRow_homog A.rel w z' i hM_pos.le]
      exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le hi
  · intro hcone z hz
    exact hcone z 1 zero_le_one (fun e => (hz.1 e).1) hz.2 (fun e _ => (hz.1 e).2)

/-- **Theorem 1.3 (Zero-LP Algebraic Sufficiency, Weighted Sum Form):**
For any `AsymDomHallFlowCert A w p` and any admissible `z` (`IsAsymDomZ A.rel z`), the
`p`-weighted sum of `univCFZRow` is `≤ 0`. -/
theorem asymDomHallFlowCert_implies_weighted_sum_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (cert : AsymDomHallFlowCert A w p)
    {z : V × V → ℝ} (hz : IsAsymDomZ A.rel z) :
    ∑ i : V, p i * univCFZRow A.rel w z i ≤ 0 := by
  classical
  let M : V → V → ℝ := fun i k =>
    if h : (symGamma A.rel i k).Nonempty then (symGamma A.rel i k).sup' h z else 0
  have h_expand :
      ∑ i : V, p i * univCFZRow A.rel w z i =
        (∑ e ∈ asymArcs A.rel, p e.1 * w e.2) -
        (∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2) +
        (∑ e ∈ symNonEdges A.rel, (p e.1 * w e.2) * z e) -
        (∑ ik ∈ asymUncoveredNonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2) := by
    have h1 :
        ∑ i : V, p i * (∑ j ∈ asymOut A.rel i, w j) = ∑ e ∈ asymArcs A.rel, p e.1 * w e.2 := by
      calc
        ∑ i : V, p i * (∑ j ∈ asymOut A.rel i, w j)
            = ∑ i : V, ∑ j : V, if asymRel A.rel i j then p i * w j else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymOut, Finset.sum_filter]
        _ = ∑ e ∈ asymArcs A.rel, p e.1 * w e.2 := by
          rw [asymArcs, Finset.sum_filter, Finset.sum_product]
    have h2 :
        ∑ i : V, p i * (∑ k ∈ asymCoveredAt A.rel i, w k) =
          ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2 := by
      calc
        ∑ i : V, p i * (∑ k ∈ asymCoveredAt A.rel i, w k)
            = ∑ i : V, ∑ k : V, if IsAsymCovered A.rel i k then p i * w k else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymCoveredAt, Finset.sum_filter]
        _ = ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2 := by
          rw [asymCoveredNonArcs, nonArcs, Finset.filter_filter, Finset.sum_filter,
            Finset.sum_product]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          by_cases h : IsAsymCovered A.rel i k <;> simp [IsAsymCovered] at h ⊢
    have h3 :
        ∑ i : V, p i * (∑ j ∈ symNonEdgesAt A.rel i, w j * z (i, j)) =
          ∑ e ∈ symNonEdges A.rel, (p e.1 * w e.2) * z e := by
      calc
        ∑ i : V, p i * (∑ j ∈ symNonEdgesAt A.rel i, w j * z (i, j))
            = ∑ i : V, ∑ j : V, if esymRel A.rel i j then (p i * w j) * z (i, j) else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, symNonEdgesAt, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
        _ = ∑ e ∈ symNonEdges A.rel, (p e.1 * w e.2) * z e := by
          rw [symNonEdges, Finset.sum_filter, Finset.sum_product]
    have h4 :
        ∑ i : V, p i * (∑ k ∈ asymUncoveredAt A.rel i, w k * M i k) =
          ∑ ik ∈ asymUncoveredNonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
      calc
        ∑ i : V, p i * (∑ k ∈ asymUncoveredAt A.rel i, w k * M i k)
            = ∑ i : V, ∑ k : V,
                if ¬ A.rel i k ∧ ¬ ∃ e ∈ univGamma A.rel i k, asymRel A.rel e.1 e.2 then
                  (p i * w k) * M i k
                else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, asymUncoveredAt, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
        _ = ∑ ik ∈ asymUncoveredNonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
          rw [asymUncoveredNonArcs, nonArcs, Finset.filter_filter, Finset.sum_filter,
            Finset.sum_product]
    have hrow :
        ∑ i : V, p i * univCFZRow A.rel w z i =
          (∑ i : V, p i * (∑ j ∈ asymOut A.rel i, w j)) -
          (∑ i : V, p i * (∑ k ∈ asymCoveredAt A.rel i, w k)) +
          (∑ i : V, p i * (∑ j ∈ symNonEdgesAt A.rel i, w j * z (i, j))) -
          (∑ i : V, p i * (∑ k ∈ asymUncoveredAt A.rel i, w k * M i k)) := by
      simp only [univCFZRow_asymDom_eq A w hz, M, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [hrow, h1, h2, h3, h4]
  have h_dem :
      ∑ e ∈ symNonEdges A.rel, (p e.1 * w e.2) * z e ≤
        (∑ e ∈ symNonEdges A.rel, cert.u e) +
          ∑ ik ∈ asymUncoveredNonArcs A.rel, ∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
    calc
      ∑ e ∈ symNonEdges A.rel, (p e.1 * w e.2) * z e
          ≤ ∑ e ∈ symNonEdges A.rel,
              (cert.u e +
                ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter (fun ik => e ∈ symGamma A.rel ik.1 ik.2),
                  cert.f ik e) * z e := by
        refine Finset.sum_le_sum (fun e he => ?_)
        exact mul_le_mul_of_nonneg_right (cert.demand_sym_ge e.1 e.2 he) (hz.1 e).1
      _ = (∑ e ∈ symNonEdges A.rel, cert.u e * z e) +
            ∑ e ∈ symNonEdges A.rel,
              ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter (fun ik => e ∈ symGamma A.rel ik.1 ik.2),
                cert.f ik e * z e := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (∑ e ∈ symNonEdges A.rel, cert.u e) +
            ∑ e ∈ symNonEdges A.rel,
              ∑ ik ∈ asymUncoveredNonArcs A.rel,
                if e ∈ symGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum (fun e _ => ?_)
          simpa using mul_le_mul_of_nonneg_left (hz.1 e).2 (cert.u_nonneg e)
        · refine le_of_eq (Finset.sum_congr rfl (fun e _ => Finset.sum_filter _ _))
      _ = (∑ e ∈ symNonEdges A.rel, cert.u e) +
            ∑ ik ∈ asymUncoveredNonArcs A.rel,
              ∑ e ∈ symNonEdges A.rel,
                if e ∈ symGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := by
        rw [Finset.sum_comm]
      _ = (∑ e ∈ symNonEdges A.rel, cert.u e) +
            ∑ ik ∈ asymUncoveredNonArcs A.rel,
              ∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
        congr 1
        refine Finset.sum_congr rfl (fun ik _ => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, mem_symNonEdges, mem_symGamma, mem_univGamma, esymRel]
        tauto
  have h_sup :
      ∑ ik ∈ asymUncoveredNonArcs A.rel, ∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e * z e ≤
        ∑ ik ∈ asymUncoveredNonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    refine Finset.sum_le_sum (fun ik hik => ?_)
    calc
      ∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e * z e
          ≤ ∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e * M ik.1 ik.2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        exact mul_le_mul_of_nonneg_left (le_dite_sup' he) (cert.f_nonneg ik e)
      _ = (∑ e ∈ symGamma A.rel ik.1 ik.2, cert.f ik e) * M ik.1 ik.2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (p ik.1 * w ik.2) * M ik.1 ik.2 :=
        mul_le_mul_of_nonneg_right (cert.supply_sym_le ik.1 ik.2 hik)
          (nonneg_dite_sup' (fun e => (hz.1 e).1))
  have hpool := cert.pool_le
  linarith

/-- **Theorem 1.3 (`asymDomHallFlowCert_implies_asymDomUnivCFZ`):**
Any `AsymDomHallFlowCert A w p` with `p ≥ 0` and `∑ i, p i > 0` certifies
`AsymDomUnivCFZ A.rel w`. -/
theorem asymDomHallFlowCert_implies_asymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ)
    (hp : ∀ i : V, 0 ≤ p i) (hp_pos : 0 < ∑ i : V, p i)
    (cert : AsymDomHallFlowCert A w p) :
    AsymDomUnivCFZ A.rel w := by
  intro z hz
  have hsum : ∑ i : V, p i * univCFZRow A.rel w z i ≤ 0 :=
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
  have hterm : 0 < p i₀ * univCFZRow A.rel w z i₀ := mul_pos hi₀ (h i₀)
  have hle : p i₀ * univCFZRow A.rel w z i₀ ≤ ∑ i : V, p i * univCFZRow A.rel w z i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i) (h i).le) (Finset.mem_univ i₀)
  linarith

/-! ### Theorem 1.4: Exact Transpose-Weight Duality -/

private lemma mem_univGamma_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ univGamma A.transpose.rel k i ↔ e.swap ∈ univGamma A.rel i k := by
  simp only [mem_univGamma, ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩

private lemma mem_symGamma_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ symGamma A.transpose.rel k i ↔ e.swap ∈ symGamma A.rel i k := by
  simp only [mem_symGamma, mem_univGamma_transpose_iff]
  rfl

private lemma asymCovered_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) :
    (∃ e ∈ univGamma A.transpose.rel k i, asymRel A.transpose.rel e.1 e.2) ↔
      (∃ e ∈ univGamma A.rel i k, asymRel A.rel e.1 e.2) := by
  constructor
  · rintro ⟨e, he, hasym⟩
    exact ⟨e.swap, (mem_univGamma_transpose_iff A i k e).mp he, hasym⟩
  · rintro ⟨e, he, hasym⟩
    refine ⟨e.swap, (mem_univGamma_transpose_iff A i k e.swap).mpr (by simpa using he), hasym⟩

private lemma mem_asymUncoveredNonArcs_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymUncoveredNonArcs A.transpose.rel ↔ ik.swap ∈ asymUncoveredNonArcs A.rel := by
  rw [mem_asymUncoveredNonArcs, mem_asymUncoveredNonArcs, Prod.fst_swap, Prod.snd_swap,
    asymCovered_transpose_iff A ik.2 ik.1]
  rfl

private lemma mem_asymCoveredNonArcs_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (ik : V × V) :
    ik ∈ asymCoveredNonArcs A.transpose.rel ↔ ik.swap ∈ asymCoveredNonArcs A.rel := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, Prod.fst_swap, Prod.snd_swap,
    asymCovered_transpose_iff A ik.2 ik.1]
  rfl

private def asymDomHallFlowCertTransposeMap {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (cert : AsymDomHallFlowCert A w p) :
    AsymDomHallFlowCert A.transpose p w where
  f ik e := cert.f ik.swap e.swap
  u e := cert.u e.swap
  f_nonneg ik e := cert.f_nonneg ik.swap e.swap
  u_nonneg e := cert.u_nonneg e.swap
  supply_sym_le k i hki := by
    classical
    have hik : (i, k) ∈ asymUncoveredNonArcs A.rel :=
      (mem_asymUncoveredNonArcs_transpose_iff A (k, i)).mp hki
    have hsum :
        ∑ e ∈ symGamma A.transpose.rel k i, cert.f (k, i).swap e.swap =
          ∑ e ∈ symGamma A.rel i k, cert.f (i, k) e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        exact mem_symGamma_transpose_iff A i k e
      · intro _ _
        rfl
    rw [hsum, mul_comm]
    exact cert.supply_sym_le i k hik
  demand_sym_ge b a hba := by
    classical
    have hab : (a, b) ∈ symNonEdges A.rel := by
      rw [mem_symNonEdges] at hba ⊢
      exact ⟨hba.1.symm, hba.2.1, hba.2.2⟩
    have hsum :
        ∑ ik ∈ (asymUncoveredNonArcs A.transpose.rel).filter
            (fun ik => (b, a) ∈ symGamma A.transpose.rel ik.1 ik.2),
          cert.f ik.swap (b, a).swap =
        ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
            (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2),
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
        ∑ e ∈ asymArcs A.transpose.rel, w e.1 * p e.2 =
          ∑ e ∈ asymArcs A.rel, p e.1 * w e.2 := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        simp only [mem_asymArcs, asymRel, ReflRel.transpose, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap]
      · intro e _
        simp [mul_comm]
    have h2 :
        ∑ e ∈ symNonEdges A.transpose.rel, cert.u e.swap =
          ∑ e ∈ symNonEdges A.rel, cert.u e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        simp only [mem_symNonEdges, esymRel, ReflRel.transpose, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap]
        tauto
      · intro _ _
        rfl
    have h3 :
        ∑ ik ∈ asymCoveredNonArcs A.transpose.rel, w ik.1 * p ik.2 =
          ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2 := by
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
theorem asymDomHallFlowCert_transpose_duality {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) :
    Nonempty (AsymDomHallFlowCert A w p) ↔ Nonempty (AsymDomHallFlowCert A.transpose p w) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨asymDomHallFlowCertTransposeMap A w p c⟩
  · rintro ⟨c⟩
    exact ⟨asymDomHallFlowCertTransposeMap A.transpose p w c⟩

/-! ### Theorem 1.5: All-`q` Master Reduction (`SNC_q(α)`, `SNC_q`, and `CH(q)`) -/

private lemma relPow_refl {V : Type*} (A : ReflRel V) : ∀ k : ℕ, ∀ u : V, relPow A.rel k u u
  | 0, _ => rfl
  | k + 1, u => ⟨u, relPow_refl A k u, A.refl u⟩

private lemma relPow_one_iff {V : Type*} (A : V → V → Prop) (u v : V) :
    relPow A 1 u v ↔ A u v := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact h
  · intro h
    exact ⟨u, rfl, h⟩

private lemma relPow_mono {V : Type*} (A : ReflRel V) {k m : ℕ} (hkm : k ≤ m) {u v : V}
    (h : relPow A.rel k u v) : relPow A.rel m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ⟨v, ih, A.refl v⟩

private lemma relPow_add {V : Type*} (A : V → V → Prop) (a : ℕ) :
    ∀ b : ℕ, ∀ u v : V,
      relPow A (a + b) u v ↔ ∃ x : V, relPow A a u x ∧ relPow A b x v
  | 0, u, v => by
    simp only [Nat.add_zero, relPow]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨x, hx, hxv⟩ => hxv ▸ hx⟩
  | b + 1, u, v => by
    change (∃ y : V, relPow A (a + b) u y ∧ A y v) ↔
      ∃ x : V, relPow A a u x ∧ ∃ y : V, relPow A b x y ∧ A y v
    constructor
    · rintro ⟨y, hy, hyv⟩
      obtain ⟨x, hux, hxy⟩ := (relPow_add A a b u y).mp hy
      exact ⟨x, hux, y, hxy, hyv⟩
    · rintro ⟨x, hux, y, hxy, hyv⟩
      exact ⟨y, (relPow_add A a b u y).mpr ⟨x, hux, hxy⟩, hyv⟩

private lemma relPow_succ_left {V : Type*} (A : V → V → Prop) (k : ℕ) (u v : V) :
    relPow A (k + 1) u v ↔ ∃ x : V, A u x ∧ relPow A k x v := by
  have h := relPow_add A 1 k u v
  rw [Nat.add_comm] at h
  rw [h]
  simp only [relPow_one_iff]

/-- The nested-chain fractional vector `z^(α)(u, v) = ∑_{r : Fin (q - 1)} α_r 1_{A^{r+1}}(u, v)`. -/
noncomputable def nestedChainZ {V : Type*} (A : V → V → Prop) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (e : V × V) : ℝ :=
  open Classical in
  ∑ r : Fin (q - 1), α r * (if relPow A (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)

private lemma nestedChainZ_isAsymDomZ {V : Type*} (A : ReflRel V) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) :
    IsAsymDomZ A.rel (nestedChainZ A.rel q α) := by
  classical
  refine ⟨fun e => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
    split_ifs <;> norm_num
  · calc
      ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)
          ≤ ∑ r : Fin (q - 1), α r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        split_ifs
        · simp
        · simp [hα_nonneg r]
      _ = 1 := hα_sum
  · simp only [nestedChainZ]
    have h1 : relPow A.rel 1 u v := (relPow_one_iff A.rel u v).mpr huv.1
    have hall : ∀ r : Fin (q - 1), relPow A.rel (r.1 + 1) u v :=
      fun r => relPow_mono A (by omega) h1
    simp [hall, hα_sum]

private lemma shell_one_eq_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) :
    shell A 1 i = strictOut A i := by
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [relPow_one_iff]
  simp only [relPow]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

private lemma univCFZRow_nested_chain_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (i : V) :
    univCFZRow A.rel w (nestedChainZ A.rel q α) i =
      (∑ j ∈ shell A.rel 1 i, w j) -
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
  classical
  have hfirst :
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j) =
        ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
    calc
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j)
          = ∑ j ∈ compatEdges A.rel i,
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [nestedChainZ, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
      _ = ∑ r : Fin (q - 1),
            ∑ j ∈ compatEdges A.rel i,
              α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        simp only [compatEdges, strictOut, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hji : j ≠ i
        · by_cases hr : relPow A.rel (r.1 + 1) i j
          · have hq1 : relPow A.rel (q - 1) i j := relPow_mono A (by omega) hr
            have hnAji : ¬ A.rel j i := fun hAji => hji (hgirth.2 j i hAji hq1)
            simp [hji, hr, hnAji]
          · simp [hji, hr]
        · simp [hji]
  have hsup :
      ∀ k : V, ¬ A.rel i k →
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0) := by
    intro k hnik
    let rhs : ℝ :=
      ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0)
    have hrhs_nonneg : 0 ≤ rhs := by
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
      split_ifs <;> norm_num
    have hle :
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) ≤ rhs := by
      by_cases hne : (univGamma A.rel i k).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hα_nonneg r))
        by_cases hr : relPow A.rel (r.1 + 1) e.1 e.2
        · have hr2 : relPow A.rel (r.1 + 2) i k := by
            rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
            · exact (relPow_succ_left A.rel (r.1 + 1) i e.2).mpr ⟨e.1, hAie, hr⟩
            · exact ⟨e.2, hr, hAek⟩
          simp [hr, hr2]
        · split_ifs <;> norm_num
      · rw [dite_eq_right hne]
        exact hrhs_nonneg
    have hge :
        rhs ≤ if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0 := by
      by_cases hq_reach : relPow A.rel q i k
      · have hex : ∃ m : ℕ, relPow A.rel m i k := ⟨q, hq_reach⟩
        let m : ℕ := Nat.find hex
        have hm_reach : relPow A.rel m i k := Nat.find_spec hex
        have hm_le_q : m ≤ q := Nat.find_min' hex hq_reach
        have hm_ne_0 : m ≠ 0 := by
          intro h0
          rw [h0] at hm_reach
          exact hnik (hm_reach ▸ A.refl i)
        have hm_ne_1 : m ≠ 1 := by
          intro h1
          rw [h1, relPow_one_iff] at hm_reach
          exact hnik hm_reach
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq] at hm_reach
        obtain ⟨v, hiv, hvk⟩ := hm_reach
        have hiv_ne : i ≠ v := by
          rintro rfl
          exact hnik hvk
        have hnAvi : ¬ A.rel v i := by
          intro hAvi
          have hvq : relPow A.rel (q - 1) i v := relPow_mono A (by omega) hiv
          exact hiv_ne.symm (hgirth.2 v i hAvi hvq)
        have he_mem : (i, v) ∈ univGamma A.rel i k := by
          simp [univGamma, hiv_ne, hnAvi, hvk]
        have hrhs_le_iv : rhs ≤ nestedChainZ A.rel q α (i, v) := by
          refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hα_nonneg r))
          by_cases hr2 : relPow A.rel (r.1 + 2) i k
          · have hm_le_r2 : m ≤ r.1 + 2 := Nat.find_min' hex hr2
            have hr1 : relPow A.rel (r.1 + 1) i v := relPow_mono A (by omega) hiv
            simp [hr2, hr1]
          · split_ifs <;> norm_num
        exact le_trans hrhs_le_iv (le_dite_sup' he_mem)
      · have hrhs_zero : rhs = 0 := by
          refine Finset.sum_eq_zero (fun r _ => ?_)
          have hnr : ¬ relPow A.rel (r.1 + 2) i k :=
            fun h => hq_reach (relPow_mono A (by omega) h)
          simp [hnr]
        rw [hrhs_zero]
        exact nonneg_dite_sup' (fun e => (nestedChainZ_isAsymDomZ A q α hα_nonneg hα_sum).1 e |>.1)
    exact le_antisymm hle hge
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1),
          α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
            w k := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0)
          = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hsup k (Finset.mem_filter.mp hk).2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
      _ = ∑ r : Fin (q - 1),
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1),
            α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  have hdiff :
      ∀ r : Fin (q - 1),
        (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) -
          (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k), w k) =
        (∑ j ∈ shell A.rel 1 i, w j) - (∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
    intro r
    have hdec1 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ shell A.rel 1 i, w j) +
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
      rw [shell_one_eq_strictOut]
      simp only [strictOut, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hAu : A.rel i u
      · have hreach : relPow A.rel (r.1 + 2) i u :=
          relPow_mono A (by omega) ((relPow_one_iff A.rel i u).mpr hAu)
        by_cases hui : u ≠ i <;> simp [hAu, hreach, hui]
      · have hui : u ≠ i := fun h => hAu (h ▸ A.refl i)
        by_cases hreach : relPow A.rel (r.1 + 2) i u <;> simp [hAu, hreach, hui]
    have hdec2 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) +
            ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : relPow A.rel (r.1 + 1) i u
      · have h2 : relPow A.rel (r.1 + 2) i u := relPow_mono A (by omega) h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ relPow_refl A (r.1 + 1) i)
        by_cases h2 : relPow A.rel (r.1 + 2) i u <;> simp [h1, h2, hui]
    linarith
  simp only [univCFZRow]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  calc
    ∑ r : Fin (q - 1),
        (α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j -
          α r * ∑ k ∈ Finset.univ.filter
            (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k), w k)
        = ∑ r : Fin (q - 1),
            α r * ((∑ j ∈ shell A.rel 1 i, w j) - ∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← mul_sub, hdiff r]
    _ = (∑ r : Fin (q - 1), α r) * (∑ j ∈ shell A.rel 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (∑ j ∈ shell A.rel 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      rw [hα_sum, one_mul]

private lemma sum_shells_eq_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (i : V) :
    ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ shell A.rel 1 i, w j) +
        (∑ r : Fin (m - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) =
      ∑ u ∈ strictOut (relPow A.rel m) i, w u
  | 0, h => by omega
  | 1, _ => by
    have h0 : ∑ r : Fin (1 - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k = 0 :=
      Finset.sum_eq_zero (fun r _ => Fin.elim0 r)
    rw [h0, add_zero, shell_one_eq_strictOut]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and, relPow_one_iff]
  | m + 2, _ => by
    classical
    have ih := sum_shells_eq_strictOut A w i (m + 1) (by omega)
    have hsplit :
        ∑ r : Fin (m + 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k =
          (∑ r : Fin m, ∑ k ∈ shell A.rel (r.1 + 2) i, w k) +
            ∑ k ∈ shell A.rel (m + 2) i, w k := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hstep :
        ∑ u ∈ strictOut (relPow A.rel (m + 2)) i, w u =
          (∑ u ∈ strictOut (relPow A.rel (m + 1)) i, w u) +
            ∑ k ∈ shell A.rel (m + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : relPow A.rel (m + 1) i u
      · have h2 : relPow A.rel (m + 2) i u := relPow_mono A (by omega) h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ relPow_refl A (m + 1) i)
        by_cases h2 : relPow A.rel (m + 2) i u <;> simp [h1, h2, hui]
    have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 1 - 1 = m := rfl
    rw [hsub1, hsplit]
    rw [hsub2] at ih
    linarith

/-- **Theorem 1.5a (`asymDomUnivCFZ_implies_weighted_SNCq_alpha`):**
For every `q ≥ 2`, every reflexive `A` of girth `> q`, every weight `w : V → ℝ`, and every
simplex vector `α : Fin (q - 1) → ℝ`, `AsymDomUnivCFZ A.rel w` implies real-weighted `SNC_q(α)`. -/
theorem asymDomUnivCFZ_implies_weighted_SNCq_alpha {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1)
    (hU : AsymDomUnivCFZ A.rel w) :
    ∃ i : V,
      (∑ j ∈ shell A.rel 1 i, w j) ≤
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
  obtain ⟨i, hi⟩ := hU (nestedChainZ A.rel q α) (nestedChainZ_isAsymDomZ A q α hα_nonneg hα_sum)
  rw [univCFZRow_nested_chain_eq A hq hgirth w α hα_nonneg hα_sum i] at hi
  exact ⟨i, by linarith⟩

/-- **Theorem 1.5b (`asymDomUnivCFZ_implies_weighted_SNCq_and_CHq`):**
For EVERY `q ≥ 2`, EVERY reflexive `A` of girth `> q` (`IsCompat A.rel (relPow A.rel (q - 1))`),
and EVERY nonnegative weight `w ≥ 0`, `AsymDomUnivCFZ A.rel w` implies real-weighted `SNC_q` and
real-weighted `CH(q)` simultaneously at the same vertex `i`. -/
theorem asymDomUnivCFZ_implies_weighted_SNCq_and_CHq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hU : AsymDomUnivCFZ A.rel w) :
    ∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤ (∑ u : V, w u) - w i) := by
  classical
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := hqm1_pos.ne'
  let α : Fin (q - 1) → ℝ := fun _ => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
  have hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r := fun _ => by positivity
  have hα_sum : ∑ r : Fin (q - 1), α r = 1 := by
    simp [α, Fintype.card_fin, hqm1_ne]
  obtain ⟨i, hi⟩ :=
    asymDomUnivCFZ_implies_weighted_SNCq_alpha A hq hgirth w α hα_nonneg hα_sum hU
  have hsum_eq :
      ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k =
        (1 / ((q - 1 : ℕ) : ℝ)) * ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
    rw [Finset.mul_sum]
  rw [hsum_eq] at hi
  have hSNC :
      ((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
    have hmul := mul_le_mul_of_nonneg_left hi hqm1_pos.le
    field_simp [hqm1_ne] at hmul
    linarith
  have hq_cast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
    have : q = (q - 1) + 1 := by omega
    exact_mod_cast this
  have hshells := sum_shells_eq_strictOut A w i q (by omega)
  have hsub : strictOut (relPow A.rel q) i ⊆ Finset.univ.erase i := by
    intro u hu
    simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_erase.mpr ⟨hu.1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A.rel q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hw u)
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hSNC, ?_⟩
  rw [hq_cast]
  linarith

/-- **Theorem 1.5c (Unweighted `CH(q)` Corollary, `asymDomUnivCFZ_implies_unweighted_CHq`):**
For every `q ≥ 2` and every reflexive `A` of girth `> q`, `AsymDomUnivCFZ A.rel (fun _ => 1)`
implies `∃ i : V, q * (strictOut A.rel i).card ≤ Fintype.card V - 1`. -/
theorem asymDomUnivCFZ_implies_unweighted_CHq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (hU : AsymDomUnivCFZ A.rel (fun _ => (1 : ℝ))) :
    ∃ i : V, q * (strictOut A.rel i).card ≤ Fintype.card V - 1 := by
  obtain ⟨i, _, hCH⟩ :=
    asymDomUnivCFZ_implies_weighted_SNCq_and_CHq A hq hgirth (fun _ => 1)
      (fun _ => zero_le_one) hU
  rw [shell_one_eq_strictOut] at hCH
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hCH
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hnat : ((q * (strictOut A.rel i).card : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    exact hCH
  exact ⟨i, by exact_mod_cast hnat⟩

end CoreAndTheorem1

/-! ## Section 2: Theorem 2 (FLAGSHIP #1 — Semicomplete Closure & One-Sided Sharpness) -/

section SemicompleteAndSharpness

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

private lemma semicomplete_exists_asymCovered_ge_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 < w v) :
    ∃ v : V, ∑ j ∈ asymOut A.rel v, w j ≤ ∑ k ∈ asymCoveredAt A.rel v, w k := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr inferInstance
  have hne_equiv : (Finset.univ : Finset (Fin n ≃ V)).Nonempty :=
    ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (medianScore A w) hne_equiv
  let last : Fin n := ⟨n - 1, by omega⟩
  let vstar : V := σ last
  let X : Finset V := asymOut A.rel vstar
  let G : Finset V := asymCoveredAt A.rel vstar
  let B : Finset V := asymUncoveredAt A.rel vstar
  -- Fact 1: Every `b ∈ B` beats every `x ∈ X` asymmetrically (uses `C_2` + semicompleteness).
  have hFact1 : ∀ b ∈ B, ∀ x ∈ X, asymRel A.rel b x := by
    intro b hb x hx
    have hnb : ¬ A.rel vstar b := (Finset.mem_filter.mp hb).2.1
    have hunc : ¬ ∃ e ∈ univGamma A.rel vstar b, asymRel A.rel e.1 e.2 :=
      (Finset.mem_filter.mp hb).2.2
    have hx_asym : asymRel A.rel vstar x := (Finset.mem_filter.mp hx).2
    have hnxb : ¬ A.rel x b := by
      intro hxb
      apply hunc
      refine ⟨(vstar, x), ?_, hx_asym⟩
      have hvx : vstar ≠ x := fun h => hx_asym.2 (h ▸ A.refl vstar)
      simp [univGamma, hvx, hx_asym.2, hxb]
    rcases hsemi b x with hbx | hxb
    · exact ⟨hbx, hnxb⟩
    · exact False.elim (hnxb hxb)
  -- Fact 2: Every asymmetric in-neighbor of `b ∈ B` has `¬ A vstar y` (uses `C_1`, digon-aware).
  have hFact2 : ∀ b ∈ B, ∀ y : V, asymRel A.rel y b → y ∈ G ∨ y ∈ B := by
    intro b hb y hyb
    have hunc : ¬ ∃ e ∈ univGamma A.rel vstar b, asymRel A.rel e.1 e.2 :=
      (Finset.mem_filter.mp hb).2.2
    have hnvy : ¬ A.rel vstar y := by
      intro hvy
      apply hunc
      refine ⟨(y, b), ?_, hyb⟩
      have hyb_ne : y ≠ b := fun h => hyb.2 (h ▸ A.refl b)
      simp [univGamma, hyb_ne, hyb.2, hvy]
    by_cases hcov : ∃ e ∈ univGamma A.rel vstar y, asymRel A.rel e.1 e.2
    · left
      exact (mem_asymCoveredAt A.rel vstar y).mpr ⟨hnvy, hcov⟩
    · right
      exact (mem_asymUncoveredAt A.rel vstar y).mpr ⟨hnvy, hcov⟩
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
      · exact (mem_asymOut A.rel vstar (σ t)).mp ht.2.2
      · exact hFact1 (σ k) hb (σ t) ht.2.2
    have hsub2 :
        Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ asymRel A.rel (σ t) (σ k)) ⊆
          Finset.univ.filter (fun t : Fin n => r ≤ t ∧ t < k ∧ σ t ∈ G) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨ht.1, ht.2.1, ?_⟩
      rcases hk with rfl | hb
      · have hnvt : ¬ A.rel vstar (σ t) := ht.2.2.2
        by_cases hcov : ∃ e ∈ univGamma A.rel vstar (σ t), asymRel A.rel e.1 e.2
        · exact (mem_asymCoveredAt A.rel vstar (σ t)).mpr ⟨hnvt, hcov⟩
        · exact False.elim (hnoB t ht.1 ht.2.1
            ((mem_asymUncoveredAt A.rel vstar (σ t)).mpr ⟨hnvt, hcov⟩))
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
          exact (mem_asymUncoveredAt A.rel vstar (σ m')).mp hm'_B |>.1
            ((mem_asymOut A.rel vstar (σ m')).mp hX).1
        have hm'_notG : σ m' ∉ G := by
          intro hG
          exact (mem_asymUncoveredAt A.rel vstar (σ m')).mp hm'_B |>.2
            ((mem_asymCoveredAt A.rel vstar (σ m')).mp hG).2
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
theorem semicomplete_exists_asymCovered_ge_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, ∑ j ∈ asymOut A.rel v, w j ≤ ∑ k ∈ asymCoveredAt A.rel v, w k := by
  classical
  by_contra hall
  push Not at hall
  let d : V → ℝ := fun i => (∑ j ∈ asymOut A.rel i, w j) - ∑ k ∈ asymCoveredAt A.rel i, w k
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
      (∑ j ∈ asymOut A.rel v, w j) + ((asymOut A.rel v).card : ℝ) * ε ≤
        (∑ k ∈ asymCoveredAt A.rel v, w k) + ((asymCoveredAt A.rel v).card : ℝ) * ε := by
    simpa [w', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hv
  have hcard_le : ((asymCoveredAt A.rel v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ (asymCoveredAt A.rel v)
  have hcard_nn : (0 : ℝ) ≤ ((asymOut A.rel v).card : ℝ) := Nat.cast_nonneg _
  have hdv_ge : δ ≤ d v := hmin v (Finset.mem_univ v)
  have hdv_le : d v ≤ (Fintype.card V : ℝ) * ε := by
    have h1 : d v ≤ ((asymCoveredAt A.rel v).card : ℝ) * ε := by
      have : 0 ≤ ((asymOut A.rel v).card : ℝ) * ε := mul_nonneg hcard_nn hε_pos.le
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
theorem semicomplete_asymDomHallFlowCert_singleVertex {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ)
    (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨v, hv⟩ := semicomplete_exists_asymCovered_ge_nonneg A hsemi w hw
  have hsym_empty : symNonEdges A.rel = ∅ := by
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
          ∑ e ∈ asymArcs A.rel, (if e.1 = v then (1 : ℝ) else 0) * w e.2 =
            ∑ j ∈ asymOut A.rel v, w j := by
        rw [asymArcs, Finset.sum_filter, Finset.sum_product, asymOut, Finset.sum_filter]
        rw [Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl (fun j _ => by simp)
        · intro i _ hiv
          exact Finset.sum_eq_zero (fun j _ => by simp [hiv])
        · intro hv_mem
          exact False.elim (hv_mem (Finset.mem_univ v))
      have h2 :
          ∑ ik ∈ asymCoveredNonArcs A.rel, (if ik.1 = v then (1 : ℝ) else 0) * w ik.2 =
            ∑ k ∈ asymCoveredAt A.rel v, w k := by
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
`semicomplete_asymDomUnivCFZ`):**
Every finite nonempty semicomplete reflexive digraph (tournaments + arbitrary digons) satisfies
`AsymDomUnivCFZ A.rel w` unconditionally for every `w ≥ 0`. -/
theorem semicomplete_asymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hsemi : IsSemicomplete A) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    AsymDomUnivCFZ A.rel w := by
  classical
  obtain ⟨v, ⟨cert⟩⟩ := semicomplete_asymDomHallFlowCert_singleVertex A hsemi w hw
  refine asymDomHallFlowCert_implies_asymDomUnivCFZ A w
    (fun i => if i = v then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

/-! ### Theorem 2B: Exact One-Sided Sharpness (`C_1` and `C_2` Both Fail with Digons) -/

open Classical in
/-- First one-sided asymmetric cover `C_1(i) = ((A · B_0) \ A)(i)`. -/
noncomputable def oneSidedC1At {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun k => ¬ A i k ∧ ∃ a : V, A i a ∧ asymRel A a k)

open Classical in
/-- Second one-sided asymmetric cover `C_2(i) = ((B_0 · A) \ A)(i)`. -/
noncomputable def oneSidedC2At {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun k => ¬ A i k ∧ ∃ b : V, asymRel A i b ∧ A b k)

/-- Exact decomposition `C_asym(i) = C_1(i) ∪ C_2(i)` for every reflexive relation `A`. -/
theorem asymCoveredAt_eq_union_oneSided {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i : V) :
    asymCoveredAt A.rel i = oneSidedC1At A.rel i ∪ oneSidedC2At A.rel i := by
  classical
  ext k
  simp only [asymCoveredAt, oneSidedC1At, oneSidedC2At, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, isAsymCovered_iff_b0]
  constructor
  · rintro ⟨hnik, ⟨x, hix, hxk⟩ | ⟨x, hix, hxk⟩⟩
    · rcases hxk with rfl | hxk_a
      · exact False.elim (hnik hix)
      · exact Or.inl ⟨hnik, x, hix, hxk_a⟩
    · rcases hix with rfl | hix_a
      · exact False.elim (hnik hxk)
      · exact Or.inr ⟨hnik, x, hix_a, hxk⟩
  · rintro (⟨hnik, x, hix, hxk⟩ | ⟨hnik, x, hix, hxk⟩)
    · exact ⟨hnik, Or.inl ⟨x, hix, Or.inr hxk⟩⟩
    · exact ⟨hnik, Or.inr ⟨x, Or.inr hix, hxk⟩⟩

/-- Adjacency matrix of `REFL_N5_C1_A` (5-vertex reflexive digraph with digons refuting `C_1`). -/
def reflN5C1Mat : Fin 5 → Fin 5 → Bool :=
  ![![true, false, true, true, true],
    ![true, true, true, false, false],
    ![false, false, true, true, true],
    ![true, true, false, true, true],
    ![false, true, true, true, true]]

/-- `REFL_N5_C1_A` as a reflexive relation on `Fin 5`. -/
def reflN5C1Rel : ReflRel (Fin 5) where
  rel i j := reflN5C1Mat i j = true
  refl i := by fin_cases i <;> decide

/-- Integer weights `![5, 6, 5, 7, 2]` for `REFL_N5_C1_A`. -/
def reflN5C1W : Fin 5 → ℝ := ![5, 6, 5, 7, 2]

/-- Adjacency matrix of `SEMI_N6_C1_A` (6-vertex semicomplete digraph refuting `C_1`). -/
def semiN6C1Mat : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, false],
    ![true, true, false, true, true, true],
    ![false, true, true, false, false, false],
    ![false, true, true, true, true, true],
    ![false, true, true, true, true, true],
    ![true, false, true, true, true, true]]

/-- `SEMI_N6_C1_A` as a reflexive relation on `Fin 6`. -/
def semiN6C1Rel : ReflRel (Fin 6) where
  rel i j := semiN6C1Mat i j = true
  refl i := by fin_cases i <;> decide

/-- Integer weights `![30, 60, 40, 20, 1, 50]` for `SEMI_N6_C1_A`. -/
def semiN6C1W : Fin 6 → ℝ := ![30, 60, 40, 20, 1, 50]

/-- Adjacency matrix of `SEMI_N6_C2_A` (6-vertex semicomplete digraph refuting `C_2`). -/
def semiN6C2Mat : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, false, true, true],
    ![true, true, true, true, false, false],
    ![false, true, true, true, true, false],
    ![true, false, true, true, true, true],
    ![true, true, false, true, true, false],
    ![false, true, true, false, true, true]]

/-- `SEMI_N6_C2_A` as a reflexive relation on `Fin 6`. -/
def semiN6C2Rel : ReflRel (Fin 6) where
  rel i j := semiN6C2Mat i j = true
  refl i := by fin_cases i <;> decide

/-- Integer weights `![1, 40, 30, 70, 10, 50]` for `SEMI_N6_C2_A`. -/
def semiN6C2W : Fin 6 → ℝ := ![1, 40, 30, 70, 10, 50]

private lemma fin_filter_sum_lt_of_nat {n : ℕ} {s t : Finset (Fin n)}
    (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hs : ∀ k : Fin n, k ∈ s ↔ P k) (ht : ∀ j : Fin n, j ∈ t ↔ Q j)
    (wNat : Fin n → ℕ) (w : Fin n → ℝ) (hw : ∀ i : Fin n, (wNat i : ℝ) = w i)
    (h : (∑ k : Fin n, if P k then wNat k else 0) < ∑ j : Fin n, if Q j then wNat j else 0) :
    (∑ k ∈ s, w k) < ∑ j ∈ t, w j := by
  have hcast :
      ((∑ k : Fin n, if P k then wNat k else 0 : ℕ) : ℝ) <
        ((∑ j : Fin n, if Q j then wNat j else 0 : ℕ) : ℝ) := by
    exact_mod_cast h
  have hL : (∑ k ∈ s, w k) = ((∑ k : Fin n, if P k then wNat k else 0 : ℕ) : ℝ) := by
    have hs_eq : s = Finset.univ.filter P := by
      ext k; simp [hs k]
    rw [hs_eq, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : P k <;> simp [hk, hw k]
  have hR : (∑ j ∈ t, w j) = ((∑ j : Fin n, if Q j then wNat j else 0 : ℕ) : ℝ) := by
    have ht_eq : t = Finset.univ.filter Q := by
      ext j; simp [ht j]
    rw [ht_eq, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : Q j <;> simp [hj, hw j]
  rw [hL, hR]
  exact hcast

/-- **Theorem 2B(i) (`reflN5_refutes_C1`):**
On the 5-vertex reflexive digraph `reflN5C1Rel` with `w = ![5, 6, 5, 7, 2]`, the one-sided half
`C_1` fails strictly at EVERY vertex (`w(N^+_asym(i)) > w(C_1(i))` for all `i : Fin 5`). -/
theorem reflN5_refutes_C1 :
    ∀ i : Fin 5,
      ∑ k ∈ oneSidedC1At reflN5C1Rel.rel i, reflN5C1W k <
        ∑ j ∈ asymOut reflN5C1Rel.rel i, reflN5C1W j := by
  intro i
  have hnat :
      ∀ u : Fin 5,
        (∑ k : Fin 5,
          if (¬ reflN5C1Mat u k = true ∧
            ∃ a : Fin 5, reflN5C1Mat u a = true ∧ reflN5C1Mat a k = true ∧
              ¬ reflN5C1Mat k a = true) then (![5, 6, 5, 7, 2] : Fin 5 → ℕ) k else 0) <
        ∑ j : Fin 5,
          if (reflN5C1Mat u j = true ∧ ¬ reflN5C1Mat j u = true) then
            (![5, 6, 5, 7, 2] : Fin 5 → ℕ) j else 0 := by
    decide
  exact fin_filter_sum_lt_of_nat
    (fun k => ¬ reflN5C1Mat i k = true ∧
      ∃ a : Fin 5, reflN5C1Mat i a = true ∧ reflN5C1Mat a k = true ∧ ¬ reflN5C1Mat k a = true)
    (fun j => reflN5C1Mat i j = true ∧ ¬ reflN5C1Mat j i = true)
    (fun k => by simp [oneSidedC1At, reflN5C1Rel, asymRel])
    (fun j => by simp [mem_asymOut, reflN5C1Rel, asymRel])
    (![5, 6, 5, 7, 2] : Fin 5 → ℕ) reflN5C1W
    (fun k => by fin_cases k <;> simp [reflN5C1W]) (hnat i)

/-- **Theorem 2B(ii) (`semiN6_refutes_C1`):**
`semiN6C1Rel` is semicomplete, yet with `w = ![30, 60, 40, 20, 1, 50]` the one-sided half `C_1`
fails strictly at EVERY vertex (`w(N^+_asym(i)) > w(C_1(i))` for all `i : Fin 6`). -/
theorem semiN6_refutes_C1 :
    IsSemicomplete semiN6C1Rel ∧
      ∀ i : Fin 6,
        ∑ k ∈ oneSidedC1At semiN6C1Rel.rel i, semiN6C1W k <
          ∑ j ∈ asymOut semiN6C1Rel.rel i, semiN6C1W j := by
  refine ⟨fun u v => by dsimp only [semiN6C1Rel]; fin_cases u <;> fin_cases v <;> decide,
    fun i => ?_⟩
  have hnat :
      ∀ u : Fin 6,
        (∑ k : Fin 6,
          if (¬ semiN6C1Mat u k = true ∧
            ∃ a : Fin 6, semiN6C1Mat u a = true ∧ semiN6C1Mat a k = true ∧
              ¬ semiN6C1Mat k a = true) then (![30, 60, 40, 20, 1, 50] : Fin 6 → ℕ) k else 0) <
        ∑ j : Fin 6,
          if (semiN6C1Mat u j = true ∧ ¬ semiN6C1Mat j u = true) then
            (![30, 60, 40, 20, 1, 50] : Fin 6 → ℕ) j else 0 := by
    decide
  exact fin_filter_sum_lt_of_nat
    (fun k => ¬ semiN6C1Mat i k = true ∧
      ∃ a : Fin 6, semiN6C1Mat i a = true ∧ semiN6C1Mat a k = true ∧ ¬ semiN6C1Mat k a = true)
    (fun j => semiN6C1Mat i j = true ∧ ¬ semiN6C1Mat j i = true)
    (fun k => by simp [oneSidedC1At, semiN6C1Rel, asymRel])
    (fun j => by simp [mem_asymOut, semiN6C1Rel, asymRel])
    (![30, 60, 40, 20, 1, 50] : Fin 6 → ℕ) semiN6C1W
    (fun k => by fin_cases k <;> simp [semiN6C1W]) (hnat i)

/-- **Theorem 2B(iii) (`semiN6_refutes_C2`):**
`semiN6C2Rel` is semicomplete, yet with `w = ![1, 40, 30, 70, 10, 50]` the one-sided half `C_2`
fails strictly at EVERY vertex (`w(N^+_asym(i)) > w(C_2(i))` for all `i : Fin 6`). -/
theorem semiN6_refutes_C2 :
    IsSemicomplete semiN6C2Rel ∧
      ∀ i : Fin 6,
        ∑ k ∈ oneSidedC2At semiN6C2Rel.rel i, semiN6C2W k <
          ∑ j ∈ asymOut semiN6C2Rel.rel i, semiN6C2W j := by
  refine ⟨fun u v => by dsimp only [semiN6C2Rel]; fin_cases u <;> fin_cases v <;> decide,
    fun i => ?_⟩
  have hnat :
      ∀ u : Fin 6,
        (∑ k : Fin 6,
          if (¬ semiN6C2Mat u k = true ∧
            ∃ b : Fin 6, semiN6C2Mat u b = true ∧ ¬ semiN6C2Mat b u = true ∧
              semiN6C2Mat b k = true) then (![1, 40, 30, 70, 10, 50] : Fin 6 → ℕ) k else 0) <
        ∑ j : Fin 6,
          if (semiN6C2Mat u j = true ∧ ¬ semiN6C2Mat j u = true) then
            (![1, 40, 30, 70, 10, 50] : Fin 6 → ℕ) j else 0 := by
    decide
  exact fin_filter_sum_lt_of_nat
    (fun k => ¬ semiN6C2Mat i k = true ∧
      ∃ b : Fin 6, semiN6C2Mat i b = true ∧ ¬ semiN6C2Mat b i = true ∧ semiN6C2Mat b k = true)
    (fun j => semiN6C2Mat i j = true ∧ ¬ semiN6C2Mat j i = true)
    (fun k => by simp [oneSidedC2At, semiN6C2Rel, asymRel, and_assoc])
    (fun j => by simp [mem_asymOut, semiN6C2Rel, asymRel])
    (![1, 40, 30, 70, 10, 50] : Fin 6 → ℕ) semiN6C2W
    (fun k => by fin_cases k <;> simp [semiN6C2W]) (hnat i)

end SemicompleteAndSharpness

/-! ## Section 3: Theorem 3 (Structural Reductions & Universal Independent-Set Blowup) -/

section StructuralReductionsAndBlowup

/-- Induced subrelation of `A` on a vertex subset `S`. -/
def restrictRel {V : Type*} (A : ReflRel V) (S : Finset V) : ReflRel {x : V // x ∈ S} where
  rel u v := A.rel u.1 v.1
  refl u := A.refl u.1

/-- **Theorem 3A (Row Dominance, `univCFZRow_le_induced_of_asymOutClosed`):**
If `S : Finset V` has no asymmetric arc leaving `S` (`∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u`),
then for every `i ∈ S`, every `w ≥ 0`, and every `z ≥ 0`, the row payoff in `A` is bounded above
by the induced row payoff in `restrictRel A S`. -/
theorem univCFZRow_le_induced_of_asymOutClosed {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    {i : V} (hi : i ∈ S) :
    univCFZRow A.rel w z i ≤
      univCFZRow (restrictRel A S).rel (fun x : S => w x.1)
        (fun e : S × S => z (e.1.1, e.2.1)) ⟨i, hi⟩ := by
  classical
  let AS := restrictRel A S
  let wS : S → ℝ := fun x => w x.1
  let zS : S × S → ℝ := fun e => z (e.1.1, e.2.1)
  let MA : V → ℝ := fun k =>
    if h : (univGamma A.rel i k).Nonempty then (univGamma A.rel i k).sup' h z else 0
  let MS : S → ℝ := fun k =>
    if h : (univGamma AS.rel ⟨i, hi⟩ k).Nonempty then
      (univGamma AS.rel ⟨i, hi⟩ k).sup' h zS else 0
  have hpos_split :
      ∑ j ∈ compatEdges A.rel i, w j * z (i, j) =
        (∑ j ∈ (compatEdges A.rel i).filter (· ∈ S), w j * z (i, j)) +
          ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hpos_in :
      ∑ j ∈ (compatEdges A.rel i).filter (· ∈ S), w j * z (i, j) =
        ∑ j ∈ compatEdges AS.rel ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j) := by
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hcomp, _⟩ := Finset.mem_filter.mp hj
      obtain ⟨hji, hnAji⟩ := (mem_compatEdges A.rel i j).mp hcomp
      exact (mem_compatEdges AS.rel ⟨i, hi⟩ _).mpr ⟨fun h => hji (congrArg Subtype.val h), hnAji⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro j hj
      obtain ⟨hji, hnAji⟩ := (mem_compatEdges AS.rel ⟨i, hi⟩ j).mp hj
      refine ⟨j.1, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(mem_compatEdges A.rel i j.1).mpr ⟨fun h => hji (Subtype.ext h), hnAji⟩, j.2⟩
    · intro _ _
      rfl
  have hneg_split :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k =
        (∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k) +
          ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hout_le :
      ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j) ≤
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    have hsub :
        (compatEdges A.rel i).filter (· ∉ S) ⊆
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S) := by
      intro j hj
      obtain ⟨hcomp, hjS⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hnAji⟩ := (mem_compatEdges A.rel i j).mp hcomp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hAij => hnAji (hclosed i hi j hjS hAij), hjS⟩
    calc
      ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j)
          ≤ ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * MA j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hcomp, _⟩ := Finset.mem_filter.mp hj
        obtain ⟨hji, hnAji⟩ := (mem_compatEdges A.rel i j).mp hcomp
        have hmem : (i, j) ∈ univGamma A.rel i j :=
          (mem_univGamma A.rel i j (i, j)).mpr ⟨hji.symm, hnAji, Or.inl ⟨A.refl i, rfl⟩⟩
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
    by_cases hne : (univGamma AS.rel ⟨i, hi⟩ k).Nonempty
    · simp only [MS, dite_eq_left hne]
      refine Finset.sup'_le hne _ (fun e he => ?_)
      have he' := (mem_univGamma AS.rel ⟨i, hi⟩ k e).mp he
      have heA : (e.1.1, e.2.1) ∈ univGamma A.rel i k.1 := by
        refine (mem_univGamma A.rel i k.1 (e.1.1, e.2.1)).mpr
          ⟨fun h => he'.1 (Subtype.ext h), he'.2.1, ?_⟩
        rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
      exact le_dite_sup' heA
    · simp only [MS, dite_eq_right hne]
      exact nonneg_dite_sup' hz
  simp only [univCFZRow]
  change (∑ j ∈ compatEdges A.rel i, w j * z (i, j)) -
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k) ≤
    (∑ j ∈ compatEdges AS.rel ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j)) -
      (∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MS k)
  linarith

/-- **Theorem 3A (`asymDomUnivCFZ_of_asymOutClosed`):**
If a nonempty `A_asym`-out-closed subset `S` satisfies `AsymDomUnivCFZ`, then so does `A`. -/
theorem asymDomUnivCFZ_of_asymOutClosed {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    (hUS : AsymDomUnivCFZ (restrictRel A S).rel (fun x : S => w x.1)) :
    AsymDomUnivCFZ A.rel w := by
  intro z hz
  have hzS : IsAsymDomZ (restrictRel A S).rel (fun e : S × S => z (e.1.1, e.2.1)) :=
    ⟨fun e => hz.1 (e.1.1, e.2.1), fun u v huv => hz.2 u.1 v.1 huv⟩
  obtain ⟨⟨i, hi⟩, hrow⟩ := hUS (fun e : S × S => z (e.1.1, e.2.1)) hzS
  exact ⟨i, le_trans (univCFZRow_le_induced_of_asymOutClosed A w hw z (fun e => (hz.1 e).1)
    S hclosed hi) hrow⟩

/-- Asymmetric-sink closure of `AsymDomUnivCFZ`. -/
theorem asymDomUnivCFZ_of_asymSink {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsink : ∃ i : V, ∀ j : V, A.rel i j → A.rel j i) :
    AsymDomUnivCFZ A.rel w := by
  classical
  obtain ⟨i, hi⟩ := hsink
  refine asymDomUnivCFZ_of_asymOutClosed A w hw {i} ?_ ?_
  · intro u hu v _ huv
    rw [Finset.mem_singleton.mp hu] at huv ⊢
    exact hi v huv
  · intro z hz
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, ?_⟩
    have hcomp_empty :
        compatEdges (restrictRel A {i}).rel ⟨i, Finset.mem_singleton_self i⟩ = ∅ := by
      ext ⟨x, hx⟩
      simp only [mem_compatEdges, Finset.notMem_empty, iff_false, not_and]
      intro hne
      exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hx)))
    simp only [univCFZRow, hcomp_empty, Finset.sum_empty, zero_sub, neg_nonpos]
    refine Finset.sum_nonneg (fun k _ => mul_nonneg (hw k.1)
      (nonneg_dite_sup' (fun e => (hz.1 e).1)))

/-- Symmetric reflexive closure of `AsymDomUnivCFZ`. -/
theorem asymDomUnivCFZ_of_symmetric {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsym : ∀ u v : V, A.rel u v → A.rel v u) :
    AsymDomUnivCFZ A.rel w :=
  asymDomUnivCFZ_of_asymSink A w hw ⟨Classical.arbitrary V, fun j h => hsym _ j h⟩

/-- Acyclic-asymmetric closure of `AsymDomUnivCFZ`. -/
theorem asymDomUnivCFZ_of_acyclic_asym {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hacyc : ∀ v : V, ¬ Relation.TransGen (asymRel A.rel) v v) :
    AsymDomUnivCFZ A.rel w := by
  classical
  let lt : V → V → Prop := Relation.TransGen (asymRel A.rel)
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun u : V => (Finset.univ.filter (fun v => lt v u)).card)
      Finset.univ_nonempty
  refine asymDomUnivCFZ_of_asymSink A w hw ⟨i, ?_⟩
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

/-- Preorder (reflexive & transitive) closure of `AsymDomUnivCFZ`. -/
theorem asymDomUnivCFZ_of_preorder {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (htrans : ∀ u v x : V, A.rel u v → A.rel v x → A.rel u x) :
    AsymDomUnivCFZ A.rel w := by
  refine asymDomUnivCFZ_of_acyclic_asym A w hw ?_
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
noncomputable def asymDomHallFlowCert_lift_of_asymOutClosed {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    (pS : S → ℝ) (hpS : ∀ x : S, 0 ≤ pS x)
    (certS : AsymDomHallFlowCert (restrictRel A S) (fun x : S => w x.1) pS) :
    AsymDomHallFlowCert A w (fun v => if h : v ∈ S then pS ⟨v, h⟩ else 0) := by
  classical
  let AS := restrictRel A S
  let p : V → ℝ := fun v => if h : v ∈ S then pS ⟨v, h⟩ else 0
  have hgam_sub : ∀ (i k : S) (e : S × S),
      e ∈ univGamma AS.rel i k → (e.1.1, e.2.1) ∈ univGamma A.rel i.1 k.1 := by
    intro i k e he
    have he' := (mem_univGamma AS.rel i k e).mp he
    refine (mem_univGamma A.rel i.1 k.1 (e.1.1, e.2.1)).mpr
      ⟨fun h => he'.1 (Subtype.ext h), he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
  have hsymgam_sub : ∀ (i k : S) (e : S × S),
      e ∈ symGamma AS.rel i k → (e.1.1, e.2.1) ∈ symGamma A.rel i.1 k.1 := by
    intro i k e he
    have he' := (mem_symGamma AS.rel i k e).mp he
    exact (mem_symGamma A.rel i.1 k.1 (e.1.1, e.2.1)).mpr ⟨hgam_sub i k e he'.1, he'.2⟩
  have hsymgam_back : ∀ (i k a b : S),
      (a.1, b.1) ∈ symGamma A.rel i.1 k.1 → (a, b) ∈ symGamma AS.rel i k := by
    intro i k a b he
    have he' := (mem_symGamma A.rel i.1 k.1 (a.1, b.1)).mp he
    have hg := (mem_univGamma A.rel i.1 k.1 (a.1, b.1)).mp he'.1
    refine (mem_symGamma AS.rel i k (a, b)).mpr ⟨(mem_univGamma AS.rel i k (a, b)).mpr ?_, he'.2⟩
    refine ⟨fun h => hg.1 (congrArg Subtype.val h), hg.2.1, ?_⟩
    rcases hg.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, h2⟩
  have hunc_sub : ∀ (i k : S),
      (i.1, k.1) ∈ asymUncoveredNonArcs A.rel → (i, k) ∈ asymUncoveredNonArcs AS.rel := by
    intro i k hik
    obtain ⟨hnik, hunc⟩ := (mem_asymUncoveredNonArcs A.rel (i.1, k.1)).mp hik
    refine (mem_asymUncoveredNonArcs AS.rel (i, k)).mpr ⟨hnik, fun ⟨e, he, hasym⟩ => ?_⟩
    exact hunc ⟨(e.1.1, e.2.1), hgam_sub i k e he, hasym⟩
  have hcov_sub : ∀ (i k : S),
      (i, k) ∈ asymCoveredNonArcs AS.rel → (i.1, k.1) ∈ asymCoveredNonArcs A.rel := by
    intro i k hik
    obtain ⟨hnik, e, he, hasym⟩ := (mem_asymCoveredNonArcs AS.rel (i, k)).mp hik
    exact (mem_asymCoveredNonArcs A.rel (i.1, k.1)).mpr
      ⟨hnik, (e.1.1, e.2.1), hgam_sub i k e he, hasym⟩
  let fLift : (V × V) → (V × V) → ℝ := fun ik e =>
    if h1 : ik.1 ∈ S then
      if h2 : ik.2 ∈ S then
        if h3 : e.1 ∈ S then
          if h4 : e.2 ∈ S then
            if ik ∈ asymUncoveredNonArcs A.rel then
              certS.f (⟨ik.1, h1⟩, ⟨ik.2, h2⟩) (⟨e.1, h3⟩, ⟨e.2, h4⟩)
            else 0
          else 0
        else 0
      else
        if e = ik ∧ ik ∈ symNonEdges A.rel ∧ ik ∈ asymUncoveredNonArcs A.rel then
          pS ⟨ik.1, h1⟩ * w ik.2
        else 0
    else 0
  let uLift : (V × V) → ℝ := fun e =>
    if h1 : e.1 ∈ S then
      if h2 : e.2 ∈ S then
        certS.u (⟨e.1, h1⟩, ⟨e.2, h2⟩) +
          ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
              (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel ∧
                (⟨e.1, h1⟩, ⟨e.2, h2⟩) ∈ symGamma AS.rel ik.1 ik.2),
            certS.f ik (⟨e.1, h1⟩, ⟨e.2, h2⟩)
      else
        if e ∈ symNonEdges A.rel ∧ e ∈ asymCoveredNonArcs A.rel then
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
      · have hikS : (⟨i, hi⟩, ⟨k, hk⟩) ∈ asymUncoveredNonArcs AS.rel :=
          hunc_sub ⟨i, hi⟩ ⟨k, hk⟩ hik
        have hle :
            ∑ e ∈ symGamma A.rel i k, fLift (i, k) e ≤
              ∑ e ∈ symGamma AS.rel ⟨i, hi⟩ ⟨k, hk⟩, certS.f (⟨i, hi⟩, ⟨k, hk⟩) e := by
          have hfilter :
              ∑ e ∈ symGamma A.rel i k, fLift (i, k) e =
                ∑ e ∈ (symGamma A.rel i k).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S),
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
              ∑ e ∈ (symGamma A.rel i k).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), fLift (i, k) e =
                ∑ e ∈ symGamma AS.rel ⟨i, hi⟩ ⟨k, hk⟩, certS.f (⟨i, hi⟩, ⟨k, hk⟩) e := by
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
        by_cases hmem : (i, k) ∈ symGamma A.rel i k
        · rw [Finset.sum_eq_single (i, k)]
          · simp only [fLift, hi, hk, ↓reduceDIte]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hpS _) (hw k)
          · intro e _ hne
            simp [fLift, hi, hk, hne]
          · intro hnm
            exact False.elim (hnm hmem)
        · have hzero : ∑ e ∈ symGamma A.rel i k, fLift (i, k) e = 0 := by
            refine Finset.sum_eq_zero (fun e he => ?_)
            have hne : e ≠ (i, k) := fun h => hmem (h ▸ he)
            simp [fLift, hi, hk, hne]
          rw [hzero]
          exact mul_nonneg (hpS _) (hw k)
    · have hzero : ∑ e ∈ symGamma A.rel i k, fLift (i, k) e = 0 :=
        Finset.sum_eq_zero (fun e _ => by simp [fLift, hi])
      rw [hzero]
      simp [hi]
  · -- `(D_sym)` at `(a, b) ∈ symNonEdges A.rel`.
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have habS : (⟨a, ha⟩, ⟨b, hb⟩) ∈ symNonEdges AS.rel := by
          have h := (mem_symNonEdges A.rel (a, b)).mp hab
          exact (mem_symNonEdges AS.rel _).mpr ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩
        have hdemS := certS.demand_sym_ge ⟨a, ha⟩ ⟨b, hb⟩ habS
        have hsplit :
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) =
            (∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩)) +
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A.rel ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext ik
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hikU, hgam⟩
              have hnik : ¬ A.rel ik.1.1 ik.2.1 := (mem_asymUncoveredNonArcs AS.rel ik).mp hikU |>.1
              by_cases hcov : ∃ e ∈ univGamma A.rel ik.1.1 ik.2.1, asymRel A.rel e.1 e.2
              · exact Or.inl ⟨hikU, (mem_asymCoveredNonArcs A.rel _).mpr ⟨hnik, hcov⟩, hgam⟩
              · exact Or.inr ⟨hikU, (mem_asymUncoveredNonArcs A.rel _).mpr ⟨hnik, hcov⟩, hgam⟩
            · rintro (⟨hikU, _, hgam⟩ | ⟨hikU, _, hgam⟩)
              · exact ⟨hikU, hgam⟩
              · exact ⟨hikU, hgam⟩
          · rw [Finset.disjoint_left]
            intro ik h1 h2
            have hc := (mem_asymCoveredNonArcs A.rel _).mp (Finset.mem_filter.mp h1).2.1
            have hu := (mem_asymUncoveredNonArcs A.rel _).mp (Finset.mem_filter.mp h2).2.1
            exact hu.2 hc.2
        have hflow_le :
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A.rel ∧
                  (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
              certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) ≤
            ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
                (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2),
              fLift ik (a, b) := by
          have hinj :
              ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                  (fun ik => (ik.1.1, ik.2.1) ∈ asymUncoveredNonArcs A.rel ∧
                    (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
                certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) =
              ∑ ik ∈ ((asymUncoveredNonArcs A.rel).filter
                  (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2)).filter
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
              ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                  (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel ∧
                    (⟨a, ha⟩, ⟨b, hb⟩) ∈ symGamma AS.rel ik.1 ik.2),
                certS.f ik (⟨a, ha⟩, ⟨b, hb⟩) := by
          simp [uLift, ha, hb]
        simp only [ha, ↓reduceDIte]
        rw [hu_eq]
        linarith
      · -- `a ∈ S, b ∉ S`: `(a, b) ∈ symNonEdges A.rel`, so `¬ A.rel a b`.
        have hab_esym := (mem_symNonEdges A.rel (a, b)).mp hab
        simp only [ha, ↓reduceDIte]
        by_cases hcov : ∃ e ∈ univGamma A.rel a b, asymRel A.rel e.1 e.2
        · have hcov_mem : (a, b) ∈ asymCoveredNonArcs A.rel :=
            (mem_asymCoveredNonArcs A.rel (a, b)).mpr ⟨hab_esym.2.1, hcov⟩
          have hu_eq : uLift (a, b) = pS ⟨a, ha⟩ * w b := by
            simp [uLift, ha, hb, hab, hcov_mem]
          have hnn : 0 ≤ ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
              (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2), fLift ik (a, b) :=
            Finset.sum_nonneg (fun ik _ => hf_nn ik (a, b))
          linarith
        · have hunc_mem : (a, b) ∈ asymUncoveredNonArcs A.rel :=
            (mem_asymUncoveredNonArcs A.rel (a, b)).mpr ⟨hab_esym.2.1, hcov⟩
          have hself : (a, b) ∈ symGamma A.rel a b :=
            (mem_symGamma A.rel a b (a, b)).mpr
              ⟨(mem_univGamma A.rel a b (a, b)).mpr
                ⟨hab_esym.1, hab_esym.2.2, Or.inl ⟨A.refl a, rfl⟩⟩, hab_esym.2.1⟩
          have hmem_filt : (a, b) ∈ (asymUncoveredNonArcs A.rel).filter
              (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2) :=
            Finset.mem_filter.mpr ⟨hunc_mem, hself⟩
          have hsingle :
              fLift (a, b) (a, b) ≤
                ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
                  (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2), fLift ik (a, b) :=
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
        ∑ e ∈ asymArcs A.rel, p e.1 * w e.2 =
          ∑ e ∈ asymArcs AS.rel, pS e.1 * w e.2.1 := by
      have hfilt :
          ∑ e ∈ asymArcs A.rel, p e.1 * w e.2 =
            ∑ e ∈ (asymArcs A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), p e.1 * w e.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he_a := (mem_asymArcs A.rel e).mp he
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
        exact (mem_asymArcs AS.rel _).mpr ((mem_asymArcs A.rel e).mp (Finset.mem_filter.mp he).1)
      · intro _ _ _ _ h
        exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
      · intro e he
        refine ⟨(e.1.1, e.2.1), Finset.mem_filter.mpr
          ⟨(mem_asymArcs A.rel _).mpr ((mem_asymArcs AS.rel e).mp he), e.1.2, e.2.2⟩, rfl⟩
      · intro e he
        have h1 := (Finset.mem_filter.mp he).2.1
        simp [p, h1]
    have hu_split :
        ∑ e ∈ symNonEdges A.rel, uLift e =
          (∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e) +
            ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (symNonEdges A.rel)
        (fun e => e.1 ∈ S) uLift).symm
      have hzero : ∑ e ∈ (symNonEdges A.rel).filter (fun e => ¬ e.1 ∈ S), uLift e = 0 :=
        Finset.sum_eq_zero (fun e he => by simp [uLift, (Finset.mem_filter.mp he).2])
      rw [h1, hzero, add_zero]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((symNonEdges A.rel).filter (fun e => e.1 ∈ S)) (fun e => e.2 ∈ S) uLift).symm
      rw [h2, Finset.filter_filter, Finset.filter_filter]
    have hu_in_le :
        ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e ≤
          (∑ e ∈ symNonEdges AS.rel, certS.u e) +
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
              pS ik.1 * w ik.2.1 := by
      have hbij :
          ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), uLift e =
            ∑ e ∈ symNonEdges AS.rel,
              (certS.u e +
                ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                    (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel ∧
                      e ∈ symGamma AS.rel ik.1 ik.2),
                  certS.f ik e) := by
        refine Finset.sum_bij (fun e he =>
          let hm := (Finset.mem_filter.mp he).2
          (⟨e.1, hm.1⟩, ⟨e.2, hm.2⟩)) ?_ ?_ ?_ ?_
        · intro e he
          have h := (mem_symNonEdges A.rel e).mp (Finset.mem_filter.mp he).1
          exact (mem_symNonEdges AS.rel _).mpr ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩
        · intro _ _ _ _ h
          exact Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)
        · intro e he
          have h := (mem_symNonEdges AS.rel e).mp he
          refine ⟨(e.1.1, e.2.1), Finset.mem_filter.mpr
            ⟨(mem_symNonEdges A.rel _).mpr ⟨fun heq => h.1 (Subtype.ext heq), h.2⟩,
              e.1.2, e.2.2⟩, rfl⟩
        · intro e he
          have hm := (Finset.mem_filter.mp he).2
          simp [uLift, hm.1, hm.2]
      rw [hbij, Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      calc
        ∑ e ∈ symNonEdges AS.rel,
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel ∧
                  e ∈ symGamma AS.rel ik.1 ik.2),
              certS.f ik e
            = ∑ e ∈ symNonEdges AS.rel,
                ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                    (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
                  if e ∈ symGamma AS.rel ik.1 ik.2 then certS.f ik e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [← Finset.sum_filter, Finset.filter_filter]
        _ = ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
              ∑ e ∈ symNonEdges AS.rel,
                if e ∈ symGamma AS.rel ik.1 ik.2 then certS.f ik e else 0 := Finset.sum_comm
        _ = ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
              ∑ e ∈ symGamma AS.rel ik.1 ik.2, certS.f ik e := by
          refine Finset.sum_congr rfl (fun ik _ => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_filter, mem_symNonEdges, mem_symGamma, mem_univGamma, esymRel]
          tauto
        _ ≤ ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
              pS ik.1 * w ik.2.1 :=
          Finset.sum_le_sum (fun ik hik => certS.supply_sym_le ik.1 ik.2
            (Finset.mem_filter.mp hik).1)
    have hu_out_le :
        ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e ≤
          ∑ ik ∈ (asymCoveredNonArcs A.rel).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∉ S),
            p ik.1 * w ik.2 := by
      have hfilt :
          ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S), uLift e =
            ∑ e ∈ ((symNonEdges A.rel).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)).filter
                (fun e => e ∈ asymCoveredNonArcs A.rel),
              p e.1 * w e.2 := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e he => ?_)
        obtain ⟨hsym, h1, h2⟩ := Finset.mem_filter.mp he
        by_cases hc : e ∈ asymCoveredNonArcs A.rel
        · simp [uLift, p, h1, h2, hsym, hc]
        · simp [uLift, h1, h2, hc]
      rw [hfilt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => mul_nonneg (hp_nn _) (hw _))
      intro e he
      obtain ⟨hmain, hc⟩ := Finset.mem_filter.mp he
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmain
      exact Finset.mem_filter.mpr ⟨hc, h1, h2⟩
    have hcov_split :
        ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2 =
          (∑ ik ∈ (asymCoveredNonArcs A.rel).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∈ S),
              p ik.1 * w ik.2) +
            ∑ ik ∈ (asymCoveredNonArcs A.rel).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∉ S),
              p ik.1 * w ik.2 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (asymCoveredNonArcs A.rel)
        (fun ik => ik.1 ∈ S) (fun ik => p ik.1 * w ik.2)).symm
      have hzero :
          ∑ ik ∈ (asymCoveredNonArcs A.rel).filter (fun ik => ¬ ik.1 ∈ S), p ik.1 * w ik.2 = 0 :=
        Finset.sum_eq_zero (fun ik hik => by simp [p, (Finset.mem_filter.mp hik).2])
      rw [h1, hzero, add_zero]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((asymCoveredNonArcs A.rel).filter (fun ik => ik.1 ∈ S)) (fun ik => ik.2 ∈ S)
        (fun ik => p ik.1 * w ik.2)).symm
      rw [h2, Finset.filter_filter, Finset.filter_filter]
    have hcov_in_eq :
        ∑ ik ∈ (asymCoveredNonArcs A.rel).filter (fun ik => ik.1 ∈ S ∧ ik.2 ∈ S), p ik.1 * w ik.2 =
          (∑ ik ∈ asymCoveredNonArcs AS.rel, pS ik.1 * w ik.2.1) +
            ∑ ik ∈ (asymUncoveredNonArcs AS.rel).filter
                (fun ik => (ik.1.1, ik.2.1) ∈ asymCoveredNonArcs A.rel),
              pS ik.1 * w ik.2.1 := by
      rw [← Finset.sum_union]
      · refine Finset.sum_bij (fun ik hik =>
          let hm := (Finset.mem_filter.mp hik).2
          (⟨ik.1, hm.1⟩, ⟨ik.2, hm.2⟩)) ?_ ?_ ?_ ?_
        · intro ik hik
          obtain ⟨hcA, h1, h2⟩ := Finset.mem_filter.mp hik
          have hnik : ¬ AS.rel ⟨ik.1, h1⟩ ⟨ik.2, h2⟩ :=
            (mem_asymCoveredNonArcs A.rel ik).mp hcA |>.1
          by_cases hcS : ∃ e ∈ univGamma AS.rel ⟨ik.1, h1⟩ ⟨ik.2, h2⟩, asymRel AS.rel e.1 e.2
          · exact Finset.mem_union_left _
              ((mem_asymCoveredNonArcs AS.rel _).mpr ⟨hnik, hcS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨(mem_asymUncoveredNonArcs AS.rel _).mpr ⟨hnik, hcS⟩, hcA⟩)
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
        exact (mem_asymUncoveredNonArcs AS.rel ik).mp (Finset.mem_filter.mp huS).1 |>.2
          ((mem_asymCoveredNonArcs AS.rel ik).mp hcS).2
    have hpoolS := certS.pool_le
    change (∑ e ∈ asymArcs A.rel, p e.1 * w e.2) + (∑ e ∈ symNonEdges A.rel, uLift e) ≤
      ∑ ik ∈ asymCoveredNonArcs A.rel, p ik.1 * w ik.2
    linarith

/-- Transport an `AsymDomHallFlowCert` along a relational equivalence `e : V ≃ W`. -/
noncomputable def asymDomHallFlowCert_transport_equiv {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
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
      ab ∈ univGamma B.rel i k ↔
        (e.symm ab.1, e.symm ab.2) ∈ univGamma A.rel (e.symm i) (e.symm k) := by
    intro i k ab
    simp only [mem_univGamma, hrel_symm, ne_eq, Equiv.apply_eq_iff_eq]
  have hsymgam_iff : ∀ (i k : W) (ab : W × W),
      ab ∈ symGamma B.rel i k ↔
        (e.symm ab.1, e.symm ab.2) ∈ symGamma A.rel (e.symm i) (e.symm k) := by
    intro i k ab
    simp only [mem_symGamma, hgam_iff, hrel_symm]
  have hcov_iff : ∀ i k : W,
      (∃ ab ∈ univGamma B.rel i k, asymRel B.rel ab.1 ab.2) ↔
        (∃ ab ∈ univGamma A.rel (e.symm i) (e.symm k), asymRel A.rel ab.1 ab.2) := by
    intro i k
    constructor
    · rintro ⟨ab, hab, hasym⟩
      exact ⟨(e.symm ab.1, e.symm ab.2), (hgam_iff i k ab).mp hab,
        (hrel_symm ab.1 ab.2).mp hasym.1, fun h => hasym.2 ((hrel_symm ab.2 ab.1).mpr h)⟩
    · rintro ⟨ab, hab, hasym⟩
      refine ⟨(e ab.1, e ab.2), (hgam_iff i k (e ab.1, e ab.2)).mpr (by simpa using hab),
        (hrel ab.1 ab.2).mp hasym.1, fun h => hasym.2 ((hrel ab.2 ab.1).mpr h)⟩
  have hunc_iff : ∀ ik : W × W,
      ik ∈ asymUncoveredNonArcs B.rel ↔
        (e.symm ik.1, e.symm ik.2) ∈ asymUncoveredNonArcs A.rel := by
    intro ik
    simp only [mem_asymUncoveredNonArcs, hrel_symm, hcov_iff]
  have hcovN_iff : ∀ ik : W × W,
      ik ∈ asymCoveredNonArcs B.rel ↔
        (e.symm ik.1, e.symm ik.2) ∈ asymCoveredNonArcs A.rel := by
    intro ik
    simp only [mem_asymCoveredNonArcs, hrel_symm, hcov_iff]
  have hasym_iff : ∀ ab : W × W,
      ab ∈ asymArcs B.rel ↔ (e.symm ab.1, e.symm ab.2) ∈ asymArcs A.rel := by
    intro ab
    simp only [mem_asymArcs, asymRel, hrel_symm]
  have hsym_iff : ∀ ab : W × W,
      ab ∈ symNonEdges B.rel ↔ (e.symm ab.1, e.symm ab.2) ∈ symNonEdges A.rel := by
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
        ∑ ab ∈ symGamma B.rel i k, cert.f (eqP (i, k)) (eqP ab) =
          ∑ ab ∈ symGamma A.rel (e.symm i) (e.symm k), cert.f (e.symm i, e.symm k) ab :=
      Finset.sum_equiv eqP (fun ab => hsymgam_iff i k ab) (fun _ _ => rfl)
    rw [hsum]
    simpa using cert.supply_sym_le (e.symm i) (e.symm k) ((hunc_iff (i, k)).mp hik)
  · have hsum :
        ∑ ik ∈ (asymUncoveredNonArcs B.rel).filter (fun ik => (a, b) ∈ symGamma B.rel ik.1 ik.2),
            cert.f (eqP ik) (eqP (a, b)) =
          ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
              (fun ik => (e.symm a, e.symm b) ∈ symGamma A.rel ik.1 ik.2),
            cert.f ik (e.symm a, e.symm b) := by
      refine Finset.sum_equiv eqP ?_ (fun _ _ => rfl)
      rintro ⟨i', k'⟩
      simp only [Finset.mem_filter, eqP, Equiv.prodCongr_apply, Prod.map_apply, hunc_iff,
        hsymgam_iff]
    rw [hsum]
    simpa [eqP] using cert.demand_sym_ge (e.symm a) (e.symm b) ((hsym_iff (a, b)).mp hab)
  · have h1 :
        ∑ ab ∈ asymArcs B.rel, p ab.1 * w ab.2 =
          ∑ ab ∈ asymArcs A.rel, p (e ab.1) * w (e ab.2) :=
      Finset.sum_equiv eqP hasym_iff (fun ab _ => by simp [eqP])
    have h2 :
        ∑ ab ∈ symNonEdges B.rel, cert.u (eqP ab) = ∑ ab ∈ symNonEdges A.rel, cert.u ab :=
      Finset.sum_equiv eqP hsym_iff (fun _ _ => rfl)
    have h3 :
        ∑ ik ∈ asymCoveredNonArcs B.rel, p ik.1 * w ik.2 =
          ∑ ik ∈ asymCoveredNonArcs A.rel, p (e ik.1) * w (e ik.2) :=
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

private lemma univGamma_lexRel_same_implies_same {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩) :
    e.1.1 = i ∧ e.2.1 = i := by
  have he' := (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ e).mp he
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

private lemma univGamma_lexRel_ne_implies_ne {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) (hnAik : ¬ A.rel i k)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩) :
    e.1.1 ≠ e.2.1 ∧ (e.1.1, e.2.1) ∈ univGamma A.rel i k := by
  have he' := (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩ e).mp he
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
  refine ⟨hab, (mem_univGamma A.rel i k (e.1.1, e.2.1)).mpr ⟨hab, ?_, ?_⟩⟩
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
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i) :
    (⟨i, u⟩, ⟨i, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel ↔
      (u, v) ∈ asymCoveredNonArcs (H i).rel := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_same]
  constructor
  · rintro ⟨hnuv, ⟨⟨a, x⟩, ⟨b, y⟩⟩, he, hasym⟩
    have h := univGamma_lexRel_same_implies_same A H i u v he
    dsimp only at h
    rcases h with ⟨ha, hb⟩
    subst a b
    have he' := (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mp he
    refine ⟨hnuv, (x, y), (mem_univGamma (H i).rel u v (x, y)).mpr ?_,
      (lexRel_same A H i x y).mp hasym.1, (lexRel_same A H i y x).not.mp hasym.2⟩
    refine ⟨fun h => he'.1 (by dsimp only at h ⊢; rw [h]),
      (lexRel_same A H i y x).not.mp he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(lexRel_same A H i u x).mp h1, eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩
    · exact Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2, (lexRel_same A H i y v).mp h2⟩
  · rintro ⟨hnuv, ⟨x, y⟩, he, hasym⟩
    have he' := (mem_univGamma (H i).rel u v (x, y)).mp he
    refine ⟨hnuv, (⟨i, x⟩, ⟨i, y⟩),
      (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mpr ?_,
      (lexRel_same A H i x y).mpr hasym.1, (lexRel_same A H i y x).not.mpr hasym.2⟩
    refine ⟨fun h => he'.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
      (lexRel_same A H i y x).not.mpr he'.2.1, ?_⟩
    rcases he'.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨(lexRel_same A H i u x).mpr h1, rfl⟩
    · exact Or.inr ⟨rfl, (lexRel_same A H i y v).mpr h2⟩

private lemma asymCovered_lexRel_ne_iff {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (hF : ∀ i : I, Nonempty (F i))
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) :
    (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel ↔
      (i, k) ∈ asymCoveredNonArcs A.rel := by
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_ne A H hik]
  constructor
  · rintro ⟨hnAik, e, he, hasym⟩
    obtain ⟨hne, hproj⟩ := univGamma_lexRel_ne_implies_ne A H hik u v hnAik he
    refine ⟨hnAik, (e.1.1, e.2.1), hproj, ?_, ?_⟩
    · exact (lexRel_ne A H hne e.1.2 e.2.2).mp hasym.1
    · exact (lexRel_ne A H hne.symm e.2.2 e.1.2).not.mp hasym.2
  · rintro ⟨hnAik, ⟨a, b⟩, hab, hasym⟩
    have hab' := (mem_univGamma A.rel i k (a, b)).mp hab
    rcases hab'.2.2 with ⟨hAia, hbk⟩ | ⟨hai, hAbk⟩
    · dsimp only at hbk
      subst b
      have hai : a ≠ i := fun h => hnAik (h ▸ hasym.1)
      obtain ⟨x⟩ := hF a
      refine ⟨hnAik, (⟨a, x⟩, ⟨k, v⟩),
        (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩ _).mpr ?_,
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
        (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩ _).mpr ?_,
        (lexRel_ne A H hab'.1 u y).mpr hasym.1,
        (lexRel_ne A H hab'.1.symm y u).not.mpr hasym.2⟩
      refine ⟨fun h => hab'.1 (congrArg Sigma.fst h),
        (lexRel_ne A H hab'.1.symm y u).not.mpr hab'.2.1,
        Or.inr ⟨rfl, (lexRel_ne A H hbk y v).mpr hAbk⟩⟩

private lemma asymUncovered_lexRel_same_iff {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i) :
    (⟨i, u⟩, ⟨i, v⟩) ∈ asymUncoveredNonArcs (lexRel A H).rel ↔
      (u, v) ∈ asymUncoveredNonArcs (H i).rel := by
  have hcov := asymCovered_lexRel_same_iff A H i u v
  rw [mem_asymCoveredNonArcs, mem_asymCoveredNonArcs, lexRel_same] at hcov
  rw [mem_asymUncoveredNonArcs, mem_asymUncoveredNonArcs, lexRel_same]
  dsimp only at hcov ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mpr ⟨h1, hc⟩).2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hc => h2 (hcov.mp ⟨h1, hc⟩).2⟩

private lemma asymUncovered_lexRel_ne_iff {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (hF : ∀ i : I, Nonempty (F i))
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) :
    (⟨i, u⟩, ⟨k, v⟩) ∈ asymUncoveredNonArcs (lexRel A H).rel ↔
      (i, k) ∈ asymUncoveredNonArcs A.rel := by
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
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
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
      have huncH : (u, v) ∈ asymUncoveredNonArcs (H i).rel :=
        (asymUncovered_lexRel_same_iff A H i u v).mp hik
      have hsum :
          ∑ e ∈ symGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩, Flex (⟨i, u⟩, ⟨i, v⟩) e =
            pA i * ∑ e' ∈ symGamma (H i).rel u v, (cH i).f (u, v) e' := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e he =>
          have h := univGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he).1
          (h.1 ▸ e.1.2, h.2 ▸ e.2.2)) ?_ ?_ ?_ ?_
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have he_s := (mem_symGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mp he
          have h := univGamma_lexRel_same_implies_same A H i u v he_s.1
          dsimp only at h
          rcases h with ⟨ha, hb⟩
          subst a b
          have he' := (mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mp he_s.1
          refine (mem_symGamma (H i).rel u v (x, y)).mpr
            ⟨(mem_univGamma (H i).rel u v (x, y)).mpr ?_, (lexRel_same A H i x y).not.mp he_s.2⟩
          refine ⟨fun h => he'.1 (by dsimp only at h ⊢; rw [h]),
            (lexRel_same A H i y x).not.mp he'.2.1, ?_⟩
          rcases he'.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(lexRel_same A H i u x).mp h1, eq_of_heq (Sigma.mk.inj_iff.mp h2).2⟩
          · exact Or.inr ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2, (lexRel_same A H i y v).mp h2⟩
        · intro ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ he₁ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩ he₂ hEq
          have h₁ := univGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he₁).1
          have h₂ := univGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he₂).1
          dsimp only at h₁ h₂
          rcases h₁ with ⟨rfl, rfl⟩
          rcases h₂ with ⟨rfl, rfl⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          rfl
        · intro ⟨x, y⟩ hxy
          have hxy_s := (mem_symGamma (H i).rel u v (x, y)).mp hxy
          have hxy' := (mem_univGamma (H i).rel u v (x, y)).mp hxy_s.1
          refine ⟨(⟨i, x⟩, ⟨i, y⟩), (mem_symGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mpr
            ⟨(mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩ _).mpr ?_,
              (lexRel_same A H i x y).not.mpr hxy_s.2⟩, rfl⟩
          refine ⟨fun h => hxy'.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
            (lexRel_same A H i y x).not.mpr hxy'.2.1, ?_⟩
          rcases hxy'.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨(lexRel_same A H i u x).mpr h1, rfl⟩
          · exact Or.inr ⟨rfl, (lexRel_same A H i y v).mpr h2⟩
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have h := univGamma_lexRel_same_implies_same A H i u v
            ((mem_symGamma _ _ _ _).mp he).1
          dsimp only at h
          rcases h with ⟨rfl, rfl⟩
          simp [Flex]
      rw [hsum]
      calc
        pA i * ∑ e' ∈ symGamma (H i).rel u v, (cH i).f (u, v) e'
            ≤ pA i * (pH i u * w ⟨i, v⟩) :=
          mul_le_mul_of_nonneg_left ((cH i).supply_sym_le u v huncH) (hpA i)
        _ = (pA i * pH i u) * w ⟨i, v⟩ := by ring
    · -- Inter-fiber supply: `i ≠ k`.
      have huncA : (i, k) ∈ asymUncoveredNonArcs A.rel :=
        (asymUncovered_lexRel_ne_iff hF_ne A H hik_eq u v).mp hik
      have hnAik : ¬ A.rel i k := (mem_asymUncoveredNonArcs A.rel (i, k)).mp huncA |>.1
      have hmaps :
          ∀ e ∈ symGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩,
            (e.1.1, e.2.1) ∈ symGamma A.rel i k := by
        intro e he
        have he_s := (mem_symGamma _ _ _ _).mp he
        obtain ⟨hne, hproj⟩ := univGamma_lexRel_ne_implies_ne A H hik_eq u v hnAik he_s.1
        exact (mem_symGamma A.rel i k _).mpr
          ⟨hproj, (lexRel_ne A H hne e.1.2 e.2.2).not.mp he_s.2⟩
      have hgroup := (Finset.sum_fiberwise_of_maps_to hmaps
        (fun e => Flex (⟨i, u⟩, ⟨k, v⟩) e)).symm
      rw [hgroup]
      have hfiber_le :
          ∀ ab ∈ symGamma A.rel i k,
            ∑ e ∈ (symGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
              cA.f (i, k) ab * pH i u * wNorm k v := by
        rintro ⟨a, b⟩ hab
        have hbase := (mem_univGamma A.rel i k (a, b)).mp ((mem_symGamma A.rel i k (a, b)).mp hab).1
        by_cases ha : a = i
        · rcases ha with rfl
          by_cases hb : b = k
          · rcases hb with rfl
            have hle :
                ∑ e ∈ (symGamma (lexRel A H).rel ⟨a, u⟩ ⟨b, v⟩).filter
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
                ∑ e ∈ (symGamma (lexRel A H).rel ⟨a, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨a, u⟩, ⟨k, v⟩) e ≤
                  ∑ y : F b, cA.f (a, k) (a, b) * pH a u * wNorm b y * wNorm k v := by
              calc
                ∑ e ∈ (symGamma (lexRel A H).rel ⟨a, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨a, u⟩, ⟨k, v⟩) e
                    ≤ ∑ e ∈ Finset.univ.image
                        (fun y : F b => ((⟨a, u⟩ : Σ j, F j), (⟨b, y⟩ : Σ j, F j))),
                      Flex (⟨a, u⟩, ⟨k, v⟩) e := by
                  refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e)
                    (fun ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne => ?_)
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
              ∑ e ∈ (symGamma (lexRel A H).rel ⟨i, u⟩ ⟨b, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨i, u⟩, ⟨b, v⟩) e ≤
                ∑ x : F a, cA.f (i, b) (a, b) * pH i u * pH a x * wNorm b v := by
            calc
              ∑ e ∈ (symGamma (lexRel A H).rel ⟨i, u⟩ ⟨b, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, b)), Flex (⟨i, u⟩, ⟨b, v⟩) e
                  ≤ ∑ e ∈ Finset.univ.image
                      (fun x : F a => ((⟨a, x⟩ : Σ j, F j), (⟨b, v⟩ : Σ j, F j))),
                    Flex (⟨i, u⟩, ⟨b, v⟩) e := by
                refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e)
                  (fun ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne => ?_)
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
        ∑ ab ∈ symGamma A.rel i k,
            ∑ e ∈ (symGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
              (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e
            ≤ ∑ ab ∈ symGamma A.rel i k, cA.f (i, k) ab * pH i u * wNorm k v :=
          Finset.sum_le_sum hfiber_le
        _ = (∑ ab ∈ symGamma A.rel i k, cA.f (i, k) ab) * (pH i u * wNorm k v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (pA i * W k) * (pH i u * wNorm k v) :=
          mul_le_mul_of_nonneg_right (cA.supply_sym_le i k huncA)
            (mul_nonneg (hpH i u) (hwNorm_nonneg k v))
        _ = (pA i * pH i u) * (wNorm k v * W k) := by ring
        _ = (pA i * pH i u) * w ⟨k, v⟩ := by rw [hwNorm_mul_W k v]
  · -- `(D_sym)` at `(⟨a, x⟩, ⟨b, y⟩) ∈ symNonEdges (lexRel A H).rel`.
    by_cases hab_eq : a = b
    · rcases hab_eq with rfl
      have hsymH : (x, y) ∈ symNonEdges (H a).rel := by
        have h := (mem_symNonEdges (lexRel A H).rel _).mp hab
        dsimp only at h
        exact (mem_symNonEdges (H a).rel (x, y)).mpr
          ⟨fun hxy => h.1 (by dsimp only at hxy; rw [hxy]), (lexRel_same A H a x y).not.mp h.2.1,
            (lexRel_same A H a y x).not.mp h.2.2⟩
      have hdemH := cH a |>.demand_sym_ge x y hsymH
      have hu_eq : Ulex (⟨a, x⟩, ⟨a, y⟩) = pA a * (cH a).u (x, y) := by simp [Ulex]
      have hflow_ge :
          pA a * ∑ ik ∈ (asymUncoveredNonArcs (H a).rel).filter
              (fun ik => (x, y) ∈ symGamma (H a).rel ik.1 ik.2), (cH a).f ik (x, y) ≤
            ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H).rel).filter
              (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H).rel ik.1 ik.2),
              Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
        rw [Finset.mul_sum]
        have hbij :
            ∑ ik ∈ (asymUncoveredNonArcs (H a).rel).filter
                (fun ik => (x, y) ∈ symGamma (H a).rel ik.1 ik.2),
              pA a * (cH a).f ik (x, y) =
            ∑ ik ∈ ((asymUncoveredNonArcs (lexRel A H).rel).filter
                (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ symGamma (lexRel A H).rel ik.1 ik.2)).filter
                (fun ik => ik.1.1 = a ∧ ik.2.1 = a),
              Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
          refine Finset.sum_bij (fun ik _ => (⟨a, ik.1⟩, ⟨a, ik.2⟩)) ?_ ?_ ?_ ?_
          · intro ⟨u, v⟩ huv
            obtain ⟨huncH, hgamH⟩ := Finset.mem_filter.mp huv
            have hgamH_s := (mem_symGamma (H a).rel u v (x, y)).mp hgamH
            have hgamH' := (mem_univGamma (H a).rel u v (x, y)).mp hgamH_s.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(asymUncovered_lexRel_same_iff A H a u v).mpr huncH,
                (mem_symGamma (lexRel A H).rel ⟨a, u⟩ ⟨a, v⟩ _).mpr
                  ⟨(mem_univGamma (lexRel A H).rel ⟨a, u⟩ ⟨a, v⟩ _).mpr ?_,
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
            have hgamG_s := (mem_symGamma (lexRel A H).rel ⟨a, u⟩ ⟨a, v⟩ _).mp hgamG
            have hgamG' := (mem_univGamma (lexRel A H).rel ⟨a, u⟩ ⟨a, v⟩ _).mp hgamG_s.1
            refine ⟨(u, v), Finset.mem_filter.mpr
              ⟨(asymUncovered_lexRel_same_iff A H a u v).mp huncG,
                (mem_symGamma (H a).rel u v (x, y)).mpr
                  ⟨(mem_univGamma (H a).rel u v (x, y)).mpr ?_,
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
      linarith
    · -- Inter-fiber demand: `a ≠ b`.
      by_cases hWb : W b = 0
      · have hwby : w ⟨b, y⟩ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw ⟨b, z⟩)).mp hWb y (Finset.mem_univ y)
        rw [hwby, mul_zero]
        exact add_nonneg (hUlex_nonneg _) (Finset.sum_nonneg (fun ik _ => hFlex_nonneg ik _))
      · have hsymA : (a, b) ∈ symNonEdges A.rel := by
          have h := (mem_symNonEdges (lexRel A H).rel _).mp hab
          exact (mem_symNonEdges A.rel (a, b)).mpr
            ⟨hab_eq, (lexRel_ne A H hab_eq x y).not.mp h.2.1,
              (lexRel_ne A H (Ne.symm hab_eq) y x).not.mp h.2.2⟩
        have hdemA := cA.demand_sym_ge a b hsymA
        have hu_eq : Ulex (⟨a, x⟩, ⟨b, y⟩) = cA.u (a, b) * pH a x * wNorm b y := by
          simp [Ulex, hab_eq]
        have hflow_ge :
            (∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
                (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2),
                cA.f ik (a, b)) * (pH a x * wNorm b y) ≤
              ∑ ik ∈ (asymUncoveredNonArcs (lexRel A H).rel).filter
                  (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H).rel ik.1 ik.2),
                Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
          rw [Finset.sum_mul]
          have hmaps :
              ∀ ik ∈ ((asymUncoveredNonArcs (lexRel A H).rel).filter
                  (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H).rel ik.1 ik.2)),
                (ik.1.1, ik.2.1) ∈ (asymUncoveredNonArcs A.rel).filter
                  (fun ik => (a, b) ∈ symGamma A.rel ik.1 ik.2) := by
            rintro ⟨⟨i₁, u₁⟩, ⟨i₂, u₂⟩⟩ hik
            obtain ⟨huncG, hgamG⟩ := Finset.mem_filter.mp hik
            have hgamG_s := (mem_symGamma _ _ _ _).mp hgamG
            have hne_ik : i₁ ≠ i₂ := by
              intro hsame
              subst hsame
              have h := univGamma_lexRel_same_implies_same A H i₁ u₁ u₂ hgamG_s.1
              exact hab_eq (h.1.trans h.2.symm)
            have huncA := (asymUncovered_lexRel_ne_iff hF_ne A H hne_ik u₁ u₂).mp huncG
            have hnAik := (mem_asymUncoveredNonArcs A.rel (i₁, i₂)).mp huncA |>.1
            have hproj := (univGamma_lexRel_ne_implies_ne A H hne_ik u₁ u₂ hnAik hgamG_s.1).2
            exact Finset.mem_filter.mpr ⟨huncA, (mem_symGamma A.rel _ _ (a, b)).mpr
              ⟨hproj, ((mem_symNonEdges A.rel (a, b)).mp hsymA).2.1⟩⟩
          rw [(Finset.sum_fiberwise_of_maps_to hmaps
            (fun ik => Flex ik (⟨a, x⟩, ⟨b, y⟩))).symm]
          refine Finset.sum_le_sum (fun ⟨i, k⟩ hik => ?_)
          obtain ⟨huncA, hgamA⟩ := Finset.mem_filter.mp hik
          have hgamA' :=
            (mem_univGamma A.rel i k (a, b)).mp ((mem_symGamma A.rel i k (a, b)).mp hgamA).1
          have hik_ne : i ≠ k := fun h =>
            (mem_asymUncoveredNonArcs A.rel (i, k)).mp huncA |>.1 (h ▸ A.refl i)
          by_cases ha_i : a = i
          · rcases ha_i with rfl
            by_cases hb_k : b = k
            · rcases hb_k with rfl
              have hmem : (⟨a, x⟩, ⟨b, y⟩) ∈
                  ((asymUncoveredNonArcs (lexRel A H).rel).filter
                    (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ symGamma (lexRel A H).rel ik.1 ik.2)).filter
                    (fun ik => (ik.1.1, ik.2.1) = (a, b)) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨(asymUncovered_lexRel_ne_iff hF_ne A H hik_ne x y).mpr huncA,
                    (mem_symGamma (lexRel A H).rel ⟨a, x⟩ ⟨b, y⟩ _).mpr
                      ⟨(mem_univGamma (lexRel A H).rel ⟨a, x⟩ ⟨b, y⟩ _).mpr
                        ⟨fun h => hab_eq (congrArg Sigma.fst h),
                          (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                          Or.inl ⟨(lexRel A H).refl _, rfl⟩⟩,
                        (lexRel_ne A H hab_eq x y).not.mpr
                          ((mem_symNonEdges A.rel (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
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
                  change ∑ e ∈ symGamma A.rel a k, cA.f (a, k) e ≤ pA a * W k at hsupply0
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
                  (mem_symGamma (lexRel A H).rel ⟨a, x⟩ ⟨k, v⟩ _).mpr
                    ⟨(mem_univGamma (lexRel A H).rel ⟨a, x⟩ ⟨k, v⟩ _).mpr
                      ⟨fun h => hab_eq (congrArg Sigma.fst h),
                        (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                        Or.inr ⟨rfl, (lexRel_ne A H hb_k y v).mpr hAbk⟩⟩,
                      (lexRel_ne A H hab_eq x y).not.mpr
                        ((mem_symNonEdges A.rel (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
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
                (mem_symGamma (lexRel A H).rel ⟨i, u⟩ ⟨b, y⟩ _).mpr
                  ⟨(mem_univGamma (lexRel A H).rel ⟨i, u⟩ ⟨b, y⟩ _).mpr
                    ⟨fun h => hab_eq (congrArg Sigma.fst h),
                      (lexRel_ne A H (Ne.symm hab_eq) y x).not.mpr hgamA'.2.1,
                      Or.inl ⟨(lexRel_ne A H (Ne.symm ha_i) u x).mpr hAia, rfl⟩⟩,
                    (lexRel_ne A H hab_eq x y).not.mpr
                      ((mem_symNonEdges A.rel (a, b)).mp hsymA).2.1⟩⟩, rfl⟩
        have hmul := mul_le_mul_of_nonneg_right hdemA (mul_nonneg (hpH a x) (hwNorm_nonneg b y))
        have hLHS : (pA a * W b) * (pH a x * wNorm b y) = (pA a * pH a x) * w ⟨b, y⟩ := by
          calc
            (pA a * W b) * (pH a x * wNorm b y) = (pA a * pH a x) * (wNorm b y * W b) := by ring
            _ = (pA a * pH a x) * w ⟨b, y⟩ := by rw [hwNorm_mul_W b y]
        rw [hLHS, add_mul] at hmul
        rw [hu_eq]
        linarith
  · -- `(Pool)` balance verification for `lexRel A H`.
    have hasym_split :
        ∑ e ∈ asymArcs (lexRel A H).rel, (pA e.1.1 * pH e.1.1 e.1.2) * w e.2 =
          (∑ i : I, pA i * ∑ e ∈ asymArcs (H i).rel, pH i e.1 * w ⟨i, e.2⟩) +
            ∑ e ∈ asymArcs A.rel, pA e.1 * W e.2 := by
      rw [asymArcs, Finset.sum_filter, Finset.sum_product]
      simp_rw [Fintype.sum_sigma]
      have hsplit :
          ∀ i : I,
            ∑ x : F i, ∑ j : I, ∑ y : F j,
                (if asymRel (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ then
                  pA i * pH i x * w ⟨j, y⟩ else 0) =
              (pA i * ∑ e ∈ asymArcs (H i).rel, pH i e.1 * w ⟨i, e.2⟩) +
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
        ∑ ik ∈ asymCoveredNonArcs (lexRel A H).rel, (pA ik.1.1 * pH ik.1.1 ik.1.2) * w ik.2 =
          (∑ i : I, pA i * ∑ ik ∈ asymCoveredNonArcs (H i).rel, pH i ik.1 * w ⟨i, ik.2⟩) +
            ∑ ik ∈ asymCoveredNonArcs A.rel, pA ik.1 * W ik.2 := by
      have h1 :
          ∑ ik ∈ asymCoveredNonArcs (lexRel A H).rel, (pA ik.1.1 * pH ik.1.1 ik.1.2) * w ik.2 =
            ∑ i : I, ∑ k : I, ∑ u : F i, ∑ v : F k,
              if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel then
                pA i * pH i u * w ⟨k, v⟩ else 0 := by
        have hsub : asymCoveredNonArcs (lexRel A H).rel =
            (Finset.univ ×ˢ Finset.univ).filter
              (fun ik => ik ∈ asymCoveredNonArcs (lexRel A H).rel) := by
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
                (if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel then
                  pA i * pH i u * w ⟨k, v⟩ else 0) =
              (pA i * ∑ ik ∈ asymCoveredNonArcs (H i).rel, pH i ik.1 * w ⟨i, ik.2⟩) +
                ∑ k : I, if (i, k) ∈ asymCoveredNonArcs A.rel then pA i * W k else 0 := by
        intro i
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (· = i)
          (fun k => ∑ u : F i, ∑ v : F k,
            if (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel then
              pA i * pH i u * w ⟨k, v⟩ else 0)).symm
        rw [hpart]
        congr 1
        · have hsing : (Finset.univ : Finset I).filter (· = i) = {i} := by ext k; simp
          rw [hsing, Finset.sum_singleton]
          have hsubH : asymCoveredNonArcs (H i).rel =
              (Finset.univ ×ˢ Finset.univ).filter
                (fun ik => ik ∈ asymCoveredNonArcs (H i).rel) := by ext ik; simp
          conv_rhs => rw [hsubH]
          rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases hc : (u, v) ∈ asymCoveredNonArcs (H i).rel
          · have hc' : (⟨i, u⟩, ⟨i, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel :=
              (asymCovered_lexRel_same_iff A H i u v).mpr hc
            simp only [hc, hc', ↓reduceIte]
            ring
          · have hc' : (⟨i, u⟩, ⟨i, v⟩) ∉ asymCoveredNonArcs (lexRel A H).rel :=
              fun h => hc ((asymCovered_lexRel_same_iff A H i u v).mp h)
            simp [hc, hc']
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hki : k = i
          · rcases hki with rfl
            have hnot : (k, k) ∉ asymCoveredNonArcs A.rel := fun h =>
              ((mem_asymCoveredNonArcs A.rel (k, k)).mp h).1 (A.refl k)
            simp [hnot]
          · simp only [hki, not_false_eq_true, ↓reduceIte]
            by_cases hc : (i, k) ∈ asymCoveredNonArcs A.rel
            · simp only [hc, ↓reduceIte]
              have hiff : ∀ (u : F i) (v : F k),
                  (⟨i, u⟩, ⟨k, v⟩) ∈ asymCoveredNonArcs (lexRel A H).rel := fun u v =>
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
              have hnot : (⟨i, u⟩, ⟨k, v⟩) ∉ asymCoveredNonArcs (lexRel A H).rel := fun h =>
                hc ((asymCovered_lexRel_ne_iff hF_ne A H (Ne.symm hki) u v).mp h)
              simp [hnot]
      simp_rw [hinner, Finset.sum_add_distrib]
      congr 1
      have hsubA : asymCoveredNonArcs A.rel =
          (Finset.univ ×ˢ Finset.univ).filter (fun ik => ik ∈ asymCoveredNonArcs A.rel) := by
        ext ik; simp
      conv_rhs => rw [hsubA]
      rw [Finset.sum_filter, Finset.sum_product]
    have hu_le :
        ∑ e ∈ symNonEdges (lexRel A H).rel, Ulex e ≤
          (∑ i : I, pA i * ∑ e ∈ symNonEdges (H i).rel, (cH i).u e) +
            ∑ e ∈ symNonEdges A.rel, cA.u e := by
      have h1 :
          ∑ e ∈ symNonEdges (lexRel A H).rel, Ulex e =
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
              (pA i * ∑ e ∈ symNonEdges (H i).rel, (cH i).u e) +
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
            ≤ ∑ i : I, ((pA i * ∑ e ∈ symNonEdges (H i).rel, (cH i).u e) +
                ∑ j : I, if esymRel A.rel i j then cA.u (i, j) else 0) :=
          Finset.sum_le_sum (fun i _ => hinner i)
        _ = (∑ i : I, pA i * ∑ e ∈ symNonEdges (H i).rel, (cH i).u e) +
              ∑ e ∈ symNonEdges A.rel, cA.u e := by
          rw [Finset.sum_add_distrib, symNonEdges, Finset.sum_filter, Finset.sum_product]
    have hfib_pool :
        ∑ i : I, pA i * ((∑ e ∈ asymArcs (H i).rel, pH i e.1 * w ⟨i, e.2⟩) +
            (∑ e ∈ symNonEdges (H i).rel, (cH i).u e)) ≤
          ∑ i : I, pA i * ∑ ik ∈ asymCoveredNonArcs (H i).rel, pH i ik.1 * w ⟨i, ik.2⟩ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cH i).pool_le (hpA i))
    simp only [mul_add, Finset.sum_add_distrib] at hfib_pool
    have hpoolA := cA.pool_le
    linarith

/-- **Theorem 3B (`asymDomUnivCFZ_of_lexProduct`):**
If `A` and every fiber `H i` admit `AsymDomHallFlowCert`s (with `pA ≥ 0, ∑ pA > 0` and
`pH i ∈ Δ(F i)`), then `lexRel A H` satisfies `AsymDomUnivCFZ`. -/
theorem asymDomUnivCFZ_of_lexProduct {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i))
    (w : (Σ i : I, F i) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (pA : I → ℝ) (hpA : ∀ i : I, 0 ≤ pA i) (hpA_pos : 0 < ∑ i : I, pA i)
    (pH : ∀ i : I, F i → ℝ) (hpH : ∀ i x, 0 ≤ pH i x)
    (hpH_sum : ∀ i : I, ∑ x : F i, pH i x = 1)
    (cA : AsymDomHallFlowCert A (fun i => ∑ x : F i, w ⟨i, x⟩) pA)
    (cH : ∀ i : I, AsymDomHallFlowCert (H i) (fun x => w ⟨i, x⟩) (pH i)) :
    AsymDomUnivCFZ (lexRel A H).rel w := by
  refine asymDomHallFlowCert_implies_asymDomUnivCFZ (lexRel A H) w
    (fun u => pA u.1 * pH u.1 u.2) (fun u => mul_nonneg (hpA u.1) (hpH u.1 u.2)) ?_
    (asymDomHallFlowCert_lexProduct A H w hw pA hpA pH hpH hpH_sum cA cH)
  rw [Fintype.sum_sigma]
  have heq : ∑ i : I, ∑ x : F i, pA i * pH i x = ∑ i : I, pA i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hpH_sum i, mul_one]
  rw [heq]
  exact hpA_pos

/-! ### Theorem 3C: Universal Independent-Set Blowup `A[Δ_{w_1}, ..., Δ_{w_n}]` -/

/-- A reflexive relation `A` is oriented if it has no digons. -/
def IsOriented {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → A.rel u v → ¬ A.rel v u

/-- A reflexive relation `A` is bipartite if its strict arcs admit a proper 2-coloring. -/
def IsBipartite {V : Type*} (A : ReflRel V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, u ≠ v → A.rel u v → c u ≠ c v

/-- Universal independent-set blowup `A[Δ_{m_1}, ..., Δ_{m_n}]` replacing each vertex `i : V`
by an independent set `Δ_{m i}` of size `m i`. -/
def indepBlowupRel {V : Type*} (A : ReflRel V) (m : V → ℕ) :
    ReflRel (Σ i : V, Fin (m i)) where
  rel u v := u = v ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl _ := Or.inl rfl

/-- Lifted fractional vector `z'` on the independent-set blowup: `0` inside fibers and
`z(i, j)` between distinct fibers. -/
def liftBlowupZ {V : Type*} [DecidableEq V] {m : V → ℕ} (z : V × V → ℝ) :
    (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ :=
  fun e => if e.1.1 = e.2.1 then 0 else z (e.1.1, e.2.1)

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
      relPow (indepBlowupRel A m).rel k u v → relPow A.rel k u.1 v.1
  | 0, _, _, h => congrArg Sigma.fst h
  | k + 1, u, v, ⟨x, hux, hxv⟩ => by
    refine ⟨x.1, indepBlowup_relPow_proj A m k u x hux, ?_⟩
    rcases hxv with rfl | ⟨_, hA⟩
    · exact A.refl _
    · exact hA

/-- **Girth Preservation (`indepBlowup_preserves_girth`):**
For EVERY `q ≥ 2`, independent-set blowup preserves directed girth `> q`
(`IsCompat A.rel (relPow A.rel (q - 1))`), in particular `C_3`-freeness (`q = 3`). -/
theorem indepBlowup_preserves_girth {V : Type*} {A : ReflRel V} {q : ℕ}
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1))) (m : V → ℕ) :
    IsCompat (indepBlowupRel A m).rel (relPow (indepBlowupRel A m).rel (q - 1)) := by
  refine ⟨fun v => relPow_refl (indepBlowupRel A m) (q - 1) v, fun u v huv hvu => ?_⟩
  rcases huv with rfl | ⟨hne, hA⟩
  · rfl
  · have hproj : relPow A.rel (q - 1) v.1 u.1 := indepBlowup_relPow_proj A m (q - 1) v u hvu
    exact False.elim (hne (hgirth.2 u.1 v.1 hA hproj))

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
theorem indepBlowup_liftZ_isAsymDomZ {V : Type*} [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) {z : V × V → ℝ} (hz : IsAsymDomZ A.rel z) :
    IsAsymDomZ (indepBlowupRel A m).rel (liftBlowupZ (m := m) z) := by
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

/-- **Theorem 3C (Universal Independent-Set Blowup Row Identity, `indepBlowup_univCFZRow_eq`):**
For **EVERY** finite reflexive relation `A` (arbitrary digons and arbitrary non-edges!), every
positive integer weight vector `m : V → ℕ` (`m i > 0`), and every nonnegative `z`, the unweighted
row payoff on `A[Δ_{m_1}, ..., Δ_{m_n}]` at `liftBlowupZ z` equals the weighted row payoff on `A`
with weights `m`. -/
theorem indepBlowup_univCFZRow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e) (x : Σ i : V, Fin (m i)) :
    univCFZRow (indepBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftBlowupZ (m := m) z) x =
      univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 := by
  classical
  let A' := indepBlowupRel A m
  let z' := liftBlowupZ (m := m) z
  have hfirst :
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
        ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
    calc
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
          = ∑ y : Σ j : V, Fin (m j),
              if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
        simp only [compatEdges, one_mul, Finset.sum_filter]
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
      _ = ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
        rw [compatEdges, Finset.sum_filter]
  -- Intra-fiber non-arcs `(x, y)` (`y.1 = x.1`) only see intra-fiber edges, all carrying `0`.
  have hintra :
      ∀ y : Σ j : V, Fin (m j), y.1 = x.1 → ¬ A'.rel x y →
        (if h : (univGamma A'.rel x y).Nonempty then (univGamma A'.rel x y).sup' h z' else 0) =
          0 := by
    intro y hyx _
    have hzero : ∀ e ∈ univGamma A'.rel x y, z' e = 0 := by
      rintro ⟨a, b⟩ he
      have he' := (mem_univGamma A'.rel x y (a, b)).mp he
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
    by_cases hne : (univGamma A'.rel x y).Nonempty
    · rw [dite_eq_left hne]
      refine le_antisymm (Finset.sup'_le hne _ (fun e he => (hzero e he).le)) ?_
      obtain ⟨e, he⟩ := hne
      rw [← hzero e he]
      exact Finset.le_sup' z' he
    · rw [dite_eq_right hne]
  -- Inter-fiber non-arcs `(x, y)` (`y.1 ≠ x.1`) have exact equality of `sup'`.
  have hinter :
      ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
        (if h : (univGamma A'.rel x y).Nonempty then (univGamma A'.rel x y).sup' h z' else 0) =
          (if h : (univGamma A.rel x.1 y.1).Nonempty then
            (univGamma A.rel x.1 y.1).sup' h z else 0) := by
    intro y hyx _
    refine le_antisymm ?_ ?_
    · by_cases hne : (univGamma A'.rel x y).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        by_cases heq : e.1.1 = e.2.1
        · simp only [z', liftBlowupZ, heq, ↓reduceIte]
          exact nonneg_dite_sup' hz
        · have he' := (mem_univGamma A'.rel x y e).mp he
          have hproj : (e.1.1, e.2.1) ∈ univGamma A.rel x.1 y.1 := by
            refine (mem_univGamma A.rel x.1 y.1 (e.1.1, e.2.1)).mpr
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
    · by_cases hne : (univGamma A.rel x.1 y.1).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun ⟨a, b⟩ he => ?_)
        have he' := (mem_univGamma A.rel x.1 y.1 (a, b)).mp he
        rcases he'.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · by_cases hax : a = x.1
          · rcases hax with rfl
            have hmem : (x, y) ∈ univGamma A'.rel x y := by
              refine (mem_univGamma A'.rel x y (x, y)).mpr
                ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, rfl⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact hyx (congrArg Sigma.fst h1)
              · exact he'.2.1 h2
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftBlowupZ, Ne.symm hyx]
            rw [← hval]
            exact le_dite_sup' hmem
          · let a' : Σ j : V, Fin (m j) := ⟨a, ⟨0, hm a⟩⟩
            have hmem : (a', y) ∈ univGamma A'.rel x y := by
              refine (mem_univGamma A'.rel x y (a', y)).mpr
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
            have hmem : (x, y) ∈ univGamma A'.rel x y := by
              refine (mem_univGamma A'.rel x y (x, y)).mpr
                ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, rfl⟩⟩
              rintro (h1 | ⟨_, h2⟩)
              · exact hyx (congrArg Sigma.fst h1)
              · exact he'.2.1 h2
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftBlowupZ, Ne.symm hyx]
            rw [← hval]
            exact le_dite_sup' hmem
          · let b' : Σ j : V, Fin (m j) := ⟨b, ⟨0, hm b⟩⟩
            have hmem : (x, b') ∈ univGamma A'.rel x y := by
              refine (mem_univGamma A'.rel x y (x, b')).mpr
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
          (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
          (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
            (univGamma A.rel x.1 k).sup' h z else 0) := by
    calc
      ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
          (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0)
          = ∑ y : Σ k : V, Fin (m k),
              if ¬ A'.rel x y then
                if h : (univGamma A'.rel x y).Nonempty then
                  (univGamma A'.rel x y).sup' h z' else 0
              else 0 := by
        simp only [one_mul, Finset.sum_filter]
      _ = ∑ k : V, ∑ v : Fin (m k),
            if ¬ A'.rel x ⟨k, v⟩ then
              if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
            else 0 := Fintype.sum_sigma _
      _ = ∑ k : V,
            if ¬ A.rel x.1 k then
              (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                (univGamma A.rel x.1 k).sup' h z else 0)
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
                    if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                      (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
                  else 0)
                  = ∑ _v : Fin (m k),
                      (if h : (univGamma A.rel x.1 k).Nonempty then
                        (univGamma A.rel x.1 k).sup' h z else 0) := by
                refine Finset.sum_congr rfl (fun v _ => ?_)
                have hn : ¬ A'.rel x ⟨k, v⟩ := by rwa [hrel_iff v]
                rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
              _ = (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                    (univGamma A.rel x.1 k).sup' h z else 0) := by
                simp [Finset.sum_const, Fintype.card_fin]
      _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
            (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
              (univGamma A.rel x.1 k).sup' h z else 0) := by
        rw [Finset.sum_filter]
  simp only [univCFZRow]
  change (∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)) -
      (∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
        (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
          (univGamma A'.rel x y).sup' h z' else 0)) = _
  rw [hfirst, hsecond]

private lemma univCFZRow_scale_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) (c : ℝ) :
    univCFZRow A (fun v => c * w v) z i = c * univCFZRow A w z i := by
  classical
  simp only [univCFZRow, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => by ring)

private lemma univCFZRow_lipschitz_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w₁ w₂ : V → ℝ) {z : V × V → ℝ}
    (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) (i : V) {ε : ℝ}
    (hdiff : ∀ v : V, |w₁ v - w₂ v| ≤ ε) :
    univCFZRow A w₁ z i - univCFZRow A w₂ z i ≤ 2 * (Fintype.card V : ℝ) * ε := by
  classical
  have hM_le : ∀ k : V,
      0 ≤ (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) ∧
        (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) ≤ 1 := by
    intro k
    refine ⟨nonneg_dite_sup' (fun e => (hz e).1), ?_⟩
    by_cases hne : (univGamma A i k).Nonempty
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
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w₂ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)) -
        (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w₁ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)) ≤
        (Fintype.card V : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          (w₂ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) -
            w₁ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0))
          ≤ ∑ _k ∈ Finset.univ.filter (fun k => ¬ A i k), ε := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        set M := if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0
        have hsub : w₂ k * M - w₁ k * M = (w₂ k - w₁ k) * M := by ring
        rw [hsub]
        have habs : w₂ k - w₁ k ≤ |w₁ k - w₂ k| := by
          rw [abs_sub_comm]; exact le_abs_self _
        calc
          (w₂ k - w₁ k) * M ≤ |w₁ k - w₂ k| * M :=
            mul_le_mul_of_nonneg_right habs (hM_le k).1
          _ ≤ ε * 1 := mul_le_mul (hdiff k) (hM_le k).2 (hM_le k).1 hε
          _ = ε := mul_one ε
      _ = ((Finset.univ.filter (fun k => ¬ A i k)).card : ℝ) * ε := by simp [Finset.sum_const]
      _ ≤ (Fintype.card V : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact_mod_cast Finset.card_le_univ _
  simp only [univCFZRow]
  linarith

private lemma blowup_rational_approx {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1)
    (hpos : ∀ i : V, 0 < univCFZRow A.rel w z i) :
    ∃ (m : V → ℕ), (∀ v : V, 0 < m v) ∧
      ∀ x : Σ i : V, Fin (m i),
        0 < univCFZRow (indepBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftBlowupZ (m := m) z) x := by
  classical
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i : V => univCFZRow A.rel w z i) Finset.univ_nonempty
  set δ : ℝ := univCFZRow A.rel w z i₀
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
  rw [indepBlowup_univCFZRow_eq A m hm_pos z (fun e => (hz e).1) x]
  have hfun : (fun v : V => (m v : ℝ)) = (fun v : V => (D : ℝ) * (q v : ℝ)) := funext hm_eq
  rw [hfun, univCFZRow_scale_weight]
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hdiff : ∀ v : V, |w v - (q v : ℝ)| ≤ ε := by
    intro v
    rw [abs_le]
    constructor <;> linarith [hq_gt v, hq_lt v]
  have hlip := univCFZRow_lipschitz_weight A.rel w (fun v => (q v : ℝ)) hz x.1 hdiff
  have hbound : 2 * (Fintype.card V : ℝ) * ε = δ / 2 := by
    simp only [ε]
    field_simp [hcard_pos.ne']
    ring
  have hx_ge : δ ≤ univCFZRow A.rel w z x.1 := hmin x.1 (Finset.mem_univ x.1)
  have hq_pos_row : 0 < univCFZRow A.rel (fun v => (q v : ℝ)) z x.1 := by linarith
  exact mul_pos hD_pos_r hq_pos_row

/-- Generic unweighted ↔ real-weighted equivalence for `AsymDomUnivCFZ` on any class `P` closed
under independent-set blowups (including all reflexive, oriented, girth `> q`, and bipartite). -/
theorem unweighted_iff_realWeighted_asymDom_of_closed
    (P : ∀ (V : Type) [Fintype V] [DecidableEq V], ReflRel V → Prop)
    (hP_closed : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : ReflRel V) (m : V → ℕ),
      P V A → P (Σ i : V, Fin (m i)) (indepBlowupRel A m)) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
      P V A → AsymDomUnivCFZ A.rel (fun _ => (1 : ℝ))) ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
      P V A → (∀ v : V, 0 ≤ w v) → AsymDomUnivCFZ A.rel w) := by
  constructor
  · intro hunw V _ _ _ A w hPA hw z hz
    by_contra hpos
    push Not at hpos
    obtain ⟨m, hm_pos, hbl_pos⟩ := blowup_rational_approx A w hw z hz.1 hpos
    have : Nonempty (Σ i : V, Fin (m i)) := ⟨⟨Classical.arbitrary V, ⟨0, hm_pos _⟩⟩⟩
    obtain ⟨x, hx⟩ :=
      hunw (Σ i : V, Fin (m i)) (indepBlowupRel A m) (hP_closed V A m hPA)
        (liftBlowupZ (m := m) z) (indepBlowup_liftZ_isAsymDomZ A m hz)
    linarith [hbl_pos x]
  · intro hreal V _ _ _ A hPA
    exact hreal V A (fun _ => 1) hPA (fun _ => zero_le_one)

/-- Generic unweighted ↔ real-weighted equivalence for full `UniversalCoupledCFZ` on any class `P`
closed under independent-set blowups (including all oriented, girth `> q`, and bipartite). -/
theorem unweighted_iff_realWeighted_univCFZ_of_closed
    (P : ∀ (V : Type) [Fintype V] [DecidableEq V], ReflRel V → Prop)
    (hP_closed : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : ReflRel V) (m : V → ℕ),
      P V A → P (Σ i : V, Fin (m i)) (indepBlowupRel A m)) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
      P V A → UniversalCoupledCFZ A.rel (fun _ => (1 : ℝ))) ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
      P V A → (∀ v : V, 0 ≤ w v) → UniversalCoupledCFZ A.rel w) := by
  constructor
  · intro hunw V _ _ _ A w hPA hw z hz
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
  · intro hreal V _ _ _ A hPA
    exact hreal V A (fun _ => 1) hPA (fun _ => zero_le_one)

/-- **Theorem 3C (`unweighted_iff_realWeighted_oriented_and_asymDom`):**
Simultaneous unweighted ↔ real-weighted equivalence via Universal Independent-Set Blowup for:
1. `AsymDomUnivCFZ` across ALL finite reflexive digraphs (arbitrary digons & non-edges);
2. `UniversalCoupledCFZ` across ALL finite oriented digraphs;
3. `AsymDomUnivCFZ` across ALL finite girth-`> q` digraphs (for every `q ≥ 2`);
4. `AsymDomUnivCFZ` across ALL finite bipartite digraphs. -/
theorem unweighted_iff_realWeighted_oriented_and_asymDom :
    ((∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
        AsymDomUnivCFZ A.rel (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        (∀ v : V, 0 ≤ w v) → AsymDomUnivCFZ A.rel w)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
        IsOriented A → UniversalCoupledCFZ A.rel (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        IsOriented A → (∀ v : V, 0 ≤ w v) → UniversalCoupledCFZ A.rel w)) ∧
    (∀ q : ℕ,
      (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
        IsCompat A.rel (relPow A.rel (q - 1)) → AsymDomUnivCFZ A.rel (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        IsCompat A.rel (relPow A.rel (q - 1)) → (∀ v : V, 0 ≤ w v) → AsymDomUnivCFZ A.rel w)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V),
        IsBipartite A → AsymDomUnivCFZ A.rel (fun _ => (1 : ℝ))) ↔
      (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : ReflRel V) (w : V → ℝ),
        IsBipartite A → (∀ v : V, 0 ≤ w v) → AsymDomUnivCFZ A.rel w)) := by
  refine ⟨?_, ?_, fun q => ?_, ?_⟩
  · have h := unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
    simpa using h
  · exact unweighted_iff_realWeighted_univCFZ_of_closed
      (fun _ _ _ A => IsOriented A)
      (fun _ _ _ _ m hO => indepBlowup_preserves_oriented hO m)
  · exact unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ _ A => IsCompat A.rel (relPow A.rel (q - 1)))
      (fun _ _ _ _ m hg => indepBlowup_preserves_girth hg m)
  · exact unweighted_iff_realWeighted_asymDom_of_closed
      (fun _ _ _ A => IsBipartite A)
      (fun _ _ _ _ m hB => indepBlowup_preserves_bipartite hB m)

end StructuralReductionsAndBlowup

/-! ## Section 4: Theorem 4 (FLAGSHIP #2 — Unconditional All-Order Quasi-Transitive Closure) -/

section QuasiTransitiveClosure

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

private lemma reflTransGen_iff_exists_relPow {V : Type*} (R : V → V → Prop) (u v : V) :
    Relation.ReflTransGen R u v ↔ ∃ d : ℕ, relPow R d u v := by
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
  have hreach : ∀ u : V, ∃ d : ℕ, relPow R d r u :=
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
      change relPow R (dist y) r y at hspec
      rw [hd0] at hspec
      exact hyr hspec.symm
    have hle : dist y ≤ dist x := hx_max y (Finset.mem_univ y)
    rw [hxr, hdist_r] at hle
    omega
  let Rx : V → V → Prop := fun a b => a ≠ x ∧ b ≠ x ∧ R a b
  have hRx_symm : ∀ a b : V, Rx a b → Rx b a := fun a b ⟨h1, h2, h3⟩ => ⟨h2, h1, hR_symm a b h3⟩
  have hpath_r :
      ∀ d : ℕ, ∀ u : V, u ≠ x → relPow R d r u → d = dist u → Relation.ReflTransGen Rx r u := by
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
        have hv_spec : relPow R (dist v) r v := Nat.find_spec (hreach v)
        have hu_reach : relPow R (dist v + 1) r u := ⟨v, hv_spec, hvu⟩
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
      ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
        ∀ (A : ReflRel V), IsQuasiTransitive A →
          ∀ (w : V → ℝ), (∀ v : V, 0 ≤ w v) →
            ∃ v : V,
              Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 V _ _ hcard A hQT w hw
    classical
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hn_eq : n = 1
    · -- Base case `|V| = 1`: trivial single-vertex certificate (`f = 0, u = 0`).
      obtain ⟨v⟩ := hV_ne
      have hall_v : ∀ u : V, u = v := by
        intro u
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim u v
      have hasym_e : asymArcs A.rel = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_asymArcs, asymRel, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        rw [hall_v a, hall_v b] at h2
        exact h2 (A.refl v)
      have hsym_e : symNonEdges A.rel = ∅ := by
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
          exact ih (Fintype.card (F q)) (hF_card_lt q) (hF_card_pos q) rfl (fibRel q)
            (fun u v z h1 h2 => hQT u.1 v.1 z.1 h1 h2) (fun u => w u.1) (fun u => hw u.1)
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
          cH_q cFib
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
          (fun u => by split_ifs <;> norm_num) certS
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
theorem quasiTransitive_asymDomHallFlowCert_singleVertex {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : ReflRel V) (hQT : IsQuasiTransitive A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = v then (1 : ℝ) else 0)) :=
  quasiTransitive_asymDomHallFlowCert_aux (Fintype.card V)
    (Fintype.card_pos_iff.mpr inferInstance) rfl A hQT w hw

/-- **Theorem 4 (FLAGSHIP #2 — Unconditional All-Order Quasi-Transitive Closure,
`quasiTransitive_asymDomUnivCFZ`):**
Every finite nonempty quasi-transitive reflexive digraph `A` (strictly generalizing tournaments,
semicomplete digraphs, preorders, extended semicomplete digraphs, and iterated compositions,
with arbitrary digons!) satisfies `AsymDomUnivCFZ A.rel w` unconditionally for every `w ≥ 0`
(with single-vertex support). -/
theorem quasiTransitive_asymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hQT : IsQuasiTransitive A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    AsymDomUnivCFZ A.rel w := by
  classical
  obtain ⟨v, ⟨cert⟩⟩ := quasiTransitive_asymDomHallFlowCert_singleVertex A hQT w hw
  refine asymDomHallFlowCert_implies_asymDomUnivCFZ A w
    (fun i => if i = v then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

end QuasiTransitiveClosure

/-!
## Section 5 — Theorem 5 (FLAGSHIP #3): All-Order `Δ^+(A_asym) ≤ 1` and `Δ^-(A_asym) ≤ 1` Closure

For every finite nonempty reflexive digraph `A` (with arbitrary digons and arbitrary non-edges!)
satisfying either `∀ u, (asymOut A.rel u).card ≤ 1` or `∀ u, (asymIn A.rel u).card ≤ 1`, and every
nonnegative weight `w ≥ 0`, we construct an explicit closed-form single-vertex
`AsymDomHallFlowCert A w (e_r)` (hence `AsymDomUnivCFZ A.rel w`).
-/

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
  have hva_cov : (v0, va) ∈ asymCoveredNonArcs A.rel := by
    refine (mem_asymCoveredNonArcs A.rel (v0, va)).mpr ⟨hnonarc_ge_a va (le_refl a), ?_⟩
    have hasym_pa : asymRel A.rel pmax va := hasym_step pmax (by omega)
    refine ⟨(pmax, va), (mem_univGamma A.rel v0 va (pmax, va)).mpr ?_, hasym_pa⟩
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
  have hg_supp : ∀ k j : Fin L, g k j ≠ 0 → (v0, j) ∈ symGamma A.rel v0 k := by
    intro k j hne
    dsimp only [g] at hne
    by_cases hnk : A.rel v0 k
    · simp [hnk] at hne
    · simp only [hnk, not_false_eq_true, ↓reduceIte] at hne
      have htype0 : j = k → j.1 < L - 1 → (v0, j) ∈ symGamma A.rel v0 k := by
        rintro rfl hjlt
        have hes : esymRel A.rel v0 j := (hesym_from0 j).mpr ⟨hnk, hjlt⟩
        exact (mem_symGamma A.rel v0 j (v0, j)).mpr
          ⟨(mem_univGamma A.rel v0 j (v0, j)).mpr
            ⟨hes.1, hes.2.2, Or.inl ⟨A.refl v0, rfl⟩⟩, hes.2.1⟩
      have htype1 : a < k.1 → j.1 + 1 = k.1 → (v0, j) ∈ symGamma A.rel v0 k := by
        intro hak hjk
        have hjlt : j.1 < L - 1 := by omega
        have hnj : ¬ A.rel v0 j := hnonarc_ge_a j (by omega)
        have hes : esymRel A.rel v0 j := (hesym_from0 j).mpr ⟨hnj, hjlt⟩
        have hAjk : A.rel j k := by
          have hk_eq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext hjk.symm
          rw [hk_eq]
          exact (hasym_step j (by omega)).1
        exact (mem_symGamma A.rel v0 k (v0, j)).mpr
          ⟨(mem_univGamma A.rel v0 k (v0, j)).mpr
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
  -- Column sum lower bound: for every `(v0, j) ∈ symNonEdges A.rel`, `w j ≤ ∑ k, g k j`.
  have hcol_ge : ∀ j : Fin L, (v0, j) ∈ symNonEdges A.rel → w j ≤ ∑ k : Fin L, g k j := by
    intro j hj
    have hes := (hesym_from0 j).mp ((mem_symNonEdges A.rel (v0, j)).mp hj)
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
  -- Construct `f` and `u` by routing `asymCoveredAt A.rel v0` into global-pool overflow `u`.
  let f : (Fin L × Fin L) → (Fin L × Fin L) → ℝ := fun ik e =>
    if ik.1 = v0 ∧ e.1 = v0 ∧ ik ∈ asymUncoveredNonArcs A.rel then g ik.2 e.2 else 0
  let u : Fin L × Fin L → ℝ := fun e =>
    if e.1 = v0 then ∑ k ∈ asymCoveredAt A.rel v0, g k e.2 else 0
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
  · -- `(S_sym)` at `(i, k) ∈ asymUncoveredNonArcs A.rel`.
    by_cases hi : i = v0
    · subst hi
      simp only [v0, ↓reduceIte, one_mul]
      calc
        ∑ e ∈ symGamma A.rel v0 k, f (v0, k) e
            = ∑ e ∈ (symGamma A.rel v0 k).filter (fun e => e.1 = v0), g k e.2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases he : e.1 = v0 <;> simp [f, hik, he]
        _ = ∑ j ∈ ((symGamma A.rel v0 k).filter (fun e => e.1 = v0)).image Prod.snd, g k j := by
              symm
              rw [Finset.sum_image]
              intro e₁ he₁ e₂ he₂ heq
              exact Prod.ext
                ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
        _ ≤ ∑ j : Fin L, g k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg_nn k j)
        _ ≤ w k := hrow_le k
    · have h0 : ∑ e ∈ symGamma A.rel i k, f (i, k) e = 0 :=
        Finset.sum_eq_zero (fun e _ => by simp [f, hi])
      rw [h0]
      simp only [v0] at hi
      simp [hi]
  · -- `(D_sym)` at `(a', b') ∈ symNonEdges A.rel`.
    by_cases ha' : a' = v0
    · subst ha'
      simp only [v0, ↓reduceIte, one_mul]
      have hu_eq : u (v0, b') = ∑ k ∈ asymCoveredAt A.rel v0, g k b' := by simp [u]
      have hunc_le :
          ∑ k ∈ asymUncoveredAt A.rel v0, g k b' ≤
            ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
                (fun ik => (v0, b') ∈ symGamma A.rel ik.1 ik.2),
              f ik (v0, b') := by
        calc
          ∑ k ∈ asymUncoveredAt A.rel v0, g k b'
              = ∑ k ∈ (asymUncoveredAt A.rel v0).filter (fun k => g k b' ≠ 0), g k b' := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                by_cases h0 : g k b' = 0 <;> simp [h0]
          _ = ∑ ik ∈ ((asymUncoveredAt A.rel v0).filter (fun k => g k b' ≠ 0)).image
                (fun k => (v0, k)), f ik (v0, b') := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl (fun k hk => ?_)
                  have hkU : (v0, k) ∈ asymUncoveredNonArcs A.rel := by
                    have h := (mem_asymUncoveredAt A.rel v0 k).mp (Finset.mem_filter.mp hk).1
                    exact (mem_asymUncoveredNonArcs A.rel (v0, k)).mpr h
                  simp [f, hkU]
                · intro _ _ _ _ h; exact congrArg Prod.snd h
          _ ≤ ∑ ik ∈ (asymUncoveredNonArcs A.rel).filter
                (fun ik => (v0, b') ∈ symGamma A.rel ik.1 ik.2),
              f ik (v0, b') := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ik _ _ => hf_nn ik _)
                intro ik hik
                rcases Finset.mem_image.mp hik with ⟨k, hk, rfl⟩
                obtain ⟨hkU, hne0⟩ := Finset.mem_filter.mp hk
                refine Finset.mem_filter.mpr ⟨?_, hg_supp k b' hne0⟩
                exact (mem_asymUncoveredNonArcs A.rel (v0, k)).mpr
                  ((mem_asymUncoveredAt A.rel v0 k).mp hkU)
      have htot :
          ∑ k : Fin L, g k b' =
            (∑ k ∈ asymCoveredAt A.rel v0, g k b') + ∑ k ∈ asymUncoveredAt A.rel v0, g k b' := by
        rw [← Finset.sum_union]
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk_not => ?_)
          by_contra hne0
          have hnk : ¬ A.rel v0 k := by
            intro hAk; apply hne0; simp [g, hAk]
          apply hk_not
          by_cases hcov : ∃ e ∈ univGamma A.rel v0 k, asymRel A.rel e.1 e.2
          · exact Finset.mem_union_left _ ((mem_asymCoveredAt A.rel v0 k).mpr ⟨hnk, hcov⟩)
          · exact Finset.mem_union_right _ ((mem_asymUncoveredAt A.rel v0 k).mpr ⟨hnk, hcov⟩)
        · rw [Finset.disjoint_left]
          intro k h1 h2
          exact ((mem_asymUncoveredAt A.rel v0 k).mp h2).2 ((mem_asymCoveredAt A.rel v0 k).mp h1).2
      linarith [hcol_ge b' hab, hu_eq, hunc_le, htot]
    · simp only [v0] at ha'
      simp only [ha', ↓reduceIte, zero_mul]
      exact add_nonneg (hu_nn _) (Finset.sum_nonneg (fun ik _ => hf_nn ik _))
  · -- `(Pool)` balance verification.
    have hasym_sum :
        ∑ e ∈ asymArcs A.rel, (if e.1 = v0 then (1 : ℝ) else 0) * w e.2 = wmin := by
      rw [Finset.sum_eq_single (v0, v1)]
      · simp [wmin]
      · rintro ⟨i, j⟩ hij hne
        by_cases hi : i = v0
        · subst hi
          have hj : j = v1 := (hasym_from0 j).mp ((mem_asymArcs A.rel (v0, j)).mp hij)
          exact False.elim (hne (Prod.ext rfl hj))
        · simp [hi]
      · intro hnot
        exact False.elim (hnot ((mem_asymArcs A.rel (v0, v1)).mpr hasym_01))
    have hu_sum_le :
        ∑ e ∈ symNonEdges A.rel, u e ≤
          ∑ k ∈ asymCoveredAt A.rel v0, ∑ j : Fin L, g k j := by
      calc
        ∑ e ∈ symNonEdges A.rel, u e
            = ∑ e ∈ (symNonEdges A.rel).filter (fun e => e.1 = v0), u e := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases he : e.1 = v0 <;> simp [u, he]
        _ = ∑ j ∈ ((symNonEdges A.rel).filter (fun e => e.1 = v0)).image Prod.snd,
              ∑ k ∈ asymCoveredAt A.rel v0, g k j := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl (fun e he => ?_)
                have h1 := (Finset.mem_filter.mp he).2
                simp [u, h1]
              · intro e₁ he₁ e₂ he₂ heq
                exact Prod.ext
                  ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
        _ ≤ ∑ j : Fin L, ∑ k ∈ asymCoveredAt A.rel v0, g k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => Finset.sum_nonneg (fun k _ => hg_nn k j))
        _ = ∑ k ∈ asymCoveredAt A.rel v0, ∑ j : Fin L, g k j := Finset.sum_comm
    have hva_at : va ∈ asymCoveredAt A.rel v0 :=
      (mem_asymCoveredAt A.rel v0 va).mpr ((mem_asymCoveredNonArcs A.rel (v0, va)).mp hva_cov)
    have hcov_bound :
        wmin + ∑ k ∈ asymCoveredAt A.rel v0, ∑ j : Fin L, g k j ≤
          ∑ k ∈ asymCoveredAt A.rel v0, w k := by
      rw [← Finset.add_sum_erase _ _ hva_at, ← Finset.add_sum_erase _ _ hva_at]
      have hrest :
          ∑ k ∈ (asymCoveredAt A.rel v0).erase va, ∑ j : Fin L, g k j ≤
            ∑ k ∈ (asymCoveredAt A.rel v0).erase va, w k :=
        Finset.sum_le_sum (fun k _ => hrow_le k)
      linarith [hrow_va, hrest]
    have hcov_eq :
        ∑ ik ∈ asymCoveredNonArcs A.rel, (if ik.1 = v0 then (1 : ℝ) else 0) * w ik.2 =
          ∑ k ∈ asymCoveredAt A.rel v0, w k := by
      rw [← Finset.sum_filter_of_ne (p := fun ik => ik.1 = v0)]
      · refine Finset.sum_bij (fun ik _ => ik.2) ?_ ?_ ?_ ?_
        · intro ik hik
          obtain ⟨hc, h1⟩ := Finset.mem_filter.mp hik
          rw [← h1]
          exact (mem_asymCoveredAt A.rel ik.1 ik.2).mpr ((mem_asymCoveredNonArcs A.rel ik).mp hc)
        · intro ik₁ h₁ ik₂ h₂ heq
          exact Prod.ext
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        · intro k hk
          refine ⟨(v0, k), Finset.mem_filter.mpr
            ⟨(mem_asymCoveredNonArcs A.rel (v0, k)).mpr ((mem_asymCoveredAt A.rel v0 k).mp hk),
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
    [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymOut A.rel u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    ∃ r : V, Nonempty (AsymDomHallFlowCert A w (fun i => if i = r then (1 : ℝ) else 0)) := by
  classical
  by_cases hsink : ∃ r : V, asymOut A.rel r = ∅
  · obtain ⟨r, hr⟩ := hsink
    let S : Finset V := {r}
    have hS_closed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u := by
      intro u hu v hv huv
      have hur : u = r := Finset.mem_singleton.mp hu
      subst hur
      by_contra hvu
      have hv_mem : v ∈ asymOut A.rel u := (mem_asymOut A.rel u v).mpr ⟨huv, hvu⟩
      rw [hr] at hv_mem
      exact Finset.notMem_empty v hv_mem
    have hrS : r ∈ S := Finset.mem_singleton_self r
    let AS := restrictRel A S
    have hsub_u : ∀ x : S, x = ⟨r, hrS⟩ := fun x =>
      Subtype.ext (Finset.mem_singleton.mp x.2)
    have hasym_e : asymArcs AS.rel = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_asymArcs, asymRel, Finset.notMem_empty, iff_false]
      rintro ⟨_, h2⟩
      rw [hsub_u a, hsub_u b] at h2
      exact h2 (AS.refl _)
    have hsym_e : symNonEdges AS.rel = ∅ := by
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
      have hne : (asymOut A.rel u).Nonempty := hsink u
      have hcard1 : (asymOut A.rel u).card = 1 := le_antisymm (hdeg u) (Finset.card_pos.mpr hne)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ asymOut A.rel u := hv ▸ Finset.mem_singleton_self v
      refine ⟨v, (mem_asymOut A.rel u v).mp hv_mem, fun z hz => ?_⟩
      have hz_mem : z ∈ asymOut A.rel u := (mem_asymOut A.rel u z).mpr hz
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

/-- **Theorem 5 (`maxOutDeg_asym_le_one_asymDomUnivCFZ`):**
Every finite nonempty reflexive digraph `A` with `Δ^+(A_asym) ≤ 1` (arbitrary digons & non-edges!)
satisfies `AsymDomUnivCFZ A.rel w` for every `w ≥ 0`. -/
theorem maxOutDeg_asym_le_one_asymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymOut A.rel u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    AsymDomUnivCFZ A.rel w := by
  classical
  obtain ⟨r, ⟨cert⟩⟩ := maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex A hdeg w hw
  refine asymDomHallFlowCert_implies_asymDomUnivCFZ A w
    (fun i => if i = r then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

/-- **Theorem 5 (FLAGSHIP #3 — Single-Vertex Closure of `Δ^-(A_asym) ≤ 1`,
`maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex`):**
For every finite nonempty reflexive digraph `A` (allowing arbitrary digons and arbitrary non-edges)
with maximum asymmetric in-degree `≤ 1` and every `w ≥ 0`, there exists a single vertex `r`
admitting an explicit single-vertex `AsymDomHallFlowCert A w (e_r)`. -/
theorem maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A.rel u).card ≤ 1)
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
  have hdegS_out : ∀ u : S, (asymOut AS.rel u).card ≤ 1 := by
    by_cases hcard1 : Fintype.card S ≤ 1
    · intro u
      have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard1
      have hemp : asymOut AS.rel u = ∅ := by
        ext v
        simp only [mem_asymOut, asymRel, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩
        rw [Subsingleton.elim u v] at h2
        exact h2 (AS.refl v)
      rw [hemp, Finset.card_empty]
      omega
    · have hcard2 : 2 ≤ Fintype.card S := by omega
      have hge1 : ∀ u : S, 1 ≤ (asymOut AS.rel u).card := by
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
        exact Finset.card_pos.mpr ⟨⟨y, hyS⟩, (mem_asymOut AS.rel u ⟨y, hyS⟩).mpr hy_asym⟩
      have hin_le : ∀ v : S, (asymIn AS.rel v).card ≤ 1 := by
        intro v
        have hsub : (asymIn AS.rel v).image Subtype.val ⊆ asymIn A.rel v.1 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (mem_asymIn A.rel v.1 u.1).mpr ((mem_asymIn AS.rel v u).mp hu)
        have hcard_eq : ((asymIn AS.rel v).image Subtype.val).card = (asymIn AS.rel v).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        rw [← hcard_eq]
        exact le_trans (Finset.card_le_card hsub) (hdeg v.1)
      have hdouble :
          ∑ u : S, (asymOut AS.rel u).card = ∑ v : S, (asymIn AS.rel v).card := by
        have h1 : ∀ u : S, (asymOut AS.rel u).card =
            ∑ v : S, if asymRel AS.rel u v then (1 : ℕ) else 0 := by
          intro u
          rw [asymOut, Finset.card_filter]
        have h2 : ∀ v : S, (asymIn AS.rel v).card =
            ∑ u : S, if asymRel AS.rel u v then (1 : ℕ) else 0 := by
          intro v
          rw [asymIn, Finset.card_filter]
        simp_rw [h1, h2]
        exact Finset.sum_comm
      have hsum_le : ∑ u : S, (asymOut AS.rel u).card ≤ Fintype.card S := by
        calc
          ∑ u : S, (asymOut AS.rel u).card = ∑ v : S, (asymIn AS.rel v).card := hdouble
          _ ≤ ∑ _v : S, (1 : ℕ) := Finset.sum_le_sum (fun v _ => hin_le v)
          _ = Fintype.card S := by simp
      intro u0
      by_contra hgt
      have hge2 : 2 ≤ (asymOut AS.rel u0).card := by omega
      have hsplit : ∑ u : S, (asymOut AS.rel u).card =
          (asymOut AS.rel u0).card + ∑ u ∈ Finset.univ.erase u0, (asymOut AS.rel u).card :=
        (Finset.add_sum_erase Finset.univ (fun u => (asymOut AS.rel u).card)
          (Finset.mem_univ u0)).symm
      have hrest : (Finset.univ.erase u0).card ≤
          ∑ u ∈ Finset.univ.erase u0, (asymOut AS.rel u).card := by
        calc
          (Finset.univ.erase u0).card = ∑ _u ∈ Finset.univ.erase u0, (1 : ℕ) := by simp
          _ ≤ ∑ u ∈ Finset.univ.erase u0, (asymOut AS.rel u).card :=
            Finset.sum_le_sum (fun u _ => hge1 u)
      have her_card : (Finset.univ.erase u0).card = Fintype.card S - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ]
      omega
  obtain ⟨rS, ⟨certS⟩⟩ := maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex AS hdegS_out
    (fun u : S => w u.1) (fun u : S => hw u.1)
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

/-- **Theorem 5 (`maxInDeg_asym_le_one_asymDomUnivCFZ`):**
Every finite nonempty reflexive digraph `A` with `Δ^-(A_asym) ≤ 1` (arbitrary digons & non-edges!)
satisfies `AsymDomUnivCFZ A.rel w` for every `w ≥ 0`. -/
theorem maxInDeg_asym_le_one_asymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A.rel u).card ≤ 1)
    (w : V → ℝ) (hw : ∀ u : V, 0 ≤ w u) :
    AsymDomUnivCFZ A.rel w := by
  classical
  obtain ⟨r, ⟨cert⟩⟩ := maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex A hdeg w hw
  refine asymDomHallFlowCert_implies_asymDomUnivCFZ A w
    (fun i => if i = r then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
  simp

/-- **Theorem 5 Transpose-Duality Link (`maxInDeg_asym_le_one_dual_transpose`):**
If `Δ^-(A_asym) ≤ 1`, then `A.transpose` has `Δ^+(A_asym^T) ≤ 1` and for every `p ≥ 0` there
exists a single vertex `r` such that `AsymDomHallFlowCert A (e_r) p` is nonempty (via
`asymDomHallFlowCert_transpose_duality`). -/
theorem maxInDeg_asym_le_one_dual_transpose {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (hdeg : ∀ u : V, (asymIn A.rel u).card ≤ 1)
    (p : V → ℝ) (hp : ∀ u : V, 0 ≤ p u) :
    ∃ r : V, Nonempty (AsymDomHallFlowCert A (fun i => if i = r then (1 : ℝ) else 0) p) := by
  classical
  have hdegT : ∀ u : V, (asymOut A.transpose.rel u).card ≤ 1 := by
    intro u
    have heq : asymOut A.transpose.rel u = asymIn A.rel u := by
      ext v
      simp only [mem_asymOut, mem_asymIn, asymRel, ReflRel.transpose]
    rw [heq]
    exact hdeg u
  obtain ⟨r, hcertT⟩ :=
    maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex A.transpose hdegT p hp
  exact ⟨r, (asymDomHallFlowCert_transpose_duality A
    (fun i => if i = r then (1 : ℝ) else 0) p).mpr hcertT⟩

end MaxAsymDegLeOneClosure

/-!
## Section 6 — Theorem 6: Atomic Separations, Sharp `n = 4` No-Go, & Residual Endomorphism

- **Theorem 6A (`ce5_asymDomHallFlowCert_v3`, `ce5_separates_asymDom_from_fullUnivCFZ`):**
  On the 5-vertex reflexive benchmark `CE5` (`w = ![4, 5, 6, 7, 9]`), full `UniversalCoupledCFZ`
  fails (every row `≥ +1/2 > 0` at a half-integral `z`), whereas `AsymDomUnivCFZ` holds with
  single-vertex support `p = e_3` (exact pool balance `5 + 4 ≤ 13`).
- **Theorem 6B (`n3_digonSym_C3_intersects`, `n4_digonSym_polytope_disjoint`):**
  Under digon-symmetrization `A ↦ A' = A ∪ {(v, u)}`, on `n = 3` (`C_3`) the polytopes always
  intersect, while at `n = 4` on `A = C_4 + (2 → 3)` with `w = ![2, 4, 7, 6]`, `e_3 ∈ P(A)` and
  `e_2 ∈ P(A')`, yet `4 · row_A(1_{E_asym}) + 7 · row_{A'}(1) = ![1, 3, 2, 2] > 0`, proving
  `P_univ^{asym}(A, w) ∩ P_univ^{asym}(A', w) = ∅`!
- **Theorem 6C (`allReflexive_residual_endomorphism_isExtPair`):**
  For EVERY reflexive relation `A` (even infinite!) and every `(H₁, H₂) ∈ Ext(A, B_0)`,
  `(A ∪ R_1 · B_0, (R_2 · A) \ D_2(A)) ∈ Ext(A, B_0)`.
-/

section SeparationsNoGoAndEndomorphism

/-- Adjacency matrix of the 5-vertex benchmark `CE5` (`C_5` + 2 digons `1 ↔ 2`, `2 ↔ 3`). -/
def ce5Mat : Fin 5 → Fin 5 → Bool :=
  ![![true, false, true, false, false],
    ![true, true, true, false, false],
    ![false, true, true, true, true],
    ![false, true, true, true, false],
    ![false, false, false, true, true]]

/-- Reflexive relation for `CE5`. -/
def ce5Rel : ReflRel (Fin 5) where
  rel i j := ce5Mat i j = true
  refl i := by fin_cases i <;> decide

/-- Exact integer weights `w = ![4, 5, 6, 7, 9]` on `CE5`. -/
def ce5W : Fin 5 → ℝ := ![4, 5, 6, 7, 9]

/-- Numerator `2 * z(e) ∈ {0, 1, 2}` of the half-integral witness refuting `UniversalCoupledCFZ`
on `(CE5, ![4, 5, 6, 7, 9])`. -/
def ce5FullZ2 : Fin 5 × Fin 5 → ℕ
  | (0, 2) => 1 | (0, 3) => 1 | (0, 4) => 1
  | (1, 0) => 2 | (1, 4) => 1
  | (2, 4) => 1
  | (3, 0) => 2 | (3, 1) => 2
  | (4, 0) => 2 | (4, 1) => 2 | (4, 3) => 2
  | _ => 0

/-- Half-integral witness `z(e) ∈ {0, 1/2, 1}` refuting full `UniversalCoupledCFZ` on `CE5`. -/
noncomputable def ce5FullZ : Fin 5 × Fin 5 → ℝ := fun e => (ce5FullZ2 e : ℝ) / 2

open Classical in
/-- Helper bounding `univCFZRow` from below via an explicit pointwise upper bound `ub` on `z` over
`univGamma A i k`. -/
private lemma univCFZRow_ge_of_ub {n : ℕ} (A : Fin n → Fin n → Prop) (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, 0 ≤ w j) (z : Fin n × Fin n → ℝ) (i : Fin n)
    (ub : Fin n → ℝ) (hub0 : ∀ k : Fin n, 0 ≤ ub k)
    (hub : ∀ k : Fin n, ¬ A i k → ∀ e ∈ univGamma A i k, z e ≤ ub k) :
    (∑ j ∈ compatEdges A i, w j * z (i, j)) -
        (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w k * ub k) ≤
      univCFZRow A w z i := by
  rw [univCFZRow]
  refine sub_le_sub_left ?_ _
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hnik : ¬ A i k := (Finset.mem_filter.mp hk).2
  refine mul_le_mul_of_nonneg_left ?_ (hw k)
  split_ifs with hne
  · exact Finset.sup'_le hne z (fun e he => hub k hnik e he)
  · exact hub0 k

/-- **Theorem 6A (`ce5_asymDomHallFlowCert_v3`):**
Explicit single-vertex `AsymDomHallFlowCert` on `(CE5, ![4, 5, 6, 7, 9])` at `v = 3`
(`f = 0`, `u(3, 0) = 4`, pool balance `5 + 4 = 9 ≤ 13`). -/
theorem ce5_asymDomHallFlowCert_v3 :
    Nonempty (AsymDomHallFlowCert ce5Rel ce5W (fun i : Fin 5 => if i = 3 then (1 : ℝ) else 0)) := by
  classical
  have hw_nn : ∀ i : Fin 5, 0 ≤ ce5W i := by
    intro i; fin_cases i <;> norm_num [ce5W]
  let u : Fin 5 × Fin 5 → ℝ := fun e => if e = (3, 0) then (4 : ℝ) else 0
  have hu_nn : ∀ e, 0 ≤ u e := fun e => by dsimp only [u]; split_ifs <;> norm_num
  refine ⟨{
    f := fun _ _ => 0
    u := u
    f_nonneg := fun _ _ => le_rfl
    u_nonneg := hu_nn
    supply_sym_le := fun i k _ => by
      simp only [Finset.sum_const_zero]
      split_ifs
      · simpa using hw_nn k
      · simp
    demand_sym_ge := fun a b hab => by
      by_cases ha : a = 3
      · subst ha
        have h3b := (mem_symNonEdges ce5Rel.rel (3, b)).mp hab
        have hb0 : b = 0 := by
          dsimp only [ce5Rel, esymRel] at h3b
          fin_cases b
          · rfl
          · exfalso; exact h3b.2.1 (by decide)
          · exfalso; exact h3b.2.1 (by decide)
          · exfalso; exact h3b.1 rfl
          · exfalso; exact h3b.2.2 (by decide)
        subst hb0
        have hnn : 0 ≤ ∑ ik ∈ (asymUncoveredNonArcs ce5Rel.rel).filter
            (fun ik => (3, 0) ∈ symGamma ce5Rel.rel ik.1 ik.2), (0 : ℝ) := by simp
        simp only [u, ↓reduceIte, one_mul, ce5W, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [ha, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        exact hu_nn (a, b)
    pool_le := by
      have hasym :
          ∑ e ∈ asymArcs ce5Rel.rel, (if e.1 = 3 then (1 : ℝ) else 0) * ce5W e.2 = 5 := by
        rw [Finset.sum_eq_single (3, 1)]
        · norm_num [ce5W]
        · rintro ⟨a, b⟩ hab hne
          by_cases ha : a = 3
          · subst ha
            have h3b := (mem_asymArcs ce5Rel.rel (3, b)).mp hab
            dsimp only [ce5Rel, asymRel] at h3b
            fin_cases b
            · exfalso; exact absurd h3b.1 (by decide)
            · exact False.elim (hne rfl)
            · exfalso; exact h3b.2 (by decide)
            · exfalso; exact h3b.2 (by decide)
            · exfalso; exact absurd h3b.1 (by decide)
          · simp [ha]
        · intro hnot
          exfalso; apply hnot
          exact (mem_asymArcs ce5Rel.rel (3, 1)).mpr (by dsimp only [ce5Rel, asymRel]; decide)
      have hu_sum : ∑ e ∈ symNonEdges ce5Rel.rel, u e = 4 := by
        rw [Finset.sum_eq_single (3, 0)]
        · simp [u]
        · intro e _ hne; simp [u, hne]
        · intro hnot
          exfalso; apply hnot
          exact (mem_symNonEdges ce5Rel.rel (3, 0)).mpr (by dsimp only [ce5Rel, esymRel]; decide)
      have hcov30 : (3, 0) ∈ asymCoveredNonArcs ce5Rel.rel := by
        refine (mem_asymCoveredNonArcs ce5Rel.rel (3, 0)).mpr ⟨by dsimp [ce5Rel]; decide, ?_⟩
        refine ⟨(1, 0), (mem_univGamma ce5Rel.rel 3 0 (1, 0)).mpr ?_, ?_⟩
        · dsimp only [ce5Rel]; exact ⟨by decide, by decide, Or.inl ⟨by decide, rfl⟩⟩
        · dsimp only [ce5Rel, asymRel]; decide
      have hcov34 : (3, 4) ∈ asymCoveredNonArcs ce5Rel.rel := by
        refine (mem_asymCoveredNonArcs ce5Rel.rel (3, 4)).mpr ⟨by dsimp [ce5Rel]; decide, ?_⟩
        refine ⟨(2, 4), (mem_univGamma ce5Rel.rel 3 4 (2, 4)).mpr ?_, ?_⟩
        · dsimp only [ce5Rel]; exact ⟨by decide, by decide, Or.inl ⟨by decide, rfl⟩⟩
        · dsimp only [ce5Rel, asymRel]; decide
      have hpair : ({(3, 0), (3, 4)} : Finset (Fin 5 × Fin 5)) ⊆ asymCoveredNonArcs ce5Rel.rel := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | h4
        · exact hcov30
        · rw [Finset.mem_singleton.mp h4]; exact hcov34
      have hcov_ge : (13 : ℝ) ≤
          ∑ ik ∈ asymCoveredNonArcs ce5Rel.rel,
            (if ik.1 = 3 then (1 : ℝ) else 0) * ce5W ik.2 := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun ik : Fin 5 × Fin 5 => (if ik.1 = 3 then (1 : ℝ) else 0) * ce5W ik.2)
          hpair (fun ik _ _ => mul_nonneg (by split_ifs <;> norm_num) (hw_nn ik.2))
        have hne30 : ((3 : Fin 5), (0 : Fin 5)) ≠ (3, 4) := by decide
        have hpval :
            (∑ ik ∈ ({(3, 0), (3, 4)} : Finset (Fin 5 × Fin 5)),
              (if ik.1 = 3 then (1 : ℝ) else 0) * ce5W ik.2) = 13 := by
          rw [Finset.sum_pair hne30]
          norm_num [ce5W]
        linarith
      linarith
  }⟩

/-- **Theorem 6A (`ce5_separates_asymDom_from_fullUnivCFZ`):**
Exact in-kernel separation between `AsymDomUnivCFZ` and full `UniversalCoupledCFZ` on `CE5`
(`w = ![4, 5, 6, 7, 9]`): `AsymDomUnivCFZ ce5Rel.rel ce5W` holds (single-vertex `p = e_3`) while
`UniversalCoupledCFZ ce5Rel.rel ce5W` FAILS (every row is `≥ 1/2 > 0` at `ce5FullZ`). -/
theorem ce5_separates_asymDom_from_fullUnivCFZ :
    AsymDomUnivCFZ ce5Rel.rel ce5W ∧ ¬ UniversalCoupledCFZ ce5Rel.rel ce5W := by
  classical
  constructor
  · obtain ⟨cert⟩ := ce5_asymDomHallFlowCert_v3
    refine asymDomHallFlowCert_implies_asymDomUnivCFZ ce5Rel ce5W
      (fun i => if i = 3 then (1 : ℝ) else 0) (fun i => by split_ifs <;> norm_num) ?_ cert
    simp
  · intro hUniv
    have hz_bd : ∀ e : Fin 5 × Fin 5, 0 ≤ ce5FullZ e ∧ ce5FullZ e ≤ 1 := by
      rintro ⟨a, b⟩
      dsimp only [ce5FullZ]
      have h2 : ce5FullZ2 (a, b) ≤ 2 := by fin_cases a <;> fin_cases b <;> decide
      have h2r : (ce5FullZ2 (a, b) : ℝ) ≤ 2 := by exact_mod_cast h2
      constructor
      · positivity
      · linarith
    have hw_nn : ∀ j : Fin 5, 0 ≤ ce5W j := by intro j; fin_cases j <;> norm_num [ce5W]
    have hrow_ge : ∀ i : Fin 5, (1 : ℝ) / 2 ≤ univCFZRow ce5Rel.rel ce5W ce5FullZ i := by
      intro i
      let ub2 : Fin 5 → Fin 5 → ℕ :=
        ![![0, 1, 0, 1, 1],
          ![0, 0, 0, 1, 1],
          ![2, 0, 0, 0, 0],
          ![2, 0, 0, 0, 1],
          ![2, 2, 2, 0, 0]]
      have hge := univCFZRow_ge_of_ub ce5Rel.rel ce5W hw_nn ce5FullZ i
        (fun k => (ub2 i k : ℝ) / 2) (fun k => by positivity) (fun k hnik e he => ?_)
      · have hcompat :
            ∑ j ∈ compatEdges ce5Rel.rel i, ce5W j * ce5FullZ (i, j) =
              ∑ j : Fin 5, if j ≠ i ∧ ce5Mat j i = false then ce5W j * ce5FullZ (i, j) else 0 := by
          rw [compatEdges, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hiff : (j ≠ i ∧ ¬ ce5Rel.rel j i) ↔ (j ≠ i ∧ ce5Mat j i = false) := by
            simp [ce5Rel]
          simp only [hiff]
        have hnon :
            ∑ k ∈ Finset.univ.filter (fun k => ¬ ce5Rel.rel i k), ce5W k * ((ub2 i k : ℝ) / 2) =
              ∑ k : Fin 5, if ce5Mat i k = false then ce5W k * ((ub2 i k : ℝ) / 2) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hiff : (¬ ce5Rel.rel i k) ↔ (ce5Mat i k = false) := by simp [ce5Rel]
          simp only [hiff]
        rw [hcompat, hnon] at hge
        have hval :
            (1 : ℝ) / 2 ≤
              (∑ j : Fin 5, if j ≠ i ∧ ce5Mat j i = false then ce5W j * ce5FullZ (i, j) else 0) -
              (∑ k : Fin 5, if ce5Mat i k = false then ce5W k * ((ub2 i k : ℝ) / 2) else 0) := by
          fin_cases i <;>
            simp only [Fin.sum_univ_five, Fin.isValue, ce5Mat, ce5W, ce5FullZ, ce5FullZ2, ub2,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
            norm_num
        linarith
      · rcases e with ⟨a, b⟩
        have he' := (mem_univGamma ce5Rel.rel i k (a, b)).mp he
        dsimp only [ce5Rel, ce5FullZ] at he' hnik ⊢
        have hnat : ce5FullZ2 (a, b) ≤ ub2 i k := by
          fin_cases i <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
            (try (exfalso; exact hnik (by decide))) <;>
            (try (exfalso; rcases he' with ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> revert h1 h2 h3 h4 <;>
              decide)) <;>
            decide
        have hreal : (ce5FullZ2 (a, b) : ℝ) ≤ (ub2 i k : ℝ) := by exact_mod_cast hnat
        linarith
    obtain ⟨i, hi⟩ := hUniv ce5FullZ hz_bd
    linarith [hrow_ge i]

/-- Reflexive directed 3-cycle `C_3` (`0 → 1 → 2 → 0`). -/
def n3C3Rel : ReflRel (Fin 3) where
  rel i j := i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  refl _ := Or.inl rfl

/-- Digon-symmetrization `C_3 ∪ {(1, 0)}` of `(0, 1)` on `C_3`. -/
def n3C3SymRel : ReflRel (Fin 3) where
  rel i j := n3C3Rel.rel i j ∨ (i = 1 ∧ j = 0)
  refl i := Or.inl (n3C3Rel.refl i)

/-- **Theorem 6B (`n3_digonSym_C3_intersects` — Positive `n = 3` Contrast):**
On `C_3` and its digon-symmetrization `C_3 ∪ {(1, 0)}`, for EVERY `w : Fin 3 → ℝ` with `w ≥ 0`,
there exists a COMMON distribution `p ∈ Δ(Fin 3)` simultaneously certifying both `A` and `A'`. -/
theorem n3_digonSym_C3_intersects (w : Fin 3 → ℝ) (hw : ∀ i : Fin 3, 0 ≤ w i) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 3, p i = 1) ∧
      Nonempty (AsymDomHallFlowCert n3C3Rel w p) ∧
      Nonempty (AsymDomHallFlowCert n3C3SymRel w p) := by
  classical
  have hsym1 : symNonEdges n3C3Rel.rel = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_symNonEdges, esymRel, n3C3Rel, Finset.notMem_empty, iff_false]
    fin_cases a <;> fin_cases b <;> decide
  have hsym2 : symNonEdges n3C3SymRel.rel = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_symNonEdges, esymRel, n3C3SymRel, n3C3Rel, Finset.notMem_empty, iff_false]
    fin_cases a <;> fin_cases b <;> decide
  have hasym1 : asymArcs n3C3Rel.rel = {(0, 1), (1, 2), (2, 0)} := by
    ext ⟨a, b⟩
    rw [mem_asymArcs]
    dsimp only [asymRel, n3C3Rel]
    fin_cases a <;> fin_cases b <;> decide
  have hasym2 : asymArcs n3C3SymRel.rel = {(1, 2), (2, 0)} := by
    ext ⟨a, b⟩
    rw [mem_asymArcs]
    dsimp only [asymRel, n3C3SymRel, n3C3Rel]
    fin_cases a <;> fin_cases b <;> decide
  have hcov1 : asymCoveredNonArcs n3C3Rel.rel = {(0, 2), (1, 0), (2, 1)} := by
    ext ⟨a, b⟩
    rw [mem_asymCoveredNonArcs]
    have hiff := isAsymCovered_iff_b0 n3C3Rel a b
    dsimp only [IsAsymCovered] at hiff
    rw [hiff]
    dsimp only [n3C3Rel, b0Rel, asymRel]
    fin_cases a <;> fin_cases b <;> decide
  have hcov2 : asymCoveredNonArcs n3C3SymRel.rel = {(0, 2), (2, 1)} := by
    have hex3 : ∀ P : Fin 3 → Prop, (∃ x : Fin 3, P x) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
      ⟨fun ⟨x, hx⟩ => by fin_cases x <;> tauto,
       fun h => by
         rcases h with h | h | h
         · exact ⟨0, h⟩
         · exact ⟨1, h⟩
         · exact ⟨2, h⟩⟩
    ext ⟨a, b⟩
    rw [mem_asymCoveredNonArcs]
    have hiff := isAsymCovered_iff_b0 n3C3SymRel a b
    dsimp only [IsAsymCovered] at hiff
    rw [hiff]
    simp only [n3C3SymRel, n3C3Rel, b0Rel, asymRel, hex3,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> simp
  have mk_cert1 : ∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i) →
      p 0 * w 1 + p 1 * w 2 + p 2 * w 0 ≤ p 0 * w 2 + p 1 * w 0 + p 2 * w 1 →
      Nonempty (AsymDomHallFlowCert n3C3Rel w p) := fun p hp hbal =>
    ⟨{ f := fun _ _ => 0, u := fun _ => 0
       f_nonneg := fun _ _ => le_rfl, u_nonneg := fun _ => le_rfl
       supply_sym_le := fun i k _ => by simp [mul_nonneg (hp i) (hw k)]
       demand_sym_ge := fun a b hab => by
         rw [hsym1] at hab; exact False.elim (Finset.notMem_empty _ hab)
       pool_le := by
         rw [hasym1, hsym1, hcov1, Finset.sum_empty, add_zero]
         simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
           Finset.sum_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_self,
           not_false_eq_true]
         linarith }⟩
  have mk_cert2 : ∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i) →
      p 1 * w 2 + p 2 * w 0 ≤ p 0 * w 2 + p 2 * w 1 →
      Nonempty (AsymDomHallFlowCert n3C3SymRel w p) := fun p hp hbal =>
    ⟨{ f := fun _ _ => 0, u := fun _ => 0
       f_nonneg := fun _ _ => le_rfl, u_nonneg := fun _ => le_rfl
       supply_sym_le := fun i k _ => by simp [mul_nonneg (hp i) (hw k)]
       demand_sym_ge := fun a b hab => by
         rw [hsym2] at hab; exact False.elim (Finset.notMem_empty _ hab)
       pool_le := by
         rw [hasym2, hsym2, hcov2, Finset.sum_empty, add_zero]
         simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
           Prod.mk.injEq, Fin.reduceEq, and_false, not_false_eq_true]
         linarith }⟩
  by_cases h01 : w 0 ≤ w 1
  · refine ⟨![0, 0, 1], by intro i; fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three], ?_, ?_⟩
    · exact mk_cert1 ![0, 0, 1] (by intro i; fin_cases i <;> norm_num) (by norm_num; linarith)
    · exact mk_cert2 ![0, 0, 1] (by intro i; fin_cases i <;> norm_num) (by norm_num; linarith)
  · refine ⟨![1 / 2, 1 / 2, 0], by intro i; fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num, ?_, ?_⟩
    · exact mk_cert1 ![1 / 2, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
        (by norm_num; linarith)
    · exact mk_cert2 ![1 / 2, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
        (by norm_num)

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
   `p : Fin 4 → ℝ` can simultaneously satisfy `AsymDomUnivCFZ` (or `AsymDomHallFlowCert`) for both
   `(A, w)` and `(A', w)`. -/
theorem n4_digonSym_polytope_disjoint :
    asymRel n4DisjointARel.rel 2 3 ∧
    (∀ u v : Fin 4, n4DisjointA'Rel.rel u v ↔ n4DisjointARel.rel u v ∨ (u = 3 ∧ v = 2)) ∧
    Nonempty (AsymDomHallFlowCert n4DisjointARel n4DisjointW
      (fun i : Fin 4 => if i = 3 then (1 : ℝ) else 0)) ∧
    Nonempty (AsymDomHallFlowCert n4DisjointA'Rel n4DisjointW
      (fun i : Fin 4 => if i = 2 then (1 : ℝ) else 0)) ∧
    (¬ ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ (0 < ∑ i : Fin 4, p i) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointARel.rel z →
        ∑ i : Fin 4, p i * univCFZRow n4DisjointARel.rel n4DisjointW z i ≤ 0) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointA'Rel.rel z →
        ∑ i : Fin 4, p i * univCFZRow n4DisjointA'Rel.rel n4DisjointW z i ≤ 0)) := by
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
          have h3b := (mem_symNonEdges n4DisjointARel.rel (3, b)).mp hab
          dsimp only [n4DisjointARel, esymRel] at h3b
          exfalso; fin_cases b <;> revert h3b <;> decide
        · simp [ha]
      pool_le := by
        have hasym :
            ∑ e ∈ asymArcs n4DisjointARel.rel,
              (if e.1 = 3 then (1 : ℝ) else 0) * n4DisjointW e.2 = 4 := by
          rw [Finset.sum_eq_single (3, 1)]
          · norm_num [n4DisjointW]
          · rintro ⟨a, b⟩ hab hne
            by_cases ha : a = 3
            · subst ha
              have h3b := (mem_asymArcs n4DisjointARel.rel (3, b)).mp hab
              dsimp only [n4DisjointARel, asymRel] at h3b
              fin_cases b
              · exfalso; exact absurd h3b.1 (by decide)
              · exact False.elim (hne rfl)
              · exfalso; exact absurd h3b.1 (by decide)
              · exfalso; exact h3b.2 (by decide)
            · simp [ha]
          · intro hnot
            exfalso; apply hnot
            exact (mem_asymArcs n4DisjointARel.rel (3, 1)).mpr
              (by dsimp only [n4DisjointARel, asymRel]; decide)
        have hcov32 : (3, 2) ∈ asymCoveredNonArcs n4DisjointARel.rel := by
          refine (mem_asymCoveredNonArcs n4DisjointARel.rel (3, 2)).mpr
            ⟨by dsimp [n4DisjointARel]; decide, ?_⟩
          refine ⟨(3, 1), (mem_univGamma n4DisjointARel.rel 3 2 (3, 1)).mpr ?_, ?_⟩
          · dsimp only [n4DisjointARel]; exact ⟨by decide, by decide, Or.inr ⟨rfl, by decide⟩⟩
          · dsimp only [n4DisjointARel, asymRel]; decide
        have hcov_ge : (7 : ℝ) ≤
            ∑ ik ∈ asymCoveredNonArcs n4DisjointARel.rel,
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
          have h2b := (mem_symNonEdges n4DisjointA'Rel.rel (2, b)).mp hab
          dsimp only [n4DisjointA'Rel, esymRel] at h2b
          exfalso; fin_cases b <;> revert h2b <;> decide
        · simp [ha]
      pool_le := by
        have hasym :
            ∑ e ∈ asymArcs n4DisjointA'Rel.rel,
              (if e.1 = 2 then (1 : ℝ) else 0) * n4DisjointW e.2 = 2 := by
          rw [Finset.sum_eq_single (2, 0)]
          · norm_num [n4DisjointW]
          · rintro ⟨a, b⟩ hab hne
            by_cases ha : a = 2
            · subst ha
              have h2b := (mem_asymArcs n4DisjointA'Rel.rel (2, b)).mp hab
              dsimp only [n4DisjointA'Rel, asymRel] at h2b
              fin_cases b
              · exact False.elim (hne rfl)
              · exfalso; exact absurd h2b.1 (by decide)
              · exfalso; exact h2b.2 (by decide)
              · exfalso; exact h2b.2 (by decide)
            · simp [ha]
          · intro hnot
            exfalso; apply hnot
            exact (mem_asymArcs n4DisjointA'Rel.rel (2, 0)).mpr
              (by dsimp only [n4DisjointA'Rel, asymRel]; decide)
        have hcov21 : (2, 1) ∈ asymCoveredNonArcs n4DisjointA'Rel.rel := by
          refine (mem_asymCoveredNonArcs n4DisjointA'Rel.rel (2, 1)).mpr
            ⟨by dsimp [n4DisjointA'Rel]; decide, ?_⟩
          refine ⟨(3, 1), (mem_univGamma n4DisjointA'Rel.rel 2 1 (3, 1)).mpr ?_, ?_⟩
          · dsimp only [n4DisjointA'Rel]; exact ⟨by decide, by decide, Or.inl ⟨by decide, rfl⟩⟩
          · dsimp only [n4DisjointA'Rel, asymRel]; decide
        have hcov_ge : (4 : ℝ) ≤
            ∑ ik ∈ asymCoveredNonArcs n4DisjointA'Rel.rel,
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
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointARel.rel z →
        ∑ i : Fin 4, p i * univCFZRow n4DisjointARel.rel n4DisjointW z i ≤ 0) ∧
      (∀ z : Fin 4 × Fin 4 → ℝ, IsAsymDomZ n4DisjointA'Rel.rel z →
        ∑ i : Fin 4, p i * univCFZRow n4DisjointA'Rel.rel n4DisjointW z i ≤ 0) := by
    rintro ⟨p, hp_nn, hp_pos, hA_ok, hA'_ok⟩
    let zA : Fin 4 × Fin 4 → ℝ := fun e => if asymRel n4DisjointARel.rel e.1 e.2 then (1 : ℝ) else 0
    have hzA : IsAsymDomZ n4DisjointARel.rel zA :=
      ⟨fun e => by dsimp only [zA]; split_ifs <;> norm_num,
       fun u v h => by simp [zA, h]⟩
    let zA' : Fin 4 × Fin 4 → ℝ := fun _ => (1 : ℝ)
    have hzA' : IsAsymDomZ n4DisjointA'Rel.rel zA' :=
      ⟨fun _ => ⟨by norm_num, le_rfl⟩, fun _ _ _ => rfl⟩
    -- Evaluate `univCFZRow n4DisjointARel.rel n4DisjointW zA i` using `univCFZRow_asymDom_eq`.
    have hrowA_eq : ∀ i : Fin 4,
        univCFZRow n4DisjointARel.rel n4DisjointW zA i = (![2, -1, 4, -3] : Fin 4 → ℝ) i := by
      intro i
      rw [univCFZRow_asymDom_eq n4DisjointARel n4DisjointW hzA i]
      have hz0_sym : ∑ j ∈ symNonEdgesAt n4DisjointARel.rel i, n4DisjointW j * zA (i, j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hes := (mem_symNonEdgesAt n4DisjointARel.rel i j).mp hj
        have hna : ¬ asymRel n4DisjointARel.rel i j := fun h => hes.2.1 h.1
        simp [zA, hna]
      have hz0_unc :
          ∑ k ∈ asymUncoveredAt n4DisjointARel.rel i, n4DisjointW k *
            (if h : (symGamma n4DisjointARel.rel i k).Nonempty then
              (symGamma n4DisjointARel.rel i k).sup' h zA else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        split_ifs with hne
        · have hsup0 : (symGamma n4DisjointARel.rel i k).sup' hne zA = 0 := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le hne zA (fun e he => ?_)
              have hna : ¬ asymRel n4DisjointARel.rel e.1 e.2 :=
                fun h => ((mem_symGamma n4DisjointARel.rel i k e).mp he).2 h.1
              simp [zA, hna]
            · obtain ⟨e0, he0⟩ := hne
              exact le_trans (hzA.1 e0).1 (Finset.le_sup' zA he0)
          rw [hsup0, mul_zero]
        · rw [mul_zero]
      rw [hz0_sym, hz0_unc, add_zero, sub_zero]
      have hout_eq :
          ∑ j ∈ asymOut n4DisjointARel.rel i, n4DisjointW j =
            ∑ j : Fin 4, if n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false then
              n4DisjointW j else 0 := by
        rw [asymOut, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hiff : asymRel n4DisjointARel.rel i j ↔
            (n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false) := by
          simp [asymRel, n4DisjointARel]
        by_cases h : n4DisjointAMat i j = true ∧ n4DisjointAMat j i = false <;> simp [hiff, h]
      have hcov_eq :
          ∑ k ∈ asymCoveredAt n4DisjointARel.rel i, n4DisjointW k =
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
              ∃ e ∈ univGamma n4DisjointARel.rel i k, asymRel n4DisjointARel.rel e.1 e.2) ↔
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
    -- Bound `univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i ≥ ![-1, 1, -2, 2] i`.
    have hrowA'_ge : ∀ i : Fin 4,
        (![-1, 1, -2, 2] : Fin 4 → ℝ) i ≤ univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i := by
      intro i
      have hge := univCFZRow_ge_of_ub n4DisjointA'Rel.rel n4DisjointW hw_nn zA' i
        (fun _ => (1 : ℝ)) (fun _ => by norm_num) (fun _ _ _ _ => le_rfl)
      have hcompat :
          ∑ j ∈ compatEdges n4DisjointA'Rel.rel i, n4DisjointW j * zA' (i, j) =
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
        (1 : ℝ) ≤ 4 * univCFZRow n4DisjointARel.rel n4DisjointW zA i +
          7 * univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i := by
      intro i
      have h1i := hrowA_eq i
      have h2i := hrowA'_ge i
      fin_cases i <;> norm_num at h1i h2i ⊢ <;> linarith
    have hcomb_pos :
        0 < 4 * (∑ i : Fin 4, p i * univCFZRow n4DisjointARel.rel n4DisjointW zA i) +
          7 * (∑ i : Fin 4, p i * univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i) := by
      calc
        0 < ∑ i : Fin 4, p i := hp_pos
        _ = ∑ i : Fin 4, p i * (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 4, p i * (4 * univCFZRow n4DisjointARel.rel n4DisjointW zA i +
              7 * univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfarkas i) (hp_nn i))
        _ = 4 * (∑ i : Fin 4, p i * univCFZRow n4DisjointARel.rel n4DisjointW zA i) +
              7 * (∑ i : Fin 4, p i * univCFZRow n4DisjointA'Rel.rel n4DisjointW zA' i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith [hA_ok zA hzA, hA'_ok zA' hzA']
  exact ⟨h1, h2, hcertA, hcertA', hdisj⟩

/-- Relation composition `(P · Q)(u, v) := ∃ x, P u x ∧ Q x v`. -/
def relComp {V : Type*} (P Q : V → V → Prop) (u v : V) : Prop :=
  ∃ x : V, P u x ∧ Q x v

/-- Left-Galois residual `(S \ H)(u, v) := ∀ x, S x u → H x v`. -/
def leftRes {V : Type*} (S H : V → V → Prop) (u v : V) : Prop :=
  ∀ x : V, S x u → H x v

/-- Compatible extension pair `(H₁, H₂) ∈ Ext(A, B_0)`:
`A ⊆ H₁`, `B_0(A) ⊆ H₂`, and `IsCompat H₁ H₂`. -/
def IsExtPair {V : Type*} (A : ReflRel V) (H₁ H₂ : V → V → Prop) : Prop :=
  (∀ u v : V, A.rel u v → H₁ u v) ∧
  (∀ u v : V, b0Rel A.rel u v → H₂ u v) ∧
  IsCompat H₁ H₂

/-- First component `H₁' := A ∪ ((A \ H₁) · B_0(A))` of the all-reflexive residual endomorphism. -/
def endoH1 {V : Type*} (A : ReflRel V) (H₁ : V → V → Prop) (u v : V) : Prop :=
  A.rel u v ∨ relComp (leftRes A.rel H₁) (b0Rel A.rel) u v

/-- Second component `H₂' := ((B_0(A) \ H₂) · A) \ D_2(A)` of the all-reflexive residual
endomorphism. -/
def endoH2 {V : Type*} (A : ReflRel V) (H₂ : V → V → Prop) (u v : V) : Prop :=
  relComp (leftRes (b0Rel A.rel) H₂) A.rel u v ∧ ¬ digonRel A.rel u v

/-- **Theorem 6C (`allReflexive_residual_endomorphism_isExtPair`):**
For EVERY reflexive relation `A` (arbitrary digons, arbitrary non-edges, even infinite `V`!) and
EVERY compatible extension pair `(H₁, H₂) ∈ Ext(A, B_0)`, the residual endomorphism
`(A ∪ R_1 · B_0, (R_2 · A) \ D_2(A))` lies in `Ext(A, B_0)`. -/
theorem allReflexive_residual_endomorphism_isExtPair {V : Type*} (A : ReflRel V)
    (H₁ H₂ : V → V → Prop) (hExt : IsExtPair A H₁ H₂) :
    IsExtPair A (endoH1 A H₁) (endoH2 A H₂) := by
  obtain ⟨hA, hB0, hComp⟩ := hExt
  have hb0_to_A : ∀ {u v : V}, b0Rel A.rel u v → A.rel u v := by
    rintro u v (rfl | h)
    · exact A.refl u
    · exact h.1
  have hb0_not_digon : ∀ {u v : V}, b0Rel A.rel u v → ¬ digonRel A.rel u v := by
    rintro u v (rfl | h) hd
    · exact hd.1 rfl
    · exact h.2 hd.2.2
  have hB0_to_H2' : ∀ u v : V, b0Rel A.rel u v → endoH2 A H₂ u v :=
    fun u v hb0 => ⟨⟨u, fun x hx => hB0 x u hx, hb0_to_A hb0⟩, hb0_not_digon hb0⟩
  refine ⟨fun u v huv => Or.inl huv, hB0_to_H2',
    ⟨fun v => hB0_to_H2' v v (Or.inl rfl), ?_⟩⟩
  intro u v h1 h2
  by_contra hne
  obtain ⟨⟨y, hR2vy, hAyu⟩, hndig⟩ := h2
  have hcomp1 : relComp (leftRes A.rel H₁) (b0Rel A.rel) u v := by
    rcases h1 with hAuv | hc
    · have hnAvu : ¬ A.rel v u := fun hAvu => hndig ⟨Ne.symm hne, hAvu, hAuv⟩
      exact ⟨u, fun x hx => hA x u hx, Or.inr ⟨hAuv, hnAvu⟩⟩
    · exact hc
  obtain ⟨x, hR1ux, hB0xv⟩ := hcomp1
  have hH1yx : H₁ y x := hR1ux y hAyu
  have hH2xy : H₂ x y := hR2vy x hB0xv
  have hyx : y = x := hComp.2 y x hH1yx hH2xy
  subst hyx
  have hH1xv : H₁ y v := hA y v (hb0_to_A hB0xv)
  have hH2vy : H₂ v y := hR2vy v (Or.inl rfl)
  have hyv : y = v := hComp.2 y v hH1xv hH2vy
  subst hyv
  have hH1uv : H₁ u y := hR1ux u (A.refl u)
  have hAuv : A.rel u y := by
    by_contra hnAuv
    exact hne (hComp.2 u y hH1uv (hB0 y u (Or.inr ⟨hAyu, hnAuv⟩)))
  exact hndig ⟨Ne.symm hne, hAyu, hAuv⟩

end SeparationsNoGoAndEndomorphism

end AsymDomUnivCFZ

/-! ## Axiom Verification (`#guard_msgs in #print axioms`) -/

section AxiomChecks

/--
info: 'AsymDomUnivCFZ.isAsymCovered_iff_b0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.isAsymCovered_iff_b0

/--
info: 'AsymDomUnivCFZ.univCFZRow_asymDom_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.univCFZRow_asymDom_eq

/--
info: 'AsymDomUnivCFZ.univCFZRow_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.univCFZRow_homog

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_iff_homogCone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_iff_homogCone

/--
info: 'AsymDomUnivCFZ.asymDomHallFlowCert_implies_weighted_sum_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomHallFlowCert_implies_weighted_sum_le_zero

/--
info: 'AsymDomUnivCFZ.asymDomHallFlowCert_implies_asymDomUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomHallFlowCert_implies_asymDomUnivCFZ

/--
info: 'AsymDomUnivCFZ.asymDomHallFlowCert_transpose_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomHallFlowCert_transpose_duality

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_alpha

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_and_CHq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_and_CHq

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_implies_unweighted_CHq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_implies_unweighted_CHq

/--
info: 'AsymDomUnivCFZ.medianOrder_interval_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.medianOrder_interval_asymmetry

/--
info: 'AsymDomUnivCFZ.semicomplete_exists_asymCovered_ge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.semicomplete_exists_asymCovered_ge_nonneg

/--
info: 'AsymDomUnivCFZ.semicomplete_asymDomHallFlowCert_singleVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.semicomplete_asymDomHallFlowCert_singleVertex

/--
info: 'AsymDomUnivCFZ.semicomplete_asymDomUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.semicomplete_asymDomUnivCFZ

/--
info: 'AsymDomUnivCFZ.asymCoveredAt_eq_union_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymCoveredAt_eq_union_oneSided

/--
info: 'AsymDomUnivCFZ.reflN5_refutes_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.reflN5_refutes_C1

/--
info: 'AsymDomUnivCFZ.semiN6_refutes_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.semiN6_refutes_C1

/--
info: 'AsymDomUnivCFZ.semiN6_refutes_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.semiN6_refutes_C2

/--
info: 'AsymDomUnivCFZ.univCFZRow_le_induced_of_asymOutClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.univCFZRow_le_induced_of_asymOutClosed

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_asymOutClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_asymOutClosed

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_asymSink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_asymSink

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_symmetric

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_acyclic_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_acyclic_asym

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_preorder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_preorder

/--
info: 'AsymDomUnivCFZ.asymDomUnivCFZ_of_lexProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.asymDomUnivCFZ_of_lexProduct

/--
info: 'AsymDomUnivCFZ.indepBlowup_preserves_oriented' does not depend on any axioms
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.indepBlowup_preserves_oriented

/--
info: 'AsymDomUnivCFZ.indepBlowup_preserves_girth' does not depend on any axioms
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.indepBlowup_preserves_girth

/--
info: 'AsymDomUnivCFZ.indepBlowup_preserves_bipartite' does not depend on any axioms
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.indepBlowup_preserves_bipartite

/--
info: 'AsymDomUnivCFZ.indepBlowup_liftZ_isAsymDomZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.indepBlowup_liftZ_isAsymDomZ

/--
info: 'AsymDomUnivCFZ.indepBlowup_univCFZRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.indepBlowup_univCFZRow_eq

/--
info: 'AsymDomUnivCFZ.unweighted_iff_realWeighted_asymDom_of_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.unweighted_iff_realWeighted_asymDom_of_closed

/--
info: 'AsymDomUnivCFZ.unweighted_iff_realWeighted_univCFZ_of_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.unweighted_iff_realWeighted_univCFZ_of_closed

/--
info: 'AsymDomUnivCFZ.unweighted_iff_realWeighted_oriented_and_asymDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.unweighted_iff_realWeighted_oriented_and_asymDom

/--
info: 'AsymDomUnivCFZ.esymComp_isModule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.esymComp_isModule

/--
info: 'AsymDomUnivCFZ.esymQuotient_isSemicomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.esymQuotient_isSemicomplete

/--
info: 'AsymDomUnivCFZ.stronglyConnected_quasiTransitive_esym_disconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.stronglyConnected_quasiTransitive_esym_disconnected

/--
info: 'AsymDomUnivCFZ.quasiTransitive_asymDomHallFlowCert_singleVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.quasiTransitive_asymDomHallFlowCert_singleVertex

/--
info: 'AsymDomUnivCFZ.quasiTransitive_asymDomUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.quasiTransitive_asymDomUnivCFZ

/--
info: 'AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex

/--
info: 'AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomUnivCFZ

/--
info: 'AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex

/--
info: 'AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomUnivCFZ

/--
info: 'AsymDomUnivCFZ.maxInDeg_asym_le_one_dual_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.maxInDeg_asym_le_one_dual_transpose

/--
info: 'AsymDomUnivCFZ.ce5_asymDomHallFlowCert_v3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.ce5_asymDomHallFlowCert_v3

/--
info: 'AsymDomUnivCFZ.ce5_separates_asymDom_from_fullUnivCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.ce5_separates_asymDom_from_fullUnivCFZ

/--
info: 'AsymDomUnivCFZ.n3_digonSym_C3_intersects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.n3_digonSym_C3_intersects

/--
info: 'AsymDomUnivCFZ.n4_digonSym_polytope_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.n4_digonSym_polytope_disjoint

/--
info: 'AsymDomUnivCFZ.allReflexive_residual_endomorphism_isExtPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AsymDomUnivCFZ.allReflexive_residual_endomorphism_isExtPair

end AxiomChecks
