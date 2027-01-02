/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

/-!
# DATG.Core.AsymmetricBCCTAndKemperman — Non-Abelian Kemperman Transshipment, All-`m` Bi-Weighted Asymmetric BCCT, Full `Sp_{2d}` Gauge Closure, High-Girth Circulation Cancellation, Stage-5 Symplectic Conservation & Asymmetric Two-Relation Linear Pruning

Sovereign Core Engine #88 of Directed Arithmetic Tensor Geometry (`DATG`), self-contained in pure
Mathlib 4.35 with zero proof holes and zero custom axioms, formalizing five unconditional
conjecture-free pillars at maximum generality:

1. **Section 1 — Pure-`Finset` Non-Abelian Kemperman (1956), Real-Weighted Bilateral Transshipment
   Duality, & Vertex-Transitive / Cayley All-`q` Closure:**
   - `transshipmentRow_homog`, `hallFlowCert_implies_weighted_sum_le_zero`,
     `hallFlowCert_implies_bilateralTransshipment`, `hallFlowCert_transpose_duality`:
     exact bipartite Hall-flow sufficiency and transpose-weight duality for bilateral transshipment.
   - `transshipmentRow_nested_chain_eq`, `qStepExpansion_of_bilateralTransshipment`,
     `unweighted_qStepExpansion_of_bilateralTransshipment`: all-`q` (`2 ≤ q`) nested-chain
     reduction proving that bilateral transshipment implies `q * w(A°(i)) ≤ w((A^q)°(i))` and
     `w(i) + q * w(A°(i)) ≤ W` for every reflexive `NoShortReturn q A` relation and every `w ≥ 0`.
   - `nonAbelian_kemperman`, `nonAbelian_kemperman_unique_rep`, `cayley_exists_shift_bijection`,
     `cayley_hallFlowCert_uniform`, `cayley_bilateralTransshipment`, `cayley_qStepExpansion`,
     `vertexTransitive_fiber_transshipmentRow_eq`, `vertexTransitive_bilateralTransshipment`,
     `vertexTransitive_relIso_bilateralTransshipment`, `vertexTransitive_qStepExpansion`:
     pure-`Finset` non-Abelian Kemperman theorem and unconditional real-weighted bilateral
     transshipment and all-`q` expansion closure for all finite Cayley and vertex-transitive
     reflexive relations (arbitrary digons and cycles allowed).

2. **Section 2 — Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT & Left-Factored
   Cross-Residual Compatibility:**
   - `biWeighted_multiStep_bcct_of_locallySaturated` and `exists_lex_minimizer_biWeighted_bcct`:
     independent nonnegative weights `p, w : V → ℝ`, compatible reflexive `(A₁, A₂)`,
     `S₀ ⊆ A₁ ∩ A₂`, arbitrary target steps `T₁, ..., Tₘ ⊆ A₂`, and zero-compactness Archimedean
     real-weighted Hall transport.
   - `leftFactored_crossResidual_compat` and `relPow_crossResidual_compat`: `A`-left-factored
     cross-residual compatibility `(R₁ · B) ∩ (R₂ · A)ᵀ = Δ`.
   - `saturated_girthFour_ext_singleton` and `saturated_girthFour_diam3_transpose_cancellation`:
     singleton collapse of `Ext(A, A²)` and exact transpose cancellation `Term₁ + Term₂ = 0` on
     every saturated girth-`≥ 4` digraph of diameter `≤ 3`.

3. **Section 3 — Full `Sp_{2d}` Matrix-Bracket Gauge Closure, Fixed-`m` Blowup Duality, Pure-Cycle
   Rigidity & Exact Circulation Cancellation / Undirected High-Girth Closure:**
   - `sp2d_gauge_equiv_M_Gamma` (all `d`, any commutative ring `K` with `Invertible (2 : K)`) and
     `sp4_gauge_equiv_skew_Y_charFree` (`d = 2`, characteristic-free over any commutative ring).
   - `bilateralMat_transpose_eq`, `sum_p_bilateralRow_eq_sum_w_bilateralRow_transpose`,
     `indepBlowup_bilateralRow_eq`, `unweighted_nestedMultiStep_iff_realWeighted`, and
     `nestedTwo_iff_twoVertex_cert`: transpose duality, fixed-`m` independent-set blowup equivalence,
     and elementary zero-Farkas Carathéodory 2-vertex characterization.
   - `oriented_reverse_covering_forced_neg`, `pureCycle_chordless_forcing`,
     `pureCycle_row_dominance`, and `pureCycle_oriented_nestedMultiStep`.
   - `exact_circulation_cancellation_identity`, `shortcutFree_circulation_nestedMultiStep`,
     `shortcutFree_or_acyclic_qStepExpansion`, `undirectedGirth_ge_q_add_two_qStepExpansion`,
     `transitiveTriangleFree_nestedMultiStep_subA`, and `bipartite_nestedMultiStep_subA`:
     exact circulation cancellation and unconditional all-`q ≥ 2` real-weighted expansion bounds on
     every arbitrary orientation of every finite undirected graph of girth `≥ q + 2`.

4. **Section 4 — Universal Stage-5 Symplectic Conservation Identity & Asymmetric Two-Relation
   Real-Linear Pruning:**
   - `stage5_symplectic_conservation` and `stage5_symplectic_rank_monotonicity`: over ANY field
     `K`, for any alternating trace pairing `ω((X, Y), (X', Y')) = tr(X Y' - Y X')` on
     `Matrix n n K × Matrix n n K`, any `ω`-isotropic subspace `X`, and any `(P, Q), (E, F)` with
     `P * F = Q * E` and `IsUnit P`, `IsUnit E`, proves exact kernel intersections
     `X ∩ Y_sub = ker Φ`, `X ∩ W' = ker Ψ`, exact radical inclusions, exact orthogonal
     decomposition `(X + Y_sub)⊥ = X + W'`, universal zero defect
     `2 * finrank (range Ψ) + omegaRank P Q RL = 2 * finrank (range Φ) + omegaRank E F RR`,
     and skew-rank monotonicity.
   - `asymmetric_two_relation_pruning_real`: over `ℝ` (zero symplectic form), for any finite set
     `V`, ANY two binary relations `r₁ r₂ : V → V → Prop`, and any `R, C ⊆ V × V`, extracts
     conflict-free `R' ⊆ R`, `C' ⊆ C` retaining all conflict-free pairs with
     `|R \ R'| + |C \ C'| ≤ |H_{r₁, r₂}(R, C)| + |Z_{r₁, r₂}(R, C) \ (r₁ᵀ R' ∪ C' r₂)|`
     via the commutative square `N_b L_a = A_a B_b`, maximal-rank fiber support kernels, and
     König's minimax theorem.
-/

namespace DATG.Core.AsymmetricBCCTAndKemperman

open Finset
open scoped BigOperators Pointwise Matrix

/-! ## Section 0: Core Reflexive Relation Algebra, Boundaries & Bilateral Payoff Primitives -/

/-- A reflexive binary relation on a vertex type `V`. -/
@[ext]
structure ReflRel (V : Type*) where
  /-- Underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity of the relation. -/
  refl : ∀ v : V, rel v v

section CoreRelations

variable {V : Type*}

/-- Diagonal (identity) reflexive relation `Δ`. -/
def ReflRel.id : ReflRel V where
  rel u v := u = v
  refl _ := rfl

/-- Transpose (converse) of a reflexive relation `Pᵀ`. -/
def ReflRel.transpose (P : ReflRel V) : ReflRel V where
  rel u v := P.rel v u
  refl v := P.refl v

/-- Relation inclusion `P ⊆ Q`. -/
def RelSub (P Q : ReflRel V) : Prop :=
  ∀ u v : V, P.rel u v → Q.rel u v

/-- Compatibility `P ∩ Qᵀ = Δ` between reflexive relations `P` and `Q`. -/
def Compatible (P Q : ReflRel V) : Prop :=
  ∀ u v : V, P.rel u v → Q.rel v u → u = v

/-- Compatible extension pair `(H₁, H₂) ∈ Ext(A₁, A₂)`. -/
def IsExtPair (A₁ A₂ H₁ H₂ : ReflRel V) : Prop :=
  RelSub A₁ H₁ ∧ RelSub A₂ H₂ ∧ Compatible H₁ H₂

/-- Maximality of a compatible pair `(H₁, H₂)`: every ordered distinct pair is covered. -/
def IsMaximalPair (H₁ H₂ : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → H₁.rel u v ∨ H₂.rel v u

/-- Relational composition `P · Q`. -/
def relComp (P Q : ReflRel V) : ReflRel V where
  rel u v := ∃ x : V, P.rel u x ∧ Q.rel x v
  refl v := ⟨v, P.refl v, Q.refl v⟩

/-- Relational union `P ∪ Q`. -/
def relUnion (P Q : ReflRel V) : ReflRel V where
  rel u v := P.rel u v ∨ Q.rel u v
  refl v := Or.inl (P.refl v)

/-- Symmetrized composition `C(B) = A · B ∪ B · A`. -/
def symComp (A B : ReflRel V) : ReflRel V :=
  relUnion (relComp A B) (relComp B A)

/-- `n`-th relational power `A^n` of a reflexive relation `A`. -/
def relPow (A : ReflRel V) : ℕ → ReflRel V
  | 0 => ReflRel.id
  | n + 1 => relComp (relPow A n) A

/-- Directed girth strictly exceeding `q`: no arc `i → j` closes a walk of length `≤ q - 1` back. -/
def NoShortReturn (q : ℕ) (A : ReflRel V) : Prop :=
  Compatible A (relPow A (q - 1))

/-- Left-Galois residual `R = S \ H`, with `v →_R y ↔ y = v ∨ ∀ u, S u v → H u y`. -/
def leftResidual (S H : ReflRel V) : ReflRel V where
  rel v y := y = v ∨ ∀ u : V, S.rel u v → H.rel u y
  refl _ := Or.inl rfl

private lemma relSub_refl (P : ReflRel V) : RelSub P P :=
  fun _ _ h => h

private lemma relSub_trans {P Q R : ReflRel V} (h₁ : RelSub P Q) (h₂ : RelSub Q R) :
    RelSub P R :=
  fun u v huv => h₂ u v (h₁ u v huv)

private lemma compatible_symm {P Q : ReflRel V} (h : Compatible P Q) : Compatible Q P :=
  fun u v huv hvu => (h v u hvu huv).symm

private lemma compatible_mono {P₁ P₂ Q₁ Q₂ : ReflRel V} (hP : RelSub P₁ P₂) (hQ : RelSub Q₁ Q₂)
    (h : Compatible P₂ Q₂) : Compatible P₁ Q₁ :=
  fun u v huv hvu => h u v (hP u v huv) (hQ v u hvu)

private lemma relComp_assoc (P Q R : ReflRel V) :
    relComp (relComp P Q) R = relComp P (relComp Q R) := by
  ext u v
  simp only [relComp]
  constructor
  · rintro ⟨y, ⟨x, hux, hxy⟩, hyv⟩
    exact ⟨x, hux, y, hxy, hyv⟩
  · rintro ⟨x, hux, y, hxy, hyv⟩
    exact ⟨y, ⟨x, hux, hxy⟩, hyv⟩

private lemma relComp_id_left (P : ReflRel V) : relComp ReflRel.id P = P := by
  ext u v
  simp [relComp, ReflRel.id]

private lemma relComp_id_right (P : ReflRel V) : relComp P ReflRel.id = P := by
  ext u v
  simp [relComp, ReflRel.id]

private lemma relPow_zero (A : ReflRel V) : relPow A 0 = ReflRel.id := rfl

private lemma relPow_one (A : ReflRel V) : relPow A 1 = A := by
  simp [relPow, relComp_id_left]

private lemma relPow_add (A : ReflRel V) (a b : ℕ) :
    relComp (relPow A a) (relPow A b) = relPow A (a + b) := by
  induction b with
  | zero => simp [relPow_zero, relComp_id_right]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [relPow]
    rw [← relComp_assoc, ih]

private lemma relPow_succ_left (A : ReflRel V) (n : ℕ) :
    relComp A (relPow A n) = relPow A (n + 1) := by
  calc
    relComp A (relPow A n) = relComp (relPow A 1) (relPow A n) := by rw [relPow_one]
    _ = relPow A (1 + n) := relPow_add A 1 n
    _ = relPow A (n + 1) := by rw [add_comm]

private lemma relPow_mono_succ (A : ReflRel V) (n : ℕ) :
    RelSub (relPow A n) (relPow A (n + 1)) :=
  fun _ v huv => ⟨v, huv, A.refl v⟩

private lemma relPow_mono_of_le (A : ReflRel V) {a b : ℕ} (hab : a ≤ b) :
    RelSub (relPow A a) (relPow A b) := by
  induction hab with
  | refl => exact relSub_refl _
  | step _ ih => exact relSub_trans ih (relPow_mono_succ A _)

private lemma symComp_relPow (A : ReflRel V) (k : ℕ) :
    symComp A (relPow A k) = relPow A (k + 1) := by
  ext u v
  simp only [symComp, relUnion, relPow_succ_left]
  exact ⟨fun h => h.elim id id, Or.inl⟩

private lemma leftResidual_rel_iff {S H : ReflRel V} (hSH : RelSub S H) (v y : V) :
    (leftResidual S H).rel v y ↔ ∀ u : V, S.rel u v → H.rel u y := by
  constructor
  · rintro (rfl | h) u huv
    · exact hSH u y huv
    · exact h u huv
  · exact Or.inr

private lemma leftResidual_sub (S H : ReflRel V) : RelSub (leftResidual S H) H := by
  intro v y hvy
  rcases hvy with rfl | h
  · exact H.refl _
  · exact h v (S.refl v)

private lemma leftResidual_mono {S H₁ H₂ : ReflRel V} (h : RelSub H₁ H₂) :
    RelSub (leftResidual S H₁) (leftResidual S H₂) := by
  intro v y hvy
  rcases hvy with rfl | h'
  · exact Or.inl rfl
  · exact Or.inr fun u huv => h u y (h' u huv)

end CoreRelations

section CoreFinsetPrimitives

variable {V : Type*} [Fintype V]

/-- Out-image `XT = {y : ∃ x ∈ X, T x y}` of a vertex subset `X` under reflexive `T`. -/
noncomputable def setOut (T : ReflRel V) (X : Finset V) : Finset V :=
  open Classical in Finset.univ.filter fun y => ∃ x ∈ X, T.rel x y

/-- Row (closed out-neighborhood) `vF = {y : F v y}` of vertex `v` in `F`. -/
noncomputable def row (F : ReflRel V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun y => F.rel v y

/-- Strict out-neighborhood `R°(v) = {y : y ≠ v ∧ R v y}` of vertex `v` in `R`. -/
noncomputable def strictOut (R : ReflRel V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun y => y ≠ v ∧ R.rel v y

/-- Exact distance-`k` shell `N_k(i) = A^k(i) \ A^{k-1}(i)` (with `N_0(i) = {i}`). -/
noncomputable def shell (A : ReflRel V) (k : ℕ) (i : V) : Finset V :=
  match k with
  | 0 => {i}
  | m + 1 =>
    open Classical in
    Finset.univ.filter fun u => (relPow A (m + 1)).rel i u ∧ ¬ (relPow A m).rel i u

/-- Total vertex weight `w(X) = ∑ y ∈ X, w y`. -/
def weightSum (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ X, w y

/-- Weighted 1-step boundary `b_{T, w}(X) = ∑ y ∈ setOut T X \ X, w y`. -/
noncomputable def bRel [DecidableEq V] (T : ReflRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ setOut T X \ X, w y

/-- Bilateral relational payoff matrix entry
`M(A, B)_{i, j} = 1_{i ≠ j} (1_A(i, j) + 1_B(i, j) - 1_{C(B)}(i, j))`. -/
noncomputable def bilateralMat (A B : ReflRel V) (i j : V) : ℝ :=
  open Classical in
  if i = j then 0
  else
    (if A.rel i j then (1 : ℝ) else 0) +
    (if B.rel i j then (1 : ℝ) else 0) -
    (if (symComp A B).rel i j then (1 : ℝ) else 0)

/-- Bilateral weighted row payoff `bilateralRow A B w i = ∑ j, bilateralMat A B i j * w j`. -/
noncomputable def bilateralRow (A B : ReflRel V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, bilateralMat A B i j * w j

/-- Compatible out-neighbors of `i`: `{j | j ≠ i ∧ ¬ A j i}`. -/
noncomputable def compatEdges (A : ReflRel V) (i : V) : Finset V :=
  open Classical in Finset.univ.filter fun j => j ≠ i ∧ ¬ A.rel j i

/-- Set of non-arcs `{(i, k) | ¬ A i k}` of a reflexive relation `A`. -/
noncomputable def nonArcs (A : ReflRel V) : Finset (V × V) :=
  open Classical in (Finset.univ ×ˢ Finset.univ).filter fun p => ¬ A.rel p.1 p.2

/-- Two-sided covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def coveringGamma (A : ReflRel V) (i k : V) : Finset (V × V) :=
  open Classical in
  (Finset.univ ×ˢ Finset.univ).filter fun e =>
    e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 ∧ ((A.rel i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A.rel e.2 k))

/-- Universal bilateral transshipment row payoff at vertex `i`. -/
noncomputable def transshipmentRow (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  open Classical in
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
      w k * (if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0)

/-- Universal bilateral transshipment property for `(A, w)`: every `z ∈ [0, 1]^{V × V}` admits
a vertex `i` with nonpositive transshipment row payoff. -/
def BilateralTransshipment (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, transshipmentRow A w z i ≤ 0

/-- A bipartite Hall-flow certificate `f` for `(A, w, p)` on the covering graph `Γ^A`. -/
structure HallFlowCert (A : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative flow from supply non-arc `(i, k)` to demand compatible edge `(a, b)`. -/
  f : (V × V) → (V × V) → ℝ
  /-- Every flow value is nonnegative. -/
  f_nonneg : ∀ ik e : V × V, 0 ≤ f ik e
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ A.rel i k →
    ∑ e ∈ coveringGamma A i k, f (i, k) e ≤ p i * w k
  /-- Demand satisfaction at every compatible edge `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ A.rel b a →
    p a * w b ≤
      ∑ ik ∈ (open Classical in
        (nonArcs A).filter fun ik => (a, b) ∈ coveringGamma A ik.1 ik.2),
        f ik (a, b)

private lemma mem_setOut {T : ReflRel V} {X : Finset V} {y : V} :
    y ∈ setOut T X ↔ ∃ x ∈ X, T.rel x y := by
  classical
  simp [setOut]

private lemma mem_row {F : ReflRel V} {v y : V} :
    y ∈ row F v ↔ F.rel v y := by
  classical
  simp [row]

private lemma mem_strictOut {R : ReflRel V} {v y : V} :
    y ∈ strictOut R v ↔ y ≠ v ∧ R.rel v y := by
  classical
  simp [strictOut]

private lemma self_mem_row (F : ReflRel V) (v : V) : v ∈ row F v :=
  mem_row.mpr (F.refl v)

private lemma row_mono {F₁ F₂ : ReflRel V} (h : RelSub F₁ F₂) (v : V) :
    row F₁ v ⊆ row F₂ v :=
  fun _ hy => mem_row.mpr (h v _ (mem_row.mp hy))

private lemma strictOut_mono {R₁ R₂ : ReflRel V} (h : RelSub R₁ R₂) (v : V) :
    strictOut R₁ v ⊆ strictOut R₂ v :=
  fun _ hy =>
    let ⟨hne, hrel⟩ := mem_strictOut.mp hy
    mem_strictOut.mpr ⟨hne, h v _ hrel⟩

private lemma subset_setOut (T : ReflRel V) (X : Finset V) : X ⊆ setOut T X :=
  fun x hx => mem_setOut.mpr ⟨x, hx, T.refl x⟩

private lemma setOut_mono (T : ReflRel V) {X Y : Finset V} (hXY : X ⊆ Y) :
    setOut T X ⊆ setOut T Y := fun _ hy => by
  rcases mem_setOut.mp hy with ⟨x, hx, hxy⟩
  exact mem_setOut.mpr ⟨x, hXY hx, hxy⟩

private lemma setOut_union [DecidableEq V] (T : ReflRel V) (X Y : Finset V) :
    setOut T (X ∪ Y) = setOut T X ∪ setOut T Y := by
  ext y
  simp only [mem_setOut, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hxy⟩
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨x, hx, hxy⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · exact ⟨x, Or.inl hx, hxy⟩
    · exact ⟨x, Or.inr hx, hxy⟩

private lemma setOut_inter_subset [DecidableEq V] (T : ReflRel V) (X Y : Finset V) :
    setOut T (X ∩ Y) ⊆ setOut T X ∩ setOut T Y :=
  Finset.subset_inter (setOut_mono T Finset.inter_subset_left)
    (setOut_mono T Finset.inter_subset_right)

private lemma bRel_eq_weightSum_sub [DecidableEq V] (T : ReflRel V) (w : V → ℝ) (X : Finset V) :
    bRel T w X = weightSum w (setOut T X) - weightSum w X := by
  have hpart : weightSum w X + bRel T w X = weightSum w (setOut T X) := by
    simp only [weightSum, bRel]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_setOut T X)]
  linarith

private lemma bRel_submodular [DecidableEq V] (T : ReflRel V) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (X Y : Finset V) :
    bRel T w (X ∩ Y) + bRel T w (X ∪ Y) ≤ bRel T w X + bRel T w Y := by
  rw [bRel_eq_weightSum_sub, bRel_eq_weightSum_sub, bRel_eq_weightSum_sub, bRel_eq_weightSum_sub]
  have hmodXY : weightSum w (X ∪ Y) + weightSum w (X ∩ Y) = weightSum w X + weightSum w Y :=
    Finset.sum_union_inter
  have hmodOut :
      weightSum w (setOut T X ∪ setOut T Y) + weightSum w (setOut T X ∩ setOut T Y) =
        weightSum w (setOut T X) + weightSum w (setOut T Y) :=
    Finset.sum_union_inter
  have hinter : weightSum w (setOut T (X ∩ Y)) ≤ weightSum w (setOut T X ∩ setOut T Y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (setOut_inter_subset T X Y) (fun _ _ _ => hw _)
  have hunion : weightSum w (setOut T (X ∪ Y)) = weightSum w (setOut T X ∪ setOut T Y) := by
    rw [setOut_union]
  linarith

private lemma bilateralMat_eq_indicator_sub (A B : ReflRel V) (i j : V) :
    bilateralMat A B i j =
      (open Classical in if j ∈ strictOut B i then (1 : ℝ) else 0) -
      (open Classical in if (symComp A B).rel i j ∧ ¬ A.rel i j then (1 : ℝ) else 0) := by
  classical
  simp only [bilateralMat, mem_strictOut]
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

private lemma bilateralRow_eq_strictOut_sub_symCompDiff (A B : ReflRel V) (w : V → ℝ) (i : V) :
    bilateralRow A B w i =
      (∑ j ∈ strictOut B i, w j) -
        ∑ j ∈ (open Classical in Finset.univ.filter fun j => (symComp A B).rel i j ∧ ¬ A.rel i j),
          w j := by
  classical
  simp only [bilateralRow, bilateralMat_eq_indicator_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [strictOut, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ≠ i ∧ B.rel i j <;> simp [hj]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

omit [Fintype V] in
private lemma bilateralMat_abs_le_one (A B : ReflRel V) (i j : V) :
    |bilateralMat A B i j| ≤ 1 := by
  classical
  unfold bilateralMat
  by_cases hij : i = j
  · simp [hij]
  · by_cases hA : A.rel i j
    · have hC : (symComp A B).rel i j := Or.inl ⟨j, hA, B.refl j⟩
      by_cases hB : B.rel i j <;> simp [hij, hA, hB, hC]
    · by_cases hB : B.rel i j
      · have hC : (symComp A B).rel i j := Or.inr ⟨j, hB, A.refl j⟩
        simp [hij, hA, hB, hC]
      · by_cases hC : (symComp A B).rel i j <;> simp [hij, hA, hB, hC]

private lemma shell_one_eq_strictOut (A : ReflRel V) (i : V) :
    shell A 1 i = strictOut A i := by
  classical
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add,
    relPow_one, relPow_zero, ReflRel.id]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

private lemma sum_shells_eq_strictOut (A : ReflRel V) (w : V → ℝ) (i : V) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ j ∈ shell A 1 i, w j) +
        (∑ r : Fin (k - 1), ∑ u ∈ shell A (r.1 + 2) i, w u) =
      ∑ u ∈ strictOut (relPow A k) i, w u
  | 0, h => by omega
  | 1, _ => by
    have h0 : ∑ r : Fin (1 - 1), ∑ u ∈ shell A (r.1 + 2) i, w u = 0 :=
      Finset.sum_eq_zero fun r _ => Fin.elim0 r
    rw [h0, add_zero, shell_one_eq_strictOut, relPow_one]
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
      · have h2 : (relPow A (k + 2)).rel i u := relPow_mono_succ A (k + 1) i u h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ (relPow A (k + 1)).refl i)
        by_cases h2 : (relPow A (k + 2)).rel i u <;> simp [h1, h2, hui]
    have hsub1 : k + 2 - 1 = k + 1 := rfl
    have hsub2 : k + 1 - 1 = k := rfl
    rw [hsub1, hsplit]
    rw [hsub2] at ih
    linarith

end CoreFinsetPrimitives

/-! ## Section 1: Non-Abelian Kemperman (1956), Real-Weighted Bilateral Transshipment Duality,
& All-`q` Cayley / Vertex-Transitive Closure -/

section Section1TransshipmentAndKemperman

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

/-- Positive 1-homogeneity of `transshipmentRow` under nonnegative rescaling of `z`. -/
theorem transshipmentRow_homog {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V)
    {c : ℝ} (hc : 0 ≤ c) :
    transshipmentRow A w (fun e => c * z e) i = c * transshipmentRow A w z i := by
  classical
  simp only [transshipmentRow]
  have h1 :
      ∑ j ∈ compatEdges A i, w j * (c * z (i, j)) =
        c * ∑ j ∈ compatEdges A i, w j * z (i, j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then
            (coveringGamma A i k).sup' h (fun e => c * z e) else 0) =
        c * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then
            (coveringGamma A i k).sup' h z else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hne : (coveringGamma A i k).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne, sup'_mul_const hne z hc]
      ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      ring
  rw [h1, h2]
  ring

/-- Algebraic sufficiency of a bipartite Hall-flow certificate: for any `HallFlowCert A w p` and
any `z ≥ 0`, the `p`-weighted sum of `transshipmentRow` is `≤ 0`. -/
theorem hallFlowCert_implies_weighted_sum_le_zero {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) (cert : HallFlowCert A w p)
    {z : V × V → ℝ} (hz : ∀ e : V × V, 0 ≤ z e) :
    ∑ i : V, p i * transshipmentRow A w z i ≤ 0 := by
  classical
  let M : V → V → ℝ := fun i k =>
    if h : (coveringGamma A i k).Nonempty then (coveringGamma A i k).sup' h z else 0
  let E : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun e => e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1
  have h_pos :
      ∑ i : V, p i * (∑ j ∈ compatEdges A i, w j * z (i, j)) =
        ∑ e ∈ E, (p e.1 * w e.2) * z e := by
    calc
      ∑ i : V, p i * (∑ j ∈ compatEdges A i, w j * z (i, j))
          = ∑ i : V, ∑ j : V,
              if j ≠ i ∧ ¬ A.rel j i then (p i * w j) * z (i, j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      _ = ∑ e ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 then (p e.1 * w e.2) * z e else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j ≠ i
        · have hij : i ≠ j := hji.symm
          simp [hji, hij]
        · have hij : ¬ i ≠ j := fun h => hji h.symm
          simp [hji, hij]
      _ = ∑ e ∈ E, (p e.1 * w e.2) * z e := by
        rw [Finset.sum_filter]
  have h_neg :
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) =
        ∑ ik ∈ nonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    calc
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k)
          = ∑ i : V, ∑ k : V, if ¬ A.rel i k then (p i * w k) * M i k else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      _ = ∑ ik ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if ¬ A.rel ik.1 ik.2 then (p ik.1 * w ik.2) * M ik.1 ik.2 else 0 := by
        rw [Finset.sum_product]
      _ = ∑ ik ∈ nonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
        rw [nonArcs, Finset.sum_filter]
  have h_dem :
      ∑ e ∈ E, (p e.1 * w e.2) * z e ≤
        ∑ ik ∈ nonArcs A, ∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e * z e := by
    calc
      ∑ e ∈ E, (p e.1 * w e.2) * z e
          ≤ ∑ e ∈ E,
              (∑ ik ∈ (nonArcs A).filter (fun ik => e ∈ coveringGamma A ik.1 ik.2),
                cert.f ik e) * z e := by
        refine Finset.sum_le_sum fun e he => ?_
        have he' := (Finset.mem_filter.mp he).2
        exact mul_le_mul_of_nonneg_right (cert.demand_ge e.1 e.2 he'.1 he'.2) (hz e)
      _ = ∑ e ∈ E, ∑ ik ∈ nonArcs A,
            if e ∈ coveringGamma A ik.1 ik.2 then cert.f ik e * z e else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ ik ∈ nonArcs A, ∑ e ∈ E,
            if e ∈ coveringGamma A ik.1 ik.2 then cert.f ik e * z e else 0 := Finset.sum_comm
      _ = ∑ ik ∈ nonArcs A, ∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e * z e := by
        refine Finset.sum_congr rfl fun ik _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [Finset.mem_filter, E, coveringGamma, Finset.mem_product, Finset.mem_univ,
          true_and]
        tauto
  have h_sup :
      ∑ ik ∈ nonArcs A, ∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e * z e ≤
        ∑ ik ∈ nonArcs A, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    refine Finset.sum_le_sum fun ik hik => ?_
    have hnik : ¬ A.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
    calc
      ∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e * z e
          ≤ ∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e * M ik.1 ik.2 := by
        refine Finset.sum_le_sum fun e he => ?_
        exact mul_le_mul_of_nonneg_left (le_dite_sup' he) (cert.f_nonneg ik e)
      _ = (∑ e ∈ coveringGamma A ik.1 ik.2, cert.f ik e) * M ik.1 ik.2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (p ik.1 * w ik.2) * M ik.1 ik.2 :=
        mul_le_mul_of_nonneg_right (cert.supply_le ik.1 ik.2 hnik) (nonneg_dite_sup' hz)
  have h_expand :
      ∑ i : V, p i * transshipmentRow A w z i =
        (∑ i : V, p i * (∑ j ∈ compatEdges A i, w j * z (i, j))) -
          ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) := by
    simp only [transshipmentRow, M, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Any `HallFlowCert A w p` with `p ≥ 0` and `∑ i, p i > 0` certifies `BilateralTransshipment A w`. -/
theorem hallFlowCert_implies_bilateralTransshipment {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ)
    (hp : ∀ i : V, 0 ≤ p i) (hp_pos : 0 < ∑ i : V, p i)
    (cert : HallFlowCert A w p) :
    BilateralTransshipment A w := by
  intro z hz
  have hsum : ∑ i : V, p i * transshipmentRow A w z i ≤ 0 :=
    hallFlowCert_implies_weighted_sum_le_zero A w p cert fun e => (hz e).1
  by_contra h
  push Not at h
  have hpos_ex : ∃ i₀ : V, 0 < p i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : V, p i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hp i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_ex
  have hterm : 0 < p i₀ * transshipmentRow A w z i₀ := mul_pos hi₀ (h i₀)
  have hle : p i₀ * transshipmentRow A w z i₀ ≤ ∑ i : V, p i * transshipmentRow A w z i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i) (h i).le) (Finset.mem_univ i₀)
  linarith

private lemma mem_coveringGamma_transpose_iff {V : Type*} [Fintype V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ coveringGamma A.transpose k i ↔ e.swap ∈ coveringGamma A i k := by
  classical
  simp only [coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  simp only [ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩

private def hallFlowCertTransposeMap {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) (cert : HallFlowCert A w p) :
    HallFlowCert A.transpose p w where
  f ik e := cert.f ik.swap e.swap
  f_nonneg ik e := cert.f_nonneg ik.swap e.swap
  supply_le k i hnik := by
    classical
    have hsum :
        ∑ e ∈ coveringGamma A.transpose k i, cert.f (k, i).swap e.swap =
          ∑ e ∈ coveringGamma A i k, cert.f (i, k) e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        exact mem_coveringGamma_transpose_iff A i k e
      · intro e _
        rfl
    rw [hsum, mul_comm]
    exact cert.supply_le i k hnik
  demand_ge b a hba hnab := by
    classical
    have hsum :
        ∑ ik ∈ (nonArcs A.transpose).filter
            (fun ik => (b, a) ∈ coveringGamma A.transpose ik.1 ik.2),
          cert.f ik.swap (b, a).swap =
        ∑ ik ∈ (nonArcs A).filter
            (fun ik => (a, b) ∈ coveringGamma A ik.1 ik.2),
          cert.f ik (a, b) := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro ik
        simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and,
          Equiv.prodComm_apply]
        simp only [ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
        constructor
        · rintro ⟨hna, hgam⟩
          exact ⟨hna, (mem_coveringGamma_transpose_iff A ik.2 ik.1 (b, a)).mp hgam⟩
        · rintro ⟨hna, hgam⟩
          exact ⟨hna, (mem_coveringGamma_transpose_iff A ik.2 ik.1 (b, a)).mpr hgam⟩
      · intro ik _
        rfl
    rw [hsum, mul_comm]
    exact cert.demand_ge a b hba.symm hnab

/-- Exact transpose-weight duality for Hall-flow certificates: `(A, w, p)` admits a Hall-flow
certificate if and only if `(A.transpose, p, w)` does. -/
theorem hallFlowCert_transpose_duality {V : Type*} [Fintype V]
    (A : ReflRel V) (w p : V → ℝ) :
    Nonempty (HallFlowCert A w p) ↔ Nonempty (HallFlowCert A.transpose p w) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨hallFlowCertTransposeMap A w p c⟩
  · rintro ⟨c⟩
    exact ⟨hallFlowCertTransposeMap A.transpose p w c⟩

/-! ### All-`q` Nested-Chain Reduction -/

/-- Nested-chain fractional vector `z^(α)(u, v) = ∑_{r : Fin (q - 1)} α_r 1_{A^{r+1}}(u, v)`. -/
noncomputable def nestedChainZ {V : Type*} (A : ReflRel V) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (e : V × V) : ℝ :=
  open Classical in
  ∑ r : Fin (q - 1), α r * (if (relPow A (r.1 + 1)).rel e.1 e.2 then (1 : ℝ) else 0)

private lemma nestedChainZ_mem_Icc {V : Type*} (A : ReflRel V) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (e : V × V) :
    0 ≤ nestedChainZ A q α e ∧ nestedChainZ A q α e ≤ 1 := by
  classical
  simp only [nestedChainZ]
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

/-- **Exact Nested-Chain Equality:** for every `q ≥ 2`, every reflexive `A` satisfying
`NoShortReturn q A`, every weight vector `w : V → ℝ`, and every simplex vector
`α : Fin (q - 1) → ℝ`, evaluating `transshipmentRow` at `nestedChainZ` equals
`w(N_1(i)) - ∑_{r : Fin (q - 1)} α_r w(N_{r+2}(i))`. -/
theorem transshipmentRow_nested_chain_eq {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (i : V) :
    transshipmentRow A w (nestedChainZ A q α) i =
      (∑ j ∈ shell A 1 i, w j) -
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
  classical
  have hfirst :
      ∑ j ∈ compatEdges A i, w j * nestedChainZ A q α (i, j) =
        ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A (r.1 + 1)) i, w j := by
    calc
      ∑ j ∈ compatEdges A i, w j * nestedChainZ A q α (i, j)
          = ∑ j ∈ compatEdges A i,
              ∑ r : Fin (q - 1),
                α r * (if (relPow A (r.1 + 1)).rel i j then w j else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [nestedChainZ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ j ∈ compatEdges A i,
              α r * (if (relPow A (r.1 + 1)).rel i j then w j else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A (r.1 + 1)) i, w j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [compatEdges, strictOut, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j ≠ i
        · by_cases hr : (relPow A (r.1 + 1)).rel i j
          · have hq1 : (relPow A (q - 1)).rel i j :=
              relPow_mono_of_le A (by omega) i j hr
            have hnAji : ¬ A.rel j i := fun hAji => hji (hns j i hAji hq1)
            simp [hji, hr, hnAji]
          · simp [hji, hr]
        · simp [hji]
  have hsup :
      ∀ k : V, ¬ A.rel i k →
        (if h : (coveringGamma A i k).Nonempty then
          (coveringGamma A i k).sup' h (nestedChainZ A q α) else 0) =
        ∑ r : Fin (q - 1), α r * (if (relPow A (r.1 + 2)).rel i k then (1 : ℝ) else 0) := by
    intro k hnik
    let rhs : ℝ :=
      ∑ r : Fin (q - 1), α r * (if (relPow A (r.1 + 2)).rel i k then (1 : ℝ) else 0)
    have hrhs_nonneg : 0 ≤ rhs := by
      refine Finset.sum_nonneg fun r _ => mul_nonneg (hα_nonneg r) ?_
      split_ifs <;> norm_num
    have hle :
        (if h : (coveringGamma A i k).Nonempty then
          (coveringGamma A i k).sup' h (nestedChainZ A q α) else 0) ≤ rhs := by
      by_cases hne : (coveringGamma A i k).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ fun e he => ?_
        simp only [coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        refine Finset.sum_le_sum fun r _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
        by_cases hr : (relPow A (r.1 + 1)).rel e.1 e.2
        · have hr2 : (relPow A (r.1 + 2)).rel i k := by
            rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
            · rw [← relPow_succ_left]
              exact ⟨e.1, hAie, hr⟩
            · exact ⟨e.2, hr, hAek⟩
          simp [hr, hr2]
        · split_ifs <;> norm_num
      · rw [dite_eq_right hne]
        exact hrhs_nonneg
    have hge :
        rhs ≤ if h : (coveringGamma A i k).Nonempty then
          (coveringGamma A i k).sup' h (nestedChainZ A q α) else 0 := by
      by_cases hq_reach : (relPow A q).rel i k
      · have hex : ∃ m : ℕ, (relPow A m).rel i k := ⟨q, hq_reach⟩
        let m : ℕ := Nat.find hex
        have hm_reach : (relPow A m).rel i k := Nat.find_spec hex
        have hm_le_q : m ≤ q := Nat.find_min' hex hq_reach
        have hm_ne_0 : m ≠ 0 := by
          intro h0
          rw [h0, relPow_zero] at hm_reach
          exact hnik (hm_reach ▸ A.refl i)
        have hm_ne_1 : m ≠ 1 := by
          intro h1
          rw [h1, relPow_one] at hm_reach
          exact hnik hm_reach
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq] at hm_reach
        obtain ⟨v, hiv, hvk⟩ := hm_reach
        have hiv_ne : i ≠ v := by
          rintro rfl
          exact hnik hvk
        have hnAvi : ¬ A.rel v i := by
          intro hAvi
          have hvq : (relPow A (q - 1)).rel i v := relPow_mono_of_le A (by omega) i v hiv
          exact hiv_ne.symm (hns v i hAvi hvq)
        have he_mem : (i, v) ∈ coveringGamma A i k := by
          simp [coveringGamma, hiv_ne, hnAvi, hvk]
        have hrhs_le_iv : rhs ≤ nestedChainZ A q α (i, v) := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
          by_cases hr2 : (relPow A (r.1 + 2)).rel i k
          · have hm_le_r2 : m ≤ r.1 + 2 := Nat.find_min' hex hr2
            have hr1 : (relPow A (r.1 + 1)).rel i v := relPow_mono_of_le A (by omega) i v hiv
            simp [hr2, hr1]
          · split_ifs <;> norm_num
        exact le_trans hrhs_le_iv (le_dite_sup' he_mem)
      · have hrhs_zero : rhs = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnr : ¬ (relPow A (r.1 + 2)).rel i k :=
            fun h => hq_reach (relPow_mono_of_le A (by omega) i k h)
          simp [hnr]
        rw [hrhs_zero]
        exact nonneg_dite_sup' fun e => (nestedChainZ_mem_Icc A q α hα_nonneg hα_sum e).1
    exact le_antisymm hle hge
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then
            (coveringGamma A i k).sup' h (nestedChainZ A q α) else 0) =
        ∑ r : Fin (q - 1),
          α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ (relPow A (r.1 + 2)).rel i k),
            w k := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (coveringGamma A i k).Nonempty then
            (coveringGamma A i k).sup' h (nestedChainZ A q α) else 0)
          = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              ∑ r : Fin (q - 1),
                α r * (if (relPow A (r.1 + 2)).rel i k then w k else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hsup k (Finset.mem_filter.mp hk).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              α r * (if (relPow A (r.1 + 2)).rel i k then w k else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1),
            α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ (relPow A (r.1 + 2)).rel i k),
              w k := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  have hdiff :
      ∀ r : Fin (q - 1),
        (∑ j ∈ strictOut (relPow A (r.1 + 1)) i, w j) -
          (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ (relPow A (r.1 + 2)).rel i k), w k) =
        (∑ j ∈ shell A 1 i, w j) - (∑ k ∈ shell A (r.1 + 2) i, w k) := by
    intro r
    have hdec1 :
        ∑ u ∈ strictOut (relPow A (r.1 + 2)) i, w u =
          (∑ j ∈ shell A 1 i, w j) +
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ (relPow A (r.1 + 2)).rel i k),
              w k := by
      rw [shell_one_eq_strictOut]
      simp only [strictOut, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hAu : A.rel i u
      · have hreach : (relPow A (r.1 + 2)).rel i u := by
          have h1 : (relPow A 1).rel i u := by rwa [relPow_one]
          exact relPow_mono_of_le A (by omega) i u h1
        by_cases hui : u ≠ i <;> simp [hAu, hreach, hui]
      · have hui : u ≠ i := fun h => hAu (h ▸ A.refl i)
        by_cases hreach : (relPow A (r.1 + 2)).rel i u <;> simp [hAu, hreach, hui]
    have hdec2 :
        ∑ u ∈ strictOut (relPow A (r.1 + 2)) i, w u =
          (∑ j ∈ strictOut (relPow A (r.1 + 1)) i, w j) +
            ∑ k ∈ shell A (r.1 + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : (relPow A (r.1 + 1)).rel i u
      · have h2 : (relPow A (r.1 + 2)).rel i u := relPow_mono_succ A (r.1 + 1) i u h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ (relPow A (r.1 + 1)).refl i)
        by_cases h2 : (relPow A (r.1 + 2)).rel i u <;> simp [h1, h2, hui]
    linarith
  simp only [transshipmentRow]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  calc
    ∑ r : Fin (q - 1),
        (α r * ∑ j ∈ strictOut (relPow A (r.1 + 1)) i, w j -
          α r * ∑ k ∈ Finset.univ.filter
            (fun k => ¬ A.rel i k ∧ (relPow A (r.1 + 2)).rel i k), w k)
        = ∑ r : Fin (q - 1),
            α r * ((∑ j ∈ shell A 1 i, w j) - ∑ k ∈ shell A (r.1 + 2) i, w k) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_sub, hdiff r]
    _ = (∑ r : Fin (q - 1), α r) * (∑ j ∈ shell A 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (∑ j ∈ shell A 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
      rw [hα_sum, one_mul]

/-- **All-`q` Nested-Chain Expansion Reduction (`qStepExpansion_of_bilateralTransshipment`):**
For EVERY `q ≥ 2`, EVERY reflexive `A` satisfying `NoShortReturn q A`, and EVERY nonnegative
weight vector `w ≥ 0`, `BilateralTransshipment A w` implies the simultaneous `q`-step shell,
`q`-ball, and global degree inequalities at a single vertex `i`:
1. `((q - 1 : ℕ) : ℝ) * w(N_1(i)) ≤ ∑_{r : Fin (q - 1)} w(N_{r+2}(i))`;
2. `(q : ℝ) * w(A°(i)) ≤ w((A^q)°(i))`;
3. `w i + (q : ℝ) * w(A°(i)) ≤ ∑ u, w u`. -/
theorem qStepExpansion_of_bilateralTransshipment {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hU : BilateralTransshipment A w) :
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
  obtain ⟨i, hi⟩ := hU (nestedChainZ A q α) (nestedChainZ_mem_Icc A q α hα_nonneg hα_sum)
  rw [transshipmentRow_nested_chain_eq A hq hns w α hα_nonneg hα_sum i] at hi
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
    exact Finset.mem_erase.mpr ⟨(mem_strictOut.mp hu).1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hShell, hBall, ?_⟩
  linarith

/-- Unweighted degree specialization of `qStepExpansion_of_bilateralTransshipment`. -/
theorem unweighted_qStepExpansion_of_bilateralTransshipment {V : Type*} [Fintype V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (hU : BilateralTransshipment A (fun _ => (1 : ℝ))) :
    ∃ i : V, q * (strictOut A i).card ≤ Fintype.card V - 1 := by
  obtain ⟨i, _, _, hDeg⟩ :=
    qStepExpansion_of_bilateralTransshipment A hq hns (fun _ => 1) (fun _ => zero_le_one) hU
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hDeg
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hnat : ((q * (strictOut A i).card : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    linarith
  exact ⟨i, by exact_mod_cast hnat⟩

/-! ### Pure-`Finset` Non-Abelian Kemperman (1956), Cayley & Vertex-Transitive Closure -/

/-- **Non-Abelian Kemperman Theorem (1956, pure `Finset`):**
In ANY group `G` (Abelian or non-Abelian), if finite subsets `A, B : Finset G` contain `1` and
satisfy `A ∩ B⁻¹ = {1}` (`∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1`), then
`A.card + B.card ≤ (A * B).card + 1`. -/
theorem nonAbelian_kemperman {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  classical
  let C : Finset G := A * B
  let valid : Finset G × Finset G → Prop := fun P =>
    (1 : G) ∈ P.1 ∧ (1 : G) ∈ P.2 ∧
      (∀ e ∈ P.1, ∀ f ∈ P.2, e * f = 1 → e = 1) ∧ P.1 * P.2 ⊆ C
  let ℱ : Finset (Finset G × Finset G) := (C.powerset ×ˢ C.powerset).filter valid
  have hsub_of_mul : ∀ E F : Finset G, (1 : G) ∈ E → (1 : G) ∈ F → E * F ⊆ C →
      E ⊆ C ∧ F ⊆ C := by
    intro E F h1E h1F hmul
    constructor
    · intro e he
      have : e = e * 1 := (mul_one e).symm
      rw [this]
      exact hmul (Finset.mul_mem_mul he h1F)
    · intro f hf
      have : f = 1 * f := (one_mul f).symm
      rw [this]
      exact hmul (Finset.mul_mem_mul h1E hf)
  have hmem_F : ∀ E F : Finset G, valid (E, F) → (E, F) ∈ ℱ := by
    intro E F hval
    have hsub := hsub_of_mul E F hval.1 hval.2.1 hval.2.2.2
    simp only [ℱ, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hsub.1, hsub.2⟩, hval⟩
  have hAB_mem : (A, B) ∈ ℱ := hmem_F A B ⟨h1A, h1B, huniq, Finset.Subset.refl _⟩
  let score : Finset G × Finset G → ℕ := fun P => (P.1.card + P.2.card) * (C.card + 1) + P.1.card
  obtain ⟨⟨E, F⟩, hEF_mem, hEF_max⟩ := Finset.exists_max_image ℱ score ⟨(A, B), hAB_mem⟩
  have hEF_val : valid (E, F) := (Finset.mem_filter.mp hEF_mem).2
  obtain ⟨h1E, h1F, hEF_uniq, hEF_mul⟩ := hEF_val
  have hEF_sub : E ⊆ C ∧ F ⊆ C := hsub_of_mul E F h1E h1F hEF_mul
  have hE_le : E.card ≤ C.card := Finset.card_le_card hEF_sub.1
  have hAB_le_EF : A.card + B.card ≤ E.card + F.card := by
    have hsc := hEF_max (A, B) hAB_mem
    simp only [score] at hsc
    by_contra hlt
    have hge : E.card + F.card + 1 ≤ A.card + B.card := by omega
    have hmul_le : (E.card + F.card + 1) * (C.card + 1) ≤ (A.card + B.card) * (C.card + 1) :=
      Nat.mul_le_mul_right (C.card + 1) hge
    nlinarith
  by_cases hcap : ∀ d ∈ E ∩ F, d = 1
  · have hinter_eq : E ∩ F = {1} := by
      ext d
      simp only [Finset.mem_singleton]
      exact ⟨fun hd => hcap d hd, fun hd => hd ▸ Finset.mem_inter.mpr ⟨h1E, h1F⟩⟩
    have hunion_sub : E ∪ F ⊆ C := Finset.union_subset hEF_sub.1 hEF_sub.2
    have hcard_union : (E ∪ F).card ≤ C.card := Finset.card_le_card hunion_sub
    have hsum := Finset.card_union_add_card_inter E F
    rw [hinter_eq, Finset.card_singleton] at hsum
    dsimp only [C] at hcard_union
    omega
  · push Not at hcap
    obtain ⟨d, hd_inter, hd_ne⟩ := hcap
    obtain ⟨hdE, hdF⟩ := Finset.mem_inter.mp hd_inter
    let Ed : Finset G := E.image (· * d)
    let Ed' : Finset G := E.image (· * d⁻¹)
    let dF : Finset G := F.image (d * ·)
    let d'F : Finset G := F.image (d⁻¹ * ·)
    let E₁ : Finset G := E ∪ Ed
    let F₁ : Finset G := F ∩ d'F
    let E₂ : Finset G := E ∩ Ed'
    let F₂ : Finset G := F ∪ dF
    have h1_mem : (E₁, F₁) ∈ ℱ := by
      refine hmem_F E₁ F₁ ⟨Finset.mem_union_left _ h1E, ?_, ?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨h1F, Finset.mem_image.mpr ⟨d, hdF, inv_mul_cancel d⟩⟩
      · intro x hx y hy hxy
        obtain ⟨hyF, hy_dF⟩ := Finset.mem_inter.mp hy
        obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hy_dF
        rcases Finset.mem_union.mp hx with hxE | hxEd
        · exact hEF_uniq x hxE (d⁻¹ * f) hyF hxy
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd
          have hef : e * f = 1 := by
            have : (e * d) * (d⁻¹ * f) = e * f := by group
            rwa [this] at hxy
          have he1 : e = 1 := hEF_uniq e heE f hfF hef
          subst he1
          rw [one_mul] at hxy
          exact False.elim (hd_ne (hEF_uniq d hdE (d⁻¹ * f) hyF hxy))
      · rw [Finset.mul_subset_iff]
        intro x hx y hy
        obtain ⟨hyF, hy_dF⟩ := Finset.mem_inter.mp hy
        obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hy_dF
        rcases Finset.mem_union.mp hx with hxE | hxEd
        · exact hEF_mul (Finset.mul_mem_mul hxE hyF)
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd
          have : (e * d) * (d⁻¹ * f) = e * f := by group
          rw [this]
          exact hEF_mul (Finset.mul_mem_mul heE hfF)
    have h2_mem : (E₂, F₂) ∈ ℱ := by
      refine hmem_F E₂ F₂ ⟨?_, Finset.mem_union_left _ h1F, ?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨h1E, Finset.mem_image.mpr ⟨d, hdE, mul_inv_cancel d⟩⟩
      · intro x hx y hy hxy
        obtain ⟨hxE, hxEd'⟩ := Finset.mem_inter.mp hx
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd'
        rcases Finset.mem_union.mp hy with hyF | hydF
        · exact hEF_uniq (e * d⁻¹) hxE y hyF hxy
        · obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hydF
          have hef : e * f = 1 := by
            have : (e * d⁻¹) * (d * f) = e * f := by group
            rwa [this] at hxy
          have he1 : e = 1 := hEF_uniq e heE f hfF hef
          subst he1
          rw [one_mul] at hef
          subst hef
          rw [one_mul, mul_one] at hxy
          have hdinv1 : d⁻¹ = 1 := hEF_uniq d⁻¹ (by simpa using hxE) d hdF hxy
          exact False.elim (hd_ne (inv_eq_one.mp hdinv1))
      · rw [Finset.mul_subset_iff]
        intro x hx y hy
        obtain ⟨hxE, hxEd'⟩ := Finset.mem_inter.mp hx
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd'
        rcases Finset.mem_union.mp hy with hyF | hydF
        · exact hEF_mul (Finset.mul_mem_mul hxE hyF)
        · obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hydF
          have : (e * d⁻¹) * (d * f) = e * f := by group
          rw [this]
          exact hEF_mul (Finset.mul_mem_mul heE hfF)
    have hEd_card : Ed.card = E.card := Finset.card_image_of_injective E (mul_left_injective d)
    have hEd'_card : Ed'.card = E.card := Finset.card_image_of_injective E (mul_left_injective d⁻¹)
    have hdF_card : dF.card = F.card := Finset.card_image_of_injective F (mul_right_injective d)
    have hinter_E : (E ∩ Ed).image (· * d⁻¹) = E₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, Ed, E₂, Ed']
      constructor
      · rintro ⟨x, ⟨hxE, e, heE, rfl⟩, rfl⟩
        exact ⟨by simpa using heE, e * d, hxE, by group⟩
      · rintro ⟨hyE, e, heE, rfl⟩
        exact ⟨e, ⟨heE, e * d⁻¹, hyE, by group⟩, rfl⟩
    have hE2_card : E₂.card = (E ∩ Ed).card := by
      rw [← hinter_E, Finset.card_image_of_injective _ (mul_left_injective d⁻¹)]
    have hE_sum : E₁.card + E₂.card = 2 * E.card := by
      rw [hE2_card]
      have := Finset.card_union_add_card_inter E Ed
      rw [hEd_card] at this
      dsimp only [E₁]
      omega
    have hinter_F : (F ∩ dF).image (d⁻¹ * ·) = F₁ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, dF, F₁, d'F]
      constructor
      · rintro ⟨x, ⟨hxF, f, hfF, rfl⟩, rfl⟩
        exact ⟨by simpa using hfF, d * f, hxF, by group⟩
      · rintro ⟨hyF, f, hfF, rfl⟩
        exact ⟨f, ⟨hfF, d⁻¹ * f, hyF, by group⟩, rfl⟩
    have hF1_card : F₁.card = (F ∩ dF).card := by
      rw [← hinter_F, Finset.card_image_of_injective _ (mul_right_injective d⁻¹)]
    have hF_sum : F₂.card + F₁.card = 2 * F.card := by
      rw [hF1_card]
      have := Finset.card_union_add_card_inter F dF
      rw [hdF_card] at this
      dsimp only [F₂]
      omega
    have hE_lt : E.card < E₁.card := by
      have hle : E.card ≤ E₁.card := Finset.card_le_card Finset.subset_union_left
      by_contra hnot
      have heq1 : E₁.card = E.card := by omega
      have heq2 : E₂.card = Ed'.card := by omega
      have hE2_eq : E₂ = Ed' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq2.ge
      have hdinv_mem : d⁻¹ ∈ E := by
        have : d⁻¹ ∈ Ed' := Finset.mem_image.mpr ⟨1, h1E, one_mul d⁻¹⟩
        rw [← hE2_eq] at this
        exact (Finset.mem_inter.mp this).1
      have hdinv1 : d⁻¹ = 1 := hEF_uniq d⁻¹ hdinv_mem d hdF (inv_mul_cancel d)
      exact hd_ne (inv_eq_one.mp hdinv1)
    have hsc1 := hEF_max (E₁, F₁) h1_mem
    have hsc2 := hEF_max (E₂, F₂) h2_mem
    simp only [score] at hsc1 hsc2
    have h1_lt : E₁.card + F₁.card < E.card + F.card := by
      by_contra hge
      have hge' : E.card + F.card ≤ E₁.card + F₁.card := by omega
      have hmul_le : (E.card + F.card) * (C.card + 1) ≤ (E₁.card + F₁.card) * (C.card + 1) :=
        Nat.mul_le_mul_right (C.card + 1) hge'
      omega
    have h2_gt : E.card + F.card + 1 ≤ E₂.card + F₂.card := by omega
    have hmul_le2 : (E.card + F.card + 1) * (C.card + 1) ≤ (E₂.card + F₂.card) * (C.card + 1) :=
      Nat.mul_le_mul_right (C.card + 1) h2_gt
    nlinarith

/-- Unique-representation formulation of Non-Abelian Kemperman (1956): if `a₀ ∈ A`, `b₀ ∈ B`, and
`a₀ * b₀` has a unique representation in `A * B`, then `A.card + B.card ≤ (A * B).card + 1`. -/
theorem nonAbelian_kemperman_unique_rep {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀) :
    A.card + B.card ≤ (A * B).card + 1 := by
  let A' : Finset G := A.image (a₀⁻¹ * ·)
  let B' : Finset G := B.image (· * b₀⁻¹)
  have h1A' : (1 : G) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have h1B' : (1 : G) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
  have huniq' : ∀ x ∈ A', ∀ y ∈ B', x * y = 1 → x = 1 := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a * b = a₀ * b₀ := by
      calc a * b = a₀ * ((a₀⁻¹ * a) * (b * b₀⁻¹)) * b₀ := by group
        _ = a₀ * 1 * b₀ := by rw [hxy]
        _ = a₀ * b₀ := by group
    have ha_eq : a = a₀ := huniq a ha b hb hab
    subst ha_eq
    exact inv_mul_cancel a
  have hk := nonAbelian_kemperman A' B' h1A' h1B' huniq'
  have hA'_card : A'.card = A.card := Finset.card_image_of_injective A (mul_right_injective a₀⁻¹)
  have hB'_card : B'.card = B.card := Finset.card_image_of_injective B (mul_left_injective b₀⁻¹)
  have hAB'_eq : A' * B' = (A * B).image (fun c => a₀⁻¹ * c * b₀⁻¹) := by
    ext z
    simp only [Finset.mem_mul, Finset.mem_image, A', B']
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by group⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a₀⁻¹ * a, ⟨a, ha, rfl⟩, b * b₀⁻¹, ⟨b, hb, rfl⟩, by group⟩
  have hinj : Function.Injective (fun c : G => a₀⁻¹ * c * b₀⁻¹) :=
    (mul_left_injective b₀⁻¹).comp (mul_right_injective a₀⁻¹)
  have hAB'_card : (A' * B').card = (A * B).card := by
    rw [hAB'_eq, Finset.card_image_of_injective _ hinj]
  omega

/-- The reflexive Cayley relation `Cay(G, S)` (`u → v ↔ u⁻¹ * v ∈ S`) for `1 ∈ S`. -/
def cayleyRel (G : Type*) [Group G] (S : Finset G) (h1S : (1 : G) ∈ S) : ReflRel G where
  rel u v := u⁻¹ * v ∈ S
  refl u := by simpa using h1S

/-- **Universal Cayley Shift Bijection:**
For every finite group `G` and every `S : Finset G` with `1 ∈ S`, there exists a bijection
`φ : {x : G // x ∉ S⁻¹} ≃ {y : G // y ∉ S}` such that `(φ x).1 * x.1⁻¹ ∈ S` for all `x`. -/
theorem cayley_exists_shift_bijection {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) :
    ∃ φ : {x : G // x ∉ S⁻¹} ≃ {y : G // y ∉ S}, ∀ x : {x : G // x ∉ S⁻¹},
      (φ x).1 * x.1⁻¹ ∈ S := by
  let : Fintype G := Fintype.ofFinite G
  let t : {x : G // x ∉ S⁻¹} → Finset G := fun x => (S.image (· * x.1)) \ S
  have hhall : ∀ s : Finset {x : G // x ∉ S⁻¹}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let X : Finset G := s.image Subtype.val
      have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have h1_not_X : (1 : G) ∉ X := by
        intro h1X
        obtain ⟨x, _, hx1⟩ := Finset.mem_image.mp h1X
        apply x.2
        rw [hx1]
        exact Finset.mem_inv.mpr ⟨1, h1S, inv_one⟩
      let B : Finset G := insert 1 X
      have hB_card : B.card = s.card + 1 := by
        rw [Finset.card_insert_of_notMem h1_not_X, hX_card]
      have huniq : ∀ a ∈ S, ∀ b ∈ B, a * b = 1 → a = 1 := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp hb with rfl | hbX
        · simpa using hab
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hbX
          exfalso
          apply x.2
          have hxinv : a⁻¹ = x.1 := (eq_inv_of_mul_eq_one_right hab).symm
          exact Finset.mem_inv.mpr ⟨a, ha, hxinv⟩
      have hkemp : S.card + B.card ≤ (S * B).card + 1 :=
        nonAbelian_kemperman S B h1S (Finset.mem_insert_self 1 X) huniq
      have hsub : S * B ⊆ S ∪ s.biUnion t := by
        rw [Finset.mul_subset_iff]
        intro a ha b hb
        rcases Finset.mem_insert.mp hb with rfl | hbX
        · exact Finset.mem_union_left _ (by simpa using ha)
        · by_cases habS : a * b ∈ S
          · exact Finset.mem_union_left _ habS
          · obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hbX
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxs, ?_⟩)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, habS⟩
      have hcard_le : (S * B).card ≤ S.card + (s.biUnion t).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le S (s.biUnion t))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let g : {x : G // x ∉ S⁻¹} → {y : G // y ∉ S} :=
    fun x => ⟨f x, (Finset.mem_sdiff.mp (hf_mem x)).2⟩
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    exact hf_inj (congrArg Subtype.val h)
  have hcard_eq : Fintype.card {x : G // x ∉ S⁻¹} = Fintype.card {y : G // y ∉ S} := by
    rw [Fintype.card_subtype_compl (fun x : G => x ∈ S⁻¹),
      Fintype.card_subtype_compl (fun y : G => y ∈ S),
      Fintype.card_coe, Fintype.card_coe, Finset.card_inv]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective g hg_bij, fun x => ?_⟩
  have hmem_img : f x ∈ S.image (· * x.1) := (Finset.mem_sdiff.mp (hf_mem x)).1
  obtain ⟨a, haS, haeq⟩ := Finset.mem_image.mp hmem_img
  have hcalc : (Equiv.ofBijective g hg_bij x).1 * x.1⁻¹ = a := by
    change f x * x.1⁻¹ = a
    rw [← haeq]
    group
  rw [hcalc]
  exact haS

/-- Uniform Hall-flow certificate for every finite Cayley reflexive relation and every `w ≥ 0`. -/
theorem cayley_hallFlowCert_uniform {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g) :
    Nonempty (HallFlowCert (cayleyRel G S h1S) w (fun _ => (1 : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  obtain ⟨φ, hφ⟩ := cayley_exists_shift_bijection S h1S
  let n : ℝ := (Fintype.card G : ℝ)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let f : (G × G) → (G × G) → ℝ := fun ik e =>
    if e.2 = ik.2 ∧ ∃ hx : e.1⁻¹ * e.2 ∉ S⁻¹, ik.1⁻¹ * ik.2 = (φ ⟨e.1⁻¹ * e.2, hx⟩).1 then
      w ik.2 / n
    else 0
  have hf_nonneg : ∀ ik e, 0 ≤ f ik e := by
    intro ik e
    simp only [f]
    split_ifs
    · exact div_nonneg (hw ik.2) hn_nonneg
    · exact le_rfl
  refine ⟨⟨f, hf_nonneg, ?_, ?_⟩⟩
  · intro i k hnik
    have hy : i⁻¹ * k ∉ S := hnik
    let x₀ : {x : G // x ∉ S⁻¹} := φ.symm ⟨i⁻¹ * k, hy⟩
    let a₀ : G := k * x₀.1⁻¹
    have hle :
        ∑ e ∈ coveringGamma (cayleyRel G S h1S) i k, f (i, k) e ≤
          ∑ e ∈ ({(a₀, k)} : Finset (G × G)), f (i, k) e := by
      refine sum_le_sum_of_support_subset (fun e => hf_nonneg (i, k) e) (fun ⟨a, b⟩ _ hne => ?_)
      simp only [f] at hne
      split_ifs at hne with hcond
      · rcases hcond with ⟨rfl, hx, heq⟩
        have hsub_eq : (⟨i⁻¹ * b, hy⟩ : {y : G // y ∉ S}) = φ ⟨a⁻¹ * b, hx⟩ :=
          Subtype.ext heq
        have hx_eq : (⟨a⁻¹ * b, hx⟩ : {x : G // x ∉ S⁻¹}) = x₀ := by
          simp only [x₀, hsub_eq, Equiv.symm_apply_apply]
        have ha_eq : a = a₀ := by
          have hv : a⁻¹ * b = x₀.1 := congrArg Subtype.val hx_eq
          calc
            a = b * (a⁻¹ * b)⁻¹ := by group
            _ = b * x₀.1⁻¹ := by rw [hv]
        exact Finset.mem_singleton.mpr (Prod.ext ha_eq rfl)
      · exact False.elim (hne rfl)
    refine le_trans hle ?_
    simp only [Finset.sum_singleton, f]
    split_ifs
    · have : (1 : ℝ) / n * w k = w k / n := by ring
      linarith
    · exact mul_nonneg (div_nonneg zero_le_one hn_nonneg) (hw k)
  · intro a b hab hnba
    have hx : a⁻¹ * b ∉ S⁻¹ := by
      intro hmem
      obtain ⟨s, hs, hs_inv⟩ := Finset.mem_inv.mp hmem
      have hba : b⁻¹ * a = s := by
        calc
          b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
          _ = s⁻¹⁻¹ := by rw [← hs_inv]
          _ = s := inv_inv s
      exact hnba (show b⁻¹ * a ∈ S by rw [hba]; exact hs)
    let y : {y : G // y ∉ S} := φ ⟨a⁻¹ * b, hx⟩
    let i₀ : G := b * y.1⁻¹
    have hi₀_non : ¬ (cayleyRel G S h1S).rel i₀ b := by
      change i₀⁻¹ * b ∉ S
      have : i₀⁻¹ * b = y.1 := by simp only [i₀]; group
      rw [this]
      exact y.2
    have hgam : (a, b) ∈ coveringGamma (cayleyRel G S h1S) i₀ b := by
      simp only [coveringGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨hab, hnba, Or.inl ⟨?_, trivial⟩⟩
      change i₀⁻¹ * a ∈ S
      have : i₀⁻¹ * a = y.1 * (a⁻¹ * b)⁻¹ := by simp only [i₀]; group
      rw [this]
      exact hφ ⟨a⁻¹ * b, hx⟩
    have hval : f (i₀, b) (a, b) = (1 : ℝ) / n * w b := by
      have hcond : b = b ∧ ∃ hx' : a⁻¹ * b ∉ S⁻¹, i₀⁻¹ * b = (φ ⟨a⁻¹ * b, hx'⟩).1 :=
        ⟨rfl, hx, by simp only [i₀, y]; group⟩
      simp only [f, ite_eq_left hcond]
      ring
    rw [← hval]
    refine Finset.single_le_sum (fun ik _ => hf_nonneg ik (a, b)) ?_
    simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hi₀_non, hgam⟩

/-- Uniform row-sum bound for every finite Cayley reflexive relation and all `w ≥ 0`, `z ≥ 0`. -/
theorem cayley_sum_transshipmentRow_le_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g)
    {z : G × G → ℝ} (hz : ∀ e : G × G, 0 ≤ z e) :
    ∑ i : G, transshipmentRow (cayleyRel G S h1S) w z i ≤ 0 := by
  obtain ⟨cert⟩ := cayley_hallFlowCert_uniform S h1S w hw
  have hsum := hallFlowCert_implies_weighted_sum_le_zero (cayleyRel G S h1S) w
    (fun _ => (1 : ℝ) / (Fintype.card G : ℝ)) cert hz
  rw [← Finset.mul_sum] at hsum
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (Fintype.card G : ℝ) := div_pos zero_lt_one hn_pos
  exact nonpos_of_mul_nonpos_right hsum hinv_pos

/-- Unconditional real-weighted bilateral transshipment closure for all finite Cayley reflexive
relations (arbitrary digons and cycles allowed). -/
theorem cayley_bilateralTransshipment {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g) :
    BilateralTransshipment (cayleyRel G S h1S) w := by
  obtain ⟨cert⟩ := cayley_hallFlowCert_uniform S h1S w hw
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  refine hallFlowCert_implies_bilateralTransshipment (cayleyRel G S h1S) w
    (fun _ => (1 : ℝ) / (Fintype.card G : ℝ)) (fun _ => by positivity) ?_ cert
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_one_div_cancel hn_pos.ne']
  exact zero_lt_one

/-- Unconditional all-`q` (`2 ≤ q`) real-weighted expansion on all finite Cayley reflexive
relations satisfying `NoShortReturn q`. -/
theorem cayley_qStepExpansion {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S)
    {q : ℕ} (hq : 2 ≤ q) (hns : NoShortReturn q (cayleyRel G S h1S))
    (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g) :
    ∃ i : G,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell (cayleyRel G S h1S) 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell (cayleyRel G S h1S) (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ strictOut (cayleyRel G S h1S) i, w j) ≤
          ∑ u ∈ strictOut (relPow (cayleyRel G S h1S) q) i, w u) ∧
      (w i + (q : ℝ) * (∑ j ∈ strictOut (cayleyRel G S h1S) i, w j) ≤ ∑ u : G, w u) :=
  qStepExpansion_of_bilateralTransshipment (cayleyRel G S h1S) hq hns w hw
    (cayley_bilateralTransshipment S h1S w hw)

/-- Exact stabilizer fiber-scaling identity lifting any finite vertex-transitive reflexive relation
`(V, A)` along `g ↦ g • v₀` to a Cayley relation on `G`. -/
theorem vertexTransitive_fiber_transshipmentRow_eq
    {G V : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (v₀ : V) (w : V → ℝ) (z : V × V → ℝ) (g : G) :
    let S : Finset G := open Classical in Finset.univ.filter fun h : G => A.rel v₀ (h • v₀)
    have h1S : (1 : G) ∈ S := by
      classical
      simp [S, A.refl v₀]
    let Stab : Finset G := Finset.univ.filter fun h : G => h • v₀ = v₀
    transshipmentRow (cayleyRel G S h1S) (fun h => w (h • v₀))
        (fun e => z (e.1 • v₀, e.2 • v₀)) g =
      (Stab.card : ℝ) * transshipmentRow A w z (g • v₀) := by
  classical
  intro S h1S Stab
  have hrel_cay : ∀ g₁ g₂ : G, (cayleyRel G S h1S).rel g₁ g₂ ↔ A.rel (g₁ • v₀) (g₂ • v₀) := by
    intro g₁ g₂
    simp only [cayleyRel, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hinv g₁ v₀ ((g₁⁻¹ * g₂) • v₀), ← mul_smul, mul_inv_cancel_left]
  have hfib_card : ∀ j : V, (Finset.univ.filter fun h : G => h • v₀ = j).card = Stab.card := by
    intro j
    obtain ⟨g_j, hgj⟩ := MulAction.exists_smul_eq G v₀ j
    have himg : (Finset.univ.filter fun h : G => h • v₀ = j) = Stab.image (g_j * ·) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Stab]
      constructor
      · intro hh
        refine ⟨g_j⁻¹ * h, ?_, mul_inv_cancel_left g_j h⟩
        rw [mul_smul, hh, ← hgj, inv_smul_smul]
      · rintro ⟨s, hs, rfl⟩
        rw [mul_smul, hs, hgj]
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective g_j)]
  have hsum_fib : ∀ (F : V → ℝ), ∑ h : G, F (h • v₀) = (Stab.card : ℝ) * ∑ j : V, F j := by
    intro F
    calc
      ∑ h : G, F (h • v₀)
          = ∑ j : V, ∑ h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F (h • v₀) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = ∑ j : V, (Stab.card : ℝ) * F j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst :
            ∑ h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F (h • v₀) =
              ∑ _h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F j :=
          Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]
        rw [hconst, Finset.sum_const, hfib_card j, nsmul_eq_mul]
      _ = (Stab.card : ℝ) * ∑ j : V, F j := (Finset.mul_sum _ _ _).symm
  have hfirst :
      ∑ h ∈ compatEdges (cayleyRel G S h1S) g, w (h • v₀) * z (g • v₀, h • v₀) =
        (Stab.card : ℝ) * ∑ j ∈ compatEdges A (g • v₀), w j * z (g • v₀, j) := by
    calc
      ∑ h ∈ compatEdges (cayleyRel G S h1S) g, w (h • v₀) * z (g • v₀, h • v₀)
          = ∑ h : G, if h • v₀ ≠ g • v₀ ∧ ¬ A.rel (h • v₀) (g • v₀) then
              w (h • v₀) * z (g • v₀, h • v₀) else 0 := by
        rw [compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        have hiff : (h ≠ g ∧ ¬ (cayleyRel G S h1S).rel h g) ↔
            (h • v₀ ≠ g • v₀ ∧ ¬ A.rel (h • v₀) (g • v₀)) := by
          rw [hrel_cay h g]
          constructor
          · rintro ⟨_, hn⟩
            exact ⟨fun heq => hn (heq ▸ A.refl _), hn⟩
          · rintro ⟨hne, hn⟩
            exact ⟨fun heq => hne (heq ▸ rfl), hn⟩
        simp [hiff]
      _ = (Stab.card : ℝ) * ∑ j : V, if j ≠ g • v₀ ∧ ¬ A.rel j (g • v₀) then
            w j * z (g • v₀, j) else 0 :=
        hsum_fib fun j => if j ≠ g • v₀ ∧ ¬ A.rel j (g • v₀) then w j * z (g • v₀, j) else 0
      _ = (Stab.card : ℝ) * ∑ j ∈ compatEdges A (g • v₀), w j * z (g • v₀, j) := by
        rw [compatEdges, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ≠ g • v₀ ∧ ¬ A.rel j (g • v₀) <;> simp [hj]
  have hgam_img :
      ∀ g' : G,
        (coveringGamma (cayleyRel G S h1S) g g').image (fun e => (e.1 • v₀, e.2 • v₀)) =
          coveringGamma A (g • v₀) (g' • v₀) := by
    intro g'
    ext ⟨a, b⟩
    simp only [Finset.mem_image, coveringGamma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, ⟨_, hna, hcases⟩, hproj⟩
      simp only [Prod.mk.injEq] at hproj
      rcases hproj with ⟨rfl, rfl⟩
      have hna' : ¬ A.rel (g₂ • v₀) (g₁ • v₀) := (hrel_cay g₂ g₁).not.mp hna
      refine ⟨fun heq => hna' (heq ▸ A.refl _), hna', ?_⟩
      rcases hcases with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨(hrel_cay g g₁).mp h1, rfl⟩
      · exact Or.inr ⟨rfl, (hrel_cay g₂ g').mp h2⟩
    · rintro ⟨hab, hnba, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq G v₀ a
        refine ⟨(g₁, g'), ⟨fun heq => hab (by dsimp only at heq; rw [heq]),
          (hrel_cay g' g₁).not.mpr hnba, Or.inl ⟨(hrel_cay g g₁).mpr h1, rfl⟩⟩, rfl⟩
      · obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq G v₀ b
        refine ⟨(g, g₂), ⟨fun heq => hab (by dsimp only at heq; rw [heq]),
          (hrel_cay g₂ g).not.mpr hnba, Or.inr ⟨rfl, (hrel_cay g₂ g').mpr h2⟩⟩, rfl⟩
  have hsecond :
      ∑ g' ∈ Finset.univ.filter (fun g' => ¬ (cayleyRel G S h1S).rel g g'),
          w (g' • v₀) *
            (if h : (coveringGamma (cayleyRel G S h1S) g g').Nonempty then
              (coveringGamma (cayleyRel G S h1S) g g').sup' h
                (fun e => z (e.1 • v₀, e.2 • v₀)) else 0) =
        (Stab.card : ℝ) *
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel (g • v₀) k),
            w k * (if h : (coveringGamma A (g • v₀) k).Nonempty then
              (coveringGamma A (g • v₀) k).sup' h z else 0) := by
    have hsup_eq :
        ∀ g' : G,
          (if h : (coveringGamma (cayleyRel G S h1S) g g').Nonempty then
            (coveringGamma (cayleyRel G S h1S) g g').sup' h
              (fun e => z (e.1 • v₀, e.2 • v₀)) else 0) =
          (if h : (coveringGamma A (g • v₀) (g' • v₀)).Nonempty then
            (coveringGamma A (g • v₀) (g' • v₀)).sup' h z else 0) := by
      intro g'
      have hne_iff :
          (coveringGamma (cayleyRel G S h1S) g g').Nonempty ↔
            (coveringGamma A (g • v₀) (g' • v₀)).Nonempty := by
        rw [← hgam_img g', Finset.image_nonempty]
      by_cases hne : (coveringGamma (cayleyRel G S h1S) g g').Nonempty
      · have hne' : (coveringGamma A (g • v₀) (g' • v₀)).Nonempty := hne_iff.mp hne
        rw [dite_eq_left hne, dite_eq_left hne']
        have himg_sup :
            ((coveringGamma (cayleyRel G S h1S) g g').image
              (fun e => (e.1 • v₀, e.2 • v₀))).sup' (hne.image _) z =
              (coveringGamma (cayleyRel G S h1S) g g').sup' hne
                (fun e => z (e.1 • v₀, e.2 • v₀)) := by
          rw [Finset.sup'_image]
          rfl
        rw [← himg_sup]
        congr 1
        exact hgam_img g'
      · have hne' : ¬ (coveringGamma A (g • v₀) (g' • v₀)).Nonempty := mt hne_iff.mpr hne
        rw [dite_eq_right hne, dite_eq_right hne']
    calc
      ∑ g' ∈ Finset.univ.filter (fun g' => ¬ (cayleyRel G S h1S).rel g g'),
          w (g' • v₀) *
            (if h : (coveringGamma (cayleyRel G S h1S) g g').Nonempty then
              (coveringGamma (cayleyRel G S h1S) g g').sup' h
                (fun e => z (e.1 • v₀, e.2 • v₀)) else 0)
          = ∑ g' : G, if ¬ A.rel (g • v₀) (g' • v₀) then
              w (g' • v₀) *
                (if h : (coveringGamma A (g • v₀) (g' • v₀)).Nonempty then
                  (coveringGamma A (g • v₀) (g' • v₀)).sup' h z else 0) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [hrel_cay g g', hsup_eq g']
      _ = (Stab.card : ℝ) * ∑ k : V, if ¬ A.rel (g • v₀) k then
            w k * (if h : (coveringGamma A (g • v₀) k).Nonempty then
              (coveringGamma A (g • v₀) k).sup' h z else 0) else 0 :=
        hsum_fib fun k => if ¬ A.rel (g • v₀) k then
          w k * (if h : (coveringGamma A (g • v₀) k).Nonempty then
            (coveringGamma A (g • v₀) k).sup' h z else 0) else 0
      _ = (Stab.card : ℝ) *
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel (g • v₀) k),
              w k * (if h : (coveringGamma A (g • v₀) k).Nonempty then
                (coveringGamma A (g • v₀) k).sup' h z else 0) := by
        rw [Finset.sum_filter]
  simp only [transshipmentRow]
  rw [hfirst, hsecond]
  ring

/-- Uniform row-sum bound for every finite vertex-transitive reflexive relation and all `w ≥ 0`,
`z ≥ 0`. -/
theorem vertexTransitive_sum_transshipmentRow_le_zero
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    {z : V × V → ℝ} (hz : ∀ e : V × V, 0 ≤ z e) :
    ∑ i : V, transshipmentRow A w z i ≤ 0 := by
  let : Fintype G := Fintype.ofFinite G
  classical
  let v₀ : V := Classical.arbitrary V
  let S : Finset G := Finset.univ.filter fun h : G => A.rel v₀ (h • v₀)
  have h1S : (1 : G) ∈ S := by simp [S, A.refl v₀]
  let Stab : Finset G := Finset.univ.filter fun h : G => h • v₀ = v₀
  have hStab_pos : (0 : ℝ) < (Stab.card : ℝ) := by
    have h1 : (1 : G) ∈ Stab := by simp [Stab]
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  have hfib_card : ∀ j : V, (Finset.univ.filter fun h : G => h • v₀ = j).card = Stab.card := by
    intro j
    obtain ⟨g_j, hgj⟩ := MulAction.exists_smul_eq G v₀ j
    have himg : (Finset.univ.filter fun h : G => h • v₀ = j) = Stab.image (g_j * ·) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Stab]
      constructor
      · intro hh
        refine ⟨g_j⁻¹ * h, ?_, mul_inv_cancel_left g_j h⟩
        rw [mul_smul, hh, ← hgj, inv_smul_smul]
      · rintro ⟨s, hs, rfl⟩
        rw [mul_smul, hs, hgj]
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective g_j)]
  have hcay_le :
      ∑ g : G, transshipmentRow (cayleyRel G S h1S) (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g ≤ 0 :=
    cayley_sum_transshipmentRow_le_zero S h1S (fun h => w (h • v₀)) (fun h => hw (h • v₀))
      (fun e => hz (e.1 • v₀, e.2 • v₀))
  have hscale :
      ∑ g : G, transshipmentRow (cayleyRel G S h1S) (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g =
        ((Stab.card : ℝ) * (Stab.card : ℝ)) * ∑ i : V, transshipmentRow A w z i := by
    calc
      ∑ g : G, transshipmentRow (cayleyRel G S h1S) (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g
          = ∑ g : G, (Stab.card : ℝ) * transshipmentRow A w z (g • v₀) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        exact vertexTransitive_fiber_transshipmentRow_eq A hinv v₀ w z g
      _ = (Stab.card : ℝ) * ∑ g : G, transshipmentRow A w z (g • v₀) :=
        (Finset.mul_sum _ _ _).symm
      _ = (Stab.card : ℝ) *
            ∑ i : V, ∑ g ∈ Finset.univ.filter (fun g : G => g • v₀ = i),
              transshipmentRow A w z (g • v₀) := by
        congr 1
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = (Stab.card : ℝ) * ∑ i : V, (Stab.card : ℝ) * transshipmentRow A w z i := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst :
            ∑ g ∈ Finset.univ.filter (fun g : G => g • v₀ = i), transshipmentRow A w z (g • v₀) =
              ∑ _g ∈ Finset.univ.filter (fun g : G => g • v₀ = i), transshipmentRow A w z i :=
          Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
        rw [hconst, Finset.sum_const, hfib_card i, nsmul_eq_mul]
      _ = ((Stab.card : ℝ) * (Stab.card : ℝ)) * ∑ i : V, transshipmentRow A w z i := by
        rw [← Finset.mul_sum, mul_assoc]
  rw [hscale] at hcay_le
  exact nonpos_of_mul_nonpos_right hcay_le (mul_pos hStab_pos hStab_pos)

/-- Unconditional real-weighted bilateral transshipment closure for every finite nonempty
vertex-transitive reflexive relation (under a transitive automorphism action `MulAction G V`). -/
theorem vertexTransitive_bilateralTransshipment
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    BilateralTransshipment A w := by
  intro z hz
  have hsum := vertexTransitive_sum_transshipmentRow_le_zero A hinv w hw fun e => (hz e).1
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ i : V, transshipmentRow A w z i :=
    Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
  linarith

/-- Automorphism subgroup of a reflexive relation `A` inside `Equiv.Perm V`. -/
def autSubgroup {V : Type*} (A : ReflRel V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ u v : V, A.rel (σ u) (σ v) ↔ A.rel u v}
  one_mem' _ _ := Iff.rfl
  mul_mem' hσ hτ u v := (hσ _ _).trans (hτ u v)
  inv_mem' {σ} hσ u v := by
    have := hσ (σ⁻¹ u) (σ⁻¹ v)
    simpa using this.symm

/-- `RelIso` formulation: every finite nonempty reflexive relation whose automorphism group
`RelIso A.rel A.rel` acts transitively on `V` satisfies `BilateralTransshipment A w` for every
`w ≥ 0`. -/
theorem vertexTransitive_relIso_bilateralTransshipment
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (htrans : ∀ u v : V, ∃ σ : RelIso A.rel A.rel, σ u = v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    BilateralTransshipment A w := by
  let G := autSubgroup A
  have : MulAction.IsPretransitive G V :=
    ⟨fun u v => by
      obtain ⟨σ, hσ⟩ := htrans u v
      refine ⟨⟨σ.toEquiv, fun x y => σ.map_rel_iff⟩, hσ⟩⟩
  exact vertexTransitive_bilateralTransshipment (G := G) A (fun g u v => g.2 u v) w hw

/-- Unconditional all-`q` (`2 ≤ q`) real-weighted shell, `q`-ball, and global degree expansion on
all finite vertex-transitive reflexive relations satisfying `NoShortReturn q A`. -/
theorem vertexTransitive_qStepExpansion
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    {q : ℕ} (hq : 2 ≤ q) (hns : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u ∈ strictOut (relPow A q) i, w u) ∧
      (w i + (q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u : V, w u) :=
  qStepExpansion_of_bilateralTransshipment A hq hns w hw
    (vertexTransitive_bilateralTransshipment A hinv w hw)

end Section1TransshipmentAndKemperman

/-! ## Section 2: Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT,
Left-Factored Cross-Residual Compatibility & Saturated Girth-`≥ 4` Transpose Cancellation -/

section Section2BiWeightedBCCT

section ArchimedeanHall

variable {V : Type*}

private def multSet [DecidableEq V] (S : Finset V) (c : V → ℕ) : Finset (V × ℕ) :=
  S.biUnion fun v => (Finset.range (c v)).image fun i => (v, i)

private lemma mem_multSet [DecidableEq V] {S : Finset V} {c : V → ℕ} {p : V × ℕ} :
    p ∈ multSet S c ↔ p.1 ∈ S ∧ p.2 < c p.1 := by
  simp only [multSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨v, hvS, i, hi, rfl⟩
    exact ⟨hvS, hi⟩
  · rintro ⟨hpS, hplt⟩
    exact ⟨p.1, hpS, p.2, hplt, rfl⟩

private lemma multSet_pairwiseDisjoint [DecidableEq V] (S : Finset V) (c : V → ℕ) :
    Set.PairwiseDisjoint (S : Set V) fun v => (Finset.range (c v)).image fun i => (v, i) := by
  intro u _ v _ huv
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hpu hpv
  rcases Finset.mem_image.mp hpu with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hpv with ⟨j, _, hEq⟩
  exact huv (Prod.mk.inj hEq).1.symm

private lemma card_multSet [DecidableEq V] (S : Finset V) (c : V → ℕ) :
    (multSet S c).card = ∑ v ∈ S, c v := by
  rw [multSet, Finset.card_biUnion (multSet_pairwiseDisjoint S c)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

private lemma sum_multSet [DecidableEq V] (S : Finset V) (c : V → ℕ) (f : V → ℝ) :
    ∑ p ∈ multSet S c, f p.1 = ∑ v ∈ S, (c v : ℝ) * f v := by
  rw [multSet, Finset.sum_biUnion (multSet_pairwiseDisjoint S c)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private noncomputable def hallNbr (X : Finset V) (E : V → V → Prop) (S : Finset V) : Finset V :=
  open Classical in X.filter fun x => ∃ u ∈ S, E u x

private lemma mem_hallNbr {X : Finset V} {E : V → V → Prop} {S : Finset V} {x : V} :
    x ∈ hallNbr X E S ↔ x ∈ X ∧ ∃ u ∈ S, E u x := by
  classical
  simp [hallNbr]

private lemma real_weighted_hall_sum_le
    (U X : Finset V) (E : V → V → Prop) {w α β : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v)
    (hα : ∀ u ∈ U, 0 ≤ α u)
    (hβ : ∀ x ∈ X, 0 ≤ β x)
    (hHall : ∀ S : Finset V, S ⊆ U → ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr X E S, w x)
    (hPair : ∀ u ∈ U, ∀ x ∈ X, E u x → α u ≤ β x) :
    ∑ u ∈ U, w u * α u ≤ ∑ x ∈ X, w x * β x := by
  classical
  have hScale : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * (∑ u ∈ U, w u * α u - ∑ x ∈ X, w x * β x) ≤
        (∑ u ∈ U, α u) + (∑ x ∈ X, β x) := by
    intro k
    let N : ℕ := k + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let a : V → ℕ := fun u => ⌊(N : ℝ) * w u⌋₊
    let b : V → ℕ := fun x => ⌈(N : ℝ) * w x⌉₊
    let L : Finset (V × ℕ) := multSet U a
    let nbr : {p : V × ℕ // p ∈ L} → Finset (V × ℕ) :=
      fun p => multSet (X.filter fun x => E p.1.1 x) b
    have hHallNat : ∀ T : Finset {p : V × ℕ // p ∈ L}, T.card ≤ (T.biUnion nbr).card := by
      intro T
      let S : Finset V := T.image fun p => p.1.1
      have hSU : S ⊆ U := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
        exact (mem_multSet.mp p.2).1
      have hT_le : T.card ≤ ∑ u ∈ S, a u := by
        rw [← card_multSet]
        have hsub : T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multSet S a := by
          intro q hq
          rcases Finset.mem_map.mp hq with ⟨p, hpT, rfl⟩
          exact mem_multSet.mpr ⟨Finset.mem_image.mpr ⟨p, hpT, rfl⟩, (mem_multSet.mp p.2).2⟩
        simpa only [Finset.card_map] using Finset.card_le_card hsub
      let NS : Finset V := hallNbr X E S
      have hbiU_eq : T.biUnion nbr = multSet NS b := by
        ext q
        simp only [Finset.mem_biUnion, nbr, mem_multSet, Finset.mem_filter, NS, mem_hallNbr, S,
          Finset.mem_image]
        constructor
        · rintro ⟨p, hpT, ⟨hqX, hEpq⟩, hqlt⟩
          exact ⟨⟨hqX, ⟨p.1.1, ⟨p, hpT, rfl⟩, hEpq⟩⟩, hqlt⟩
        · rintro ⟨⟨hqX, ⟨u, ⟨p, hpT, rfl⟩, hEpq⟩⟩, hqlt⟩
          exact ⟨p, hpT, ⟨hqX, hEpq⟩, hqlt⟩
      rw [hbiU_eq, card_multSet]
      have hSum_le : ∑ u ∈ S, a u ≤ ∑ x ∈ NS, b x := by
        have hReal : ((∑ u ∈ S, a u : ℕ) : ℝ) ≤ ((∑ x ∈ NS, b x : ℕ) : ℝ) := by
          push_cast
          calc
            ∑ u ∈ S, (a u : ℝ)
              ≤ ∑ u ∈ S, (N : ℝ) * w u :=
                Finset.sum_le_sum fun u _ => Nat.floor_le (mul_nonneg hN_pos.le (hw u))
            _ = (N : ℝ) * ∑ u ∈ S, w u := (Finset.mul_sum S w (N : ℝ)).symm
            _ ≤ (N : ℝ) * ∑ x ∈ NS, w x :=
                mul_le_mul_of_nonneg_left (hHall S hSU) hN_pos.le
            _ = ∑ x ∈ NS, (N : ℝ) * w x := Finset.mul_sum NS w (N : ℝ)
            _ ≤ ∑ x ∈ NS, (b x : ℝ) := Finset.sum_le_sum fun x _ => Nat.le_ceil _
        exact Nat.cast_le.mp hReal
      exact hT_le.trans hSum_le
    obtain ⟨matchFn, hmatch_inj, hmatch_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHallNat
    have hIntSum : ∑ u ∈ U, (a u : ℝ) * α u ≤ ∑ x ∈ X, (b x : ℝ) * β x := by
      calc
        ∑ u ∈ U, (a u : ℝ) * α u
          = ∑ p ∈ L, α p.1 := (sum_multSet U a α).symm
        _ = ∑ p : {p // p ∈ L}, α p.1.1 := (Finset.sum_coe_sort L (fun p => α p.1)).symm
        _ ≤ ∑ p : {p // p ∈ L}, β (matchFn p).1 := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hpU : p.1.1 ∈ U := (mem_multSet.mp p.2).1
              have hmq := Finset.mem_filter.mp (mem_multSet.mp (hmatch_mem p)).1
              exact hPair p.1.1 hpU (matchFn p).1 hmq.1 hmq.2
        _ = ∑ q ∈ Finset.univ.image matchFn, β q.1 := by
              rw [Finset.sum_image fun _ _ _ _ h => hmatch_inj h]
        _ ≤ ∑ q ∈ multSet X b, β q.1 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro q hq
                rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
                have hmem := mem_multSet.mp (hmatch_mem p)
                exact mem_multSet.mpr ⟨(Finset.mem_filter.mp hmem.1).1, hmem.2⟩
              · intro q hq _
                exact hβ q.1 (mem_multSet.mp hq).1
        _ = ∑ x ∈ X, (b x : ℝ) * β x := sum_multSet X b β
    have hLo :
        (N : ℝ) * (∑ u ∈ U, w u * α u) - ∑ u ∈ U, α u ≤ ∑ u ∈ U, (a u : ℝ) * α u := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      have hfl : (N : ℝ) * w u - 1 ≤ (a u : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N : ℝ) * w u)]
      have hmul := mul_le_mul_of_nonneg_right hfl (hα u hu)
      linarith
    have hHi :
        ∑ x ∈ X, (b x : ℝ) * β x ≤ (N : ℝ) * (∑ x ∈ X, w x * β x) + ∑ x ∈ X, β x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      have hce : (b x : ℝ) ≤ (N : ℝ) * w x + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hN_pos.le (hw x))).le
      have hmul := mul_le_mul_of_nonneg_right hce (hβ x hx)
      linarith
    linarith
  by_contra hlt
  push Not at hlt
  set D : ℝ := ∑ u ∈ U, w u * α u - ∑ x ∈ X, w x * β x
  set C : ℝ := (∑ u ∈ U, α u) + (∑ x ∈ X, β x)
  have hD : 0 < D := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (C / D)
  have hk1 : C / D < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hgt : C < ((k + 1 : ℕ) : ℝ) * D := (div_lt_iff₀ hD).mp hk1
  linarith [hScale k]

end ArchimedeanHall

section MultiStepBiWeighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convex multi-step boundary `g(X) = ∑ r, lam r * b_{T_r, w}(X)`. -/
noncomputable def multiBRel {m : ℕ} (T : Fin m → ReflRel V) (lam : Fin m → ℝ)
    (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ r : Fin m, lam r * bRel (T r) w X

/-- Bi-weighted multi-step pair energy
`Ψ_{p, w}(F₁, F₂) = ∑ v, (p v * multiBRel T lam w (row F₁ v) + w v * bRel S₀ p (row F₂ v))`. -/
noncomputable def multiPairEnergy {m : ℕ} (S₀ : ReflRel V) (T : Fin m → ReflRel V)
    (lam : Fin m → ℝ) (p w : V → ℝ) (F₁ F₂ : ReflRel V) : ℝ :=
  ∑ v : V, (p v * multiBRel T lam w (row F₁ v) + w v * bRel S₀ p (row F₂ v))

/-- Unweighted-outer tie-breaker energy enforcing local saturation even where `p v = 0` or
`w v = 0`. -/
noncomputable def multiPairEnergyTieBreaker {m : ℕ} (S₀ : ReflRel V) (T : Fin m → ReflRel V)
    (lam : Fin m → ℝ) (p w : V → ℝ) (F₁ F₂ : ReflRel V) : ℝ :=
  ∑ v : V, (multiBRel T lam w (row F₁ v) + bRel S₀ p (row F₂ v))

/-- Bi-weighted multi-step residual energy for `(R₁, R_{2, 1}, ..., R_{2, m})` where
`R₁ = S₀ \ H₁` and `R_{2, r} = T_r \ H₂`. -/
noncomputable def multiResidualEnergy {m : ℕ} (S₀ : ReflRel V) (T : Fin m → ReflRel V)
    (lam : Fin m → ℝ) (p w : V → ℝ) (H₁ H₂ : ReflRel V) : ℝ :=
  ∑ v : V,
    (p v * multiBRel T lam w (row (leftResidual S₀ H₁) v) +
      w v * ∑ r : Fin m, lam r * bRel S₀ p (row (leftResidual (T r) H₂) v))

/-- Local saturation of `(H₁, H₂) ∈ Ext(A₁, A₂)` for the bi-weighted multi-step energy. -/
def IsMultiLocallySaturated {m : ℕ} (A₁ A₂ S₀ : ReflRel V) (T : Fin m → ReflRel V)
    (lam : Fin m → ℝ) (p w : V → ℝ) (H₁ H₂ : ReflRel V) : Prop :=
  IsExtPair A₁ A₂ H₁ H₂ ∧
  (∀ v : V, ∀ X : Finset V, row H₁ v ⊆ X → (∀ y ∈ X, y ≠ v → ¬ H₂.rel y v) →
    multiBRel T lam w (row H₁ v) ≤ multiBRel T lam w X) ∧
  (∀ v : V, ∀ Y : Finset V, row H₂ v ⊆ Y → (∀ y ∈ Y, y ≠ v → ¬ H₁.rel y v) →
    bRel S₀ p (row H₂ v) ≤ bRel S₀ p Y)

/-- Lexicographic minimizer of `(multiPairEnergy, multiPairEnergyTieBreaker)` over `Ext(A₁, A₂)`. -/
def IsMultiLexMinimizer {m : ℕ} (A₁ A₂ S₀ : ReflRel V) (T : Fin m → ReflRel V)
    (lam : Fin m → ℝ) (p w : V → ℝ) (H₁ H₂ : ReflRel V) : Prop :=
  IsExtPair A₁ A₂ H₁ H₂ ∧
  (∀ H₁' H₂' : ReflRel V, IsExtPair A₁ A₂ H₁' H₂' →
    multiPairEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁' H₂') ∧
  (∀ H₁' H₂' : ReflRel V, IsExtPair A₁ A₂ H₁' H₂' →
    multiPairEnergy S₀ T lam p w H₁' H₂' = multiPairEnergy S₀ T lam p w H₁ H₂ →
    multiPairEnergyTieBreaker S₀ T lam p w H₁ H₂ ≤
      multiPairEnergyTieBreaker S₀ T lam p w H₁' H₂')

private lemma multiBRel_submodular {m : ℕ} (T : Fin m → ReflRel V) {lam : Fin m → ℝ}
    {w : V → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r) (hw : ∀ v : V, 0 ≤ w v)
    (X Y : Finset V) :
    multiBRel T lam w (X ∩ Y) + multiBRel T lam w (X ∪ Y) ≤
      multiBRel T lam w X + multiBRel T lam w Y := by
  simp only [multiBRel, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hsub := bRel_submodular (T r) hw X Y
  have hmul := mul_le_mul_of_nonneg_left hsub (hlam r)
  linarith

private noncomputable def bdryPairs (T F : ReflRel V) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun q : V × V => q.2 ∈ setOut T (row F q.1) \ row F q.1

private lemma mem_bdryPairs {T F : ReflRel V} {q : V × V} :
    q ∈ bdryPairs T F ↔ q.2 ∈ setOut T (row F q.1) \ row F q.1 := by
  classical
  simp [bdryPairs]

private lemma sum_bdryPairs_bi (T F : ReflRel V) (μ ν : V → ℝ) :
    ∑ q ∈ bdryPairs T F, μ q.1 * ν q.2 = ∑ v : V, μ v * bRel T ν (row F v) := by
  classical
  have hL :
      ∑ q ∈ bdryPairs T F, μ q.1 * ν q.2 =
        ∑ q : V × V, if q.2 ∈ setOut T (row F q.1) \ row F q.1 then μ q.1 * ν q.2 else 0 := by
    rw [bdryPairs, Finset.sum_filter]
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, bRel, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp

private lemma biWeighted_single_maximal_base_case {A₁ A₂ S₀ T H₁ H₂ : ReflRel V}
    {p w : V → ℝ}
    (hp : ∀ v : V, 0 ≤ p v) (hw : ∀ v : V, 0 ≤ w v)
    (hS₀A₁ : RelSub S₀ A₁) (hS₀A₂ : RelSub S₀ A₂) (hTA₂ : RelSub T A₂)
    (hExt : IsExtPair A₁ A₂ H₁ H₂) (hMax : IsMaximalPair H₁ H₂) :
    ∑ v : V, (p v * bRel T w (row (leftResidual S₀ H₁) v) +
        w v * bRel S₀ p (row (leftResidual T H₂) v)) ≤
      ∑ v : V, (p v * bRel T w (row H₁ v) + w v * bRel S₀ p (row H₂ v)) := by
  classical
  let R₁ := leftResidual S₀ H₁
  let R₂ := leftResidual T H₂
  have hS₀H₁ : RelSub S₀ H₁ := relSub_trans hS₀A₁ hExt.1
  have hTH₂ : RelSub T H₂ := relSub_trans hTA₂ hExt.2.1
  let BR : Finset ((V × V) ⊕ (V × V)) := (bdryPairs T R₁).disjSum (bdryPairs S₀ R₂)
  let BH : Finset ((V × V) ⊕ (V × V)) := (bdryPairs T H₁).disjSum (bdryPairs S₀ H₂)
  let wt : (V × V) ⊕ (V × V) → ℝ :=
    Sum.elim (fun q : V × V => p q.1 * w q.2) (fun q : V × V => w q.1 * p q.2)
  let f : (V × V) ⊕ (V × V) → (V × V) ⊕ (V × V) := fun q =>
    match q with
    | Sum.inl (v, y) => if H₂.rel y v then Sum.inl (v, y) else Sum.inr (y, v)
    | Sum.inr (v, y) => if H₁.rel y v then Sum.inr (v, y) else Sum.inl (y, v)
  have hf_wt : ∀ q, wt (f q) = wt q := by
    rintro (⟨v, y⟩ | ⟨v, y⟩)
    · by_cases h : H₂.rel y v <;> simp [f, wt, h, mul_comm]
    · by_cases h : H₁.rel y v <;> simp [f, wt, h, mul_comm]
  have hf_mem : ∀ q ∈ BR, f q ∈ BH := by
    intro q hq
    rcases q with ⟨v, y⟩ | ⟨v, y⟩
    · have hvy : (v, y) ∈ bdryPairs T R₁ := Finset.inl_mem_disjSum.mp hq
      rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp hvy) with ⟨hy_out, hy_not⟩
      have hne : v ≠ y := fun hEq => hy_not (hEq ▸ self_mem_row R₁ v)
      by_cases hH2 : H₂.rel y v
      · simp only [f, hH2, ↓reduceIte, BH, Finset.inl_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        refine ⟨setOut_mono T (row_mono (leftResidual_sub S₀ H₁) v) hy_out, ?_⟩
        intro hyH1
        exact hne (hExt.2.2 v y (mem_row.mp hyH1) hH2)
      · simp only [f, hH2, ↓reduceIte, BH, Finset.inr_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        have hnotAll : ¬ ∀ u : V, S₀.rel u v → H₁.rel u y :=
          fun hall => hy_not (mem_row.mpr ((leftResidual_rel_iff hS₀H₁ v y).mpr hall))
        push Not at hnotAll
        rcases hnotAll with ⟨u, hS₀uv, hnotH1uy⟩
        have huy : u ≠ y := fun hEq => hnotH1uy (hEq ▸ H₁.refl u)
        have hH2yu : H₂.rel y u := (hMax u y huy).resolve_left hnotH1uy
        exact ⟨mem_setOut.mpr ⟨u, mem_row.mpr hH2yu, hS₀uv⟩, fun hvH2 => hH2 (mem_row.mp hvH2)⟩
    · have hvy : (v, y) ∈ bdryPairs S₀ R₂ := Finset.inr_mem_disjSum.mp hq
      rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp hvy) with ⟨hy_out, hy_not⟩
      have hne : v ≠ y := fun hEq => hy_not (hEq ▸ self_mem_row R₂ v)
      by_cases hH1 : H₁.rel y v
      · simp only [f, hH1, ↓reduceIte, BH, Finset.inr_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        refine ⟨setOut_mono S₀ (row_mono (leftResidual_sub T H₂) v) hy_out, ?_⟩
        intro hyH2
        exact hne (hExt.2.2 y v hH1 (mem_row.mp hyH2)).symm
      · simp only [f, hH1, ↓reduceIte, BH, Finset.inl_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        have hnotAll : ¬ ∀ u : V, T.rel u v → H₂.rel u y :=
          fun hall => hy_not (mem_row.mpr ((leftResidual_rel_iff hTH₂ v y).mpr hall))
        push Not at hnotAll
        rcases hnotAll with ⟨u, hTuv, hnotH2uy⟩
        have huy : u ≠ y := fun hEq => hnotH2uy (hEq ▸ H₂.refl u)
        have hH1yu : H₁.rel y u := (hMax y u huy.symm).resolve_right hnotH2uy
        exact ⟨mem_setOut.mpr ⟨u, mem_row.mpr hH1yu, hTuv⟩, fun hvH1 => hH1 (mem_row.mp hvH1)⟩
  have hno_cross : ∀ v y : V, (v, y) ∈ bdryPairs T R₁ → (y, v) ∈ bdryPairs S₀ R₂ → False := by
    intro v y h1 h2
    rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp h1) with ⟨hy_out, _⟩
    rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp h2) with ⟨hv_out, hv_not⟩
    rcases mem_setOut.mp hy_out with ⟨x, hxR1, hTxy⟩
    rcases mem_setOut.mp hv_out with ⟨z, hzR2, hS₀zv⟩
    have hH1zx : H₁.rel z x :=
      (leftResidual_rel_iff hS₀H₁ v x).mp (mem_row.mp hxR1) z hS₀zv
    have hH2xz : H₂.rel x z :=
      (leftResidual_rel_iff hTH₂ y z).mp (mem_row.mp hzR2) x hTxy
    have hzx : z = x := hExt.2.2 z x hH1zx hH2xz
    subst hzx
    have hH1vz : H₁.rel v z := leftResidual_sub S₀ H₁ v z (mem_row.mp hxR1)
    have hH2zv : H₂.rel z v := hExt.2.1 z v (hS₀A₂ z v hS₀zv)
    have hvz : v = z := hExt.2.2 v z hH1vz hH2zv
    exact hv_not (hvz ▸ hzR2)
  have hf_inj : Set.InjOn f (BR : Set ((V × V) ⊕ (V × V))) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rcases q₁ with ⟨v₁, y₁⟩ | ⟨v₁, y₁⟩ <;> rcases q₂ with ⟨v₂, y₂⟩ | ⟨v₂, y₂⟩
    · by_cases h₁ : H₂.rel y₁ v₁ <;> by_cases h₂ : H₂.rel y₂ v₂ <;>
        simp only [f, h₁, h₂, ↓reduceIte] at hEq
      · exact hEq
      · cases hEq
      · cases hEq
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨hy, hv⟩
        subst hy; subst hv; rfl
    · have h1 : (v₁, y₁) ∈ bdryPairs T R₁ := Finset.inl_mem_disjSum.mp hq₁
      have h2 : (v₂, y₂) ∈ bdryPairs S₀ R₂ := Finset.inr_mem_disjSum.mp hq₂
      by_cases ha : H₂.rel y₁ v₁ <;> by_cases hb : H₁.rel y₂ v₂ <;>
        simp only [f, ha, hb, ↓reduceIte] at hEq
      · cases hEq
      · rcases Prod.mk.inj (Sum.inl.inj hEq) with ⟨rfl, rfl⟩
        exact (hno_cross v₁ y₁ h1 h2).elim
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
        exact (hno_cross v₁ y₁ h1 h2).elim
      · cases hEq
    · have h1 : (v₁, y₁) ∈ bdryPairs S₀ R₂ := Finset.inr_mem_disjSum.mp hq₁
      have h2 : (v₂, y₂) ∈ bdryPairs T R₁ := Finset.inl_mem_disjSum.mp hq₂
      by_cases ha : H₁.rel y₁ v₁ <;> by_cases hb : H₂.rel y₂ v₂ <;>
        simp only [f, ha, hb, ↓reduceIte] at hEq
      · cases hEq
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨hA, hB⟩
        subst hA; subst hB
        exact (hno_cross y₁ v₁ h2 h1).elim
      · rcases Prod.mk.inj (Sum.inl.inj hEq) with ⟨hA, hB⟩
        subst hA; subst hB
        exact (hno_cross y₁ v₁ h2 h1).elim
      · cases hEq
    · by_cases h₁ : H₁.rel y₁ v₁ <;> by_cases h₂ : H₁.rel y₂ v₂ <;>
        simp only [f, h₁, h₂, ↓reduceIte] at hEq
      · exact hEq
      · cases hEq
      · cases hEq
      · rcases Prod.mk.inj (Sum.inl.inj hEq) with ⟨hy, hv⟩
        subst hy; subst hv; rfl
  have hBR :
      ∑ q ∈ BR, wt q =
        ∑ v : V, (p v * bRel T w (row R₁ v) + w v * bRel S₀ p (row R₂ v)) := by
    rw [Finset.sum_disjSum]
    dsimp only [wt, Sum.elim]
    rw [sum_bdryPairs_bi, sum_bdryPairs_bi, ← Finset.sum_add_distrib]
  have hBH :
      ∑ q ∈ BH, wt q =
        ∑ v : V, (p v * bRel T w (row H₁ v) + w v * bRel S₀ p (row H₂ v)) := by
    rw [Finset.sum_disjSum]
    dsimp only [wt, Sum.elim]
    rw [sum_bdryPairs_bi, sum_bdryPairs_bi, ← Finset.sum_add_distrib]
  rw [← hBR, ← hBH]
  calc
    ∑ q ∈ BR, wt q
      = ∑ q ∈ BR, wt (f q) := Finset.sum_congr rfl fun q _ => (hf_wt q).symm
    _ = ∑ q ∈ BR.image f, wt q := (Finset.sum_image hf_inj).symm
    _ ≤ ∑ q ∈ BH, wt q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
          exact hf_mem a ha
        · rintro (⟨a, b⟩ | ⟨a, b⟩) _ _
          · exact mul_nonneg (hp a) (hw b)
          · exact mul_nonneg (hw a) (hp b)

private lemma biWeighted_multiStep_maximal_base_case {m : ℕ}
    {A₁ A₂ S₀ H₁ H₂ : ReflRel V} {T : Fin m → ReflRel V} {lam : Fin m → ℝ}
    {p w : V → ℝ}
    (hp : ∀ v : V, 0 ≤ p v) (hw : ∀ v : V, 0 ≤ w v)
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hlam_sum : ∑ r : Fin m, lam r = 1)
    (hS₀A₁ : RelSub S₀ A₁) (hS₀A₂ : RelSub S₀ A₂) (hTA₂ : ∀ r : Fin m, RelSub (T r) A₂)
    (hExt : IsExtPair A₁ A₂ H₁ H₂) (hMax : IsMaximalPair H₁ H₂) :
    multiResidualEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁ H₂ := by
  have hEach : ∀ r : Fin m,
      lam r * ∑ v : V, (p v * bRel (T r) w (row (leftResidual S₀ H₁) v) +
          w v * bRel S₀ p (row (leftResidual (T r) H₂) v)) ≤
      lam r * ∑ v : V, (p v * bRel (T r) w (row H₁ v) + w v * bRel S₀ p (row H₂ v)) := fun r =>
    mul_le_mul_of_nonneg_left
      (biWeighted_single_maximal_base_case hp hw hS₀A₁ hS₀A₂ (hTA₂ r) hExt hMax) (hlam r)
  have hSum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hEach r
  have hLHS :
      ∑ r : Fin m, lam r * ∑ v : V, (p v * bRel (T r) w (row (leftResidual S₀ H₁) v) +
          w v * bRel S₀ p (row (leftResidual (T r) H₂) v)) =
        multiResidualEnergy S₀ T lam p w H₁ H₂ := by
    simp only [multiResidualEnergy, multiBRel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
  have hRHS :
      ∑ r : Fin m, lam r * ∑ v : V, (p v * bRel (T r) w (row H₁ v) +
          w v * bRel S₀ p (row H₂ v)) =
        multiPairEnergy S₀ T lam p w H₁ H₂ := by
    simp only [multiPairEnergy, multiBRel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by ring
    · calc
        ∑ r : Fin m, lam r * (w v * bRel S₀ p (row H₂ v))
          = (∑ r : Fin m, lam r) * (w v * bRel S₀ p (row H₂ v)) := (Finset.sum_mul _ _ _).symm
        _ = w v * bRel S₀ p (row H₂ v) := by rw [hlam_sum, one_mul]
  linarith

private noncomputable def missingPairSet (H₁ H₂ : ReflRel V) : Finset (V × V) :=
  open Classical in
  Finset.univ.filter fun q : V × V => q.1 ≠ q.2 ∧ ¬ H₁.rel q.1 q.2 ∧ ¬ H₂.rel q.2 q.1

private lemma mem_missingPairSet {H₁ H₂ : ReflRel V} {q : V × V} :
    q ∈ missingPairSet H₁ H₂ ↔ q.1 ≠ q.2 ∧ ¬ H₁.rel q.1 q.2 ∧ ¬ H₂.rel q.2 q.1 := by
  classical
  simp [missingPairSet]

private lemma multiBRel_residual_le_of_between {m : ℕ}
    {A₁ A₂ S₀ H₁ H₁' H₂ : ReflRel V} {T : Fin m → ReflRel V} {lam : Fin m → ℝ}
    {p w : V → ℝ}
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hw : ∀ v : V, 0 ≤ w v) (hS₀ : RelSub S₀ A₁)
    (hSat : IsMultiLocallySaturated A₁ A₂ S₀ T lam p w H₁ H₂)
    (hHH' : RelSub H₁ H₁') (hCompat' : Compatible H₁' H₂)
    (x : V) {T₀ : Finset V}
    (hlo : row (leftResidual S₀ H₁) x ⊆ T₀)
    (hhi : T₀ ⊆ row (leftResidual S₀ H₁') x) :
    multiBRel T lam w (row (leftResidual S₀ H₁) x) ≤ multiBRel T lam w T₀ := by
  classical
  let R₁ := leftResidual S₀ H₁
  let R₁' := leftResidual S₀ H₁'
  have hS₀H₁ : RelSub S₀ H₁ := relSub_trans hS₀ hSat.1.1
  have hS₀H₁' : RelSub S₀ H₁' := relSub_trans hS₀H₁ hHH'
  let I : Finset (Finset V) :=
    Finset.univ.powerset.filter fun S => row R₁ x ⊆ S ∧ S ⊆ row R₁' x
  have hT₀I : T₀ ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hlo, hhi⟩
  obtain ⟨Smin, hSmin_I, hSmin_le⟩ := I.exists_min_image (multiBRel T lam w) ⟨T₀, hT₀I⟩
  let mVal : ℝ := multiBRel T lam w Smin
  let Imin : Finset (Finset V) := I.filter fun S => multiBRel T lam w S = mVal
  have hSmin_Imin : Smin ∈ Imin := Finset.mem_filter.mpr ⟨hSmin_I, rfl⟩
  obtain ⟨S, hS_Imin, hS_card⟩ := Imin.exists_min_image Finset.card ⟨Smin, hSmin_Imin⟩
  have hS_I : S ∈ I := (Finset.mem_filter.mp hS_Imin).1
  have hS_val : multiBRel T lam w S = mVal := (Finset.mem_filter.mp hS_Imin).2
  have hS_lo : row R₁ x ⊆ S := (Finset.mem_filter.mp hS_I).2.1
  have hS_hi : S ⊆ row R₁' x := (Finset.mem_filter.mp hS_I).2.2
  have hS_sub_R₁ : S ⊆ row R₁ x := by
    intro t htS
    rw [mem_row, leftResidual_rel_iff hS₀H₁]
    intro y hS₀yx
    have hS_sub_H₁'y : S ⊆ row H₁' y := fun b hb =>
      mem_row.mpr ((leftResidual_rel_iff hS₀H₁' x b).mp (mem_row.mp (hS_hi hb)) y hS₀yx)
    have hR₁_sub_H₁y : row R₁ x ⊆ row H₁ y := fun b hb =>
      mem_row.mpr ((leftResidual_rel_iff hS₀H₁ x b).mp (mem_row.mp hb) y hS₀yx)
    have hcompat_y : ∀ b ∈ S ∪ row H₁ y, b ≠ y → ¬ H₂.rel b y := by
      intro b hb hby hH2by
      rcases Finset.mem_union.mp hb with hbS | hbHy
      · exact hby (hCompat' y b (mem_row.mp (hS_sub_H₁'y hbS)) hH2by).symm
      · exact hby (hSat.1.2.2 y b (mem_row.mp hbHy) hH2by).symm
    have hsat_y : multiBRel T lam w (row H₁ y) ≤ multiBRel T lam w (S ∪ row H₁ y) :=
      hSat.2.1 y (S ∪ row H₁ y) Finset.subset_union_right hcompat_y
    have hsubm := multiBRel_submodular T hlam hw S (row H₁ y)
    have hinter_le : multiBRel T lam w (S ∩ row H₁ y) ≤ mVal := by linarith
    have hinter_I : S ∩ row H₁ y ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.subset_inter hS_lo hR₁_sub_H₁y,
        Finset.Subset.trans Finset.inter_subset_left hS_hi⟩
    have hinter_ge : mVal ≤ multiBRel T lam w (S ∩ row H₁ y) := hSmin_le _ hinter_I
    have hinter_Imin : S ∩ row H₁ y ∈ Imin :=
      Finset.mem_filter.mpr ⟨hinter_I, le_antisymm hinter_le hinter_ge⟩
    have hEq : S ∩ row H₁ y = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hS_card _ hinter_Imin)
    have ht_inter : t ∈ S ∩ row H₁ y := hEq.symm ▸ htS
    exact mem_row.mp (Finset.mem_inter.mp ht_inter).2
  have hEq_R₁ : S = row R₁ x := Finset.Subset.antisymm hS_sub_R₁ hS_lo
  calc
    multiBRel T lam w (row R₁ x) = multiBRel T lam w S := by rw [hEq_R₁]
    _ = mVal := hS_val
    _ ≤ multiBRel T lam w T₀ := hSmin_le T₀ hT₀I

/-- **Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT:**
For any finite `V`, compatible reflexive `(A₁, A₂)`, `S₀ ⊆ A₁ ∩ A₂`, arbitrary (not necessarily
nested) `T : Fin m → ReflRel V` with `T r ⊆ A₂`, simplex weights `lam ∈ Δₘ`, independent
nonnegative vertex weights `p, w : V → ℝ`, and EVERY locally saturated `(H₁, H₂) ∈ Ext(A₁, A₂)`:
`multiResidualEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁ H₂`. -/
theorem biWeighted_multiStep_bcct_of_locallySaturated {m : ℕ}
    {A₁ A₂ S₀ H₁ H₂ : ReflRel V} {T : Fin m → ReflRel V} {lam : Fin m → ℝ}
    {p w : V → ℝ}
    (hp : ∀ v : V, 0 ≤ p v) (hw : ∀ v : V, 0 ≤ w v)
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hlam_sum : ∑ r : Fin m, lam r = 1)
    (hS₀A₁ : RelSub S₀ A₁) (hS₀A₂ : RelSub S₀ A₂) (hTA₂ : ∀ r : Fin m, RelSub (T r) A₂)
    (hSat : IsMultiLocallySaturated A₁ A₂ S₀ T lam p w H₁ H₂) :
    multiResidualEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁ H₂ := by
  classical
  suffices hInd : ∀ k : ℕ, ∀ G₁ G₂ : ReflRel V,
      (missingPairSet G₁ G₂).card = k →
      IsMultiLocallySaturated A₁ A₂ S₀ T lam p w G₁ G₂ →
      multiResidualEnergy S₀ T lam p w G₁ G₂ ≤ multiPairEnergy S₀ T lam p w G₁ G₂ from
    hInd (missingPairSet H₁ H₂).card H₁ H₂ rfl hSat
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G₁ G₂ hk hG
    by_cases hk0 : k = 0
    · have hMax : IsMaximalPair G₁ G₂ := by
        intro u v huv
        by_contra hnone
        push Not at hnone
        have hpos : 0 < (missingPairSet G₁ G₂).card :=
          Finset.card_pos.mpr ⟨(u, v), mem_missingPairSet.mpr ⟨huv, hnone.1, hnone.2⟩⟩
        omega
      exact biWeighted_multiStep_maximal_base_case hp hw hlam hlam_sum hS₀A₁ hS₀A₂ hTA₂ hG.1 hMax
    · have hne_miss : (missingPairSet G₁ G₂).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨⟨u₀, z⟩, hu₀z⟩ := hne_miss
      have hu₀z' := mem_missingPairSet.mp hu₀z
      let U : Finset V :=
        Finset.univ.filter fun u => u ≠ z ∧ ¬ G₁.rel u z ∧ ¬ G₂.rel z u
      have hu₀U : u₀ ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀z'.1, hu₀z'.2.1, hu₀z'.2.2⟩
      let fam : V → Finset (Finset V) := fun u =>
        Finset.univ.powerset.filter fun X =>
          row G₁ u ⊆ X ∧ z ∈ X ∧ ∀ y ∈ X, y ≠ u → ¬ G₂.rel y u
      have hfam_ne : ∀ u ∈ U, (fam u).Nonempty := by
        intro u huU
        have huU' := (Finset.mem_filter.mp huU).2
        refine ⟨row G₁ u ∪ {z}, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.subset_union_left, Finset.mem_union_right _ (Finset.mem_singleton_self z), ?_⟩⟩
        intro y hy hyu hG2yu
        rcases Finset.mem_union.mp hy with hyG1 | hyz
        · exact hyu (hG.1.2.2 u y (mem_row.mp hyG1) hG2yu).symm
        · rw [Finset.mem_singleton.mp hyz] at hG2yu
          exact huU'.2.2 hG2yu
      have hChoose : ∀ u : V, ∃ X : Finset V,
          (u ∈ U → X ∈ fam u ∧ ∀ Y ∈ fam u, multiBRel T lam w X ≤ multiBRel T lam w Y) := by
        intro u
        by_cases hu : u ∈ U
        · obtain ⟨X, hXmem, hXmin⟩ := (fam u).exists_min_image (multiBRel T lam w) (hfam_ne u hu)
          exact ⟨X, fun _ => ⟨hXmem, hXmin⟩⟩
        · exact ⟨row G₁ u, fun h => (hu h).elim⟩
      choose Xfam hXfam using hChoose
      let G₁' : ReflRel V :=
        { rel := fun u y => if u ∈ U then y ∈ Xfam u else G₁.rel u y
          refl := fun u => by
            by_cases hu : u ∈ U
            · simp only [hu, ↓reduceIte]
              exact (Finset.mem_filter.mp (hXfam u hu).1).2.1 (self_mem_row G₁ u)
            · simp only [hu, ↓reduceIte]
              exact G₁.refl u }
      have hrow_G₁'_U : ∀ u ∈ U, row G₁' u = Xfam u := by
        intro u hu; ext y; simp [mem_row, G₁', hu]
      have hrow_G₁'_notU : ∀ v : V, v ∉ U → row G₁' v = row G₁ v := by
        intro v hv; ext y; simp [mem_row, G₁', hv]
      have hGG' : RelSub G₁ G₁' := by
        intro u y huy
        by_cases hu : u ∈ U
        · simp only [G₁', hu, ↓reduceIte]
          exact (Finset.mem_filter.mp (hXfam u hu).1).2.1 (mem_row.mpr huy)
        · simp only [G₁', hu, ↓reduceIte]; exact huy
      have hCompat' : Compatible G₁' G₂ := by
        intro u y h1 h2
        by_cases hu : u ∈ U
        · simp only [G₁', hu, ↓reduceIte] at h1
          by_contra huy
          exact (Finset.mem_filter.mp (hXfam u hu).1).2.2.2 y h1 (Ne.symm huy) h2
        · simp only [G₁', hu, ↓reduceIte] at h1
          exact hG.1.2.2 u y h1 h2
      have hExt' : IsExtPair A₁ A₂ G₁' G₂ :=
        ⟨relSub_trans hG.1.1 hGG', hG.1.2.1, hCompat'⟩
      have hSat' : IsMultiLocallySaturated A₁ A₂ S₀ T lam p w G₁' G₂ := by
        refine ⟨hExt', ?_, ?_⟩
        · intro u X hsub hcompat
          by_cases hu : u ∈ U
          · rw [hrow_G₁'_U u hu] at hsub ⊢
            have hXmem : X ∈ fam u := by
              have hprops := (Finset.mem_filter.mp (hXfam u hu).1).2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                  Finset.Subset.trans hprops.1 hsub, hsub hprops.2.1, hcompat⟩
            exact (hXfam u hu).2 X hXmem
          · rw [hrow_G₁'_notU u hu] at hsub ⊢
            exact hG.2.1 u X hsub hcompat
        · intro v Y hsub hcompat
          exact hG.2.2 v Y hsub fun y hy hyv hG1yv => hcompat y hy hyv (hGG' y v hG1yv)
      have hmiss_lt : (missingPairSet G₁' G₂).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro q hq
          have hq' := mem_missingPairSet.mp hq
          exact mem_missingPairSet.mpr ⟨hq'.1, fun h => hq'.2.1 (hGG' _ _ h), hq'.2.2⟩
        · intro hEq
          have hmem : (u₀, z) ∈ missingPairSet G₁' G₂ := hEq.symm ▸ hu₀z
          have hnot : ¬ G₁'.rel u₀ z := (mem_missingPairSet.mp hmem).2.1
          have hhas : G₁'.rel u₀ z := by
            simp only [G₁', hu₀U, ↓reduceIte]
            exact (Finset.mem_filter.mp (hXfam u₀ hu₀U).1).2.2.1
          exact hnot hhas
      let R₁ := leftResidual S₀ G₁
      let R₁' := leftResidual S₀ G₁'
      have hIH : multiResidualEnergy S₀ T lam p w G₁' G₂ ≤
          multiPairEnergy S₀ T lam p w G₁' G₂ :=
        ih (missingPairSet G₁' G₂).card hmiss_lt G₁' G₂ rfl hSat'
      let Hz : Finset V := row G₂ z
      let E : V → V → Prop := fun u x => x ∈ setOut S₀ {u} \ setOut S₀ Hz
      have hHall : ∀ S : Finset V, S ⊆ U →
          ∑ u ∈ S, p u ≤ ∑ x ∈ hallNbr Finset.univ E S, p x := by
        intro S hSU
        have hNS : hallNbr Finset.univ E S = setOut S₀ S \ setOut S₀ Hz := by
          ext x
          simp only [mem_hallNbr, Finset.mem_univ, true_and, Finset.mem_sdiff, E,
            mem_setOut, Finset.mem_singleton]
          constructor
          · rintro ⟨u, huS, ⟨a, rfl, hax⟩, hnotHz⟩
            exact ⟨⟨a, huS, hax⟩, hnotHz⟩
          · rintro ⟨⟨u, huS, hux⟩, hnotHz⟩
            exact ⟨u, huS, ⟨u, rfl, hux⟩, hnotHz⟩
        rw [hNS]
        have hdisj : Disjoint S Hz := by
          rw [Finset.disjoint_left]
          intro u huS huHz
          exact (Finset.mem_filter.mp (hSU huS)).2.2.2 (mem_row.mp huHz)
        have hcompat_z : ∀ y ∈ Hz ∪ S, y ≠ z → ¬ G₁.rel y z := by
          intro y hy hyz hG1yz
          rcases Finset.mem_union.mp hy with hyHz | hyS
          · exact hyz (hG.1.2.2 y z hG1yz (mem_row.mp hyHz))
          · exact (Finset.mem_filter.mp (hSU hyS)).2.2.1 hG1yz
        have hsat_z : bRel S₀ p Hz ≤ bRel S₀ p (Hz ∪ S) :=
          hG.2.2 z (Hz ∪ S) Finset.subset_union_left hcompat_z
        rw [bRel_eq_weightSum_sub, bRel_eq_weightSum_sub] at hsat_z
        have hW_union : weightSum p (Hz ∪ S) = weightSum p Hz + weightSum p S :=
          Finset.sum_union hdisj.symm
        have hOut_part :
            setOut S₀ (Hz ∪ S) = setOut S₀ Hz ∪ (setOut S₀ S \ setOut S₀ Hz) := by
          rw [setOut_union, Finset.union_sdiff_self_eq_union]
        have hW_out :
            weightSum p (setOut S₀ (Hz ∪ S)) =
              weightSum p (setOut S₀ Hz) + weightSum p (setOut S₀ S \ setOut S₀ Hz) := by
          rw [hOut_part]
          exact Finset.sum_union disjoint_sdiff_self_right
        change weightSum p S ≤ weightSum p (setOut S₀ S \ setOut S₀ Hz)
        linarith
      let α : V → ℝ := fun u => multiBRel T lam w (row G₁' u) - multiBRel T lam w (row G₁ u)
      let β : V → ℝ := fun x => multiBRel T lam w (row R₁' x) - multiBRel T lam w (row R₁ x)
      have hα_nn : ∀ u ∈ U, 0 ≤ α u := by
        intro u _
        have hle : multiBRel T lam w (row G₁ u) ≤ multiBRel T lam w (row G₁' u) :=
          hG.2.1 u (row G₁' u) (row_mono hGG' u) fun y hy hyu hG2yu =>
            hyu (hCompat' u y (mem_row.mp hy) hG2yu).symm
        dsimp only [α]; linarith
      have hβ_nn : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ β x := by
        intro x _
        have hle := multiBRel_residual_le_of_between hlam hw hS₀A₁ hG hGG' hCompat' x
          (row_mono (leftResidual_mono hGG') x) (Finset.Subset.refl _)
        dsimp only [β]; linarith
      have hS₀G₁ : RelSub S₀ G₁ := relSub_trans hS₀A₁ hG.1.1
      have hS₀G₁' : RelSub S₀ G₁' := relSub_trans hS₀G₁ hGG'
      have hPair : ∀ u ∈ U, ∀ x ∈ (Finset.univ : Finset V), E u x → α u ≤ β x := by
        intro u huU x _ hEux
        rcases Finset.mem_sdiff.mp hEux with ⟨hx_Su, hx_not_SHz⟩
        have hS₀ux : S₀.rel u x := by
          rcases mem_setOut.mp hx_Su with ⟨a, ha, hax⟩
          rwa [Finset.mem_singleton.mp ha] at hax
        have hz_R₁' : z ∈ row R₁' x := by
          rw [mem_row, leftResidual_rel_iff hS₀G₁']
          intro y hS₀yx
          have hnot_G2zy : ¬ G₂.rel z y := fun hG2zy =>
            hx_not_SHz (mem_setOut.mpr ⟨y, mem_row.mpr hG2zy, hS₀yx⟩)
          have hyz : y ≠ z := fun hEq => hnot_G2zy (hEq ▸ G₂.refl z)
          by_cases hG1yz : G₁.rel y z
          · exact hGG' y z hG1yz
          · have hyU : y ∈ U :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz, hG1yz, hnot_G2zy⟩
            simp only [G₁', hyU, ↓reduceIte]
            exact (Finset.mem_filter.mp (hXfam y hyU).1).2.2.1
        have hR₁_sub_G₁u : row R₁ x ⊆ row G₁ u := fun b hb =>
          mem_row.mpr ((leftResidual_rel_iff hS₀G₁ x b).mp (mem_row.mp hb) u hS₀ux)
        have hR₁'_sub_G₁'u : row R₁' x ⊆ row G₁' u := fun b hb =>
          mem_row.mpr ((leftResidual_rel_iff hS₀G₁' x b).mp (mem_row.mp hb) u hS₀ux)
        have hY_fam : row G₁ u ∪ row R₁' x ∈ fam u := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              Finset.subset_union_left, Finset.mem_union_right _ hz_R₁', ?_⟩
          intro y hy hyu hG2yu
          have hyG₁' : y ∈ row G₁' u := by
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · exact row_mono hGG' u hy1
            · exact hR₁'_sub_G₁'u hy2
          exact hyu (hCompat' u y (mem_row.mp hyG₁') hG2yu).symm
        have hmin_u : multiBRel T lam w (row G₁' u) ≤ multiBRel T lam w (row G₁ u ∪ row R₁' x) := by
          rw [hrow_G₁'_U u huU]
          exact (hXfam u huU).2 _ hY_fam
        have hsubm := multiBRel_submodular T hlam hw (row G₁ u) (row R₁' x)
        have hbetw := multiBRel_residual_le_of_between hlam hw hS₀A₁ hG hGG' hCompat' x
          (Finset.subset_inter hR₁_sub_G₁u (row_mono (leftResidual_mono hGG') x))
          Finset.inter_subset_right
        dsimp only [α, β]
        linarith
      have hTransport : ∑ u ∈ U, p u * α u ≤ ∑ x : V, p x * β x :=
        real_weighted_hall_sum_le U Finset.univ E hp hα_nn hβ_nn hHall hPair
      have hDiffG :
          multiPairEnergy S₀ T lam p w G₁' G₂ - multiPairEnergy S₀ T lam p w G₁ G₂ =
            ∑ u ∈ U, p u * α u := by
        simp only [multiPairEnergy, ← Finset.sum_sub_distrib]
        have hterm : ∀ v : V,
            (p v * multiBRel T lam w (row G₁' v) + w v * bRel S₀ p (row G₂ v)) -
              (p v * multiBRel T lam w (row G₁ v) + w v * bRel S₀ p (row G₂ v)) =
            if v ∈ U then p v * α v else 0 := by
          intro v
          by_cases hv : v ∈ U
          · simp only [hv, ↓reduceIte, α]; ring
          · simp only [hv, ↓reduceIte, hrow_G₁'_notU v hv]; ring
        rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hDiffR :
          multiResidualEnergy S₀ T lam p w G₁' G₂ - multiResidualEnergy S₀ T lam p w G₁ G₂ =
            ∑ x : V, p x * β x := by
        simp only [multiResidualEnergy, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [β, R₁, R₁']; ring
      linarith

private def setRow (H : ReflRel V) (v : V) (X : Finset V) (hvX : v ∈ X) : ReflRel V where
  rel u y := if u = v then y ∈ X else H.rel u y
  refl u := by
    by_cases huv : u = v
    · subst huv; simp [hvX]
    · simp [huv, H.refl u]

private lemma row_setRow_self (H : ReflRel V) (v : V) (X : Finset V) (hvX : v ∈ X) :
    row (setRow H v X hvX) v = X := by
  ext y; simp [mem_row, setRow]

private lemma row_setRow_ne (H : ReflRel V) {v u : V} (X : Finset V) (hvX : v ∈ X) (huv : u ≠ v) :
    row (setRow H v X hvX) u = row H u := by
  ext y; simp [mem_row, setRow, huv]

private lemma isMultiLocallySaturated_of_isMultiLexMinimizer {m : ℕ}
    {A₁ A₂ S₀ H₁ H₂ : ReflRel V} {T : Fin m → ReflRel V} {lam : Fin m → ℝ}
    {p w : V → ℝ}
    (hp : ∀ v : V, 0 ≤ p v) (hw : ∀ v : V, 0 ≤ w v)
    (hLex : IsMultiLexMinimizer A₁ A₂ S₀ T lam p w H₁ H₂) :
    IsMultiLocallySaturated A₁ A₂ S₀ T lam p w H₁ H₂ := by
  refine ⟨hLex.1, ?_, ?_⟩
  · intro v X hsub hcompat
    let H₁' := setRow H₁ v X (hsub (self_mem_row H₁ v))
    have hH₁H₁' : RelSub H₁ H₁' := by
      intro u y huy
      by_cases huv : u = v
      · subst huv; simp only [H₁', setRow, ↓reduceIte]; exact hsub (mem_row.mpr huy)
      · simp only [H₁', setRow, huv, ↓reduceIte]; exact huy
    have hExt' : IsExtPair A₁ A₂ H₁' H₂ := by
      refine ⟨relSub_trans hLex.1.1 hH₁H₁', hLex.1.2.1, fun u y h1 h2 => ?_⟩
      by_cases huv : u = v
      · subst huv
        simp only [H₁', setRow, ↓reduceIte] at h1
        by_contra hvy
        exact hcompat y h1 (Ne.symm hvy) h2
      · simp only [H₁', setRow, huv, ↓reduceIte] at h1
        exact hLex.1.2.2 u y h1 h2
    have hDiffPhi :
        multiPairEnergy S₀ T lam p w H₁' H₂ - multiPairEnergy S₀ T lam p w H₁ H₂ =
          p v * (multiBRel T lam w X - multiBRel T lam w (row H₁ v)) := by
      simp only [multiPairEnergy, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((p u * multiBRel T lam w (row H₁' u) + w u * bRel S₀ p (row H₂ u)) -
              (p u * multiBRel T lam w (row H₁ u) + w u * bRel S₀ p (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₁ X _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hDiffTie :
        multiPairEnergyTieBreaker S₀ T lam p w H₁' H₂ -
          multiPairEnergyTieBreaker S₀ T lam p w H₁ H₂ =
          multiBRel T lam w X - multiBRel T lam w (row H₁ v) := by
      simp only [multiPairEnergyTieBreaker, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((multiBRel T lam w (row H₁' u) + bRel S₀ p (row H₂ u)) -
              (multiBRel T lam w (row H₁ u) + bRel S₀ p (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₁ X _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hPhi_le := hLex.2.1 H₁' H₂ hExt'
    rcases (hp v).eq_or_lt with hp0 | hppos
    · have hPhi_eq : multiPairEnergy S₀ T lam p w H₁' H₂ = multiPairEnergy S₀ T lam p w H₁ H₂ := by
        rw [← hp0] at hDiffPhi; linarith
      have hTie_le := hLex.2.2 H₁' H₂ hExt' hPhi_eq
      linarith
    · nlinarith
  · intro v Y hsub hcompat
    let H₂' := setRow H₂ v Y (hsub (self_mem_row H₂ v))
    have hH₂H₂' : RelSub H₂ H₂' := by
      intro u y huy
      by_cases huv : u = v
      · subst huv; simp only [H₂', setRow, ↓reduceIte]; exact hsub (mem_row.mpr huy)
      · simp only [H₂', setRow, huv, ↓reduceIte]; exact huy
    have hExt' : IsExtPair A₁ A₂ H₁ H₂' := by
      refine ⟨hLex.1.1, relSub_trans hLex.1.2.1 hH₂H₂', fun u y h1 h2 => ?_⟩
      by_cases hyv : y = v
      · subst hyv
        simp only [H₂', setRow, ↓reduceIte] at h2
        by_contra huy
        exact hcompat u h2 huy h1
      · simp only [H₂', setRow, hyv, ↓reduceIte] at h2
        exact hLex.1.2.2 u y h1 h2
    have hDiffPhi :
        multiPairEnergy S₀ T lam p w H₁ H₂' - multiPairEnergy S₀ T lam p w H₁ H₂ =
          w v * (bRel S₀ p Y - bRel S₀ p (row H₂ v)) := by
      simp only [multiPairEnergy, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((p u * multiBRel T lam w (row H₁ u) + w u * bRel S₀ p (row H₂' u)) -
              (p u * multiBRel T lam w (row H₁ u) + w u * bRel S₀ p (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₂ Y _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hDiffTie :
        multiPairEnergyTieBreaker S₀ T lam p w H₁ H₂' -
          multiPairEnergyTieBreaker S₀ T lam p w H₁ H₂ =
          bRel S₀ p Y - bRel S₀ p (row H₂ v) := by
      simp only [multiPairEnergyTieBreaker, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((multiBRel T lam w (row H₁ u) + bRel S₀ p (row H₂' u)) -
              (multiBRel T lam w (row H₁ u) + bRel S₀ p (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₂ Y _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hPhi_le := hLex.2.1 H₁ H₂' hExt'
    rcases (hw v).eq_or_lt with hw0 | hwpos
    · have hPhi_eq : multiPairEnergy S₀ T lam p w H₁ H₂' = multiPairEnergy S₀ T lam p w H₁ H₂ := by
        rw [← hw0] at hDiffPhi; linarith
      have hTie_le := hLex.2.2 H₁ H₂' hExt' hPhi_eq
      linarith
    · nlinarith

private def relOfFinset (E : Finset (V × V)) : ReflRel V where
  rel u v := u = v ∨ (u, v) ∈ E
  refl _ := Or.inl rfl

private noncomputable def finsetOfRel (H : ReflRel V) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun q : V × V => H.rel q.1 q.2

omit [DecidableEq V] in
private lemma relOfFinset_finsetOfRel (H : ReflRel V) : relOfFinset (finsetOfRel H) = H := by
  classical
  ext u v
  simp only [relOfFinset, finsetOfRel, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.elim (fun hEq => hEq ▸ H.refl u) id, Or.inr⟩

/-- **Existence of a Lexicographic Minimizer Satisfying Bi-Weighted Multi-Step BCCT:**
For any compatible `(A₁, A₂)`, `S₀ ⊆ A₁ ∩ A₂`, `T_r ⊆ A₂`, `lam ∈ Δₘ`, and `p, w ≥ 0`, there
exists `(H₁, H₂) ∈ Ext(A₁, A₂)` that is a lexicographic minimizer, locally saturated everywhere,
and satisfies `multiResidualEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁ H₂`. -/
theorem exists_lex_minimizer_biWeighted_bcct {m : ℕ}
    {A₁ A₂ S₀ : ReflRel V} {T : Fin m → ReflRel V} {lam : Fin m → ℝ}
    {p w : V → ℝ}
    (hCompat : Compatible A₁ A₂)
    (hp : ∀ v : V, 0 ≤ p v) (hw : ∀ v : V, 0 ≤ w v)
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hlam_sum : ∑ r : Fin m, lam r = 1)
    (hS₀A₁ : RelSub S₀ A₁) (hS₀A₂ : RelSub S₀ A₂) (hTA₂ : ∀ r : Fin m, RelSub (T r) A₂) :
    ∃ H₁ H₂ : ReflRel V,
      IsMultiLexMinimizer A₁ A₂ S₀ T lam p w H₁ H₂ ∧
      IsMultiLocallySaturated A₁ A₂ S₀ T lam p w H₁ H₂ ∧
      multiResidualEnergy S₀ T lam p w H₁ H₂ ≤ multiPairEnergy S₀ T lam p w H₁ H₂ := by
  classical
  let allRels : Finset (Finset (V × V)) := (Finset.univ : Finset (V × V)).powerset
  let extCodes : Finset (Finset (V × V) × Finset (V × V)) :=
    (allRels ×ˢ allRels).filter fun c =>
      IsExtPair A₁ A₂ (relOfFinset c.1) (relOfFinset c.2)
  have hcode_mem : ∀ H₁ H₂ : ReflRel V, IsExtPair A₁ A₂ H₁ H₂ →
      (finsetOfRel H₁, finsetOfRel H₂) ∈ extCodes := by
    intro H₁ H₂ hExt
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
    rwa [relOfFinset_finsetOfRel, relOfFinset_finsetOfRel]
  have hext_ne : extCodes.Nonempty :=
    ⟨(finsetOfRel A₁, finsetOfRel A₂),
      hcode_mem A₁ A₂ ⟨relSub_refl A₁, relSub_refl A₂, hCompat⟩⟩
  let phiCode : Finset (V × V) × Finset (V × V) → ℝ :=
    fun c => multiPairEnergy S₀ T lam p w (relOfFinset c.1) (relOfFinset c.2)
  let tieCode : Finset (V × V) × Finset (V × V) → ℝ :=
    fun c => multiPairEnergyTieBreaker S₀ T lam p w (relOfFinset c.1) (relOfFinset c.2)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := extCodes.exists_min_image phiCode hext_ne
  let minCodes := extCodes.filter fun c => phiCode c = phiCode c₀
  have hmin_ne : minCodes.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_mem, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_min⟩ := minCodes.exists_min_image tieCode hmin_ne
  have hc_ext : IsExtPair A₁ A₂ (relOfFinset c.1) (relOfFinset c.2) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hc_mem).1).2
  have hc_phi : phiCode c = phiCode c₀ := (Finset.mem_filter.mp hc_mem).2
  have hLex : IsMultiLexMinimizer A₁ A₂ S₀ T lam p w (relOfFinset c.1) (relOfFinset c.2) := by
    refine ⟨hc_ext, ?_, ?_⟩
    · intro H₁' H₂' hExt'
      have hle := hc₀_min (finsetOfRel H₁', finsetOfRel H₂') (hcode_mem H₁' H₂' hExt')
      simp only [phiCode, relOfFinset_finsetOfRel] at hle
      change phiCode c ≤ _
      linarith
    · intro H₁' H₂' hExt' hEq
      have hmem' : (finsetOfRel H₁', finsetOfRel H₂') ∈ minCodes := by
        refine Finset.mem_filter.mpr ⟨hcode_mem H₁' H₂' hExt', ?_⟩
        simp only [phiCode, relOfFinset_finsetOfRel]
        exact hEq.trans hc_phi
      have hle := hc_min _ hmem'
      simpa only [tieCode, relOfFinset_finsetOfRel] using hle
  have hSat := isMultiLocallySaturated_of_isMultiLexMinimizer hp hw hLex
  have hBCCT := biWeighted_multiStep_bcct_of_locallySaturated hp hw hlam hlam_sum hS₀A₁ hS₀A₂
    hTA₂ hSat
  exact ⟨relOfFinset c.1, relOfFinset c.2, hLex, hSat, hBCCT⟩

end MultiStepBiWeighted

section CrossResidualAndSaturatedObstruction

variable {V : Type*}

/-- `B` is `A`-left-factored (`B° ⊆ A° · B`): every non-diagonal `B`-edge begins with a
non-diagonal `A`-step into `B`. -/
def IsLeftFactored (A B : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → B.rel u v → ∃ z : V, z ≠ u ∧ A.rel u z ∧ B.rel z v

/-- **`A`-Left-Factored Cross-Residual Compatibility:**
Whenever `A ⊆ B`, `B° ⊆ A° · B`, and `(H₁, H₂) ∈ Ext(A, B)` with `R₁ = A \ H₁` and
`R₂ = B \ H₂`, we unconditionally have `(R₁ · B) ∩ (R₂ · A)ᵀ = Δ`. -/
theorem leftFactored_crossResidual_compat {A B H₁ H₂ : ReflRel V}
    (hAB : RelSub A B) (hLF : IsLeftFactored A B) (hExt : IsExtPair A B H₁ H₂) :
    Compatible (relComp (leftResidual A H₁) B) (relComp (leftResidual B H₂) A) := by
  intro u v ⟨x, hux, hxv⟩ ⟨y, hvy, hyu⟩
  have hH1yx : H₁.rel y x := (leftResidual_rel_iff hExt.1 u x).mp hux y hyu
  have hH2xy : H₂.rel x y := (leftResidual_rel_iff hExt.2.1 v y).mp hvy x hxv
  have hxy : x = y := (hExt.2.2 y x hH1yx hH2xy).symm
  subst hxy
  have hH1ux : H₁.rel u x := leftResidual_sub A H₁ u x hux
  have hH2xu : H₂.rel x u := hExt.2.1 x u (hAB x u hyu)
  have hux_eq : u = x := hExt.2.2 u x hH1ux hH2xu
  subst hux_eq
  by_contra huv
  obtain ⟨z, hzu, hAuz, hBzv⟩ := hLF u v huv hxv
  have hH2zu : H₂.rel z u := (leftResidual_rel_iff hExt.2.1 v u).mp hvy z hBzv
  have hH1uz : H₁.rel u z := hExt.1 u z hAuz
  exact hzu (hExt.2.2 u z hH1uz hH2zu).symm

private lemma relPow_isLeftFactored (A : ReflRel V) : ∀ k : ℕ, IsLeftFactored A (relPow A k)
  | 0 => fun u v huv hEq => (huv hEq).elim
  | k + 1 => by
    intro u v huv hrel
    rw [← relPow_succ_left] at hrel
    rcases hrel with ⟨x, hux, hxv⟩
    by_cases hxu : x = u
    · rcases hxu with rfl
      obtain ⟨z, hzu, hAuz, hBzv⟩ := relPow_isLeftFactored A k x v huv hxv
      exact ⟨z, hzu, hAuz, relPow_mono_succ A k z v hBzv⟩
    · exact ⟨x, hxu, hux, relPow_mono_succ A k x v hxv⟩

/-- Specialization of cross-residual compatibility to every relational power `B = A^k` (`k ≥ 1`). -/
theorem relPow_crossResidual_compat {A H₁ H₂ : ReflRel V} {k : ℕ} (hk : 1 ≤ k)
    (hExt : IsExtPair A (relPow A k) H₁ H₂) :
    Compatible (relComp (leftResidual A H₁) (relPow A k))
      (relComp (leftResidual (relPow A k) H₂) A) :=
  leftFactored_crossResidual_compat
    (by simpa only [relPow_one] using relPow_mono_of_le A hk)
    (relPow_isLeftFactored A k) hExt

/-- **Saturated Girth-`≥ 4` Singleton Collapse (`Ext(A, A²) = {(A, A²)}`):**
Whenever `A ∩ (A²)ᵀ = Δ` and `A ∪ (A²)ᵀ = V × V`, `(A, A²)` is the unique element of
`Ext(A, A²)`. -/
theorem saturated_girthFour_ext_singleton {A H₁ H₂ : ReflRel V}
    (hMax : IsMaximalPair A (relPow A 2))
    (hExt : IsExtPair A (relPow A 2) H₁ H₂) :
    H₁ = A ∧ H₂ = relPow A 2 := by
  constructor
  · ext u v
    refine ⟨fun hH1 => ?_, fun hA => hExt.1 u v hA⟩
    by_cases huv : u = v
    · exact huv ▸ A.refl u
    · refine (hMax u v huv).resolve_right fun hA2 => ?_
      exact huv (hExt.2.2 u v hH1 (hExt.2.1 v u hA2))
  · ext u v
    refine ⟨fun hH2 => ?_, fun hA2 => hExt.2.1 u v hA2⟩
    by_cases huv : u = v
    · exact huv ▸ (relPow A 2).refl u
    · refine (hMax v u (Ne.symm huv)).resolve_left fun hA => ?_
      exact huv (hExt.2.2 v u (hExt.1 v u hA) hH2).symm

variable [Fintype V] [DecidableEq V]

private lemma bRel_row_eq_sum_ite (T F : ReflRel V) (μ : V → ℝ) (v : V) :
    bRel T μ (row F v) =
      ∑ y : V, (open Classical in if (relComp F T).rel v y ∧ ¬ F.rel v y then μ y else 0) := by
  classical
  rw [bRel, ← Finset.univ_inter (setOut T (row F v) \ row F v), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : y ∈ setOut T (row F v) \ row F v ↔ (relComp F T).rel v y ∧ ¬ F.rel v y := by
    simp [mem_setOut, mem_row, relComp]
  by_cases hy : (relComp F T).rel v y ∧ ¬ F.rel v y <;> simp [hy, hiff]

private lemma bRel_singleton_eq_sum_ite (T : ReflRel V) (μ : V → ℝ) (v : V) :
    bRel T μ {v} = ∑ y : V, (open Classical in if T.rel v y ∧ y ≠ v then μ y else 0) := by
  classical
  rw [bRel, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp [mem_setOut]

/-- **Exact Saturated Girth-`≥ 4` Transpose-Cancellation Identity (`Term₁ + Term₂ = 0`):**
On every saturated girth-`≥ 4` reflexive relation of diameter `≤ 3` (`A ∩ (A²)ᵀ = Δ`,
`A ∪ (A²)ᵀ = V × V`, and `A³ = V × V`), for ALL real vectors `p, w : V → ℝ`:
1. The `H₁`-gap equals `(1/2) * ∑ v, p v * (3 * b₁({v}) - b₃({v}))`.
2. The `H₁`-gap and `H₂`-residual gap cancel identically: `Term₁ + Term₂ = 0`. -/
theorem saturated_girthFour_diam3_transpose_cancellation {A : ReflRel V}
    (hG4 : Compatible A (relPow A 2))
    (hMax : IsMaximalPair A (relPow A 2))
    (hDiam : ∀ u v : V, (relPow A 3).rel u v)
    (p w : V → ℝ) :
    let term1 : ℝ :=
      (1 / 2 : ℝ) * ∑ v : V, p v *
        (bRel A w {v} + bRel (relPow A 2) w {v} -
          bRel A w (row A v) - bRel (relPow A 2) w (row A v))
    let term2 : ℝ :=
      ∑ v : V, w v *
        ((1 / 2 : ℝ) * bRel A p (row A v) + (1 / 2 : ℝ) * bRel A p {v} -
          bRel A p (row (relPow A 2) v))
    term1 = (1 / 2 : ℝ) * ∑ v : V, p v * (3 * bRel A w {v} - bRel (relPow A 3) w {v}) ∧
    term1 + term2 = 0 := by
  classical
  have hAA : relComp A A = relPow A 2 := by
    simp [relPow, relComp_id_left]
  have hAA2 : relComp A (relPow A 2) = relPow A 3 := relPow_succ_left A 2
  have hA2A : relComp (relPow A 2) A = relPow A 3 := rfl
  have hAsubA2 : RelSub A (relPow A 2) := by
    simpa only [relPow_one] using relPow_mono_of_le A (show 1 ≤ 2 by omega)
  have h1_pointwise : ∀ v : V,
      bRel A w {v} + bRel (relPow A 2) w {v} -
        bRel A w (row A v) - bRel (relPow A 2) w (row A v) =
      3 * bRel A w {v} - bRel (relPow A 3) w {v} := by
    intro v
    rw [bRel_singleton_eq_sum_ite, bRel_singleton_eq_sum_ite, bRel_singleton_eq_sum_ite,
      bRel_row_eq_sum_ite, bRel_row_eq_sum_ite, hAA, hAA2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyv : y = v
    · subst hyv; simp [A.refl]
    · by_cases hA : A.rel v y
      · have hA2 : (relPow A 2).rel v y := hAsubA2 v y hA
        have hA3 : (relPow A 3).rel v y := hDiam v y
        simp [hyv, hA, hA2, hA3]
        ring
      · have hA3 : (relPow A 3).rel v y := hDiam v y
        by_cases hA2 : (relPow A 2).rel v y <;> simp [hyv, hA, hA2, hA3]
  refine ⟨?_, ?_⟩
  · congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [h1_pointwise v]
  · have hT1 :
        (1 / 2 : ℝ) * ∑ v : V, p v *
          (bRel A w {v} + bRel (relPow A 2) w {v} -
            bRel A w (row A v) - bRel (relPow A 2) w (row A v)) =
        ∑ u : V, ∑ v : V, p u * w v *
          ((1 / 2 : ℝ) * (3 * (if A.rel u v ∧ v ≠ u then (1 : ℝ) else 0) -
            (if (relPow A 3).rel u v ∧ v ≠ u then (1 : ℝ) else 0))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [h1_pointwise u, bRel_singleton_eq_sum_ite, bRel_singleton_eq_sum_ite]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hT2 :
        ∑ v : V, w v *
          ((1 / 2 : ℝ) * bRel A p (row A v) + (1 / 2 : ℝ) * bRel A p {v} -
            bRel A p (row (relPow A 2) v)) =
        ∑ u : V, ∑ v : V, p u * w v *
          ((1 / 2 : ℝ) * (if (relPow A 2).rel v u ∧ ¬ A.rel v u then (1 : ℝ) else 0) +
           (1 / 2 : ℝ) * (if A.rel v u ∧ u ≠ v then (1 : ℝ) else 0) -
           (if (relPow A 3).rel v u ∧ ¬ (relPow A 2).rel v u then (1 : ℝ) else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [bRel_row_eq_sum_ite, bRel_singleton_eq_sum_ite, bRel_row_eq_sum_ite, hAA, hA2A]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hT1, hT2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      simp [A.refl, (relPow A 2).refl]
    · have hvu : v ≠ u := Ne.symm huv
      have h3uv : (relPow A 3).rel u v := hDiam u v
      have h3vu : (relPow A 3).rel v u := hDiam v u
      by_cases hAuv : A.rel u v
      · have hnA2vu : ¬ (relPow A 2).rel v u := fun h => huv (hG4 u v hAuv h)
        have hnAvu : ¬ A.rel v u := fun h => hnA2vu (hAsubA2 v u h)
        simp [huv, hvu, hAuv, h3uv, h3vu, hnA2vu, hnAvu]
        ring
      · have hA2vu : (relPow A 2).rel v u := (hMax u v huv).resolve_left hAuv
        by_cases hAvu : A.rel v u <;> simp [huv, hvu, hAuv, h3uv, h3vu, hA2vu, hAvu]

end CrossResidualAndSaturatedObstruction

end Section2BiWeightedBCCT

/-! ## Section 3: Full `Sp_{2d}` Matrix-Bracket Gauge Closure, Fixed-`m` Blowup Duality,
Pure-Cycle Rigidity & Exact Circulation Cancellation / Undirected High-Girth Closure -/

section Section3SpGaugeBlowupCyclesCirculation

section SpGaugeClosure

/-- Left linear action of a `d × d` scalar matrix `M` on a `d`-tuple of `n × n` matrices. -/
def mulLeftMat {K : Type*} [CommRing K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (X : Fin d → Matrix (Fin n) (Fin n) K) :
    Fin d → Matrix (Fin n) (Fin n) K :=
  fun k => ∑ j : Fin d, M k j • X j

/-- General `Sp_{2d}` matrix bracket `[x, y]_{M, Γ}` with cross-pairing `M` and skew `X`-`X`
pairing `Γ`. -/
def bracketMGamma {K : Type*} [CommRing K] {d n : ℕ}
    (M Γ : Matrix (Fin d) (Fin d) K)
    (x y : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K :=
  (∑ j : Fin d, ∑ k : Fin d, M j k • (x.1 j * y.2 k - x.2 k * y.1 j)) +
    ∑ j : Fin d, ∑ k : Fin d, Γ j k • (x.1 j * y.1 k)

/-- Standard diagonal `I_d` matrix bracket `[x, y]_{I_d, 0}`. -/
def bracketStd {K : Type*} [CommRing K] {d n : ℕ}
    (x y : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K :=
  ∑ k : Fin d, (x.1 k * y.2 k - x.2 k * y.1 k)

/-- `Sp_{2d}` gauge automorphism `S_{M, Γ}(X, Y) = (Mᵀ X, Y + (1/2) M⁻¹ Γ X)` killing both `M`
and skew `Γ`. -/
def spGaugeMGamma {K : Type*} [CommRing K] [Invertible (2 : K)] {d n : ℕ}
    (M M_inv Γ : Matrix (Fin d) (Fin d) K)
    (x : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K) :=
  (mulLeftMat Mᵀ x.1, fun k => x.2 k + mulLeftMat (⅟(2 : K) • (M_inv * Γ)) x.1 k)

/-- Explicit two-sided inverse of `spGaugeMGamma`. -/
def spGaugeMGammaInv {K : Type*} [CommRing K] [Invertible (2 : K)] {d n : ℕ}
    (M_inv Γ : Matrix (Fin d) (Fin d) K)
    (u : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)) :
    (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K) :=
  (mulLeftMat M_invᵀ u.1,
    fun k => u.2 k - mulLeftMat ((⅟(2 : K) • (M_inv * Γ)) * M_invᵀ) u.1 k)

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

/-- **Full `Sp_{2d}` Matrix-Bracket Gauge Closure for `(M, Γ)`:**
For ANY commutative ring `K` with `Invertible (2 : K)` (in particular any field with `char K ≠ 2`),
ANY `d, n : ℕ`, ANY invertible `M` (`M * M_inv = 1`, `M_inv * M = 1`), and ANY skew-symmetric
`Γ` (`Γᵀ = -Γ`):
1. `[S_{M, Γ}(x), S_{M, Γ}(y)]_{I_d, 0} = [x, y]_{M, Γ}` identically for all `x, y`;
2. `spGaugeMGamma` is a bijection with explicit two-sided inverse `spGaugeMGammaInv`;
3. `spGaugeMGamma` is an `M_n(K)`-bimodule automorphism (commutes with left/right multiplication);
4. `spGaugeMGamma` and its inverse preserve the support subspace
   `X = ⨁_j (M_n(S_A) ⊕ M_n(S_B j))` whenever `S_A ⊆ S_B k` for all `k`. -/
theorem sp2d_gauge_equiv_M_Gamma {K : Type*} [CommRing K] [Invertible (2 : K)] {d n : ℕ}
    (M M_inv Γ : Matrix (Fin d) (Fin d) K)
    (hMR : M * M_inv = 1) (hML : M_inv * M = 1) (hSkew : Γᵀ = -Γ) :
    (∀ x y : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      bracketStd (spGaugeMGamma M M_inv Γ x) (spGaugeMGamma M M_inv Γ y) =
        bracketMGamma M Γ x y) ∧
    (∀ x : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      spGaugeMGammaInv M_inv Γ (spGaugeMGamma M M_inv Γ x) = x) ∧
    (∀ u : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
      spGaugeMGamma M M_inv Γ (spGaugeMGammaInv M_inv Γ u) = u) ∧
    (∀ (Q : Matrix (Fin n) (Fin n) K)
      (x : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K)),
      spGaugeMGamma M M_inv Γ (fun j => Q * x.1 j, fun j => Q * x.2 j) =
        (fun k => Q * (spGaugeMGamma M M_inv Γ x).1 k,
         fun k => Q * (spGaugeMGamma M M_inv Γ x).2 k) ∧
      spGaugeMGamma M M_inv Γ (fun j => x.1 j * Q, fun j => x.2 j * Q) =
        (fun k => (spGaugeMGamma M M_inv Γ x).1 k * Q,
         fun k => (spGaugeMGamma M M_inv Γ x).2 k * Q)) ∧
    (∀ (S_A : Fin n → Fin n → Prop) (S_B : Fin d → Fin n → Fin n → Prop),
      (∀ k a b, S_A a b → S_B k a b) →
      ∀ x : (Fin d → Matrix (Fin n) (Fin n) K) × (Fin d → Matrix (Fin n) (Fin n) K),
        (∀ j a b, ¬ S_A a b → x.1 j a b = 0) →
        (∀ k a b, ¬ S_B k a b → x.2 k a b = 0) →
        (∀ k a b, ¬ S_A a b → (spGaugeMGamma M M_inv Γ x).1 k a b = 0) ∧
        (∀ k a b, ¬ S_B k a b → (spGaugeMGamma M M_inv Γ x).2 k a b = 0) ∧
        (∀ k a b, ¬ S_A a b → (spGaugeMGammaInv M_inv Γ x).1 k a b = 0) ∧
        (∀ k a b, ¬ S_B k a b → (spGaugeMGammaInv M_inv Γ x).2 k a b = 0)) := by
  let C : Matrix (Fin d) (Fin d) K := ⅟(2 : K) • (M_inv * Γ)
  have hMC : M * C = ⅟(2 : K) • Γ := by
    simp only [C, Matrix.mul_smul, ← Matrix.mul_assoc, hMR, Matrix.one_mul]
  have hMC_skew : ∀ j l : Fin d, (M * C) j l - (M * C) l j = Γ j l := by
    intro j l
    have hGlj : Γ l j = -Γ j l := by
      have h := congrFun (congrFun hSkew j) l
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
    rw [hMC]
    simp only [Matrix.smul_apply, smul_eq_mul, hGlj, mul_neg, sub_neg_eq_add]
    calc
      ⅟(2 : K) * Γ j l + ⅟(2 : K) * Γ j l = (2 * ⅟(2 : K)) * Γ j l := by ring
      _ = 1 * Γ j l := by rw [mul_invOf_self]
      _ = Γ j l := one_mul _
  refine ⟨fun x y => ?_, fun x => ?_, fun u => ?_, fun Q x => ?_, fun S_A S_B hSub x hX hY => ?_⟩
  · have hSplit :
        bracketStd (spGaugeMGamma M M_inv Γ x) (spGaugeMGamma M M_inv Γ y) =
          (∑ k : Fin d, (mulLeftMat Mᵀ x.1 k * y.2 k - x.2 k * mulLeftMat Mᵀ y.1 k)) +
          ((∑ k : Fin d, mulLeftMat Mᵀ x.1 k * mulLeftMat C y.1 k) -
           (∑ k : Fin d, mulLeftMat C x.1 k * mulLeftMat Mᵀ y.1 k)) := by
      simp only [bracketStd, spGaugeMGamma, C, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_add, add_mul]
      abel
    have hXY :
        ∑ k : Fin d, (mulLeftMat Mᵀ x.1 k * y.2 k - x.2 k * mulLeftMat Mᵀ y.1 k) =
          ∑ j : Fin d, ∑ k : Fin d, M j k • (x.1 j * y.2 k - x.2 k * y.1 j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mulLeftMat, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hXX1 :
        ∑ k : Fin d, mulLeftMat Mᵀ x.1 k * mulLeftMat C y.1 k =
          ∑ j : Fin d, ∑ l : Fin d, (M * C) j l • (x.1 j * y.1 l) := by
      calc
        ∑ k : Fin d, mulLeftMat Mᵀ x.1 k * mulLeftMat C y.1 k
          = ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d, (M j k * C k l) • (x.1 j * y.1 l) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [mulLeftMat, Matrix.transpose_apply]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (M j k * C k l) • (x.1 j * y.1 l) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d, (M j k * C k l) • (x.1 j * y.1 l) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin d, ∑ l : Fin d, (M * C) j l • (x.1 j * y.1 l) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.mul_apply, Finset.sum_smul]
    have hXX2 :
        ∑ k : Fin d, mulLeftMat C x.1 k * mulLeftMat Mᵀ y.1 k =
          ∑ j : Fin d, ∑ l : Fin d, (M * C) l j • (x.1 j * y.1 l) := by
      calc
        ∑ k : Fin d, mulLeftMat C x.1 k * mulLeftMat Mᵀ y.1 k
          = ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d, (M l k * C k j) • (x.1 j * y.1 l) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [mulLeftMat, Matrix.transpose_apply]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
        _ = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (M l k * C k j) • (x.1 j * y.1 l) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d, (M l k * C k j) • (x.1 j * y.1 l) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin d, ∑ l : Fin d, (M * C) l j • (x.1 j * y.1 l) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.mul_apply, Finset.sum_smul]
    have hXX :
        (∑ k : Fin d, mulLeftMat Mᵀ x.1 k * mulLeftMat C y.1 k) -
          (∑ k : Fin d, mulLeftMat C x.1 k * mulLeftMat Mᵀ y.1 k) =
        ∑ j : Fin d, ∑ l : Fin d, Γ j l • (x.1 j * y.1 l) := by
      rw [hXX1, hXX2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← sub_smul, hMC_skew j l]
    rw [hSplit, hXY, hXX, bracketMGamma]
  · ext k a b
    · simp only [spGaugeMGammaInv, spGaugeMGamma, mulLeftMat_mul, ← Matrix.transpose_mul, hMR,
        Matrix.transpose_one, mulLeftMat_one]
    · have hCancel :
          mulLeftMat ((⅟(2 : K) • (M_inv * Γ)) * M_invᵀ) (mulLeftMat Mᵀ x.1) =
            mulLeftMat (⅟(2 : K) • (M_inv * Γ)) x.1 := by
        rw [mulLeftMat_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hMR, Matrix.transpose_one,
          Matrix.mul_one]
      simp only [spGaugeMGammaInv, spGaugeMGamma, hCancel, add_sub_cancel_right]
  · ext k a b
    · simp only [spGaugeMGammaInv, spGaugeMGamma, mulLeftMat_mul, ← Matrix.transpose_mul, hML,
        Matrix.transpose_one, mulLeftMat_one]
    · have hCancel :
          mulLeftMat (⅟(2 : K) • (M_inv * Γ)) (mulLeftMat M_invᵀ u.1) =
            mulLeftMat ((⅟(2 : K) • (M_inv * Γ)) * M_invᵀ) u.1 :=
        mulLeftMat_mul _ _ _
      simp only [spGaugeMGammaInv, spGaugeMGamma, hCancel, sub_add_cancel]
  · constructor
    · ext k a b <;> simp only [spGaugeMGamma, mulLeftMat, Finset.mul_sum, Matrix.mul_smul, mul_add]
    · ext k a b <;> simp only [spGaugeMGamma, mulLeftMat, Finset.sum_mul, Matrix.smul_mul, add_mul]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hnot
      simp only [spGaugeMGamma, mulLeftMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hX j a b hnot, mul_zero]
    · intro k a b hnotB
      have hnotA : ¬ S_A a b := fun hA => hnotB (hSub k a b hA)
      simp only [spGaugeMGamma, mulLeftMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [hY k a b hnotB, zero_add]
      exact Finset.sum_eq_zero fun j _ => by rw [hX j a b hnotA, mul_zero]
    · intro k a b hnot
      simp only [spGaugeMGammaInv, mulLeftMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hX j a b hnot, mul_zero]
    · intro k a b hnotB
      have hnotA : ¬ S_A a b := fun hA => hnotB (hSub k a b hA)
      simp only [spGaugeMGammaInv, mulLeftMat, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [hY k a b hnotB, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [hX j a b hnotA, mul_zero]

/-- `Sp₄` matrix bracket with skew `Y`-`Y` pairing `λ(Y₀ Y'₁ - Y₁ Y'₀)`. -/
def bracketSkewY {K : Type*} [CommRing K] {n : ℕ} (lam : K)
    (x y : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K :=
  bracketStd x y + lam • (x.2 0 * y.2 1 - x.2 1 * y.2 0)

/-- Characteristic-free `Sp₄` gauge automorphism `T_λ(X₀, X₁, Y₀, Y₁) = (X₀, X₁ + λ Y₀, Y₀, Y₁)`. -/
def sp4GaugeLambda {K : Type*} [CommRing K] {n : ℕ} (lam : K)
    (x : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K)) :
    (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K) :=
  (fun k => if k = 0 then x.1 0 else x.1 1 + lam • x.2 0, x.2)

/-- **Characteristic-Free `Sp₄` Skew `Y`-`Y` Gauge Closure:**
Over ANY commutative ring `K` (including characteristic `2`), for ANY `n : ℕ` and ANY `lam : K`:
1. `[T_λ(x), T_λ(y)]_{I₂, 0} = [x, y]_{I₂, Λ}` identically for all `x, y`;
2. `T_λ` is a bijection with explicit inverse `T_{-λ}`;
3. `T_λ` commutes with left and right `M_n(K)`-multiplication;
4. `T_λ` preserves the support subspace `X` whenever `S_B 0 ⊆ S_A`. -/
theorem sp4_gauge_equiv_skew_Y_charFree {K : Type*} [CommRing K] {n : ℕ} (lam : K) :
    (∀ x y : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K),
      bracketStd (sp4GaugeLambda lam x) (sp4GaugeLambda lam y) = bracketSkewY lam x y) ∧
    (∀ x : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K),
      sp4GaugeLambda (-lam) (sp4GaugeLambda lam x) = x) ∧
    (∀ u : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K),
      sp4GaugeLambda lam (sp4GaugeLambda (-lam) u) = u) ∧
    (∀ (Q : Matrix (Fin n) (Fin n) K)
      (x : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K)),
      sp4GaugeLambda lam (fun j => Q * x.1 j, fun j => Q * x.2 j) =
        (fun k => Q * (sp4GaugeLambda lam x).1 k, fun k => Q * (sp4GaugeLambda lam x).2 k) ∧
      sp4GaugeLambda lam (fun j => x.1 j * Q, fun j => x.2 j * Q) =
        (fun k => (sp4GaugeLambda lam x).1 k * Q, fun k => (sp4GaugeLambda lam x).2 k * Q)) ∧
    (∀ (S_A : Fin n → Fin n → Prop) (S_B : Fin 2 → Fin n → Fin n → Prop),
      (∀ a b, S_B 0 a b → S_A a b) →
      ∀ x : (Fin 2 → Matrix (Fin n) (Fin n) K) × (Fin 2 → Matrix (Fin n) (Fin n) K),
        (∀ j a b, ¬ S_A a b → x.1 j a b = 0) →
        (∀ k a b, ¬ S_B k a b → x.2 k a b = 0) →
        (∀ k a b, ¬ S_A a b → (sp4GaugeLambda lam x).1 k a b = 0) ∧
        (∀ k a b, ¬ S_B k a b → (sp4GaugeLambda lam x).2 k a b = 0)) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun u => ?_, fun Q x => ?_, fun S_A S_B hSub x hX hY => ?_⟩
  · simp only [bracketStd, bracketSkewY, sp4GaugeLambda, Fin.sum_univ_two, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  · refine Prod.ext (funext fun k => ?_) rfl
    fin_cases k
    · simp [sp4GaugeLambda]
    · simp [sp4GaugeLambda, neg_smul]
  · refine Prod.ext (funext fun k => ?_) rfl
    fin_cases k
    · simp [sp4GaugeLambda]
    · simp [sp4GaugeLambda, neg_smul]
  · constructor
    · refine Prod.ext (funext fun k => ?_) rfl
      fin_cases k <;> simp [sp4GaugeLambda, mul_add]
    · refine Prod.ext (funext fun k => ?_) rfl
      fin_cases k <;> simp [sp4GaugeLambda, add_mul]
  · refine ⟨fun k a b hnotA => ?_, fun k a b hnotB => hY k a b hnotB⟩
    have hnotB0 : ¬ S_B 0 a b := fun hB0 => hnotA (hSub a b hB0)
    fin_cases k
    · change x.1 0 a b = 0
      exact hX 0 a b hnotA
    · change (x.1 1 + lam • x.2 0) a b = 0
      simp [hX 1 a b hnotA, hY 0 a b hnotB0]

end SpGaugeClosure

section TransposeDualityAndBlowup

variable {V : Type*}

private lemma symComp_transpose_iff (A B : ReflRel V) (i j : V) :
    (symComp A B).rel j i ↔ (symComp A.transpose B.transpose).rel i j := by
  simp only [symComp, relUnion, relComp, ReflRel.transpose]
  constructor
  · rintro (⟨x, hjx, hxi⟩ | ⟨x, hjx, hxi⟩)
    · exact Or.inr ⟨x, hxi, hjx⟩
    · exact Or.inl ⟨x, hxi, hjx⟩
  · rintro (⟨x, hix, hxj⟩ | ⟨x, hix, hxj⟩)
    · exact Or.inr ⟨x, hxj, hix⟩
    · exact Or.inl ⟨x, hxj, hix⟩

/-- Exact bilateral matrix transpose identity: `bilateralMat(A, B)ᵀ = bilateralMat(Aᵀ, Bᵀ)`. -/
theorem bilateralMat_transpose_eq (A B : ReflRel V) (i j : V) :
    bilateralMat A B j i = bilateralMat A.transpose B.transpose i j := by
  classical
  have hC := symComp_transpose_iff A B i j
  unfold bilateralMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hA_iff : A.transpose.rel i j ↔ A.rel j i := Iff.rfl
    have hB_iff : B.transpose.rel i j ↔ B.rel j i := Iff.rfl
    by_cases hA : A.rel j i <;> by_cases hB : B.rel j i <;>
      by_cases hC' : (symComp A B).rel j i <;>
      simp [hij, hji, hA, hB, hC', hA_iff, hB_iff, ← hC]

/-- Exact converse-row bilinear duality:
`∑ i, p i * bilateralRow A B w i = ∑ j, w j * bilateralRow Aᵀ Bᵀ p j`. -/
theorem sum_p_bilateralRow_eq_sum_w_bilateralRow_transpose [Fintype V] (A B : ReflRel V)
    (p w : V → ℝ) :
    ∑ i : V, p i * bilateralRow A B w i =
      ∑ j : V, w j * bilateralRow A.transpose B.transpose p j := by
  simp only [bilateralRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [bilateralMat_transpose_eq A B j i]
  ring

/-- Independent-set blowup of a reflexive relation `R` replacing each vertex `i` by an
independent fiber `Fin (mult i)`. -/
def indepBlowupRel {W : Type*} (R : ReflRel W) (mult : W → ℕ) :
    ReflRel (Σ i : W, Fin (mult i)) where
  rel u v := u = v ∨ (u.1 ≠ v.1 ∧ R.rel u.1 v.1)
  refl _ := Or.inl rfl

/-- Nested compatible chain predicate `B₁ ⊆ ⋯ ⊆ Bₘ` compatible with `A`. -/
def IsNestedCompatChain {W : Type*} {m : ℕ} (A : ReflRel W) (B : Fin m → ReflRel W) : Prop :=
  (∀ r : Fin m, Compatible A (B r)) ∧ ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → RelSub (B r₁) (B r₂)

private lemma indepBlowupRel_relSub {W : Type*} {P Q : ReflRel W} (hPQ : RelSub P Q)
    (mult : W → ℕ) : RelSub (indepBlowupRel P mult) (indepBlowupRel Q mult) := by
  rintro u v (rfl | ⟨hne, hrel⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨hne, hPQ u.1 v.1 hrel⟩

private lemma indepBlowupRel_compatible {W : Type*} {P Q : ReflRel W} (hPQ : Compatible P Q)
    (mult : W → ℕ) : Compatible (indepBlowupRel P mult) (indepBlowupRel Q mult) := by
  rintro u v (rfl | ⟨hne, hP⟩) (hEq | ⟨_, hQ⟩)
  · rfl
  · rfl
  · exact hEq.symm
  · exact (hne (hPQ u.1 v.1 hP hQ)).elim

private lemma indepBlowup_symComp_same_fiber {W : Type*} {A B : ReflRel W}
    (hCompat : Compatible A B) (mult : W → ℕ)
    {u v : Σ i : W, Fin (mult i)} (hfib : u.1 = v.1) (huv : u ≠ v) :
    ¬ (symComp (indepBlowupRel A mult) (indepBlowupRel B mult)).rel u v := by
  rintro (⟨x, hux, hxv⟩ | ⟨x, hux, hxv⟩)
  · rcases hux with rfl | ⟨hux_ne, hA⟩
    · rcases hxv with rfl | ⟨huv_ne, _⟩
      · exact huv rfl
      · exact huv_ne hfib
    · rcases hxv with rfl | ⟨hxv_ne, hB⟩
      · exact hux_ne hfib
      · rw [← hfib] at hB
        exact hux_ne (hCompat u.1 x.1 hA hB)
  · rcases hux with rfl | ⟨hux_ne, hB⟩
    · rcases hxv with rfl | ⟨huv_ne, _⟩
      · exact huv rfl
      · exact huv_ne hfib
    · rcases hxv with rfl | ⟨hxv_ne, hA⟩
      · exact hux_ne hfib
      · rw [← hfib] at hA
        exact hux_ne (hCompat x.1 u.1 hA hB).symm

private lemma indepBlowup_symComp_diff_fiber {W : Type*} (A B : ReflRel W)
    {mult : W → ℕ} (hmult : ∀ i : W, 0 < mult i)
    {u v : Σ i : W, Fin (mult i)} (hfib : u.1 ≠ v.1) :
    (symComp (indepBlowupRel A mult) (indepBlowupRel B mult)).rel u v ↔
      (symComp A B).rel u.1 v.1 := by
  constructor
  · rintro (⟨x, hux, hxv⟩ | ⟨x, hux, hxv⟩)
    · rcases hux with rfl | ⟨_, hA⟩
      · rcases hxv with rfl | ⟨_, hB⟩
        · exact (hfib rfl).elim
        · exact Or.inl ⟨u.1, A.refl u.1, hB⟩
      · rcases hxv with rfl | ⟨_, hB⟩
        · exact Or.inl ⟨x.1, hA, B.refl x.1⟩
        · exact Or.inl ⟨x.1, hA, hB⟩
    · rcases hux with rfl | ⟨_, hB⟩
      · rcases hxv with rfl | ⟨_, hA⟩
        · exact (hfib rfl).elim
        · exact Or.inr ⟨u.1, B.refl u.1, hA⟩
      · rcases hxv with rfl | ⟨_, hA⟩
        · exact Or.inr ⟨x.1, hB, A.refl x.1⟩
        · exact Or.inr ⟨x.1, hB, hA⟩
  · rintro (⟨z, hA, hB⟩ | ⟨z, hB, hA⟩)
    · by_cases hzu : z = u.1
      · subst hzu; exact Or.inl ⟨u, Or.inl rfl, Or.inr ⟨hfib, hB⟩⟩
      · by_cases hzv : z = v.1
        · subst hzv; exact Or.inl ⟨v, Or.inr ⟨hfib, hA⟩, Or.inl rfl⟩
        · exact Or.inl ⟨⟨z, ⟨0, hmult z⟩⟩, Or.inr ⟨Ne.symm hzu, hA⟩, Or.inr ⟨hzv, hB⟩⟩
    · by_cases hzu : z = u.1
      · subst hzu; exact Or.inr ⟨u, Or.inl rfl, Or.inr ⟨hfib, hA⟩⟩
      · by_cases hzv : z = v.1
        · subst hzv; exact Or.inr ⟨v, Or.inr ⟨hfib, hB⟩, Or.inl rfl⟩
        · exact Or.inr ⟨⟨z, ⟨0, hmult z⟩⟩, Or.inr ⟨Ne.symm hzu, hB⟩, Or.inr ⟨hzv, hA⟩⟩

/-- Exact independent-set blowup bilateral row identity. -/
theorem indepBlowup_bilateralRow_eq {W : Type*} [Fintype W]
    {A B : ReflRel W} (hCompat : Compatible A B)
    (mult : W → ℕ) (hmult : ∀ i : W, 0 < mult i)
    (u : Σ i : W, Fin (mult i)) :
    bilateralRow (indepBlowupRel A mult) (indepBlowupRel B mult) (fun _ => (1 : ℝ)) u =
      bilateralRow A B (fun i => (mult i : ℝ)) u.1 := by
  classical
  simp only [bilateralRow, mul_one]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : u.1 = j
  · subst hj
    have hdiag : bilateralMat A B u.1 u.1 = 0 := by simp [bilateralMat]
    rw [hdiag, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases huv : u = ⟨u.1, b⟩
    · simp [bilateralMat, huv]
    · have hnotC := indepBlowup_symComp_same_fiber hCompat mult (u := u) (v := ⟨u.1, b⟩) rfl huv
      rw [bilateralMat]
      simp only [huv, ↓reduceIte, hnotC]
      simp [indepBlowupRel, huv]
  · have hterm : ∀ b : Fin (mult j),
        bilateralMat (indepBlowupRel A mult) (indepBlowupRel B mult) u ⟨j, b⟩ =
          bilateralMat A B u.1 j := by
      intro b
      have huv : u ≠ ⟨j, b⟩ := fun h => hj (congrArg Sigma.fst h)
      have hC := indepBlowup_symComp_diff_fiber A B hmult (u := u) (v := ⟨j, b⟩) hj
      rw [bilateralMat, bilateralMat]
      simp only [huv, hj, ↓reduceIte, hC]
      simp [indepBlowupRel, huv, hj]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Fixed-`m` Unweighted ↔ Real-Weighted Nested Multi-Step Duality Equivalence:**
For every fixed `m : ℕ`, unweighted `m`-step nested bilateral duality over all finite nonempty
oriented reflexive relations is equivalent to full nonnegative real-weighted `m`-step nested
bilateral duality. -/
theorem unweighted_nestedMultiStep_iff_realWeighted.{u} (m : ℕ) :
    (∀ (W : Type u) [Fintype W] [Nonempty W] (A : ReflRel W) (B : Fin m → ReflRel W)
      (lam : Fin m → ℝ),
      Compatible A A → IsNestedCompatChain A B →
      (∀ r : Fin m, 0 ≤ lam r) → (∑ r : Fin m, lam r = 1) →
      ∃ i : W, ∑ r : Fin m, lam r * bilateralRow A (B r) (fun _ => (1 : ℝ)) i ≤ 0) ↔
    (∀ (W : Type u) [Fintype W] [Nonempty W] (A : ReflRel W) (B : Fin m → ReflRel W)
      (lam : Fin m → ℝ) (w : W → ℝ),
      Compatible A A → IsNestedCompatChain A B →
      (∀ r : Fin m, 0 ≤ lam r) → (∑ r : Fin m, lam r = 1) → (∀ v : W, 0 ≤ w v) →
      ∃ i : W, ∑ r : Fin m, lam r * bilateralRow A (B r) w i ≤ 0) := by
  constructor
  · intro hUnw W _ _ A B lam w hA hChain hlam hlam_sum hw
    by_contra hall
    push Not at hall
    let f : W → ℝ := fun i => ∑ r : Fin m, lam r * bilateralRow A (B r) w i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty f
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      exact fun i _ => hall i
    obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card W : ℝ) / δ)
    let mult : W → ℕ := fun v => ⌊(K : ℝ) * w v⌋₊ + 1
    have hmult_pos : ∀ v : W, 0 < mult v := fun _ => Nat.succ_pos _
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hmult_diff : ∀ v : W, |(mult v : ℝ) - (K : ℝ) * w v| ≤ 1 := by
      intro v
      have hlo : (K : ℝ) * w v < (mult v : ℝ) := by
        simp only [mult, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one ((K : ℝ) * w v)
      have hhi : (mult v : ℝ) ≤ (K : ℝ) * w v + 1 := by
        simp only [mult, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (mul_nonneg hK_nonneg (hw v))]
      rw [abs_le]
      constructor <;> linarith
    let W' : Type u := Σ i : W, Fin (mult i)
    have : Nonempty W' := by
      obtain ⟨v₀⟩ := ‹Nonempty W›
      exact ⟨⟨v₀, ⟨0, hmult_pos v₀⟩⟩⟩
    let A' : ReflRel W' := indepBlowupRel A mult
    let B' : Fin m → ReflRel W' := fun r => indepBlowupRel (B r) mult
    have hA' : Compatible A' A' := indepBlowupRel_compatible hA mult
    have hChain' : IsNestedCompatChain A' B' :=
      ⟨fun r => indepBlowupRel_compatible (hChain.1 r) mult,
       fun r₁ r₂ hle => indepBlowupRel_relSub (hChain.2 r₁ r₂ hle) mult⟩
    obtain ⟨u, hu⟩ := hUnw W' A' B' lam hA' hChain' hlam hlam_sum
    have hu_eq :
        ∑ r : Fin m, lam r * bilateralRow A' (B' r) (fun _ => (1 : ℝ)) u =
          ∑ r : Fin m, lam r * bilateralRow A (B r) (fun v => (mult v : ℝ)) u.1 :=
      Finset.sum_congr rfl fun r _ => by rw [indepBlowup_bilateralRow_eq (hChain.1 r) mult hmult_pos u]
    rw [hu_eq] at hu
    have hRow_approx :
        (K : ℝ) * f u.1 - (Fintype.card W : ℝ) ≤
          ∑ r : Fin m, lam r * bilateralRow A (B r) (fun v => (mult v : ℝ)) u.1 := by
      have hEach : ∀ r : Fin m,
          (K : ℝ) * bilateralRow A (B r) w u.1 - (Fintype.card W : ℝ) ≤
            bilateralRow A (B r) (fun v => (mult v : ℝ)) u.1 := by
        intro r
        have hdiff_eq :
            bilateralRow A (B r) (fun v => (mult v : ℝ)) u.1 - (K : ℝ) * bilateralRow A (B r) w u.1 =
              ∑ j : W, bilateralMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
          simp only [bilateralRow, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hge : -(Fintype.card W : ℝ) ≤
            ∑ j : W, bilateralMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
          have hterm : ∀ j : W,
              -(1 : ℝ) ≤ bilateralMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
            intro j
            have habs : |bilateralMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j)| ≤ 1 := by
              rw [abs_mul]
              calc
                |bilateralMat A (B r) u.1 j| * |(mult j : ℝ) - (K : ℝ) * w j|
                  ≤ 1 * 1 := mul_le_mul (bilateralMat_abs_le_one A (B r) u.1 j) (hmult_diff j)
                      (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact (abs_le.mp habs).1
          calc
            -(Fintype.card W : ℝ) = ∑ _j : W, (-(1 : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j : W, bilateralMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) :=
              Finset.sum_le_sum fun j _ => hterm j
        linarith
      calc
        (K : ℝ) * f u.1 - (Fintype.card W : ℝ)
          = ∑ r : Fin m, lam r * ((K : ℝ) * bilateralRow A (B r) w u.1 - (Fintype.card W : ℝ)) := by
              simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul,
                hlam_sum, one_mul]
              congr 1
              refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ r : Fin m, lam r * bilateralRow A (B r) (fun v => (mult v : ℝ)) u.1 :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hEach r) (hlam r)
    have hδ_le : δ ≤ f u.1 := Finset.inf'_le f (Finset.mem_univ u.1)
    have hKδ : (Fintype.card W : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    have hKf : (K : ℝ) * δ ≤ (K : ℝ) * f u.1 := mul_le_mul_of_nonneg_left hδ_le hK_nonneg
    linarith
  · intro hW W _ _ A B lam hA hChain hlam hlam_sum
    exact hW W A B lam (fun _ => 1) hA hChain hlam hlam_sum (fun _ => zero_le_one)

/-- **Carathéodory 2-Vertex Law (Elementary Zero-Farkas Proof):**
For any finite nonempty `W` and any two real payoff vectors `f₁, f₂ : W → ℝ`, every convex
combination `λ₁ f₁ + λ₂ f₂` has a nonpositive entry if and only if there exists a 2-vertex
distribution `t δ_i + (1 - t) δ_j` certifying both `f₁` and `f₂` simultaneously. -/
theorem nestedTwo_iff_twoVertex_cert {W : Type*} [Finite W] [Nonempty W] (f₁ f₂ : W → ℝ) :
    (∀ lam₁ lam₂ : ℝ, 0 ≤ lam₁ → 0 ≤ lam₂ → lam₁ + lam₂ = 1 →
      ∃ i : W, lam₁ * f₁ i + lam₂ * f₂ i ≤ 0) ↔
    ∃ i j : W, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * f₁ i + (1 - t) * f₁ j ≤ 0 ∧ t * f₂ i + (1 - t) * f₂ j ≤ 0 := by
  cases nonempty_fintype W
  classical
  constructor
  · intro hAll
    by_cases hSingle : ∃ i : W, f₁ i ≤ 0 ∧ f₂ i ≤ 0
    · rcases hSingle with ⟨i, h1, h2⟩
      exact ⟨i, i, 1, zero_le_one, le_rfl, by linarith, by linarith⟩
    · push Not at hSingle
      let I₁ : Finset W := Finset.univ.filter fun i => f₁ i ≤ 0
      let I₂ : Finset W := Finset.univ.filter fun j => f₂ j ≤ 0
      have hI₁_ne : I₁.Nonempty := by
        obtain ⟨i, hi⟩ := hAll 1 0 zero_le_one le_rfl (by norm_num)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      have hI₂_ne : I₂.Nonempty := by
        obtain ⟨j, hj⟩ := hAll 0 1 le_rfl zero_le_one (by norm_num)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      have hI₁_f2pos : ∀ i ∈ I₁, 0 < f₂ i := fun i hi =>
        hSingle i (Finset.mem_filter.mp hi).2
      have hI₂_f1pos : ∀ j ∈ I₂, 0 < f₁ j := fun j hj => by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (Finset.mem_filter.mp hj).2 (hSingle j hle)
      by_cases hPair : ∃ i ∈ I₁, ∃ j ∈ I₂, f₁ j * f₂ i ≤ f₁ i * f₂ j
      · rcases hPair with ⟨i, hi, j, hj, hcr⟩
        have h1i : f₁ i ≤ 0 := (Finset.mem_filter.mp hi).2
        have h2i : 0 < f₂ i := hI₁_f2pos i hi
        have h1j : 0 < f₁ j := hI₂_f1pos j hj
        have h2j : f₂ j ≤ 0 := (Finset.mem_filter.mp hj).2
        have hden : 0 < f₁ j - f₁ i := by linarith
        let t : ℝ := f₁ j / (f₁ j - f₁ i)
        have ht0 : 0 ≤ t := div_nonneg h1j.le hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hcomb1 : t * f₁ i + (1 - t) * f₁ j = 0 := by
          dsimp only [t]
          field_simp [hden.ne']
          ring
        have hcomb2 : t * f₂ i + (1 - t) * f₂ j ≤ 0 := by
          have hnum : f₁ j * f₂ i + (-f₁ i) * f₂ j ≤ 0 := by linarith
          have hEq :
              t * f₂ i + (1 - t) * f₂ j = (f₁ j * f₂ i + (-f₁ i) * f₂ j) / (f₁ j - f₁ i) := by
            dsimp only [t]
            field_simp [hden.ne']
            ring
          rw [hEq]
          exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
        exact ⟨i, j, t, ht0, ht1, hcomb1.le, hcomb2⟩
      · exfalso
        push Not at hPair
        let Amax : ℝ := I₁.sup' hI₁_ne fun i => (-f₁ i) / f₂ i
        obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI₁_ne (fun i => (-f₁ i) / f₂ i)
        have hAmax_nn : 0 ≤ Amax := by
          dsimp only [Amax]
          rw [hi₀_eq]
          exact div_nonneg (by linarith [(Finset.mem_filter.mp hi₀).2]) (hI₁_f2pos i₀ hi₀).le
        let I₂neg : Finset W := I₂.filter fun j => f₂ j < 0
        have hα_exists : ∃ α : ℝ, Amax < α ∧ ∀ j ∈ I₂neg, α < f₁ j / (-f₂ j) := by
          by_cases hneg : I₂neg.Nonempty
          · let Bmin : ℝ := I₂neg.inf' hneg fun j => f₁ j / (-f₂ j)
            obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hneg (fun j => f₁ j / (-f₂ j))
            have hj₀_I₂ : j₀ ∈ I₂ := (Finset.mem_filter.mp hj₀).1
            have hj₀_lt : f₂ j₀ < 0 := (Finset.mem_filter.mp hj₀).2
            have hAB : Amax < Bmin := by
              dsimp only [Amax, Bmin]
              rw [hi₀_eq, hj₀_eq, div_lt_div_iff₀ (hI₁_f2pos i₀ hi₀) (by linarith)]
              linarith [hPair i₀ hi₀ j₀ hj₀_I₂]
            refine ⟨(Amax + Bmin) / 2, by linarith, fun j hj => ?_⟩
            have hle : Bmin ≤ f₁ j / (-f₂ j) := Finset.inf'_le _ hj
            linarith
          · exact ⟨Amax + 1, by linarith, fun j hj => (hneg ⟨j, hj⟩).elim⟩
        obtain ⟨α, hα_gt, hα_lt⟩ := hα_exists
        have hα_pos : 0 < α := lt_of_le_of_lt hAmax_nn hα_gt
        have hden : 0 < 1 + α := by linarith
        obtain ⟨v, hv⟩ := hAll (1 / (1 + α)) (α / (1 + α))
          (div_nonneg zero_le_one hden.le) (div_nonneg hα_pos.le hden.le)
          (by field_simp [hden.ne'])
        have hv_pos : 0 < f₁ v + α * f₂ v := by
          by_cases hv1 : f₁ v ≤ 0
          · have hvI₁ : v ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
            have hf2 : 0 < f₂ v := hI₁_f2pos v hvI₁
            have hle : (-f₁ v) / f₂ v ≤ Amax := Finset.le_sup' (fun i => (-f₁ i) / f₂ i) hvI₁
            have hlt : (-f₁ v) / f₂ v < α := lt_of_le_of_lt hle hα_gt
            have := (div_lt_iff₀ hf2).mp hlt
            linarith
          · push Not at hv1
            by_cases hv2 : f₂ v < 0
            · have hvI₂ : v ∈ I₂neg :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2.le⟩, hv2⟩
              have hlt := hα_lt v hvI₂
              have := (lt_div_iff₀ (show 0 < -f₂ v by linarith)).mp hlt
              linarith
            · push Not at hv2
              have : 0 ≤ α * f₂ v := mul_nonneg hα_pos.le hv2
              linarith
        have hcomb : (1 / (1 + α)) * f₁ v + (α / (1 + α)) * f₂ v = (f₁ v + α * f₂ v) / (1 + α) := by
          field_simp [hden.ne']
        rw [hcomb] at hv
        exact not_lt_of_ge hv (div_pos hv_pos hden)
  · rintro ⟨i, j, t, ht0, ht1, h1, h2⟩ lam₁ lam₂ hlam₁ hlam₂ _
    by_contra hall
    push Not at hall
    have hi := hall i
    have hj := hall j
    have hcomb :
        t * (lam₁ * f₁ i + lam₂ * f₂ i) + (1 - t) * (lam₁ * f₁ j + lam₂ * f₂ j) =
          lam₁ * (t * f₁ i + (1 - t) * f₁ j) + lam₂ * (t * f₂ i + (1 - t) * f₂ j) := by ring
    have hle : lam₁ * (t * f₁ i + (1 - t) * f₁ j) + lam₂ * (t * f₂ i + (1 - t) * f₂ j) ≤ 0 := by
      nlinarith
    have hpos : 0 < t * (lam₁ * f₁ i + lam₂ * f₂ i) + (1 - t) * (lam₁ * f₁ j + lam₂ * f₂ j) := by
      rcases ht0.eq_or_lt with rfl | htpos
      · linarith
      · have : 0 ≤ (1 - t) * (lam₁ * f₁ j + lam₂ * f₂ j) := mul_nonneg (by linarith) hj.le
        nlinarith
    linarith

end TransposeDualityAndBlowup

section OrientedPureCycle

/-- **Oriented Reverse-Covering / Forced `-1` Lemma:**
In any reflexive oriented relation `A` (`Compatible A A`), if `(u, v) ∈ A°` and `B ⊆ B'` with
`Compatible A B'`, then:
1. Any witness `x` with `A v x ∧ B x u` satisfies `x ≠ u ∧ x ≠ v ∧ bilateralMat A B' x v = -1`.
2. Any witness `x` with `B v x ∧ A x u` satisfies `x ≠ u ∧ x ≠ v ∧ bilateralMat A B' u x = -1`.
3. Consequently, whenever `(v, u) ∈ C(B)`, there exists `x ∉ {u, v}` with
   `bilateralMat A B' x v = -1 ∨ bilateralMat A B' u x = -1`. -/
theorem oriented_reverse_covering_forced_neg {V : Type*} {A B B' : ReflRel V}
    (hA : Compatible A A) (hB' : Compatible A B') (hBB' : RelSub B B')
    {u v : V} (huv : u ≠ v) (hAuv : A.rel u v) :
    (∀ x : V, A.rel v x → B.rel x u → x ≠ u ∧ x ≠ v ∧ bilateralMat A B' x v = -1) ∧
    (∀ x : V, B.rel v x → A.rel x u → x ≠ u ∧ x ≠ v ∧ bilateralMat A B' u x = -1) ∧
    ((symComp A B).rel v u →
      ∃ x : V, x ≠ u ∧ x ≠ v ∧ (bilateralMat A B' x v = -1 ∨ bilateralMat A B' u x = -1)) := by
  have h1 : ∀ x : V, A.rel v x → B.rel x u → x ≠ u ∧ x ≠ v ∧ bilateralMat A B' x v = -1 := by
    intro x hAvx hBxu
    have hxu : x ≠ u := by
      rintro rfl; exact huv (hA x v hAuv hAvx)
    have hxv : x ≠ v := by
      rintro rfl; exact huv (hB' u x hAuv (hBB' x u hBxu))
    have hC : (symComp A B').rel x v := Or.inr ⟨u, hBB' x u hBxu, hAuv⟩
    have hnA : ¬ A.rel x v := fun h => hxv (hA v x hAvx h).symm
    have hnB' : ¬ B'.rel x v := fun h => hxv (hB' v x hAvx h).symm
    refine ⟨hxu, hxv, ?_⟩
    classical
    simp [bilateralMat, hxv, hnA, hnB', hC]
  have h2 : ∀ x : V, B.rel v x → A.rel x u → x ≠ u ∧ x ≠ v ∧ bilateralMat A B' u x = -1 := by
    intro x hBvx hAxu
    have hxu : x ≠ u := by
      rintro rfl; exact huv (hB' x v hAuv (hBB' v x hBvx))
    have hxv : x ≠ v := by
      rintro rfl; exact huv (hA u x hAuv hAxu)
    have hC : (symComp A B').rel u x := Or.inl ⟨v, hAuv, hBB' v x hBvx⟩
    have hnA : ¬ A.rel u x := fun h => hxu (hA x u hAxu h)
    have hnB' : ¬ B'.rel u x := fun h => hxu (hB' x u hAxu h)
    refine ⟨hxu, hxv, ?_⟩
    classical
    simp [bilateralMat, hxu.symm, hnA, hnB', hC]
  refine ⟨h1, h2, fun hCvu => ?_⟩
  rcases hCvu with ⟨x, hAvx, hBxu⟩ | ⟨x, hBvx, hAxu⟩
  · rcases h1 x hAvx hBxu with ⟨hxu, hxv, hM⟩
    exact ⟨x, hxu, hxv, Or.inl hM⟩
  · rcases h2 x hBvx hAxu with ⟨hxu, hxv, hM⟩
    exact ⟨x, hxu, hxv, Or.inr hM⟩

/-- Reflexive directed `L`-cycle `C_L` on `ZMod L`: `u = v ∨ v = u + 1`. -/
def cycleRel (L : ℕ) : ReflRel (ZMod L) where
  rel u v := u = v ∨ v = u + 1
  refl _ := Or.inl rfl

/-- Pure-cycle matrix support: `bilateralMat A B` vanishes on every chord of `C_L`. -/
def IsPureCycleSupport {L : ℕ} (A B : ReflRel (ZMod L)) : Prop :=
  ∀ i j : ZMod L, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → bilateralMat A B i j = 0

private lemma zmod_chord_ne {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : ZMod L) {d : ℕ}
    (hd_lo : 2 ≤ d) (hd_hi : d ≤ L - 2) :
    i + (d : ZMod L) ≠ i ∧ i + (d : ZMod L) ≠ i + 1 ∧ i + (d : ZMod L) ≠ i - 1 := by
  have hd_lt : d < L := by omega
  have h1_lt : 1 < L := by omega
  have hd1_lt : d + 1 < L := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hd0 : (d : ZMod L) = 0 := by
      have := congrArg (fun x => x - i) h
      simpa using this
    have hval := congrArg ZMod.val hd0
    rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hval
    omega
  · intro h
    have hd1 : (d : ZMod L) = (1 : ZMod L) := by
      have := congrArg (fun x => x - i) h
      simpa using this
    have hval := congrArg ZMod.val hd1
    rw [ZMod.val_natCast_of_lt hd_lt, show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp,
      ZMod.val_natCast_of_lt h1_lt] at hval
    omega
  · intro h
    have hd10 : ((d + 1 : ℕ) : ZMod L) = 0 := by
      have := congrArg (fun x => x - i + 1) h
      push_cast
      simpa [add_assoc, sub_eq_add_neg] using this
    have hval := congrArg ZMod.val hd10
    rw [ZMod.val_natCast_of_lt hd1_lt, ZMod.val_zero] at hval
    omega

private lemma zmod_step_ne {L : ℕ} [NeZero L] (hL : 3 ≤ L) (k : ZMod L) :
    k + 1 ≠ k ∧ k - 1 ≠ k ∧ k + 1 ≠ k - 1 := by
  have h1_lt : 1 < L := by omega
  have h2_lt : 2 < L := by omega
  have h1_ne : (1 : ZMod L) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt h1_lt,
      ZMod.val_zero] at hval
    omega
  have h2_ne : (2 : ZMod L) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by simp, ZMod.val_natCast_of_lt h2_lt,
      ZMod.val_zero] at hval
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply h1_ne; exact add_left_cancel (a := k) (by simpa using h)
  · intro h; apply h1_ne
    calc
      (1 : ZMod L) = k - (k - 1) := by ring
      _ = k - k := by rw [h]
      _ = 0 := sub_self k
  · intro h; apply h2_ne
    have := congrArg (fun x => x - (k - 1)) h
    ring_nf at this
    exact this

private lemma zmod_chord_decomp {L : ℕ} [NeZero L] (hL : 3 ≤ L) {i j : ZMod L}
    (hji : j ≠ i) (hji1 : j ≠ i + 1) (hjim1 : j ≠ i - 1) :
    2 ≤ (j - i).val ∧ (j - i).val ≤ L - 2 ∧ j = i + ((j - i).val : ZMod L) := by
  have hlt : (j - i).val < L := ZMod.val_lt (j - i)
  have hval_eq : ((j - i).val : ZMod L) = j - i := ZMod.natCast_zmod_val (j - i)
  have hne0 : (j - i).val ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hval_eq
    exact hji (sub_eq_zero.mp hval_eq.symm)
  have hne1 : (j - i).val ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at hval_eq
    exact hji1 (eq_add_of_sub_eq' hval_eq.symm)
  have hneLm1 : (j - i).val ≠ L - 1 := by
    intro hLm1
    have hsum : (j - i) + 1 = 0 := by
      rw [← hval_eq, hLm1, show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
        Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    apply hjim1
    calc
      j = (j - i + 1) + (i - 1) := by ring
      _ = 0 + (i - 1) := by rw [hsum]
      _ = i - 1 := zero_add _
  refine ⟨by omega, by omega, ?_⟩
  rw [hval_eq]
  ring

private lemma zmod_add_L_sub_one {L : ℕ} (hL : 3 ≤ L) (k : ZMod L) :
    k + ((L - 1 : ℕ) : ZMod L) = k - 1 := by
  have hsum : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
    rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
      Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  calc
    k + ((L - 1 : ℕ) : ZMod L) = k + ((L - 1 : ℕ) : ZMod L) + 0 := (add_zero _).symm
    _ = k + (((L - 1 : ℕ) : ZMod L) + 1) - 1 := by ring
    _ = k - 1 := by rw [hsum, add_zero]

/-- **Rigid Chordless Forcing:** for every `L ≥ 3`, every oriented `A ⊇ C_L` on `ZMod L`, and
every `B` compatible with `A` satisfying `C_L ⊆ B` and `IsPureCycleSupport A B`:
`A = cycleRel L` and `∀ i j, j ≠ i - 1 → B.rel i j`. -/
theorem pureCycle_chordless_forcing {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A B : ReflRel (ZMod L)}
    (hA : Compatible A A) (hCA : RelSub (cycleRel L) A)
    (hB : Compatible A B) (hCB : RelSub (cycleRel L) B)
    (hPure : IsPureCycleSupport A B) :
    A = cycleRel L ∧ ∀ i j : ZMod L, j ≠ i - 1 → B.rel i j := by
  have hCover : ∀ d : ℕ, 1 ≤ d → d ≤ L - 2 →
      ∀ i : ZMod L, A.rel i (i + (d : ZMod L)) ∨ B.rel i (i + (d : ZMod L)) := by
    intro d
    induction d with
    | zero => intro h1; omega
    | succ d ih =>
      intro _ hd_hi i
      by_cases hd0 : d = 0
      · subst hd0
        left
        simpa using hCA i (i + 1) (Or.inr rfl)
      · have hprev := ih (by omega) (by omega) i
        have hC : (symComp A B).rel i (i + ((d + 1 : ℕ) : ZMod L)) := by
          have hstep : i + ((d + 1 : ℕ) : ZMod L) = (i + (d : ZMod L)) + 1 := by
            push_cast; ring
          rw [hstep]
          rcases hprev with hAi | hBi
          · exact Or.inl ⟨i + (d : ZMod L), hAi, hCB _ _ (Or.inr rfl)⟩
          · exact Or.inr ⟨i + (d : ZMod L), hBi, hCA _ _ (Or.inr rfl)⟩
        have ⟨hne1, hne2, hne3⟩ := zmod_chord_ne hL i (d := d + 1) (by omega) hd_hi
        have hM0 : bilateralMat A B i (i + ((d + 1 : ℕ) : ZMod L)) = 0 := hPure i _ hne1 hne2 hne3
        by_contra hneither
        push Not at hneither
        classical
        simp only [bilateralMat, hne1.symm, ↓reduceIte, hneither.1, hneither.2, hC] at hM0
        norm_num at hM0
  have hA_eq : A = cycleRel L := by
    ext i j
    constructor
    · intro hAij
      by_cases hji : j = i
      · exact Or.inl hji.symm
      · by_cases hji1 : j = i + 1
        · exact Or.inr hji1
        · by_cases hjim1 : j = i - 1
          · exfalso
            have hAji : A.rel j i := by
              rw [hjim1]
              exact hCA (i - 1) i (Or.inr (by ring))
            exact hji (hA i j hAij hAji).symm
          · exfalso
            obtain ⟨hd_lo, hd_hi, hj_eq⟩ := zmod_chord_decomp hL hji hji1 hjim1
            set d := (j - i).val
            have hrev : j + ((L - d : ℕ) : ZMod L) = i := by
              rw [hj_eq, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega),
                ZMod.natCast_self, add_zero]
            have hcov := hCover (L - d) (by omega) (by omega) j
            rw [hrev] at hcov
            rcases hcov with hAji | hBji
            · exact hji (hA i j hAij hAji).symm
            · exact hji (hB i j hAij hBji).symm
    · exact hCA i j
  refine ⟨hA_eq, fun i j hjim1 => ?_⟩
  by_cases hji : j = i
  · exact hji ▸ B.refl i
  · by_cases hji1 : j = i + 1
    · exact hCB i j (Or.inr hji1)
    · obtain ⟨hd_lo, hd_hi, hj_eq⟩ := zmod_chord_decomp hL hji hji1 hjim1
      have hcov := hCover (j - i).val (by omega) hd_hi i
      rw [← hj_eq] at hcov
      rcases hcov with hAij | hBij
      · rw [hA_eq] at hAij
        rcases hAij with h1 | h2
        · exact (hji h1.symm).elim
        · exact (hji1 h2).elim
      · exact hBij

/-- Pointwise row dominance on a pure cycle: `B(k, k + 1) → C(B)(k, k - 1)`. -/
theorem pureCycle_row_dominance {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {B : ReflRel (ZMod L)} (hPure : IsPureCycleSupport (cycleRel L) B)
    (k : ZMod L) (hBk : B.rel k (k + 1)) :
    (symComp (cycleRel L) B).rel k (k - 1) := by
  have hStep : ∀ d : ℕ, 1 ≤ d → d ≤ L - 2 → B.rel k (k + (d : ZMod L)) := by
    intro d
    induction d with
    | zero => intro h1; omega
    | succ d ih =>
      intro _ hd_hi
      by_cases hd0 : d = 0
      · subst hd0; simpa using hBk
      · have hprev : B.rel k (k + (d : ZMod L)) := ih (by omega) (by omega)
        have hstep_eq : k + ((d + 1 : ℕ) : ZMod L) = (k + (d : ZMod L)) + 1 := by
          push_cast; ring
        have hC : (symComp (cycleRel L) B).rel k (k + ((d + 1 : ℕ) : ZMod L)) := by
          rw [hstep_eq]
          exact Or.inr ⟨k + (d : ZMod L), hprev, Or.inr rfl⟩
        have ⟨hne1, hne2, hne3⟩ := zmod_chord_ne hL k (d := d + 1) (by omega) hd_hi
        have hM0 := hPure k _ hne1 hne2 hne3
        have hnA : ¬ (cycleRel L).rel k (k + ((d + 1 : ℕ) : ZMod L)) := by
          rintro (h1 | h2)
          · exact hne1 h1.symm
          · exact hne2 h2
        by_contra hnB
        classical
        simp only [bilateralMat, hne1.symm, ↓reduceIte, hnA, hnB, hC] at hM0
        norm_num at hM0
  have hLm2 : B.rel k (k + ((L - 2 : ℕ) : ZMod L)) := hStep (L - 2) (by omega) le_rfl
  have hLast : (k + ((L - 2 : ℕ) : ZMod L)) + 1 = k - 1 := by
    rw [add_assoc, show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
      show L - 2 + 1 = L - 1 by omega]
    simpa only [Nat.cast_one] using zmod_add_L_sub_one hL k
  rw [← hLast]
  exact Or.inr ⟨k + ((L - 2 : ℕ) : ZMod L), hLm2, Or.inr rfl⟩

private lemma pureCycle_bilateralRow_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A B : ReflRel (ZMod L)} (hA : Compatible A A) (hCA : RelSub (cycleRel L) A)
    (hB : Compatible A B) (hPure : IsPureCycleSupport A B) (w : ZMod L → ℝ) (k : ZMod L) :
    bilateralRow A B w k =
      (open Classical in if B.rel k (k + 1) then (1 : ℝ) else 0) * w (k + 1) -
      (open Classical in if (symComp A B).rel k (k - 1) then (1 : ℝ) else 0) * w (k - 1) := by
  classical
  have ⟨h1ne, hm1ne, h1nem1⟩ := zmod_step_ne hL k
  have hM_fwd : bilateralMat A B k (k + 1) = if B.rel k (k + 1) then (1 : ℝ) else 0 := by
    have hA1 : A.rel k (k + 1) := hCA k (k + 1) (Or.inr rfl)
    have hC1 : (symComp A B).rel k (k + 1) := Or.inl ⟨k + 1, hA1, B.refl (k + 1)⟩
    simp only [bilateralMat, h1ne.symm, ↓reduceIte, hA1, hC1]
    split_ifs <;> ring
  have hM_bwd :
      bilateralMat A B k (k - 1) = -(if (symComp A B).rel k (k - 1) then (1 : ℝ) else 0) := by
    have hArev : A.rel (k - 1) k := hCA (k - 1) k (Or.inr (by ring))
    have hnA : ¬ A.rel k (k - 1) := fun h => hm1ne (hA k (k - 1) h hArev).symm
    have hnB : ¬ B.rel k (k - 1) := fun h => hm1ne (hB (k - 1) k hArev h)
    simp only [bilateralMat, hm1ne.symm, ↓reduceIte, hnA, hnB]
    split_ifs <;> ring
  have hRest : ∀ j : ZMod L, j ∉ ({k + 1, k - 1} : Finset (ZMod L)) →
      bilateralMat A B k j * w j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases hjk : j = k
    · subst hjk; simp [bilateralMat]
    · rw [hPure k j hjk hj.1 hj.2, zero_mul]
  rw [bilateralRow, ← Finset.sum_subset (Finset.subset_univ ({k + 1, k - 1} : Finset (ZMod L)))
    (fun j _ hj => hRest j hj), Finset.sum_pair h1nem1, hM_fwd, hM_bwd]
  ring

/-- **All-`L`, All-`m` Pure-Cycle Oriented Nested Multi-Step Closure:**
For every `L ≥ 3`, every `m : ℕ`, every oriented `A ⊇ C_L` on `ZMod L`, every nested compatible
chain `B : Fin m → ReflRel (ZMod L)` with pure-cycle matrix support, every `lam ∈ Δₘ`, and every
`w ≥ 0`: there exists `k : ZMod L` with `∑ r, lam r * bilateralRow A (B r) w k ≤ 0`. -/
theorem pureCycle_oriented_nestedMultiStep {L m : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A : ReflRel (ZMod L)} {B : Fin m → ReflRel (ZMod L)}
    (hA : Compatible A A) (hCA : RelSub (cycleRel L) A)
    (hChain : IsNestedCompatChain A B)
    (hPure : ∀ r : Fin m, IsPureCycleSupport A (B r))
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r) (hlam_sum : ∑ r : Fin m, lam r = 1)
    {w : ZMod L → ℝ} (hw : ∀ k : ZMod L, 0 ≤ w k) :
    ∃ k : ZMod L, ∑ r : Fin m, lam r * bilateralRow A (B r) w k ≤ 0 := by
  classical
  let a : ZMod L → ℝ := fun k => ∑ r : Fin m, lam r * (if (B r).rel k (k + 1) then (1 : ℝ) else 0)
  let b : ZMod L → ℝ := fun k =>
    ∑ r : Fin m, lam r * (if (symComp A (B r)).rel k (k - 1) then (1 : ℝ) else 0)
  have hRow_eq : ∀ k : ZMod L,
      ∑ r : Fin m, lam r * bilateralRow A (B r) w k = a k * w (k + 1) - b k * w (k - 1) := by
    intro k
    have hEach : ∀ r : Fin m,
        lam r * bilateralRow A (B r) w k =
          lam r * (if (B r).rel k (k + 1) then (1 : ℝ) else 0) * w (k + 1) -
          lam r * (if (symComp A (B r)).rel k (k - 1) then (1 : ℝ) else 0) * w (k - 1) := by
      intro r
      rw [pureCycle_bilateralRow_eq hL hA hCA (hChain.1 r) (hPure r) w k]
      ring
    simp_rw [hEach, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have ha_nn : ∀ k : ZMod L, 0 ≤ a k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hlam r) (by split_ifs <;> norm_num)
  have hb_nn : ∀ k : ZMod L, 0 ≤ b k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hlam r) (by split_ifs <;> norm_num)
  by_cases ha0 : ∃ k : ZMod L, a k = 0
  · rcases ha0 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hRow_eq k, hk, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (hb_nn k) (hw (k - 1)))
  · push Not at ha0
    have ha_pos : ∀ k : ZMod L, 0 < a k := fun k => lt_of_le_of_ne (ha_nn k) (Ne.symm (ha0 k))
    let S : Finset (Fin m) := Finset.univ.filter fun r => 0 < lam r
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      have hAll0 : ∀ r : Fin m, lam r = 0 := by
        intro r
        have hnot : r ∉ S := fun h => hEmp ⟨r, h⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hlam r)
      have h0 : ∑ r : Fin m, lam r = 0 := Finset.sum_eq_zero fun r _ => hAll0 r
      linarith
    let rMax : Fin m := S.max' hS_ne
    have hCBmax : RelSub (cycleRel L) (B rMax) := by
      rintro k j (rfl | rfl)
      · exact (B rMax).refl k
      · have hpos := ha_pos k
        have hex : ∃ r : Fin m, 0 < lam r ∧ (B r).rel k (k + 1) := by
          by_contra hnone
          push Not at hnone
          have hzero : a k = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            rcases (hlam r).eq_or_lt with h0 | hlt
            · rw [← h0, zero_mul]
            · simp [hnone r hlt]
          linarith
        rcases hex with ⟨r, hr_pos, hBr⟩
        have hr_le : r ≤ rMax :=
          Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_pos⟩)
        exact hChain.2 r rMax hr_le k (k + 1) hBr
    have hA_eq : A = cycleRel L :=
      (pureCycle_chordless_forcing hL hA hCA (hChain.1 rMax) hCBmax (hPure rMax)).1
    have hab : ∀ k : ZMod L, a k ≤ b k := by
      intro k
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hlam r)
      by_cases hBr : (B r).rel k (k + 1)
      · have hCr : (symComp A (B r)).rel k (k - 1) := by
          rw [hA_eq]
          exact pureCycle_row_dominance hL (hA_eq ▸ hPure r) k hBr
        simp [hBr, hCr]
      · simp only [hBr, ↓reduceIte]
        split_ifs <;> norm_num
    have hb_pos : ∀ k : ZMod L, 0 < b k := fun k => lt_of_lt_of_le (ha_pos k) (hab k)
    have hDual : ∑ k : ZMod L, (b k)⁻¹ * (a k * w (k + 1) - b k * w (k - 1)) ≤ 0 := by
      have hterm : ∀ k : ZMod L,
          (b k)⁻¹ * (a k * w (k + 1) - b k * w (k - 1)) ≤ w (k + 1) - w (k - 1) := by
        intro k
        have hbk : b k ≠ 0 := (hb_pos k).ne'
        have hratio : (b k)⁻¹ * a k ≤ 1 := by
          calc
            (b k)⁻¹ * a k ≤ (b k)⁻¹ * b k :=
              mul_le_mul_of_nonneg_left (hab k) (inv_nonneg.mpr (hb_pos k).le)
            _ = 1 := inv_mul_cancel₀ hbk
        have hmul1 : (b k)⁻¹ * a k * w (k + 1) ≤ w (k + 1) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (hw (k + 1))
        have hEq : (b k)⁻¹ * (a k * w (k + 1) - b k * w (k - 1)) =
            (b k)⁻¹ * a k * w (k + 1) - w (k - 1) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hbk, one_mul]
        linarith
      have hShift : ∑ k : ZMod L, w (k + 1) = ∑ k : ZMod L, w (k - 1) := by
        have h1 : ∑ k : ZMod L, w (k + 1) = ∑ k : ZMod L, w k :=
          Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) w
        have h2 : ∑ k : ZMod L, w (k - 1) = ∑ k : ZMod L, w k :=
          Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) w
        rw [h1, h2]
      calc
        ∑ k : ZMod L, (b k)⁻¹ * (a k * w (k + 1) - b k * w (k - 1))
          ≤ ∑ k : ZMod L, (w (k + 1) - w (k - 1)) := Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k : ZMod L, w (k + 1)) - ∑ k : ZMod L, w (k - 1) := Finset.sum_sub_distrib _ _
        _ = 0 := sub_eq_zero.mpr hShift
    by_contra hAllPos
    push Not at hAllPos
    have hSumPos : 0 < ∑ k : ZMod L, (b k)⁻¹ * (a k * w (k + 1) - b k * w (k - 1)) := by
      refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
      rw [← hRow_eq k]
      exact mul_pos (inv_pos.mpr (hb_pos k)) (hAllPos k)
    linarith

end OrientedPureCycle

section ExactCirculationAndHighGirth

/-- **Exact Circulation Cancellation Identity:**
For ANY finite reflexive `A`, ANY compatible `B`, ANY circulation `c : V → V → ℝ` supported on `A°`
with flow conservation `∑ v, c u v = ∑ v, c v u` and marginals `p u = ∑ v, c u v`, and ANY
`w : V → ℝ`:
`∑ u, p u * bilateralRow A B w u = ∑ u, ∑ v, c u v * (w(B°(v) ∩ A°(u)) - w((C(B) \ A)(u) \ B°(v)))`. -/
theorem exact_circulation_cancellation_identity {V : Type*} [Fintype V] [DecidableEq V]
    {A B : ReflRel V} (hCompat : Compatible A B)
    (c : V → V → ℝ)
    (hc_supp : ∀ u v : V, c u v ≠ 0 → u ≠ v ∧ A.rel u v)
    (hc_bal : ∀ u : V, ∑ v : V, c u v = ∑ v : V, c v u)
    (w : V → ℝ) :
    let p : V → ℝ := fun u => ∑ v : V, c u v
    let negSet : V → Finset V := fun u =>
      open Classical in Finset.univ.filter fun k => (symComp A B).rel u k ∧ ¬ A.rel u k
    ∑ u : V, p u * bilateralRow A B w u =
      ∑ u : V, ∑ v : V, c u v *
        ((∑ j ∈ strictOut B v ∩ strictOut A u, w j) -
         ∑ k ∈ negSet u \ strictOut B v, w k) := by
  classical
  let p : V → ℝ := fun u => ∑ v : V, c u v
  let negSet : V → Finset V := fun u =>
    Finset.univ.filter fun k => (symComp A B).rel u k ∧ ¬ A.rel u k
  have hExpand :
      ∑ u : V, p u * bilateralRow A B w u =
        ∑ u : V, ∑ v : V, c u v * ((∑ j ∈ strictOut B v, w j) - ∑ k ∈ negSet u, w k) := by
    have h1 :
        ∑ u : V, p u * (∑ j ∈ strictOut B u, w j) =
          ∑ u : V, ∑ v : V, c u v * (∑ j ∈ strictOut B v, w j) := by
      calc
        ∑ u : V, p u * (∑ j ∈ strictOut B u, w j)
          = ∑ v : V, (∑ u : V, c u v) * (∑ j ∈ strictOut B v, w j) :=
              Finset.sum_congr rfl fun v _ => by rw [show p v = ∑ u : V, c u v from hc_bal v]
        _ = ∑ v : V, ∑ u : V, c u v * (∑ j ∈ strictOut B v, w j) :=
              Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
        _ = ∑ u : V, ∑ v : V, c u v * (∑ j ∈ strictOut B v, w j) := Finset.sum_comm
    have h2 :
        ∑ u : V, p u * (∑ k ∈ negSet u, w k) =
          ∑ u : V, ∑ v : V, c u v * (∑ k ∈ negSet u, w k) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    have hSplitRow :
        ∑ u : V, p u * bilateralRow A B w u =
          (∑ u : V, p u * (∑ j ∈ strictOut B u, w j)) -
            ∑ u : V, p u * (∑ k ∈ negSet u, w k) := by
      simp_rw [bilateralRow_eq_strictOut_sub_symCompDiff, mul_sub, Finset.sum_sub_distrib]
      congr 1
    calc
      ∑ u : V, p u * bilateralRow A B w u
        = (∑ u : V, p u * (∑ j ∈ strictOut B u, w j)) -
            ∑ u : V, p u * (∑ k ∈ negSet u, w k) := hSplitRow
      _ = (∑ u : V, ∑ v : V, c u v * (∑ j ∈ strictOut B v, w j)) -
            ∑ u : V, ∑ v : V, c u v * (∑ k ∈ negSet u, w k) := by rw [h1, h2]
      _ = ∑ u : V, ∑ v : V, c u v * ((∑ j ∈ strictOut B v, w j) - ∑ k ∈ negSet u, w k) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
  dsimp only
  rw [hExpand]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hc0 : c u v = 0
  · simp [hc0]
  · obtain ⟨huv, hAuv⟩ := hc_supp u v hc0
    congr 1
    have hPartB : strictOut B v = (strictOut B v ∩ strictOut A u) ∪ (strictOut B v ∩ negSet u) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_inter, mem_strictOut, negSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjv, hBvj⟩
        have hju : j ≠ u := by
          rintro rfl
          exact huv (hCompat j v hAuv hBvj)
        have hCuj : (symComp A B).rel u j := Or.inl ⟨v, hAuv, hBvj⟩
        by_cases hAuj : A.rel u j
        · exact Or.inl ⟨⟨hjv, hBvj⟩, hju, hAuj⟩
        · exact Or.inr ⟨⟨hjv, hBvj⟩, hCuj, hAuj⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hDisjB : Disjoint (strictOut B v ∩ strictOut A u) (strictOut B v ∩ negSet u) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hAuj : A.rel u j := (mem_strictOut.mp (Finset.mem_inter.mp h1).2).2
      have hnAuj : ¬ A.rel u j := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.2
      exact hnAuj hAuj
    have hSumB :
        ∑ j ∈ strictOut B v, w j =
          (∑ j ∈ strictOut B v ∩ strictOut A u, w j) + ∑ j ∈ strictOut B v ∩ negSet u, w j := by
      conv_lhs => rw [hPartB]
      exact Finset.sum_union hDisjB
    have hPartN : negSet u = (negSet u \ strictOut B v) ∪ (strictOut B v ∩ negSet u) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hDisjN : Disjoint (negSet u \ strictOut B v) (strictOut B v ∩ negSet u) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hSumN :
        ∑ k ∈ negSet u, w k =
          (∑ k ∈ negSet u \ strictOut B v, w k) + ∑ k ∈ strictOut B v ∩ negSet u, w k := by
      conv_lhs => rw [hPartN]
      exact Finset.sum_union hDisjN
    have hEqNeg :
        (Finset.univ.filter fun k => (symComp A B).rel u k ∧ ¬ A.rel u k) \ strictOut B v =
          negSet u \ strictOut B v := by
      ext k; simp [negSet]
    rw [hEqNeg]
    linarith

/-- Underlying simple undirected adjacency of a reflexive relation `A`. -/
def undirAdj {V : Type*} (A : ReflRel V) (u v : V) : Prop :=
  u ≠ v ∧ (A.rel u v ∨ A.rel v u)

/-- A reflexive relation `A` has undirected girth at least `g` if its underlying simple undirected
graph contains no simple cycle of length `L` with `3 ≤ L < g`. -/
def HasUndirectedGirthAtLeast {V : Type*} (A : ReflRel V) (g : ℕ) : Prop :=
  ∀ (L : ℕ) (_ : NeZero L), 3 ≤ L → L < g →
    ¬ ∃ c : Fin L → V, Function.Injective c ∧ ∀ t : Fin L, undirAdj A (c t) (c (t + 1))

private lemma relPow_iff_exists_walk {V : Type*} (A : ReflRel V) : ∀ (k : ℕ) (u v : V),
    (relPow A k).rel u v ↔
      ∃ f : Fin (k + 1) → V, f 0 = u ∧ f ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ i : Fin k, A.rel (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
  | 0, u, v => by
    constructor
    · intro h
      refine ⟨fun _ => u, rfl, h, fun i => Fin.elim0 i⟩
    · rintro ⟨f, h0, h1, _⟩
      exact h0.symm.trans h1
  | k + 1, u, v => by
    constructor
    · rintro ⟨x, hux, hxv⟩
      obtain ⟨f, h0, hk, hstep⟩ := (relPow_iff_exists_walk A k u x).mp hux
      let f' : Fin (k + 2) → V := fun i => if h : i.1 < k + 1 then f ⟨i.1, h⟩ else v
      refine ⟨f', ?_, ?_, ?_⟩
      · simp [f', h0]
      · simp [f']
      · intro i
        by_cases hi : i.1 < k
        · have hi1 : i.1 + 1 < k + 1 := by omega
          have hi0 : i.1 < k + 1 := by omega
          simp only [f', hi0, hi1, ↓reduceDIte]
          exact hstep ⟨i.1, hi⟩
        · have hik : i.1 = k := by omega
          have hi0 : i.1 < k + 1 := by omega
          have hnot : ¬ (i.1 + 1 < k + 1) := by omega
          simp only [f', hi0, hnot, ↓reduceDIte]
          have hfk : f ⟨i.1, hi0⟩ = x := by
            convert hk using 2; exact Fin.ext hik
          rw [hfk]
          exact hxv
    · rintro ⟨f, h0, hlast, hstep⟩
      refine ⟨f ⟨k, by omega⟩, ?_, ?_⟩
      · rw [relPow_iff_exists_walk A k u (f ⟨k, by omega⟩)]
        refine ⟨fun i => f ⟨i.1, by omega⟩, h0, rfl, fun i => hstep ⟨i.1, by omega⟩⟩
      · simpa only [hlast] using hstep ⟨k, Nat.lt_succ_self k⟩

private lemma relPow_min_exists_injective_walk {V : Type*} {A : ReflRel V} {u v : V} {k : ℕ}
    (hk : (relPow A k).rel u v) (hmin : ∀ m : ℕ, m < k → ¬ (relPow A m).rel u v) :
    ∃ f : Fin (k + 1) → V, f 0 = u ∧ f ⟨k, Nat.lt_succ_self k⟩ = v ∧
      Function.Injective f ∧
      ∀ i : Fin k, A.rel (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨f, h0, hlast, hstep⟩ := (relPow_iff_exists_walk A k u v).mp hk
  refine ⟨f, h0, hlast, ?_, hstep⟩
  intro a b hab
  by_contra hne
  have hord : ∃ p q : Fin (k + 1), p.1 < q.1 ∧ f p = f q := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  rcases hord with ⟨p, q, hpq, hfpq⟩
  let m : ℕ := k - (q.1 - p.1)
  have hm_lt : m < k := by omega
  apply hmin m hm_lt
  rw [relPow_iff_exists_walk A m u v]
  let g : Fin (m + 1) → V := fun i =>
    if h : i.1 ≤ p.1 then f ⟨i.1, by omega⟩ else f ⟨i.1 + (q.1 - p.1), by omega⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g, h0]
  · by_cases hmp : m ≤ p.1
    · have hqk : q.1 = k := by omega
      have hmp_eq : m = p.1 := by omega
      simp only [g, hmp, ↓reduceDIte]
      have hfp : f ⟨m, by omega⟩ = f p := congrArg f (Fin.ext hmp_eq)
      have hfq : f q = f ⟨k, Nat.lt_succ_self k⟩ := congrArg f (Fin.ext hqk)
      rw [hfp, hfpq, hfq, hlast]
    · simp only [g, hmp, ↓reduceDIte]
      have hm_add : m + (q.1 - p.1) = k := by omega
      convert hlast using 2
      exact Fin.ext hm_add
  · intro i
    by_cases h1 : i.1 + 1 ≤ p.1
    · have h0' : i.1 ≤ p.1 := by omega
      simp only [g, h0', h1, ↓reduceDIte]
      exact hstep ⟨i.1, by omega⟩
    · by_cases h0' : i.1 ≤ p.1
      · have hip : i.1 = p.1 := by omega
        simp only [g, h0', h1, ↓reduceDIte]
        have hfp : f ⟨i.1, by omega⟩ = f p := congrArg f (Fin.ext hip)
        rw [hfp, hfpq]
        have hnext : i.1 + 1 + (q.1 - p.1) = q.1 + 1 := by omega
        convert hstep ⟨q.1, by omega⟩ using 2
        exact Fin.ext hnext
      · simp only [g, h0', h1, ↓reduceDIte]
        have hnext : i.1 + 1 + (q.1 - p.1) = (i.1 + (q.1 - p.1)) + 1 := by omega
        convert hstep ⟨i.1 + (q.1 - p.1), by omega⟩ using 2
        exact Fin.ext hnext

private lemma fin_succ_val_of_lt {L : ℕ} [NeZero L] (t : Fin L) (ht : t.1 + 1 < L) :
    (t + 1).1 = t.1 + 1 := by
  have hL2 : 1 < L := by omega
  change (t.1 + 1 % L) % L = t.1 + 1
  rw [Nat.mod_eq_of_lt hL2, Nat.mod_eq_of_lt ht]

private lemma fin_succ_eq_zero_of_last {L : ℕ} [NeZero L] (t : Fin L) (ht : t.1 + 1 = L) :
    t + 1 = 0 := by
  apply Fin.ext
  change (t.1 + 1 % L) % L = 0
  by_cases hL1 : L = 1
  · have := Nat.mod_lt (t.1 + 1 % L) (Nat.pos_of_ne_zero (NeZero.ne L)); omega
  · have hL2 : 1 < L := by omega
    rw [Nat.mod_eq_of_lt hL2, ht, Nat.mod_self]

private lemma undirectedGirth_ge_q_add_two_noShortReturn {V : Type*} {A : ReflRel V}
    {q : ℕ} (hq : 2 ≤ q) (hA : Compatible A A) (hUG : HasUndirectedGirthAtLeast A (q + 2)) :
    NoShortReturn q A := by
  classical
  intro u v hAuv hAqvu
  by_contra huv
  have hex : ∃ m : ℕ, (relPow A m).rel v u := ⟨q - 1, hAqvu⟩
  let k : ℕ := Nat.find hex
  have hk_rel : (relPow A k).rel v u := Nat.find_spec hex
  have hk_le : k ≤ q - 1 := Nat.find_min' hex hAqvu
  have hk_min : ∀ m : ℕ, m < k → ¬ (relPow A m).rel v u := fun m hm => Nat.find_min hex hm
  have hk_ne0 : k ≠ 0 := by
    intro h0; rw [h0, relPow_zero] at hk_rel; exact huv hk_rel.symm
  have hk_ne1 : k ≠ 1 := by
    intro h1; rw [h1, relPow_one] at hk_rel; exact huv (hA u v hAuv hk_rel)
  obtain ⟨f, hf0, hfk, hf_inj, hf_step⟩ := relPow_min_exists_injective_walk hk_rel hk_min
  have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
  apply hUG (k + 1) inferInstance (by omega) (by omega)
  refine ⟨f, hf_inj, fun t => ?_⟩
  by_cases hlast : t.1 + 1 < k + 1
  · have hval := fin_succ_val_of_lt t hlast
    have hne : f t ≠ f (t + 1) := fun h => by
      have := congrArg Fin.val (hf_inj h)
      omega
    refine ⟨hne, Or.inl ?_⟩
    have ht1 : (t + 1) = ⟨t.1 + 1, hlast⟩ := Fin.ext hval
    rw [ht1]
    exact hf_step ⟨t.1, by omega⟩
  · have htk : t.1 = k := by omega
    have ht_eq : t = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext htk
    have hsucc0 : t + 1 = 0 := fin_succ_eq_zero_of_last t (by omega)
    rw [hsucc0, ht_eq, hfk, hf0]
    exact ⟨huv, Or.inl hAuv⟩

/-- **Shortcut-Free Circulation Simultaneous All-`m` Closure:**
If `c ≥ 0` is a nonzero circulation on `A°` and `B_max` is compatible with `A` satisfying
`A°(u) ∩ B_max°(v) = ∅` on every arc `(u, v) ∈ supp(c)`, then the single weight-independent
marginal `p u = ∑ v, c u v` certifies `∑ u, p u * bilateralRow A B w u ≤ 0` simultaneously for
every `B ⊆ B_max` and every `w ≥ 0`, closing nested multi-step duality below `B_max` for all `m`. -/
theorem shortcutFree_circulation_nestedMultiStep {V : Type*} [Fintype V]
    {A B_max : ReflRel V} (hCompat : Compatible A B_max)
    (c : V → V → ℝ)
    (hc_nn : ∀ u v : V, 0 ≤ c u v)
    (hc_supp : ∀ u v : V, c u v ≠ 0 → u ≠ v ∧ A.rel u v)
    (hc_bal : ∀ u : V, ∑ v : V, c u v = ∑ v : V, c v u)
    (hc_pos : ∃ u v : V, 0 < c u v)
    (hSF : ∀ u v : V, c u v ≠ 0 → Disjoint (strictOut A u) (strictOut B_max v))
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    let p : V → ℝ := fun u => ∑ v : V, c u v
    (∀ u : V, 0 ≤ p u) ∧ (0 < ∑ u : V, p u) ∧
    (∀ B : ReflRel V, RelSub B B_max → ∑ u : V, p u * bilateralRow A B w u ≤ 0) ∧
    (∀ (m : ℕ) (B : Fin m → ReflRel V) (lam : Fin m → ℝ),
      (∀ r : Fin m, RelSub (B r) B_max) → (∀ r : Fin m, 0 ≤ lam r) →
      ∃ i : V, ∑ r : Fin m, lam r * bilateralRow A (B r) w i ≤ 0) := by
  classical
  let p : V → ℝ := fun u => ∑ v : V, c u v
  have hp_nn : ∀ u : V, 0 ≤ p u := fun u => Finset.sum_nonneg fun v _ => hc_nn u v
  have hp_pos : 0 < ∑ u : V, p u := by
    rcases hc_pos with ⟨u₀, v₀, hpos⟩
    refine Finset.sum_pos' (fun u _ => hp_nn u) ⟨u₀, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun v _ => hc_nn u₀ v) ⟨v₀, Finset.mem_univ _, hpos⟩
  have hEach : ∀ B : ReflRel V, RelSub B B_max → ∑ u : V, p u * bilateralRow A B w u ≤ 0 := by
    intro B hBBmax
    have hCB : Compatible A B := compatible_mono (relSub_refl A) hBBmax hCompat
    rw [exact_circulation_cancellation_identity hCB c hc_supp hc_bal w]
    refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v _ => ?_
    by_cases hc0 : c u v = 0
    · simp [hc0]
    · have hdisj : Disjoint (strictOut B v) (strictOut A u) :=
        Disjoint.mono_left (strictOut_mono hBBmax v) (hSF u v hc0).symm
      have hinter : strictOut B v ∩ strictOut A u = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      rw [hinter, Finset.sum_empty, zero_sub, mul_neg]
      exact neg_nonpos.mpr (mul_nonneg (hc_nn u v) (Finset.sum_nonneg fun k _ => hw k))
  refine ⟨hp_nn, hp_pos, hEach, fun m B lam hB hlam => ?_⟩
  have hSum_le : ∑ u : V, p u * (∑ r : Fin m, lam r * bilateralRow A (B r) w u) ≤ 0 := by
    have hswap :
        ∑ u : V, p u * (∑ r : Fin m, lam r * bilateralRow A (B r) w u) =
          ∑ r : Fin m, lam r * ∑ u : V, p u * bilateralRow A (B r) w u := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap]
    exact Finset.sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hlam r) (hEach (B r) (hB r))
  by_contra hAllPos
  push Not at hAllPos
  have hSumPos : 0 < ∑ u : V, p u * (∑ r : Fin m, lam r * bilateralRow A (B r) w u) := by
    have hex_p : ∃ u : V, 0 < p u := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ u : V, p u = 0 :=
        Finset.sum_eq_zero fun u _ => le_antisymm (hnone u) (hp_nn u)
      linarith
    rcases hex_p with ⟨u₀, hu₀⟩
    exact Finset.sum_pos' (fun u _ => mul_nonneg (hp_nn u) (hAllPos u).le)
      ⟨u₀, Finset.mem_univ _, mul_pos hu₀ (hAllPos u₀)⟩
  linarith

private lemma bilateralRow_relPow_eq_shell_sub {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) (k : ℕ) (i : V) :
    bilateralRow A (relPow A (k + 1)) w i =
      (∑ j ∈ shell A 1 i, w j) - ∑ j ∈ shell A (k + 2) i, w j := by
  classical
  rw [bilateralRow_eq_strictOut_sub_symCompDiff, symComp_relPow, shell_one_eq_strictOut]
  have hdec1 :
      ∑ u ∈ strictOut (relPow A (k + 2)) i, w u =
        (∑ j ∈ strictOut A i, w j) +
          ∑ j ∈ Finset.univ.filter (fun j => (relPow A (k + 2)).rel i j ∧ ¬ A.rel i j), w j := by
    simp only [strictOut, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hA : A.rel i u
    · have hreach : (relPow A (k + 2)).rel i u := by
        have h1 : (relPow A 1).rel i u := by rwa [relPow_one]
        exact relPow_mono_of_le A (by omega) i u h1
      by_cases hui : u ≠ i <;> simp [hA, hreach, hui]
    · have hui : u ≠ i := fun h => hA (h ▸ A.refl i)
      by_cases hreach : (relPow A (k + 2)).rel i u <;> simp [hA, hreach, hui]
  have hdec2 :
      ∑ u ∈ strictOut (relPow A (k + 2)) i, w u =
        (∑ j ∈ strictOut (relPow A (k + 1)) i, w j) + ∑ j ∈ shell A (k + 2) i, w j := by
    simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : (relPow A (k + 1)).rel i u
    · have h2 : (relPow A (k + 2)).rel i u := relPow_mono_succ A (k + 1) i u h1
      by_cases hui : u ≠ i <;> simp [h1, h2, hui]
    · have hui : u ≠ i := fun h => h1 (h ▸ (relPow A (k + 1)).refl i)
      by_cases h2 : (relPow A (k + 2)).rel i u <;> simp [h1, h2, hui]
  linarith

private noncomputable def cycleCirc {V : Type*} {L : ℕ} [NeZero L]
    (cyc : Fin L → V) (u v : V) : ℝ :=
  open Classical in
  ∑ t : Fin L, if cyc t = u ∧ cyc (t + 1) = v then (1 : ℝ) else 0

private lemma cycleCirc_props {V : Type*} [Fintype V] {L : ℕ} [NeZero L]
    {A : ReflRel V} {cyc : Fin L → V}
    (hcyc : ∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1))) :
    (∀ u v : V, 0 ≤ cycleCirc cyc u v) ∧
    (∀ u v : V, cycleCirc cyc u v ≠ 0 → ∃ t : Fin L, cyc t = u ∧ cyc (t + 1) = v) ∧
    (∀ u v : V, cycleCirc cyc u v ≠ 0 → u ≠ v ∧ A.rel u v) ∧
    (∀ u : V, ∑ v : V, cycleCirc cyc u v = ∑ v : V, cycleCirc cyc v u) ∧
    (∃ u v : V, 0 < cycleCirc cyc u v) := by
  classical
  have hnn : ∀ u v : V, 0 ≤ cycleCirc cyc u v := fun u v =>
    Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
  have hmem : ∀ u v : V, cycleCirc cyc u v ≠ 0 → ∃ t : Fin L, cyc t = u ∧ cyc (t + 1) = v := by
    intro u v hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Finset.sum_eq_zero fun t _ => ?_
    have : ¬ (cyc t = u ∧ cyc (t + 1) = v) := fun h => hnone t h.1 h.2
    simp [this]
  have hsupp : ∀ u v : V, cycleCirc cyc u v ≠ 0 → u ≠ v ∧ A.rel u v := by
    intro u v hne
    rcases hmem u v hne with ⟨t, rfl, rfl⟩
    exact hcyc t
  have hbal : ∀ u : V, ∑ v : V, cycleCirc cyc u v = ∑ v : V, cycleCirc cyc v u := by
    intro u
    have hL : ∑ v : V, cycleCirc cyc u v = ∑ t : Fin L, if cyc t = u then (1 : ℝ) else 0 := by
      simp only [cycleCirc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : cyc t = u <;> simp [ht]
    have hR : ∑ v : V, cycleCirc cyc v u =
        ∑ t : Fin L, if cyc (t + 1) = u then (1 : ℝ) else 0 := by
      simp only [cycleCirc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : cyc (t + 1) = u <;> simp [ht]
    rw [hL, hR]
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin L))
      (fun t => if cyc t = u then (1 : ℝ) else 0)).symm
  have hpos : ∃ u v : V, 0 < cycleCirc cyc u v := by
    refine ⟨cyc 0, cyc (0 + 1), ?_⟩
    refine Finset.sum_pos' (fun t _ => by split_ifs <;> norm_num) ⟨0, Finset.mem_univ _, by simp⟩
  exact ⟨hnn, hmem, hsupp, hbal, hpos⟩

/-- A reflexive relation `A` is acyclic if it contains no nonempty closed strict directed walk. -/
def IsAcyclic {V : Type*} (A : ReflRel V) : Prop :=
  ¬ ∃ (L : ℕ) (_ : NeZero L) (cyc : Fin L → V),
      ∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1))

private lemma exists_sink_or_directed_cycle {V : Type*} [Fintype V] [Nonempty V] (A : ReflRel V) :
    (∃ s : V, strictOut A s = ∅) ∨
    ∃ (L : ℕ) (_ : NeZero L) (cyc : Fin L → V),
      ∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1)) := by
  by_cases hSink : ∃ s : V, strictOut A s = ∅
  · exact Or.inl hSink
  · right
    push Not at hSink
    have hstep : ∀ x : V, ∃ y : V, y ≠ x ∧ A.rel x y := by
      intro x
      obtain ⟨y, hy⟩ := hSink x
      exact ⟨y, mem_strictOut.mp hy⟩
    choose f hfne hfrel using hstep
    obtain ⟨x₀⟩ := ‹Nonempty V›
    let seq : Fin (Fintype.card V + 1) → V := fun i => f^[i.1] x₀
    have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self _
    obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
    have hex : ∃ a b : ℕ, a < b ∧ f^[a] x₀ = f^[b] x₀ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact ⟨i.1, j.1, h, hseq⟩
      · exact ⟨j.1, i.1, h, hseq.symm⟩
    rcases hex with ⟨a, b, hab, hfab⟩
    let L : ℕ := b - a
    have hL_pos : 0 < L := Nat.sub_pos_of_lt hab
    have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
    let cyc : Fin L → V := fun t => f^[a + t.1] x₀
    refine ⟨L, inferInstance, cyc, fun t => ?_⟩
    have hnext : f^[a + (t + 1).1] x₀ = f (f^[a + t.1] x₀) := by
      by_cases hlast : t.1 + 1 < L
      · have hval : (t + 1).1 = t.1 + 1 := by
          change (t.1 + 1 % L) % L = t.1 + 1
          have hL2 : 1 < L := by omega
          rw [Nat.mod_eq_of_lt hL2, Nat.mod_eq_of_lt hlast]
        rw [hval, ← Nat.add_assoc, Function.iterate_succ_apply']
      · have htval : t.1 + 1 = L := by omega
        have hval : (t + 1).1 = 0 := by
          change (t.1 + 1 % L) % L = 0
          by_cases hL1 : L = 1
          · have := Nat.mod_lt (t.1 + 1 % L) hL_pos; omega
          · have hL2 : 1 < L := by omega
            rw [Nat.mod_eq_of_lt hL2, htval, Nat.mod_self]
        rw [hval, Nat.add_zero, hfab]
        have habL : b = a + t.1 + 1 := by omega
        rw [habL, Function.iterate_succ_apply']
    change f^[a + t.1] x₀ ≠ f^[a + (t + 1).1] x₀ ∧ A.rel (f^[a + t.1] x₀) (f^[a + (t + 1).1] x₀)
    rw [hnext]
    exact ⟨(hfne _).symm, hfrel _⟩

/-- **All-`q` Shortcut-Free / Acyclic Real-Weighted Expansion (`shortcutFree_or_acyclic_qStepExpansion`):**
For EVERY `q ≥ 2`, EVERY finite nonempty reflexive `A` satisfying `NoShortReturn q A` that is
either acyclic OR admits a directed cycle whose arcs are shortcut-free up to `A^{q - 1}`, and
EVERY nonnegative weight `w ≥ 0`:
1. Simplex-weighted shell expansion holds for every `α ∈ Δ_{q - 1}`;
2. Uniform `q`-step shell, `q`-ball, and global degree expansion hold simultaneously at a single
   vertex `i`. -/
theorem shortcutFree_or_acyclic_qStepExpansion {V : Type*} [Fintype V] [Nonempty V]
    {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hns : NoShortReturn q A)
    (hHyp : IsAcyclic A ∨
      ∃ (L : ℕ) (_ : NeZero L) (cyc : Fin L → V),
        (∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1))) ∧
        (∀ t : Fin L, Disjoint (strictOut A (cyc t)) (strictOut (relPow A (q - 1)) (cyc (t + 1)))))
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    (∀ α : Fin (q - 1) → ℝ, (∀ r, 0 ≤ α r) → (∑ r, α r = 1) →
      ∃ i : V, (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
    (∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u ∈ strictOut (relPow A q) i, w u) ∧
      (w i + (q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u : V, w u)) := by
  classical
  have hSimplex :
      ∀ α : Fin (q - 1) → ℝ, (∀ r, 0 ≤ α r) → (∑ r, α r = 1) →
        ∃ i : V, (∑ j ∈ shell A 1 i, w j) ≤
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
    intro α hα hα_sum
    rcases hHyp with hAcyc | ⟨L, hL_nz, cyc, hcyc, hSF⟩
    · rcases exists_sink_or_directed_cycle A with ⟨s, hs⟩ | hCyc
      · refine ⟨s, ?_⟩
        rw [shell_one_eq_strictOut, hs, Finset.sum_empty]
        exact Finset.sum_nonneg fun r _ =>
          mul_nonneg (hα r) (Finset.sum_nonneg fun k _ => hw k)
      · exact (hAcyc hCyc).elim
    · have ⟨hnn, hmem, hsupp, hbal, hpos⟩ := cycleCirc_props hcyc
      have hSFc : ∀ u v : V, cycleCirc cyc u v ≠ 0 →
          Disjoint (strictOut A u) (strictOut (relPow A (q - 1)) v) := by
        intro u v hne
        rcases hmem u v hne with ⟨t, rfl, rfl⟩
        exact hSF t
      have hBsub : ∀ r : Fin (q - 1), RelSub (relPow A (r.1 + 1)) (relPow A (q - 1)) := fun r =>
        relPow_mono_of_le A (by omega)
      obtain ⟨i, hi⟩ := (shortcutFree_circulation_nestedMultiStep hns (cycleCirc cyc)
        hnn hsupp hbal hpos hSFc hw).2.2.2 (q - 1) (fun r => relPow A (r.1 + 1)) α hBsub hα
      refine ⟨i, ?_⟩
      have hEq :
          ∑ r : Fin (q - 1), α r * bilateralRow A (relPow A (r.1 + 1)) w i =
            (∑ j ∈ shell A 1 i, w j) -
              ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
        simp_rw [bilateralRow_relPow_eq_shell_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hα_sum, one_mul]
      linarith
  refine ⟨hSimplex, ?_⟩
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := hqm1_pos.ne'
  let α : Fin (q - 1) → ℝ := fun _ => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
  have hα_nn : ∀ r : Fin (q - 1), 0 ≤ α r := fun _ => by positivity
  have hα_sum : ∑ r : Fin (q - 1), α r = 1 := by simp [α, Fintype.card_fin, hqm1_ne]
  obtain ⟨i, hi⟩ := hSimplex α hα_nn hα_sum
  have hShell :
      ((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k := by
    rw [show ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k =
        (1 / ((q - 1 : ℕ) : ℝ)) * ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k by
      rw [Finset.mul_sum]] at hi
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
    exact Finset.mem_erase.mpr ⟨(mem_strictOut.mp hu).1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hShell, hBall, ?_⟩
  linarith

private lemma undirectedGirth_ge_q_add_two_shortcutFree {V : Type*} [Fintype V]
    {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hA : Compatible A A) (hUG : HasUndirectedGirthAtLeast A (q + 2))
    {u v : V} (huv : u ≠ v) (hAuv : A.rel u v) :
    Disjoint (strictOut A u) (strictOut (relPow A (q - 1)) v) := by
  classical
  have hDG := undirectedGirth_ge_q_add_two_noShortReturn hq hA hUG
  rw [Finset.disjoint_left]
  intro y hyu hyv
  rcases mem_strictOut.mp hyu with ⟨hyu_ne, hAuy⟩
  rcases mem_strictOut.mp hyv with ⟨hyv_ne, hAqvy⟩
  have hex : ∃ m : ℕ, (relPow A m).rel v y := ⟨q - 1, hAqvy⟩
  let k : ℕ := Nat.find hex
  have hk_rel : (relPow A k).rel v y := Nat.find_spec hex
  have hk_le : k ≤ q - 1 := Nat.find_min' hex hAqvy
  have hk_min : ∀ m : ℕ, m < k → ¬ (relPow A m).rel v y := fun m hm => Nat.find_min hex hm
  have hk_ne0 : k ≠ 0 := by
    intro h0; rw [h0, relPow_zero] at hk_rel; exact hyv_ne hk_rel.symm
  obtain ⟨f, hf0, hfk, hf_inj, hf_step⟩ := relPow_min_exists_injective_walk hk_rel hk_min
  have hf_ne_u : ∀ i : Fin (k + 1), f i ≠ u := by
    intro i hfi
    have hvi : (relPow A i.1).rel v u := by
      rw [relPow_iff_exists_walk A i.1 v u]
      exact ⟨fun j => f ⟨j.1, by omega⟩, hf0, hfi, fun j => hf_step ⟨j.1, by omega⟩⟩
    have hvq : (relPow A (q - 1)).rel v u := relPow_mono_of_le A (by omega) v u hvi
    exact huv (hDG u v hAuv hvq)
  let c : Fin (k + 2) → V := fun t => if h : t.1 < k + 1 then f ⟨t.1, h⟩ else u
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
    · simp only [c, ha, hb, ↓reduceDIte] at hab
      have hval : a.1 = b.1 := congrArg (Fin.val : Fin (k + 1) → ℕ) (hf_inj hab)
      exact Fin.ext hval
    · simp only [c, ha, hb, ↓reduceDIte] at hab
      exact (hf_ne_u ⟨a.1, ha⟩ hab).elim
    · simp only [c, ha, hb, ↓reduceDIte] at hab
      exact (hf_ne_u ⟨b.1, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  have : NeZero (k + 2) := ⟨Nat.succ_ne_zero (k + 1)⟩
  apply hUG (k + 2) inferInstance (by omega) (by omega)
  refine ⟨c, hc_inj, fun t => ?_⟩
  by_cases h1 : t.1 < k
  · have hlt_succ : t.1 + 1 < k + 2 := by omega
    have hval := fin_succ_val_of_lt t hlt_succ
    have hta : t.1 < k + 1 := by omega
    have htb : (t + 1).1 < k + 1 := by omega
    have hne : c t ≠ c (t + 1) := fun h => by
      have := congrArg Fin.val (hc_inj h)
      omega
    refine ⟨hne, Or.inl ?_⟩
    simp only [c, hta, htb, ↓reduceDIte]
    have hstep_eq : (⟨(t + 1).1, htb⟩ : Fin (k + 1)) = ⟨t.1 + 1, by omega⟩ := Fin.ext hval
    rw [hstep_eq]
    exact hf_step ⟨t.1, h1⟩
  · by_cases h2 : t.1 = k
    · have hlt_succ : t.1 + 1 < k + 2 := by omega
      have hval := fin_succ_val_of_lt t hlt_succ
      have hta : t.1 < k + 1 := by omega
      have htb : ¬ (t + 1).1 < k + 1 := by omega
      simp only [c, hta, htb, ↓reduceDIte]
      have hfk_eq : f ⟨t.1, hta⟩ = y := by
        convert hfk using 2; exact Fin.ext h2
      rw [hfk_eq]
      exact ⟨hyu_ne, Or.inr hAuy⟩
    · have htk : t.1 = k + 1 := by omega
      have hsucc0 : t + 1 = 0 := fin_succ_eq_zero_of_last t (by omega)
      have hta : ¬ t.1 < k + 1 := by omega
      rw [hsucc0]
      simp only [c, hta, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      have hf0_eq : f ⟨0, Nat.zero_lt_succ k⟩ = v := hf0
      rw [hf0_eq]
      exact ⟨huv, Or.inl hAuv⟩

/-- **Unconditional All-`q` Undirected-Girth-`≥ (q + 2)` Real-Weighted Expansion
(`undirectedGirth_ge_q_add_two_qStepExpansion`):**
For EVERY `q ≥ 2`, EVERY finite nonempty vertex set `V`, EVERY arbitrary orientation `A`
(`Compatible A A`) of ANY finite undirected graph of girth `≥ q + 2`, and EVERY nonnegative weight
vector `w ≥ 0`:
1. Directed girth strictly exceeds `q` (`NoShortReturn q A`);
2. Simplex-weighted shell expansion holds for every `α ∈ Δ_{q - 1}`;
3. Uniform `q`-step shell, `q`-ball, and global degree expansion hold simultaneously at a single
   vertex `i`. -/
theorem undirectedGirth_ge_q_add_two_qStepExpansion {V : Type*} [Fintype V] [Nonempty V]
    {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hA : Compatible A A)
    (hUG : HasUndirectedGirthAtLeast A (q + 2))
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    NoShortReturn q A ∧
    (∀ α : Fin (q - 1) → ℝ, (∀ r, 0 ≤ α r) → (∑ r, α r = 1) →
      ∃ i : V, (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
    (∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u ∈ strictOut (relPow A q) i, w u) ∧
      (w i + (q : ℝ) * (∑ j ∈ strictOut A i, w j) ≤ ∑ u : V, w u)) := by
  have hDG := undirectedGirth_ge_q_add_two_noShortReturn hq hA hUG
  have hHyp : IsAcyclic A ∨
      ∃ (L : ℕ) (_ : NeZero L) (cyc : Fin L → V),
        (∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1))) ∧
        (∀ t : Fin L, Disjoint (strictOut A (cyc t))
          (strictOut (relPow A (q - 1)) (cyc (t + 1)))) := by
    by_cases hAcyc : IsAcyclic A
    · exact Or.inl hAcyc
    · right
      unfold IsAcyclic at hAcyc
      push Not at hAcyc
      rcases hAcyc with ⟨L, hL_nz, cyc, hcyc⟩
      refine ⟨L, hL_nz, cyc, hcyc, fun t => ?_⟩
      exact undirectedGirth_ge_q_add_two_shortcutFree hq hA hUG (hcyc t).1 (hcyc t).2
  exact ⟨hDG, shortcutFree_or_acyclic_qStepExpansion hq hDG hHyp hw⟩

/-- `A` is transitive-triangle-free if `A° ∩ (A°)² = ∅`: no strict arcs `u → v` and `v → y` have
a strict shortcut `u → y`. -/
def IsTransitiveTriangleFree {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v y : V, u ≠ v → A.rel u v → v ≠ y → A.rel v y → u ≠ y → ¬ A.rel u y

/-- `A` is bipartite if its strict arcs respect a 2-coloring `color : V → Bool`. -/
def IsBipartite {V : Type*} (A : ReflRel V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, u ≠ v → A.rel u v → color u ≠ color v

/-- All-`m` transitive-triangle-free subrelation nested multi-step closure. -/
theorem transitiveTriangleFree_nestedMultiStep_subA {V : Type*} [Fintype V] [Nonempty V]
    {A : ReflRel V} (hA : Compatible A A) (hTTF : IsTransitiveTriangleFree A)
    {m : ℕ} (B : Fin m → ReflRel V) (hB : ∀ r : Fin m, RelSub (B r) A)
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V, ∑ r : Fin m, lam r * bilateralRow A (B r) w i ≤ 0 := by
  rcases exists_sink_or_directed_cycle A with ⟨s, hs⟩ | ⟨L, hL_nz, cyc, hcyc⟩
  · refine ⟨s, Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hlam r) ?_⟩
    rw [bilateralRow_eq_strictOut_sub_symCompDiff]
    have hBs : strictOut (B r) s = ∅ :=
      Finset.subset_empty.mp (hs ▸ strictOut_mono (hB r) s)
    rw [hBs, Finset.sum_empty, zero_sub]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun k _ => hw k)
  · have ⟨hnn, _, hsupp, hbal, hpos⟩ := cycleCirc_props hcyc
    have hSF : ∀ u v : V, cycleCirc cyc u v ≠ 0 → Disjoint (strictOut A u) (strictOut A v) := by
      intro u v hne
      obtain ⟨huv, hAuv⟩ := hsupp u v hne
      rw [Finset.disjoint_left]
      intro y hyu hyv
      rcases mem_strictOut.mp hyu with ⟨hyu_ne, hAuy⟩
      rcases mem_strictOut.mp hyv with ⟨hyv_ne, hAvy⟩
      exact hTTF u v y huv hAuv hyv_ne.symm hAvy hyu_ne.symm hAuy
    exact (shortcutFree_circulation_nestedMultiStep hA (cycleCirc cyc)
      hnn hsupp hbal hpos hSF hw).2.2.2 m B lam hB hlam

/-- Bipartite specialization: every finite nonempty oriented bipartite relation satisfies all-`m`
nested multi-step duality for all subrelations `B₁, ..., Bₘ ⊆ A` and all `w ≥ 0`. -/
theorem bipartite_nestedMultiStep_subA {V : Type*} [Fintype V] [Nonempty V]
    {A : ReflRel V} (hA : Compatible A A) (hBip : IsBipartite A)
    {m : ℕ} (B : Fin m → ReflRel V) (hB : ∀ r : Fin m, RelSub (B r) A)
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V, ∑ r : Fin m, lam r * bilateralRow A (B r) w i ≤ 0 := by
  have hTTF : IsTransitiveTriangleFree A := by
    rcases hBip with ⟨color, hcol⟩
    intro u v y huv hAuv hvy hAvy huy hAuy
    have h1 := hcol u v huv hAuv
    have h2 := hcol v y hvy hAvy
    have h3 := hcol u y huy hAuy
    cases hu : color u <;> cases hv : color v <;> cases hy : color y <;> simp_all
  exact transitiveTriangleFree_nestedMultiStep_subA hA hTTF B hB hlam hw

end ExactCirculationAndHighGirth

end Section3SpGaugeBlowupCyclesCirculation

/-! ## Section 4: Universal Stage-5 Symplectic Conservation Identity &
Asymmetric Two-Relation Linear Pruning over `ℝ` -/

section Section4SymplecticConservation

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K : Type*} [Field K]

/-- Paired square matrix space `Matrix n n K × Matrix n n K`. -/
abbrev PairMat (n : Type*) (K : Type*) := Matrix n n K × Matrix n n K

/-- Square matrix unit `e_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
private def singleMat {α R : Type*} [DecidableEq α] [Zero R] [One R] (a b : α) : Matrix α α R :=
  fun i j => if i = a ∧ j = b then 1 else 0

private lemma trace_mul_singleMat {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (a b : α) :
    (M * singleMat b a).trace = M a b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, singleMat]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro d _ hd
    exact Finset.sum_eq_zero fun c _ => by simp [hd]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Standard nondegenerate alternating trace pairing
`ω((X, Y), (X', Y')) = tr(X Y' - Y X')` on `PairMat n K`. -/
def pairSymp (n : Type*) [Fintype n] (K : Type*) [Field K] :
    PairMat n K →ₗ[K] PairMat n K →ₗ[K] K where
  toFun x :=
    { toFun := fun y => (x.1 * y.2 - x.2 * y.1).trace
      map_add' := fun y₁ y₂ => by
        change (x.1 * (y₁.2 + y₂.2) - x.2 * (y₁.1 + y₂.1)).trace =
          (x.1 * y₁.2 - x.2 * y₁.1).trace + (x.1 * y₂.2 - x.2 * y₂.1).trace
        rw [← Matrix.trace_add]
        congr 1; simp only [mul_add]; abel
      map_smul' := fun c y => by
        change (x.1 * (c • y.2) - x.2 * (c • y.1)).trace =
          c * (x.1 * y.2 - x.2 * y.1).trace
        rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    change ((x₁.1 + x₂.1) * y.2 - (x₁.2 + x₂.2) * y.1).trace =
      (x₁.1 * y.2 - x₁.2 * y.1).trace + (x₂.1 * y.2 - x₂.2 * y.1).trace
    rw [← Matrix.trace_add]
    congr 1; simp only [add_mul]; abel
  map_smul' c x := LinearMap.ext fun y => by
    change ((c • x.1) * y.2 - (c • x.2) * y.1).trace =
      c * (x.1 * y.2 - x.2 * y.1).trace
    rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq n] in
private lemma pairSymp_apply (x y : PairMat n K) :
    pairSymp n K x y = (x.1 * y.2 - x.2 * y.1).trace := rfl

omit [DecidableEq n] in
private lemma pairSymp_skew (x y : PairMat n K) :
    pairSymp n K x y = -pairSymp n K y x := by
  simp only [pairSymp_apply, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm x.1 y.2, Matrix.trace_mul_comm x.2 y.1]
  ring

private lemma pairSymp_nondeg {x : PairMat n K}
    (h : ∀ y : PairMat n K, pairSymp n K x y = 0) : x = 0 := by
  have h1 : x.1 = 0 := by
    ext a b
    have hy := h (0, singleMat b a)
    simp only [pairSymp_apply, mul_zero, sub_zero, trace_mul_singleMat] at hy
    exact hy
  have h2 : x.2 = 0 := by
    ext a b
    have hy := h (singleMat b a, 0)
    simp only [pairSymp_apply, mul_zero, zero_sub, Matrix.trace_neg, neg_eq_zero,
      trace_mul_singleMat] at hy
    exact hy
  exact Prod.ext h1 h2

private lemma finrank_matrix_sq (n : Type*) [Fintype n] (K : Type*) [Field K] :
    Module.finrank K (Matrix n n K) = (Fintype.card n) ^ 2 := by
  change Module.finrank K (n → n → K) = (Fintype.card n) ^ 2
  rw [Module.finrank_pi_fintype]
  simp [sq]

private lemma finrank_pairMat (n : Type*) [Fintype n] (K : Type*) [Field K] :
    Module.finrank K (PairMat n K) = 2 * (Fintype.card n) ^ 2 := by
  rw [Module.finrank_prod, finrank_matrix_sq]
  ring

private def tracePairing (n : Type*) [Fintype n] (K : Type*) [Field K] :
    Matrix n n K →ₗ[K] Module.Dual K (Matrix n n K) where
  toFun U :=
    { toFun := fun M => (U * M).trace
      map_add' := fun A B => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c A => by rw [mul_smul_comm, Matrix.trace_smul, RingHom.id_apply] }
  map_add' A B := LinearMap.ext fun M => by
    change ((A + B) * M).trace = (A * M).trace + (B * M).trace
    rw [add_mul, Matrix.trace_add]
  map_smul' c A := LinearMap.ext fun M => by
    change ((c • A) * M).trace = c * (A * M).trace
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

/-- Trace-orthogonal complement `Z^⊥ = {R | ∀ M ∈ Z, tr(R M) = 0}` inside `Matrix n n K`. -/
def traceOrth (Z : Submodule K (Matrix n n K)) : Submodule K (Matrix n n K) where
  carrier := {R | ∀ M ∈ Z, (R * M).trace = 0}
  add_mem' ha hb M hM := by rw [add_mul, Matrix.trace_add, ha M hM, hb M hM, add_zero]
  zero_mem' M _ := by rw [zero_mul, Matrix.trace_zero]
  smul_mem' c R hR M hM := by rw [smul_mul_assoc, Matrix.trace_smul, hR M hM, smul_zero]

private lemma mem_traceOrth {Z : Submodule K (Matrix n n K)} {R : Matrix n n K} :
    R ∈ traceOrth Z ↔ ∀ M ∈ Z, (R * M).trace = 0 := Iff.rfl

private lemma dualMap_subtype_surjective {M : Type*} [AddCommGroup M] [Module K M]
    (W : Submodule K M) : Function.Surjective W.subtype.dualMap := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let ret : M →ₗ[K] W := Submodule.projectionOnto W C hC
  have hret : ret.comp W.subtype = LinearMap.id :=
    LinearMap.ext fun w => Submodule.projectionOnto_apply_left hC w
  intro φ
  refine ⟨φ.comp ret, LinearMap.ext fun w => ?_⟩
  change φ (ret w.1) = φ w
  congr 1
  exact LinearMap.congr_fun hret w

private lemma finrank_traceOrth_add (Z : Submodule K (Matrix n n K)) :
    Module.finrank K (traceOrth Z) + Module.finrank K Z = (Fintype.card n) ^ 2 := by
  have hinj : Function.Injective (tracePairing n K) := by
    intro A B hAB
    apply sub_eq_zero.mp
    ext a b
    have h0 := LinearMap.congr_fun
      (show tracePairing n K (A - B) = 0 by rw [map_sub, hAB, sub_self]) (singleMat b a)
    change ((A - B) * singleMat b a).trace = 0 at h0
    rwa [trace_mul_singleMat] at h0
  have hdim_eq :
      Module.finrank K (Matrix n n K) = Module.finrank K (Module.Dual K (Matrix n n K)) :=
    (Subspace.dual_finrank_eq (K := K) (V := Matrix n n K)).symm
  have hsurj : Function.Surjective (tracePairing n K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  let ψ : Matrix n n K →ₗ[K] Module.Dual K Z := Z.subtype.dualMap.comp (tracePairing n K)
  have hψ_surj : Function.Surjective ψ := (dualMap_subtype_surjective Z).comp hsurj
  have hker : LinearMap.ker ψ = traceOrth Z := by
    ext U
    simp only [LinearMap.mem_ker, mem_traceOrth]
    exact ⟨fun h M hM => LinearMap.congr_fun h ⟨M, hM⟩,
      fun h => LinearMap.ext fun M => h M.1 M.2⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
    hker, finrank_matrix_sq, add_comm] at hrn
  exact hrn

/-- Symplectic orthogonal complement `W^⊥ = {z | ∀ w ∈ W, ω(z, w) = 0}` inside `PairMat n K`. -/
def sympOrth (W : Submodule K (PairMat n K)) : Submodule K (PairMat n K) where
  carrier := {z | ∀ w ∈ W, pairSymp n K z w = 0}
  add_mem' ha hb w hw := by rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c z hz w hw := by rw [map_smul, LinearMap.smul_apply, hz w hw, smul_zero]

omit [DecidableEq n] in
private lemma mem_sympOrth {W : Submodule K (PairMat n K)} {z : PairMat n K} :
    z ∈ sympOrth W ↔ ∀ w ∈ W, pairSymp n K z w = 0 := Iff.rfl

/-- Isotropic subspace predicate for `pairSymp`: `ω` vanishes identically on `X × X`. -/
def IsSympIsotropic (X : Submodule K (PairMat n K)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, pairSymp n K x y = 0

/-- Restriction of `pairSymp` to a subspace `W` as a linear map `W →ₗ[K] Dual K W`. -/
def restrictPairSymp (W : Submodule K (PairMat n K)) : W →ₗ[K] Module.Dual K W :=
  W.subtype.dualMap.comp ((pairSymp n K).comp W.subtype)

/-- Rank `ρ(W)` of the restricted symplectic form `ω|_W`. -/
noncomputable def pairSympRank (W : Submodule K (PairMat n K)) : ℕ :=
  Module.finrank K (LinearMap.range (restrictPairSymp W))

omit [DecidableEq n] in
private lemma pairSympRank_add_finrank_inf_orth (W : Submodule K (PairMat n K)) :
    pairSympRank W + Module.finrank K (W ⊓ sympOrth W : Submodule K (PairMat n K)) =
      Module.finrank K W := by
  have hker : Module.finrank K (LinearMap.ker (restrictPairSymp W)) =
      Module.finrank K (W ⊓ sympOrth W : Submodule K (PairMat n K)) := by
    let e : LinearMap.ker (restrictPairSymp W) ≃ₗ[K]
        (W ⊓ sympOrth W : Submodule K (PairMat n K)) :=
      { toFun := fun w => ⟨w.1.1, w.1.2, fun z' hz' => LinearMap.congr_fun w.2 ⟨z', hz'⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, LinearMap.ext fun z' => w.2.2 z'.1 z'.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← hker]
  exact LinearMap.finrank_range_add_finrank_ker (restrictPairSymp W)

private lemma finrank_sympOrth_add (W : Submodule K (PairMat n K)) :
    Module.finrank K (sympOrth W) + Module.finrank K W = 2 * (Fintype.card n) ^ 2 := by
  have hinj : Function.Injective (pairSymp n K) := fun a b hab =>
    sub_eq_zero.mp (pairSymp_nondeg fun y => by
      rw [map_sub, LinearMap.sub_apply, hab, sub_self])
  have hdim_eq :
      Module.finrank K (PairMat n K) = Module.finrank K (Module.Dual K (PairMat n K)) :=
    (Subspace.dual_finrank_eq (K := K) (V := PairMat n K)).symm
  have hsurj : Function.Surjective (pairSymp n K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  let ψ : PairMat n K →ₗ[K] Module.Dual K W := W.subtype.dualMap.comp (pairSymp n K)
  have hψ_surj : Function.Surjective ψ := (dualMap_subtype_surjective W).comp hsurj
  have hker : LinearMap.ker ψ = sympOrth W := by
    ext z
    simp only [LinearMap.mem_ker, mem_sympOrth]
    exact ⟨fun h w hw => LinearMap.congr_fun h ⟨w, hw⟩,
      fun h => LinearMap.ext fun w => h w.1 w.2⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
    hker, finrank_pairMat, add_comm] at hrn
  exact hrn

private lemma sympOrth_sympOrth (W : Submodule K (PairMat n K)) :
    sympOrth (sympOrth W) = W := by
  have hle : W ≤ sympOrth (sympOrth W) := fun z hz z' hz' => by
    rw [pairSymp_skew, hz' z hz, neg_zero]
  have h1 := finrank_sympOrth_add W
  have h2 := finrank_sympOrth_add (sympOrth W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma pairSympRank_add_ambient_eq (W : Submodule K (PairMat n K)) :
    pairSympRank W + 2 * (Fintype.card n) ^ 2 =
      pairSympRank (sympOrth W) + 2 * Module.finrank K W := by
  have h1 := pairSympRank_add_finrank_inf_orth W
  have h2 := pairSympRank_add_finrank_inf_orth (sympOrth W)
  rw [sympOrth_sympOrth, inf_comm] at h2
  have h3 := finrank_sympOrth_add W
  omega

omit [DecidableEq n] in
private lemma finrank_pullback_pairSymp {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (g : U →ₗ[K] PairMat n K) :
    Module.finrank K (LinearMap.range (g.dualMap.comp ((pairSymp n K).comp g))) =
      pairSympRank (LinearMap.range g) := by
  let gR : U →ₗ[K] LinearMap.range g := g.rangeRestrict
  have hgR_surj : Function.Surjective gR := fun y =>
    ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩
  have hfac : g.dualMap.comp ((pairSymp n K).comp g) =
      gR.dualMap.comp ((restrictPairSymp (LinearMap.range g)).comp gR) :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hdual_inj : Function.Injective gR.dualMap := fun φ ψ h => LinearMap.ext fun w => by
    obtain ⟨u, rfl⟩ := hgR_surj w
    exact LinearMap.congr_fun h u
  rw [hfac, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hgR_surj)]
  exact (Submodule.equivMapOfInjective gR.dualMap hdual_inj _).symm.finrank_eq

private lemma pairSympRank_sup_of_le_orth {W₁ W₂ : Submodule K (PairMat n K)}
    (h2 : W₂ ≤ sympOrth (W₁ ⊔ W₂)) :
    pairSympRank (W₁ ⊔ W₂) = pairSympRank W₁ := by
  let g : (W₁ × W₂) →ₗ[K] PairMat n K := W₁.subtype.coprod W₂.subtype
  have hrg : LinearMap.range g = W₁ ⊔ W₂ := by
    apply le_antisymm
    · rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left x₁.2) (Submodule.mem_sup_right x₂.2)
    · intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
  rw [← hrg, ← finrank_pullback_pairSymp g]
  have hmap_eq : g.dualMap.comp ((pairSymp n K).comp g) =
      (LinearMap.fst K W₁ W₂).dualMap.comp ((restrictPairSymp W₁).comp (LinearMap.fst K W₁ W₂)) := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    apply LinearMap.ext; rintro ⟨y₁, y₂⟩
    change pairSymp n K (x₁.1 + x₂.1) (y₁.1 + y₂.1) = pairSymp n K x₁.1 y₁.1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have h1 : pairSymp n K x₁.1 y₂.1 = 0 := by
      rw [pairSymp_skew, h2 y₂.2 x₁.1 (Submodule.mem_sup_left x₁.2), neg_zero]
    have h2' : pairSymp n K x₂.1 y₁.1 = 0 := h2 x₂.2 y₁.1 (Submodule.mem_sup_left y₁.2)
    have h3 : pairSymp n K x₂.1 y₂.1 = 0 := h2 x₂.2 y₂.1 (Submodule.mem_sup_right y₂.2)
    rw [h1, h2', h3]; ring
  rw [hmap_eq]
  have hfst_surj : Function.Surjective (LinearMap.fst K W₁ W₂) := fun x => ⟨(x, 0), rfl⟩
  have hdual_inj : Function.Injective (LinearMap.fst K W₁ W₂).dualMap := fun φ ψ h =>
    LinearMap.ext fun x => LinearMap.congr_fun h (x, 0)
  rw [LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hfst_surj)]
  exact (Submodule.equivMapOfInjective _ hdual_inj _).symm.finrank_eq

/-- Induced alternating matrix form `Ω_{M₁, M₂}(R, R') = tr(R M₁ R' M₂ - R M₂ R' M₁)`. -/
def omegaForm (M₁ M₂ : Matrix n n K) :
    Matrix n n K →ₗ[K] Matrix n n K →ₗ[K] K where
  toFun R :=
    { toFun := fun R' => (R * M₁ * R' * M₂ - R * M₂ * R' * M₁).trace
      map_add' := fun A B => by
        change (R * M₁ * (A + B) * M₂ - R * M₂ * (A + B) * M₁).trace =
          (R * M₁ * A * M₂ - R * M₂ * A * M₁).trace + (R * M₁ * B * M₂ - R * M₂ * B * M₁).trace
        rw [← Matrix.trace_add]
        congr 1; simp only [mul_add, add_mul]; abel
      map_smul' := fun c A => by
        change (R * M₁ * (c • A) * M₂ - R * M₂ * (c • A) * M₁).trace =
          c * (R * M₁ * A * M₂ - R * M₂ * A * M₁).trace
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.trace_smul, smul_eq_mul] }
  map_add' R₁ R₂ := LinearMap.ext fun R' => by
    change ((R₁ + R₂) * M₁ * R' * M₂ - (R₁ + R₂) * M₂ * R' * M₁).trace =
      (R₁ * M₁ * R' * M₂ - R₁ * M₂ * R' * M₁).trace +
      (R₂ * M₁ * R' * M₂ - R₂ * M₂ * R' * M₁).trace
    rw [← Matrix.trace_add]
    congr 1; simp only [add_mul]; abel
  map_smul' c R := LinearMap.ext fun R' => by
    change ((c • R) * M₁ * R' * M₂ - (c • R) * M₂ * R' * M₁).trace =
      c * (R * M₁ * R' * M₂ - R * M₂ * R' * M₁).trace
    simp only [Matrix.smul_mul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]

/-- Restriction of `Ω_{M₁, M₂}` to a matrix subspace `U`. -/
def restrictOmega (M₁ M₂ : Matrix n n K) (U : Submodule K (Matrix n n K)) :
    U →ₗ[K] Module.Dual K U :=
  U.subtype.dualMap.comp ((omegaForm M₁ M₂).comp U.subtype)

/-- Rank `rank(Ω_{M₁, M₂}|_U)` of the restricted alternating form. -/
noncomputable def omegaRank (M₁ M₂ : Matrix n n K) (U : Submodule K (Matrix n n K)) : ℕ :=
  Module.finrank K (LinearMap.range (restrictOmega M₁ M₂ U))

/-- Right evaluation operator `Φ_{E, F}(X, Y) = X F - Y E` on a subspace `X ≤ PairMat n K`. -/
def evalPhi (X : Submodule K (PairMat n K)) (E F : Matrix n n K) :
    X →ₗ[K] Matrix n n K where
  toFun x := x.1.1 * F - x.1.2 * E
  map_add' x y := by
    change (x.1.1 + y.1.1) * F - (x.1.2 + y.1.2) * E =
      (x.1.1 * F - x.1.2 * E) + (y.1.1 * F - y.1.2 * E)
    simp only [add_mul]; abel
  map_smul' c x := by
    change (c • x.1.1) * F - (c • x.1.2) * E = c • (x.1.1 * F - x.1.2 * E)
    simp only [Matrix.smul_mul, smul_sub]

/-- Left evaluation operator `Ψ_{P, Q}(X, Y) = P Y - Q X` on a subspace `X ≤ PairMat n K`. -/
def evalPsi (X : Submodule K (PairMat n K)) (P Q : Matrix n n K) :
    X →ₗ[K] Matrix n n K where
  toFun x := P * x.1.2 - Q * x.1.1
  map_add' x y := by
    change P * (x.1.2 + y.1.2) - Q * (x.1.1 + y.1.1) =
      (P * x.1.2 - Q * x.1.1) + (P * y.1.2 - Q * y.1.1)
    simp only [mul_add]; abel
  map_smul' c x := by
    change P * (c • x.1.2) - Q * (c • x.1.1) = c • (P * x.1.2 - Q * x.1.1)
    simp only [Matrix.mul_smul, smul_sub]

/-- Left-multiplication channel embedding `R ↦ (R P, R Q)`. -/
def leftLift (P Q : Matrix n n K) : Matrix n n K →ₗ[K] PairMat n K where
  toFun R := (R * P, R * Q)
  map_add' R₁ R₂ := Prod.ext (add_mul R₁ R₂ P) (add_mul R₁ R₂ Q)
  map_smul' c R := Prod.ext (Matrix.smul_mul c R P) (Matrix.smul_mul c R Q)

/-- Right-multiplication channel embedding `R' ↦ (E R', F R')`. -/
def rightLift (E F : Matrix n n K) : Matrix n n K →ₗ[K] PairMat n K where
  toFun R' := (E * R', F * R')
  map_add' R₁ R₂ := Prod.ext (mul_add E R₁ R₂) (mul_add F R₁ R₂)
  map_smul' c R := Prod.ext (Matrix.mul_smul E c R) (Matrix.mul_smul F c R)

private lemma omegaRank_eq_pairSympRank_leftLift (P Q : Matrix n n K)
    (U : Submodule K (Matrix n n K)) :
    omegaRank P Q U = pairSympRank (U.map (leftLift P Q)) := by
  let g : U →ₗ[K] PairMat n K := (leftLift P Q).comp U.subtype
  have hrg : LinearMap.range g = U.map (leftLift P Q) := by
    ext z
    simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  rw [← hrg, ← finrank_pullback_pairSymp g]
  have heq : g.dualMap.comp ((pairSymp n K).comp g) = restrictOmega P Q U := by
    apply LinearMap.ext; intro R; apply LinearMap.ext; intro R'
    change ((R.1 * P) * (R'.1 * Q) - (R.1 * Q) * (R'.1 * P)).trace =
      (R.1 * P * R'.1 * Q - R.1 * Q * R'.1 * P).trace
    simp only [Matrix.mul_assoc]
  rw [heq]; rfl

private lemma omegaRank_eq_pairSympRank_rightLift (E F : Matrix n n K)
    (U : Submodule K (Matrix n n K)) :
    omegaRank E F U = pairSympRank (U.map (rightLift E F)) := by
  let g : U →ₗ[K] PairMat n K := (rightLift E F).comp U.subtype
  have hrg : LinearMap.range g = U.map (rightLift E F) := by
    ext z
    simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  rw [← hrg, ← finrank_pullback_pairSymp g]
  have heq : g.dualMap.comp ((pairSymp n K).comp g) = -(restrictOmega E F U) := by
    apply LinearMap.ext; intro R; apply LinearMap.ext; intro R'
    change ((E * R.1) * (F * R'.1) - (F * R.1) * (E * R'.1)).trace =
      -((R.1 * E * R'.1 * F - R.1 * F * R'.1 * E).trace)
    rw [Matrix.trace_sub, Matrix.trace_sub]
    have h1 : ((E * R.1) * (F * R'.1)).trace = (R.1 * F * R'.1 * E).trace := by
      calc ((E * R.1) * (F * R'.1)).trace = (E * (R.1 * F * R'.1)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((R.1 * F * R'.1) * E).trace := Matrix.trace_mul_comm _ _
    have h2 : ((F * R.1) * (E * R'.1)).trace = (R.1 * E * R'.1 * F).trace := by
      calc ((F * R.1) * (E * R'.1)).trace = (F * (R.1 * E * R'.1)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((R.1 * E * R'.1) * F).trace := Matrix.trace_mul_comm _ _
    rw [h1, h2]
    ring
  rw [heq]
  have hneg : LinearMap.range (-(restrictOmega E F U)) = LinearMap.range (restrictOmega E F U) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.neg_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨-x, by rw [map_neg, hx]⟩, fun ⟨x, hx⟩ => ⟨-x, by rw [map_neg, neg_neg, hx]⟩⟩
  rw [hneg]; rfl

/-- **Universal Stage-5 Symplectic Conservation Identity:**
Over ANY field `K` (characteristic-free), for any `ω`-isotropic subspace `X ≤ PairMat n K` and
any coupled pairs `(P, Q), (E, F)` satisfying `P * F = Q * E` with `IsUnit P` and `IsUnit E`,
writing `RL = traceOrth (range Ψ_{P, Q})`, `RR = traceOrth (range Φ_{E, F})`,
`Ysub = RL.map (leftLift P Q)`, `W' = RR.map (rightLift E F)`:
1. Exact kernel intersections: `X ⊓ Ysub = (ker Φ_{E, F}).map X.subtype` and
   `X ⊓ W' = (ker Ψ_{P, Q}).map X.subtype`.
2. Exact radical inclusions: for every `x ∈ ker Φ_{E, F}`, `x.1.1 * P⁻¹ ∈ RL` lies in the
   radical of `Ω_{P, Q}|_{RL}`; symmetrically, for every `x ∈ ker Ψ_{P, Q}`, `E⁻¹ * x.1.1 ∈ RR`
   lies in the radical of `Ω_{E, F}|_{RR}`.
3. Exact orthogonal decomposition: `sympOrth (X ⊔ Ysub) = X ⊔ W'`.
4. Exact Stage-5 symplectic conservation (`Δ_true = 0` identically):
   `2 * finrank (range Ψ_{P, Q}) + omegaRank P Q RL = 2 * finrank (range Φ_{E, F}) + omegaRank E F RR`. -/
theorem stage5_symplectic_conservation
    (X : Submodule K (PairMat n K)) (hIso : IsSympIsotropic X)
    (P Q E F : Matrix n n K) (hComm : P * F = Q * E)
    (hP : IsUnit P) (hE : IsUnit E) :
    let Φ := evalPhi X E F
    let Ψ := evalPsi X P Q
    let RL := traceOrth (LinearMap.range Ψ)
    let RR := traceOrth (LinearMap.range Φ)
    let Ysub := RL.map (leftLift P Q)
    let W' := RR.map (rightLift E F)
    (X ⊓ Ysub = (LinearMap.ker Φ).map X.subtype) ∧
    (X ⊓ W' = (LinearMap.ker Ψ).map X.subtype) ∧
    (∀ x ∈ LinearMap.ker Φ,
      let R₀ := x.1.1 * (hP.unit⁻¹ : Matrix n n K)
      R₀ ∈ RL ∧ leftLift P Q R₀ = x.1 ∧ ∀ R' ∈ RL, omegaForm P Q R₀ R' = 0) ∧
    (∀ x ∈ LinearMap.ker Ψ,
      let R₀' := (hE.unit⁻¹ : Matrix n n K) * x.1.1
      R₀' ∈ RR ∧ rightLift E F R₀' = x.1 ∧ ∀ R' ∈ RR, omegaForm E F R₀' R' = 0) ∧
    (sympOrth (X ⊔ Ysub) = X ⊔ W') ∧
    (2 * Module.finrank K (LinearMap.range Ψ) + omegaRank P Q RL =
      2 * Module.finrank K (LinearMap.range Φ) + omegaRank E F RR) := by
  dsimp only
  let Φ := evalPhi X E F
  let Ψ := evalPsi X P Q
  let RL := traceOrth (LinearMap.range Ψ)
  let RR := traceOrth (LinearMap.range Φ)
  let Ysub := RL.map (leftLift P Q)
  let W' := RR.map (rightLift E F)
  let Pinv : Matrix n n K := (hP.unit⁻¹ : Matrix n n K)
  let Einv : Matrix n n K := (hE.unit⁻¹ : Matrix n n K)
  have hP_mul_inv : P * Pinv = 1 := by
    change (hP.unit : Matrix n n K) * (hP.unit⁻¹ : Matrix n n K) = 1
    exact_mod_cast hP.unit.mul_inv
  have hP_inv_mul : Pinv * P = 1 := by
    change (hP.unit⁻¹ : Matrix n n K) * (hP.unit : Matrix n n K) = 1
    exact_mod_cast hP.unit.inv_mul
  have hE_mul_inv : E * Einv = 1 := by
    change (hE.unit : Matrix n n K) * (hE.unit⁻¹ : Matrix n n K) = 1
    exact_mod_cast hE.unit.mul_inv
  have hE_inv_mul : Einv * E = 1 := by
    change (hE.unit⁻¹ : Matrix n n K) * (hE.unit : Matrix n n K) = 1
    exact_mod_cast hE.unit.inv_mul
  have hPQ_FE : Pinv * Q = F * Einv := by
    calc Pinv * Q = Pinv * Q * (E * Einv) := by rw [hE_mul_inv, mul_one]
      _ = Pinv * (Q * E) * Einv := by simp only [Matrix.mul_assoc]
      _ = Pinv * (P * F) * Einv := by rw [← hComm]
      _ = (Pinv * P) * F * Einv := by simp only [Matrix.mul_assoc]
      _ = F * Einv := by rw [hP_inv_mul, one_mul]
  -- Radical inclusion on the left (`ker Φ ↦ RL`)
  have hRadL : ∀ x ∈ LinearMap.ker Φ,
      let R₀ := x.1.1 * Pinv
      R₀ ∈ RL ∧ leftLift P Q R₀ = x.1 ∧ ∀ R' ∈ RL, omegaForm P Q R₀ R' = 0 := by
    intro x hx
    dsimp only
    have hXFYE : x.1.1 * F = x.1.2 * E := sub_eq_zero.mp hx
    have hR₀P : (x.1.1 * Pinv) * P = x.1.1 := by rw [Matrix.mul_assoc, hP_inv_mul, mul_one]
    have hR₀Q : (x.1.1 * Pinv) * Q = x.1.2 := by
      calc (x.1.1 * Pinv) * Q = x.1.1 * (Pinv * Q) := Matrix.mul_assoc _ _ _
        _ = x.1.1 * (F * Einv) := by rw [hPQ_FE]
        _ = (x.1.1 * F) * Einv := (Matrix.mul_assoc _ _ _).symm
        _ = (x.1.2 * E) * Einv := by rw [hXFYE]
        _ = x.1.2 * (E * Einv) := Matrix.mul_assoc _ _ _
        _ = x.1.2 := by rw [hE_mul_inv, mul_one]
    have hLift : leftLift P Q (x.1.1 * Pinv) = x.1 := Prod.ext hR₀P hR₀Q
    have hMem : x.1.1 * Pinv ∈ RL := by
      rintro M ⟨y, rfl⟩
      calc (x.1.1 * Pinv * (P * y.1.2 - Q * y.1.1)).trace
          = ((x.1.1 * Pinv * P) * y.1.2 - (x.1.1 * Pinv * Q) * y.1.1).trace := by
              congr 1; simp only [mul_sub, Matrix.mul_assoc]
        _ = (x.1.1 * y.1.2 - x.1.2 * y.1.1).trace := by rw [hR₀P, hR₀Q]
        _ = pairSymp n K x.1 y.1 := rfl
        _ = 0 := hIso x.1 x.2 y.1 y.2
    refine ⟨hMem, hLift, fun R' hR' => ?_⟩
    have hPsi_mem : Ψ x ∈ LinearMap.range Ψ := ⟨x, rfl⟩
    have hZero : (R' * Ψ x).trace = 0 := hR' (Ψ x) hPsi_mem
    change (x.1.1 * Pinv * P * R' * Q - x.1.1 * Pinv * Q * R' * P).trace = 0
    rw [hR₀P, hR₀Q, Matrix.trace_sub]
    have hA : (x.1.1 * R' * Q).trace = (R' * (Q * x.1.1)).trace := by
      calc (x.1.1 * R' * Q).trace = (x.1.1 * (R' * Q)).trace := by rw [Matrix.mul_assoc]
        _ = ((R' * Q) * x.1.1).trace := Matrix.trace_mul_comm _ _
        _ = (R' * (Q * x.1.1)).trace := by rw [Matrix.mul_assoc]
    have hB : (x.1.2 * R' * P).trace = (R' * (P * x.1.2)).trace := by
      calc (x.1.2 * R' * P).trace = (x.1.2 * (R' * P)).trace := by rw [Matrix.mul_assoc]
        _ = ((R' * P) * x.1.2).trace := Matrix.trace_mul_comm _ _
        _ = (R' * (P * x.1.2)).trace := by rw [Matrix.mul_assoc]
    rw [hA, hB, ← Matrix.trace_sub]
    have hNeg : R' * (Q * x.1.1) - R' * (P * x.1.2) = -(R' * Ψ x) := by
      change R' * (Q * x.1.1) - R' * (P * x.1.2) = -(R' * (P * x.1.2 - Q * x.1.1))
      simp only [mul_sub]; abel
    rw [hNeg, Matrix.trace_neg, hZero, neg_zero]
  -- Radical inclusion on the right (`ker Ψ ↦ RR`)
  have hRadR : ∀ x ∈ LinearMap.ker Ψ,
      let R₀' := Einv * x.1.1
      R₀' ∈ RR ∧ rightLift E F R₀' = x.1 ∧ ∀ R' ∈ RR, omegaForm E F R₀' R' = 0 := by
    intro x hx
    dsimp only
    have hPYQX : P * x.1.2 = Q * x.1.1 := sub_eq_zero.mp hx
    have hER₀ : E * (Einv * x.1.1) = x.1.1 := by rw [← Matrix.mul_assoc, hE_mul_inv, one_mul]
    have hFR₀ : F * (Einv * x.1.1) = x.1.2 := by
      calc F * (Einv * x.1.1) = (F * Einv) * x.1.1 := (Matrix.mul_assoc _ _ _).symm
        _ = (Pinv * Q) * x.1.1 := by rw [← hPQ_FE]
        _ = Pinv * (Q * x.1.1) := Matrix.mul_assoc _ _ _
        _ = Pinv * (P * x.1.2) := by rw [← hPYQX]
        _ = (Pinv * P) * x.1.2 := (Matrix.mul_assoc _ _ _).symm
        _ = x.1.2 := by rw [hP_inv_mul, one_mul]
    have hLift : rightLift E F (Einv * x.1.1) = x.1 := Prod.ext hER₀ hFR₀
    have hMem : Einv * x.1.1 ∈ RR := by
      rintro M ⟨y, rfl⟩
      calc (Einv * x.1.1 * (y.1.1 * F - y.1.2 * E)).trace
          = ((y.1.1 * F - y.1.2 * E) * (Einv * x.1.1)).trace := Matrix.trace_mul_comm _ _
        _ = (y.1.1 * (F * (Einv * x.1.1)) - y.1.2 * (E * (Einv * x.1.1))).trace := by
              congr 1; simp only [sub_mul, Matrix.mul_assoc]
        _ = (y.1.1 * x.1.2 - y.1.2 * x.1.1).trace := by rw [hER₀, hFR₀]
        _ = pairSymp n K y.1 x.1 := rfl
        _ = 0 := hIso y.1 y.2 x.1 x.2
    refine ⟨hMem, hLift, fun R' hR' => ?_⟩
    have hPhi_mem : Φ x ∈ LinearMap.range Φ := ⟨x, rfl⟩
    have hZero : (R' * Φ x).trace = 0 := hR' (Φ x) hPhi_mem
    change (Einv * x.1.1 * E * R' * F - Einv * x.1.1 * F * R' * E).trace = 0
    rw [Matrix.trace_sub]
    have hA : (Einv * x.1.1 * E * R' * F).trace = (R' * (x.1.2 * E)).trace := by
      calc (Einv * x.1.1 * E * R' * F).trace
          = ((Einv * x.1.1) * (E * R' * F)).trace := by simp only [Matrix.mul_assoc]
        _ = ((E * R' * F) * (Einv * x.1.1)).trace := Matrix.trace_mul_comm _ _
        _ = (E * (R' * (F * (Einv * x.1.1)))).trace := by simp only [Matrix.mul_assoc]
        _ = ((R' * (F * (Einv * x.1.1))) * E).trace := Matrix.trace_mul_comm _ _
        _ = (R' * (x.1.2 * E)).trace := by rw [hFR₀, Matrix.mul_assoc]
    have hB : (Einv * x.1.1 * F * R' * E).trace = (R' * (x.1.1 * F)).trace := by
      calc (Einv * x.1.1 * F * R' * E).trace
          = ((Einv * x.1.1) * (F * R' * E)).trace := by simp only [Matrix.mul_assoc]
        _ = ((F * R' * E) * (Einv * x.1.1)).trace := Matrix.trace_mul_comm _ _
        _ = (F * (R' * (E * (Einv * x.1.1)))).trace := by simp only [Matrix.mul_assoc]
        _ = ((R' * (E * (Einv * x.1.1))) * F).trace := Matrix.trace_mul_comm _ _
        _ = (R' * (x.1.1 * F)).trace := by rw [hER₀, Matrix.mul_assoc]
    rw [hA, hB, ← Matrix.trace_sub]
    have hNeg : R' * (x.1.2 * E) - R' * (x.1.1 * F) = -(R' * Φ x) := by
      change R' * (x.1.2 * E) - R' * (x.1.1 * F) = -(R' * (x.1.1 * F - x.1.2 * E))
      simp only [mul_sub]; abel
    rw [hNeg, Matrix.trace_neg, hZero, neg_zero]
  -- Part 1a: `X ⊓ Ysub = (ker Φ).map X.subtype`
  have hInterL : X ⊓ Ysub = (LinearMap.ker Φ).map X.subtype := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨hzX, ⟨R, _, rfl⟩⟩
      refine ⟨⟨leftLift P Q R, hzX⟩, ?_, rfl⟩
      change (R * P) * F - (R * Q) * E = 0
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hComm, sub_self]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hR₀, hLift, _⟩ := hRadL x hx
      exact ⟨x.2, ⟨x.1.1 * Pinv, hR₀, hLift⟩⟩
  -- Part 1b: `X ⊓ W' = (ker Ψ).map X.subtype`
  have hInterR : X ⊓ W' = (LinearMap.ker Ψ).map X.subtype := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨hzX, ⟨R', _, rfl⟩⟩
      refine ⟨⟨rightLift E F R', hzX⟩, ?_, rfl⟩
      change P * (F * R') - Q * (E * R') = 0
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hComm, sub_self]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hR₀', hLift, _⟩ := hRadR x hx
      exact ⟨x.2, ⟨Einv * x.1.1, hR₀', hLift⟩⟩
  -- Injectivity of `leftLift P Q` and `rightLift E F`
  have hInjL : Function.Injective (leftLift P Q) := fun R₁ R₂ h => by
    have h1 : R₁ * P = R₂ * P := congrArg Prod.fst h
    calc R₁ = (R₁ * P) * Pinv := by rw [Matrix.mul_assoc, hP_mul_inv, mul_one]
      _ = (R₂ * P) * Pinv := by rw [h1]
      _ = R₂ := by rw [Matrix.mul_assoc, hP_mul_inv, mul_one]
  have hInjR : Function.Injective (rightLift E F) := fun R₁ R₂ h => by
    have h1 : E * R₁ = E * R₂ := congrArg Prod.fst h
    calc R₁ = Einv * (E * R₁) := by rw [← Matrix.mul_assoc, hE_inv_mul, one_mul]
      _ = Einv * (E * R₂) := by rw [h1]
      _ = R₂ := by rw [← Matrix.mul_assoc, hE_inv_mul, one_mul]
  have hDimY : Module.finrank K Ysub = Module.finrank K RL :=
    (Submodule.equivMapOfInjective (leftLift P Q) hInjL RL).symm.finrank_eq
  have hDimW' : Module.finrank K W' = Module.finrank K RR :=
    (Submodule.equivMapOfInjective (rightLift E F) hInjR RR).symm.finrank_eq
  have hDimRL : Module.finrank K RL + Module.finrank K (LinearMap.range Ψ) =
      (Fintype.card n) ^ 2 := finrank_traceOrth_add (LinearMap.range Ψ)
  have hDimRR : Module.finrank K RR + Module.finrank K (LinearMap.range Φ) =
      (Fintype.card n) ^ 2 := finrank_traceOrth_add (LinearMap.range Φ)
  have hRN_Phi := LinearMap.finrank_range_add_finrank_ker Φ
  have hRN_Psi := LinearMap.finrank_range_add_finrank_ker Ψ
  have hDimInterL : Module.finrank K (X ⊓ Ysub : Submodule K (PairMat n K)) =
      Module.finrank K (LinearMap.ker Φ) := by
    rw [hInterL]
    exact (Submodule.equivMapOfInjective X.subtype Subtype.val_injective _).symm.finrank_eq
  have hDimInterR : Module.finrank K (X ⊓ W' : Submodule K (PairMat n K)) =
      Module.finrank K (LinearMap.ker Ψ) := by
    rw [hInterR]
    exact (Submodule.equivMapOfInjective X.subtype Subtype.val_injective _).symm.finrank_eq
  -- Orthogonality: `X ≤ sympOrth (X ⊔ Ysub)` and `W' ≤ sympOrth (X ⊔ Ysub)`
  have hX_orth_Y : ∀ x ∈ X, ∀ y ∈ Ysub, pairSymp n K x y = 0 := by
    intro x hx y hy
    rcases hy with ⟨R, hR, rfl⟩
    have hPsi_mem : Ψ ⟨x, hx⟩ ∈ LinearMap.range Ψ := ⟨⟨x, hx⟩, rfl⟩
    have h0 : (R * Ψ ⟨x, hx⟩).trace = 0 := hR _ hPsi_mem
    change (x.1 * (R * Q) - x.2 * (R * P)).trace = 0
    rw [Matrix.trace_sub]
    have h1 : (x.1 * (R * Q)).trace = (R * (Q * x.1)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h2 : (x.2 * (R * P)).trace = (R * (P * x.2)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_sub]
    have hNeg : R * (Q * x.1) - R * (P * x.2) = -(R * Ψ ⟨x, hx⟩) := by
      change R * (Q * x.1) - R * (P * x.2) = -(R * (P * x.2 - Q * x.1))
      simp only [mul_sub]; abel
    rw [hNeg, Matrix.trace_neg, h0, neg_zero]
  have hX_orth_W : X ≤ sympOrth (X ⊔ Ysub) := by
    intro x hx w hw
    rcases Submodule.mem_sup.mp hw with ⟨x', hx', y, hy, rfl⟩
    rw [map_add, hIso x hx x' hx', hX_orth_Y x hx y hy, add_zero]
  have hW'_orth_W : W' ≤ sympOrth (X ⊔ Ysub) := by
    rintro _ ⟨R', hR', rfl⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    have h1 : pairSymp n K (rightLift E F R') x = 0 := by
      have hPhi_mem : Φ ⟨x, hx⟩ ∈ LinearMap.range Φ := ⟨⟨x, hx⟩, rfl⟩
      have h0 : (R' * Φ ⟨x, hx⟩).trace = 0 := hR' _ hPhi_mem
      change ((E * R') * x.2 - (F * R') * x.1).trace = 0
      rw [Matrix.trace_sub]
      have ha : ((E * R') * x.2).trace = (R' * (x.2 * E)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have hb : ((F * R') * x.1).trace = (R' * (x.1 * F)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [ha, hb, ← Matrix.trace_sub]
      have hNeg : R' * (x.2 * E) - R' * (x.1 * F) = -(R' * Φ ⟨x, hx⟩) := by
        change R' * (x.2 * E) - R' * (x.1 * F) = -(R' * (x.1 * F - x.2 * E))
        simp only [mul_sub]; abel
      rw [hNeg, Matrix.trace_neg, h0, neg_zero]
    have h2 : pairSymp n K (rightLift E F R') y = 0 := by
      rcases hy with ⟨R, _, rfl⟩
      change ((E * R') * (R * Q) - (F * R') * (R * P)).trace = 0
      rw [Matrix.trace_sub]
      have ha : ((E * R') * (R * Q)).trace = (R * (Q * E) * R').trace := by
        calc ((E * R') * (R * Q)).trace = (E * (R' * R * Q)).trace := by simp only [Matrix.mul_assoc]
          _ = ((R' * R * Q) * E).trace := Matrix.trace_mul_comm _ _
          _ = (R' * (R * (Q * E))).trace := by simp only [Matrix.mul_assoc]
          _ = (R * (Q * E) * R').trace := Matrix.trace_mul_comm _ _
      have hb : ((F * R') * (R * P)).trace = (R * (P * F) * R').trace := by
        calc ((F * R') * (R * P)).trace = (F * (R' * R * P)).trace := by simp only [Matrix.mul_assoc]
          _ = ((R' * R * P) * F).trace := Matrix.trace_mul_comm _ _
          _ = (R' * (R * (P * F))).trace := by simp only [Matrix.mul_assoc]
          _ = (R * (P * F) * R').trace := Matrix.trace_mul_comm _ _
      rw [ha, hb, hComm, sub_self]
    rw [h1, h2, add_zero]
  have hSup_le : X ⊔ W' ≤ sympOrth (X ⊔ Ysub) := sup_le hX_orth_W hW'_orth_W
  have hDimW : Module.finrank K (X ⊔ Ysub : Submodule K (PairMat n K)) +
      Module.finrank K (LinearMap.range Ψ) =
      (Fintype.card n) ^ 2 + Module.finrank K (LinearMap.range Φ) := by
    have hSup := Submodule.finrank_sup_add_finrank_inf_eq X Ysub
    omega
  have hDimXW' : Module.finrank K (X ⊔ W' : Submodule K (PairMat n K)) +
      Module.finrank K (LinearMap.range Φ) =
      (Fintype.card n) ^ 2 + Module.finrank K (LinearMap.range Ψ) := by
    have hSup := Submodule.finrank_sup_add_finrank_inf_eq X W'
    omega
  have hDimOrth := finrank_sympOrth_add (X ⊔ Ysub)
  have hOrthEq : sympOrth (X ⊔ Ysub) = X ⊔ W' :=
    (Submodule.eq_of_le_of_finrank_eq hSup_le (by omega)).symm
  -- Symplectic rank collapse and exact conservation
  have hRkW : pairSympRank (X ⊔ Ysub) = omegaRank P Q RL := by
    rw [sup_comm, pairSympRank_sup_of_le_orth (by rw [sup_comm]; exact hX_orth_W),
      omegaRank_eq_pairSympRank_leftLift]
  have hRkOrth : pairSympRank (sympOrth (X ⊔ Ysub)) = omegaRank E F RR := by
    have hX_orth_orth : X ≤ sympOrth (W' ⊔ X) := by
      rw [sup_comm, ← hOrthEq, sympOrth_sympOrth]
      exact le_sup_left
    rw [hOrthEq, sup_comm, pairSympRank_sup_of_le_orth hX_orth_orth,
      omegaRank_eq_pairSympRank_rightLift]
  have hAmb := pairSympRank_add_ambient_eq (X ⊔ Ysub)
  rw [hRkW, hRkOrth] at hAmb
  refine ⟨hInterL, hInterR, hRadL, hRadR, hOrthEq, ?_⟩
  change 2 * Module.finrank K (LinearMap.range Ψ) + omegaRank P Q RL =
    2 * Module.finrank K (LinearMap.range Φ) + omegaRank E F RR
  omega

private lemma bilinear_rank_le_subspace_add_two_codim {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (B : U →ₗ[K] Module.Dual K U) (U₀ : Submodule K U) :
    Module.finrank K (LinearMap.range B) ≤
      Module.finrank K (LinearMap.range (U₀.subtype.dualMap.comp (B.comp U₀.subtype))) +
        2 * (Module.finrank K U - Module.finrank K U₀) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U₀
  have hdimC : Module.finrank K U₀ + Module.finrank K C = Module.finrank K U :=
    Submodule.finrank_add_eq_of_isCompl hC
  have hrg : LinearMap.range B = U₀.map B ⊔ C.map B := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  let g : Module.Dual K U →ₗ[K] Module.Dual K U₀ := U₀.subtype.dualMap
  let W₁ : Submodule K (Module.Dual K U) := U₀.map B
  have hker_g : Module.finrank K (LinearMap.ker g) = Module.finrank K C := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr (dualMap_subtype_surjective U₀), finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrn
    omega
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl W₁
  have hdimD : Module.finrank K W₁ + Module.finrank K D = Module.finrank K (Module.Dual K U) :=
    Submodule.finrank_add_eq_of_isCompl hD
  let p : Module.Dual K U →ₗ[K] Module.Dual K U :=
    W₁.subtype.comp (Submodule.projectionOnto W₁ D hD)
  let gp : Module.Dual K U →ₗ[K] Module.Dual K U₀ := g.comp p
  have hrn_gp := LinearMap.finrank_range_add_finrank_ker gp
  have hrg_gp : LinearMap.range gp = LinearMap.range (g.comp (B.comp U₀.subtype)) := by
    ext φ
    simp only [gp, p, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨ψ, rfl⟩
      rcases (Submodule.projectionOnto W₁ D hD ψ).2 with ⟨u, hu, huB⟩
      exact ⟨⟨u, hu⟩, by rw [huB]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨B u.1, ?_⟩
      have hmem : B u.1 ∈ W₁ := ⟨u.1, u.2, rfl⟩
      rw [Submodule.projectionOnto_apply_of_mem_left hD hmem]
  have hker_gp_le : LinearMap.ker gp ≤ D ⊔ LinearMap.ker g := by
    intro ψ hψ
    have htop : ψ ∈ W₁ ⊔ D := by rw [hD.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨w, hw, d, hd, rfl⟩
    have hpw : p (w + d) = w := by
      change (Submodule.projectionOnto W₁ D hD (w + d) : Module.Dual K U) = w
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left hD hw,
        Submodule.projectionOnto_apply_of_mem_right hD hd]
      simp
    have hgw : w ∈ LinearMap.ker g := by
      change g w = 0
      rw [← hpw]
      exact hψ
    rw [add_comm]
    exact Submodule.add_mem_sup hd hgw
  have hker_gp_dim : Module.finrank K (LinearMap.ker gp) ≤
      Module.finrank K D + Module.finrank K (LinearMap.ker g) := by
    have h1 := Submodule.finrank_mono hker_gp_le
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (LinearMap.ker g)
    omega
  have hW₁_le : Module.finrank K W₁ ≤
      Module.finrank K (LinearMap.range (g.comp (B.comp U₀.subtype))) + Module.finrank K C := by
    rw [hrg_gp] at hrn_gp
    omega
  have hC_map_le : Module.finrank K (C.map B) ≤ Module.finrank K C := Submodule.finrank_map_le B C
  have hsup_le := Submodule.finrank_sup_add_finrank_inf_eq W₁ (C.map B)
  rw [hrg]
  change Module.finrank K (W₁ ⊔ C.map B : Submodule K (Module.Dual K U)) ≤
    Module.finrank K (LinearMap.range (g.comp (B.comp U₀.subtype))) +
      2 * (Module.finrank K U - Module.finrank K U₀)
  omega

/-- **Skew-Rank Monotonicity for Stage-5 Symplectic Invariants:**
For any superspace `Z₀ ≥ range Ψ_{P, Q}`,
`2 * finrank (range Φ_{E, F}) + omegaRank E F RR = 2 * finrank (range Ψ_{P, Q}) + omegaRank P Q RL ≤ 2 * finrank Z₀ + omegaRank P Q (traceOrth Z₀)`. -/
theorem stage5_symplectic_rank_monotonicity
    (X : Submodule K (PairMat n K)) (hIso : IsSympIsotropic X)
    (P Q E F : Matrix n n K) (hComm : P * F = Q * E)
    (hP : IsUnit P) (hE : IsUnit E)
    (Z₀ : Submodule K (Matrix n n K)) (hZ₀ : LinearMap.range (evalPsi X P Q) ≤ Z₀) :
    2 * Module.finrank K (LinearMap.range (evalPhi X E F)) +
        omegaRank E F (traceOrth (LinearMap.range (evalPhi X E F))) ≤
      2 * Module.finrank K Z₀ + omegaRank P Q (traceOrth Z₀) := by
  let RL := traceOrth (LinearMap.range (evalPsi X P Q))
  have hCons := (stage5_symplectic_conservation X hIso P Q E F hComm hP hE).2.2.2.2.2
  have hOrthSub : traceOrth Z₀ ≤ RL := fun R hR M hM => hR M (hZ₀ hM)
  let U₀ : Submodule K RL := (traceOrth Z₀).comap RL.subtype
  let e : U₀ ≃ₗ[K] traceOrth Z₀ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hOrthSub x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU₀_dim : Module.finrank K U₀ = Module.finrank K (traceOrth Z₀) := e.finrank_eq
  have hFac : U₀.subtype.dualMap.comp ((restrictOmega P Q RL).comp U₀.subtype) =
      e.toLinearMap.dualMap.comp ((restrictOmega P Q (traceOrth Z₀)).comp e.toLinearMap) :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hRkU₀ : Module.finrank K
      (LinearMap.range (U₀.subtype.dualMap.comp ((restrictOmega P Q RL).comp U₀.subtype))) =
      omegaRank P Q (traceOrth Z₀) := by
    rw [hFac]
    have hsurj : Function.Surjective e.toLinearMap := e.surjective
    have hinj : Function.Injective e.toLinearMap.dualMap := fun φ ψ h => LinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := hsurj w
      exact LinearMap.congr_fun h u
    rw [LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    exact (Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq
  have hMono := bilinear_rank_le_subspace_add_two_codim (restrictOmega P Q RL) U₀
  rw [hRkU₀, hU₀_dim] at hMono
  change omegaRank P Q RL ≤
    omegaRank P Q (traceOrth Z₀) + 2 * (Module.finrank K RL - Module.finrank K (traceOrth Z₀)) at hMono
  have hDimRL : Module.finrank K RL + Module.finrank K (LinearMap.range (evalPsi X P Q)) =
      (Fintype.card n) ^ 2 := finrank_traceOrth_add (LinearMap.range (evalPsi X P Q))
  have hDimZ₀ := finrank_traceOrth_add Z₀
  have hDimLe : Module.finrank K (LinearMap.range (evalPsi X P Q)) ≤ Module.finrank K Z₀ :=
    Submodule.finrank_mono hZ₀
  change 2 * Module.finrank K (LinearMap.range (evalPsi X P Q)) + omegaRank P Q RL =
    2 * Module.finrank K (LinearMap.range (evalPhi X E F)) +
      omegaRank E F (traceOrth (LinearMap.range (evalPhi X E F))) at hCons
  omega

end Section4SymplecticConservation

section Section4BAsymmetricTwoRelationPruning

/-! ### Asymmetric Two-Relation Real-Linear Pruning (Zero Symplectic Form) -/

section BipartiteMatchingAndKonig

variable {L R : Type*}

private def IsBipMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, E e.1 e.2) ∧
    Set.InjOn Prod.fst (M : Set (L × R)) ∧
    Set.InjOn Prod.snd (M : Set (L × R))

private def IsMaxBipMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  IsBipMatching E M ∧ ∀ N, IsBipMatching E N → N.card ≤ M.card

private def IsBipVertexCover (E : L → R → Prop) (A : Finset L) (B : Finset R) : Prop :=
  ∀ l r, E l r → l ∈ A ∨ r ∈ B

private lemma isBipMatching_empty (E : L → R → Prop) : IsBipMatching E ∅ := by
  simp [IsBipMatching, Set.InjOn]

private lemma isBipMatching_subset {E : L → R → Prop} {M N : Finset (L × R)}
    (hM : IsBipMatching E M) (hNM : N ⊆ M) : IsBipMatching E N :=
  ⟨fun e he => hM.1 e (hNM he),
   fun _ he _ hf h => hM.2.1 (hNM he) (hNM hf) h,
   fun _ he _ hf h => hM.2.2 (hNM he) (hNM hf) h⟩

private lemma isBipMatching_insert [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {M : Finset (L × R)} (hM : IsBipMatching E M) {a : L} {b : R}
    (hab : E a b) (ha : ∀ e ∈ M, e.1 ≠ a) (hb : ∀ e ∈ M, e.2 ≠ b) :
    IsBipMatching E (insert (a, b) M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hab
    · exact hM.1 e he
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (ha f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (ha e he hef)
      · exact hM.2.1 he hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (hb f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (hb e he hef)
      · exact hM.2.2 he hf hef

private lemma bipMatching_card_le_cover_card [DecidableEq L]
    {E : L → R → Prop} {M : Finset (L × R)} {A : Finset L} {B : Finset R}
    (hM : IsBipMatching E M) (hC : IsBipVertexCover E A B) :
    M.card ≤ A.card + B.card := by
  classical
  let ML := M.filter fun e => e.1 ∈ A
  let MR := M.filter fun e => e.1 ∉ A
  have hL : ML.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro e he f hf hef
      exact hM.2.1 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  have hR : MR.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heM, heA⟩
      exact (hC e.1 e.2 (hM.1 e heM)).resolve_left heA
    · intro e he f hf hef
      exact hM.2.2 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  calc
    M.card = ML.card + MR.card :=
      (Finset.card_filter_add_card_filter_not (s := M) (fun e => e.1 ∈ A)).symm
    _ ≤ A.card + B.card := Nat.add_le_add hL hR

private lemma exists_maxBipMatching [Fintype L] [Fintype R] (E : L → R → Prop) :
    ∃ M, IsMaxBipMatching E M := by
  classical
  let candidates : Finset (Finset (L × R)) := Finset.univ.filter (IsBipMatching E)
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, isBipMatching_empty]⟩
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM).2, ?_⟩
  intro N hN
  exact hmax N (by simp [candidates, hN])

private lemma exists_maxBipMatching_min_cost [Fintype L] [Fintype R] (E : L → R → Prop)
    (cost : Finset (L × R) → ℕ) :
    ∃ M, IsMaxBipMatching E M ∧
      ∀ N, IsBipMatching E N → N.card = M.card → cost M ≤ cost N := by
  classical
  obtain ⟨M₀, hM₀, hmax₀⟩ := exists_maxBipMatching E
  let candidates : Finset (Finset (L × R)) :=
    Finset.univ.filter fun N => IsBipMatching E N ∧ N.card = M₀.card
  have hne : candidates.Nonempty := ⟨M₀, by simp [candidates, hM₀]⟩
  obtain ⟨M, hM, hmin⟩ := candidates.exists_min_image cost hne
  have hM' : IsBipMatching E M ∧ M.card = M₀.card := (Finset.mem_filter.mp hM).2
  refine ⟨M, ⟨hM'.1, ?_⟩, ?_⟩
  · intro N hN; rw [hM'.2]; exact hmax₀ N hN
  · intro N hN hcard; exact hmin N (by simp [candidates, hN, hcard, hM'.2])

private lemma exists_bipMatching_saturating_left_of_card_lt [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : L → R → Prop}
    {M N : Finset (L × R)} (hM : IsBipMatching E M) (hN : IsBipMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsBipMatching E Q ∧ Q.card = N.card ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  let family : Finset (Finset (L × R)) :=
    Finset.univ.filter fun Q => IsBipMatching E Q ∧ Q.card = N.card
  have hNfamily : N ∈ family := by simp [family, hN]
  obtain ⟨Q, hQfamily, hQmax⟩ :=
    family.exists_max_image (fun Q => (Q ∩ M).card) ⟨N, hNfamily⟩
  have hQ : IsBipMatching E Q ∧ Q.card = N.card := (Finset.mem_filter.mp hQfamily).2
  refine ⟨Q, hQ.1, hQ.2, ?_⟩
  intro a ha
  by_contra haQ
  obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp ha
  have hfree : ∀ e ∈ Q, e.1 ≠ m.1 := fun e he heq => haQ (Finset.mem_image.mpr ⟨e, he, heq⟩)
  have hmQ : m ∉ Q := fun hm => hfree m hm rfl
  have hexternal : ∃ e ∈ Q, e ∉ M := by
    by_contra h
    have hQM : Q ⊆ M := fun e he => by by_contra heM; exact h ⟨e, he, heM⟩
    have := Finset.card_le_card hQM
    omega
  have hremove : ∃ e ∈ Q, e ∉ M ∧ ∀ f ∈ Q, f.2 = m.2 → f = e := by
    by_cases hright : ∃ e ∈ Q, e.2 = m.2
    · obtain ⟨e, heQ, he⟩ := hright
      have heM : e ∉ M := fun heM => hmQ (hM.2.2 heM hmM he ▸ heQ)
      exact ⟨e, heQ, heM, fun f hf hfm => hQ.1.2.2 hf heQ (hfm.trans he.symm)⟩
    · obtain ⟨e, heQ, heM⟩ := hexternal
      exact ⟨e, heQ, heM, fun f hf hfm => False.elim (hright ⟨f, hf, hfm⟩)⟩
  obtain ⟨e, heQ, heM, he_unique⟩ := hremove
  let Q' := insert m (Q.erase e)
  have hQ'match : IsBipMatching E Q' := by
    apply isBipMatching_insert (isBipMatching_subset hQ.1 (Finset.erase_subset e Q)) (hM.1 m hmM)
    · intro f hf; exact hfree f (Finset.mem_of_mem_erase hf)
    · intro f hf hfm; exact (Finset.mem_erase.mp hf).1 (he_unique f (Finset.mem_of_mem_erase hf) hfm)
  have hmQerase : m ∉ Q.erase e := fun hm => hmQ (Finset.mem_of_mem_erase hm)
  have hQ'card : Q'.card = N.card := by
    dsimp [Q']
    rw [Finset.card_insert_of_notMem hmQerase, Finset.card_erase_of_mem heQ]
    have : 0 < Q.card := Finset.card_pos.mpr ⟨e, heQ⟩
    omega
  have hQ'family : Q' ∈ family := by simp [family, hQ'match, hQ'card]
  have hinter : Q' ∩ M = insert m (Q ∩ M) := by
    ext f
    simp only [Q', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hfQ⟩, hfM⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hfQ, hfM⟩
    · rintro (rfl | ⟨hfQ, hfM⟩)
      · exact ⟨Or.inl rfl, hmM⟩
      · exact ⟨Or.inr ⟨fun hfe => heM (hfe ▸ hfM), hfQ⟩, hfM⟩
  have hmInter : m ∉ Q ∩ M := fun hm => hmQ (Finset.mem_inter.mp hm).1
  have hstrict : (Q ∩ M).card < (Q' ∩ M).card := by
    rw [hinter, Finset.card_insert_of_notMem hmInter]
    omega
  exact (not_lt_of_ge (hQmax Q' hQ'family)) hstrict

private lemma exists_bipMatching_one_larger_saturating_left [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : L → R → Prop}
    {M N : Finset (L × R)} (hM : IsBipMatching E M) (hN : IsBipMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsBipMatching E Q ∧ Q.card = M.card + 1 ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  obtain ⟨N', hN'N, hN'card⟩ :=
    Finset.exists_subset_card_eq (show M.card + 1 ≤ N.card by omega)
  obtain ⟨Q, hQ, hQcard, hQM⟩ :=
    exists_bipMatching_saturating_left_of_card_lt hM (isBipMatching_subset hN hN'N) (by omega)
  exact ⟨Q, hQ, hQcard.trans hN'card, hQM⟩

private lemma isMaxBipMatching_rightBlock_of_min_crossing [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : L → R → Prop}
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a)
    {M : Finset (L × R)} (hM : IsMaxBipMatching E M)
    (hmin : ∀ N : Finset (L × R), IsMaxBipMatching E N →
      (M.filter fun e => P e.1 ∧ ¬Q e.2).card ≤ (N.filter fun e => P e.1 ∧ ¬Q e.2).card) :
    IsMaxBipMatching (fun a b => E a b ∧ Q b) (M.filter fun e => Q e.2) := by
  classical
  let α := M.filter fun e => Q e.2
  let T := M \ α
  have hαM : α ⊆ M := Finset.filter_subset _ _
  have hα : IsBipMatching (fun a b => E a b ∧ Q b) α :=
    ⟨fun e he => ⟨hM.1.1 e (hαM he), (Finset.mem_filter.mp he).2⟩,
     (isBipMatching_subset hM.1 hαM).2⟩
  refine ⟨hα, ?_⟩
  intro N hN
  by_contra hlarge
  have hlarge' : α.card < N.card := Nat.lt_of_not_ge hlarge
  obtain ⟨B, hB, hBcard, hBleft⟩ :=
    exists_bipMatching_one_larger_saturating_left hα hN hlarge'
  have hBE : IsBipMatching E B := ⟨fun e he => (hB.1 e he).1, hB.2⟩
  have hT : IsBipMatching E T := isBipMatching_subset hM.1 Finset.sdiff_subset
  have hTnotQ : ∀ e ∈ T, ¬Q e.2 := fun e he hQ =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hQ⟩)
  let D := T.filter fun e => e.1 ∈ B.image Prod.fst
  let U := T \ D
  let M' := U ∪ B
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hUM : U ⊆ M := fun e he => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
  have hDcross : ∀ e ∈ D, P e.1 ∧ ¬Q e.2 := by
    intro e he
    have heT := hDT he
    obtain ⟨b, hbB, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    refine ⟨?_, hTnotQ e heT⟩
    have hbP := hblock b.1 b.2 (hB.1 b hbB).1 (hB.1 b hbB).2
    simpa only [hb] using hbP
  have hDleft : D.image Prod.fst ⊆ B.image Prod.fst \ α.image Prod.fst := by
    intro a ha
    obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp heD).2, ?_⟩
    intro heα
    obtain ⟨f, hfα, hfe⟩ := Finset.mem_image.mp heα
    have heM : e ∈ M := (Finset.mem_sdiff.mp (hDT heD)).1
    have hfe' : f = e := hM.1.2.1 (hαM hfα) heM hfe
    exact (Finset.mem_sdiff.mp (hDT heD)).2 (hfe' ▸ hfα)
  have hDcard : D.card ≤ 1 := by
    have hDinj : Set.InjOn Prod.fst (↑D : Set (L × R)) :=
      fun _ he _ hf h => hT.2.1 (hDT he) (hDT hf) h
    have hc := Finset.card_le_card hDleft
    rw [Finset.card_image_of_injOn hDinj, Finset.card_sdiff_of_subset hBleft,
      Finset.card_image_of_injOn hB.2.1, Finset.card_image_of_injOn hα.2.1] at hc
    omega
  have hUBleft : ∀ u ∈ U, ∀ b ∈ B, u.1 ≠ b.1 := by
    intro u hu b hb hub
    have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
    have huD : u ∈ D := Finset.mem_filter.mpr ⟨huT, Finset.mem_image.mpr ⟨b, hb, hub.symm⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 huD
  have hUBright : ∀ u ∈ U, ∀ b ∈ B, u.2 ≠ b.2 := by
    intro u hu b hb hub
    apply hTnotQ u (Finset.mem_sdiff.mp hu).1
    rw [hub]
    exact (hB.1 b hb).2
  have hU : IsBipMatching E U := isBipMatching_subset hM.1 hUM
  have hM'match : IsBipMatching E M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hU.1 e he
      · exact hBE.1 e he
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp hf with hf | hf
      · exact hU.2.1 he hf hef
      · exact False.elim (hUBleft e he f hf hef)
      · exact False.elim (hUBleft f hf e he hef.symm)
      · exact hBE.2.1 he hf hef
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp hf with hf | hf
      · exact hU.2.2 he hf hef
      · exact False.elim (hUBright e he f hf hef)
      · exact False.elim (hUBright f hf e he hef.symm)
      · exact hBE.2.2 he hf hef
  have hUBdisjoint : Disjoint U B :=
    Finset.disjoint_left.mpr fun e heU heB => hUBleft e heU e heB rfl
  have hM'card : M'.card + D.card = M.card + 1 := by
    have hpart := Finset.card_sdiff_add_card_eq_card hαM
    have hpart' := Finset.card_sdiff_add_card_eq_card hDT
    have hunion := Finset.card_union_of_disjoint hUBdisjoint
    change M'.card = U.card + B.card at hunion
    change T.card + α.card = M.card at hpart
    change U.card + D.card = T.card at hpart'
    omega
  have hM'le : M'.card ≤ M.card := hM.2 M' hM'match
  have hDeq : D.card = 1 := by omega
  have hM'eq : M'.card = M.card := by omega
  have hM'max : IsMaxBipMatching E M' := ⟨hM'match, fun N' hN' => by rw [hM'eq]; exact hM.2 N' hN'⟩
  let C := M.filter fun e => P e.1 ∧ ¬Q e.2
  have hDC : D ⊆ C := fun e he => Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp (hDT he)).1, hDcross e he⟩
  have hcost : M'.filter (fun e => P e.1 ∧ ¬Q e.2) = C \ D := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hPe, hnQe⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_union.mp he with heU | heB
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hUM heU, hPe, hnQe⟩, (Finset.mem_sdiff.mp heU).2⟩
      · exact False.elim (hnQe (hB.1 e heB).2)
    · intro he
      obtain ⟨heC, heD⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heM, hPe, hnQe⟩ := Finset.mem_filter.mp heC
      have heT : e ∈ T := Finset.mem_sdiff.mpr
        ⟨heM, fun heα => hnQe (Finset.mem_filter.mp heα).2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨heT, heD⟩)), hPe, hnQe⟩
  have hmin' := hmin M' hM'max
  rw [hcost] at hmin'
  have hpart := Finset.card_sdiff_add_card_eq_card hDC
  change C.card ≤ (C \ D).card at hmin'
  omega

private def swapBipMatching [DecidableEq L] [DecidableEq R] (M : Finset (L × R)) : Finset (R × L) :=
  M.image Prod.swap

private lemma mem_swapBipMatching [DecidableEq L] [DecidableEq R]
    {M : Finset (L × R)} {e : R × L} :
    e ∈ swapBipMatching M ↔ e.swap ∈ M := by
  simp only [swapBipMatching, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩; simpa using hf
  · intro h; exact ⟨e.swap, h, by simp⟩

private lemma isBipMatching_swap [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {M : Finset (L × R)} (hM : IsBipMatching E M) :
    IsBipMatching (fun b a => E a b) (swapBipMatching M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact hM.1 f hf
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg Prod.swap (hM.2.2 he' hf' hef)
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg Prod.swap (hM.2.1 he' hf' hef)

private lemma isMaxBipMatching_swap [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {M : Finset (L × R)} (hM : IsMaxBipMatching E M) :
    IsMaxBipMatching (fun b a => E a b) (swapBipMatching M) := by
  refine ⟨isBipMatching_swap hM.1, fun N hN => ?_⟩
  have h := hM.2 (swapBipMatching N) (isBipMatching_swap hN)
  simpa only [swapBipMatching, Finset.card_image_of_injective _ Prod.swap_injective] using h

private lemma exists_maxBipMatching_with_max_blocks [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : L → R → Prop}
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a) :
    ∃ M : Finset (L × R), IsMaxBipMatching E M ∧
      IsMaxBipMatching (fun a b => E a b ∧ Q b) (M.filter fun e => Q e.2) ∧
      IsMaxBipMatching (fun a b => E a b ∧ ¬P a) (M.filter fun e => ¬P e.1) := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_maxBipMatching_min_cost E
    (fun N => (N.filter fun e => P e.1 ∧ ¬Q e.2).card)
  have hmin' : ∀ N : Finset (L × R), IsMaxBipMatching E N →
      (M.filter fun e => P e.1 ∧ ¬Q e.2).card ≤ (N.filter fun e => P e.1 ∧ ¬Q e.2).card :=
    fun N hN => hmin N hN.1 (Nat.le_antisymm (hM.2 N hN.1) (hN.2 M hM.1))
  have hright := isMaxBipMatching_rightBlock_of_min_crossing P Q hblock hM hmin'
  have hblock' : ∀ b a, E a b → ¬P a → ¬Q b := fun b a he hnP hQ => hnP (hblock a b he hQ)
  have hmin'' : ∀ N : Finset (R × L), IsMaxBipMatching (fun b a => E a b) N →
      ((swapBipMatching M).filter fun e => ¬Q e.1 ∧ ¬¬P e.2).card ≤
        (N.filter fun e => ¬Q e.1 ∧ ¬¬P e.2).card := by
    intro N hN
    have h := hmin' (swapBipMatching N) (isMaxBipMatching_swap hN)
    have h1 : ((swapBipMatching M).filter fun e => ¬Q e.1 ∧ ¬¬P e.2).card =
        (M.filter fun e => P e.1 ∧ ¬Q e.2).card := by
      have heq : (swapBipMatching M).filter (fun e => ¬Q e.1 ∧ ¬¬P e.2) =
          swapBipMatching (M.filter fun e => P e.1 ∧ ¬Q e.2) := by
        ext ⟨r, l⟩; simp [mem_swapBipMatching, and_comm]
      rw [heq, swapBipMatching, Finset.card_image_of_injective _ Prod.swap_injective]
    have h2 : (N.filter fun e => ¬Q e.1 ∧ ¬¬P e.2).card =
        ((swapBipMatching N).filter fun e => P e.1 ∧ ¬Q e.2).card := by
      have heq : (swapBipMatching N).filter (fun e => P e.1 ∧ ¬Q e.2) =
          swapBipMatching (N.filter fun e => ¬Q e.1 ∧ ¬¬P e.2) := by
        ext ⟨l, r⟩; simp [mem_swapBipMatching, and_comm]
      rw [heq, swapBipMatching, Finset.card_image_of_injective _ Prod.swap_injective]
    omega
  have hleft_swap := isMaxBipMatching_rightBlock_of_min_crossing
    (fun b => ¬Q b) (fun a => ¬P a) hblock' (isMaxBipMatching_swap hM) hmin''
  have hleft := isMaxBipMatching_swap hleft_swap
  have hfilt : swapBipMatching ((swapBipMatching M).filter fun e => ¬P e.2) =
      M.filter fun e => ¬P e.1 := by
    ext ⟨l, r⟩; simp [mem_swapBipMatching]
  rw [hfilt] at hleft
  exact ⟨M, hM, hright, hleft⟩

private lemma exists_min_bipVertexCover [Fintype L] [Fintype R] (E : L → R → Prop) :
    ∃ A : Finset L, ∃ B : Finset R, IsBipVertexCover E A B ∧
      ∀ A' B', IsBipVertexCover E A' B' → A.card + B.card ≤ A'.card + B'.card := by
  classical
  let covers : Finset (Finset L × Finset R) :=
    Finset.univ.filter fun p => IsBipVertexCover E p.1 p.2
  have hne : covers.Nonempty :=
    ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l _ _ => Or.inl (Finset.mem_univ l)⟩⟩
  obtain ⟨p, hp, hleast⟩ := covers.exists_min_image (fun p => p.1.card + p.2.card) hne
  exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, fun A' B' hC =>
    hleast (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)⟩

private lemma min_cover_left_hall [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {A : Finset L} {B : Finset R}
    (hC : IsBipVertexCover E A B)
    (hmin : ∀ A' B', IsBipVertexCover E A' B' → A.card + B.card ≤ A'.card + B'.card) :
    ∃ f : A → R, Function.Injective f ∧ ∀ a : A, E (a : L) (f a) ∧ f a ∉ B := by
  classical
  let t : A → Finset R := fun a => Finset.univ.filter fun r => E a r ∧ r ∉ B
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset L := s.image fun a : A => (a : L)
    let T : Finset R := s.biUnion t
    have hSA : S ⊆ A := fun l hl => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl; exact a.property
    have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hdisj : Disjoint B T := Finset.disjoint_left.mpr fun r hrB hrT => by
      obtain ⟨a, _, hra⟩ := Finset.mem_biUnion.mp hrT
      exact (Finset.mem_filter.mp hra).2.2 hrB
    have hreplace : IsBipVertexCover E (A \ S) (B ∪ T) := by
      intro l r hlr
      by_cases hlS : l ∈ S
      · by_cases hrB : r ∈ B
        · exact Or.inr (Finset.mem_union_left _ hrB)
        · right; apply Finset.mem_union_right
          obtain ⟨a, has, hal⟩ := Finset.mem_image.mp hlS
          exact Finset.mem_biUnion.mpr ⟨a, has, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal ▸ hlr, hrB⟩⟩
      · rcases hC l r hlr with hlA | hrB
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlA, hlS⟩)
        · exact Or.inr (Finset.mem_union_left _ hrB)
    have hbound := hmin (A \ S) (B ∪ T) hreplace
    rw [Finset.card_union_of_disjoint hdisj] at hbound
    have hsplit := Finset.card_sdiff_add_card_eq_card hSA
    rw [hScard] at hsplit
    change s.card ≤ T.card
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨f, hfinj, fun a => (Finset.mem_filter.mp (hf a)).2⟩

private lemma konig_vertexCover_of_maxBipMatching [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMaxBipMatching E M) :
    ∃ A : Finset L, ∃ B : Finset R,
      IsBipVertexCover E A B ∧ A.card + B.card = M.card ∧
      (∀ l ∈ A, ∃ r, E l r) ∧ (∀ r ∈ B, ∃ l, E l r) := by
  classical
  obtain ⟨A, B, hC, hmin⟩ := exists_min_bipVertexCover E
  obtain ⟨f, hfinj, hf⟩ := min_cover_left_hall hC hmin
  have hCsym : IsBipVertexCover (fun r l => E l r) B A := fun r l hlr => (hC l r hlr).symm
  have hminsym : ∀ B' A', IsBipVertexCover (fun r l => E l r) B' A' →
      B.card + A.card ≤ B'.card + A'.card := fun B' A' hC' => by
    have := hmin A' B' fun l r hlr => (hC' r l hlr).symm; omega
  obtain ⟨g, hginj, hg⟩ := min_cover_left_hall hCsym hminsym
  let P : Finset (L × R) := Finset.univ.image fun a : A => ((a : L), f a)
  let Q : Finset (L × R) := Finset.univ.image fun b : B => (g b, (b : R))
  have hP : IsBipMatching E P := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he; exact (hf a).1
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      exact congrArg (fun x : A => ((x : L), f x)) (Subtype.ext heq)
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      exact congrArg (fun x : A => ((x : L), f x)) (hfinj heq)
  have hQ : IsBipMatching E Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he; exact (hg b).1
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      exact congrArg (fun x : B => (g x, (x : R))) (hginj heq)
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      exact congrArg (fun x : B => (g x, (x : R))) (Subtype.ext heq)
  have hcrossL : ∀ e ∈ P, ∀ e' ∈ Q, e.1 ≠ e'.1 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change (a : L) = g b at heq
    exact (hg b).2 (heq ▸ a.property)
  have hcrossR : ∀ e ∈ P, ∀ e' ∈ Q, e.2 ≠ e'.2 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change f a = (b : R) at heq
    exact (hf a).2 (heq ▸ b.property)
  have hPQ : IsBipMatching E (P ∪ Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hP.1 e he
      · exact hQ.1 e he
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.1 he he' heq
      · exact False.elim (hcrossL e he e' he' heq)
      · exact False.elim (hcrossL e' he' e he heq.symm)
      · exact hQ.2.1 he he' heq
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.2 he he' heq
      · exact False.elim (hcrossR e he e' he' heq)
      · exact False.elim (hcrossR e' he' e he heq.symm)
      · exact hQ.2.2 he he' heq
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun e he he' => hcrossL e he e he' rfl
  have hPcard : P.card = A.card := by
    rw [Finset.card_image_of_injective _ (fun a a' h => Subtype.ext (congrArg Prod.fst h))]; simp
  have hQcard : Q.card = B.card := by
    rw [Finset.card_image_of_injective _ (fun b b' h => Subtype.ext (congrArg Prod.snd h))]; simp
  have hNcard : (P ∪ Q).card = A.card + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hQcard]
  have hupper : A.card + B.card ≤ M.card := hNcard ▸ hM.2 (P ∪ Q) hPQ
  have hcard : A.card + B.card = M.card := Nat.le_antisymm hupper (bipMatching_card_le_cover_card hM.1 hC)
  refine ⟨A, B, hC, hcard, ?_, ?_⟩
  · intro l hl
    by_contra h
    have hreplace : IsBipVertexCover E (A.erase l) B := fun x r hxr => by
      rcases hC x r hxr with hx | hr
      · left; exact Finset.mem_erase.mpr ⟨fun hxl => h ⟨r, hxl ▸ hxr⟩, hx⟩
      · exact Or.inr hr
    have hbound := hmin (A.erase l) B hreplace
    have herase := Finset.card_erase_add_one hl
    omega
  · intro r hr
    by_contra h
    have hreplace : IsBipVertexCover E A (B.erase r) := fun l y hly => by
      rcases hC l y hly with hl | hy
      · exact Or.inl hl
      · right; exact Finset.mem_erase.mpr ⟨fun hyr => h ⟨l, hyr ▸ hly⟩, hy⟩
    have hbound := hmin A (B.erase r) hreplace
    have herase := Finset.card_erase_add_one hr
    omega

end BipartiteMatchingAndKonig

section MaxSupportKernelAndGenericRank

/-- Support predicate for real matrices over `I × J`. -/
def MatSupportedOn {I J : Type*} (T : Set (I × J)) (D : Matrix I J ℝ) : Prop :=
  ∀ s j, (s, j) ∉ T → D s j = 0

private def rectSingleMat {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : I) (j : J) : Matrix I J ℝ :=
  fun i k => if i = s ∧ k = j then 1 else 0

private lemma rectSingleMat_mulVec {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : I) (j : J) (w : J → ℝ) :
    rectSingleMat s j *ᵥ w = w j • Pi.single s 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rectSingleMat, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = s
  · subst hi
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]

/-- **Maximal-Rank Support Kernel Law (`max_support_kernel_vanish`):**
If `D : Matrix I J ℝ` maximizes rank among all real matrices supported on `T ⊆ I × J`, then for
every `x ∈ ker D`, `y ∈ ker Dᵀ`, and `(s, j) ∈ T`, we have `x j * y s = 0`. -/
theorem max_support_kernel_vanish {I J : Type*} [Fintype I] [Fintype J]
    {T : Set (I × J)} {D : Matrix I J ℝ}
    (hD : MatSupportedOn T D)
    (hmax : ∀ A : Matrix I J ℝ, MatSupportedOn T A → A.rank ≤ D.rank)
    {x : J → ℝ} {y : I → ℝ}
    (hx : D *ᵥ x = 0) (hy : Dᵀ *ᵥ y = 0)
    {s : I} {j : J} (hsj : (s, j) ∈ T) :
    x j * y s = 0 := by
  classical
  by_contra hxy
  have hxj : x j ≠ 0 := fun h => hxy (by rw [h, zero_mul])
  have hys : y s ≠ 0 := fun h => hxy (by rw [h, mul_zero])
  let E : Matrix I J ℝ := D + rectSingleMat s j
  let e : I → ℝ := Pi.single s 1
  have hEw : ∀ w : J → ℝ, E.mulVecLin w = D.mulVecLin w + w j • e := fun w => by
    change (D + rectSingleMat s j) *ᵥ w = D *ᵥ w + w j • e
    rw [Matrix.add_mulVec, rectSingleMat_mulVec]
  have he : e ∈ LinearMap.range E.mulVecLin := by
    have hEx : E.mulVecLin x = x j • e := by
      rw [hEw]; change D *ᵥ x + x j • e = x j • e; rw [hx, zero_add]
    have hs := (LinearMap.range E.mulVecLin).smul_mem (x j)⁻¹ ⟨x, hEx⟩
    simpa only [smul_smul, inv_mul_cancel₀ hxj, one_smul] using hs
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.range E.mulVecLin := by
    rintro z ⟨w, rfl⟩
    have hs := (LinearMap.range E.mulVecLin).sub_mem ⟨w, rfl⟩
      ((LinearMap.range E.mulVecLin).smul_mem (w j) he)
    rw [hEw] at hs
    simpa only [add_sub_cancel_right] using hs
  have hnot : e ∉ LinearMap.range D.mulVecLin := by
    rintro ⟨w, hw⟩
    have ha : dotProduct y (D.mulVecLin w) = 0 := by
      change dotProduct y (D *ᵥ w) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy, zero_dotProduct]
    rw [hw] at ha
    exact hys (by simpa [e] using ha)
  have hlt : D.rank < E.rank :=
    Submodule.finrank_lt_finrank_of_lt (lt_iff_le_not_ge.mpr ⟨hle, fun hge => hnot (hge he)⟩)
  have hsupp : MatSupportedOn T E := fun i k hik => by
    have hne : ¬ (i = s ∧ k = j) := fun ⟨h1, h2⟩ => hik (h1 ▸ h2 ▸ hsj)
    change D i k + rectSingleMat s j i k = 0
    simp [hD i k hik, rectSingleMat, hne]
  exact (not_lt_of_ge (hmax E hsupp)) hlt

private lemma matrix_rank_add_le {I J K : Type*} [Fintype J] [Field K] (B C : Matrix I J K) :
    (B + C).rank ≤ B.rank + C.rank := by
  have hadd : (B + C).mulVecLin = B.mulVecLin + C.mulVecLin :=
    LinearMap.ext fun x => Matrix.add_mulVec B C x
  change Module.finrank K (LinearMap.range (B + C).mulVecLin) ≤
    Module.finrank K (LinearMap.range B.mulVecLin) +
      Module.finrank K (LinearMap.range C.mulVecLin)
  rw [hadd]
  exact (Submodule.finrank_mono
    (LinearMap.range_add_le B.mulVecLin C.mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_le_bipVertexCover_card {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (A : Matrix I J K) (s : Finset I) (t : Finset J)
    (hcover : ∀ i j, A i j ≠ 0 → i ∈ s ∨ j ∈ t) :
    A.rank ≤ s.card + t.card := by
  classical
  let B : Matrix I J K := fun i j => if i ∈ s then A i j else 0
  let C : Matrix I J K := fun i j => if i ∈ s then 0 else A i j
  have hsum : A = B + C := by
    ext i j
    change A i j = B i j + C i j
    by_cases hi : i ∈ s <;> simp [B, C, hi]
  have hB : B.rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset B s
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ s at hi
    funext j
    change (if i ∈ s then A i j else 0) = 0
    simp [hi]
  have hC : C.transpose.rank ≤ t.card := by
    apply Matrix.rank_le_card_of_support_subset C.transpose t
    rw [Function.support_subset_iff']
    intro j hj; funext i
    change (if i ∈ s then 0 else A i j) = 0
    by_cases hi : i ∈ s
    · simp [hi]
    · have hA : A i j = 0 := by by_contra h; exact (hcover i j h).elim hi hj
      simp [hi, hA]
  calc
    A.rank = (B + C).rank := congrArg Matrix.rank hsum
    _ ≤ B.rank + C.rank := matrix_rank_add_le B C
    _ ≤ s.card + t.card := add_le_add hB (by simpa only [Matrix.rank_transpose] using hC)

private lemma rank_le_card_of_maxBipMatching {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {support : I → J → Prop} {matching : Finset (I × J)}
    (hmatching : IsMaxBipMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0) : D.rank ≤ matching.card := by
  classical
  obtain ⟨rows, cols, hcover, hcard, _, _⟩ := konig_vertexCover_of_maxBipMatching hmatching
  rw [← hcard]
  exact rank_le_bipVertexCover_card D rows cols fun i j hij =>
    hcover i j (by by_contra hs; exact hij (hD i j hs))

private lemma rank_eq_card_of_maxBipMatching_minor {I J K : Type*} [Fintype I] [Fintype J]
    [Field K] {support : I → J → Prop} {matching : Finset (I × J)} [DecidableEq ↥matching]
    (hmatching : IsMaxBipMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0)
    (hdet : (D.submatrix (fun e : ↥matching => e.1.1)
      (fun e : ↥matching => e.1.2)).det ≠ 0) : D.rank = matching.card := by
  apply le_antisymm (rank_le_card_of_maxBipMatching hmatching D hD)
  calc
    matching.card = (D.submatrix (fun e : ↥matching => e.1.1)
        (fun e : ↥matching => e.1.2)).rank := by
      simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ D.rank := Matrix.rank_submatrix_le _ _ _

private lemma matrix_rank_add_rank_le_rank_mul_add_card {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] (L : Matrix J I ℝ) (N : Matrix K J ℝ) :
    L.rank + N.rank ≤ (N * L).rank + Fintype.card J := by
  let S : Submodule ℝ (J → ℝ) := LinearMap.range L.mulVecLin
  let restricted : S →ₗ[ℝ] (K → ℝ) := N.mulVecLin.domRestrict S
  have hrange : LinearMap.range restricted = LinearMap.range (N * L).mulVecLin := by
    dsimp only [restricted]
    rw [LinearMap.range_domRestrict, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hkernel : Module.finrank ℝ (LinearMap.ker restricted) ≤
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker restricted)]
    change Module.finrank ℝ ((LinearMap.ker (N.mulVecLin.domRestrict S)).map S.subtype) ≤ _
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have hrestricted : (N * L).rank + Module.finrank ℝ (LinearMap.ker restricted) = L.rank := by
    change Module.finrank ℝ (LinearMap.range (N * L).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker restricted) = Module.finrank ℝ S
    rw [← hrange]
    exact LinearMap.finrank_range_add_finrank_ker restricted
  have hfull : N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) = Fintype.card J := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  omega

private noncomputable def evalPolyMat {σ K I J : Type*} [CommRing K]
    (a : σ → K) (M : Matrix I J (MvPolynomial σ K)) : Matrix I J K :=
  M.map (MvPolynomial.eval a)

private lemma det_evalPolyMat {σ K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (a : σ → K) (M : Matrix I I (MvPolynomial σ K)) :
    (evalPolyMat a M).det = MvPolynomial.eval a M.det :=
  ((MvPolynomial.eval a).map_det M).symm

private lemma exists_eval_family_ne_zero {σ ι K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    [Fintype ι] (p : ι → MvPolynomial σ K) (hp : ∀ i, p i ≠ 0) :
    ∃ a : σ → K, ∀ i, MvPolynomial.eval a (p i) ≠ 0 := by
  classical
  have hprod : (∏ i : ι, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hex : ∃ a : σ → K, MvPolynomial.eval a (∏ i : ι, p i) ≠ 0 := by
    by_contra h
    apply hprod
    apply MvPolynomial.funext
    intro a
    by_contra ha
    exact h ⟨a, by simpa only [map_zero] using ha⟩
  obtain ⟨a, ha⟩ := hex
  have heval : (∏ i : ι, MvPolynomial.eval a (p i)) ≠ 0 := by simpa only [map_prod] using ha
  exact ⟨a, fun i => (Finset.prod_ne_zero_iff.mp heval) i (Finset.mem_univ i)⟩

private noncomputable def suppVarMat {R σ m n : Type*} [CommSemiring R]
    (support : m → n → Prop) (label : m → n → σ) : Matrix m n (MvPolynomial σ R) :=
  open Classical in fun i j => if support i j then MvPolynomial.X (label i j) else 0

private lemma det_suppVarMat_ne_zero {R σ κ : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] [Nontrivial R]
    (support : κ → κ → Prop) (label : κ → κ → σ)
    (hdiag : ∀ i, support i i)
    (hlabel : ∀ i j k l, support i j → support k l → label i j = label k l → i = k ∧ j = l) :
    (suppVarMat (R := R) support label).det ≠ 0 := by
  classical
  let v : σ → R := fun s => if ∃ k, label k k = s then 1 else 0
  have hv : (MvPolynomial.eval v).mapMatrix (suppVarMat (R := R) support label) = 1 := by
    ext i j
    change MvPolynomial.eval v (if support i j then MvPolynomial.X (label i j) else 0) =
      (1 : Matrix κ κ R) i j
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      have hw : ∃ k, label k k = label i i := ⟨i, rfl⟩
      simp [hdiag i, v, hw]
    · by_cases hs : support i j
      · have hw : ¬ ∃ k, label k k = label i j := by
          rintro ⟨k, hk⟩
          obtain ⟨hki, hkj⟩ := hlabel k k i j (hdiag k) hs hk
          exact hij (hki.symm.trans hkj)
        simp [hs, hij, v, hw]
      · simp [hs, hij]
  intro hzero
  have h := congrArg Matrix.det hv
  rw [Matrix.det_one, ← RingHom.map_det, hzero, map_zero] at h
  exact zero_ne_one h

private lemma det_blockSuppVarMat_ne_zero {R σ κ β : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype β] [LinearOrder β] [CommRing R] [IsDomain R]
    (support : κ → κ → Prop) (label : κ → κ → σ) (block : κ → β)
    (hdiag : ∀ i, support i i)
    (hblock : ∀ i j, support i j → block i = block j)
    (hlabel : ∀ i j k l, support i j → support k l → block i = block k →
      label i j = label k l → i = k ∧ j = l) :
    (suppVarMat (R := R) support label).det ≠ 0 := by
  classical
  let M := suppVarMat (R := R) support label
  have htri : M.BlockTriangular block := by
    intro i j hji
    have hs : ¬ support i j := fun hs => (ne_of_lt hji) (hblock i j hs).symm
    simp [M, suppVarMat, hs]
  change M.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  change (suppVarMat (R := R)
    (fun i j : {a // block a = b} => support i.val j.val)
    (fun i j : {a // block a = b} => label i.val j.val)).det ≠ 0
  apply det_suppVarMat_ne_zero
  · intro i; exact hdiag i.val
  · intro i j k l hij hkl heq
    obtain ⟨hik, hjl⟩ := hlabel i.val j.val k.val l.val hij hkl
      (i.property.trans k.property.symm) heq
    exact ⟨Subtype.ext hik, Subtype.ext hjl⟩

private lemma exists_eval_max_support_rank {σ κ τ K : Type*} [Field K] [Infinite K]
    [Fintype κ] [Fintype τ] {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (support : ∀ k, I k → J k → Prop) (label : ∀ k, I k → J k → σ)
    (hlabel : ∀ k i j i' j', support k i j → support k i' j' →
      label k i j = label k i' j' → i = i' ∧ j = j')
    (extra : τ → MvPolynomial σ K) (hextra : ∀ t, extra t ≠ 0) :
    ∃ a : σ → K, (∀ t, MvPolynomial.eval a (extra t) ≠ 0) ∧
      ∀ k (D : Matrix (I k) (J k) K),
        (∀ i j, ¬ support k i j → D i j = 0) →
        D.rank ≤ (evalPolyMat a (suppVarMat (R := K) (support k) (label k))).rank := by
  classical
  choose matching hmatching using fun k => exists_maxBipMatching (support k)
  let row (k : κ) : ↥(matching k) → I k := fun e => e.1.1
  let col (k : κ) : ↥(matching k) → J k := fun e => e.1.2
  let mat (k : κ) := suppVarMat (R := K) (support k) (label k)
  let minor (k : κ) := (mat k).submatrix (row k) (col k)
  have hminor : ∀ k, (minor k).det ≠ 0 := by
    intro k
    change (suppVarMat (R := K) (fun e f : ↥(matching k) => support k (row k e) (col k f))
      (fun e f => label k (row k e) (col k f))).det ≠ 0
    apply det_suppVarMat_ne_zero
    · intro e; exact (hmatching k).1.1 e.1 e.2
    · intro e f g h hef hgh heq
      obtain ⟨heg, hfh⟩ := hlabel k _ _ _ _ hef hgh heq
      exact ⟨Subtype.ext ((hmatching k).1.2.1 e.2 g.2 heg),
        Subtype.ext ((hmatching k).1.2.2 f.2 h.2 hfh)⟩
  let polynomials : Sum κ τ → MvPolynomial σ K := Sum.elim (fun k => (minor k).det) extra
  have hpolynomials : ∀ t, polynomials t ≠ 0 := fun t => by cases t with
    | inl k => exact hminor k
    | inr t => exact hextra t
  obtain ⟨a, ha⟩ := exists_eval_family_ne_zero polynomials hpolynomials
  refine ⟨a, fun t => ha (Sum.inr t), fun k D hD => ?_⟩
  have hupper : D.rank ≤ (matching k).card := rank_le_card_of_maxBipMatching (hmatching k) D hD
  have hdet : ((evalPolyMat a (mat k)).submatrix (row k) (col k)).det ≠ 0 := by
    have hsub : (evalPolyMat a (mat k)).submatrix (row k) (col k) = evalPolyMat a (minor k) := rfl
    rw [hsub, det_evalPolyMat]
    exact ha (Sum.inl k)
  have hlower : (matching k).card ≤ (evalPolyMat a (mat k)).rank := by
    calc
      (matching k).card = ((evalPolyMat a (mat k)).submatrix (row k) (col k)).rank := by
        simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (evalPolyMat a (mat k)).rank := Matrix.rank_submatrix_le _ (row k) (col k)
  exact hupper.trans hlower

private lemma exists_normalized_kernelLifts_of_det_ne_zero {I J F κ E : Type*}
    [Fintype I] [Fintype J] [Fintype κ] [DecidableEq J] [DecidableEq κ] [DecidableEq E] [Field F]
    (M : Matrix I J F) (row : κ → I) (col : κ → J)
    (hdet : (M.submatrix row col).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) :
    ∃ U : E → J → F, (∀ e, M *ᵥ U e = 0) ∧
      (∀ e f, U e (left f) = if e = f then 1 else 0) := by
  have hind : LinearIndependent F (M.submatrix id col).col :=
    LinearIndependent.of_comp (LinearMap.funLeft F F row)
      (Matrix.linearIndependent_cols_of_det_ne_zero hdet)
  have hspan : Submodule.span F (Set.range (M.submatrix id col).col) =
      Submodule.span F (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨col j, rfl⟩)
    · calc
        Module.finrank F (Submodule.span F (Set.range M.col)) = M.rank :=
          (Matrix.rank_eq_finrank_span_cols M).symm
        _ ≤ Fintype.card κ := hrank
        _ = Module.finrank F (Submodule.span F (Set.range (M.submatrix id col).col)) :=
          (finrank_span_eq_card hind).symm
  have hcover : ∀ x : J → F, ∃ y : κ → F, M *ᵥ x = (M.submatrix id col) *ᵥ y := by
    intro x
    have hx : M *ᵥ x ∈ LinearMap.range M.mulVecLin := ⟨x, rfl⟩
    rw [Matrix.range_mulVecLin, ← hspan, ← Matrix.range_mulVecLin] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy.symm⟩
  let coeff (j : J) : κ → F := Classical.choose (hcover (Pi.single j 1))
  have hcoeff (j : J) : M *ᵥ Pi.single j 1 = (M.submatrix id col) *ᵥ coeff j :=
    Classical.choose_spec (hcover (Pi.single j 1))
  let extSel (y : κ → F) : J → F := ∑ k, Pi.single (col k) (y k)
  have hmExt (y : κ → F) : M *ᵥ extSel y = (M.submatrix id col) *ᵥ y := by
    funext i
    change (M i) ⬝ᵥ (∑ k, Pi.single (col k) (y k)) = ∑ k, M i (col k) * y k
    simp only [dotProduct_sum, dotProduct_single]
  let lift (j : J) : J → F := Pi.single j 1 - extSel (coeff j)
  refine ⟨fun e => lift (left e), fun e => ?_, fun e f => ?_⟩
  · rw [Matrix.mulVec_sub, hmExt, hcoeff (left e), sub_self]
  · have hzero : extSel (coeff (left e)) (left f) = 0 := by
      simp only [extSel, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ =>
        Pi.single_eq_of_ne (M := fun _ : J => F) (hdisjoint f k) (coeff (left e) k)
    change (Pi.single (left e) 1 : J → F) (left f) - extSel (coeff (left e)) (left f) = _
    rw [hzero, sub_zero]
    by_cases h : e = f
    · subst f; simp
    · rw [Pi.single_eq_of_ne (fun hc => h (hleft hc).symm), ite_eq_right h]

end MaxSupportKernelAndGenericRank

section TwoRelationDefinitionsAndProof

variable {V : Type*}

/-- Asymmetric two-relation conflict predicate `r₁(a₁, b₁) ∧ r₂(b₂, a₂)`. -/
def TwoRelConflict (r₁ r₂ : V → V → Prop) (a b : V × V) : Prop :=
  r₁ a.1 b.1 ∧ r₂ b.2 a.2

/-- Left covering predicate `a₂ = z₂ ∧ r₁(a₁, z₁)`. -/
def LeftCoversRel (r₁ : V → V → Prop) (a z : V × V) : Prop :=
  a.2 = z.2 ∧ r₁ a.1 z.1

/-- Right covering predicate `b₁ = z₁ ∧ r₂(b₂, z₂)`. -/
def RightCoversRel (r₂ : V → V → Prop) (b z : V × V) : Prop :=
  b.1 = z.1 ∧ r₂ b.2 z.2

/-- Support predicate for scalar coefficients on a relation `r`. -/
def SupportedCoeff (r : V → V → Prop) (a : V → V → ℝ) : Prop :=
  ∀ x y, ¬ r x y → a x y = 0

variable [Fintype V] [DecidableEq V]

/-- Left relational image `r₁ᵀ R = {(i, j) | ∃ p, (p, j) ∈ R ∧ r₁ p i}`. -/
noncomputable def leftImageRel (r₁ : V → V → Prop) (R : Finset (V × V)) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun z => ∃ p, (p, z.2) ∈ R ∧ r₁ p z.1

/-- Right relational image `C r₂ = {(i, j) | ∃ s, (i, s) ∈ C ∧ r₂ s j}`. -/
noncomputable def rightImageRel (r₂ : V → V → Prop) (C : Finset (V × V)) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun z => ∃ s, (z.1, s) ∈ C ∧ r₂ s z.2

/-- Joint image corner set `Z_{r₁, r₂}(R, C) = r₁ᵀ R ∩ C r₂`. -/
noncomputable def ZTwoRel (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) :=
  open Classical in
  Finset.univ.filter fun z => ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r₁ p z.1 ∧ r₂ s z.2

/-- Opposite conflict corner set `H_{r₁, r₂}(R, C)`. -/
noncomputable def HTwoRel (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) :=
  open Classical in
  Finset.univ.filter fun h => ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r₁ h.1 i ∧ r₂ h.2 j

/-- Absence of `(r₁, r₂)`-conflicts between `R` and `C`. -/
def TwoRelConflictFree (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ C, ¬ TwoRelConflict r₁ r₂ a b

/-- Output specification for asymmetric two-relation pruning. -/
structure TwoRelPruningResult (r₁ r₂ : V → V → Prop) (R C R' C' : Finset (V × V)) : Prop where
  subset_left : R' ⊆ R
  subset_right : C' ⊆ C
  no_conflicts : TwoRelConflictFree r₁ r₂ R' C'
  disjoint_images : Disjoint (leftImageRel r₁ R') (rightImageRel r₂ C')
  retain_left : ∀ a ∈ R, (∀ b ∈ C, ¬ TwoRelConflict r₁ r₂ a b) → a ∈ R'
  retain_right : ∀ b ∈ C, (∀ a ∈ R, ¬ TwoRelConflict r₁ r₂ a b) → b ∈ C'
  deletion_bound :
    (R \ R').card + (C \ C').card ≤
      (HTwoRel r₁ r₂ R C).card +
        (ZTwoRel r₁ r₂ R C \ (leftImageRel r₁ R' ∪ rightImageRel r₂ C')).card

/-- Commutative-square left matrix `L_a ∈ ℝ^{Z × R}`. -/
noncomputable def prunMatL (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥(ZTwoRel r₁ r₂ R C) ↥R ℝ :=
  Matrix.of fun z left => if z.1.2 = left.1.2 then a left.1.1 z.1.1 else 0

/-- Commutative-square right matrix `N_b ∈ ℝ^{C × Z}`. -/
noncomputable def prunMatN (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥C ↥(ZTwoRel r₁ r₂ R C) ℝ :=
  Matrix.of fun right z => if right.1.1 = z.1.1 then b right.1.2 z.1.2 else 0

/-- Commutative-square lower matrix `B_b ∈ ℝ^{H × R}`. -/
noncomputable def prunMatB (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥(HTwoRel r₁ r₂ R C) ↥R ℝ :=
  Matrix.of fun h left => if h.1.1 = left.1.1 then b h.1.2 left.1.2 else 0

/-- Commutative-square upper matrix `A_a ∈ ℝ^{C × H}`. -/
noncomputable def prunMatA (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥C ↥(HTwoRel r₁ r₂ R C) ℝ :=
  Matrix.of fun right h => if right.1.2 = h.1.2 then a h.1.1 right.1.1 else 0

private lemma mem_leftImageRel {r₁ : V → V → Prop} {R : Finset (V × V)} {z : V × V} :
    z ∈ leftImageRel r₁ R ↔ ∃ p, (p, z.2) ∈ R ∧ r₁ p z.1 := by
  classical
  simp [leftImageRel]

private lemma mem_rightImageRel {r₂ : V → V → Prop} {C : Finset (V × V)} {z : V × V} :
    z ∈ rightImageRel r₂ C ↔ ∃ s, (z.1, s) ∈ C ∧ r₂ s z.2 := by
  classical
  simp [rightImageRel]

private lemma mem_ZTwoRel {r₁ r₂ : V → V → Prop} {R C : Finset (V × V)} {z : V × V} :
    z ∈ ZTwoRel r₁ r₂ R C ↔ ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r₁ p z.1 ∧ r₂ s z.2 := by
  classical
  simp [ZTwoRel]

private lemma mem_HTwoRel {r₁ r₂ : V → V → Prop} {R C : Finset (V × V)} {h : V × V} :
    h ∈ HTwoRel r₁ r₂ R C ↔ ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r₁ h.1 i ∧ r₂ h.2 j := by
  classical
  simp [HTwoRel]

private lemma twoRelConflictFree_iff_disjoint {r₁ r₂ : V → V → Prop} {R C : Finset (V × V)} :
    TwoRelConflictFree r₁ r₂ R C ↔ Disjoint (leftImageRel r₁ R) (rightImageRel r₂ C) := by
  constructor
  · intro h
    refine Finset.disjoint_left.mpr fun z hl hr => ?_
    obtain ⟨p, hp, hpi⟩ := mem_leftImageRel.mp hl
    obtain ⟨s, hs, hsj⟩ := mem_rightImageRel.mp hr
    exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩
  · intro h a ha b hb hc
    have hl : (b.1, a.2) ∈ leftImageRel r₁ R := mem_leftImageRel.mpr ⟨a.1, ha, hc.1⟩
    have hr : (b.1, a.2) ∈ rightImageRel r₂ C := mem_rightImageRel.mpr ⟨b.2, hb, hc.2⟩
    exact Finset.disjoint_left.mp h hl hr

/-- **Asymmetric Commutative Square Identity (`twoRel_comm_square`):**
Whenever `a` is supported on `r₁` and `b` is supported on `r₂`, we have `N_b L_a = A_a B_b`. -/
theorem twoRel_comm_square (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) (a b : V → V → ℝ)
    (ha : SupportedCoeff r₁ a) (hb : SupportedCoeff r₂ b) :
    prunMatN r₁ r₂ R C b * prunMatL r₁ r₂ R C a = prunMatA r₁ r₂ R C a * prunMatB r₁ r₂ R C b := by
  classical
  have hNL : ∀ (right : ↥C) (left : ↥R),
      (prunMatN r₁ r₂ R C b * prunMatL r₁ r₂ R C a) right left =
        a left.1.1 right.1.1 * b right.1.2 left.1.2 := by
    intro right left
    by_cases hprod : a left.1.1 right.1.1 * b right.1.2 left.1.2 = 0
    · rw [hprod, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hi : right.1.1 = z.1.1
      · by_cases hj : z.1.2 = left.1.2
        · simp only [prunMatN, prunMatL, Matrix.of_apply, hi, hj, ↓reduceIte]
          rw [← hi, mul_comm]; exact hprod
        · simp only [prunMatL, Matrix.of_apply, hj, ↓reduceIte, mul_zero]
      · simp only [prunMatN, Matrix.of_apply, hi, ↓reduceIte, zero_mul]
    · have h1 : r₁ left.1.1 right.1.1 := by
        by_contra hn; exact hprod (by rw [ha _ _ hn, zero_mul])
      have h2 : r₂ right.1.2 left.1.2 := by
        by_contra hn; exact hprod (by rw [hb _ _ hn, mul_zero])
      let z0 : ↥(ZTwoRel r₁ r₂ R C) :=
        ⟨(right.1.1, left.1.2), mem_ZTwoRel.mpr ⟨left.1.1, right.1.2, left.2, right.2, h1, h2⟩⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _)]
      · simp [prunMatN, prunMatL, z0, mul_comm]
      · intro z _ hne
        by_cases hi : right.1.1 = z.1.1
        · by_cases hj : z.1.2 = left.1.2
          · exact (hne (Subtype.ext (Prod.ext hi.symm hj))).elim
          · simp only [prunMatL, Matrix.of_apply, hj, ↓reduceIte, mul_zero]
        · simp only [prunMatN, Matrix.of_apply, hi, ↓reduceIte, zero_mul]
  have hAB : ∀ (right : ↥C) (left : ↥R),
      (prunMatA r₁ r₂ R C a * prunMatB r₁ r₂ R C b) right left =
        a left.1.1 right.1.1 * b right.1.2 left.1.2 := by
    intro right left
    by_cases hprod : a left.1.1 right.1.1 * b right.1.2 left.1.2 = 0
    · rw [hprod, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun h _ => ?_
      by_cases hs : right.1.2 = h.1.2
      · by_cases hp : h.1.1 = left.1.1
        · simp only [prunMatA, prunMatB, Matrix.of_apply, hs, hp, ↓reduceIte]
          rw [← hs]; exact hprod
        · simp only [prunMatB, Matrix.of_apply, hp, ↓reduceIte, mul_zero]
      · simp only [prunMatA, Matrix.of_apply, hs, ↓reduceIte, zero_mul]
    · have h1 : r₁ left.1.1 right.1.1 := by
        by_contra hn; exact hprod (by rw [ha _ _ hn, zero_mul])
      have h2 : r₂ right.1.2 left.1.2 := by
        by_contra hn; exact hprod (by rw [hb _ _ hn, mul_zero])
      let h0 : ↥(HTwoRel r₁ r₂ R C) :=
        ⟨(left.1.1, right.1.2), mem_HTwoRel.mpr ⟨right.1.1, left.1.2, left.2, right.2, h1, h2⟩⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _)]
      · simp [prunMatA, prunMatB, h0]
      · intro h _ hne
        by_cases hs : right.1.2 = h.1.2
        · by_cases hp : h.1.1 = left.1.1
          · exact (hne (Subtype.ext (Prod.ext hp hs.symm))).elim
          · simp only [prunMatB, Matrix.of_apply, hp, ↓reduceIte, mul_zero]
        · simp only [prunMatA, Matrix.of_apply, hs, ↓reduceIte, zero_mul]
  ext right left
  rw [hNL, hAB]

private abbrev PairFiber (P : Finset (V × V)) (p : V) := {j : V // (p, j) ∈ P}

private def fiberIndex (P : Finset (V × V)) (p : V) (j : PairFiber P p) : ↥P := ⟨(p, j.1), j.2⟩

omit [Fintype V] [DecidableEq V] in
private lemma fiberIndex_injective (P : Finset (V × V)) (p : V) :
    Function.Injective (fiberIndex P p) := fun _ _ h =>
  Subtype.ext (congrArg (fun q : ↥P => q.1.2) h)

private def restrictFiber (P : Finset (V × V)) (p : V) (u : ↥P → ℝ) : PairFiber P p → ℝ :=
  fun j => u (fiberIndex P p j)

private def prunMatD (R C : Finset (V × V)) (b : V → V → ℝ) (p i : V) :
    Matrix (PairFiber C i) (PairFiber R p) ℝ :=
  fun s j => b s.1 j.1

private def localSupportTwoRel (r₂ : V → V → Prop) (R C : Finset (V × V)) (p i : V) :
    Set (PairFiber C i × PairFiber R p) :=
  {q | r₂ q.1.1 q.2.1}

private def LocalMaximalRanksTwoRel (r₁ r₂ : V → V → Prop) (R C : Finset (V × V))
    (b : V → V → ℝ) : Prop :=
  ∀ p i, r₁ p i → ∀ D : Matrix (PairFiber C i) (PairFiber R p) ℝ,
    MatSupportedOn (localSupportTwoRel r₂ R C p i) D → D.rank ≤ (prunMatD R C b p i).rank

private lemma conflict_kernel_product_eq_zero_twoRel (r₁ r₂ : V → V → Prop)
    (R C : Finset (V × V)) (b : V → V → ℝ) (hb : SupportedCoeff r₂ b)
    (hmax : LocalMaximalRanksTwoRel r₁ r₂ R C b)
    (u : ↥R → ℝ) (hu : prunMatB r₁ r₂ R C b *ᵥ u = 0)
    (v : ↥C → ℝ) (hv : (prunMatN r₁ r₂ R C b)ᵀ *ᵥ v = 0)
    (left : ↥R) (right : ↥C) (hc : TwoRelConflict r₁ r₂ left.1 right.1) :
    u left * v right = 0 := by
  classical
  let p := left.1.1
  let i := right.1.1
  let j₀ : PairFiber R p := ⟨left.1.2, left.2⟩
  let s₀ : PairFiber C i := ⟨right.1.2, right.2⟩
  have hmemR : ∀ q : ↥R, q ∈ Set.range (fiberIndex R p) ↔ q.1.1 = p := fun q => by
    constructor
    · rintro ⟨j, rfl⟩; rfl
    · rcases q with ⟨⟨q₁, q₂⟩, hq⟩; intro h; change q₁ = p at h; subst h; exact ⟨⟨q₂, hq⟩, rfl⟩
  have hmemC : ∀ q : ↥C, q ∈ Set.range (fiberIndex C i) ↔ q.1.1 = i := fun q => by
    constructor
    · rintro ⟨s, rfl⟩; rfl
    · rcases q with ⟨⟨q₁, q₂⟩, hq⟩; intro h; change q₁ = i at h; subst h; exact ⟨⟨q₂, hq⟩, rfl⟩
  have hx : prunMatD R C b p i *ᵥ restrictFiber R p u = 0 := by
    funext s
    change (∑ j : PairFiber R p, b s.1 j.1 * u (fiberIndex R p j)) = 0
    by_cases hrow : ∃ j : PairFiber R p, r₂ s.1 j.1
    · obtain ⟨j, hj⟩ := hrow
      have hps : (p, s.1) ∈ HTwoRel r₁ r₂ R C :=
        mem_HTwoRel.mpr ⟨i, j.1, j.2, s.2, hc.1, hj⟩
      have hfib : (prunMatB r₁ r₂ R C b *ᵥ u) ⟨(p, s.1), hps⟩ =
          ∑ j : PairFiber R p, b s.1 j.1 * u (fiberIndex R p j) := by
        change (∑ q : ↥R, prunMatB r₁ r₂ R C b ⟨(p, s.1), hps⟩ q * u q) = _
        symm
        apply Fintype.sum_of_injective (fiberIndex R p) (fiberIndex_injective R p)
        · intro q hq
          have hne : p ≠ q.1.1 := fun heq => hq ((hmemR q).mpr heq.symm)
          simp [prunMatB, hne]
        · intro j; simp [prunMatB, fiberIndex]
      rw [← hfib]; exact congrFun hu ⟨(p, s.1), hps⟩
    · exact Finset.sum_eq_zero fun j _ => by rw [hb s.1 j.1 (fun h => hrow ⟨j, h⟩), zero_mul]
  have hy : (prunMatD R C b p i)ᵀ *ᵥ restrictFiber C i v = 0 := by
    funext j
    change (∑ s : PairFiber C i, b s.1 j.1 * v (fiberIndex C i s)) = 0
    by_cases hcol : ∃ s : PairFiber C i, r₂ s.1 j.1
    · obtain ⟨s, hs⟩ := hcol
      have hij : (i, j.1) ∈ ZTwoRel r₁ r₂ R C :=
        mem_ZTwoRel.mpr ⟨p, s.1, j.2, s.2, hc.1, hs⟩
      have hfib : ((prunMatN r₁ r₂ R C b)ᵀ *ᵥ v) ⟨(i, j.1), hij⟩ =
          ∑ s : PairFiber C i, b s.1 j.1 * v (fiberIndex C i s) := by
        change (∑ q : ↥C, prunMatN r₁ r₂ R C b q ⟨(i, j.1), hij⟩ * v q) = _
        symm
        apply Fintype.sum_of_injective (fiberIndex C i) (fiberIndex_injective C i)
        · intro q hq
          have hne : q.1.1 ≠ i := fun heq => hq ((hmemC q).mpr heq)
          simp [prunMatN, hne]
        · intro s; simp [prunMatN, fiberIndex]
      rw [← hfib]; exact congrFun hv ⟨(i, j.1), hij⟩
    · exact Finset.sum_eq_zero fun s _ => by rw [hb s.1 j.1 (fun h => hcol ⟨s, h⟩), zero_mul]
  have hsupp : MatSupportedOn (localSupportTwoRel r₂ R C p i) (prunMatD R C b p i) :=
    fun s j h => hb s.1 j.1 h
  have h := max_support_kernel_vanish hsupp (hmax p i hc.1) hx hy (s := s₀) (j := j₀) hc.2
  simpa [restrictFiber, fiberIndex, j₀, s₀] using h

private abbrev AugLeft (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :=
  ↥R ⊕ ↥(ZTwoRel r₁ r₂ R C)

private abbrev AugRight (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :=
  ↥C ⊕ ↥(ZTwoRel r₁ r₂ R C)

private def AugEdge (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :
    AugLeft r₁ r₂ R C → AugRight r₁ r₂ R C → Prop
  | Sum.inl a, Sum.inl b => TwoRelConflict r₁ r₂ a.1 b.1
  | Sum.inl a, Sum.inr z => LeftCoversRel r₁ a.1 z.1
  | Sum.inr z, Sum.inl b => RightCoversRel r₂ b.1 z.1
  | Sum.inr _, Sum.inr _ => False

/-- **Asymmetric Two-Relation Real-Linear Pruning Theorem (`asymmetric_two_relation_pruning_real`):**
For ANY finite set `V`, ANY two binary relations `r₁ r₂ : V → V → Prop`, and ANY `R, C ⊆ V × V`,
there exist pruned subsets `R' ⊆ R` and `C' ⊆ C` such that:
1. `TwoRelConflictFree r₁ r₂ R' C'` (equivalently `Disjoint (r₁ᵀ R') (C' r₂)`);
2. Every conflict-free pair in `R` (resp. `C`) is retained in `R'` (resp. `C'`);
3. `|R \ R'| + |C \ C'| ≤ |H_{r₁, r₂}(R, C)| + |Z_{r₁, r₂}(R, C) \ (r₁ᵀ R' ∪ C' r₂)|`. -/
theorem asymmetric_two_relation_pruning_real (r₁ r₂ : V → V → Prop) (R C : Finset (V × V)) :
    ∃ R' C', TwoRelPruningResult r₁ r₂ R C R' C' := by
  classical
  -- Step 1: Maximum matching on the augmented bipartite graph maximizing auxiliary blocks `α, β`.
  have hblock : ∀ a b, AugEdge r₁ r₂ R C a b → b.isRight → a.isLeft := by
    intro a b hab hb; cases a <;> cases b <;> simp_all [AugEdge]
  obtain ⟨M, hM, hα_raw, hβ_raw⟩ := exists_maxBipMatching_with_max_blocks
    (E := AugEdge r₁ r₂ R C) (fun a => a.isLeft) (fun b => b.isRight) hblock
  let origLift : ↥R × ↥C → AugLeft r₁ r₂ R C × AugRight r₁ r₂ R C :=
    fun e => (Sum.inl e.1, Sum.inl e.2)
  let alphaLift : ↥(ZTwoRel r₁ r₂ R C) × ↥R → AugLeft r₁ r₂ R C × AugRight r₁ r₂ R C :=
    fun e => (Sum.inl e.2, Sum.inr e.1)
  let betaLift : ↥(ZTwoRel r₁ r₂ R C) × ↥C → AugLeft r₁ r₂ R C × AugRight r₁ r₂ R C :=
    fun e => (Sum.inr e.1, Sum.inl e.2)
  have horigInj : Function.Injective origLift := fun _ _ h =>
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  have halphaInj : Function.Injective alphaLift := fun _ _ h =>
    Prod.ext (Sum.inr.inj (congrArg Prod.snd h)) (Sum.inl.inj (congrArg Prod.fst h))
  have hbetaInj : Function.Injective betaLift := fun _ _ h =>
    Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  let Eorig : Finset (↥R × ↥C) := Finset.univ.filter fun e => origLift e ∈ M
  let α : Finset (↥(ZTwoRel r₁ r₂ R C) × ↥R) := Finset.univ.filter fun e => alphaLift e ∈ M
  let β : Finset (↥(ZTwoRel r₁ r₂ R C) × ↥C) := Finset.univ.filter fun e => betaLift e ∈ M
  let suppL : ↥(ZTwoRel r₁ r₂ R C) → ↥R → Prop := fun z left => z.1.2 = left.1.2 ∧ r₁ left.1.1 z.1.1
  let suppNT : ↥(ZTwoRel r₁ r₂ R C) → ↥C → Prop := fun z right => right.1.1 = z.1.1 ∧ r₂ right.1.2 z.1.2
  -- Extract matching properties of `Eorig`, `α`, `β`
  have hEorig_match : IsBipMatching (fun (a : ↥R) (b : ↥C) => TwoRelConflict r₁ r₂ a.1 b.1) Eorig := by
    refine ⟨fun e he => hM.1.1 (origLift e) (Finset.mem_filter.mp he).2,
      fun e he f hf h => horigInj (hM.1.2.1 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
        (congrArg Sum.inl h)),
      fun e he f hf h => horigInj (hM.1.2.2 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
        (congrArg Sum.inl h))⟩
  have hα_max : IsMaxBipMatching suppL α := by
    have hα_match : IsBipMatching suppL α := by
      refine ⟨fun e he => ?_,
        fun e he f hf h => halphaInj (hM.1.2.2 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
          (congrArg Sum.inr h)),
        fun e he f hf h => halphaInj (hM.1.2.1 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
          (congrArg Sum.inl h))⟩
      have hcov := hM.1.1 (alphaLift e) (Finset.mem_filter.mp he).2
      exact ⟨hcov.1.symm, hcov.2⟩
    refine ⟨hα_match, fun N hN => ?_⟩
    have hNimg : IsBipMatching (fun a b => AugEdge r₁ r₂ R C a b ∧ b.isRight) (N.image alphaLift) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        have hf' := hN.1 f hf; exact ⟨⟨hf'.1.symm, hf'.2⟩, by simp [alphaLift]⟩
      · intro e he f hf hef
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
        exact congrArg alphaLift (hN.2.2 he' hf' (Sum.inl.inj hef))
      · intro e he f hf hef
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
        exact congrArg alphaLift (hN.2.1 he' hf' (Sum.inr.inj hef))
    have hle := hα_raw.2 (N.image alphaLift) hNimg
    rw [Finset.card_image_of_injective _ halphaInj] at hle
    have hα_img : α.image alphaLift = M.filter fun e => e.2.isRight := by
      ext ⟨l, b⟩
      constructor
      · intro h; obtain ⟨⟨z, a⟩, ha, heq⟩ := Finset.mem_image.mp h
        cases heq; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
      · intro h; obtain ⟨hMmem, hbr⟩ := Finset.mem_filter.mp h
        cases l with
        | inl a => cases b with
          | inl b => simp at hbr
          | inr z => exact Finset.mem_image.mpr ⟨(z, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMmem⟩, rfl⟩
        | inr z => cases b with
          | inl b => simp at hbr
          | inr w => exact False.elim (hM.1.1 _ hMmem)
    rw [← hα_img, Finset.card_image_of_injective _ halphaInj] at hle
    exact hle
  have hβ_max : IsMaxBipMatching suppNT β := by
    have hβ_match : IsBipMatching suppNT β := by
      refine ⟨fun e he => hM.1.1 (betaLift e) (Finset.mem_filter.mp he).2,
        fun e he f hf h => hbetaInj (hM.1.2.1 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
          (congrArg Sum.inr h)),
        fun e he f hf h => hbetaInj (hM.1.2.2 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
          (congrArg Sum.inl h))⟩
    refine ⟨hβ_match, fun N hN => ?_⟩
    have hNimg : IsBipMatching (fun a b => AugEdge r₁ r₂ R C a b ∧ ¬a.isLeft) (N.image betaLift) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        exact ⟨hN.1 f hf, by simp [betaLift]⟩
      · intro e he f hf hef
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
        exact congrArg betaLift (hN.2.1 he' hf' (Sum.inr.inj hef))
      · intro e he f hf hef
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
        exact congrArg betaLift (hN.2.2 he' hf' (Sum.inl.inj hef))
    have hle := hβ_raw.2 (N.image betaLift) hNimg
    rw [Finset.card_image_of_injective _ hbetaInj] at hle
    have hβ_img : β.image betaLift = M.filter fun e => ¬e.1.isLeft := by
      ext ⟨l, b⟩
      constructor
      · intro h; obtain ⟨⟨z, b'⟩, hb, heq⟩ := Finset.mem_image.mp h
        cases heq; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, by simp⟩
      · intro h; obtain ⟨hMmem, hnl⟩ := Finset.mem_filter.mp h
        cases l with
        | inl a => simp at hnl
        | inr z => cases b with
          | inl b => exact Finset.mem_image.mpr ⟨(z, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMmem⟩, rfl⟩
          | inr w => exact False.elim (hM.1.1 _ hMmem)
    rw [← hβ_img, Finset.card_image_of_injective _ hbetaInj] at hle
    exact hle
  have hM_card : M.card = Eorig.card + α.card + β.card := by
    have hMeq : M = Eorig.image origLift ∪ α.image alphaLift ∪ β.image betaLift := by
      ext ⟨l, b⟩
      constructor
      · intro h
        cases l with
        | inl a =>
          cases b with
          | inl b =>
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
          | inr z =>
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(z, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
        | inr z =>
          cases b with
          | inl b =>
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(z, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
          | inr w => exact False.elim (hM.1.1 _ h)
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; cases heq; exact (Finset.mem_filter.mp ha).2
          · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; cases heq; exact (Finset.mem_filter.mp ha).2
        · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; cases heq; exact (Finset.mem_filter.mp ha).2
    have hOA : Disjoint (Eorig.image origLift) (α.image alphaLift) :=
      Finset.disjoint_left.mpr fun _ he hf => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hf
        cases congrArg Prod.snd h
    have hOB : Disjoint (Eorig.image origLift) (β.image betaLift) :=
      Finset.disjoint_left.mpr fun _ he hf => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hf
        cases congrArg Prod.fst h
    have hAB : Disjoint (α.image alphaLift) (β.image betaLift) :=
      Finset.disjoint_left.mpr fun _ he hf => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hf
        cases congrArg Prod.fst h
    rw [hMeq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hOB, hAB⟩),
      Finset.card_union_of_disjoint hOA,
      Finset.card_image_of_injective _ horigInj,
      Finset.card_image_of_injective _ halphaInj,
      Finset.card_image_of_injective _ hbetaInj]
  -- Step 2: Generic real coefficient selection for `(a, b)` supported on `(r₁, r₂)`.
  let CoeffVar := Sum (V × V) (V × V)
  let selA (v : CoeffVar → ℝ) (x y : V) : ℝ := if r₁ x y then v (Sum.inl (x, y)) else 0
  let selB (v : CoeffVar → ℝ) (x y : V) : ℝ := if r₂ x y then v (Sum.inr (x, y)) else 0
  let Lpoly : Matrix ↥(ZTwoRel r₁ r₂ R C) ↥R (MvPolynomial CoeffVar ℝ) :=
    suppVarMat suppL (fun z left => Sum.inl (left.1.1, z.1.1))
  let Npoly : Matrix ↥C ↥(ZTwoRel r₁ r₂ R C) (MvPolynomial CoeffVar ℝ) :=
    suppVarMat (fun right z => right.1.1 = z.1.1 ∧ r₂ right.1.2 z.1.2)
      (fun right z => Sum.inr (right.1.2, z.1.2))
  let Lminor := Lpoly.submatrix (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)
  let NTminor := Npolyᵀ.submatrix (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)
  have hLminor_nz : Lminor.det ≠ 0 := by
    have hdiag : ∀ e : ↥α, suppL e.1.1 e.1.2 := fun e => hα_max.1.1 e.1 e.2
    change (suppVarMat (R := ℝ) (fun e f : ↥α => suppL e.1.1 f.1.2)
      (fun e f => (Sum.inl (f.1.2.1.1, e.1.1.1.1) : CoeffVar))).det ≠ 0
    apply det_blockSuppVarMat_ne_zero _ _ (fun e : ↥α => (Fintype.equivFin V) e.1.1.1.2)
    · exact hdiag
    · intro i j hij; exact congrArg (Fintype.equivFin V) (hij.1.trans (hdiag j).1.symm)
    · intro i j k l hij hkl hblk hlbl
      have hsec : i.1.1.1.2 = k.1.1.1.2 := (Fintype.equivFin V).injective hblk
      have hp := Prod.mk.inj (Sum.inl.inj hlbl)
      have hrow : i.1.1 = k.1.1 := Subtype.ext (Prod.ext hp.2 hsec)
      have hcol : j.1.2 = l.1.2 := Subtype.ext (Prod.ext hp.1
        (hij.1.symm.trans (hsec.trans hkl.1)))
      exact ⟨Subtype.ext (hα_max.1.2.1 i.2 k.2 hrow), Subtype.ext (hα_max.1.2.2 j.2 l.2 hcol)⟩
  have hNTminor_nz : NTminor.det ≠ 0 := by
    have hdiag : ∀ e : ↥β, suppNT e.1.1 e.1.2 := fun e => hβ_max.1.1 e.1 e.2
    change (suppVarMat (R := ℝ) (fun e f : ↥β => suppNT e.1.1 f.1.2)
      (fun e f => (Sum.inr (f.1.2.1.2, e.1.1.1.2) : CoeffVar))).det ≠ 0
    apply det_blockSuppVarMat_ne_zero _ _ (fun e : ↥β => (Fintype.equivFin V) e.1.1.1.1)
    · exact hdiag
    · intro i j hij; exact congrArg (Fintype.equivFin V) (hij.1.symm.trans (hdiag j).1)
    · intro i j k l hij hkl hblk hlbl
      have hfst : i.1.1.1.1 = k.1.1.1.1 := (Fintype.equivFin V).injective hblk
      have hp := Prod.mk.inj (Sum.inr.inj hlbl)
      have hrow : i.1.1 = k.1.1 := Subtype.ext (Prod.ext hfst hp.2)
      have hcol : j.1.2 = l.1.2 := Subtype.ext (Prod.ext
        (hij.1.trans (hfst.trans hkl.1.symm)) hp.1)
      exact ⟨Subtype.ext (hβ_max.1.2.1 i.2 k.2 hrow), Subtype.ext (hβ_max.1.2.2 j.2 l.2 hcol)⟩
  let extra : Bool → MvPolynomial CoeffVar ℝ := fun t => if t then Lminor.det else NTminor.det
  have hextra : ∀ t, extra t ≠ 0 := fun t => by cases t <;> assumption
  let locSupp (q : V × V) (s : PairFiber C q.2) (j : PairFiber R q.1) : Prop := r₂ s.1 j.1
  let locLbl (q : V × V) (s : PairFiber C q.2) (j : PairFiber R q.1) : CoeffVar := Sum.inr (s.1, j.1)
  have hlocLbl : ∀ q s j s' j', locSupp q s j → locSupp q s' j' →
      locLbl q s j = locLbl q s' j' → s = s' ∧ j = j' := by
    intro q s j s' j' _ _ h
    have hp := Sum.inr.inj h
    exact ⟨Subtype.ext (congrArg Prod.fst hp), Subtype.ext (congrArg Prod.snd hp)⟩
  obtain ⟨v, hv_extra, hv_max⟩ := exists_eval_max_support_rank locSupp locLbl hlocLbl extra hextra
  let a := selA v
  let b := selB v
  have ha : SupportedCoeff r₁ a := fun x y h => by simp [a, selA, h]
  have hb : SupportedCoeff r₂ b := fun x y h => by simp [b, selB, h]
  have hlocal : LocalMaximalRanksTwoRel r₁ r₂ R C b := by
    intro p i _ D hD
    have hev : prunMatD R C b p i =
        evalPolyMat v (suppVarMat (R := ℝ) (locSupp (p, i)) (locLbl (p, i))) := by
      ext s j; by_cases h : r₂ s.1 j.1 <;> simp [prunMatD, b, selB, evalPolyMat, suppVarMat, locSupp, locLbl, h]
    rw [hev]
    exact hv_max (p, i) D fun s j h => hD s j h
  have hdetL : ((prunMatL r₁ r₂ R C a).submatrix (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)).det ≠ 0 := by
    have hev : evalPolyMat v Lminor =
        (prunMatL r₁ r₂ R C a).submatrix (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2) := by
      ext e f
      by_cases h1 : e.1.1.1.2 = f.1.2.1.2 <;> by_cases h2 : r₁ f.1.2.1.1 e.1.1.1.1 <;>
        simp [evalPolyMat, Lminor, Lpoly, suppVarMat, suppL, prunMatL, a, selA, h1, h2]
    rw [← hev, det_evalPolyMat]
    exact hv_extra true
  have hdetN : (((prunMatN r₁ r₂ R C b)ᵀ).submatrix (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)).det ≠ 0 := by
    have hev : evalPolyMat v NTminor =
        ((prunMatN r₁ r₂ R C b)ᵀ).submatrix (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2) := by
      ext e f
      by_cases h1 : f.1.2.1.1 = e.1.1.1.1 <;> by_cases h2 : r₂ f.1.2.1.2 e.1.1.1.2 <;>
        simp [evalPolyMat, NTminor, Npoly, suppVarMat, prunMatN, b, selB, h1, h2]
    rw [← hev, det_evalPolyMat]
    exact hv_extra false
  have hrankL : (prunMatL r₁ r₂ R C a).rank = α.card := by
    refine rank_eq_card_of_maxBipMatching_minor hα_max _ ?_ hdetL
    intro z left hs
    by_cases hc : z.1.2 = left.1.2
    · have hr : ¬ r₁ left.1.1 z.1.1 := fun hr => hs ⟨hc, hr⟩
      simp [prunMatL, a, selA, hc, hr]
    · simp [prunMatL, hc]
  have hrankNT : ((prunMatN r₁ r₂ R C b)ᵀ).rank = β.card := by
    refine rank_eq_card_of_maxBipMatching_minor hβ_max _ ?_ hdetN
    intro z right hs
    by_cases hc : right.1.1 = z.1.1
    · have hr : ¬ r₂ right.1.2 z.1.2 := fun hr => hs ⟨hc, hr⟩
      simp [Matrix.transpose_apply, prunMatN, b, selB, hc, hr]
    · simp [Matrix.transpose_apply, prunMatN, hc]
  -- Step 3: Normalized kernel lifts `U_e ∈ ker L_a`, `W_e ∈ ker N_bᵀ` & linear independence in `ker A_a`.
  have hleftInj : Function.Injective (fun e : ↥Eorig => e.1.1) := fun e f hef =>
    Subtype.ext (hEorig_match.2.1 e.2 f.2 hef)
  have hrightInj : Function.Injective (fun e : ↥Eorig => e.1.2) := fun e f hef =>
    Subtype.ext (hEorig_match.2.2 e.2 f.2 hef)
  have hleftDisj : ∀ (e : ↥Eorig) (f : ↥α), e.1.1 ≠ f.1.2 := fun e f h => by
    have heq := hM.1.2.1 (Finset.mem_filter.mp e.2).2 (Finset.mem_filter.mp f.2).2 (congrArg Sum.inl h)
    cases congrArg Prod.snd heq
  have hrightDisj : ∀ (e : ↥Eorig) (f : ↥β), e.1.2 ≠ f.1.2 := fun e f h => by
    have heq := hM.1.2.2 (Finset.mem_filter.mp e.2).2 (Finset.mem_filter.mp f.2).2 (congrArg Sum.inl h)
    cases congrArg Prod.fst heq
  obtain ⟨U, hU, hUcoord⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (prunMatL r₁ r₂ R C a) (fun f : ↥α => f.1.1) (fun f : ↥α => f.1.2)
    hdetL (by simpa only [Fintype.card_coe] using hrankL.le)
    (fun e : ↥Eorig => e.1.1) hleftInj hleftDisj
  obtain ⟨W, hW, hWcoord⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (prunMatN r₁ r₂ R C b)ᵀ (fun f : ↥β => f.1.1) (fun f : ↥β => f.1.2)
    hdetN (by simpa only [Fintype.card_coe] using hrankNT.le)
    (fun e : ↥Eorig => e.1.2) hrightInj hrightDisj
  have hB_indep : LinearIndependent ℝ (fun e : ↥Eorig => prunMatB r₁ r₂ R C b *ᵥ U e) := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeffs hrel e
    let u : ↥R → ℝ := ∑ f : ↥Eorig, coeffs f • U f
    have hu : prunMatB r₁ r₂ R C b *ᵥ u = 0 := by
      change (prunMatB r₁ r₂ R C b).mulVecLin (∑ f : ↥Eorig, coeffs f • U f) = 0
      simpa only [map_sum, map_smul, Matrix.mulVecLin_apply] using hrel
    have hzero : u e.1.1 = 0 := by
      have hp := conflict_kernel_product_eq_zero_twoRel r₁ r₂ R C b hb hlocal
        u hu (W e) (hW e) e.1.1 e.1.2 (hEorig_match.1 e.1 e.2)
      have hw1 : W e e.1.2 = 1 := by simpa using hWcoord e e
      simpa only [hw1, mul_one] using hp
    have hcoord : u e.1.1 = coeffs e := by
      simp [u, Finset.sum_apply, Pi.smul_apply, hUcoord, smul_eq_mul, mul_ite]
    exact hcoord.symm.trans hzero
  have hB_mem_kerA : ∀ e : ↥Eorig,
      prunMatB r₁ r₂ R C b *ᵥ U e ∈ LinearMap.ker (prunMatA r₁ r₂ R C a).mulVecLin := fun e => by
    rw [LinearMap.mem_ker]
    change prunMatA r₁ r₂ R C a *ᵥ (prunMatB r₁ r₂ R C b *ᵥ U e) = 0
    rw [Matrix.mulVec_mulVec, ← twoRel_comm_square r₁ r₂ R C a b ha hb,
      ← Matrix.mulVec_mulVec, hU e, Matrix.mulVec_zero]
  have hE_le_kerA : Eorig.card ≤ Module.finrank ℝ (LinearMap.ker (prunMatA r₁ r₂ R C a).mulVecLin) := by
    let imgs : ↥Eorig → LinearMap.ker (prunMatA r₁ r₂ R C a).mulVecLin :=
      fun e => ⟨prunMatB r₁ r₂ R C b *ᵥ U e, hB_mem_kerA e⟩
    have hi : LinearIndependent ℝ imgs :=
      LinearIndependent.of_comp (LinearMap.ker (prunMatA r₁ r₂ R C a).mulVecLin).subtype hB_indep
    simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank
  have hA_null : (prunMatA r₁ r₂ R C a).rank +
      Module.finrank ℝ (LinearMap.ker (prunMatA r₁ r₂ R C a).mulVecLin) =
      (HTwoRel r₁ r₂ R C).card := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker (prunMatA r₁ r₂ R C a).mulVecLin
  have hE_NL_le_H : Eorig.card + (prunMatN r₁ r₂ R C b * prunMatL r₁ r₂ R C a).rank ≤
      (HTwoRel r₁ r₂ R C).card := by
    rw [twoRel_comm_square r₁ r₂ R C a b ha hb]
    have hmul := Matrix.rank_mul_le_left (prunMatA r₁ r₂ R C a) (prunMatB r₁ r₂ R C b)
    omega
  have hSyl := matrix_rank_add_rank_le_rank_mul_add_card
    (prunMatL r₁ r₂ R C a) (prunMatN r₁ r₂ R C b)
  simp only [Fintype.card_coe] at hSyl
  have hrankN : (prunMatN r₁ r₂ R C b).rank = β.card := by
    simpa only [Matrix.rank_transpose] using hrankNT
  have hM_bound : M.card ≤ (HTwoRel r₁ r₂ R C).card + (ZTwoRel r₁ r₂ R C).card := by
    omega
  -- Step 4: König's vertex-cover theorem converts `|M| ≤ |H| + |Z|` into `(R', C')`.
  obtain ⟨A, B, hcover, hcov_card, hA_noniso, hB_noniso⟩ :=
    konig_vertexCover_of_maxBipMatching hM
  let DR : Finset (V × V) := A.toLeft.image fun a : ↥R => (a : V × V)
  let DC : Finset (V × V) := B.toLeft.image fun b : ↥C => (b : V × V)
  let R' : Finset (V × V) := R \ DR
  let C' : Finset (V × V) := C \ DC
  have hDR : DR ⊆ R := fun a ha => by obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha; exact a'.2
  have hDC : DC ⊆ C := fun b hb => by obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb; exact b'.2
  have hR' : R' ⊆ R := Finset.sdiff_subset
  have hC' : C' ⊆ C := Finset.sdiff_subset
  have hsurvL : ∀ (a : ↥R), (a : V × V) ∈ R' → Sum.inl a ∉ A := fun a ha haA =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr haA))
  have hsurvR : ∀ (b : ↥C), (b : V × V) ∈ C' → Sum.inl b ∉ B := fun b hb hbB =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hbB))
  have hCF : TwoRelConflictFree r₁ r₂ R' C' := fun a ha b hb hab => by
    rcases hcover (Sum.inl ⟨a, hR' ha⟩) (Sum.inl ⟨b, hC' hb⟩) hab with haA | hbB
    · exact hsurvL ⟨a, hR' ha⟩ ha haA
    · exact hsurvR ⟨b, hC' hb⟩ hb hbB
  have hretL : ∀ a ∈ R, (∀ b ∈ C, ¬ TwoRelConflict r₁ r₂ a b) → a ∈ R' := by
    intro a ha hfree
    refine Finset.mem_sdiff.mpr ⟨ha, fun haDR => ?_⟩
    obtain ⟨a', haA, hval⟩ := Finset.mem_image.mp haDR
    obtain ⟨b, hab⟩ := hA_noniso (Sum.inl a') (Finset.mem_toLeft.mp haA)
    cases b with
    | inl b => exact hfree b b.2 (by simpa only [AugEdge, hval] using hab)
    | inr z =>
      obtain ⟨_, s, _, hs, _, hsj⟩ := mem_ZTwoRel.mp z.2
      exact hfree (z.1.1, s) hs ⟨by simpa only [hval] using hab.2,
        by simpa only [show a.2 = z.1.2 from hval ▸ hab.1] using hsj⟩
  have hretR : ∀ b ∈ C, (∀ a ∈ R, ¬ TwoRelConflict r₁ r₂ a b) → b ∈ C' := by
    intro b hb hfree
    refine Finset.mem_sdiff.mpr ⟨hb, fun hbDC => ?_⟩
    obtain ⟨b', hbB, hval⟩ := Finset.mem_image.mp hbDC
    obtain ⟨a, hab⟩ := hB_noniso (Sum.inl b') (Finset.mem_toLeft.mp hbB)
    cases a with
    | inl a => exact hfree a a.2 (by simpa only [AugEdge, hval] using hab)
    | inr z =>
      obtain ⟨p, _, hp, _, hpi, _⟩ := mem_ZTwoRel.mp z.2
      exact hfree (p, z.1.2) hp ⟨by simpa only [show b.1 = z.1.1 from hval ▸ hab.1] using hpi,
        by simpa only [hval] using hab.2⟩
  let T : Finset (V × V) := (ZTwoRel r₁ r₂ R C).filter fun z =>
    z ∈ leftImageRel r₁ R' ∪ rightImageRel r₂ C'
  have hcharged : T ⊆ (A.toRight ∪ B.toRight).image (fun z : ↥(ZTwoRel r₁ r₂ R C) => (z : V × V)) := by
    intro z hz
    obtain ⟨hzZ, hcovz⟩ := Finset.mem_filter.mp hz
    let z' : ↥(ZTwoRel r₁ r₂ R C) := ⟨z, hzZ⟩
    refine Finset.mem_image.mpr ⟨z', ?_, rfl⟩
    rcases Finset.mem_union.mp hcovz with hzL | hzR
    · obtain ⟨p, hp, hpi⟩ := mem_leftImageRel.mp hzL
      let a' : ↥R := ⟨(p, z.2), hR' hp⟩
      have hzB : Sum.inr z' ∈ B :=
        (hcover (Sum.inl a') (Sum.inr z') ⟨rfl, hpi⟩).resolve_left (hsurvL a' hp)
      exact Finset.mem_union_right _ (Finset.mem_toRight.mpr hzB)
    · obtain ⟨s, hs, hsj⟩ := mem_rightImageRel.mp hzR
      let b' : ↥C := ⟨(z.1, s), hC' hs⟩
      have hzA : Sum.inr z' ∈ A :=
        (hcover (Sum.inr z') (Sum.inl b') ⟨rfl, hsj⟩).resolve_right (hsurvR b' hs)
      exact Finset.mem_union_left _ (Finset.mem_toRight.mpr hzA)
  have hTcard : T.card ≤ A.toRight.card + B.toRight.card := by
    calc
      T.card ≤ ((A.toRight ∪ B.toRight).image (fun z : ↥(ZTwoRel r₁ r₂ R C) => (z : V × V))).card :=
        Finset.card_le_card hcharged
      _ = (A.toRight ∪ B.toRight).card := Finset.card_image_of_injective _ Subtype.val_injective
      _ ≤ A.toRight.card + B.toRight.card := Finset.card_union_le _ _
  have hpart : T.card + (ZTwoRel r₁ r₂ R C \ (leftImageRel r₁ R' ∪ rightImageRel r₂ C')).card =
      (ZTwoRel r₁ r₂ R C).card := by
    have hsdiff : ZTwoRel r₁ r₂ R C \ (leftImageRel r₁ R' ∪ rightImageRel r₂ C') =
        (ZTwoRel r₁ r₂ R C).filter fun z => z ∉ leftImageRel r₁ R' ∪ rightImageRel r₂ C' := by
      ext z; simp [Finset.mem_sdiff, Finset.mem_filter]
    rw [hsdiff]
    exact Finset.card_filter_add_card_filter_not (s := ZTwoRel r₁ r₂ R C)
      (fun z => z ∈ leftImageRel r₁ R' ∪ rightImageRel r₂ C')
  have hdelL : (R \ R').card = A.toLeft.card := by
    change (R \ (R \ DR)).card = A.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDR]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hdelR : (C \ C').card = B.toLeft.card := by
    change (C \ (C \ DC)).card = B.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDC]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hAsplit : A.toLeft.card + A.toRight.card = A.card := Finset.card_toLeft_add_card_toRight
  have hBsplit : B.toLeft.card + B.toRight.card = B.card := Finset.card_toLeft_add_card_toRight
  refine ⟨R', C', hR', hC', hCF, twoRelConflictFree_iff_disjoint.mp hCF, hretL, hretR, ?_⟩
  omega

end TwoRelationDefinitionsAndProof

end Section4BAsymmetricTwoRelationPruning

/-! ## Axiom Audit -/

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.nonAbelian_kemperman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonAbelian_kemperman

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.vertexTransitive_qStepExpansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vertexTransitive_qStepExpansion

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.biWeighted_multiStep_bcct_of_locallySaturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms biWeighted_multiStep_bcct_of_locallySaturated

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.exists_lex_minimizer_biWeighted_bcct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_lex_minimizer_biWeighted_bcct

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.leftFactored_crossResidual_compat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms leftFactored_crossResidual_compat

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.saturated_girthFour_diam3_transpose_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saturated_girthFour_diam3_transpose_cancellation

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.sp2d_gauge_equiv_M_Gamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sp2d_gauge_equiv_M_Gamma

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.sp4_gauge_equiv_skew_Y_charFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sp4_gauge_equiv_skew_Y_charFree

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.unweighted_nestedMultiStep_iff_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unweighted_nestedMultiStep_iff_realWeighted

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.nestedTwo_iff_twoVertex_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nestedTwo_iff_twoVertex_cert

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.pureCycle_oriented_nestedMultiStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pureCycle_oriented_nestedMultiStep

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.undirectedGirth_ge_q_add_two_qStepExpansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms undirectedGirth_ge_q_add_two_qStepExpansion

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.stage5_symplectic_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stage5_symplectic_conservation

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.stage5_symplectic_rank_monotonicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stage5_symplectic_rank_monotonicity

/-- info: 'DATG.Core.AsymmetricBCCTAndKemperman.asymmetric_two_relation_pruning_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms asymmetric_two_relation_pruning_real

end DATG.Core.AsymmetricBCCTAndKemperman
