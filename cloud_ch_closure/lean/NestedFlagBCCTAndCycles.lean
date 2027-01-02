/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Nested-Flag Bi-Weighted BCCT, Full `Sp_{2d}` Gauge Closure, Fixed-`m` Blowup Duality,
Pure-Cycle Rigidity, and All-`q` / All-`m` Circulation Closures

This standalone, pure-Mathlib Lean 4.35.0 module formalizes five unconditional all-order /
all-`m` / all-`q` structural theorems of Directed Arithmetic Tensor Geometry (DATG):

## Section 1: Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT
* `NestedFlagBCCTAndCycles.biWeighted_multiStep_bcct_of_locallySaturated` and
  `NestedFlagBCCTAndCycles.exists_lex_minimizer_biWeighted_bcct`: for independent nonnegative
  weight vectors `p, w : V → ℝ`, compatible reflexive `(A₁, A₂)`, `S₀ ⊆ A₁ ∩ A₂`, arbitrary
  (not necessarily nested) target steps `T₁, ..., Tₘ ⊆ A₂`, and `λ ∈ Δₘ`, every locally saturated
  pair (in particular every lexicographic minimizer) satisfies the bi-weighted residual energy
  bound via exact bi-weight swap (`p v * w y = w y * p v`), decoupled `H₁`-only induction, and
  zero-compactness Archimedean real-weighted Hall transport.
* `NestedFlagBCCTAndCycles.leftFactored_crossResidual_compat` and
  `NestedFlagBCCTAndCycles.relPow_crossResidual_compat`: `A`-left-factored cross-residual
  compatibility `(R₁ · B) ∩ (R₂ · A)ᵀ = Δ` whenever `B° ⊆ A° · B` (in particular all `B = A^k`).
* `NestedFlagBCCTAndCycles.saturated_c3Free_ext_singleton` and
  `NestedFlagBCCTAndCycles.saturated_c3Free_diam3_transpose_cancellation`: exact singleton
  collapse of `Ext(A, A²)` and exact transpose cancellation `Term₁ + Term₂ = 0` on every
  saturated `C₃`-free digraph of diameter `≤ 3`.

## Section 2: Full `Sp_{2d}` Matrix-Bracket Gauge Closure
* `NestedFlagBCCTAndCycles.sp2d_gauge_equiv_M_Gamma`: for all `d`, any commutative ring `K`
  with `Invertible (2 : K)` (in particular any field with `char K ≠ 2`), any invertible `M` and
  skew `Γᵀ = -Γ`, exact matrix-bracket identity `[S_{M, Γ}(x), S_{M, Γ}(y)]_{I_d} = [x, y]_{M, Γ}`
  with explicit two-sided inverse, bimodule equivariance, and `X`-subspace preservation.
* `NestedFlagBCCTAndCycles.sp4_gauge_equiv_skew_Y_charFree`: for `d = 2` over ANY commutative
  ring `K` (including characteristic `2`), exact gauge equivalence eliminating skew `Y`-`Y`
  pairing `Λ` while preserving the `X`-subspace whenever `B₀ ⊆ A`.

## Section 3: Fixed-`m` Nested-Flag Blowup, Converse-Row Duality & Carathéodory 2-Vertex Law
* `NestedFlagBCCTAndCycles.cfzMat_transpose_eq` and
  `NestedFlagBCCTAndCycles.sum_p_cfzRow_eq_sum_w_cfzRow_transpose`: exact matrix transpose
  identity `cfzMat(A, B)ᵀ = cfzMat(Aᵀ, Bᵀ)` and converse-row bilinear duality.
* `NestedFlagBCCTAndCycles.indepBlowup_cfzRow_eq` and
  `NestedFlagBCCTAndCycles.unweighted_nestedM_CFZ_iff_realWeighted`: fixed-`m` independent-set
  blowup identity and unconditional equivalence between unweighted and real-weighted
  `Nested-m CFZ` for every `m ≥ 1`.
* `NestedFlagBCCTAndCycles.nested2_iff_twoVertex_cert`: elementary zero-Farkas Carathéodory
  2-vertex characterization of `Nested2-CFZ` for fixed `(B₁, B₂, w)`.

## Section 4: Oriented Reverse-Covering Lemma & All-`L`, All-`m` Pure-Cycle Closure
* `NestedFlagBCCTAndCycles.oriented_reverse_covering_forced_neg`: in any oriented `A`,
  `(u, v) ∈ A°` and `(v, u) ∈ C(B)` forces a `-1` entry in `cfzMat A B'` at every witness `x`
  and every `B' ⊇ B` in `B(A)`.
* `NestedFlagBCCTAndCycles.pureCycle_chordless_forcing`,
  `NestedFlagBCCTAndCycles.pureCycle_row_dominance`, and
  `NestedFlagBCCTAndCycles.pureCycle_oriented_nestedM_CFZ`: for every `L ≥ 3`, every oriented
  `A ⊇ C_L` on `ZMod L`, and every nested chain `Δ ⊆ B₁ ⊆ ⋯ ⊆ Bₘ ∈ B(A)` with pure-cycle
  matrix support, rigid forcing `C_L ⊆ Bₘ ⇒ A = C_L`, pointwise dominance `a_k ≤ b_k`, and
  explicit dual `p_k = 1 / b_k` certifying `Nested-m CFZ` for all `λ ∈ Δₘ` and all `w ≥ 0`.

## Section 5: Exact Circulation Cancellation & All-`q` / All-`m` Unconditional Closures
* `NestedFlagBCCTAndCycles.exact_circulation_cancellation_identity`: exact cancellation identity
  `∑ u, p u * cfzRow A B w u = ∑ (u, v), c u v * (w(B°(v) ∩ A°(u)) - w((C(B) \ A)(u) \ B°(v)))`.
* `NestedFlagBCCTAndCycles.shortcutFree_circulation_nestedM_CFZ`: simultaneous weight-independent
  closure for all `B ⊆ B_max` under a shortcut-free circulation.
* `NestedFlagBCCTAndCycles.shortcutFree_or_acyclic_weighted_SNCq_and_CHq` and
  `NestedFlagBCCTAndCycles.undirectedGirth_ge_q_add_two_weighted_SNCq_and_CHq`: unconditional
  all-`q` (`q ≥ 2`) real-weighted `SNC_q(α)`, `SNC_q`, and `CH(q)` closure for every arbitrary
  orientation of every finite undirected graph of girth `≥ q + 2`.
* `NestedFlagBCCTAndCycles.transitiveTriangleFree_nestedM_CFZ_subA` and
  `NestedFlagBCCTAndCycles.bipartite_nestedM_CFZ_subA`: unconditional all-`m` closure for all
  subrelation tuples `B₁, ..., Bₘ ⊆ A` on every transitive-triangle-free / bipartite oriented
  digraph.
-/

namespace NestedFlagBCCTAndCycles

open scoped BigOperators Matrix

/-! ## Section 0: Core Reflexive Relation Algebra, Boundaries, and CFZ Primitives -/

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

/-- CFZ matrix entry `M(A, B)_{i, j} = 1_{i ≠ j} (1_A(i, j) + 1_B(i, j) - 1_{C(B)}(i, j))`. -/
noncomputable def cfzMat (A B : ReflRel V) (i j : V) : ℝ :=
  open Classical in
  if i = j then 0
  else
    (if A.rel i j then (1 : ℝ) else 0) +
    (if B.rel i j then (1 : ℝ) else 0) -
    (if (symComp A B).rel i j then (1 : ℝ) else 0)

/-- CFZ weighted row payoff `cfzRow A B w i = ∑ j, cfzMat A B i j * w j`. -/
noncomputable def cfzRow (A B : ReflRel V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, cfzMat A B i j * w j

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

private lemma cfzMat_eq_indicator_sub (A B : ReflRel V) (i j : V) :
    cfzMat A B i j =
      (open Classical in if j ∈ strictOut B i then (1 : ℝ) else 0) -
      (open Classical in if (symComp A B).rel i j ∧ ¬ A.rel i j then (1 : ℝ) else 0) := by
  classical
  simp only [cfzMat, mem_strictOut]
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

private lemma cfzRow_eq_strictOut_sub_symCompDiff (A B : ReflRel V) (w : V → ℝ) (i : V) :
    cfzRow A B w i =
      (∑ j ∈ strictOut B i, w j) -
        ∑ j ∈ (open Classical in Finset.univ.filter fun j => (symComp A B).rel i j ∧ ¬ A.rel i j),
          w j := by
  classical
  simp only [cfzRow, cfzMat_eq_indicator_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [strictOut, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ≠ i ∧ B.rel i j <;> simp [hj]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

omit [Fintype V] in
private lemma cfzMat_abs_le_one (A B : ReflRel V) (i j : V) :
    |cfzMat A B i j| ≤ 1 := by
  classical
  unfold cfzMat
  by_cases hij : i = j
  · simp [hij]
  · by_cases hA : A.rel i j
    · have hC : (symComp A B).rel i j := Or.inl ⟨j, hA, B.refl j⟩
      by_cases hB : B.rel i j <;> simp [hij, hA, hB, hC]
    · by_cases hB : B.rel i j
      · have hC : (symComp A B).rel i j := Or.inr ⟨j, hB, A.refl j⟩
        simp [hij, hA, hB, hC]
      · by_cases hC : (symComp A B).rel i j <;> simp [hij, hA, hB, hC]

end CoreFinsetPrimitives

/-! ## Section 1: Theorem 1 — Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT,
Cross-Residual Compatibility & Exact Saturated-`C₃`-Free Cancellation -/

section Theorem1BiWeightedBCCT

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

/-- Unweighted-outer tie-breaker energy used to enforce local saturation even where `p v = 0` or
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

/-- **Theorem 1 (Unconditional All-`m` Bi-Weighted Multi-Step Asymmetric BCCT):**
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

/-- info: 'NestedFlagBCCTAndCycles.biWeighted_multiStep_bcct_of_locallySaturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms biWeighted_multiStep_bcct_of_locallySaturated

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

/-- info: 'NestedFlagBCCTAndCycles.exists_lex_minimizer_biWeighted_bcct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_lex_minimizer_biWeighted_bcct

end MultiStepBiWeighted

section CrossResidualAndSaturatedObstruction

variable {V : Type*}

/-- `B` is `A`-left-factored (`B° ⊆ A° · B`): every non-diagonal `B`-edge begins with a
non-diagonal `A`-step into `B`. -/
def IsLeftFactored (A B : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → B.rel u v → ∃ z : V, z ≠ u ∧ A.rel u z ∧ B.rel z v

/-- **Corollary 1a (`A`-Left-Factored Cross-Residual Compatibility):**
Whenever `A ⊆ B`, `B° ⊆ A° · B`, and `(H₁, H₂) ∈ Ext(A, B)` with `R₁ = A \ H₁` and
`R₂ = B \ H₂`, we unconditionally have `(R₁ · B) ∩ (R₂ · A)ᵀ = Δ`. -/
theorem leftFactored_crossResidual_compat {A B H₁ H₂ : ReflRel V}
    (hAB : RelSub A B) (hLF : IsLeftFactored A B) (hExt : IsExtPair A B H₁ H₂) :
    Compatible (relComp (leftResidual A H₁) B) (relComp (leftResidual B H₂) A) := by
  let R₁ := leftResidual A H₁
  let R₂ := leftResidual B H₂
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

/-- info: 'NestedFlagBCCTAndCycles.leftFactored_crossResidual_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leftFactored_crossResidual_compat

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

/-- Specialization of Corollary 1a to every relational power `B = A^k` (`k ≥ 1`). -/
theorem relPow_crossResidual_compat {A H₁ H₂ : ReflRel V} {k : ℕ} (hk : 1 ≤ k)
    (hExt : IsExtPair A (relPow A k) H₁ H₂) :
    Compatible (relComp (leftResidual A H₁) (relPow A k))
      (relComp (leftResidual (relPow A k) H₂) A) :=
  leftFactored_crossResidual_compat
    (by simpa only [relPow_one] using relPow_mono_of_le A hk)
    (relPow_isLeftFactored A k) hExt

/-- info: 'NestedFlagBCCTAndCycles.relPow_crossResidual_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relPow_crossResidual_compat

/-- **Saturated `C₃`-Free Singleton Collapse (`Ext(A, A²) = {(A, A²)}`):**
Whenever `A ∩ (A²)ᵀ = Δ` and `A ∪ (A²)ᵀ = V × V`, `(A, A²)` is the unique element of
`Ext(A, A²)`. -/
theorem saturated_c3Free_ext_singleton {A H₁ H₂ : ReflRel V}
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

/-- info: 'NestedFlagBCCTAndCycles.saturated_c3Free_ext_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms saturated_c3Free_ext_singleton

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

/-- **Exact Saturated-`C₃`-Free Transpose-Cancellation Identity (`Term₁ + Term₂ = 0`):**
On every saturated `C₃`-free digraph of diameter `≤ 3` (`A ∩ (A²)ᵀ = Δ`, `A ∪ (A²)ᵀ = V × V`,
and `A³ = V × V`, e.g., `C₄` and `G6_bip`), for ALL real vectors `p, w : V → ℝ`:
1. The `H₁`-gap equals `(1/2) * ∑ v, p v * (3 * b₁({v}) - b₃({v}))`.
2. The `H₁`-gap and `H₂`-residual gap cancel IDENTICALLY: `Term₁ + Term₂ = 0`. -/
theorem saturated_c3Free_diam3_transpose_cancellation {A : ReflRel V}
    (hC3 : Compatible A (relPow A 2))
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
      · have hnA2vu : ¬ (relPow A 2).rel v u := fun h => huv (hC3 u v hAuv h)
        have hnAvu : ¬ A.rel v u := fun h => hnA2vu (hAsubA2 v u h)
        simp [huv, hvu, hAuv, h3uv, h3vu, hnA2vu, hnAvu]
        ring
      · have hA2vu : (relPow A 2).rel v u := (hMax u v huv).resolve_left hAuv
        by_cases hAvu : A.rel v u <;> simp [huv, hvu, hAuv, h3uv, h3vu, hA2vu, hAvu]

/-- info: 'NestedFlagBCCTAndCycles.saturated_c3Free_diam3_transpose_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms saturated_c3Free_diam3_transpose_cancellation

end CrossResidualAndSaturatedObstruction

end Theorem1BiWeightedBCCT

/-! ## Section 2: Theorem 2 — Full `Sp_{2d}` Matrix-Bracket Gauge Closure -/

section Theorem2SpGaugeClosure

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

/-- **Theorem 2a (Full `Sp_{2d}` Matrix-Bracket Gauge Closure for `(M, Γ)`):**
For ANY commutative ring `K` with `Invertible (2 : K)` (in particular ANY field with `char K ≠ 2`),
ANY `d, n : ℕ`, ANY invertible `M` (`M * M_inv = 1`, `M_inv * M = 1`), and ANY skew-symmetric
`Γ` (`Γᵀ = -Γ`):
1. `[S_{M, Γ}(x), S_{M, Γ}(y)]_{I_d, 0} = [x, y]_{M, Γ}` identically for all `x, y`;
2. `spGaugeMGamma` is a bijection with explicit inverse `spGaugeMGammaInv`;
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
  · -- Part 1: Exact matrix-bracket identity
    have hSplit :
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
  · -- Part 2a: Left inverse
    ext k a b
    · simp only [spGaugeMGammaInv, spGaugeMGamma, mulLeftMat_mul, ← Matrix.transpose_mul, hMR,
        Matrix.transpose_one, mulLeftMat_one]
    · have hCancel :
          mulLeftMat ((⅟(2 : K) • (M_inv * Γ)) * M_invᵀ) (mulLeftMat Mᵀ x.1) =
            mulLeftMat (⅟(2 : K) • (M_inv * Γ)) x.1 := by
        rw [mulLeftMat_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hMR, Matrix.transpose_one,
          Matrix.mul_one]
      simp only [spGaugeMGammaInv, spGaugeMGamma, hCancel, add_sub_cancel_right]
  · -- Part 2b: Right inverse
    ext k a b
    · simp only [spGaugeMGammaInv, spGaugeMGamma, mulLeftMat_mul, ← Matrix.transpose_mul, hML,
        Matrix.transpose_one, mulLeftMat_one]
    · have hCancel :
          mulLeftMat (⅟(2 : K) • (M_inv * Γ)) (mulLeftMat M_invᵀ u.1) =
            mulLeftMat ((⅟(2 : K) • (M_inv * Γ)) * M_invᵀ) u.1 :=
        mulLeftMat_mul _ _ _
      simp only [spGaugeMGammaInv, spGaugeMGamma, hCancel, sub_add_cancel]
  · -- Part 3: Bimodule equivariance
    constructor
    · ext k a b <;> simp only [spGaugeMGamma, mulLeftMat, Finset.mul_sum, Matrix.mul_smul, mul_add]
    · ext k a b <;> simp only [spGaugeMGamma, mulLeftMat, Finset.sum_mul, Matrix.smul_mul, add_mul]
  · -- Part 4: Subspace preservation
    refine ⟨?_, ?_, ?_, ?_⟩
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

/-- info: 'NestedFlagBCCTAndCycles.sp2d_gauge_equiv_M_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sp2d_gauge_equiv_M_Gamma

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

/-- **Theorem 2b (Characteristic-Free `Sp₄` Skew `Y`-`Y` Gauge Closure):**
Over ANY commutative ring `K` (including characteristic `2`!), for ANY `n : ℕ` and ANY `lam : K`:
1. `[T_λ(x), T_λ(y)]_{I₂, 0} = [x, y]_{I₂, Λ}` identically for all `x, y`;
2. `T_λ` is a bijection with explicit inverse `T_{-λ}`;
3. `T_λ` commutes with left and right `M_n(K)`-multiplication;
4. `T_λ` and `T_{-λ}` preserve the subspace `X` whenever `S_B 0 ⊆ S_A` (in particular
   `B₀ = A ⊆ B₁`). -/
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

/-- info: 'NestedFlagBCCTAndCycles.sp4_gauge_equiv_skew_Y_charFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sp4_gauge_equiv_skew_Y_charFree

end Theorem2SpGaugeClosure

/-! ## Section 3: Theorem 3 — Fixed-`m` Nested-Flag Blowup, Converse-Row Transpose Duality
& Carathéodory 2-Vertex Law -/

section Theorem3BlowupAndTransposeDuality

section TransposeDuality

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

/-- **Exact CFZ Matrix Transpose Identity:** `cfzMat(A, B)ᵀ = cfzMat(Aᵀ, Bᵀ)` identically. -/
theorem cfzMat_transpose_eq (A B : ReflRel V) (i j : V) :
    cfzMat A B j i = cfzMat A.transpose B.transpose i j := by
  classical
  have hC := symComp_transpose_iff A B i j
  unfold cfzMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hA_iff : A.transpose.rel i j ↔ A.rel j i := Iff.rfl
    have hB_iff : B.transpose.rel i j ↔ B.rel j i := Iff.rfl
    by_cases hA : A.rel j i <;> by_cases hB : B.rel j i <;>
      by_cases hC' : (symComp A B).rel j i <;>
      simp [hij, hji, hA, hB, hC', hA_iff, hB_iff, ← hC]

/-- info: 'NestedFlagBCCTAndCycles.cfzMat_transpose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cfzMat_transpose_eq

/-- **Converse-Row Transpose Duality:**
`∑ i, p i * cfzRow A B w i = ∑ j, w j * cfzRow Aᵀ Bᵀ p j` identically for all `p, w : V → ℝ`. -/
theorem sum_p_cfzRow_eq_sum_w_cfzRow_transpose [Fintype V] (A B : ReflRel V) (p w : V → ℝ) :
    ∑ i : V, p i * cfzRow A B w i = ∑ j : V, w j * cfzRow A.transpose B.transpose p j := by
  simp only [cfzRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [cfzMat_transpose_eq A B j i]
  ring

/-- info: 'NestedFlagBCCTAndCycles.sum_p_cfzRow_eq_sum_w_cfzRow_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_p_cfzRow_eq_sum_w_cfzRow_transpose

end TransposeDuality

section FixedMBlowup

/-- Independent-set blowup of a reflexive relation `R` replacing each vertex `i` by an
independent fiber `Fin (mult i)`. -/
def indepBlowupRel {V : Type*} (R : ReflRel V) (mult : V → ℕ) :
    ReflRel (Σ i : V, Fin (mult i)) where
  rel u v := u = v ∨ (u.1 ≠ v.1 ∧ R.rel u.1 v.1)
  refl _ := Or.inl rfl

/-- Nested compatible chain predicate `B₁ ⊆ ⋯ ⊆ Bₘ ∈ B(A)`. -/
def IsNestedCompatChain {V : Type*} {m : ℕ} (A : ReflRel V) (B : Fin m → ReflRel V) : Prop :=
  (∀ r : Fin m, Compatible A (B r)) ∧ ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → RelSub (B r₁) (B r₂)

private lemma indepBlowupRel_relSub {V : Type*} {P Q : ReflRel V} (hPQ : RelSub P Q)
    (mult : V → ℕ) : RelSub (indepBlowupRel P mult) (indepBlowupRel Q mult) := by
  rintro u v (rfl | ⟨hne, hrel⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨hne, hPQ u.1 v.1 hrel⟩

private lemma indepBlowupRel_compatible {V : Type*} {P Q : ReflRel V} (hPQ : Compatible P Q)
    (mult : V → ℕ) : Compatible (indepBlowupRel P mult) (indepBlowupRel Q mult) := by
  rintro u v (rfl | ⟨hne, hP⟩) (hEq | ⟨_, hQ⟩)
  · rfl
  · rfl
  · exact hEq.symm
  · exact (hne (hPQ u.1 v.1 hP hQ)).elim

private lemma indepBlowup_symComp_same_fiber {V : Type*} {A B : ReflRel V}
    (hCompat : Compatible A B) (mult : V → ℕ)
    {u v : Σ i : V, Fin (mult i)} (hfib : u.1 = v.1) (huv : u ≠ v) :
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

private lemma indepBlowup_symComp_diff_fiber {V : Type*} (A B : ReflRel V)
    {mult : V → ℕ} (hmult : ∀ i : V, 0 < mult i)
    {u v : Σ i : V, Fin (mult i)} (hfib : u.1 ≠ v.1) :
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

/-- **Exact Independent-Set Blowup CFZ Identity (`indepBlowup_cfzRow_eq`):**
For any compatible `(A, B)` and positive integer multiplicities `mult : V → ℕ`, the unweighted
CFZ row on `(indepBlowupRel A mult, indepBlowupRel B mult)` at any lifted vertex `u` equals
`cfzRow A B (fun i => (mult i : ℝ)) u.1` identically. -/
theorem indepBlowup_cfzRow_eq {V : Type*} [Fintype V]
    {A B : ReflRel V} (hCompat : Compatible A B)
    (mult : V → ℕ) (hmult : ∀ i : V, 0 < mult i)
    (u : Σ i : V, Fin (mult i)) :
    cfzRow (indepBlowupRel A mult) (indepBlowupRel B mult) (fun _ => (1 : ℝ)) u =
      cfzRow A B (fun i => (mult i : ℝ)) u.1 := by
  classical
  simp only [cfzRow, mul_one]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : u.1 = j
  · subst hj
    have hdiag : cfzMat A B u.1 u.1 = 0 := by simp [cfzMat]
    rw [hdiag, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases huv : u = ⟨u.1, b⟩
    · simp [cfzMat, huv]
    · have hnotC := indepBlowup_symComp_same_fiber hCompat mult (u := u) (v := ⟨u.1, b⟩) rfl huv
      rw [cfzMat]
      simp only [huv, ↓reduceIte, hnotC]
      simp [indepBlowupRel, huv]
  · have hterm : ∀ b : Fin (mult j),
        cfzMat (indepBlowupRel A mult) (indepBlowupRel B mult) u ⟨j, b⟩ = cfzMat A B u.1 j := by
      intro b
      have huv : u ≠ ⟨j, b⟩ := fun h => hj (congrArg Sigma.fst h)
      have hC := indepBlowup_symComp_diff_fiber A B hmult (u := u) (v := ⟨j, b⟩) hj
      rw [cfzMat, cfzMat]
      simp only [huv, hj, ↓reduceIte, hC]
      simp [indepBlowupRel, huv, hj]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- info: 'NestedFlagBCCTAndCycles.indepBlowup_cfzRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms indepBlowup_cfzRow_eq

/-- **Theorem 3 (Fixed-`m` Unweighted ↔ Real-Weighted `Nested-m CFZ` Blowup Equivalence):**
For every fixed `m : ℕ`, unweighted `Nested-m CFZ` over all finite nonempty oriented digraphs is
logically equivalent to full nonnegative real-weighted `Nested-m CFZ` over all finite nonempty
oriented digraphs. -/
theorem unweighted_nestedM_CFZ_iff_realWeighted.{u} (m : ℕ) :
    (∀ (V : Type u) [Fintype V] [Nonempty V] (A : ReflRel V) (B : Fin m → ReflRel V)
      (lam : Fin m → ℝ),
      Compatible A A → IsNestedCompatChain A B →
      (∀ r : Fin m, 0 ≤ lam r) → (∑ r : Fin m, lam r = 1) →
      ∃ i : V, ∑ r : Fin m, lam r * cfzRow A (B r) (fun _ => (1 : ℝ)) i ≤ 0) ↔
    (∀ (V : Type u) [Fintype V] [Nonempty V] (A : ReflRel V) (B : Fin m → ReflRel V)
      (lam : Fin m → ℝ) (w : V → ℝ),
      Compatible A A → IsNestedCompatChain A B →
      (∀ r : Fin m, 0 ≤ lam r) → (∑ r : Fin m, lam r = 1) → (∀ v : V, 0 ≤ w v) →
      ∃ i : V, ∑ r : Fin m, lam r * cfzRow A (B r) w i ≤ 0) := by
  constructor
  · intro hUnw V _ _ A B lam w hA hChain hlam hlam_sum hw
    by_contra hall
    push Not at hall
    let f : V → ℝ := fun i => ∑ r : Fin m, lam r * cfzRow A (B r) w i
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty f
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      exact fun i _ => hall i
    obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
    let mult : V → ℕ := fun v => ⌊(K : ℝ) * w v⌋₊ + 1
    have hmult_pos : ∀ v : V, 0 < mult v := fun _ => Nat.succ_pos _
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hmult_diff : ∀ v : V, |(mult v : ℝ) - (K : ℝ) * w v| ≤ 1 := by
      intro v
      have hlo : (K : ℝ) * w v < (mult v : ℝ) := by
        simp only [mult, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one ((K : ℝ) * w v)
      have hhi : (mult v : ℝ) ≤ (K : ℝ) * w v + 1 := by
        simp only [mult, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (mul_nonneg hK_nonneg (hw v))]
      rw [abs_le]
      constructor <;> linarith
    let V' : Type u := Σ i : V, Fin (mult i)
    have : Nonempty V' := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨⟨v₀, ⟨0, hmult_pos v₀⟩⟩⟩
    let A' : ReflRel V' := indepBlowupRel A mult
    let B' : Fin m → ReflRel V' := fun r => indepBlowupRel (B r) mult
    have hA' : Compatible A' A' := indepBlowupRel_compatible hA mult
    have hChain' : IsNestedCompatChain A' B' :=
      ⟨fun r => indepBlowupRel_compatible (hChain.1 r) mult,
       fun r₁ r₂ hle => indepBlowupRel_relSub (hChain.2 r₁ r₂ hle) mult⟩
    obtain ⟨u, hu⟩ := hUnw V' A' B' lam hA' hChain' hlam hlam_sum
    have hu_eq :
        ∑ r : Fin m, lam r * cfzRow A' (B' r) (fun _ => (1 : ℝ)) u =
          ∑ r : Fin m, lam r * cfzRow A (B r) (fun v => (mult v : ℝ)) u.1 :=
      Finset.sum_congr rfl fun r _ => by rw [indepBlowup_cfzRow_eq (hChain.1 r) mult hmult_pos u]
    rw [hu_eq] at hu
    have hRow_approx :
        (K : ℝ) * f u.1 - (Fintype.card V : ℝ) ≤
          ∑ r : Fin m, lam r * cfzRow A (B r) (fun v => (mult v : ℝ)) u.1 := by
      have hEach : ∀ r : Fin m,
          (K : ℝ) * cfzRow A (B r) w u.1 - (Fintype.card V : ℝ) ≤
            cfzRow A (B r) (fun v => (mult v : ℝ)) u.1 := by
        intro r
        have hdiff_eq :
            cfzRow A (B r) (fun v => (mult v : ℝ)) u.1 - (K : ℝ) * cfzRow A (B r) w u.1 =
              ∑ j : V, cfzMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
          simp only [cfzRow, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hge : -(Fintype.card V : ℝ) ≤
            ∑ j : V, cfzMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
          have hterm : ∀ j : V,
              -(1 : ℝ) ≤ cfzMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) := by
            intro j
            have habs : |cfzMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j)| ≤ 1 := by
              rw [abs_mul]
              calc
                |cfzMat A (B r) u.1 j| * |(mult j : ℝ) - (K : ℝ) * w j|
                  ≤ 1 * 1 := mul_le_mul (cfzMat_abs_le_one A (B r) u.1 j) (hmult_diff j)
                      (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact (abs_le.mp habs).1
          calc
            -(Fintype.card V : ℝ) = ∑ _j : V, (-(1 : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j : V, cfzMat A (B r) u.1 j * ((mult j : ℝ) - (K : ℝ) * w j) :=
              Finset.sum_le_sum fun j _ => hterm j
        linarith
      calc
        (K : ℝ) * f u.1 - (Fintype.card V : ℝ)
          = ∑ r : Fin m, lam r * ((K : ℝ) * cfzRow A (B r) w u.1 - (Fintype.card V : ℝ)) := by
              simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul,
                hlam_sum, one_mul]
              congr 1
              refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ r : Fin m, lam r * cfzRow A (B r) (fun v => (mult v : ℝ)) u.1 :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hEach r) (hlam r)
    have hδ_le : δ ≤ f u.1 := Finset.inf'_le f (Finset.mem_univ u.1)
    have hKδ : (Fintype.card V : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    have hKf : (K : ℝ) * δ ≤ (K : ℝ) * f u.1 := mul_le_mul_of_nonneg_left hδ_le hK_nonneg
    linarith
  · intro hW V _ _ A B lam hA hChain hlam hlam_sum
    exact hW V A B lam (fun _ => 1) hA hChain hlam hlam_sum (fun _ => zero_le_one)

/-- info: 'NestedFlagBCCTAndCycles.unweighted_nestedM_CFZ_iff_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unweighted_nestedM_CFZ_iff_realWeighted

/-- **Carathéodory 2-Vertex Law for `Nested2-CFZ` (Elementary Zero-Farkas Proof):**
For any finite nonempty `V` and any two payoff vectors `f₁, f₂ : V → ℝ` (e.g. `cfzRow A B₁ w`
and `cfzRow A B₂ w`), every convex combination `λ₁ f₁ + λ₂ f₂` has a nonpositive entry if and
only if there exists a 2-vertex distribution `t δ_i + (1 - t) δ_j` certifying both `f₁` and `f₂`
simultaneously. -/
theorem nested2_iff_twoVertex_cert {V : Type*} [Finite V] [Nonempty V] (f₁ f₂ : V → ℝ) :
    (∀ lam₁ lam₂ : ℝ, 0 ≤ lam₁ → 0 ≤ lam₂ → lam₁ + lam₂ = 1 →
      ∃ i : V, lam₁ * f₁ i + lam₂ * f₂ i ≤ 0) ↔
    ∃ i j : V, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * f₁ i + (1 - t) * f₁ j ≤ 0 ∧ t * f₂ i + (1 - t) * f₂ j ≤ 0 := by
  cases nonempty_fintype V
  classical
  constructor
  · intro hAll
    by_cases hSingle : ∃ i : V, f₁ i ≤ 0 ∧ f₂ i ≤ 0
    · rcases hSingle with ⟨i, h1, h2⟩
      exact ⟨i, i, 1, zero_le_one, le_rfl, by linarith, by linarith⟩
    · push Not at hSingle
      let I₁ : Finset V := Finset.univ.filter fun i => f₁ i ≤ 0
      let I₂ : Finset V := Finset.univ.filter fun j => f₂ j ≤ 0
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
        let I₂neg : Finset V := I₂.filter fun j => f₂ j < 0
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

/-- info: 'NestedFlagBCCTAndCycles.nested2_iff_twoVertex_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nested2_iff_twoVertex_cert

end FixedMBlowup

end Theorem3BlowupAndTransposeDuality

/-! ## Section 4: Theorem 4 — Oriented Reverse-Covering Lemma & All-`L`, All-`m` Pure-Cycle
Oriented `Nested-m CFZ` Closure -/

section Theorem4OrientedPureCycle

section ReverseCovering

variable {V : Type*}

/-- **Theorem 4a (Oriented Reverse-Covering / Forced `-1` Lemma):**
In any finite reflexive oriented relation `A` (`Compatible A A`), if `(u, v) ∈ A°` and `B ⊆ B'`
with `B' ∈ B(A)`, then:
1. Any witness `x` with `A v x ∧ B x u` satisfies `x ≠ u ∧ x ≠ v ∧ cfzMat A B' x v = -1`.
2. Any witness `x` with `B v x ∧ A x u` satisfies `x ≠ u ∧ x ≠ v ∧ cfzMat A B' u x = -1`.
3. Consequently, whenever `(v, u) ∈ C(B)`, there exists `x ∉ {u, v}` with
   `cfzMat A B' x v = -1 ∨ cfzMat A B' u x = -1`. -/
theorem oriented_reverse_covering_forced_neg {A B B' : ReflRel V}
    (hA : Compatible A A) (hB' : Compatible A B') (hBB' : RelSub B B')
    {u v : V} (huv : u ≠ v) (hAuv : A.rel u v) :
    (∀ x : V, A.rel v x → B.rel x u → x ≠ u ∧ x ≠ v ∧ cfzMat A B' x v = -1) ∧
    (∀ x : V, B.rel v x → A.rel x u → x ≠ u ∧ x ≠ v ∧ cfzMat A B' u x = -1) ∧
    ((symComp A B).rel v u →
      ∃ x : V, x ≠ u ∧ x ≠ v ∧ (cfzMat A B' x v = -1 ∨ cfzMat A B' u x = -1)) := by
  have h1 : ∀ x : V, A.rel v x → B.rel x u → x ≠ u ∧ x ≠ v ∧ cfzMat A B' x v = -1 := by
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
    simp [cfzMat, hxv, hnA, hnB', hC]
  have h2 : ∀ x : V, B.rel v x → A.rel x u → x ≠ u ∧ x ≠ v ∧ cfzMat A B' u x = -1 := by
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
    simp [cfzMat, hxu.symm, hnA, hnB', hC]
  refine ⟨h1, h2, fun hCvu => ?_⟩
  rcases hCvu with ⟨x, hAvx, hBxu⟩ | ⟨x, hBvx, hAxu⟩
  · rcases h1 x hAvx hBxu with ⟨hxu, hxv, hM⟩
    exact ⟨x, hxu, hxv, Or.inl hM⟩
  · rcases h2 x hBvx hAxu with ⟨hxu, hxv, hM⟩
    exact ⟨x, hxu, hxv, Or.inr hM⟩

/-- info: 'NestedFlagBCCTAndCycles.oriented_reverse_covering_forced_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms oriented_reverse_covering_forced_neg

end ReverseCovering

section PureCycleClosure

/-- Reflexive directed `L`-cycle `C_L` on `ZMod L`: `u = v ∨ v = u + 1`. -/
def cycleRel (L : ℕ) : ReflRel (ZMod L) where
  rel u v := u = v ∨ v = u + 1
  refl _ := Or.inl rfl

/-- Pure-cycle matrix support: `cfzMat A B` vanishes on every chord of `C_L`. -/
def IsPureCycleSupport {L : ℕ} (A B : ReflRel (ZMod L)) : Prop :=
  ∀ i j : ZMod L, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → cfzMat A B i j = 0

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

/-- **Theorem 4b, Part (1) (Rigid Chordless Forcing):**
For every `L ≥ 3`, every oriented `A ⊇ C_L` on `ZMod L`, and every `B ∈ B(A)` with
`C_L ⊆ B` and pure-cycle matrix support `IsPureCycleSupport A B`:
`A = cycleRel L` (zero chords in `A`!) and `∀ i j, j ≠ i - 1 → B.rel i j`. -/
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
        have hM0 : cfzMat A B i (i + ((d + 1 : ℕ) : ZMod L)) = 0 := hPure i _ hne1 hne2 hne3
        by_contra hneither
        push Not at hneither
        classical
        simp only [cfzMat, hne1.symm, ↓reduceIte, hneither.1, hneither.2, hC] at hM0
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

/-- info: 'NestedFlagBCCTAndCycles.pureCycle_chordless_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pureCycle_chordless_forcing

/-- **Theorem 4b, Part (2) (Pointwise Row Dominance):**
When `A = cycleRel L` (`L ≥ 3`) and `B ∈ B(A)` has pure-cycle matrix support, every forward cycle
arc in `B` forces the backward cycle arc into `C(B)`: `B(k, k + 1) → C(B)(k, k - 1)`. -/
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
        simp only [cfzMat, hne1.symm, ↓reduceIte, hnA, hnB, hC] at hM0
        norm_num at hM0
  have hLm2 : B.rel k (k + ((L - 2 : ℕ) : ZMod L)) := hStep (L - 2) (by omega) le_rfl
  have hLast : (k + ((L - 2 : ℕ) : ZMod L)) + 1 = k - 1 := by
    rw [add_assoc, show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by simp, ← Nat.cast_add,
      show L - 2 + 1 = L - 1 by omega]
    simpa only [Nat.cast_one] using zmod_add_L_sub_one hL k
  rw [← hLast]
  exact Or.inr ⟨k + ((L - 2 : ℕ) : ZMod L), hLm2, Or.inr rfl⟩

/-- info: 'NestedFlagBCCTAndCycles.pureCycle_row_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pureCycle_row_dominance

private lemma pureCycle_cfzRow_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A B : ReflRel (ZMod L)} (hA : Compatible A A) (hCA : RelSub (cycleRel L) A)
    (hB : Compatible A B) (hPure : IsPureCycleSupport A B) (w : ZMod L → ℝ) (k : ZMod L) :
    cfzRow A B w k =
      (open Classical in if B.rel k (k + 1) then (1 : ℝ) else 0) * w (k + 1) -
      (open Classical in if (symComp A B).rel k (k - 1) then (1 : ℝ) else 0) * w (k - 1) := by
  classical
  have ⟨h1ne, hm1ne, h1nem1⟩ := zmod_step_ne hL k
  have hM_fwd : cfzMat A B k (k + 1) = if B.rel k (k + 1) then (1 : ℝ) else 0 := by
    have hA1 : A.rel k (k + 1) := hCA k (k + 1) (Or.inr rfl)
    have hC1 : (symComp A B).rel k (k + 1) := Or.inl ⟨k + 1, hA1, B.refl (k + 1)⟩
    simp only [cfzMat, h1ne.symm, ↓reduceIte, hA1, hC1]
    split_ifs <;> ring
  have hM_bwd : cfzMat A B k (k - 1) = -(if (symComp A B).rel k (k - 1) then (1 : ℝ) else 0) := by
    have hArev : A.rel (k - 1) k := hCA (k - 1) k (Or.inr (by ring))
    have hnA : ¬ A.rel k (k - 1) := fun h => hm1ne (hA k (k - 1) h hArev).symm
    have hnB : ¬ B.rel k (k - 1) := fun h => hm1ne (hB (k - 1) k hArev h)
    simp only [cfzMat, hm1ne.symm, ↓reduceIte, hnA, hnB]
    split_ifs <;> ring
  have hRest : ∀ j : ZMod L, j ∉ ({k + 1, k - 1} : Finset (ZMod L)) →
      cfzMat A B k j * w j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases hjk : j = k
    · subst hjk; simp [cfzMat]
    · rw [hPure k j hjk hj.1 hj.2, zero_mul]
  rw [cfzRow, ← Finset.sum_subset (Finset.subset_univ ({k + 1, k - 1} : Finset (ZMod L)))
    (fun j _ hj => hRest j hj), Finset.sum_pair h1nem1, hM_fwd, hM_bwd]
  ring

/-- **Theorem 4b (All-`L`, All-`m` Pure-Cycle Oriented `Nested-m CFZ` Closure):**
For EVERY `L ≥ 3`, EVERY `m : ℕ`, EVERY oriented `A ⊇ C_L` on `ZMod L`, EVERY nested compatible
chain `B : Fin m → ReflRel (ZMod L)` with pure-cycle matrix support
`∀ r, IsPureCycleSupport A (B r)`, EVERY `lam ∈ Δₘ`, and EVERY `w ≥ 0`:
there exists `k : ZMod L` with `∑ r, lam r * cfzRow A (B r) w k ≤ 0` (certified explicitly by
`p_k = 1 / b_k` whenever `a_k > 0` for all `k`). -/
theorem pureCycle_oriented_nestedM_CFZ {L m : ℕ} [NeZero L] (hL : 3 ≤ L)
    {A : ReflRel (ZMod L)} {B : Fin m → ReflRel (ZMod L)}
    (hA : Compatible A A) (hCA : RelSub (cycleRel L) A)
    (hChain : IsNestedCompatChain A B)
    (hPure : ∀ r : Fin m, IsPureCycleSupport A (B r))
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r) (hlam_sum : ∑ r : Fin m, lam r = 1)
    {w : ZMod L → ℝ} (hw : ∀ k : ZMod L, 0 ≤ w k) :
    ∃ k : ZMod L, ∑ r : Fin m, lam r * cfzRow A (B r) w k ≤ 0 := by
  classical
  let a : ZMod L → ℝ := fun k => ∑ r : Fin m, lam r * (if (B r).rel k (k + 1) then (1 : ℝ) else 0)
  let b : ZMod L → ℝ := fun k =>
    ∑ r : Fin m, lam r * (if (symComp A (B r)).rel k (k - 1) then (1 : ℝ) else 0)
  have hRow_eq : ∀ k : ZMod L,
      ∑ r : Fin m, lam r * cfzRow A (B r) w k = a k * w (k + 1) - b k * w (k - 1) := by
    intro k
    have hEach : ∀ r : Fin m,
        lam r * cfzRow A (B r) w k =
          lam r * (if (B r).rel k (k + 1) then (1 : ℝ) else 0) * w (k + 1) -
          lam r * (if (symComp A (B r)).rel k (k - 1) then (1 : ℝ) else 0) * w (k - 1) := by
      intro r
      rw [pureCycle_cfzRow_eq hL hA hCA (hChain.1 r) (hPure r) w k]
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

/-- info: 'NestedFlagBCCTAndCycles.pureCycle_oriented_nestedM_CFZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pureCycle_oriented_nestedM_CFZ

end PureCycleClosure

end Theorem4OrientedPureCycle

/-! ## Section 5: Theorem 5 — Exact Circulation Cancellation Identity & Unconditional All-`q` /
All-`m` Closures -/

section Theorem5CirculationAndAllQ

section ExactCirculation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 5a (Exact Circulation Cancellation Identity):**
For ANY finite reflexive `A`, ANY `B ∈ B(A)`, ANY circulation `c : V → V → ℝ` supported on `A°`
with flow conservation `∑ v, c u v = ∑ v, c v u` and marginals `p u = ∑ v, c u v`, and ANY
`w : V → ℝ`:
`∑ u, p u * cfzRow A B w u = ∑ u, ∑ v, c u v * (w(B°(v) ∩ A°(u)) - w((C(B) \ A)(u) \ B°(v)))`. -/
theorem exact_circulation_cancellation_identity
    {A B : ReflRel V} (hCompat : Compatible A B)
    (c : V → V → ℝ)
    (hc_supp : ∀ u v : V, c u v ≠ 0 → u ≠ v ∧ A.rel u v)
    (hc_bal : ∀ u : V, ∑ v : V, c u v = ∑ v : V, c v u)
    (w : V → ℝ) :
    let p : V → ℝ := fun u => ∑ v : V, c u v
    let negSet : V → Finset V := fun u =>
      open Classical in Finset.univ.filter fun k => (symComp A B).rel u k ∧ ¬ A.rel u k
    ∑ u : V, p u * cfzRow A B w u =
      ∑ u : V, ∑ v : V, c u v *
        ((∑ j ∈ strictOut B v ∩ strictOut A u, w j) -
         ∑ k ∈ negSet u \ strictOut B v, w k) := by
  classical
  let p : V → ℝ := fun u => ∑ v : V, c u v
  let negSet : V → Finset V := fun u =>
    Finset.univ.filter fun k => (symComp A B).rel u k ∧ ¬ A.rel u k
  have hExpand :
      ∑ u : V, p u * cfzRow A B w u =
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
        ∑ u : V, p u * cfzRow A B w u =
          (∑ u : V, p u * (∑ j ∈ strictOut B u, w j)) -
            ∑ u : V, p u * (∑ k ∈ negSet u, w k) := by
      simp_rw [cfzRow_eq_strictOut_sub_symCompDiff, mul_sub, Finset.sum_sub_distrib]
      congr 1
    calc
      ∑ u : V, p u * cfzRow A B w u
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

/-- info: 'NestedFlagBCCTAndCycles.exact_circulation_cancellation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exact_circulation_cancellation_identity

end ExactCirculation

section UndirectedGirthHelpers

variable {V : Type*}

/-- Underlying simple undirected adjacency of a reflexive relation `A`. -/
def undirAdj (A : ReflRel V) (u v : V) : Prop :=
  u ≠ v ∧ (A.rel u v ∨ A.rel v u)

/-- A reflexive relation `A` has undirected girth at least `g` if its underlying simple undirected
graph contains no simple cycle of length `L` with `3 ≤ L < g`. -/
def HasUndirectedGirthAtLeast (A : ReflRel V) (g : ℕ) : Prop :=
  ∀ (L : ℕ) (_ : NeZero L), 3 ≤ L → L < g →
    ¬ ∃ c : Fin L → V, Function.Injective c ∧ ∀ t : Fin L, undirAdj A (c t) (c (t + 1))

private lemma relPow_iff_exists_walk (A : ReflRel V) : ∀ (k : ℕ) (u v : V),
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

private lemma relPow_min_exists_injective_walk {A : ReflRel V} {u v : V} {k : ℕ}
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

private lemma undirectedGirth_ge_q_add_two_directedGirth {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hA : Compatible A A) (hUG : HasUndirectedGirthAtLeast A (q + 2)) :
    Compatible A (relPow A (q - 1)) := by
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

end UndirectedGirthHelpers

section AllQAndAllMClosures

variable {V : Type*} [Fintype V]

/-- **Theorem 5b (Shortcut-Free Circulation Simultaneous All-`m` Closure):**
If `c ≥ 0` is a nonzero circulation on `A°` and `B_max ∈ B(A)` satisfies
`A°(u) ∩ B_max°(v) = ∅` on every arc `(u, v) ∈ supp(c)`, then the single weight-independent
marginal `p u = ∑ v, c u v` certifies `∑ u, p u * cfzRow A B w u ≤ 0` simultaneously for EVERY
`B ⊆ B_max` and EVERY `w ≥ 0`, closing `Nested-m CFZ` below `B_max` for all `m`. -/
theorem shortcutFree_circulation_nestedM_CFZ {A B_max : ReflRel V}
    (hCompat : Compatible A B_max)
    (c : V → V → ℝ)
    (hc_nn : ∀ u v : V, 0 ≤ c u v)
    (hc_supp : ∀ u v : V, c u v ≠ 0 → u ≠ v ∧ A.rel u v)
    (hc_bal : ∀ u : V, ∑ v : V, c u v = ∑ v : V, c v u)
    (hc_pos : ∃ u v : V, 0 < c u v)
    (hSF : ∀ u v : V, c u v ≠ 0 → Disjoint (strictOut A u) (strictOut B_max v))
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    let p : V → ℝ := fun u => ∑ v : V, c u v
    (∀ u : V, 0 ≤ p u) ∧ (0 < ∑ u : V, p u) ∧
    (∀ B : ReflRel V, RelSub B B_max → ∑ u : V, p u * cfzRow A B w u ≤ 0) ∧
    (∀ (m : ℕ) (B : Fin m → ReflRel V) (lam : Fin m → ℝ),
      (∀ r : Fin m, RelSub (B r) B_max) → (∀ r : Fin m, 0 ≤ lam r) →
      ∃ i : V, ∑ r : Fin m, lam r * cfzRow A (B r) w i ≤ 0) := by
  classical
  let p : V → ℝ := fun u => ∑ v : V, c u v
  have hp_nn : ∀ u : V, 0 ≤ p u := fun u => Finset.sum_nonneg fun v _ => hc_nn u v
  have hp_pos : 0 < ∑ u : V, p u := by
    rcases hc_pos with ⟨u₀, v₀, hpos⟩
    refine Finset.sum_pos' (fun u _ => hp_nn u) ⟨u₀, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun v _ => hc_nn u₀ v) ⟨v₀, Finset.mem_univ _, hpos⟩
  have hEach : ∀ B : ReflRel V, RelSub B B_max → ∑ u : V, p u * cfzRow A B w u ≤ 0 := by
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
  have hSum_le : ∑ u : V, p u * (∑ r : Fin m, lam r * cfzRow A (B r) w u) ≤ 0 := by
    have hswap :
        ∑ u : V, p u * (∑ r : Fin m, lam r * cfzRow A (B r) w u) =
          ∑ r : Fin m, lam r * ∑ u : V, p u * cfzRow A (B r) w u := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap]
    exact Finset.sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hlam r) (hEach (B r) (hB r))
  by_contra hAllPos
  push Not at hAllPos
  have hSumPos : 0 < ∑ u : V, p u * (∑ r : Fin m, lam r * cfzRow A (B r) w u) := by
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

/-- info: 'NestedFlagBCCTAndCycles.shortcutFree_circulation_nestedM_CFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shortcutFree_circulation_nestedM_CFZ

private lemma shell_one_eq_strictOut (A : ReflRel V) (i : V) :
    shell A 1 i = strictOut A i := by
  classical
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add,
    relPow_one, relPow_zero, ReflRel.id]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

private lemma cfzRow_relPow_eq_shell_sub (A : ReflRel V) (w : V → ℝ) (k : ℕ) (i : V) :
    cfzRow A (relPow A (k + 1)) w i =
      (∑ j ∈ shell A 1 i, w j) - ∑ j ∈ shell A (k + 2) i, w j := by
  classical
  rw [cfzRow_eq_strictOut_sub_symCompDiff, symComp_relPow, shell_one_eq_strictOut]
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

/-- Indicator circulation on `V` induced by a closed strict directed walk `cyc : Fin L → V`. -/
private noncomputable def cycleCirc {L : ℕ} [NeZero L] (cyc : Fin L → V) (u v : V) : ℝ :=
  open Classical in
  ∑ t : Fin L, if cyc t = u ∧ cyc (t + 1) = v then (1 : ℝ) else 0

private lemma cycleCirc_props {L : ℕ} [NeZero L] {A : ReflRel V} {cyc : Fin L → V}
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
def IsAcyclic (A : ReflRel V) : Prop :=
  ¬ ∃ (L : ℕ) (_ : NeZero L) (cyc : Fin L → V),
      ∀ t : Fin L, cyc t ≠ cyc (t + 1) ∧ A.rel (cyc t) (cyc (t + 1))

private lemma exists_sink_or_directed_cycle [Nonempty V] (A : ReflRel V) :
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

/-- **Corollary 5c, Part 1 (All-`q` Shortcut-Free / Acyclic Weighted `SNC_q(α)`, `SNC_q`,
`CH(q)`):**
For EVERY `q ≥ 2`, EVERY finite nonempty reflexive `A` of directed girth `> q`
(`Compatible A (relPow A (q - 1))`) that is either acyclic OR admits a directed cycle whose arcs
are shortcut-free up to `A^{q - 1}` (`Disjoint (strictOut A u) (strictOut (relPow A (q - 1)) v)`),
and EVERY nonnegative weight `w ≥ 0`:
1. Full real-weighted `SNC_q(α)` holds for every simplex `α ∈ Δ_{q - 1}`;
2. Real-weighted `SNC_q` and real-weighted `CH(q)` hold simultaneously at a single vertex `i`. -/
theorem shortcutFree_or_acyclic_weighted_SNCq_and_CHq [Nonempty V]
    {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hgirth : Compatible A (relPow A (q - 1)))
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
      ((q : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤ (∑ u : V, w u) - w i)) := by
  classical
  have hSNCalpha :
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
      obtain ⟨i, hi⟩ := (shortcutFree_circulation_nestedM_CFZ hgirth (cycleCirc cyc)
        hnn hsupp hbal hpos hSFc hw).2.2.2 (q - 1) (fun r => relPow A (r.1 + 1)) α hBsub hα
      refine ⟨i, ?_⟩
      have hEq :
          ∑ r : Fin (q - 1), α r * cfzRow A (relPow A (r.1 + 1)) w i =
            (∑ j ∈ shell A 1 i, w j) -
              ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k := by
        simp_rw [cfzRow_relPow_eq_shell_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hα_sum, one_mul]
      linarith
  refine ⟨hSNCalpha, ?_⟩
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := hqm1_pos.ne'
  let α : Fin (q - 1) → ℝ := fun _ => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
  have hα_nn : ∀ r : Fin (q - 1), 0 ≤ α r := fun _ => by positivity
  have hα_sum : ∑ r : Fin (q - 1), α r = 1 := by simp [α, Fintype.card_fin, hqm1_ne]
  obtain ⟨i, hi⟩ := hSNCalpha α hα_nn hα_sum
  have hSNC :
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
  have hsub : strictOut (relPow A q) i ⊆ Finset.univ.erase i := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨(mem_strictOut.mp hu).1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hSNC, ?_⟩
  rw [hq_cast]
  linarith

/-- info: 'NestedFlagBCCTAndCycles.shortcutFree_or_acyclic_weighted_SNCq_and_CHq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shortcutFree_or_acyclic_weighted_SNCq_and_CHq

private lemma undirectedGirth_ge_q_add_two_shortcutFree {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hA : Compatible A A) (hUG : HasUndirectedGirthAtLeast A (q + 2))
    {u v : V} (huv : u ≠ v) (hAuv : A.rel u v) :
    Disjoint (strictOut A u) (strictOut (relPow A (q - 1)) v) := by
  classical
  have hDG := undirectedGirth_ge_q_add_two_directedGirth hq hA hUG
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

/-- **Corollary 5c, Part 2 (All-`q` Undirected-Girth-`≥ (q + 2)` Weighted `SNC_q(α)`, `SNC_q`,
`CH(q)`):**
For EVERY `q ≥ 2`, EVERY finite nonempty vertex set `V`, EVERY arbitrary orientation `A`
(`Compatible A A`) of ANY undirected graph of girth `≥ q + 2`
(`HasUndirectedGirthAtLeast A (q + 2)`), and EVERY nonnegative weight vector `w ≥ 0`:
1. Directed girth is `> q` (`Compatible A (relPow A (q - 1))`);
2. Full real-weighted `SNC_q(α)` holds for every simplex `α ∈ Δ_{q - 1}`;
3. Real-weighted `SNC_q` and real-weighted `CH(q)` hold simultaneously at a single vertex `i`. -/
theorem undirectedGirth_ge_q_add_two_weighted_SNCq_and_CHq [Nonempty V]
    {A : ReflRel V} {q : ℕ} (hq : 2 ≤ q)
    (hA : Compatible A A)
    (hUG : HasUndirectedGirthAtLeast A (q + 2))
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    Compatible A (relPow A (q - 1)) ∧
    (∀ α : Fin (q - 1) → ℝ, (∀ r, 0 ≤ α r) → (∑ r, α r = 1) →
      ∃ i : V, (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
    (∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ shell A 1 i, w j) ≤ (∑ u : V, w u) - w i)) := by
  have hDG := undirectedGirth_ge_q_add_two_directedGirth hq hA hUG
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
  exact ⟨hDG, shortcutFree_or_acyclic_weighted_SNCq_and_CHq hq hDG hHyp hw⟩

/-- info: 'NestedFlagBCCTAndCycles.undirectedGirth_ge_q_add_two_weighted_SNCq_and_CHq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms undirectedGirth_ge_q_add_two_weighted_SNCq_and_CHq

/-- `A` is transitive-triangle-free if `A° ∩ (A°)² = ∅`: no strict arc `u → v` and `v → y` has
a strict shortcut `u → y`. -/
def IsTransitiveTriangleFree (A : ReflRel V) : Prop :=
  ∀ u v y : V, u ≠ v → A.rel u v → v ≠ y → A.rel v y → u ≠ y → ¬ A.rel u y

/-- `A` is bipartite if its strict arcs respect a 2-coloring `color : V → Bool`. -/
def IsBipartite (A : ReflRel V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, u ≠ v → A.rel u v → color u ≠ color v

/-- **Corollary 5d (All-`m` Transitive-Triangle-Free Subrelation `Nested-m CFZ` Closure):**
For EVERY finite nonempty oriented transitive-triangle-free digraph `A`, EVERY `m : ℕ`, EVERY
tuple `B : Fin m → ReflRel V` of subrelations `B r ⊆ A` (in particular every nested chain
`Δ ⊆ B₁ ⊆ ⋯ ⊆ Bₘ ⊆ A`), EVERY `lam ≥ 0`, and EVERY `w ≥ 0`:
there exists `i : V` with `∑ r, lam r * cfzRow A (B r) w i ≤ 0`. -/
theorem transitiveTriangleFree_nestedM_CFZ_subA [Nonempty V]
    {A : ReflRel V} (hA : Compatible A A) (hTTF : IsTransitiveTriangleFree A)
    {m : ℕ} (B : Fin m → ReflRel V) (hB : ∀ r : Fin m, RelSub (B r) A)
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V, ∑ r : Fin m, lam r * cfzRow A (B r) w i ≤ 0 := by
  rcases exists_sink_or_directed_cycle A with ⟨s, hs⟩ | ⟨L, hL_nz, cyc, hcyc⟩
  · refine ⟨s, Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hlam r) ?_⟩
    rw [cfzRow_eq_strictOut_sub_symCompDiff]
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
    exact (shortcutFree_circulation_nestedM_CFZ hA (cycleCirc cyc)
      hnn hsupp hbal hpos hSF hw).2.2.2 m B lam hB hlam

/-- info: 'NestedFlagBCCTAndCycles.transitiveTriangleFree_nestedM_CFZ_subA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms transitiveTriangleFree_nestedM_CFZ_subA

/-- **Bipartite Specialization of Corollary 5d:**
Every finite nonempty oriented bipartite digraph satisfies `Nested-m CFZ` for ALL `m` and ALL
subrelation tuples `B₁, ..., Bₘ ⊆ A` and ALL `w ≥ 0`. -/
theorem bipartite_nestedM_CFZ_subA [Nonempty V]
    {A : ReflRel V} (hA : Compatible A A) (hBip : IsBipartite A)
    {m : ℕ} (B : Fin m → ReflRel V) (hB : ∀ r : Fin m, RelSub (B r) A)
    {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V, ∑ r : Fin m, lam r * cfzRow A (B r) w i ≤ 0 := by
  have hTTF : IsTransitiveTriangleFree A := by
    rcases hBip with ⟨color, hcol⟩
    intro u v y huv hAuv hvy hAvy huy hAuy
    have h1 := hcol u v huv hAuv
    have h2 := hcol v y hvy hAvy
    have h3 := hcol u y huy hAuy
    cases hu : color u <;> cases hv : color v <;> cases hy : color y <;> simp_all
  exact transitiveTriangleFree_nestedM_CFZ_subA hA hTTF B hB hlam hw

/-- info: 'NestedFlagBCCTAndCycles.bipartite_nestedM_CFZ_subA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bipartite_nestedM_CFZ_subA

end AllQAndAllMClosures

end Theorem5CirculationAndAllQ

end NestedFlagBCCTAndCycles
