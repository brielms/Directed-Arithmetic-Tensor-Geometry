/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Asymmetric Two-Relation Real-Weighted BCCT, All-`(p, q, k)` Closure, and `q = 3` Sign Inversion

Self-contained pure-Mathlib formalization of the Mission 3 breakthroughs:

1. **Theorem M3-Blue-1 (Unconditional Asymmetric Two-Relation Real-Weighted BCCT):**
   For reflexive relations `A₁, A₂` with `A₁ ∩ A₂ᵀ = Δ`, reflexive step relations `S₁ ⊆ A₁`,
   `S₂ ⊆ A₂` satisfying the sharp one-sided inclusion `S₁ ⊆ A₂ ∨ S₂ ⊆ A₁`, and any
   nonnegative real weights `w : V → ℝ` (`∀ v, 0 ≤ w v`):
   - Left-Galois residuals `R₁ = S₁ \ H₁`, `R₂ = S₂ \ H₂` are reflexive and rooted
     (`leftResidual_rooted`).
   - Maximal base case (`pairEnergy_residual_le_of_maximal`).
   - Pure Archimedean floor/ceil real-weighted Hall transport with zero compactness
     (`real_weighted_hall_sum_le`).
   - Decoupled asymmetric induction proving `Φ_w(R₁, R₂) ≤ Φ_w(H₁, H₂)` for every locally
     saturated `(H₁, H₂) ∈ Ext(A₁, A₂)` (`pairEnergy_residual_le_of_locallySaturated`).
   - Existence of a lexicographic minimizer that is both a global `Φ_w`-minimizer and locally
     saturated at all vertices including `w v = 0` (`exists_lex_minimizer_isLocallySaturated`).

2. **All-`(p, q, k)` Unconditional Endomorphism & Weighted BCCT Corollary:**
   For reflexive `A` with `A^p ∩ (A^q)ᵀ = Δ` and `k ≤ min p q`:
   - `(R₁ A^k, R₂ A^k) ∈ Ext(A^p, A^q)` unconditionally (`relPow_residual_expand_isExtPair`).
   - At any lexicographic minimizer `(H₁, H₂)`,
     `∑ v, w v * (b_k(v R₁) + b_k(v R₂)) ≤ ∑ v, w v * (b_k((v R₁) A^k) + b_k((v R₂) A^k))`
     (`all_pqk_weighted_bcct_of_lex_minimizer`, `exists_all_pqk_weighted_bcct`).

3. **Exact Sharp `n = 3` Counterexample Separating Two-Relation BCCT from Weighted CFZ `k = 1`:**
   Explicit `Fin 3` oriented-DAG maximal (and locally saturated) pair violating `Φ_w(R₁, R₂) ≤
   Φ_w(H₁, H₂)` (`45 < 55`) when neither `S₁ ⊆ A₂` nor `S₂ ⊆ A₁` holds
   (`sharp_n3_counterexample`).

4. **Unconditional `q = 3` Residual Compatibility & Exact Telescoping Sign-Inversion Identity:**
   For reflexive `A` and any `HHA`-free extension `H ⊇ A` with `R = A \ H`:
   - `RA` is unconditionally `HHA`-free (`residualExpand_isExtHHA`) and
     `(RA) ∩ (RA²)ᵀ = Δ` (`residualExpand_compatible_sq`).
   - Universal telescoping identity
     `Φ₃_w(R) - Φ₃_w(H) = (Φ₃_w(RA) - Φ₃_w(H)) + ∑ v, w v * f₃(v R; w)`
     (`phi3_residual_sub_eq_telescoping`).
   - Strict Sign-Inversion Corollary (`phi3_sign_inversion_of_global_minimizer`,
     `phi3_sign_inversion_of_no_universal_source`): whenever `w > 0` and `f₃(X; w) > 0` on all
     proper nonempty `X`, every global `Φ₃_w`-minimizer `H ∈ Ext_{HHA}(A)` satisfies strictly
     `Φ₃_w(H) < Φ₃_w(R)`.
-/

open scoped BigOperators

namespace AsymTwoRelBCCT

/-! ## Section 1: Reflexive Relations, Powers, Boundaries, and Left-Galois Residuals -/

/-- A reflexive binary relation on a vertex type `V`. -/
@[ext]
structure ReflRel (V : Type*) where
  /-- Underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity of the relation. -/
  refl : ∀ v : V, rel v v

section RelationAlgebra

variable {V : Type*}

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

/-- Diagonal (identity) reflexive relation `Δ`. -/
def ReflRel.id : ReflRel V where
  rel u v := u = v
  refl _ := rfl

/-- Relational composition `P · Q`. -/
def relComp (P Q : ReflRel V) : ReflRel V where
  rel u v := ∃ x : V, P.rel u x ∧ Q.rel x v
  refl v := ⟨v, P.refl v, Q.refl v⟩

/-- `n`-th relational power `A^n` of a reflexive relation `A`. -/
def relPow (A : ReflRel V) : ℕ → ReflRel V
  | 0 => ReflRel.id
  | n + 1 => relComp (relPow A n) A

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

private lemma relPow_add (A : ReflRel V) (m n : ℕ) :
    relComp (relPow A m) (relPow A n) = relPow A (m + n) := by
  induction n with
  | zero => simp [relPow_zero, relComp_id_right]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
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

private lemma relPow_mono_of_le (A : ReflRel V) {m n : ℕ} (hmn : m ≤ n) :
    RelSub (relPow A m) (relPow A n) := by
  induction hmn with
  | refl => exact relSub_refl _
  | step _ ih => exact relSub_trans ih (relPow_mono_succ A _)

/-- Left-Galois residual `R = S \ H`, defined with `v →_R y ↔ y = v ∨ ∀ u, S u v → H u y`.
Whenever `S ⊆ H`, the disjunct `y = v` is redundant and `(leftResidual S H).rel v y` coincides
with `∀ u, S.rel u v → H.rel u y`. -/
def leftResidual (S H : ReflRel V) : ReflRel V where
  rel v y := y = v ∨ ∀ u : V, S.rel u v → H.rel u y
  refl _ := Or.inl rfl

/-- Under `S ⊆ H`, `(leftResidual S H).rel v y` coincides with `∀ u, S.rel u v → H.rel u y`. -/
theorem leftResidual_rel_iff {S H : ReflRel V} (hSH : RelSub S H) (v y : V) :
    (leftResidual S H).rel v y ↔ ∀ u : V, S.rel u v → H.rel u y := by
  constructor
  · rintro (rfl | h) u huv
    · exact hSH u y huv
    · exact h u huv
  · exact Or.inr

/-- info: 'AsymTwoRelBCCT.leftResidual_rel_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms leftResidual_rel_iff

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

end RelationAlgebra

section SetBoundary

variable {V : Type*} [Fintype V]

/-- Out-image `XT = {y : ∃ x ∈ X, T x y}` of a vertex subset `X` under a reflexive relation `T`. -/
noncomputable def setOut (T : ReflRel V) (X : Finset V) : Finset V :=
  open Classical in Finset.univ.filter fun y => ∃ x ∈ X, T.rel x y

/-- Row (closed out-neighborhood) `vF = {y : F v y}` of vertex `v` in `F`. -/
noncomputable def row (F : ReflRel V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun y => F.rel v y

/-- Total vertex weight `w(X) = ∑ y ∈ X, w y`. -/
def weightSum (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ X, w y

/-- Weighted 1-step boundary `b_T(X) = ∑ y ∈ setOut T X \ X, w y`. -/
noncomputable def bRel [DecidableEq V] (T : ReflRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ setOut T X \ X, w y

private lemma mem_setOut {T : ReflRel V} {X : Finset V} {y : V} :
    y ∈ setOut T X ↔ ∃ x ∈ X, T.rel x y := by
  classical
  simp [setOut]

private lemma mem_row {F : ReflRel V} {v y : V} :
    y ∈ row F v ↔ F.rel v y := by
  classical
  simp [row]

private lemma self_mem_row (F : ReflRel V) (v : V) : v ∈ row F v :=
  mem_row.mpr (F.refl v)

private lemma row_mono {F₁ F₂ : ReflRel V} (h : RelSub F₁ F₂) (v : V) :
    row F₁ v ⊆ row F₂ v :=
  fun _ hy => mem_row.mpr (h v _ (mem_row.mp hy))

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

private lemma setOut_comp (P Q : ReflRel V) (X : Finset V) :
    setOut (relComp P Q) X = setOut Q (setOut P X) := by
  ext y
  simp only [mem_setOut, relComp]
  constructor
  · rintro ⟨x, hx, t, hxt, hty⟩
    exact ⟨t, ⟨x, hx, hxt⟩, hty⟩
  · rintro ⟨t, ⟨x, hx, hxt⟩, hty⟩
    exact ⟨x, hx, t, hxt, hty⟩

private lemma row_comp (P Q : ReflRel V) (v : V) :
    row (relComp P Q) v = setOut Q (row P v) := by
  ext y
  simp only [mem_row, mem_setOut, relComp]

private lemma bRel_eq_weightSum_sub [DecidableEq V] (T : ReflRel V) (w : V → ℝ) (X : Finset V) :
    bRel T w X = weightSum w (setOut T X) - weightSum w X := by
  have hpart : weightSum w X + bRel T w X = weightSum w (setOut T X) := by
    simp only [weightSum, bRel]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_setOut T X)]
  linarith

private lemma bRel_nonneg [DecidableEq V] (T : ReflRel V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (X : Finset V) : 0 ≤ bRel T w X :=
  Finset.sum_nonneg fun y _ => hw y

/-- **Submodularity of the Weighted 1-Step Boundary `bRel`:**
For any reflexive relation `T` and nonnegative real vertex weights `w : V → ℝ`,
`bRel T w (X ∩ Y) + bRel T w (X ∪ Y) ≤ bRel T w X + bRel T w Y`. -/
theorem bRel_submodular [DecidableEq V] (T : ReflRel V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (X Y : Finset V) :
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

/-- info: 'AsymTwoRelBCCT.bRel_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bRel_submodular

/-- **Theorem M3-Blue-1 (Part (a): Rootedness of Left-Galois Residuals):**
For every compatible extension `(H₁, H₂) ∈ Ext(A₁, A₂)` and reflexive `S₁, S₂`, the Left-Galois
residuals `R₁ = S₁ \ H₁` and `R₂ = S₂ \ H₂` satisfy `v ∈ v R₁ ∧ v ∉ (v R₁ \ {v}) A₂` and
`v ∈ v R₂ ∧ v ∉ (v R₂ \ {v}) A₁` at every vertex `v : V`. -/
theorem leftResidual_rooted [DecidableEq V] {A₁ A₂ S₁ S₂ H₁ H₂ : ReflRel V}
    (hExt : IsExtPair A₁ A₂ H₁ H₂) (v : V) :
    (v ∈ row (leftResidual S₁ H₁) v ∧
      v ∉ setOut A₂ (row (leftResidual S₁ H₁) v \ {v})) ∧
    (v ∈ row (leftResidual S₂ H₂) v ∧
      v ∉ setOut A₁ (row (leftResidual S₂ H₂) v \ {v})) := by
  refine ⟨⟨self_mem_row _ v, ?_⟩, ⟨self_mem_row _ v, ?_⟩⟩
  · intro hv
    rcases mem_setOut.mp hv with ⟨x, hx, hxv⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxv_ne⟩
    have hH1 : H₁.rel v x := leftResidual_sub S₁ H₁ v x (mem_row.mp hxR)
    have hH2 : H₂.rel x v := hExt.2.1 x v hxv
    exact hxv_ne (Finset.mem_singleton.mpr (hExt.2.2 v x hH1 hH2).symm)
  · intro hv
    rcases mem_setOut.mp hv with ⟨x, hx, hxv⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxv_ne⟩
    have hH2 : H₂.rel v x := leftResidual_sub S₂ H₂ v x (mem_row.mp hxR)
    have hH1 : H₁.rel x v := hExt.1 x v hxv
    exact hxv_ne (Finset.mem_singleton.mpr (hExt.2.2 x v hH1 hH2))

/-- info: 'AsymTwoRelBCCT.leftResidual_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leftResidual_rooted

/-- Cross-step pair energy `Φ_w(F₁, F₂) = ∑ v, w v * (b_{S₂}(v F₁) + b_{S₁}(v F₂))`. -/
noncomputable def pairEnergy [DecidableEq V] (S₁ S₂ : ReflRel V) (w : V → ℝ)
    (F₁ F₂ : ReflRel V) : ℝ :=
  ∑ v : V, w v * (bRel S₂ w (row F₁ v) + bRel S₁ w (row F₂ v))

/-- Unweighted tie-breaker pair energy `Ψ_w(F₁, F₂) = ∑ v, (b_{S₂}(v F₁) + b_{S₁}(v F₂))`. -/
noncomputable def pairEnergyUnweighted [DecidableEq V] (S₁ S₂ : ReflRel V) (w : V → ℝ)
    (F₁ F₂ : ReflRel V) : ℝ :=
  ∑ v : V, (bRel S₂ w (row F₁ v) + bRel S₁ w (row F₂ v))

/-- Local saturation of `(H₁, H₂) ∈ Ext(A₁, A₂)` with respect to `(S₁, S₂, w)`. -/
def IsLocallySaturated [DecidableEq V] (A₁ A₂ S₁ S₂ : ReflRel V) (w : V → ℝ)
    (H₁ H₂ : ReflRel V) : Prop :=
  IsExtPair A₁ A₂ H₁ H₂ ∧
  (∀ v : V, ∀ X : Finset V, row H₁ v ⊆ X → (∀ y ∈ X, y ≠ v → ¬ H₂.rel y v) →
    bRel S₂ w (row H₁ v) ≤ bRel S₂ w X) ∧
  (∀ v : V, ∀ Y : Finset V, row H₂ v ⊆ Y → (∀ y ∈ Y, y ≠ v → ¬ H₁.rel y v) →
    bRel S₁ w (row H₂ v) ≤ bRel S₁ w Y)

/-- Every maximal compatible extension pair `(H₁, H₂) ∈ Ext(A₁, A₂)` is automatically locally
saturated. -/
theorem isLocallySaturated_of_isMaximalPair [DecidableEq V] {A₁ A₂ S₁ S₂ H₁ H₂ : ReflRel V}
    (w : V → ℝ) (hExt : IsExtPair A₁ A₂ H₁ H₂) (hMax : IsMaximalPair H₁ H₂) :
    IsLocallySaturated A₁ A₂ S₁ S₂ w H₁ H₂ := by
  refine ⟨hExt, ?_, ?_⟩
  · intro v X hsub hcompat
    have hEq : X = row H₁ v := by
      apply Finset.Subset.antisymm _ hsub
      intro y hy
      by_cases hyv : y = v
      · subst hyv; exact self_mem_row H₁ y
      · have hnotH2 : ¬ H₂.rel y v := hcompat y hy hyv
        exact mem_row.mpr ((hMax v y (Ne.symm hyv)).resolve_right hnotH2)
    rw [hEq]
  · intro v Y hsub hcompat
    have hEq : Y = row H₂ v := by
      apply Finset.Subset.antisymm _ hsub
      intro y hy
      by_cases hyv : y = v
      · subst hyv; exact self_mem_row H₂ y
      · have hnotH1 : ¬ H₁.rel y v := hcompat y hy hyv
        exact mem_row.mpr ((hMax y v hyv).resolve_left hnotH1)
    rw [hEq]

/-- info: 'AsymTwoRelBCCT.isLocallySaturated_of_isMaximalPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLocallySaturated_of_isMaximalPair

end SetBoundary

/-! ## Section 2: Maximal Base Case (Theorem M3-Blue-1, Part (b)) -/

section MaximalBaseCase

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed boundary pair set `B(T, F) = {(v, y) : y ∈ (v F) T \ v F}`. -/
private noncomputable def bdryPairs (T F : ReflRel V) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun p : V × V => p.2 ∈ setOut T (row F p.1) \ row F p.1

private lemma mem_bdryPairs {T F : ReflRel V} {p : V × V} :
    p ∈ bdryPairs T F ↔ p.2 ∈ setOut T (row F p.1) \ row F p.1 := by
  classical
  simp [bdryPairs]

private lemma sum_bdryPairs (T F : ReflRel V) (w : V → ℝ) :
    ∑ p ∈ bdryPairs T F, w p.1 * w p.2 = ∑ v : V, w v * bRel T w (row F v) := by
  classical
  have hL :
      ∑ p ∈ bdryPairs T F, w p.1 * w p.2 =
        ∑ p : V × V, if p.2 ∈ setOut T (row F p.1) \ row F p.1 then w p.1 * w p.2 else 0 := by
    rw [bdryPairs, Finset.sum_filter]
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, bRel, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp

private lemma pairEnergy_eq_disjSum (S₁ S₂ : ReflRel V) (w : V → ℝ) (F₁ F₂ : ReflRel V) :
    pairEnergy S₁ S₂ w F₁ F₂ =
      ∑ q ∈ (bdryPairs S₂ F₁).disjSum (bdryPairs S₁ F₂),
        Sum.elim (fun p : V × V => w p.1 * w p.2) (fun p : V × V => w p.1 * w p.2) q := by
  rw [Finset.sum_disjSum]
  dsimp only [Sum.elim]
  rw [sum_bdryPairs, sum_bdryPairs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- **Theorem M3-Blue-1 (Part (b): Maximal Base Case):**
Under the sharp one-sided inclusion condition `S₁ ⊆ A₂ ∨ S₂ ⊆ A₁`, every maximal compatible
extension `(H₁, H₂) ∈ Ext(A₁, A₂)` satisfies `Φ_w(R₁, R₂) ≤ Φ_w(H₁, H₂)`. -/
theorem pairEnergy_residual_le_of_maximal {A₁ A₂ S₁ S₂ H₁ H₂ : ReflRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v)
    (hS₁ : RelSub S₁ A₁) (hS₂ : RelSub S₂ A₂)
    (hOneSided : RelSub S₁ A₂ ∨ RelSub S₂ A₁)
    (hExt : IsExtPair A₁ A₂ H₁ H₂)
    (hMax : IsMaximalPair H₁ H₂) :
    pairEnergy S₁ S₂ w (leftResidual S₁ H₁) (leftResidual S₂ H₂) ≤
      pairEnergy S₁ S₂ w H₁ H₂ := by
  classical
  let R₁ := leftResidual S₁ H₁
  let R₂ := leftResidual S₂ H₂
  have hS₁H₁ : RelSub S₁ H₁ := relSub_trans hS₁ hExt.1
  have hS₂H₂ : RelSub S₂ H₂ := relSub_trans hS₂ hExt.2.1
  let BR : Finset ((V × V) ⊕ (V × V)) := (bdryPairs S₂ R₁).disjSum (bdryPairs S₁ R₂)
  let BH : Finset ((V × V) ⊕ (V × V)) := (bdryPairs S₂ H₁).disjSum (bdryPairs S₁ H₂)
  let wt : (V × V) ⊕ (V × V) → ℝ :=
    Sum.elim (fun p : V × V => w p.1 * w p.2) (fun p : V × V => w p.1 * w p.2)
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
    · have hvy : (v, y) ∈ bdryPairs S₂ R₁ := Finset.inl_mem_disjSum.mp hq
      rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp hvy) with ⟨hy_out, hy_not⟩
      have hne : v ≠ y := fun hEq => hy_not (hEq ▸ self_mem_row R₁ v)
      by_cases hH2 : H₂.rel y v
      · simp only [f, hH2, ↓reduceIte, BH, Finset.inl_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        refine ⟨setOut_mono S₂ (row_mono (leftResidual_sub S₁ H₁) v) hy_out, ?_⟩
        intro hyH1
        exact hne (hExt.2.2 v y (mem_row.mp hyH1) hH2)
      · simp only [f, hH2, ↓reduceIte, BH, Finset.inr_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        have hnotAll : ¬ ∀ u : V, S₁.rel u v → H₁.rel u y :=
          fun hall => hy_not (mem_row.mpr ((leftResidual_rel_iff hS₁H₁ v y).mpr hall))
        push Not at hnotAll
        rcases hnotAll with ⟨u, hS1uv, hnotH1uy⟩
        have huy : u ≠ y := fun hEq => hnotH1uy (hEq ▸ H₁.refl u)
        have hH2yu : H₂.rel y u := (hMax u y huy).resolve_left hnotH1uy
        exact ⟨mem_setOut.mpr ⟨u, mem_row.mpr hH2yu, hS1uv⟩, fun hvH2 => hH2 (mem_row.mp hvH2)⟩
    · have hvy : (v, y) ∈ bdryPairs S₁ R₂ := Finset.inr_mem_disjSum.mp hq
      rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp hvy) with ⟨hy_out, hy_not⟩
      have hne : v ≠ y := fun hEq => hy_not (hEq ▸ self_mem_row R₂ v)
      by_cases hH1 : H₁.rel y v
      · simp only [f, hH1, ↓reduceIte, BH, Finset.inr_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        refine ⟨setOut_mono S₁ (row_mono (leftResidual_sub S₂ H₂) v) hy_out, ?_⟩
        intro hyH2
        exact hne (hExt.2.2 y v hH1 (mem_row.mp hyH2)).symm
      · simp only [f, hH1, ↓reduceIte, BH, Finset.inl_mem_disjSum, mem_bdryPairs, Finset.mem_sdiff]
        have hnotAll : ¬ ∀ u : V, S₂.rel u v → H₂.rel u y :=
          fun hall => hy_not (mem_row.mpr ((leftResidual_rel_iff hS₂H₂ v y).mpr hall))
        push Not at hnotAll
        rcases hnotAll with ⟨u, hS2uv, hnotH2uy⟩
        have huy : u ≠ y := fun hEq => hnotH2uy (hEq ▸ H₂.refl u)
        have hH1yu : H₁.rel y u := (hMax y u huy.symm).resolve_right hnotH2uy
        exact ⟨mem_setOut.mpr ⟨u, mem_row.mpr hH1yu, hS2uv⟩, fun hvH1 => hH1 (mem_row.mp hvH1)⟩
  -- Key collision exclusion using `S₁ ⊆ A₂ ∨ S₂ ⊆ A₁`.
  have hno_cross : ∀ v y : V, (v, y) ∈ bdryPairs S₂ R₁ → (y, v) ∈ bdryPairs S₁ R₂ → False := by
    intro v y h1 h2
    rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp h1) with ⟨hy_out, hy_not⟩
    rcases Finset.mem_sdiff.mp (mem_bdryPairs.mp h2) with ⟨hv_out, hv_not⟩
    rcases mem_setOut.mp hy_out with ⟨x, hxR1, hS2xy⟩
    rcases mem_setOut.mp hv_out with ⟨z, hzR2, hS1zv⟩
    have hH1zx : H₁.rel z x :=
      (leftResidual_rel_iff hS₁H₁ v x).mp (mem_row.mp hxR1) z hS1zv
    have hH2xz : H₂.rel x z :=
      (leftResidual_rel_iff hS₂H₂ y z).mp (mem_row.mp hzR2) x hS2xy
    have hzx : z = x := hExt.2.2 z x hH1zx hH2xz
    subst hzx
    rcases hOneSided with hS1A2 | hS2A1
    · have hH1vz : H₁.rel v z := leftResidual_sub S₁ H₁ v z (mem_row.mp hxR1)
      have hH2zv : H₂.rel z v := hExt.2.1 z v (hS1A2 z v hS1zv)
      have hvz : v = z := hExt.2.2 v z hH1vz hH2zv
      exact hv_not (hvz ▸ hzR2)
    · have hH2yz : H₂.rel y z := leftResidual_sub S₂ H₂ y z (mem_row.mp hzR2)
      have hH1zy : H₁.rel z y := hExt.1 z y (hS2A1 z y hS2xy)
      have hzy : z = y := hExt.2.2 z y hH1zy hH2yz
      exact hy_not (hzy ▸ hxR1)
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
    · have h1 : (v₁, y₁) ∈ bdryPairs S₂ R₁ := Finset.inl_mem_disjSum.mp hq₁
      have h2 : (v₂, y₂) ∈ bdryPairs S₁ R₂ := Finset.inr_mem_disjSum.mp hq₂
      by_cases ha : H₂.rel y₁ v₁ <;> by_cases hb : H₁.rel y₂ v₂ <;>
        simp only [f, ha, hb, ↓reduceIte] at hEq
      · cases hEq
      · rcases Prod.mk.inj (Sum.inl.inj hEq) with ⟨rfl, rfl⟩
        exact (hno_cross v₁ y₁ h1 h2).elim
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
        exact (hno_cross v₁ y₁ h1 h2).elim
      · cases hEq
    · have h1 : (v₁, y₁) ∈ bdryPairs S₁ R₂ := Finset.inr_mem_disjSum.mp hq₁
      have h2 : (v₂, y₂) ∈ bdryPairs S₂ R₁ := Finset.inl_mem_disjSum.mp hq₂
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
  rw [pairEnergy_eq_disjSum, pairEnergy_eq_disjSum]
  calc
    ∑ q ∈ BR, wt q
      = ∑ q ∈ BR, wt (f q) := Finset.sum_congr rfl fun q _ => (hf_wt q).symm
    _ = ∑ q ∈ BR.image f, wt q := (Finset.sum_image hf_inj).symm
    _ ≤ ∑ q ∈ BH, wt q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hf_mem p hp
        · rintro (⟨a, b⟩ | ⟨a, b⟩) _ _ <;> exact mul_nonneg (hw a) (hw b)

/-- info: 'AsymTwoRelBCCT.pairEnergy_residual_le_of_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairEnergy_residual_le_of_maximal

end MaximalBaseCase

/-! ## Section 3: Pure Archimedean Real-Weighted Hall Transport (Zero Compactness) -/

section ArchimedeanHallTransport

variable {V : Type*}

/-- Vertex-multiplicity lifted finite set `{(v, i) : v ∈ S, i < c v}`. -/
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

/-- Bipartite neighborhood `N_E(S) ⊆ X` of a subset `S` under relation `E`. -/
noncomputable def hallNbr (X : Finset V) (E : V → V → Prop) (S : Finset V) : Finset V :=
  open Classical in X.filter fun x => ∃ u ∈ S, E u x

private lemma mem_hallNbr {X : Finset V} {E : V → V → Prop} {S : Finset V} {x : V} :
    x ∈ hallNbr X E S ↔ x ∈ X ∧ ∃ u ∈ S, E u x := by
  classical
  simp [hallNbr]

/-- **Archimedean Real-Weighted Hall Transport Sum Inequality (Zero Compactness):**
Given finite sets `U, X`, relation `E`, nonnegative real weights `w : V → ℝ` satisfying the
weighted Hall condition `∀ S ⊆ U, ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr X E S, w x`, and nonnegative
potentials `α, β` with `E u x → α u ≤ β x`, we have `∑ u ∈ U, w u * α u ≤ ∑ x ∈ X, w x * β x`.
Proved purely via floor/ceiling integer Hall lifting and the Archimedean property of `ℝ`. -/
theorem real_weighted_hall_sum_le
    (U X : Finset V) (E : V → V → Prop) {w α β : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v)
    (hα : ∀ u ∈ U, 0 ≤ α u)
    (hβ : ∀ x ∈ X, 0 ≤ β x)
    (hHall : ∀ S : Finset V, S ⊆ U → ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr X E S, w x)
    (hPair : ∀ u ∈ U, ∀ x ∈ X, E u x → α u ≤ β x) :
    ∑ u ∈ U, w u * α u ≤ ∑ x ∈ X, w x * β x := by
  classical
  -- For every integer scale `N = k + 1 ≥ 1`, floor/ceil lifting gives the scaled bound.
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

/-- info: 'AsymTwoRelBCCT.real_weighted_hall_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms real_weighted_hall_sum_le

end ArchimedeanHallTransport

/-! ## Section 4: Decoupled Asymmetric Induction & Lexicographic Minimizer Existence -/

section AsymmetricBCCT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of uncovered ordered distinct pairs `(u, v)` (`u ≠ v ∧ ¬ H₁ u v ∧ ¬ H₂ v u`). -/
private noncomputable def missingPairSet (H₁ H₂ : ReflRel V) : Finset (V × V) :=
  open Classical in
  Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ H₁.rel p.1 p.2 ∧ ¬ H₂.rel p.2 p.1

private lemma mem_missingPairSet {H₁ H₂ : ReflRel V} {p : V × V} :
    p ∈ missingPairSet H₁ H₂ ↔ p.1 ≠ p.2 ∧ ¬ H₁.rel p.1 p.2 ∧ ¬ H₂.rel p.2 p.1 := by
  classical
  simp [missingPairSet]

/-- Interval monotonicity of `b_{S₂}` on `[x R₁, x R₁']` when `H₁ ⊆ H₁'`, `(H₁', H₂)` is
compatible, and `(H₁, H₂)` is locally saturated. -/
private lemma bRel_residual_le_of_between {A₁ A₂ S₁ S₂ H₁ H₁' H₂ : ReflRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hS₁ : RelSub S₁ A₁)
    (hSat : IsLocallySaturated A₁ A₂ S₁ S₂ w H₁ H₂)
    (hHH' : RelSub H₁ H₁') (hCompat' : Compatible H₁' H₂)
    (x : V) {T₀ : Finset V}
    (hlo : row (leftResidual S₁ H₁) x ⊆ T₀)
    (hhi : T₀ ⊆ row (leftResidual S₁ H₁') x) :
    bRel S₂ w (row (leftResidual S₁ H₁) x) ≤ bRel S₂ w T₀ := by
  classical
  let R₁ := leftResidual S₁ H₁
  let R₁' := leftResidual S₁ H₁'
  have hS₁H₁ : RelSub S₁ H₁ := relSub_trans hS₁ hSat.1.1
  have hS₁H₁' : RelSub S₁ H₁' := relSub_trans hS₁H₁ hHH'
  let I : Finset (Finset V) :=
    Finset.univ.powerset.filter fun T => row R₁ x ⊆ T ∧ T ⊆ row R₁' x
  have hT₀I : T₀ ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hlo, hhi⟩
  obtain ⟨Tmin, hTmin_I, hTmin_le⟩ := I.exists_min_image (bRel S₂ w) ⟨T₀, hT₀I⟩
  let mVal : ℝ := bRel S₂ w Tmin
  let Imin : Finset (Finset V) := I.filter fun T => bRel S₂ w T = mVal
  have hTmin_Imin : Tmin ∈ Imin := Finset.mem_filter.mpr ⟨hTmin_I, rfl⟩
  obtain ⟨T, hT_Imin, hT_card⟩ := Imin.exists_min_image Finset.card ⟨Tmin, hTmin_Imin⟩
  have hT_I : T ∈ I := (Finset.mem_filter.mp hT_Imin).1
  have hT_val : bRel S₂ w T = mVal := (Finset.mem_filter.mp hT_Imin).2
  have hT_lo : row R₁ x ⊆ T := (Finset.mem_filter.mp hT_I).2.1
  have hT_hi : T ⊆ row R₁' x := (Finset.mem_filter.mp hT_I).2.2
  have hT_sub_R₁ : T ⊆ row R₁ x := by
    intro t htT
    rw [mem_row, leftResidual_rel_iff hS₁H₁]
    intro y hS1yx
    have hT_sub_H₁'y : T ⊆ row H₁' y := fun b hb =>
      mem_row.mpr ((leftResidual_rel_iff hS₁H₁' x b).mp (mem_row.mp (hT_hi hb)) y hS1yx)
    have hR₁_sub_H₁y : row R₁ x ⊆ row H₁ y := fun b hb =>
      mem_row.mpr ((leftResidual_rel_iff hS₁H₁ x b).mp (mem_row.mp hb) y hS1yx)
    have hcompat_y : ∀ b ∈ T ∪ row H₁ y, b ≠ y → ¬ H₂.rel b y := by
      intro b hb hby hH2by
      rcases Finset.mem_union.mp hb with hbT | hbHy
      · exact hby (hCompat' y b (mem_row.mp (hT_sub_H₁'y hbT)) hH2by).symm
      · exact hby (hSat.1.2.2 y b (mem_row.mp hbHy) hH2by).symm
    have hsat_y : bRel S₂ w (row H₁ y) ≤ bRel S₂ w (T ∪ row H₁ y) :=
      hSat.2.1 y (T ∪ row H₁ y) Finset.subset_union_right hcompat_y
    have hsubm := bRel_submodular S₂ hw T (row H₁ y)
    have hinter_le : bRel S₂ w (T ∩ row H₁ y) ≤ mVal := by linarith
    have hinter_I : T ∩ row H₁ y ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.subset_inter hT_lo hR₁_sub_H₁y,
        Finset.Subset.trans Finset.inter_subset_left hT_hi⟩
    have hinter_ge : mVal ≤ bRel S₂ w (T ∩ row H₁ y) := hTmin_le _ hinter_I
    have hinter_Imin : T ∩ row H₁ y ∈ Imin :=
      Finset.mem_filter.mpr ⟨hinter_I, le_antisymm hinter_le hinter_ge⟩
    have hEq : T ∩ row H₁ y = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hT_card _ hinter_Imin)
    have ht_inter : t ∈ T ∩ row H₁ y := hEq.symm ▸ htT
    exact mem_row.mp (Finset.mem_inter.mp ht_inter).2
  have hEq_R₁ : T = row R₁ x := Finset.Subset.antisymm hT_sub_R₁ hT_lo
  calc
    bRel S₂ w (row R₁ x) = bRel S₂ w T := by rw [hEq_R₁]
    _ = mVal := hT_val
    _ ≤ bRel S₂ w T₀ := hTmin_le T₀ hT₀I

/-- **Theorem M3-Blue-1 (Unconditional Asymmetric Two-Relation Real-Weighted BCCT):**
For any compatible reflexive relations `A₁, A₂`, reflexive step relations `S₁ ⊆ A₁`, `S₂ ⊆ A₂`
satisfying the sharp one-sided inclusion `S₁ ⊆ A₂ ∨ S₂ ⊆ A₁`, nonnegative real weights
`w : V → ℝ` (`∀ v, 0 ≤ w v`), and EVERY locally saturated `(H₁, H₂) ∈ Ext(A₁, A₂)`,
`Φ_w(S₁ \ H₁, S₂ \ H₂) ≤ Φ_w(H₁, H₂)`. -/
theorem pairEnergy_residual_le_of_locallySaturated {A₁ A₂ S₁ S₂ H₁ H₂ : ReflRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v)
    (hS₁ : RelSub S₁ A₁) (hS₂ : RelSub S₂ A₂)
    (hOneSided : RelSub S₁ A₂ ∨ RelSub S₂ A₁)
    (hSat : IsLocallySaturated A₁ A₂ S₁ S₂ w H₁ H₂) :
    pairEnergy S₁ S₂ w (leftResidual S₁ H₁) (leftResidual S₂ H₂) ≤
      pairEnergy S₁ S₂ w H₁ H₂ := by
  classical
  -- Strong induction on the missing-pair count `(missingPairSet H₁ H₂).card`.
  suffices hInd : ∀ m : ℕ, ∀ G₁ G₂ : ReflRel V,
      (missingPairSet G₁ G₂).card = m →
      IsLocallySaturated A₁ A₂ S₁ S₂ w G₁ G₂ →
      pairEnergy S₁ S₂ w (leftResidual S₁ G₁) (leftResidual S₂ G₂) ≤
        pairEnergy S₁ S₂ w G₁ G₂ from
    hInd (missingPairSet H₁ H₂).card H₁ H₂ rfl hSat
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G₁ G₂ hm hG
    by_cases hm0 : m = 0
    · -- Base case `m = 0`: `(G₁, G₂)` is a maximal compatible pair.
      have hMax : IsMaximalPair G₁ G₂ := by
        intro u v huv
        by_contra hnone
        push Not at hnone
        have hpos : 0 < (missingPairSet G₁ G₂).card :=
          Finset.card_pos.mpr ⟨(u, v), mem_missingPairSet.mpr ⟨huv, hnone.1, hnone.2⟩⟩
        omega
      exact pairEnergy_residual_le_of_maximal hw hS₁ hS₂ hOneSided hG.1 hMax
    · -- Inductive step `m > 0`: pick an uncovered pair `(u₀, z)` and update `G₁` on `U` only.
      have hne_miss : (missingPairSet G₁ G₂).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨⟨u₀, z⟩, hu₀z⟩ := hne_miss
      have hu₀z' := mem_missingPairSet.mp hu₀z
      let U : Finset V :=
        Finset.univ.filter fun u => u ≠ z ∧ ¬ G₁.rel u z ∧ ¬ G₂.rel z u
      have hu₀U : u₀ ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀z'.1, hu₀z'.2.1, hu₀z'.2.2⟩
      -- Independent feasible family `ℱ u` for each `u ∈ U`.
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
          (u ∈ U → X ∈ fam u ∧ ∀ Y ∈ fam u, bRel S₂ w X ≤ bRel S₂ w Y) := by
        intro u
        by_cases hu : u ∈ U
        · obtain ⟨X, hXmem, hXmin⟩ := (fam u).exists_min_image (bRel S₂ w) (hfam_ne u hu)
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
        intro u hu
        ext y
        simp [mem_row, G₁', hu]
      have hrow_G₁'_notU : ∀ v : V, v ∉ U → row G₁' v = row G₁ v := by
        intro v hv
        ext y
        simp [mem_row, G₁', hv]
      have hGG' : RelSub G₁ G₁' := by
        intro u y huy
        by_cases hu : u ∈ U
        · simp only [G₁', hu, ↓reduceIte]
          exact (Finset.mem_filter.mp (hXfam u hu).1).2.1 (mem_row.mpr huy)
        · simp only [G₁', hu, ↓reduceIte]
          exact huy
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
      -- 1. `(G₁', G₂)` is locally saturated everywhere.
      have hSat' : IsLocallySaturated A₁ A₂ S₁ S₂ w G₁' G₂ := by
        refine ⟨hExt', ?_, ?_⟩
        · intro u X hsub hcompat
          by_cases hu : u ∈ U
          · rw [hrow_G₁'_U u hu] at hsub ⊢
            have hXmem : X ∈ fam u := by
              have hXfam_props := (Finset.mem_filter.mp (hXfam u hu).1).2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                  Finset.Subset.trans hXfam_props.1 hsub, hsub hXfam_props.2.1, hcompat⟩
            exact (hXfam u hu).2 X hXmem
          · rw [hrow_G₁'_notU u hu] at hsub ⊢
            exact hG.2.1 u X hsub hcompat
        · intro v Y hsub hcompat
          exact hG.2.2 v Y hsub fun y hy hyv hG1yv => hcompat y hy hyv (hGG' y v hG1yv)
      -- 2. Strict decrease in `missingPairSet` cardinality -> apply IH.
      have hmiss_lt : (missingPairSet G₁' G₂).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          have hp' := mem_missingPairSet.mp hp
          exact mem_missingPairSet.mpr ⟨hp'.1, fun h => hp'.2.1 (hGG' _ _ h), hp'.2.2⟩
        · intro hEq
          have hmem : (u₀, z) ∈ missingPairSet G₁' G₂ := hEq.symm ▸ hu₀z
          have hnot : ¬ G₁'.rel u₀ z := (mem_missingPairSet.mp hmem).2.1
          have hhas : G₁'.rel u₀ z := by
            simp only [G₁', hu₀U, ↓reduceIte]
            exact (Finset.mem_filter.mp (hXfam u₀ hu₀U).1).2.2.1
          exact hnot hhas
      let R₁ := leftResidual S₁ G₁
      let R₁' := leftResidual S₁ G₁'
      let R₂ := leftResidual S₂ G₂
      have hIH : pairEnergy S₁ S₂ w R₁' R₂ ≤ pairEnergy S₁ S₂ w G₁' G₂ :=
        ih (missingPairSet G₁' G₂).card hmiss_lt G₁' G₂ rfl hSat'
      -- 3. Verify the real-weighted Hall condition from local saturation of `G₂` at `z`.
      let Hz : Finset V := row G₂ z
      let E : V → V → Prop := fun u x => x ∈ setOut S₁ {u} \ setOut S₁ Hz
      have hHall : ∀ S : Finset V, S ⊆ U →
          ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr Finset.univ E S, w x := by
        intro S hSU
        have hNS : hallNbr Finset.univ E S = setOut S₁ S \ setOut S₁ Hz := by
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
        have hsat_z : bRel S₁ w Hz ≤ bRel S₁ w (Hz ∪ S) :=
          hG.2.2 z (Hz ∪ S) Finset.subset_union_left hcompat_z
        rw [bRel_eq_weightSum_sub, bRel_eq_weightSum_sub] at hsat_z
        have hW_union : weightSum w (Hz ∪ S) = weightSum w Hz + weightSum w S :=
          Finset.sum_union hdisj.symm
        have hOut_part :
            setOut S₁ (Hz ∪ S) = setOut S₁ Hz ∪ (setOut S₁ S \ setOut S₁ Hz) := by
          rw [setOut_union, Finset.union_sdiff_self_eq_union]
        have hW_out :
            weightSum w (setOut S₁ (Hz ∪ S)) =
              weightSum w (setOut S₁ Hz) + weightSum w (setOut S₁ S \ setOut S₁ Hz) := by
          rw [hOut_part]
          exact Finset.sum_union disjoint_sdiff_self_right
        change weightSum w S ≤ weightSum w (setOut S₁ S \ setOut S₁ Hz)
        linarith
      -- 4. Pointwise potential bound `α u ≤ β x` on edges `E u x`.
      let α : V → ℝ := fun u => bRel S₂ w (row G₁' u) - bRel S₂ w (row G₁ u)
      let β : V → ℝ := fun x => bRel S₂ w (row R₁' x) - bRel S₂ w (row R₁ x)
      have hα_nn : ∀ u ∈ U, 0 ≤ α u := by
        intro u _
        have hle : bRel S₂ w (row G₁ u) ≤ bRel S₂ w (row G₁' u) :=
          hG.2.1 u (row G₁' u) (row_mono hGG' u) fun y hy hyu hG2yu =>
            hyu (hCompat' u y (mem_row.mp hy) hG2yu).symm
        dsimp only [α]; linarith
      have hβ_nn : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ β x := by
        intro x _
        have hle := bRel_residual_le_of_between hw hS₁ hG hGG' hCompat' x
          (row_mono (leftResidual_mono hGG') x) (Finset.Subset.refl _)
        dsimp only [β]; linarith
      have hS₁G₁ : RelSub S₁ G₁ := relSub_trans hS₁ hG.1.1
      have hS₁G₁' : RelSub S₁ G₁' := relSub_trans hS₁G₁ hGG'
      have hPair : ∀ u ∈ U, ∀ x ∈ (Finset.univ : Finset V), E u x → α u ≤ β x := by
        intro u huU x _ hEux
        rcases Finset.mem_sdiff.mp hEux with ⟨hx_Su, hx_not_SHz⟩
        have hS1ux : S₁.rel u x := by
          rcases mem_setOut.mp hx_Su with ⟨a, ha, hax⟩
          rwa [Finset.mem_singleton.mp ha] at hax
        have hz_R₁' : z ∈ row R₁' x := by
          rw [mem_row, leftResidual_rel_iff hS₁G₁']
          intro y hS1yx
          have hnot_G2zy : ¬ G₂.rel z y := fun hG2zy =>
            hx_not_SHz (mem_setOut.mpr ⟨y, mem_row.mpr hG2zy, hS1yx⟩)
          have hyz : y ≠ z := fun hEq => hnot_G2zy (hEq ▸ G₂.refl z)
          by_cases hG1yz : G₁.rel y z
          · exact hGG' y z hG1yz
          · have hyU : y ∈ U :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz, hG1yz, hnot_G2zy⟩
            simp only [G₁', hyU, ↓reduceIte]
            exact (Finset.mem_filter.mp (hXfam y hyU).1).2.2.1
        have hR₁_sub_G₁u : row R₁ x ⊆ row G₁ u := fun b hb =>
          mem_row.mpr ((leftResidual_rel_iff hS₁G₁ x b).mp (mem_row.mp hb) u hS1ux)
        have hR₁'_sub_G₁'u : row R₁' x ⊆ row G₁' u := fun b hb =>
          mem_row.mpr ((leftResidual_rel_iff hS₁G₁' x b).mp (mem_row.mp hb) u hS1ux)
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
        have hmin_u : bRel S₂ w (row G₁' u) ≤ bRel S₂ w (row G₁ u ∪ row R₁' x) := by
          rw [hrow_G₁'_U u huU]
          exact (hXfam u huU).2 _ hY_fam
        have hsubm := bRel_submodular S₂ hw (row G₁ u) (row R₁' x)
        have hbetw := bRel_residual_le_of_between hw hS₁ hG hGG' hCompat' x
          (Finset.subset_inter hR₁_sub_G₁u (row_mono (leftResidual_mono hGG') x))
          Finset.inter_subset_right
        dsimp only [α, β]
        linarith
      -- 5. Apply pure Archimedean real-weighted Hall transport and conclude.
      have hTransport : ∑ u ∈ U, w u * α u ≤ ∑ x : V, w x * β x :=
        real_weighted_hall_sum_le U Finset.univ E hw hα_nn hβ_nn hHall hPair
      have hDiffG :
          pairEnergy S₁ S₂ w G₁' G₂ - pairEnergy S₁ S₂ w G₁ G₂ = ∑ u ∈ U, w u * α u := by
        simp only [pairEnergy, ← Finset.sum_sub_distrib]
        have hterm : ∀ v : V,
            w v * (bRel S₂ w (row G₁' v) + bRel S₁ w (row G₂ v)) -
              w v * (bRel S₂ w (row G₁ v) + bRel S₁ w (row G₂ v)) =
            if v ∈ U then w v * α v else 0 := by
          intro v
          by_cases hv : v ∈ U
          · simp only [hv, ↓reduceIte, α]; ring
          · simp only [hv, ↓reduceIte, hrow_G₁'_notU v hv]; ring
        rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hDiffR :
          pairEnergy S₁ S₂ w R₁' R₂ - pairEnergy S₁ S₂ w R₁ R₂ = ∑ x : V, w x * β x := by
        simp only [pairEnergy, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [β]; ring
      linarith

/-- info: 'AsymTwoRelBCCT.pairEnergy_residual_le_of_locallySaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairEnergy_residual_le_of_locallySaturated

/-- Update a single row `v` of a reflexive relation `H` to `X` (assuming `v ∈ X`). -/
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

/-- Lexicographic minimizer predicate for `(pairEnergy, pairEnergyUnweighted)` over
`Ext(A₁, A₂)`. -/
def IsLexMinimizer (A₁ A₂ S₁ S₂ : ReflRel V) (w : V → ℝ) (H₁ H₂ : ReflRel V) : Prop :=
  IsExtPair A₁ A₂ H₁ H₂ ∧
  (∀ H₁' H₂' : ReflRel V, IsExtPair A₁ A₂ H₁' H₂' →
    pairEnergy S₁ S₂ w H₁ H₂ ≤ pairEnergy S₁ S₂ w H₁' H₂') ∧
  (∀ H₁' H₂' : ReflRel V, IsExtPair A₁ A₂ H₁' H₂' →
    pairEnergy S₁ S₂ w H₁' H₂' = pairEnergy S₁ S₂ w H₁ H₂ →
    pairEnergyUnweighted S₁ S₂ w H₁ H₂ ≤ pairEnergyUnweighted S₁ S₂ w H₁' H₂')

/-- Every lexicographic `(Φ_w, Ψ_w)`-minimizer in `Ext(A₁, A₂)` is automatically locally saturated
at ALL vertices `v : V` (including zero-weight vertices `w v = 0`). -/
theorem isLocallySaturated_of_isLexMinimizer {A₁ A₂ S₁ S₂ H₁ H₂ : ReflRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hLex : IsLexMinimizer A₁ A₂ S₁ S₂ w H₁ H₂) :
    IsLocallySaturated A₁ A₂ S₁ S₂ w H₁ H₂ := by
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
        pairEnergy S₁ S₂ w H₁' H₂ - pairEnergy S₁ S₂ w H₁ H₂ =
          w v * (bRel S₂ w X - bRel S₂ w (row H₁ v)) := by
      simp only [pairEnergy, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            (w u * (bRel S₂ w (row H₁' u) + bRel S₁ w (row H₂ u)) -
              w u * (bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₁ X _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hDiffPsi :
        pairEnergyUnweighted S₁ S₂ w H₁' H₂ - pairEnergyUnweighted S₁ S₂ w H₁ H₂ =
          bRel S₂ w X - bRel S₂ w (row H₁ v) := by
      simp only [pairEnergyUnweighted, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((bRel S₂ w (row H₁' u) + bRel S₁ w (row H₂ u)) -
              (bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₁ X _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hPhi_le := hLex.2.1 H₁' H₂ hExt'
    rcases (hw v).eq_or_lt with hw0 | hwpos
    · have hPhi_eq : pairEnergy S₁ S₂ w H₁' H₂ = pairEnergy S₁ S₂ w H₁ H₂ := by
        rw [← hw0] at hDiffPhi; linarith
      have hPsi_le := hLex.2.2 H₁' H₂ hExt' hPhi_eq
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
        pairEnergy S₁ S₂ w H₁ H₂' - pairEnergy S₁ S₂ w H₁ H₂ =
          w v * (bRel S₁ w Y - bRel S₁ w (row H₂ v)) := by
      simp only [pairEnergy, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            (w u * (bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂' u)) -
              w u * (bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₂ Y _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hDiffPsi :
        pairEnergyUnweighted S₁ S₂ w H₁ H₂' - pairEnergyUnweighted S₁ S₂ w H₁ H₂ =
          bRel S₁ w Y - bRel S₁ w (row H₂ v) := by
      simp only [pairEnergyUnweighted, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), row_setRow_self]
      have hrest :
          ∑ u ∈ Finset.univ.erase v,
            ((bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂' u)) -
              (bRel S₂ w (row H₁ u) + bRel S₁ w (row H₂ u))) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [row_setRow_ne H₂ Y _ (Finset.ne_of_mem_erase hu)]; ring
      rw [hrest, add_zero]; ring
    have hPhi_le := hLex.2.1 H₁ H₂' hExt'
    rcases (hw v).eq_or_lt with hw0 | hwpos
    · have hPhi_eq : pairEnergy S₁ S₂ w H₁ H₂' = pairEnergy S₁ S₂ w H₁ H₂ := by
        rw [← hw0] at hDiffPhi; linarith
      have hPsi_le := hLex.2.2 H₁ H₂' hExt' hPhi_eq
      linarith
    · nlinarith

/-- info: 'AsymTwoRelBCCT.isLocallySaturated_of_isLexMinimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLocallySaturated_of_isLexMinimizer

/-- Decode a finset of vertex pairs into a reflexive relation by adjoining the diagonal. -/
private def relOfFinset (E : Finset (V × V)) : ReflRel V where
  rel u v := u = v ∨ (u, v) ∈ E
  refl _ := Or.inl rfl

/-- Encode a reflexive relation as a finset of vertex pairs. -/
private noncomputable def finsetOfRel (H : ReflRel V) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun p : V × V => H.rel p.1 p.2

omit [DecidableEq V] in
private lemma relOfFinset_finsetOfRel (H : ReflRel V) : relOfFinset (finsetOfRel H) = H := by
  classical
  ext u v
  simp only [relOfFinset, finsetOfRel, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.elim (fun hEq => hEq ▸ H.refl u) id, Or.inr⟩

/-- **Theorem M3-Blue-1 (Part (d): Existence of a Globally Minimal Locally Saturated Pair):**
For any compatible reflexive relations `A₁, A₂` and nonnegative real weights `w : V → ℝ`
(allowing `w v = 0`), there exists a lexicographic minimizer `(H₁, H₂) ∈ Ext(A₁, A₂)` that is
simultaneously a global `Φ_w`-minimizer and locally saturated at all vertices. -/
theorem exists_lex_minimizer_isLocallySaturated {A₁ A₂ S₁ S₂ : ReflRel V} {w : V → ℝ}
    (hCompat : Compatible A₁ A₂) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ H₁ H₂ : ReflRel V,
      IsLexMinimizer A₁ A₂ S₁ S₂ w H₁ H₂ ∧ IsLocallySaturated A₁ A₂ S₁ S₂ w H₁ H₂ := by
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
    fun c => pairEnergy S₁ S₂ w (relOfFinset c.1) (relOfFinset c.2)
  let psiCode : Finset (V × V) × Finset (V × V) → ℝ :=
    fun c => pairEnergyUnweighted S₁ S₂ w (relOfFinset c.1) (relOfFinset c.2)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := extCodes.exists_min_image phiCode hext_ne
  let minCodes := extCodes.filter fun c => phiCode c = phiCode c₀
  have hmin_ne : minCodes.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_mem, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_min⟩ := minCodes.exists_min_image psiCode hmin_ne
  have hc_ext : IsExtPair A₁ A₂ (relOfFinset c.1) (relOfFinset c.2) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hc_mem).1).2
  have hc_phi : phiCode c = phiCode c₀ := (Finset.mem_filter.mp hc_mem).2
  have hLex : IsLexMinimizer A₁ A₂ S₁ S₂ w (relOfFinset c.1) (relOfFinset c.2) := by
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
      simpa only [psiCode, relOfFinset_finsetOfRel] using hle
  exact ⟨relOfFinset c.1, relOfFinset c.2, hLex, isLocallySaturated_of_isLexMinimizer hw hLex⟩

/-- info: 'AsymTwoRelBCCT.exists_lex_minimizer_isLocallySaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_lex_minimizer_isLocallySaturated

end AsymmetricBCCT

/-! ## Section 5: All-`(p, q, k)` Unconditional Endomorphism & Weighted BCCT Corollary -/

section AllPQKCorollary

variable {V : Type*}

/-- **All-`(p, q, k)` Unconditional Residual-Expansion Endomorphism:**
For any reflexive relation `A`, any `k ≤ min p q`, and any `(H₁, H₂) ∈ Ext(A^p, A^q)`, letting
`R₁ = A^k \ H₁` and `R₂ = A^k \ H₂`, we unconditionally have
`(R₁ A^k, R₂ A^k) ∈ Ext(A^p, A^q)`. -/
theorem relPow_residual_expand_isExtPair {A H₁ H₂ : ReflRel V} {p q k : ℕ}
    (hkp : k ≤ p) (hkq : k ≤ q)
    (hExt : IsExtPair (relPow A p) (relPow A q) H₁ H₂) :
    IsExtPair (relPow A p) (relPow A q)
      (relComp (leftResidual (relPow A k) H₁) (relPow A k))
      (relComp (leftResidual (relPow A k) H₂) (relPow A k)) := by
  let Ak := relPow A k
  let R₁ := leftResidual Ak H₁
  let R₂ := leftResidual Ak H₂
  have hAkH₁ : RelSub Ak H₁ := relSub_trans (relPow_mono_of_le A hkp) hExt.1
  have hAkH₂ : RelSub Ak H₂ := relSub_trans (relPow_mono_of_le A hkq) hExt.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- `A^p ⊆ R₁ A^k` via `A^p = A^{p - k} · A^k` and `A^k · A^{p - k} = A^p ⊆ H₁`.
    intro u v huv
    have hp_eq : (p - k) + k = p := Nat.sub_add_cancel hkp
    have huv' : (relComp (relPow A (p - k)) Ak).rel u v := by
      rwa [relPow_add, hp_eq]
    rcases huv' with ⟨x, hux, hxv⟩
    refine ⟨x, Or.inr fun y hyu => ?_, hxv⟩
    have hyx : (relPow A p).rel y x := by
      have hkp' : k + (p - k) = p := Nat.add_sub_of_le hkp
      rw [← hkp', ← relPow_add]
      exact ⟨u, hyu, hux⟩
    exact hExt.1 y x hyx
  · -- `A^q ⊆ R₂ A^k` via `A^q = A^{q - k} · A^k` and `A^k · A^{q - k} = A^q ⊆ H₂`.
    intro u v huv
    have hq_eq : (q - k) + k = q := Nat.sub_add_cancel hkq
    have huv' : (relComp (relPow A (q - k)) Ak).rel u v := by
      rwa [relPow_add, hq_eq]
    rcases huv' with ⟨x, hux, hxv⟩
    refine ⟨x, Or.inr fun y hyu => ?_, hxv⟩
    have hyx : (relPow A q).rel y x := by
      have hkq' : k + (q - k) = q := Nat.add_sub_of_le hkq
      rw [← hkq', ← relPow_add]
      exact ⟨u, hyu, hux⟩
    exact hExt.2.1 y x hyx
  · -- Compatibility `(R₁ A^k) ∩ (R₂ A^k)ᵀ = Δ`.
    intro u v ⟨x, hux, hxv⟩ ⟨y, hvy, hyu⟩
    have hH1yx : H₁.rel y x := (leftResidual_rel_iff hAkH₁ u x).mp hux y hyu
    have hH2xy : H₂.rel x y := (leftResidual_rel_iff hAkH₂ v y).mp hvy x hxv
    have hyx : y = x := hExt.2.2 y x hH1yx hH2xy
    subst hyx
    have hH1uy : H₁.rel u y := leftResidual_sub Ak H₁ u y hux
    have hH2yu : H₂.rel y u := hAkH₂ y u hyu
    have huy : u = y := hExt.2.2 u y hH1uy hH2yu
    have hH2vy : H₂.rel v y := leftResidual_sub Ak H₂ v y hvy
    have hH1yv : H₁.rel y v := hAkH₁ y v hxv
    have hyv : y = v := hExt.2.2 y v hH1yv hH2vy
    exact huy.trans hyv

/-- info: 'AsymTwoRelBCCT.relPow_residual_expand_isExtPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relPow_residual_expand_isExtPair

variable [Fintype V] [DecidableEq V]

/-- **All-`(p, q, k)` Weighted BCCT Inequality at Every Lexicographic Minimizer:**
For any reflexive `A`, any `k ≤ min p q`, any nonnegative `w : V → ℝ`, and any lexicographic
minimizer `(H₁, H₂)` in `Ext(A^p, A^q)` with `R₁ = A^k \ H₁`, `R₂ = A^k \ H₂`:
`∑ v, w v * (b_k(v R₁) + b_k(v R₂)) ≤ ∑ v, w v * (b_k((v R₁) A^k) + b_k((v R₂) A^k))`. -/
theorem all_pqk_weighted_bcct_of_lex_minimizer {A H₁ H₂ : ReflRel V} {p q k : ℕ} {w : V → ℝ}
    (hkp : k ≤ p) (hkq : k ≤ q) (hw : ∀ v : V, 0 ≤ w v)
    (hLex : IsLexMinimizer (relPow A p) (relPow A q) (relPow A k) (relPow A k) w H₁ H₂) :
    let Ak := relPow A k
    let R₁ := leftResidual Ak H₁
    let R₂ := leftResidual Ak H₂
    ∑ v : V, w v * (bRel Ak w (row R₁ v) + bRel Ak w (row R₂ v)) ≤
      ∑ v : V, w v * (bRel Ak w (setOut Ak (row R₁ v)) + bRel Ak w (setOut Ak (row R₂ v))) := by
  let Ak := relPow A k
  let R₁ := leftResidual Ak H₁
  let R₂ := leftResidual Ak H₂
  have hSat := isLocallySaturated_of_isLexMinimizer hw hLex
  have hSubP : RelSub Ak (relPow A p) := relPow_mono_of_le A hkp
  have hSubQ : RelSub Ak (relPow A q) := relPow_mono_of_le A hkq
  have hStep1 : pairEnergy Ak Ak w R₁ R₂ ≤ pairEnergy Ak Ak w H₁ H₂ :=
    pairEnergy_residual_le_of_locallySaturated hw hSubP hSubQ (Or.inl hSubQ) hSat
  have hExpandExt := relPow_residual_expand_isExtPair hkp hkq hLex.1
  have hStep2 : pairEnergy Ak Ak w H₁ H₂ ≤
      pairEnergy Ak Ak w (relComp R₁ Ak) (relComp R₂ Ak) :=
    hLex.2.1 _ _ hExpandExt
  have hLe := hStep1.trans hStep2
  simpa only [pairEnergy, row_comp] using hLe

/-- info: 'AsymTwoRelBCCT.all_pqk_weighted_bcct_of_lex_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_pqk_weighted_bcct_of_lex_minimizer

/-- **Existence Form of the All-`(p, q, k)` Weighted BCCT Corollary:**
Whenever `A^p ∩ (A^q)ᵀ = Δ`, `k ≤ min p q`, and `w ≥ 0`, there exists a lexicographic minimizer
`(H₁, H₂) ∈ Ext(A^p, A^q)` whose residuals `R₁ = A^k \ H₁`, `R₂ = A^k \ H₂` satisfy the
endomorphism closure `(R₁ A^k, R₂ A^k) ∈ Ext(A^p, A^q)`, rootedness, and the weighted BCCT
inequality `∑ v, w v * (b_k(v R₁) + b_k(v R₂)) ≤ ∑ v, w v * (b_k((v R₁) A^k) + b_k((v R₂) A^k))`. -/
theorem exists_all_pqk_weighted_bcct {A : ReflRel V} {p q k : ℕ} {w : V → ℝ}
    (hCompat : Compatible (relPow A p) (relPow A q))
    (hkp : k ≤ p) (hkq : k ≤ q) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ H₁ H₂ : ReflRel V,
      let Ak := relPow A k
      let R₁ := leftResidual Ak H₁
      let R₂ := leftResidual Ak H₂
      IsLexMinimizer (relPow A p) (relPow A q) Ak Ak w H₁ H₂ ∧
      IsExtPair (relPow A p) (relPow A q) (relComp R₁ Ak) (relComp R₂ Ak) ∧
      (∀ v : V,
        (v ∈ row R₁ v ∧ v ∉ setOut (relPow A q) (row R₁ v \ {v})) ∧
        (v ∈ row R₂ v ∧ v ∉ setOut (relPow A p) (row R₂ v \ {v}))) ∧
      ∑ v : V, w v * (bRel Ak w (row R₁ v) + bRel Ak w (row R₂ v)) ≤
        ∑ v : V, w v * (bRel Ak w (setOut Ak (row R₁ v)) + bRel Ak w (setOut Ak (row R₂ v))) := by
  obtain ⟨H₁, H₂, hLex, _⟩ :=
    exists_lex_minimizer_isLocallySaturated (S₁ := relPow A k) (S₂ := relPow A k) hCompat hw
  exact ⟨H₁, H₂, hLex, relPow_residual_expand_isExtPair hkp hkq hLex.1,
    fun v => leftResidual_rooted hLex.1 v,
    all_pqk_weighted_bcct_of_lex_minimizer hkp hkq hw hLex⟩

/-- info: 'AsymTwoRelBCCT.exists_all_pqk_weighted_bcct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_all_pqk_weighted_bcct

end AllPQKCorollary

/-! ## Section 6: Exact Sharp `n = 3` Counterexample Separating BCCT from CFZ `k = 1` -/

section SharpCounterexample

/-- Oriented DAG `A' = {2 → 0} ∪ Δ` on `Fin 3`. -/
def cexA : ReflRel (Fin 3) where
  rel u v := u = v ∨ (u = 2 ∧ v = 0)
  refl _ := Or.inl rfl

/-- Oriented DAG `B' = {2 → 1} ∪ Δ` on `Fin 3`. -/
def cexB : ReflRel (Fin 3) where
  rel u v := u = v ∨ (u = 2 ∧ v = 1)
  refl _ := Or.inl rfl

/-- Maximal extension component `H₁ = A' ∪ {0 → 1, 0 → 2}` on `Fin 3`. -/
def cexH₁ : ReflRel (Fin 3) where
  rel u v := u = v ∨ u = 0 ∨ (u = 2 ∧ v = 0)
  refl _ := Or.inl rfl

/-- Maximal extension component `H₂ = B' ∪ {0 → 1, 1 → 2}` on `Fin 3`. -/
def cexH₂ : ReflRel (Fin 3) where
  rel u v := u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  refl _ := Or.inl rfl

/-- Positive real vertex weight `w = (2, 5, 5)` on `Fin 3`. -/
def cexW : Fin 3 → ℝ
  | 0 => 2
  | 1 => 5
  | 2 => 5

private lemma cex_setOut_cexB (X : Finset (Fin 3)) :
    setOut cexB X = if (2 : Fin 3) ∈ X then insert 1 X else X := by
  ext y
  simp only [mem_setOut, cexB]
  by_cases h2 : (2 : Fin 3) ∈ X
  · simp only [h2, ↓reduceIte, Finset.mem_insert]
    constructor
    · rintro ⟨x, hx, rfl | ⟨rfl, rfl⟩⟩
      · exact Or.inr hx
      · exact Or.inl rfl
    · rintro (rfl | hy)
      · exact ⟨2, h2, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨y, hy, Or.inl rfl⟩
  · simp only [h2, ↓reduceIte]
    constructor
    · rintro ⟨x, hx, rfl | ⟨rfl, rfl⟩⟩
      · exact hx
      · exact (h2 hx).elim
    · intro hy
      exact ⟨y, hy, Or.inl rfl⟩

private lemma cex_setOut_cexA (X : Finset (Fin 3)) :
    setOut cexA X = if (2 : Fin 3) ∈ X then insert 0 X else X := by
  ext y
  simp only [mem_setOut, cexA]
  by_cases h2 : (2 : Fin 3) ∈ X
  · simp only [h2, ↓reduceIte, Finset.mem_insert]
    constructor
    · rintro ⟨x, hx, rfl | ⟨rfl, rfl⟩⟩
      · exact Or.inr hx
      · exact Or.inl rfl
    · rintro (rfl | hy)
      · exact ⟨2, h2, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨y, hy, Or.inl rfl⟩
  · simp only [h2, ↓reduceIte]
    constructor
    · rintro ⟨x, hx, rfl | ⟨rfl, rfl⟩⟩
      · exact hx
      · exact (h2 hx).elim
    · intro hy
      exact ⟨y, hy, Or.inl rfl⟩

private lemma cex_row_H₁_0 : row cexH₁ 0 = {0, 1, 2} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₁]

private lemma cex_row_H₁_1 : row cexH₁ 1 = {1} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₁]

private lemma cex_row_H₁_2 : row cexH₁ 2 = {0, 2} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₁]

private lemma cex_row_H₂_0 : row cexH₂ 0 = {0, 1} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₂]

private lemma cex_row_H₂_1 : row cexH₂ 1 = {1, 2} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₂]

private lemma cex_row_H₂_2 : row cexH₂ 2 = {1, 2} := by
  ext y; fin_cases y <;> simp [mem_row, cexH₂]

private lemma cex_row_R₁_0 : row (leftResidual cexA cexH₁) 0 = {0, 2} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexA, cexH₁]
  revert y
  decide

private lemma cex_row_R₁_1 : row (leftResidual cexA cexH₁) 1 = {1} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexA, cexH₁]
  revert y
  decide

private lemma cex_row_R₁_2 : row (leftResidual cexA cexH₁) 2 = {0, 2} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexA, cexH₁]
  revert y
  decide

private lemma cex_row_R₂_0 : row (leftResidual cexB cexH₂) 0 = {0, 1} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexB, cexH₂]
  revert y
  decide

private lemma cex_row_R₂_1 : row (leftResidual cexB cexH₂) 1 = {1, 2} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexB, cexH₂]
  revert y
  decide

private lemma cex_row_R₂_2 : row (leftResidual cexB cexH₂) 2 = {1, 2} := by
  ext y
  rw [mem_row]
  dsimp only [leftResidual, cexB, cexH₂]
  revert y
  decide

/-- **Sharp `n = 3` Counterexample Separating Two-Relation BCCT from Weighted CFZ `k = 1`:**
Without the one-sided inclusion condition `S₁ ⊆ A₂ ∨ S₂ ⊆ A₁`, the oriented-DAG maximal (hence
locally saturated) extension `(cexH₁, cexH₂) ∈ Ext(cexA, cexB)` on `Fin 3` with weights
`cexW = (2, 5, 5)` satisfies `Φ_w(H₁, H₂) = 45 < 55 = Φ_w(R₁, R₂)`. -/
theorem sharp_n3_counterexample :
    Compatible cexA cexB ∧
    ¬ RelSub cexA cexB ∧ ¬ RelSub cexB cexA ∧
    IsExtPair cexA cexB cexH₁ cexH₂ ∧
    IsMaximalPair cexH₁ cexH₂ ∧
    IsLocallySaturated cexA cexB cexA cexB cexW cexH₁ cexH₂ ∧
    (∀ v : Fin 3, 0 ≤ cexW v) ∧
    pairEnergy cexA cexB cexW cexH₁ cexH₂ = 45 ∧
    pairEnergy cexA cexB cexW (leftResidual cexA cexH₁) (leftResidual cexB cexH₂) = 55 ∧
    pairEnergy cexA cexB cexW cexH₁ cexH₂ <
      pairEnergy cexA cexB cexW (leftResidual cexA cexH₁) (leftResidual cexB cexH₂) := by
  have hCompatAB : Compatible cexA cexB := by
    intro u v h1 h2; fin_cases u <;> fin_cases v <;> simp_all [cexA, cexB]
  have hNotAB : ¬ RelSub cexA cexB := by
    intro h
    have := h 2 0 (Or.inr ⟨rfl, rfl⟩)
    simp [cexB] at this
  have hNotBA : ¬ RelSub cexB cexA := by
    intro h
    have := h 2 1 (Or.inr ⟨rfl, rfl⟩)
    simp [cexA] at this
  have hExt : IsExtPair cexA cexB cexH₁ cexH₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [cexA, cexH₁]
    · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [cexB, cexH₂]
    · intro u v h1 h2; fin_cases u <;> fin_cases v <;> simp_all [cexH₁, cexH₂]
  have hMax : IsMaximalPair cexH₁ cexH₂ := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [cexH₁, cexH₂]
  have hSat : IsLocallySaturated cexA cexB cexA cexB cexW cexH₁ cexH₂ :=
    isLocallySaturated_of_isMaximalPair cexW hExt hMax
  have hw : ∀ v : Fin 3, 0 ≤ cexW v := by
    intro v; fin_cases v <;> norm_num [cexW]
  have hPhiH : pairEnergy cexA cexB cexW cexH₁ cexH₂ = 45 := by
    simp only [pairEnergy, Fin.sum_univ_three, cex_row_H₁_0, cex_row_H₁_1, cex_row_H₁_2,
      cex_row_H₂_0, cex_row_H₂_1, cex_row_H₂_2, bRel, cex_setOut_cexB, cex_setOut_cexA]
    have hs1 : (insert (1 : Fin 3) ({0, 1, 2} : Finset (Fin 3))) \ {0, 1, 2} = ∅ := by decide
    have hs2 : ({1} : Finset (Fin 3)) \ {1} = ∅ := by decide
    have hs3 : (insert (1 : Fin 3) ({0, 2} : Finset (Fin 3))) \ {0, 2} = {1} := by decide
    have hs4 : ({0, 1} : Finset (Fin 3)) \ {0, 1} = ∅ := by decide
    have hs5 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))) \ {1, 2} = {0} := by decide
    have hm0 : (2 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
    have hm1 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have hm2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
    have hm3 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    have hm4 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    simp only [hm0, hm1, hm2, hm3, hm4, ↓reduceIte, hs1, hs2, hs3, hs4, hs5,
      Finset.sum_empty, Finset.sum_singleton, cexW]
    norm_num
  have hPhiR :
      pairEnergy cexA cexB cexW (leftResidual cexA cexH₁) (leftResidual cexB cexH₂) = 55 := by
    simp only [pairEnergy, Fin.sum_univ_three, cex_row_R₁_0, cex_row_R₁_1, cex_row_R₁_2,
      cex_row_R₂_0, cex_row_R₂_1, cex_row_R₂_2, bRel, cex_setOut_cexB, cex_setOut_cexA]
    have hs1 : ({1} : Finset (Fin 3)) \ {1} = ∅ := by decide
    have hs2 : (insert (1 : Fin 3) ({0, 2} : Finset (Fin 3))) \ {0, 2} = {1} := by decide
    have hs3 : ({0, 1} : Finset (Fin 3)) \ {0, 1} = ∅ := by decide
    have hs4 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))) \ {1, 2} = {0} := by decide
    have hm1 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have hm2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
    have hm3 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    have hm4 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    simp only [hm1, hm2, hm3, hm4, ↓reduceIte, hs1, hs2, hs3, hs4,
      Finset.sum_empty, Finset.sum_singleton, cexW]
    norm_num
  exact ⟨hCompatAB, hNotAB, hNotBA, hExt, hMax, hSat, hw, hPhiH, hPhiR, by linarith⟩

/-- info: 'AsymTwoRelBCCT.sharp_n3_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp_n3_counterexample

end SharpCounterexample

/-! ## Section 7: `q = 3` Residual Compatibility, Exact Telescoping & Sign-Inversion Corollary -/

section Q3TelescopingAndSignInversion

variable {V : Type*}

/-- `H` is `HHA`-free relative to `A`: every closed `HHA`-walk `x →_H y →_H z →_A x` is trivial
(`x = y = z`). Equivalently, `Compatible H H ∧ Compatible (relComp H H) A`. -/
def IsHHAFree (A H : ReflRel V) : Prop :=
  ∀ x y z : V, H.rel x y → H.rel y z → A.rel z x → x = y ∧ y = z

/-- `H ∈ Ext_{HHA}(A)`: reflexive extension `A ⊆ H` that is `HHA`-free. -/
def IsExtHHA (A H : ReflRel V) : Prop :=
  RelSub A H ∧ IsHHAFree A H

/-- Characterization: `IsHHAFree A H` is equivalent to `Compatible H H ∧ Compatible (H · H) A`. -/
theorem isHHAFree_iff_compatible (A H : ReflRel V) :
    IsHHAFree A H ↔ Compatible H H ∧ Compatible (relComp H H) A := by
  constructor
  · intro h
    refine ⟨fun x y hxy hyx => (h x y x hxy hyx (A.refl x)).1, ?_⟩
    rintro x z ⟨y, hxy, hyz⟩ hzx
    have ⟨h1, h2⟩ := h x y z hxy hyz hzx
    exact h1.trans h2
  · rintro ⟨hHH, hHHA⟩ x y z hxy hyz hzx
    have hxz : x = z := hHHA x z ⟨y, hxy, hyz⟩ hzx
    subst hxz
    have hxy' : x = y := hHH x y hxy hyz
    exact ⟨hxy', hxy'.symm⟩

/-- info: 'AsymTwoRelBCCT.isHHAFree_iff_compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms isHHAFree_iff_compatible

/-- Girth `> 3` characterization: `IsHHAFree A A` holds iff `A^2 ∩ Aᵀ = Δ`. -/
theorem isHHAFree_self_iff_compatible_sq (A : ReflRel V) :
    IsHHAFree A A ↔ Compatible (relPow A 2) A := by
  rw [isHHAFree_iff_compatible]
  have hsq : relPow A 2 = relComp A A := by
    simp [relPow, relComp_id_left]
  rw [hsq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro u v huv hvu
  exact h u v ⟨u, A.refl u, huv⟩ hvu

/-- info: 'AsymTwoRelBCCT.isHHAFree_self_iff_compatible_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isHHAFree_self_iff_compatible_sq

/-- **Theorem M3-Blue-2 (Part 4a-i: Unconditional `RA ∈ Ext_{HHA}(A)`):**
For any reflexive `A` and any `HHA`-free extension `H ⊇ A` with `R = A \ H`, the expanded residual
`R · A` is unconditionally in `Ext_{HHA}(A)`. -/
theorem residualExpand_isExtHHA {A H : ReflRel V} (hExt : IsExtHHA A H) :
    IsExtHHA A (relComp (leftResidual A H) A) := by
  let R := leftResidual A H
  refine ⟨fun u v huv => ⟨u, R.refl u, huv⟩, ?_⟩
  intro u v w ⟨x, hux, hxv⟩ ⟨y, hvy, hyw⟩ hwu
  have hHwx : H.rel w x := (leftResidual_rel_iff hExt.1 u x).mp hux w hwu
  have hHxy : H.rel x y := (leftResidual_rel_iff hExt.1 v y).mp hvy x hxv
  have ⟨hwx, hxy⟩ := hExt.2 w x y hHwx hHxy hyw
  subst hwx; subst hxy
  have hHuw : H.rel u w := leftResidual_sub A H u w hux
  have huw : u = w := (hExt.2 u w w hHuw (H.refl w) hwu).1
  have hHvw : H.rel v w := leftResidual_sub A H v w hvy
  have hvw : v = w := (hExt.2 v w w hHvw (H.refl w) hxv).1
  exact ⟨huw.trans hvw.symm, hvw⟩

/-- info: 'AsymTwoRelBCCT.residualExpand_isExtHHA' does not depend on any axioms -/
#guard_msgs in
#print axioms residualExpand_isExtHHA

/-- **Theorem M3-Blue-2 (Part 4a-ii: Unconditional `(RA) ∩ (RA²)ᵀ = Δ`):**
For any reflexive `A` and any `HHA`-free extension `H ⊇ A` with `R = A \ H`, `R · A` and
`R · A²` are unconditionally compatible: `(R A) ∩ (R A²)ᵀ = Δ`. -/
theorem residualExpand_compatible_sq {A H : ReflRel V} (hExt : IsExtHHA A H) :
    Compatible (relComp (leftResidual A H) A) (relComp (leftResidual A H) (relPow A 2)) := by
  let R := leftResidual A H
  intro v y ⟨x, hvx, hxy⟩ ⟨z, hyz, hzv⟩
  have hsq : relPow A 2 = relComp A A := by
    simp [relPow, relComp_id_left]
  rw [hsq] at hzv
  rcases hzv with ⟨t, hzt, htv⟩
  have hHxz : H.rel x z := (leftResidual_rel_iff hExt.1 y z).mp hyz x hxy
  have hHtx : H.rel t x := (leftResidual_rel_iff hExt.1 v x).mp hvx t htv
  have ⟨htx, hxz⟩ := hExt.2 t x z hHtx hHxz hzt
  subst htx; subst hxz
  have hHvt : H.rel v t := leftResidual_sub A H v t hvx
  have hvt : v = t := (hExt.2 v t t hHvt (H.refl t) htv).1
  have hHyt : H.rel y t := leftResidual_sub A H y t hyz
  have hyt : y = t := (hExt.2 y t t hHyt (H.refl t) hxy).1
  exact hvt.trans hyt.symm

/-- info: 'AsymTwoRelBCCT.residualExpand_compatible_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms residualExpand_compatible_sq

section Q3Weighted

variable [Fintype V] [DecidableEq V]

/-- `q = 3` cumulative shell boundary `p(X) = b₁(X) + b₂(X)`. -/
noncomputable def p3 (A : ReflRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  bRel A w X + bRel (relPow A 2) w X

/-- `q = 3` shell expansion functional `f₃(X; w) = 3 b₁(X) - b₃(X)`. -/
noncomputable def f3 (A : ReflRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  3 * bRel A w X - bRel (relPow A 3) w X

/-- `q = 3` pair energy `Φ₃_w(F) = ∑ v, w v * (b₁(v F) + b₂(v F))`. -/
noncomputable def phi3 (A : ReflRel V) (w : V → ℝ) (F : ReflRel V) : ℝ :=
  ∑ v : V, w v * p3 A w (row F v)

/-- Pointwise telescoping identity `p(X) - p(X A) = f₃(X; w)`. -/
theorem p3_sub_p3_setOut (A : ReflRel V) (w : V → ℝ) (X : Finset V) :
    p3 A w X - p3 A w (setOut A X) = f3 A w X := by
  have h2 : setOut A (setOut A X) = setOut (relPow A 2) X := by
    rw [← setOut_comp, show relComp A A = relPow A 2 by simp [relPow, relComp_id_left]]
  have h3 : setOut (relPow A 2) (setOut A X) = setOut (relPow A 3) X := by
    rw [← setOut_comp, relPow_succ_left]
  simp only [p3, f3, bRel_eq_weightSum_sub, h2, h3]
  ring

/-- info: 'AsymTwoRelBCCT.p3_sub_p3_setOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p3_sub_p3_setOut

/-- **Theorem M3-Blue-2 (Part 4b: Exact Universal Telescoping Identity):**
For any reflexive `A`, any reflexive `H`, `R = A \ H`, and any real weight `w : V → ℝ`:
`Φ₃_w(R) - Φ₃_w(H) = (Φ₃_w(RA) - Φ₃_w(H)) + ∑ v, w v * f₃(v R; w)`. -/
theorem phi3_residual_sub_eq_telescoping (A H : ReflRel V) (w : V → ℝ) :
    let R := leftResidual A H
    phi3 A w R - phi3 A w H =
      (phi3 A w (relComp R A) - phi3 A w H) + ∑ v : V, w v * f3 A w (row R v) := by
  let R := leftResidual A H
  have hTele : phi3 A w R - phi3 A w (relComp R A) = ∑ v : V, w v * f3 A w (row R v) := by
    simp only [phi3, row_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_sub, p3_sub_p3_setOut]
  linarith

/-- info: 'AsymTwoRelBCCT.phi3_residual_sub_eq_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phi3_residual_sub_eq_telescoping

/-- On any nontrivial vertex set, strict positivity of `f₃(·; w)` on all proper nonempty subsets
forces every row of every `HHA`-free extension `H ⊇ A` (and hence every row of `R = A \ H`) to be
a proper subset of `Finset.univ`. -/
private lemma row_residual_ne_univ_of_f3_pos [Nontrivial V] {A H : ReflRel V} {w : V → ℝ}
    (hExt : IsExtHHA A H)
    (hf3 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 0 < f3 A w X) (v : V) :
    row (leftResidual A H) v ≠ Finset.univ := by
  intro hUniv
  have hH_univ : ∀ y : V, H.rel v y := fun y =>
    leftResidual_sub A H v y (mem_row.mp (hUniv.symm ▸ Finset.mem_univ y))
  let X : Finset V := Finset.univ.erase v
  have hX_ne : X.Nonempty := by
    obtain ⟨x, hxv⟩ := exists_ne v
    exact ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩⟩
  have hX_proper : X ≠ Finset.univ := by
    intro hEq
    have hvX : v ∈ X := by rw [hEq]; exact Finset.mem_univ v
    exact Finset.notMem_erase v Finset.univ hvX
  have hOut1 : setOut A X = X := by
    apply Finset.Subset.antisymm _ (subset_setOut A X)
    intro y hy
    rcases mem_setOut.mp hy with ⟨x, hxX, hxy⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
    rintro rfl
    have hxv : x ≠ y := (Finset.mem_erase.mp hxX).1
    have hHH : Compatible H H := (isHHAFree_iff_compatible A H).mp hExt.2 |>.1
    exact hxv (hHH x y (hExt.1 x y hxy) (hH_univ x))
  have hOut3 : setOut (relPow A 3) X = X := by
    have hstep2 : setOut (relPow A 2) X = X := by
      rw [show relPow A 2 = relComp A A by simp [relPow, relComp_id_left], setOut_comp, hOut1,
        hOut1]
    rw [show relPow A 3 = relComp (relPow A 2) A by rfl, setOut_comp, hstep2, hOut1]
  have hf3_zero : f3 A w X = 0 := by
    simp [f3, bRel, hOut1, hOut3]
  linarith [hf3 X hX_ne hX_proper]

/-- **Theorem M3-Blue-2 (Part 4c: Strict Sign-Inversion Corollary):**
On any nontrivial finite vertex type `V`, if `w > 0` and `f₃(X; w) > 0` for all proper nonempty
`X ⊂ V`, then EVERY global `Φ₃_w`-minimizer `H ∈ Ext_{HHA}(A)` satisfies strictly
`Φ₃_w(H) < Φ₃_w(A \ H)`. -/
theorem phi3_sign_inversion_of_global_minimizer [Nontrivial V] {A H : ReflRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v)
    (hf3 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 0 < f3 A w X)
    (hExt : IsExtHHA A H)
    (hMin : ∀ H' : ReflRel V, IsExtHHA A H' → phi3 A w H ≤ phi3 A w H') :
    phi3 A w H < phi3 A w (leftResidual A H) := by
  let R := leftResidual A H
  have hRA_ext : IsExtHHA A (relComp R A) := residualExpand_isExtHHA hExt
  have hMin_RA : phi3 A w H ≤ phi3 A w (relComp R A) := hMin (relComp R A) hRA_ext
  have hSum_pos : 0 < ∑ v : V, w v * f3 A w (row R v) := by
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    exact mul_pos (hw v) (hf3 (row R v) ⟨v, self_mem_row R v⟩
      (row_residual_ne_univ_of_f3_pos hExt hf3 v))
  have hTele := phi3_residual_sub_eq_telescoping A H w
  dsimp only at hTele
  linarith

/-- info: 'AsymTwoRelBCCT.phi3_sign_inversion_of_global_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phi3_sign_inversion_of_global_minimizer

/-- **Sign-Inversion Corollary (No-Universal-Source Formulation):**
On any nonempty finite vertex type `V` where `A` has no universal source (`∀ v, row A v ≠ univ`),
if `w > 0` and `f₃(X; w) > 0` on all proper nonempty `X`, then every global `Φ₃_w`-minimizer
`H ∈ Ext_{HHA}(A)` satisfies strictly `Φ₃_w(H) < Φ₃_w(A \ H)`. -/
theorem phi3_sign_inversion_of_no_universal_source [Nonempty V] {A H : ReflRel V} {w : V → ℝ}
    (hNoSrc : ∀ v : V, row A v ≠ Finset.univ)
    (hw : ∀ v : V, 0 < w v)
    (hf3 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 0 < f3 A w X)
    (hExt : IsExtHHA A H)
    (hMin : ∀ H' : ReflRel V, IsExtHHA A H' → phi3 A w H ≤ phi3 A w H') :
    phi3 A w H < phi3 A w (leftResidual A H) := by
  have : Nontrivial V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hnot : ∃ y : V, y ∉ row A v₀ := by
      by_contra hall
      push Not at hall
      exact hNoSrc v₀ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hnot with ⟨y, hy⟩
    exact ⟨⟨v₀, y, fun hEq => hy (hEq ▸ self_mem_row A v₀)⟩⟩
  exact phi3_sign_inversion_of_global_minimizer hw hf3 hExt hMin

/-- info: 'AsymTwoRelBCCT.phi3_sign_inversion_of_no_universal_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phi3_sign_inversion_of_no_universal_source

end Q3Weighted

end Q3TelescopingAndSignInversion

end AsymTwoRelBCCT
