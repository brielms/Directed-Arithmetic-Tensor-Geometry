import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Oriented Matroids, Minty's 3-Color Painting Lemma, & Cycle–Cut Duality

Pure-Mathlib formalization of DATG Core v7 Pillar 3 Part B:
1. Abstract finite oriented matroids via covector axioms `(V0)–(V3)`:
   conformal cocircuit decomposition, minors (`delete`, `contract`), reorientation,
   Farkas's lemma, Minty's 3-color painting lemma, and exact orthogonal biduality
   (`M.dual.dual = M`).
2. Linear-subspace oriented matroids `linearSubspaceOM` over any ordered field
   (with exact algebraic Farkas and orthogonal duality `(linearSubspaceOM W).dual =
   linearSubspaceOM (orthSubspace W)`), canonical graphic oriented matroids `graphicOM`,
   and a direct `Relation.ReflTransGen` BFS proof of Minty's painting lemma on arbitrary
   multidigraphs identifying circuits with elementary signed cycles and cocircuits with
   elementary signed cuts.
3. Exact cross-target cycle–cut unification (`Woodall` ↔ `NL` ↔ `CH`):
   canonical acyclic/totally-cyclic partition, minimal feedback-set and dijoin
   reorientation theorems, weighted Woodall–FAS duality, all-genus dart orthogonality
   on `OrientedCombMap`, exact genus-`0` duality `OM(M*) = OM(M)*`, and the exact
   Neumann–Lara ↔ Eulerian dijoin duality (`vecChi(M) ≤ 2 ↔ M* has an Eulerian dijoin`).
-/

namespace DATG.Core.OrientedMatroidsAndMinty

open scoped BigOperators

/-! ## Section 1: Signs, Covector Axioms `(V0)–(V3)`, Minty, & Exact Orthogonal Duality -/

/-- Sign values `{-1, 0, +1}` for finite oriented matroids. -/
inductive Sign : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

namespace Sign

instance : Fintype Sign where
  elems := {.neg, .zero, .pos}
  complete := fun s => by cases s <;> decide

/-- Sign negation. -/
def negOp : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

instance : Neg Sign := ⟨negOp⟩

/-- Sign multiplication. -/
def mulOp : Sign → Sign → Sign
  | .neg, .neg => .pos
  | .neg, .zero => .zero
  | .neg, .pos => .neg
  | .zero, _ => .zero
  | .pos, s => s

instance : Mul Sign := ⟨mulOp⟩

/-- Integer value of a sign in `{-1, 0, 1}`. -/
def toInt : Sign → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Sign of an integer. -/
def ofInt (z : ℤ) : Sign :=
  if 0 < z then .pos else if z < 0 then .neg else .zero

/-- Sign of an element in a linearly ordered type with zero. -/
noncomputable def ofOrdered {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] (x : 𝕜) : Sign := by
  classical
  exact if 0 < x then .pos else if x < 0 then .neg else .zero

private lemma neg_neg' (s : Sign) : -(-s) = s := by cases s <;> rfl
private lemma neg_zero' : -(Sign.zero) = Sign.zero := rfl
private lemma neg_pos' : -(Sign.pos) = Sign.neg := rfl
private lemma neg_neg_val : -(Sign.neg) = Sign.pos := rfl

private lemma mul_comm' (a b : Sign) : a * b = b * a := by
  cases a <;> cases b <;> rfl

private lemma mul_zero' (a : Sign) : a * .zero = .zero := by cases a <;> rfl
private lemma zero_mul' (a : Sign) : .zero * a = .zero := by cases a <;> rfl
private lemma pos_mul' (a : Sign) : .pos * a = a := by cases a <;> rfl
private lemma mul_pos' (a : Sign) : a * .pos = a := by cases a <;> rfl
private lemma neg_mul' (a b : Sign) : (-a) * b = -(a * b) := by
  cases a <;> cases b <;> rfl
private lemma mul_neg' (a b : Sign) : a * (-b) = -(a * b) := by
  cases a <;> cases b <;> rfl
private lemma neg_mul_neg' (a b : Sign) : (-a) * (-b) = a * b := by
  cases a <;> cases b <;> rfl

private lemma mul_self_ne_neg (a : Sign) : a * a ≠ .neg := by cases a <;> decide

private lemma neg_eq_zero_iff (a : Sign) : -a = .zero ↔ a = .zero := by
  cases a <;> decide

private lemma mul_eq_zero_iff (a b : Sign) : a * b = .zero ↔ a = .zero ∨ b = .zero := by
  cases a <;> cases b <;> decide

private lemma mul_eq_neg_iff (a b : Sign) :
    a * b = .neg ↔ (a = .pos ∧ b = .neg) ∨ (a = .neg ∧ b = .pos) := by
  cases a <;> cases b <;> decide

private lemma mul_eq_pos_iff (a b : Sign) :
    a * b = .pos ↔ (a = .pos ∧ b = .pos) ∨ (a = .neg ∧ b = .neg) := by
  cases a <;> cases b <;> decide

private lemma eq_or_neg_of_ne_zero {a b : Sign} (ha : a ≠ .zero) (hb : b ≠ .zero) :
    a = b ∨ a = -b := by
  cases a <;> cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

private lemma ne_neg_of_ne_neg_mul {a b : Sign} (ha : a ≠ .neg) (hb : b ≠ .neg) :
    a * b ≠ .neg := by
  cases a <;> cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

private lemma ofOrdered_zero {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] :
    ofOrdered (0 : 𝕜) = .zero := by
  classical
  simp [ofOrdered]

private lemma ofOrdered_pos {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] {x : 𝕜} (hx : 0 < x) :
    ofOrdered x = .pos := by
  classical
  simp [ofOrdered, hx]

private lemma ofOrdered_neg {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] {x : 𝕜} (hx : x < 0) :
    ofOrdered x = .neg := by
  classical
  have h1 : ¬ (0 < x) := not_lt.mpr (le_of_lt hx)
  simp [ofOrdered, h1, hx]

private lemma ofOrdered_eq_pos_iff {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] {x : 𝕜} :
    ofOrdered x = .pos ↔ 0 < x := by
  classical
  unfold ofOrdered
  split_ifs with h1 h2 <;> simp_all

private lemma ofOrdered_eq_neg_iff {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] {x : 𝕜} :
    ofOrdered x = .neg ↔ x < 0 := by
  classical
  unfold ofOrdered
  split_ifs with h1 h2
  · exact ⟨by simp, fun hx => absurd (lt_trans h1 hx) (lt_irrefl 0)⟩
  · simp [h2]
  · simp [h2]

private lemma ofOrdered_eq_zero_iff {𝕜 : Type*} [LinearOrder 𝕜] [Zero 𝕜] {x : 𝕜} :
    ofOrdered x = .zero ↔ x = 0 := by
  classical
  unfold ofOrdered
  split_ifs with h1 h2
  · exact ⟨by simp, fun hx => by subst hx; exact lt_irrefl 0 h1⟩
  · exact ⟨by simp, fun hx => by subst hx; exact lt_irrefl 0 h2⟩
  · exact ⟨fun _ => le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ => rfl⟩

private lemma ofOrdered_neg_arg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (x : 𝕜) : ofOrdered (-x) = -(ofOrdered x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ofOrdered_neg hx, ofOrdered_pos (neg_pos.mpr hx)]; rfl
  · rw [neg_zero, ofOrdered_zero]; rfl
  · rw [ofOrdered_pos hx, ofOrdered_neg (neg_lt_zero.mpr hx)]; rfl

private lemma ofOrdered_mul {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (x y : 𝕜) : ofOrdered (x * y) = ofOrdered x * ofOrdered y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ofOrdered_neg hx, ofOrdered_neg hy, ofOrdered_pos (mul_pos_of_neg_of_neg hx hy)]; rfl
  · rw [mul_zero, ofOrdered_zero, mul_zero']
  · rw [ofOrdered_neg hx, ofOrdered_pos hy, ofOrdered_neg (mul_neg_of_neg_of_pos hx hy)]; rfl
  · rw [zero_mul, ofOrdered_zero, zero_mul']
  · rw [zero_mul, ofOrdered_zero, zero_mul']
  · rw [zero_mul, ofOrdered_zero, zero_mul']
  · rw [ofOrdered_pos hx, ofOrdered_neg hy, ofOrdered_neg (mul_neg_of_pos_of_neg hx hy)]; rfl
  · rw [mul_zero, ofOrdered_zero, mul_zero']
  · rw [ofOrdered_pos hx, ofOrdered_pos hy, ofOrdered_pos (mul_pos hx hy)]; rfl

private lemma ofInt_eq_ofOrdered_rat (z : ℤ) :
    ofInt z = ofOrdered (z : ℚ) := by
  unfold ofInt
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h1 : ¬ (0 < z) := not_lt.mpr (le_of_lt hz)
    have hq : (z : ℚ) < 0 := by exact_mod_cast hz
    simp [h1, hz, ofOrdered_neg hq]
  · simp [ofOrdered_zero]
  · have hq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hz
    simp [hz, ofOrdered_pos hq]

end Sign

section SignVectors

variable {E : Type*}

/-- Composition `X ∘ Y` of sign vectors: takes `X e` when nonzero, else `Y e`. -/
def comp (X Y : E → Sign) : E → Sign :=
  fun e => if X e ≠ .zero then X e else Y e

/-- Support of a sign vector. -/
def supp [Fintype E] (X : E → Sign) : Finset E :=
  Finset.univ.filter fun e => X e ≠ .zero

/-- Separator set `S(X, Y) = {e | X e * Y e = -1}` of two sign vectors. -/
def sep [Fintype E] (X Y : E → Sign) : Finset E :=
  Finset.univ.filter fun e => X e * Y e = .neg

/-- Conformal relation `X ≤ Y`: every nonzero coordinate of `X` agrees with `Y`. -/
def Conformal (X Y : E → Sign) : Prop :=
  ∀ e : E, X e ≠ .zero → X e = Y e

/-- Nonnegativity of a sign vector (`X e ∈ {0, +}` everywhere). -/
def IsNonneg (X : E → Sign) : Prop :=
  ∀ e : E, X e ≠ .neg

/-- Strict positivity of a sign vector (`X e = +` everywhere). -/
def IsPos (X : E → Sign) : Prop :=
  ∀ e : E, X e = .pos

/-- Sign-vector orthogonality: either `X · Y = 0` everywhere, or `X · Y` takes both `+` and `-`. -/
def Orth (X Y : E → Sign) : Prop :=
  (∀ e : E, X e * Y e = .zero) ∨
    ((∃ e₁ : E, X e₁ * Y e₁ = .pos) ∧ (∃ e₂ : E, X e₂ * Y e₂ = .neg))

/-- Orthogonal complement `L⊥` of a set of sign vectors. -/
def orthComp (L : Set (E → Sign)) : Set (E → Sign) :=
  {Y | ∀ X ∈ L, Orth X Y}

/-- Reorientation of a sign vector by flipping signs on `A : Finset E`. -/
def reorVec [DecidableEq E] (A : Finset E) (X : E → Sign) : E → Sign :=
  fun e => if e ∈ A then -(X e) else X e

private lemma neg_vec_apply (X : E → Sign) (e : E) : (-X) e = -(X e) := rfl

private lemma neg_neg_vec (X : E → Sign) : -(-X) = X := by
  funext e; exact Sign.neg_neg' (X e)

private lemma supp_neg [Fintype E] (X : E → Sign) : supp (-X) = supp X := by
  ext e; simp [supp, Sign.neg_eq_zero_iff]

private lemma mem_supp [Fintype E] {X : E → Sign} {e : E} :
    e ∈ supp X ↔ X e ≠ .zero := by
  simp [supp]

private lemma mem_sep [Fintype E] {X Y : E → Sign} {e : E} :
    e ∈ sep X Y ↔ X e * Y e = .neg := by
  simp [sep]

private lemma supp_eq_empty_iff [Fintype E] {X : E → Sign} :
    supp X = ∅ ↔ X = fun _ => .zero := by
  constructor
  · intro h
    funext e
    by_contra hne
    have : e ∈ supp X := mem_supp.mpr hne
    rw [h] at this
    exact Finset.notMem_empty e this
  · intro h
    subst h
    ext e
    simp [supp]

private lemma conformal_refl (X : E → Sign) : Conformal X X :=
  fun _ _ => rfl

private lemma conformal_trans {X Y Z : E → Sign} (h1 : Conformal X Y) (h2 : Conformal Y Z) :
    Conformal X Z := by
  intro e hX
  have hXY := h1 e hX
  exact hXY.trans (h2 e (hXY ▸ hX))

private lemma conformal_supp_subset [Fintype E] {X Y : E → Sign} (h : Conformal X Y) :
    supp X ⊆ supp Y := by
  intro e he
  rw [mem_supp] at he ⊢
  rw [← h e he]
  exact he

private lemma conformal_isNonneg {X Y : E → Sign} (h : Conformal X Y) (hY : IsNonneg Y) :
    IsNonneg X := by
  intro e hneg
  have hne : X e ≠ .zero := by rw [hneg]; decide
  exact hY e (h e hne ▸ hneg)

private lemma orth_symm {X Y : E → Sign} (h : Orth X Y) : Orth Y X := by
  rcases h with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
  · exact Or.inl fun e => by rw [Sign.mul_comm']; exact h0 e
  · exact Or.inr ⟨⟨e₁, by rw [Sign.mul_comm']; exact h₁⟩, ⟨e₂, by rw [Sign.mul_comm']; exact h₂⟩⟩

private lemma orth_neg_left {X Y : E → Sign} (h : Orth X Y) : Orth (-X) Y := by
  rcases h with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
  · exact Or.inl fun e => by rw [neg_vec_apply, Sign.neg_mul', h0 e]; rfl
  · exact Or.inr ⟨⟨e₂, by rw [neg_vec_apply, Sign.neg_mul', h₂]; rfl⟩,
      ⟨e₁, by rw [neg_vec_apply, Sign.neg_mul', h₁]; rfl⟩⟩

private lemma orth_neg_right {X Y : E → Sign} (h : Orth X Y) : Orth X (-Y) :=
  orth_symm (orth_neg_left (orth_symm h))

private lemma not_orth_of_nonneg_prod {X Y : E → Sign}
    (hall : ∀ e, X e * Y e ≠ .neg) {e₀ : E} (hpos : X e₀ * Y e₀ = .pos) : ¬ Orth X Y := by
  intro h
  rcases h with h0 | ⟨_, ⟨e₂, h₂⟩⟩
  · have := h0 e₀; rw [hpos] at this; exact absurd this (by decide)
  · exact hall e₂ h₂

private lemma exists_pos_nonneg_of_not_orth {X Y : E → Sign} (h : ¬ Orth X Y) :
    ((∀ e, X e * Y e ≠ .neg) ∧ ∃ e₁, X e₁ * Y e₁ = .pos) ∨
      ((∀ e, (-X) e * Y e ≠ .neg) ∧ ∃ e₁, (-X) e₁ * Y e₁ = .pos) := by
  by_cases hneg : ∃ e₂, X e₂ * Y e₂ = .neg
  · right
    rcases hneg with ⟨e₂, he₂⟩
    have hnopos : ∀ e, X e * Y e ≠ .pos := by
      intro e he
      exact h (Or.inr ⟨⟨e, he⟩, ⟨e₂, he₂⟩⟩)
    refine ⟨fun e => ?_, e₂, ?_⟩
    · rw [neg_vec_apply, Sign.neg_mul']
      intro hbad
      have : X e * Y e = .pos := by
        have := congrArg Neg.neg hbad
        rw [Sign.neg_neg'] at this
        exact this
      exact hnopos e this
    · rw [neg_vec_apply, Sign.neg_mul', he₂]; rfl
  · left
    push Not at hneg
    refine ⟨hneg, ?_⟩
    by_contra hnopos
    push Not at hnopos
    apply h
    left
    intro e
    cases hval : X e * Y e with
    | neg => exact absurd hval (hneg e)
    | zero => rfl
    | pos => exact absurd hval (hnopos e)

private lemma reorVec_invol [DecidableEq E] (A : Finset E) (X : E → Sign) :
    reorVec A (reorVec A X) = X := by
  funext e
  unfold reorVec
  split_ifs
  · exact Sign.neg_neg' (X e)
  · rfl

private lemma reorVec_zero [DecidableEq E] (A : Finset E) :
    reorVec A (fun _ : E => Sign.zero) = fun _ => Sign.zero := by
  funext e
  unfold reorVec
  split_ifs <;> rfl

private lemma reorVec_neg [DecidableEq E] (A : Finset E) (X : E → Sign) :
    reorVec A (-X) = -(reorVec A X) := by
  funext e
  unfold reorVec
  simp only [neg_vec_apply]
  split_ifs <;> rfl

private lemma reorVec_comp [DecidableEq E] (A : Finset E) (X Y : E → Sign) :
    reorVec A (comp X Y) = comp (reorVec A X) (reorVec A Y) := by
  funext e
  by_cases hA : e ∈ A <;> by_cases hX : X e = .zero <;>
    simp [reorVec, comp, hA, hX, Sign.neg_eq_zero_iff]

private lemma reorVec_mul [DecidableEq E] (A : Finset E) (X Y : E → Sign) (e : E) :
    reorVec A X e * reorVec A Y e = X e * Y e := by
  unfold reorVec
  split_ifs
  · exact Sign.neg_mul_neg' (X e) (Y e)
  · rfl

private lemma sep_reorVec [Fintype E] [DecidableEq E] (A : Finset E) (X Y : E → Sign) :
    sep (reorVec A X) (reorVec A Y) = sep X Y := by
  ext e
  simp [sep, reorVec_mul]

private lemma orth_reorVec [DecidableEq E] (A : Finset E) (X Y : E → Sign) :
    Orth (reorVec A X) (reorVec A Y) ↔ Orth X Y := by
  simp [Orth, reorVec_mul]

private lemma orth_reorVec_left [DecidableEq E] (A : Finset E) (X Y : E → Sign) :
    Orth (reorVec A X) Y ↔ Orth X (reorVec A Y) := by
  rw [← orth_reorVec A X (reorVec A Y), reorVec_invol]

end SignVectors

/-- Covector axioms `(V0)–(V3)` for a finite oriented matroid on ground set `E`. -/
def IsCovectorSystem {E : Type*} [Fintype E] [DecidableEq E] (L : Set (E → Sign)) : Prop :=
  ((fun _ => Sign.zero) ∈ L) ∧
  (∀ {X}, X ∈ L → (-X) ∈ L) ∧
  (∀ {X Y}, X ∈ L → Y ∈ L → comp X Y ∈ L) ∧
  (∀ {X Y}, X ∈ L → Y ∈ L → ∀ e ∈ sep X Y,
    ∃ Z ∈ L, Z e = .zero ∧ ∀ f ∉ sep X Y, Z f = comp X Y f)

/-- A finite oriented matroid on ground set `E`, axiomatized by its covectors `(V0)–(V3)`. -/
structure OrientedMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  /-- The set of covectors `L ⊆ {-, 0, +}^E`. -/
  covectors : Set (E → Sign)
  /-- `(V0)`: the zero vector is a covector. -/
  zero_mem : (fun _ => Sign.zero) ∈ covectors
  /-- `(V1)`: covectors are closed under negation. -/
  neg_mem : ∀ {X}, X ∈ covectors → (-X) ∈ covectors
  /-- `(V2)`: covectors are closed under composition. -/
  comp_mem : ∀ {X Y}, X ∈ covectors → Y ∈ covectors → comp X Y ∈ covectors
  /-- `(V3)`: strong covector elimination. -/
  elim : ∀ {X Y}, X ∈ covectors → Y ∈ covectors → ∀ e ∈ sep X Y,
    ∃ Z ∈ covectors, Z e = .zero ∧ ∀ f ∉ sep X Y, Z f = comp X Y f

/-- Extensionality for finite oriented matroids: equality of covector sets. -/
@[ext]
theorem OrientedMatroid.ext {E : Type*} [Fintype E] [DecidableEq E]
    {M₁ M₂ : OrientedMatroid E} (h : M₁.covectors = M₂.covectors) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [OrientedMatroid.mk.injEq]; exact h

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.OrientedMatroid.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OrientedMatroid.ext

section OMAxiomsAndMinors

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Cocircuit of `M`: support-minimal nonzero covector. -/
def IsCocircuit (M : OrientedMatroid E) (D : E → Sign) : Prop :=
  D ∈ M.covectors ∧ (D ≠ fun _ => .zero) ∧
    ∀ W ∈ M.covectors, W ≠ (fun _ => .zero) → supp W ⊆ supp D → supp W = supp D

/-- Circuit of `M`: support-minimal nonzero vector in `M.covectors⊥`. -/
def IsCircuit (M : OrientedMatroid E) (C : E → Sign) : Prop :=
  C ∈ orthComp M.covectors ∧ (C ≠ fun _ => .zero) ∧
    ∀ W ∈ orthComp M.covectors, W ≠ (fun _ => .zero) → supp W ⊆ supp C → supp W = supp C

/-- Covector set obtained by reorienting `M` on `A : Finset E`. -/
def reorientCovectors (L : Set (E → Sign)) (A : Finset E) : Set (E → Sign) :=
  {X | reorVec A X ∈ L}

/-- Covector set obtained by deleting a subset `S : Finset E`. -/
def deleteCovectors (L : Set (E → Sign)) (S : Finset E) : Set ({e : E // e ∉ S} → Sign) :=
  {X | ∃ W ∈ L, ∀ e : {e : E // e ∉ S}, X e = W e.1}

/-- Covector set obtained by contracting a subset `S : Finset E`. -/
def contractCovectors (L : Set (E → Sign)) (S : Finset E) : Set ({e : E // e ∉ S} → Sign) :=
  {X | ∃ W ∈ L, (∀ s ∈ S, W s = .zero) ∧ ∀ e : {e : E // e ∉ S}, X e = W e.1}

/-- Reorientation preserves the oriented matroid covector axioms `(V0)–(V3)`. -/
theorem om_reorient_is_om (M : OrientedMatroid E) (A : Finset E) :
    IsCovectorSystem (reorientCovectors M.covectors A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change reorVec A (fun _ => Sign.zero) ∈ M.covectors
    rw [reorVec_zero]; exact M.zero_mem
  · intro X hX
    change reorVec A (-X) ∈ M.covectors
    rw [reorVec_neg]; exact M.neg_mem hX
  · intro X Y hX hY
    change reorVec A (comp X Y) ∈ M.covectors
    rw [reorVec_comp]; exact M.comp_mem hX hY
  · intro X Y hX hY e he
    have he' : e ∈ sep (reorVec A X) (reorVec A Y) := by
      rw [sep_reorVec]; exact he
    obtain ⟨Z, hZ, hZe, hZf⟩ := M.elim hX hY e he'
    refine ⟨reorVec A Z, ?_, ?_, ?_⟩
    · change reorVec A (reorVec A Z) ∈ M.covectors
      rw [reorVec_invol]; exact hZ
    · unfold reorVec; rw [hZe]; split_ifs <;> rfl
    · intro f hf
      have hf' : f ∉ sep (reorVec A X) (reorVec A Y) := by
        rw [sep_reorVec]; exact hf
      have hZfeq := hZf f hf'
      have hstep : reorVec A Z f = reorVec A (comp (reorVec A X) (reorVec A Y)) f := by
        simp only [reorVec, hZfeq]
      rw [hstep, reorVec_comp, reorVec_invol, reorVec_invol]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_reorient_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_reorient_is_om

/-- Reoriented oriented matroid `M.reorient A`. -/
def OrientedMatroid.reorient (M : OrientedMatroid E) (A : Finset E) : OrientedMatroid E :=
  let h := om_reorient_is_om M A
  ⟨reorientCovectors M.covectors A, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Deletion of a subset `S : Finset E` preserves the covector axioms `(V0)–(V3)`. -/
theorem om_delete_is_om (M : OrientedMatroid E) (S : Finset E) :
    IsCovectorSystem (deleteCovectors M.covectors S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => .zero, M.zero_mem, fun _ => rfl⟩
  · rintro X ⟨W, hW, hXW⟩
    exact ⟨-W, M.neg_mem hW, fun e => by simp [hXW e]⟩
  · rintro X Y ⟨W₁, hW₁, h₁⟩ ⟨W₂, hW₂, h₂⟩
    exact ⟨comp W₁ W₂, M.comp_mem hW₁ hW₂, fun e => by simp [comp, h₁ e, h₂ e]⟩
  · rintro X Y ⟨W₁, hW₁, h₁⟩ ⟨W₂, hW₂, h₂⟩ e he
    have he' : e.1 ∈ sep W₁ W₂ := by
      rw [mem_sep] at he ⊢
      rw [← h₁ e, ← h₂ e]; exact he
    obtain ⟨Z, hZ, hZe, hZf⟩ := M.elim hW₁ hW₂ e.1 he'
    refine ⟨fun x => Z x.1, ⟨Z, hZ, fun _ => rfl⟩, hZe, fun f hf => ?_⟩
    have hf' : f.1 ∉ sep W₁ W₂ := by
      intro hmem
      apply hf
      rw [mem_sep] at hmem ⊢
      rw [h₁ f, h₂ f]; exact hmem
    dsimp only
    rw [hZf f.1 hf']
    simp [comp, h₁ f, h₂ f]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_delete_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_delete_is_om

/-- Deletion minor `M \ S` on `{e : E // e ∉ S}`. -/
def OrientedMatroid.delete (M : OrientedMatroid E) (S : Finset E) :
    OrientedMatroid {e : E // e ∉ S} :=
  let h := om_delete_is_om M S
  ⟨deleteCovectors M.covectors S, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Contraction of a subset `S : Finset E` preserves the covector axioms `(V0)–(V3)`. -/
theorem om_contract_is_om (M : OrientedMatroid E) (S : Finset E) :
    IsCovectorSystem (contractCovectors M.covectors S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => .zero, M.zero_mem, fun _ _ => rfl, fun _ => rfl⟩
  · rintro X ⟨W, hW, hWS, hXW⟩
    refine ⟨-W, M.neg_mem hW, fun s hs => ?_, fun e => by simp [hXW e]⟩
    rw [neg_vec_apply, hWS s hs]; rfl
  · rintro X Y ⟨W₁, hW₁, h₁S, h₁⟩ ⟨W₂, hW₂, h₂S, h₂⟩
    refine ⟨comp W₁ W₂, M.comp_mem hW₁ hW₂, fun s hs => ?_, fun e => by simp [comp, h₁ e, h₂ e]⟩
    simp [comp, h₁S s hs, h₂S s hs]
  · rintro X Y ⟨W₁, hW₁, h₁S, h₁⟩ ⟨W₂, hW₂, h₂S, h₂⟩ e he
    have he' : e.1 ∈ sep W₁ W₂ := by
      rw [mem_sep] at he ⊢
      rw [← h₁ e, ← h₂ e]; exact he
    obtain ⟨Z, hZ, hZe, hZf⟩ := M.elim hW₁ hW₂ e.1 he'
    refine ⟨fun x => Z x.1, ⟨Z, hZ, fun s hs => ?_, fun _ => rfl⟩, hZe, fun f hf => ?_⟩
    · have hsnot : s ∉ sep W₁ W₂ := by
        rw [mem_sep, h₁S s hs, Sign.zero_mul']; decide
      rw [hZf s hsnot]; simp [comp, h₁S s hs, h₂S s hs]
    · have hf' : f.1 ∉ sep W₁ W₂ := by
        intro hmem
        apply hf
        rw [mem_sep] at hmem ⊢
        rw [h₁ f, h₂ f]; exact hmem
      dsimp only
      rw [hZf f.1 hf']; simp [comp, h₁ f, h₂ f]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_contract_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_contract_is_om

/-- Contraction minor `M / S` on `{e : E // e ∉ S}`. -/
def OrientedMatroid.contract (M : OrientedMatroid E) (S : Finset E) :
    OrientedMatroid {e : E // e ∉ S} :=
  let h := om_contract_is_om M S
  ⟨contractCovectors M.covectors S, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Conformal decomposition into elementary cocircuits: every nonzero coordinate of a covector
`X` is achieved by a cocircuit `D` conformal to `X`. -/
theorem conformal_cocircuit_of_covector (M : OrientedMatroid E) {X : E → Sign}
    (hX : X ∈ M.covectors) {e₀ : E} (he₀ : X e₀ ≠ .zero) :
    ∃ D : E → Sign, IsCocircuit M D ∧ Conformal D X ∧ D e₀ = X e₀ := by
  classical
  suffices ∀ n : ℕ, ∀ X : E → Sign, (supp X).card = n → X ∈ M.covectors → X e₀ ≠ .zero →
      ∃ D : E → Sign, IsCocircuit M D ∧ Conformal D X ∧ D e₀ = X e₀ from
    this (supp X).card X rfl hX he₀
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hX hXe₀
    by_cases hcoc : IsCocircuit M X
    · exact ⟨X, hcoc, conformal_refl X, rfl⟩
    · have hXne : X ≠ fun _ => .zero := fun h => hXe₀ (by rw [h])
      have hexW : ∃ W ∈ M.covectors, W ≠ (fun _ => .zero) ∧ supp W ⊂ supp X := by
        unfold IsCocircuit at hcoc
        push Not at hcoc
        obtain ⟨W, hW, hWne, hWsub, hWneq⟩ := hcoc hX hXne
        exact ⟨W, hW, hWne, Finset.ssubset_iff_subset_ne.mpr ⟨hWsub, hWneq⟩⟩
      obtain ⟨W, hW, hWne, hWssub⟩ := hexW
      have hexZ₀ : ∃ Z ∈ M.covectors, supp Z ⊂ supp X ∧ Z e₀ = X e₀ := by
        by_cases hWe₀ : W e₀ ≠ .zero
        · rcases Sign.eq_or_neg_of_ne_zero hWe₀ hXe₀ with heq | hneg
          · exact ⟨W, hW, hWssub, heq⟩
          · refine ⟨-W, M.neg_mem hW, ?_, ?_⟩
            · rw [supp_neg]; exact hWssub
            · rw [neg_vec_apply, hneg, Sign.neg_neg']
        · push Not at hWe₀
          have hWsupp_ne : (supp W).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
            exact hWne hempty
          obtain ⟨f, hfW⟩ := hWsupp_ne
          have hfX : f ∈ supp X := hWssub.1 hfW
          have hWf : W f ≠ .zero := mem_supp.mp hfW
          have hXf : X f ≠ .zero := mem_supp.mp hfX
          have hexW' : ∃ W' ∈ M.covectors, supp W' ⊂ supp X ∧ W' e₀ = .zero ∧ f ∈ sep X W' := by
            rcases Sign.eq_or_neg_of_ne_zero hXf hWf with heq | hneg
            · refine ⟨-W, M.neg_mem hW, ?_, ?_, ?_⟩
              · rw [supp_neg]; exact hWssub
              · rw [neg_vec_apply, hWe₀]; rfl
              · rw [mem_sep, neg_vec_apply, ← heq]
                cases hXv : X f with
                | neg => rfl
                | zero => exact absurd hXv hXf
                | pos => rfl
            · refine ⟨W, hW, hWssub, hWe₀, ?_⟩
              rw [mem_sep, hneg]
              cases hWv : W f with
              | neg => rfl
              | zero => exact absurd hWv hWf
              | pos => rfl
          obtain ⟨W', hW', hW'ssub, hW'e₀, hfsep⟩ := hexW'
          obtain ⟨Z₀, hZ₀, hZ₀f, hZ₀eq⟩ := M.elim hX hW' f hfsep
          refine ⟨Z₀, hZ₀, ?_, ?_⟩
          · rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun h hh => ?_, fun heq => ?_⟩
            · by_contra hhX
              have hXh : X h = .zero := by
                by_contra hne; exact hhX (mem_supp.mpr hne)
              have hWh : W' h = .zero := by
                by_contra hne; exact hhX (hW'ssub.1 (mem_supp.mpr hne))
              have hnotsep : h ∉ sep X W' := by
                rw [mem_sep, hXh, Sign.zero_mul']; decide
              have hZ₀h := hZ₀eq h hnotsep
              simp only [comp, hXh, hWh, ne_eq, not_true_eq_false, ↓reduceIte] at hZ₀h
              exact mem_supp.mp hh hZ₀h
            · have : f ∈ supp Z₀ := heq ▸ hfX
              exact mem_supp.mp this hZ₀f
          · have he₀not : e₀ ∉ sep X W' := by
              rw [mem_sep, hW'e₀, Sign.mul_zero']; decide
            rw [hZ₀eq e₀ he₀not]
            simp [comp, hXe₀]
      have hexk : ∃ k : ℕ, ∃ Z ∈ M.covectors,
          supp Z ⊂ supp X ∧ Z e₀ = X e₀ ∧ (sep X Z).card = k := by
        obtain ⟨Z₀, hZ₀, hsub, heq⟩ := hexZ₀
        exact ⟨(sep X Z₀).card, Z₀, hZ₀, hsub, heq, rfl⟩
      let kmin := Nat.find hexk
      obtain ⟨Z, hZ, hZssub, hZe₀, hZsep_card⟩ := Nat.find_spec hexk
      have hsep_empty : sep X Z = ∅ := by
        by_contra hne
        obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨Z', hZ', hZ'g, hZ'eq⟩ := M.elim hX hZ g hg
        have hgX : g ∈ supp X := by
          rw [mem_sep] at hg
          rw [mem_supp]
          intro hXg; rw [hXg, Sign.zero_mul'] at hg; exact absurd hg (by decide)
        have hZ'sub : supp Z' ⊂ supp X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun h hh => ?_, fun heq => ?_⟩
          · by_contra hhX
            have hXh : X h = .zero := by
              by_contra h0; exact hhX (mem_supp.mpr h0)
            have hZh : Z h = .zero := by
              by_contra h0; exact hhX (hZssub.1 (mem_supp.mpr h0))
            have hnot : h ∉ sep X Z := by
              rw [mem_sep, hXh, Sign.zero_mul']; decide
            have hZ'h := hZ'eq h hnot
            simp only [comp, hXh, hZh, ne_eq, not_true_eq_false, ↓reduceIte] at hZ'h
            exact mem_supp.mp hh hZ'h
          · exact mem_supp.mp (heq ▸ hgX) hZ'g
        have hZ'e₀ : Z' e₀ = X e₀ := by
          have he₀not : e₀ ∉ sep X Z := by
            rw [mem_sep, hZe₀]; exact Sign.mul_self_ne_neg (X e₀)
          rw [hZ'eq e₀ he₀not]; simp [comp, hXe₀]
        have hZ'sep_sub : sep X Z' ⊆ (sep X Z).erase g := by
          intro h hh
          rw [Finset.mem_erase]
          refine ⟨fun hhg => ?_, ?_⟩
          · subst hhg
            rw [mem_sep, hZ'g, Sign.mul_zero'] at hh
            exact absurd hh (by decide)
          · by_contra hnot
            have hZ'h := hZ'eq h hnot
            have hcompX : comp X Z h = X h := by
              unfold comp
              split_ifs with hXh
              · rfl
              · push Not at hXh
                by_contra hZh
                have : h ∈ supp X := hZssub.1 (mem_supp.mpr (hXh ▸ hZh))
                exact mem_supp.mp this hXh
            rw [hcompX] at hZ'h
            rw [mem_sep, hZ'h] at hh
            exact Sign.mul_self_ne_neg (X h) hh
        have hlt : (sep X Z').card < kmin := by
          dsimp only [kmin]
          rw [← hZsep_card]
          exact lt_of_le_of_lt (Finset.card_le_card hZ'sep_sub) (Finset.card_erase_lt_of_mem hg)
        exact Nat.find_min hexk hlt ⟨Z', hZ', hZ'sub, hZ'e₀, rfl⟩
      have hconfZX : Conformal Z X := by
        intro h hZh
        have hXh : X h ≠ .zero := mem_supp.mp (hZssub.1 (mem_supp.mpr hZh))
        rcases Sign.eq_or_neg_of_ne_zero hZh hXh with heq | hneg
        · exact heq
        · exfalso
          have hmem : h ∈ sep X Z := by
            rw [mem_sep, hneg]
            cases hXv : X h with
            | neg => rfl
            | zero => exact absurd hXv hXh
            | pos => rfl
          rw [hsep_empty] at hmem
          exact Finset.notMem_empty h hmem
      have hZcard : (supp Z).card < n := by
        rw [← hcard]; exact Finset.card_lt_card hZssub
      obtain ⟨D, hDcoc, hDconf, hDe₀⟩ := ih (supp Z).card hZcard Z rfl hZ (hZe₀ ▸ hXe₀)
      exact ⟨D, hDcoc, conformal_trans hDconf hconfZX, hDe₀.trans hZe₀⟩

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.conformal_cocircuit_of_covector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_cocircuit_of_covector

/-- Two cocircuits with identical support are equal or negatives of each other. -/
theorem cocircuit_eq_or_neg_of_supp_eq (M : OrientedMatroid E) {D₁ D₂ : E → Sign}
    (h₁ : IsCocircuit M D₁) (h₂ : IsCocircuit M D₂) (hsupp : supp D₁ = supp D₂) :
    D₁ = D₂ ∨ D₁ = -D₂ := by
  have hne : (supp D₁).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
    exact h₁.2.1 hempty
  obtain ⟨e₀, he₀⟩ := hne
  have h1e₀ : D₁ e₀ ≠ .zero := mem_supp.mp he₀
  have h2e₀ : D₂ e₀ ≠ .zero := mem_supp.mp (hsupp ▸ he₀)
  suffices ∀ A B : E → Sign, IsCocircuit M A → IsCocircuit M B →
      supp A = supp B → A e₀ ≠ .zero → A e₀ = B e₀ → A = B by
    rcases Sign.eq_or_neg_of_ne_zero h1e₀ h2e₀ with heq | hneg
    · exact Or.inl (this D₁ D₂ h₁ h₂ hsupp h1e₀ heq)
    · refine Or.inr (this D₁ (-D₂) h₁ ?_ ?_ h1e₀ hneg)
      · refine ⟨M.neg_mem h₂.1, ?_, fun W hW hWne hsub => ?_⟩
        · intro h0; apply h₂.2.1
          rw [← neg_neg_vec D₂, h0]; funext _; rfl
        · rw [supp_neg] at hsub ⊢; exact h₂.2.2 W hW hWne hsub
      · rw [supp_neg]; exact hsupp
  intro A B hA hB hAB hAe₀ hABe₀
  by_contra hneq
  have hexsep : (sep A B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hneq
    funext e
    by_cases hAe : A e = .zero
    · have hBe : B e = .zero := by
        by_contra hneB
        have : e ∈ supp A := hAB ▸ mem_supp.mpr hneB
        exact mem_supp.mp this hAe
      rw [hAe, hBe]
    · have hBe : B e ≠ .zero := mem_supp.mp (hAB ▸ mem_supp.mpr hAe)
      rcases Sign.eq_or_neg_of_ne_zero hAe hBe with heq | hneg
      · exact heq
      · exfalso
        have : e ∈ sep A B := by
          rw [mem_sep, hneg]
          cases hBv : B e with
          | neg => rfl
          | zero => exact absurd hBv hBe
          | pos => rfl
        rw [hempty] at this
        exact Finset.notMem_empty e this
  obtain ⟨g, hg⟩ := hexsep
  obtain ⟨Z, hZ, hZg, hZeq⟩ := M.elim hA.1 hB.1 g hg
  have he₀not : e₀ ∉ sep A B := by
    rw [mem_sep, hABe₀]; exact Sign.mul_self_ne_neg (B e₀)
  have hZe₀ : Z e₀ ≠ .zero := by
    rw [hZeq e₀ he₀not]
    simp [comp, hAe₀]
  have hZne : Z ≠ fun _ => .zero := fun h0 => hZe₀ (by rw [h0])
  have hZsub : supp Z ⊆ supp A := by
    intro h hh
    by_contra hhA
    have hAh : A h = .zero := by by_contra h0; exact hhA (mem_supp.mpr h0)
    have hBh : B h = .zero := by by_contra h0; exact hhA (hAB ▸ mem_supp.mpr h0)
    have hnot : h ∉ sep A B := by rw [mem_sep, hAh, Sign.zero_mul']; decide
    have hZh := hZeq h hnot
    simp only [comp, hAh, hBh, ne_eq, not_true_eq_false, ↓reduceIte] at hZh
    exact mem_supp.mp hh hZh
  have hZeqA := hA.2.2 Z hZ hZne hZsub
  have hgA : g ∈ supp A := by
    rw [mem_sep] at hg; rw [mem_supp]
    intro h0; rw [h0, Sign.zero_mul'] at hg; exact absurd hg (by decide)
  exact mem_supp.mp (hZeqA ▸ hgA) hZg

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.cocircuit_eq_or_neg_of_supp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cocircuit_eq_or_neg_of_supp_eq

/-- Oriented matroid Farkas lemma (raw form, prior to duality): for every `e₀ : E`,
either there is a nonnegative covector positive at `e₀`, or a nonnegative orthogonal vector
positive at `e₀`. -/
private lemma om_farkas_raw.{u} :
    ∀ n : ℕ, ∀ {E : Type u} [Fintype E] [DecidableEq E], Fintype.card E = n →
      ∀ (M : OrientedMatroid E) (e₀ : E),
        (∃ X ∈ M.covectors, X e₀ = .pos ∧ IsNonneg X) ∨
        (∃ Y ∈ orthComp M.covectors, Y e₀ = .pos ∧ IsNonneg Y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ hcard M e₀
    by_cases hother : ∃ f : E, f ≠ e₀
    · obtain ⟨f, hf⟩ := hother
      let E' := {e : E // e ∉ ({f} : Finset E)}
      have hcard' : Fintype.card E' < n := by
        rw [← hcard]
        have h1 : Fintype.card E' = Fintype.card E - 1 := by
          simp only [E', Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]
        have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
        omega
      let e₀' : E' := ⟨e₀, by simp [hf.symm]⟩
      rcases ih (Fintype.card E') hcard' rfl (M.delete {f}) e₀' with
        ⟨X₁', hX₁', hX₁'e₀, hX₁'nn⟩ | ⟨Y', hY', hY'e₀, hY'nn⟩
      · obtain ⟨X₁, hX₁, hX₁eq⟩ := hX₁'
        have hX₁e₀ : X₁ e₀ = .pos := by
          have := hX₁eq e₀'; exact this.symm.trans hX₁'e₀
        by_cases hX₁f : X₁ f ≠ .neg
        · left
          refine ⟨X₁, hX₁, hX₁e₀, fun e => ?_⟩
          by_cases hef : e = f
          · subst hef; exact hX₁f
          · have he' : e ∉ ({f} : Finset E) := by simp [hef]
            rw [← hX₁eq ⟨e, he'⟩]; exact hX₁'nn ⟨e, he'⟩
        · push Not at hX₁f
          rcases ih (Fintype.card E') hcard' rfl (M.contract {f}) e₀' with
            ⟨X₂', hX₂', hX₂'e₀, hX₂'nn⟩ | ⟨Y', hY', hY'e₀, hY'nn⟩
          · left
            obtain ⟨X₂, hX₂, hX₂f, hX₂eq⟩ := hX₂'
            refine ⟨X₂, hX₂, (hX₂eq e₀').symm.trans hX₂'e₀, fun e => ?_⟩
            by_cases hef : e = f
            · subst hef; rw [hX₂f e (Finset.mem_singleton_self e)]; decide
            · have he' : e ∉ ({f} : Finset E) := by simp [hef]
              rw [← hX₂eq ⟨e, he'⟩]; exact hX₂'nn ⟨e, he'⟩
          · right
            let Y : E → Sign := fun e =>
              if h : e = f then .pos else Y' ⟨e, by simp [h]⟩
            refine ⟨Y, ?_, ?_, ?_⟩
            · intro W hW
              by_contra hnot
              have hexW' : ∃ W' ∈ M.covectors,
                  (∀ e, W' e * Y e ≠ .neg) ∧ ∃ e₁, W' e₁ * Y e₁ = .pos := by
                rcases exists_pos_nonneg_of_not_orth hnot with h1 | h2
                · exact ⟨W, hW, h1⟩
                · exact ⟨-W, M.neg_mem hW, h2⟩
              obtain ⟨W', hW', hW'nn, e₁, he₁⟩ := hexW'
              have hW'f_ne : W' f ≠ .zero := by
                intro hzf
                have hW'con : (fun x : E' => W' x.1) ∈ (M.contract {f}).covectors :=
                  ⟨W', hW', fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hzf,
                    fun _ => rfl⟩
                have he₁ne : e₁ ≠ f := by
                  intro h; subst h; rw [hzf, Sign.zero_mul'] at he₁; exact absurd he₁ (by decide)
                have horth := hY' (fun x : E' => W' x.1) hW'con
                apply not_orth_of_nonneg_prod (X := fun x : E' => W' x.1) (Y := Y')
                  (e₀ := ⟨e₁, by simp [he₁ne]⟩) _ _ horth
                · intro x
                  have hxne : x.1 ≠ f := by simpa using x.2
                  have := hW'nn x.1
                  simpa [Y, hxne] using this
                · simpa [Y, he₁ne] using he₁
              have hW'f_pos : W' f = .pos := by
                have hfnn := hW'nn f
                simp only [Y, ↓reduceDIte, Sign.mul_pos'] at hfnn
                cases hval : W' f with
                | neg => exact absurd hval hfnn
                | zero => exact absurd hval hW'f_ne
                | pos => rfl
              have hfsep : f ∈ sep X₁ W' := by
                rw [mem_sep, hX₁f, hW'f_pos]; rfl
              obtain ⟨Z, hZ, hZf, hZeq⟩ := M.elim hX₁ hW' f hfsep
              have hZcon : (fun x : E' => Z x.1) ∈ (M.contract {f}).covectors :=
                ⟨Z, hZ, fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hZf, fun _ => rfl⟩
              have horth := hY' (fun x : E' => Z x.1) hZcon
              apply not_orth_of_nonneg_prod (X := fun x : E' => Z x.1) (Y := Y')
                (e₀ := e₀') _ _ horth
              · intro x
                cases hYx : Y' x with
                | neg => exact absurd hYx (hY'nn x)
                | zero => rw [Sign.mul_zero']; decide
                | pos =>
                  have hxne : x.1 ≠ f := by simpa using x.2
                  have hX₁x : X₁ x.1 ≠ .neg := by
                    rw [← hX₁eq x]; exact hX₁'nn x
                  have hW'x : W' x.1 ≠ .neg := by
                    have := hW'nn x.1
                    simpa [Y, hxne, hYx, Sign.mul_pos'] using this
                  have hxnot : x.1 ∉ sep X₁ W' := by
                    rw [mem_sep]; exact Sign.ne_neg_of_ne_neg_mul hX₁x hW'x
                  rw [hZeq x.1 hxnot, Sign.mul_pos']
                  unfold comp
                  split_ifs <;> assumption
              · have hX₁e₀' : X₁ e₀'.1 = .pos := hX₁e₀
                have hW'e₀' : W' e₀'.1 ≠ .neg := by
                  have hnn0 := hW'nn e₀
                  simp only [Y, hf.symm, ↓reduceDIte] at hnn0
                  have heq0 : Y' ⟨e₀, by simp [hf.symm]⟩ = .pos := hY'e₀
                  rw [heq0, Sign.mul_pos'] at hnn0
                  exact hnn0
                have he₀not : e₀'.1 ∉ sep X₁ W' := by
                  rw [mem_sep, hX₁e₀', Sign.pos_mul']; exact hW'e₀'
                rw [hZeq e₀'.1 he₀not, hY'e₀, Sign.mul_pos']
                simp [comp, hX₁e₀']
            · simp only [Y, hf.symm, ↓reduceDIte]; exact hY'e₀
            · intro e
              by_cases hef : e = f
              · simp [Y, hef]
              · simp only [Y, hef, ↓reduceDIte]; exact hY'nn ⟨e, by simp [hef]⟩
      · right
        let Y : E → Sign := fun e =>
          if h : e = f then .zero else Y' ⟨e, by simp [h]⟩
        refine ⟨Y, ?_, ?_, ?_⟩
        · intro W hW
          have hWdel : (fun x : E' => W x.1) ∈ (M.delete {f}).covectors :=
            ⟨W, hW, fun _ => rfl⟩
          rcases hY' (fun x : E' => W x.1) hWdel with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
          · left; intro e
            by_cases hef : e = f
            · simp [Y, hef, Sign.mul_zero']
            · simpa [Y, hef] using h0 ⟨e, by simp [hef]⟩
          · right
            have h1ne : e₁.1 ≠ f := by simpa using e₁.2
            have h2ne : e₂.1 ≠ f := by simpa using e₂.2
            exact ⟨⟨e₁.1, by simpa [Y, h1ne] using h₁⟩, ⟨e₂.1, by simpa [Y, h2ne] using h₂⟩⟩
        · simp only [Y, hf.symm, ↓reduceDIte]; exact hY'e₀
        · intro e
          by_cases hef : e = f
          · simp [Y, hef]
          · simp only [Y, hef, ↓reduceDIte]; exact hY'nn ⟨e, by simp [hef]⟩
    · push Not at hother
      by_cases hpos : (fun _ : E => Sign.pos) ∈ M.covectors
      · left; exact ⟨fun _ => .pos, hpos, rfl, fun _ => (by decide : Sign.pos ≠ Sign.neg)⟩
      · right
        refine ⟨fun _ => .pos, ?_, rfl, fun _ => (by decide : Sign.pos ≠ Sign.neg)⟩
        intro X hX
        left
        intro e
        have hXe : X e = .zero := by
          cases hval : X e with
          | zero => rfl
          | pos =>
            exfalso; apply hpos
            have hEq : X = fun _ => Sign.pos := by
              funext x; rw [hother x, ← hother e]; exact hval
            exact hEq ▸ hX
          | neg =>
            exfalso; apply hpos
            have hEq : -X = fun _ => Sign.pos := by
              funext x; rw [neg_vec_apply, hother x, ← hother e, hval]; rfl
            exact hEq ▸ M.neg_mem hX
        rw [hXe, Sign.zero_mul']

/-- Oriented matroid Farkas lemma: for every `e₀ : E`, exactly one of a nonnegative covector
positive at `e₀` or a nonnegative orthogonal vector positive at `e₀` exists. -/
theorem om_farkas_lemma (M : OrientedMatroid E) (e₀ : E) :
    Xor (∃ X ∈ M.covectors, X e₀ = .pos ∧ IsNonneg X)
      (∃ Y ∈ orthComp M.covectors, Y e₀ = .pos ∧ IsNonneg Y) := by
  have hexcl : ¬ ((∃ X ∈ M.covectors, X e₀ = .pos ∧ IsNonneg X) ∧
      (∃ Y ∈ orthComp M.covectors, Y e₀ = .pos ∧ IsNonneg Y)) := by
    rintro ⟨⟨X, hX, hXe₀, hXnn⟩, ⟨Y, hY, hYe₀, hYnn⟩⟩
    exact not_orth_of_nonneg_prod (fun e => Sign.ne_neg_of_ne_neg_mul (hXnn e) (hYnn e))
      (by rw [hXe₀, hYe₀]; rfl) (hY X hX)
  rcases om_farkas_raw (Fintype.card E) rfl M e₀ with hL | hR
  · exact Or.inl ⟨hL, fun hR => hexcl ⟨hL, hR⟩⟩
  · exact Or.inr ⟨hR, fun hL => hexcl ⟨hL, hR⟩⟩

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_farkas_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_farkas_lemma

/-- Minty's 3-color painting lemma (raw vector form with `B = ∅`, generalizing `M`). -/
private lemma om_minty_raw_no_B :
    ∀ k : ℕ, ∀ (M : OrientedMatroid E) (R G : Finset E),
      G.card = k → Disjoint R G → R ∪ G = Finset.univ →
      ∀ e₀ ∈ R,
        (∃ X ∈ M.covectors, X e₀ = .pos ∧ (∀ g ∈ G, X g = .zero) ∧ (∀ r ∈ R, X r ≠ .neg)) ∨
        (∃ Y ∈ orthComp M.covectors, Y e₀ = .pos ∧ (∀ r ∈ R, Y r ≠ .neg)) := by
  intro k
  induction k with
  | zero =>
    intro M R G hcard _ huniv e₀ _
    have hG : G = ∅ := Finset.card_eq_zero.mp hcard
    rcases om_farkas_raw (Fintype.card E) rfl M e₀ with ⟨X, hX, he₀, hnn⟩ | ⟨Y, hY, he₀, hnn⟩
    · left; exact ⟨X, hX, he₀, fun g hg => by simp [hG] at hg, fun r _ => hnn r⟩
    · right; exact ⟨Y, hY, he₀, fun r _ => hnn r⟩
  | succ k ih =>
    intro M R G hcard hdisj huniv e₀ he₀
    have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g, hg⟩ := hGne
    have hge₀ : g ≠ e₀ := fun h => Finset.disjoint_left.mp hdisj he₀ (h ▸ hg)
    let R₁ := insert g R
    let G₁ := G.erase g
    have hcard₁ : G₁.card = k := by
      rw [Finset.card_erase_of_mem hg, hcard]; omega
    have hdisj₁ : Disjoint R₁ G₁ := by
      rw [Finset.disjoint_left]
      intro x hxR₁ hxG₁
      rcases Finset.mem_insert.mp hxR₁ with rfl | hxR
      · exact (Finset.mem_erase.mp hxG₁).1 rfl
      · exact Finset.disjoint_left.mp hdisj hxR (Finset.mem_erase.mp hxG₁).2
    have huniv₁ : R₁ ∪ G₁ = Finset.univ := by
      ext x
      simp only [R₁, G₁, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        iff_true]
      by_cases hxg : x = g
      · exact Or.inl (Or.inl hxg)
      · have hx : x ∈ R ∪ G := by rw [huniv]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hx with hxR | hxG
        · exact Or.inl (Or.inr hxR)
        · exact Or.inr ⟨hxg, hxG⟩
    have he₀₁ : e₀ ∈ R₁ := Finset.mem_insert_of_mem he₀
    rcases ih M R₁ G₁ hcard₁ hdisj₁ huniv₁ e₀ he₀₁ with
      ⟨Xpos, hXpos, hXpose₀, hXposG₁, hXposR₁⟩ | ⟨Y, hY, hYe₀, hYR₁⟩
    · rcases ih (M.reorient {g}) R₁ G₁ hcard₁ hdisj₁ huniv₁ e₀ he₀₁ with
        ⟨Xneg', hXneg', hXneg'e₀, hXneg'G₁, hXneg'R₁⟩ | ⟨Y', hY', hY'e₀, hY'R₁⟩
      · let Xneg := reorVec {g} Xneg'
        have hXneg : Xneg ∈ M.covectors := hXneg'
        have hXnege₀ : Xneg e₀ = .pos := by
          simp [Xneg, reorVec, hge₀.symm, hXneg'e₀]
        have hXnegG₁ : ∀ h ∈ G₁, Xneg h = .zero := by
          intro h hh
          have hne : h ≠ g := (Finset.mem_erase.mp hh).1
          simp [Xneg, reorVec, hne, hXneg'G₁ h hh]
        have hXnegR : ∀ r ∈ R, Xneg r ≠ .neg := by
          intro r hr
          have hne : r ≠ g := fun h => Finset.disjoint_left.mp hdisj hr (h ▸ hg)
          simpa [Xneg, reorVec, hne] using hXneg'R₁ r (Finset.mem_insert_of_mem hr)
        have hXposg : Xpos g ≠ .neg := hXposR₁ g (Finset.mem_insert_self g R)
        have hXnegg : Xneg g ≠ .pos := by
          have h' : Xneg' g ≠ .neg := hXneg'R₁ g (Finset.mem_insert_self g R)
          simp only [Xneg, reorVec, Finset.mem_singleton, ↓reduceIte]
          cases hval : Xneg' g with
          | neg => exact absurd hval h'
          | zero => decide
          | pos => decide
        by_cases h1 : Xpos g = .zero
        · left
          refine ⟨Xpos, hXpos, hXpose₀, fun h hh => ?_,
            fun r hr => hXposR₁ r (Finset.mem_insert_of_mem hr)⟩
          by_cases hhg : h = g
          · subst hhg; exact h1
          · exact hXposG₁ h (Finset.mem_erase.mpr ⟨hhg, hh⟩)
        · by_cases h2 : Xneg g = .zero
          · left
            refine ⟨Xneg, hXneg, hXnege₀, fun h hh => ?_, hXnegR⟩
            by_cases hhg : h = g
            · subst hhg; exact h2
            · exact hXnegG₁ h (Finset.mem_erase.mpr ⟨hhg, hh⟩)
          · have hXposg_pos : Xpos g = .pos := by
              cases hv : Xpos g with
              | neg => exact absurd hv hXposg
              | zero => exact absurd hv h1
              | pos => rfl
            have hXnegg_neg : Xneg g = .neg := by
              cases hv : Xneg g with
              | neg => rfl
              | zero => exact absurd hv h2
              | pos => exact absurd hv hXnegg
            have hgsep : g ∈ sep Xpos Xneg := by
              rw [mem_sep, hXposg_pos, hXnegg_neg]; rfl
            obtain ⟨Z, hZ, hZg, hZeq⟩ := M.elim hXpos hXneg g hgsep
            left
            refine ⟨Z, hZ, ?_, ?_, ?_⟩
            · have he₀not : e₀ ∉ sep Xpos Xneg := by
                rw [mem_sep, hXpose₀, hXnege₀]; decide
              rw [hZeq e₀ he₀not]; simp [comp, hXpose₀]
            · intro h hh
              by_cases hhg : h = g
              · subst hhg; exact hZg
              · have hh₁ : h ∈ G₁ := Finset.mem_erase.mpr ⟨hhg, hh⟩
                have hnot : h ∉ sep Xpos Xneg := by
                  rw [mem_sep, hXposG₁ h hh₁, Sign.zero_mul']; decide
                rw [hZeq h hnot]; simp [comp, hXposG₁ h hh₁, hXnegG₁ h hh₁]
            · intro r hr
              have h1r : Xpos r ≠ .neg := hXposR₁ r (Finset.mem_insert_of_mem hr)
              have h2r : Xneg r ≠ .neg := hXnegR r hr
              have hrnot : r ∉ sep Xpos Xneg := by
                rw [mem_sep]; exact Sign.ne_neg_of_ne_neg_mul h1r h2r
              rw [hZeq r hrnot]
              unfold comp
              split_ifs <;> assumption
      · right
        refine ⟨reorVec {g} Y', ?_, ?_, ?_⟩
        · intro W hW
          have hW' : reorVec {g} W ∈ (M.reorient {g}).covectors := by
            change reorVec {g} (reorVec {g} W) ∈ M.covectors
            rw [reorVec_invol]; exact hW
          exact (orth_reorVec_left {g} W Y').mp (hY' (reorVec {g} W) hW')
        · simp [reorVec, hge₀.symm, hY'e₀]
        · intro r hr
          have hne : r ≠ g := fun h => Finset.disjoint_left.mp hdisj hr (h ▸ hg)
          simpa [reorVec, hne] using hY'R₁ r (Finset.mem_insert_of_mem hr)
    · right; exact ⟨Y, hY, hYe₀, fun r hr => hYR₁ r (Finset.mem_insert_of_mem hr)⟩

/-- Minty's 3-color painting lemma (raw vector form with arbitrary `R, B, G`). -/
private lemma om_minty_raw (M : OrientedMatroid E) (R B G : Finset E)
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (huniv : R ∪ B ∪ G = Finset.univ) {e₀ : E} (he₀ : e₀ ∈ R) :
    (∃ X ∈ M.covectors, X e₀ = .pos ∧ (∀ g ∈ G, X g = .zero) ∧ (∀ r ∈ R, X r ≠ .neg)) ∨
    (∃ Y ∈ orthComp M.covectors, Y e₀ = .pos ∧ (∀ b ∈ B, Y b = .zero) ∧ (∀ r ∈ R, Y r ≠ .neg)) := by
  let E_B := {e : E // e ∉ B}
  let R' : Finset E_B := Finset.univ.filter fun e => e.1 ∈ R
  let G' : Finset E_B := Finset.univ.filter fun e => e.1 ∈ G
  have hdisj' : Disjoint R' G' := by
    rw [Finset.disjoint_left]
    intro x hxR hxG
    exact Finset.disjoint_left.mp hRG (Finset.mem_filter.mp hxR).2 (Finset.mem_filter.mp hxG).2
  have huniv' : R' ∪ G' = Finset.univ := by
    ext x
    simp only [R', G', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hx : x.1 ∈ R ∪ B ∪ G := by rw [huniv]; exact Finset.mem_univ x.1
    rcases Finset.mem_union.mp hx with hxRB | hxG
    · rcases Finset.mem_union.mp hxRB with hxR | hxB
      · exact Or.inl hxR
      · exact absurd hxB x.2
    · exact Or.inr hxG
  have he₀notB : e₀ ∉ B := Finset.disjoint_left.mp hRB he₀
  let e₀' : E_B := ⟨e₀, he₀notB⟩
  have he₀' : e₀' ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩
  rcases om_minty_raw_no_B G'.card (M.delete B) R' G' rfl hdisj' huniv' e₀' he₀' with
    ⟨X', hX', hX'e₀, hX'G', hX'R'⟩ | ⟨Y', hY', hY'e₀, hY'R'⟩
  · left
    obtain ⟨X, hX, hXeq⟩ := hX'
    refine ⟨X, hX, (hXeq e₀').symm.trans hX'e₀, fun g hg => ?_, fun r hr => ?_⟩
    · have hgnotB : g ∉ B := Finset.disjoint_right.mp hBG hg
      have hgG' : (⟨g, hgnotB⟩ : E_B) ∈ G' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
      exact (hXeq ⟨g, hgnotB⟩).symm.trans (hX'G' ⟨g, hgnotB⟩ hgG')
    · have hrnotB : r ∉ B := Finset.disjoint_left.mp hRB hr
      have hrR' : (⟨r, hrnotB⟩ : E_B) ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [← hXeq ⟨r, hrnotB⟩]; exact hX'R' ⟨r, hrnotB⟩ hrR'
  · right
    let Y : E → Sign := fun e => if h : e ∈ B then .zero else Y' ⟨e, h⟩
    refine ⟨Y, ?_, ?_, ?_, ?_⟩
    · intro W hW
      have hWdel : (fun x : E_B => W x.1) ∈ (M.delete B).covectors :=
        ⟨W, hW, fun _ => rfl⟩
      rcases hY' (fun x : E_B => W x.1) hWdel with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
      · left; intro e
        by_cases heB : e ∈ B
        · simp [Y, heB, Sign.mul_zero']
        · simpa [Y, heB] using h0 ⟨e, heB⟩
      · right
        exact ⟨⟨e₁.1, by simpa [Y, e₁.2] using h₁⟩, ⟨e₂.1, by simpa [Y, e₂.2] using h₂⟩⟩
    · simp only [Y, he₀notB, ↓reduceDIte]; exact hY'e₀
    · intro b hb; simp [Y, hb]
    · intro r hr
      have hrnotB : r ∉ B := Finset.disjoint_left.mp hRB hr
      have hrR' : (⟨r, hrnotB⟩ : E_B) ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      simpa [Y, hrnotB] using hY'R' ⟨r, hrnotB⟩ hrR'

end OMAxiomsAndMinors

/-- Helper: compose a family of covectors over a finset `S` keeping `B` zero and `R` nonnegative. -/
private lemma exists_comp_finset {E : Type*} {L : Set (E → Sign)}
    (hzero : (fun _ => Sign.zero) ∈ L)
    (hcomp : ∀ {X Y}, X ∈ L → Y ∈ L → comp X Y ∈ L)
    (R B : Finset E)
    (hvec : ∀ r ∈ R, ∃ Z ∈ L, Z r = .pos ∧ (∀ b ∈ B, Z b = .zero) ∧ (∀ f ∈ R, Z f ≠ .neg)) :
    ∀ S : Finset E, S ⊆ R →
      ∃ Z ∈ L, (∀ s ∈ S, Z s = .pos) ∧ (∀ b ∈ B, Z b = .zero) ∧ (∀ f ∈ R, Z f ≠ .neg) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => .zero, hzero, fun s hs => absurd hs (Finset.notMem_empty s),
      fun _ _ => rfl, fun _ _ => (by decide : Sign.zero ≠ Sign.neg)⟩
  | @insert a S ha ih =>
    intro hsub
    have haR : a ∈ R := hsub (Finset.mem_insert_self a S)
    have hSsub : S ⊆ R := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    obtain ⟨Z₁, hZ₁, hZ₁S, hZ₁B, hZ₁R⟩ := ih hSsub
    obtain ⟨Z₂, hZ₂, hZ₂a, hZ₂B, hZ₂R⟩ := hvec a haR
    refine ⟨comp Z₁ Z₂, hcomp hZ₁ hZ₂, fun s hs => ?_, fun b hb => ?_, fun f hf => ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hsS
      · unfold comp
        split_ifs with h1
        · cases hv : Z₁ s with
          | neg => exact absurd hv (hZ₁R s haR)
          | zero => exact absurd hv h1
          | pos => rfl
        · exact hZ₂a
      · unfold comp; rw [hZ₁S s hsS]; simp
    · unfold comp; rw [hZ₁B b hb, hZ₂B b hb]; simp
    · unfold comp
      split_ifs
      · exact hZ₁R f hf
      · exact hZ₂R f hf

section OMDuality

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Exact orthogonal duality `(V0)–(V3)` for `orthComp M.covectors`. -/
theorem om_dual_is_om (M : OrientedMatroid E) :
    IsCovectorSystem (orthComp M.covectors) := by
  have hzero : (fun _ : E => Sign.zero) ∈ orthComp M.covectors :=
    fun X _ => Or.inl fun e => Sign.mul_zero' (X e)
  have hneg : ∀ {Y}, Y ∈ orthComp M.covectors → (-Y) ∈ orthComp M.covectors :=
    fun hY X hX => orth_neg_right (hY X hX)
  have hcomp : ∀ {Y₁ Y₂}, Y₁ ∈ orthComp M.covectors → Y₂ ∈ orthComp M.covectors →
      comp Y₁ Y₂ ∈ orthComp M.covectors := by
    intro Y₁ Y₂ hY₁ hY₂ X hX
    by_contra hnot
    have hex : ∃ X' ∈ M.covectors,
        (∀ e, X' e * comp Y₁ Y₂ e ≠ .neg) ∧ ∃ e₁, X' e₁ * comp Y₁ Y₂ e₁ = .pos := by
      rcases exists_pos_nonneg_of_not_orth hnot with h1 | h2
      · exact ⟨X, hX, h1⟩
      · exact ⟨-X, M.neg_mem hX, h2⟩
    obtain ⟨X', hX', hnn, e₁, he₁⟩ := hex
    have h1zero : ∀ e, X' e * Y₁ e = .zero := by
      rcases hY₁ X' hX' with h0 | ⟨_, ⟨e₂, h₂⟩⟩
      · exact h0
      · exfalso
        have hY₁e₂ : Y₁ e₂ ≠ .zero := by
          intro h0; rw [h0, Sign.mul_zero'] at h₂; exact absurd h₂ (by decide)
        have hcomp_eq : comp Y₁ Y₂ e₂ = Y₁ e₂ := by simp [comp, hY₁e₂]
        exact hnn e₂ (hcomp_eq ▸ h₂)
    have h2 : ∀ e, X' e * comp Y₁ Y₂ e = X' e * Y₂ e := by
      intro e
      unfold comp
      split_ifs with h1
      · have hX'e : X' e = .zero := by
          rcases (Sign.mul_eq_zero_iff (X' e) (Y₁ e)).mp (h1zero e) with h0 | h0
          · exact h0
          · exact absurd h0 h1
        rw [hX'e, Sign.zero_mul', Sign.zero_mul']
      · rfl
    exact not_orth_of_nonneg_prod (fun e => (h2 e) ▸ hnn e) ((h2 e₁) ▸ he₁) (hY₂ X' hX')
  refine ⟨hzero, hneg, hcomp, ?_⟩
  intro Y₁ Y₂ hY₁ hY₂ e₀ he₀
  let A : Finset E := Finset.univ.filter fun f => comp Y₁ Y₂ f = .neg
  let M' := M.reorient A
  let Y₁' := reorVec A Y₁
  let Y₂' := reorVec A Y₂
  have hY₁' : Y₁' ∈ orthComp M'.covectors := by
    intro X hX
    exact (orth_reorVec_left A X Y₁).mp (hY₁ (reorVec A X) hX)
  have hY₂' : Y₂' ∈ orthComp M'.covectors := by
    intro X hX
    exact (orth_reorVec_left A X Y₂).mp (hY₂ (reorVec A X) hX)
  have hcomp'_nn : IsNonneg (comp Y₁' Y₂') := by
    intro f
    rw [← reorVec_comp]
    unfold reorVec
    split_ifs with hfA
    · have hfneg : comp Y₁ Y₂ f = .neg := (Finset.mem_filter.mp hfA).2
      rw [hfneg]; decide
    · intro hnegf
      exact hfA (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnegf⟩)
  have he₀' : e₀ ∈ sep Y₁' Y₂' := by rw [sep_reorVec]; exact he₀
  have hY₁'e₀ : Y₁' e₀ = .pos := by
    have h1ne : Y₁' e₀ ≠ .zero := by
      intro h0
      rw [mem_sep, h0, Sign.zero_mul'] at he₀'
      exact absurd he₀' (by decide)
    have hcomp_e₀ : comp Y₁' Y₂' e₀ = Y₁' e₀ := by simp [comp, h1ne]
    have hnn := hcomp'_nn e₀
    rw [hcomp_e₀] at hnn
    cases hv : Y₁' e₀ with
    | neg => exact absurd hv hnn
    | zero => exact absurd hv h1ne
    | pos => rfl
  have hY₂'e₀ : Y₂' e₀ = .neg := by
    rw [mem_sep, hY₁'e₀, Sign.pos_mul'] at he₀'
    exact he₀'
  let R : Finset E := Finset.univ.filter fun f => f ∉ sep Y₁' Y₂' ∧ comp Y₁' Y₂' f = .pos
  let B : Finset E := insert e₀ (Finset.univ.filter fun f => Y₁' f = .zero ∧ Y₂' f = .zero)
  let G : Finset E := (sep Y₁' Y₂').erase e₀
  have hRB : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro f hfR hfB
    obtain ⟨hfnotsep, hfpos⟩ := (Finset.mem_filter.mp hfR).2
    rcases Finset.mem_insert.mp hfB with rfl | hf0
    · exact hfnotsep he₀'
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf0).2
      simp [comp, h1, h2] at hfpos
  have hRG : Disjoint R G := by
    rw [Finset.disjoint_left]
    intro f hfR hfG
    exact (Finset.mem_filter.mp hfR).2.1 (Finset.mem_erase.mp hfG).2
  have hBG : Disjoint B G := by
    rw [Finset.disjoint_left]
    intro f hfB hfG
    obtain ⟨hne, hfsep⟩ := Finset.mem_erase.mp hfG
    rcases Finset.mem_insert.mp hfB with rfl | hf0
    · exact hne rfl
    · obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hf0).2
      rw [mem_sep, h1, Sign.zero_mul'] at hfsep
      exact absurd hfsep (by decide)
  have huniv : R ∪ B ∪ G = Finset.univ := by
    ext f
    simp only [R, B, G, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_univ, true_and, iff_true]
    by_cases hfe₀ : f = e₀
    · exact Or.inl (Or.inr (Or.inl hfe₀))
    · by_cases hfsep : f ∈ sep Y₁' Y₂'
      · exact Or.inr ⟨hfe₀, hfsep⟩
      · cases hcv : comp Y₁' Y₂' f with
        | neg => exact absurd hcv (hcomp'_nn f)
        | pos => exact Or.inl (Or.inl ⟨hfsep, rfl⟩)
        | zero =>
          refine Or.inl (Or.inr (Or.inr ?_))
          unfold comp at hcv
          split_ifs at hcv with h1
          · exact absurd hcv h1
          · exact ⟨not_not.mp h1, hcv⟩
  have hR_signs : ∀ f ∈ R, Y₁' f ≠ .neg ∧ Y₂' f ≠ .neg ∧ (Y₁' f = .pos ∨ Y₂' f = .pos) := by
    intro f hfR
    obtain ⟨hfnotsep, hfpos⟩ := (Finset.mem_filter.mp hfR).2
    have h1nn : Y₁' f ≠ .neg := by
      intro hneg1
      unfold comp at hfpos
      rw [hneg1] at hfpos
      simp at hfpos
    have h2nn : Y₂' f ≠ .neg := by
      intro hneg2
      cases h1v : Y₁' f with
      | neg => exact h1nn h1v
      | zero => simp [comp, h1v, hneg2] at hfpos
      | pos => exact hfnotsep (mem_sep.mpr (by rw [h1v, hneg2]; rfl))
    refine ⟨h1nn, h2nn, ?_⟩
    unfold comp at hfpos
    split_ifs at hfpos with h1
    · exact Or.inl hfpos
    · exact Or.inr hfpos
  have hvec : ∀ r ∈ R, ∃ Z ∈ orthComp M'.covectors,
      Z r = .pos ∧ (∀ b ∈ B, Z b = .zero) ∧ (∀ f ∈ R, Z f ≠ .neg) := by
    intro r hr
    rcases om_minty_raw M' R B G hRB hRG hBG huniv hr with
      ⟨X, hX, hXr, hXG, hXR⟩ | ⟨Z, hZ, hZr, hZB, hZR⟩
    · exfalso
      have hne_e₀ : ∀ f : E, f ≠ e₀ → X f * Y₁' f ≠ .neg ∧ X f * Y₂' f ≠ .neg := by
        intro f hfe₀
        have hf : f ∈ R ∪ B ∪ G := by rw [huniv]; exact Finset.mem_univ f
        rcases Finset.mem_union.mp hf with hfRB | hfG
        · rcases Finset.mem_union.mp hfRB with hfR | hfB
          · obtain ⟨h1nn, h2nn, _⟩ := hR_signs f hfR
            exact ⟨Sign.ne_neg_of_ne_neg_mul (hXR f hfR) h1nn,
              Sign.ne_neg_of_ne_neg_mul (hXR f hfR) h2nn⟩
          · rcases Finset.mem_insert.mp hfB with rfl | hf0
            · exact absurd rfl hfe₀
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf0).2
              simp only [h1, h2, Sign.mul_zero']; exact ⟨by decide, by decide⟩
        · simp only [hXG f hfG, Sign.zero_mul']; exact ⟨by decide, by decide⟩
      cases hXe₀ : X e₀ with
      | zero =>
        rcases (hR_signs r hr).2.2 with h1r | h2r
        · apply not_orth_of_nonneg_prod (X := X) (Y := Y₁') _ (e₀ := r) _ (hY₁' X hX)
          · intro f
            by_cases hfe₀ : f = e₀
            · subst hfe₀; rw [hXe₀, Sign.zero_mul']; decide
            · exact (hne_e₀ f hfe₀).1
          · rw [hXr, h1r]; rfl
        · apply not_orth_of_nonneg_prod (X := X) (Y := Y₂') _ (e₀ := r) _ (hY₂' X hX)
          · intro f
            by_cases hfe₀ : f = e₀
            · subst hfe₀; rw [hXe₀, Sign.zero_mul']; decide
            · exact (hne_e₀ f hfe₀).2
          · rw [hXr, h2r]; rfl
      | pos =>
        apply not_orth_of_nonneg_prod (X := X) (Y := Y₁') _ (e₀ := e₀) _ (hY₁' X hX)
        · intro f
          by_cases hfe₀ : f = e₀
          · subst hfe₀; rw [hXe₀, hY₁'e₀]; decide
          · exact (hne_e₀ f hfe₀).1
        · rw [hXe₀, hY₁'e₀]; rfl
      | neg =>
        apply not_orth_of_nonneg_prod (X := X) (Y := Y₂') _ (e₀ := e₀) _ (hY₂' X hX)
        · intro f
          by_cases hfe₀ : f = e₀
          · subst hfe₀; rw [hXe₀, hY₂'e₀]; decide
          · exact (hne_e₀ f hfe₀).2
        · rw [hXe₀, hY₂'e₀]; rfl
    · exact ⟨Z, hZ, hZr, hZB, hZR⟩
  have hzero' : (fun _ : E => Sign.zero) ∈ orthComp M'.covectors :=
    fun X _ => Or.inl fun e => Sign.mul_zero' (X e)
  have hcomp' : ∀ {U V}, U ∈ orthComp M'.covectors → V ∈ orthComp M'.covectors →
      comp U V ∈ orthComp M'.covectors := by
    intro U V hU hV X hX
    have hU' : reorVec A U ∈ orthComp M.covectors := by
      intro W hW
      have hW' : reorVec A W ∈ M'.covectors := by
        change reorVec A (reorVec A W) ∈ M.covectors; rw [reorVec_invol]; exact hW
      exact (orth_reorVec_left A W U).mp (hU (reorVec A W) hW')
    have hV' : reorVec A V ∈ orthComp M.covectors := by
      intro W hW
      have hW' : reorVec A W ∈ M'.covectors := by
        change reorVec A (reorVec A W) ∈ M.covectors; rw [reorVec_invol]; exact hW
      exact (orth_reorVec_left A W V).mp (hV (reorVec A W) hW')
    have hUV' := hcomp hU' hV'
    have hX' : reorVec A X ∈ M.covectors := hX
    have horth := hUV' (reorVec A X) hX'
    rw [← reorVec_comp] at horth
    exact (orth_reorVec A X (comp U V)).mp horth
  obtain ⟨Z', hZ', hZ'R, hZ'B, _⟩ :=
    exists_comp_finset hzero' hcomp' R B hvec R (Finset.Subset.refl R)
  refine ⟨reorVec A Z', ?_, ?_, ?_⟩
  · intro W hW
    have hW' : reorVec A W ∈ M'.covectors := by
      change reorVec A (reorVec A W) ∈ M.covectors; rw [reorVec_invol]; exact hW
    exact (orth_reorVec_left A W Z').mp (hZ' (reorVec A W) hW')
  · have hZ'e₀ : Z' e₀ = .zero := hZ'B e₀ (Finset.mem_insert_self e₀ _)
    unfold reorVec; rw [hZ'e₀]; split_ifs <;> rfl
  · intro f hfnotsep
    have hfnotsep' : f ∉ sep Y₁' Y₂' := by rw [sep_reorVec]; exact hfnotsep
    have hZ'f_eq : Z' f = comp Y₁' Y₂' f := by
      cases hcv : comp Y₁' Y₂' f with
      | neg => exact absurd hcv (hcomp'_nn f)
      | pos => exact hZ'R f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfnotsep', hcv⟩)
      | zero =>
        have hf0 : Y₁' f = .zero ∧ Y₂' f = .zero := by
          unfold comp at hcv
          split_ifs at hcv with h1
          · exact absurd hcv h1
          · exact ⟨not_not.mp h1, hcv⟩
        exact hZ'B f (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf0⟩))
    have hstep : reorVec A Z' f = reorVec A (comp Y₁' Y₂') f := by
      simp only [reorVec, hZ'f_eq]
    rw [hstep, reorVec_comp, reorVec_invol, reorVec_invol]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_dual_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_dual_is_om

/-- Orthogonal dual oriented matroid `M.dual` (`M*`). -/
def OrientedMatroid.dual (M : OrientedMatroid E) : OrientedMatroid E :=
  let h := om_dual_is_om M
  ⟨orthComp M.covectors, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Reorientation commutes with orthogonal duality: `(M.reorient A).dual = M.dual.reorient A`. -/
theorem om_reorient_dual (M : OrientedMatroid E) (A : Finset E) :
    (M.reorient A).dual = M.dual.reorient A := by
  ext Y
  change (∀ X, reorVec A X ∈ M.covectors → Orth X Y) ↔
    (∀ X, X ∈ M.covectors → Orth X (reorVec A Y))
  constructor
  · intro h X hX
    have h1 := h (reorVec A X) (by rw [reorVec_invol]; exact hX)
    exact (orth_reorVec_left A X Y).mp h1
  · intro h X hX
    exact (orth_reorVec A X Y).mp (h (reorVec A X) hX)

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_reorient_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_reorient_dual

/-- Exact orthogonal biduality: `M.dual.dual = M` (`(L⊥)⊥ = L`). -/
theorem om_dual_dual (M : OrientedMatroid E) : M.dual.dual = M := by
  ext W
  constructor
  · intro hW
    let A : Finset E := Finset.univ.filter fun e => W e = .neg
    let M' := M.reorient A
    let W' := reorVec A W
    have hW'nn : IsNonneg W' := by
      intro e
      unfold W' reorVec
      split_ifs with heA
      · rw [(Finset.mem_filter.mp heA).2]; decide
      · intro hneg; exact heA (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hneg⟩)
    have hW'orth : W' ∈ orthComp (orthComp M'.covectors) := by
      intro Y hY
      have hY' : reorVec A Y ∈ M.dual.covectors := by
        have := congrArg OrientedMatroid.covectors (om_reorient_dual M A)
        have hmem : Y ∈ (M.dual.reorient A).covectors := this ▸ hY
        exact hmem
      exact (orth_reorVec_left A Y W).mp (hW (reorVec A Y) hY')
    let R : Finset E := supp W'
    let G : Finset E := Finset.univ \ R
    have hRG : Disjoint R G := Finset.disjoint_sdiff
    have huniv : R ∪ ∅ ∪ G = Finset.univ := by
      rw [Finset.union_empty, Finset.union_sdiff_of_subset (Finset.subset_univ R)]
    have hvec : ∀ r ∈ R, ∃ X ∈ M'.covectors,
        X r = .pos ∧ (∀ g ∈ G, X g = .zero) ∧ (∀ f ∈ R, X f ≠ .neg) := by
      intro r hr
      rcases om_minty_raw M' R ∅ G (Finset.disjoint_empty_right R) hRG
          (Finset.disjoint_empty_left G) huniv hr with
        ⟨X, hX, hXr, hXG, hXR⟩ | ⟨Y, hY, hYr, _, hYR⟩
      · exact ⟨X, hX, hXr, hXG, hXR⟩
      · exfalso
        have hW'r : W' r = .pos := by
          have hne : W' r ≠ .zero := mem_supp.mp hr
          cases hv : W' r with
          | neg => exact absurd hv (hW'nn r)
          | zero => exact absurd hv hne
          | pos => rfl
        apply not_orth_of_nonneg_prod (X := Y) (Y := W') _ (e₀ := r) _ (hW'orth Y hY)
        · intro f
          by_cases hfR : f ∈ R
          · exact Sign.ne_neg_of_ne_neg_mul (hYR f hfR) (hW'nn f)
          · have hW'f : W' f = .zero := by
              by_contra hne; exact hfR (mem_supp.mpr hne)
            rw [hW'f, Sign.mul_zero']; decide
        · rw [hYr, hW'r]; rfl
    obtain ⟨X', hX', hX'R, hX'G, _⟩ :=
      exists_comp_finset M'.zero_mem (fun h1 h2 => M'.comp_mem h1 h2) R G hvec R
        (Finset.Subset.refl R)
    have hEq : X' = W' := by
      funext f
      by_cases hfR : f ∈ R
      · have hW'f : W' f = .pos := by
          have hne : W' f ≠ .zero := mem_supp.mp hfR
          cases hv : W' f with
          | neg => exact absurd hv (hW'nn f)
          | zero => exact absurd hv hne
          | pos => rfl
        rw [hX'R f hfR, hW'f]
      · have hW'f : W' f = .zero := by
          by_contra hne; exact hfR (mem_supp.mpr hne)
        have hfG : f ∈ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfR⟩
        rw [hX'G f hfG, hW'f]
    have hW'mem : W' ∈ M'.covectors := hEq ▸ hX'
    change reorVec A W' ∈ M.covectors at hW'mem
    rwa [reorVec_invol] at hW'mem
  · intro hW Y hY
    exact orth_symm (hY W hW)

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_dual_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_dual_dual

/-- Abstract Oriented Matroid Minty 3-Color Painting Lemma: for every partition `E = R ⊔ B ⊔ G`
and distinguished element `e₀ ∈ R`, **exactly one** holds:
1. There is a signed **cocircuit** `D` of `M` in `R ∪ B` (`D|_G = 0`, `D|_R ≥ 0`, `D e₀ = +`), OR
2. There is a signed **circuit** `C` of `M` in `R ∪ G` (`C|_B = 0`, `C|_R ≥ 0`, `C e₀ = +`). -/
theorem om_minty_painting_lemma (M : OrientedMatroid E) (R B G : Finset E)
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (huniv : R ∪ B ∪ G = Finset.univ) {e₀ : E} (he₀ : e₀ ∈ R) :
    Xor
      (∃ D : E → Sign, IsCocircuit M D ∧ D e₀ = .pos ∧
        (∀ g ∈ G, D g = .zero) ∧ (∀ r ∈ R, D r ≠ .neg))
      (∃ C : E → Sign, IsCircuit M C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg)) := by
  have hexcl : ¬ ((∃ D : E → Sign, IsCocircuit M D ∧ D e₀ = .pos ∧
        (∀ g ∈ G, D g = .zero) ∧ (∀ r ∈ R, D r ≠ .neg)) ∧
      (∃ C : E → Sign, IsCircuit M C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg))) := by
    rintro ⟨⟨D, hD, hDe₀, hDG, hDR⟩, ⟨C, hC, hCe₀, hCB, hCR⟩⟩
    apply not_orth_of_nonneg_prod (X := D) (Y := C) _ (e₀ := e₀) _ (hC.1 D hD.1)
    · intro e
      have he : e ∈ R ∪ B ∪ G := by rw [huniv]; exact Finset.mem_univ e
      rcases Finset.mem_union.mp he with heRB | heG
      · rcases Finset.mem_union.mp heRB with heR | heB
        · exact Sign.ne_neg_of_ne_neg_mul (hDR e heR) (hCR e heR)
        · rw [hCB e heB, Sign.mul_zero']; decide
      · rw [hDG e heG, Sign.zero_mul']; decide
    · rw [hDe₀, hCe₀]; rfl
  rcases om_minty_raw M R B G hRB hRG hBG huniv he₀ with
    ⟨X, hX, hXe₀, hXG, hXR⟩ | ⟨Y, hY, hYe₀, hYB, hYR⟩
  · left
    obtain ⟨D, hDcoc, hDconf, hDe₀⟩ :=
      conformal_cocircuit_of_covector M hX (by rw [hXe₀]; decide)
    have hL : ∃ D : E → Sign, IsCocircuit M D ∧ D e₀ = .pos ∧
        (∀ g ∈ G, D g = .zero) ∧ (∀ r ∈ R, D r ≠ .neg) := by
      refine ⟨D, hDcoc, hDe₀.trans hXe₀, fun g hg => ?_, fun r hr => ?_⟩
      · by_contra hne
        have := hDconf g hne
        rw [hXG g hg] at this
        exact hne this
      · intro hneg
        have hne : D r ≠ .zero := by rw [hneg]; decide
        exact hXR r hr (hDconf r hne ▸ hneg)
    exact ⟨hL, fun hR => hexcl ⟨hL, hR⟩⟩
  · right
    obtain ⟨C, hCcoc, hCconf, hCe₀⟩ :=
      conformal_cocircuit_of_covector M.dual hY (by rw [hYe₀]; decide)
    have hR : ∃ C : E → Sign, IsCircuit M C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg) := by
      refine ⟨C, hCcoc, hCe₀.trans hYe₀, fun b hb => ?_, fun r hr => ?_⟩
      · by_contra hne
        have := hCconf b hne
        rw [hYB b hb] at this
        exact hne this
      · intro hneg
        have hne : C r ≠ .zero := by rw [hneg]; decide
        exact hYR r hr (hCconf r hne ▸ hneg)
    exact ⟨hR, fun hL => hexcl ⟨hL, hR⟩⟩

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_minty_painting_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_minty_painting_lemma

end OMDuality

/-! ## Section 2: Linear Subspace OMs, Graphic `OM(D)`, & Direct BFS Digraph Minty -/

section LinearSubspaceOM

/-- Orthogonal complement `W⊥ = {y | ∀ x ∈ W, ∑ e, x e * y e = 0}` over any field `𝕜`. -/
def orthSubspace {𝕜 E : Type*} [Field 𝕜] [Fintype E] (W : Submodule 𝕜 (E → 𝕜)) :
    Submodule 𝕜 (E → 𝕜) where
  carrier := {y | ∀ x ∈ W, ∑ e : E, x e * y e = 0}
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂ x hx
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' := by
    intro x _; simp
  smul_mem' := by
    intro c y hy x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ e : E, x e * (c * y e) = c * (x e * y e) := fun e => by ring
    simp_rw [hmul, ← Finset.mul_sum, hy x hx, mul_zero]

/-- Coordinatewise sign vector of `v : E → 𝕜` over any linearly ordered type with zero. -/
noncomputable def signVec {𝕜 E : Type*} [LinearOrder 𝕜] [Zero 𝕜] (v : E → 𝕜) : E → Sign :=
  fun e => Sign.ofOrdered (v e)

/-- Covector set of a linear subspace `W ≤ (E → 𝕜)`. -/
def linearSubspaceCovectors {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (W : Submodule 𝕜 (E → 𝕜)) : Set (E → Sign) :=
  {X | ∃ v ∈ W, X = signVec v}

/-- Any linear subspace `W ≤ (E → 𝕜)` over an ordered field defines an oriented matroid. -/
theorem linearSubspaceOM_is_om {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype E] [DecidableEq E] (W : Submodule 𝕜 (E → 𝕜)) :
    IsCovectorSystem (linearSubspaceCovectors W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨0, W.zero_mem, ?_⟩
    funext e; simp [signVec, Sign.ofOrdered_zero]
  · rintro X ⟨v, hv, rfl⟩
    refine ⟨-v, W.neg_mem hv, ?_⟩
    funext e; simp [signVec, Sign.ofOrdered_neg_arg]
  · rintro X Y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    let M : 𝕜 := 1 + ∑ e : E, |v e| / |u e|
    refine ⟨M • u + v, W.add_mem (W.smul_mem M hu) hv, ?_⟩
    have hM_ge : ∀ e : E, 1 + |v e| / |u e| ≤ M := by
      intro e
      dsimp only [M]
      have hterm : |v e| / |u e| ≤ ∑ f : E, |v f| / |u f| :=
        Finset.single_le_sum (fun f _ => div_nonneg (abs_nonneg (v f)) (abs_nonneg (u f)))
          (Finset.mem_univ e)
      linarith
    funext e
    rcases lt_trichotomy (u e) 0 with hu_neg | hu_zero | hu_pos
    · have habs : |u e| = -u e := abs_of_neg hu_neg
      have hneg_pos : 0 < -u e := neg_pos.mpr hu_neg
      have hM_gt : |v e| / (-u e) < M := by
        have := hM_ge e; rw [habs] at this; linarith
      have hmul : |v e| < M * (-u e) := (div_lt_iff₀ hneg_pos).mp hM_gt
      have hve : v e ≤ |v e| := le_abs_self (v e)
      have hw_neg : M * u e + v e < 0 := by linarith
      simp [comp, signVec, Sign.ofOrdered_neg hu_neg, Sign.ofOrdered_neg hw_neg]
    · simp [comp, signVec, hu_zero, Sign.ofOrdered_zero]
    · have habs : |u e| = u e := abs_of_pos hu_pos
      have hM_gt : |v e| / u e < M := by
        have := hM_ge e; rw [habs] at this; linarith
      have hmul : |v e| < M * u e := (div_lt_iff₀ hu_pos).mp hM_gt
      have hve : -v e ≤ |v e| := neg_le_abs (v e)
      have hw_pos : 0 < M * u e + v e := by linarith
      simp [comp, signVec, Sign.ofOrdered_pos hu_pos, Sign.ofOrdered_pos hw_pos]
  · rintro X Y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ e he
    have he_prod : signVec u e * signVec v e = .neg := mem_sep.mp he
    have hcases : (0 < u e ∧ v e < 0) ∨ (u e < 0 ∧ 0 < v e) := by
      rcases (Sign.mul_eq_neg_iff (signVec u e) (signVec v e)).mp he_prod with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Sign.ofOrdered_eq_pos_iff.mp h1, Sign.ofOrdered_eq_neg_iff.mp h2⟩
      · exact Or.inr ⟨Sign.ofOrdered_eq_neg_iff.mp h1, Sign.ofOrdered_eq_pos_iff.mp h2⟩
    have ha_pos : 0 < |v e| := by
      rcases hcases with ⟨_, hv_neg⟩ | ⟨_, hv_pos⟩
      · exact abs_pos.mpr (ne_of_lt hv_neg)
      · exact abs_pos.mpr (ne_of_gt hv_pos)
    have hb_pos : 0 < |u e| := by
      rcases hcases with ⟨hu_pos, _⟩ | ⟨hu_neg, _⟩
      · exact abs_pos.mpr (ne_of_gt hu_pos)
      · exact abs_pos.mpr (ne_of_lt hu_neg)
    let w : E → 𝕜 := |v e| • u + |u e| • v
    refine ⟨signVec w, ⟨w, W.add_mem (W.smul_mem |v e| hu) (W.smul_mem |u e| hv), rfl⟩, ?_, ?_⟩
    · have hwe : w e = 0 := by
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases hcases with ⟨hu_pos, hv_neg⟩ | ⟨hu_neg, hv_pos⟩
        · rw [abs_of_neg hv_neg, abs_of_pos hu_pos]; ring
        · rw [abs_of_pos hv_pos, abs_of_neg hu_neg]; ring
      simp [signVec, hwe, Sign.ofOrdered_zero]
    · intro f hf
      have hf_not : signVec u f * signVec v f ≠ .neg := by
        intro hbad; exact hf (mem_sep.mpr hbad)
      rcases lt_trichotomy (u f) 0 with huf_neg | huf_zero | huf_pos
      · have hvf_le : v f ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hf_not (by simp [signVec, Sign.ofOrdered_neg huf_neg, Sign.ofOrdered_pos hpos]; rfl)
        have hwf_neg : w f < 0 := by
          simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : |v e| * u f < 0 := mul_neg_of_pos_of_neg ha_pos huf_neg
          have h2 : |u e| * v f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb_pos) hvf_le
          linarith
        simp [comp, signVec, Sign.ofOrdered_neg huf_neg, Sign.ofOrdered_neg hwf_neg]
      · have hwf_eq : w f = |u e| * v f := by
          simp [w, huf_zero]
        simp only [comp, signVec, huf_zero, Sign.ofOrdered_zero, ne_eq, not_true_eq_false,
          ↓reduceIte, hwf_eq, Sign.ofOrdered_mul, Sign.ofOrdered_pos hb_pos, Sign.pos_mul']
      · have hvf_ge : 0 ≤ v f := by
          by_contra hneg; push Not at hneg
          exact hf_not (by simp [signVec, Sign.ofOrdered_pos huf_pos, Sign.ofOrdered_neg hneg]; rfl)
        have hwf_pos : 0 < w f := by
          simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : 0 < |v e| * u f := mul_pos ha_pos huf_pos
          have h2 : 0 ≤ |u e| * v f := mul_nonneg (le_of_lt hb_pos) hvf_ge
          linarith
        simp [comp, signVec, Sign.ofOrdered_pos huf_pos, Sign.ofOrdered_pos hwf_pos]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.linearSubspaceOM_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linearSubspaceOM_is_om

/-- Oriented matroid associated to a linear subspace `W ≤ (E → 𝕜)` over any ordered field `𝕜`. -/
noncomputable def linearSubspaceOM {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype E] [DecidableEq E] (W : Submodule 𝕜 (E → 𝕜)) : OrientedMatroid E :=
  let h := linearSubspaceOM_is_om W
  ⟨linearSubspaceCovectors W, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Raw inductive Farkas lemma for subspaces `W ≤ (E → 𝕜)` over any ordered field `𝕜`. -/
private lemma linearSubspace_farkas_raw.{u, v} {𝕜 : Type v} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    ∀ n : ℕ, ∀ {E : Type u} [Fintype E], Fintype.card E = n →
      ∀ (W : Submodule 𝕜 (E → 𝕜)) (e₀ : E),
        (∃ x ∈ W, 0 < x e₀ ∧ ∀ e : E, 0 ≤ x e) ∨
        (∃ y ∈ orthSubspace W, 0 < y e₀ ∧ ∀ e : E, 0 ≤ y e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ hcard W e₀
    classical
    by_cases hother : ∃ f : E, f ≠ e₀
    · obtain ⟨f, hf⟩ := hother
      let E' := {e : E // e ∉ ({f} : Finset E)}
      have hcard' : Fintype.card E' < n := by
        rw [← hcard]
        have h1 : Fintype.card E' = Fintype.card E - 1 := by
          simp only [E', Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]
        have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
        omega
      let e₀' : E' := ⟨e₀, by simp [hf.symm]⟩
      let resLin : (E → 𝕜) →ₗ[𝕜] (E' → 𝕜) :=
        { toFun := fun x e' => x e'.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Wdel : Submodule 𝕜 (E' → 𝕜) := W.map resLin
      let Wcon : Submodule 𝕜 (E' → 𝕜) :=
        (W ⊓ LinearMap.ker (LinearMap.proj f : (E → 𝕜) →ₗ[𝕜] 𝕜)).map resLin
      have hsum_split : ∀ (a b : E → 𝕜),
          ∑ e : E, a e * b e = a f * b f + ∑ e' : E', a e'.1 * b e'.1 := by
        intro a b
        have h1 := (Finset.add_sum_erase Finset.univ (fun e => a e * b e) (Finset.mem_univ f)).symm
        rw [h1]
        congr 1
        refine Finset.sum_bij (fun e _ => ⟨e, by simp [Finset.mem_erase.mp ‹_› |>.1]⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro x₁ _ x₂ _ h
          exact congrArg Subtype.val h
        · intro x _
          have hxne : x.1 ≠ f := by simpa using x.2
          exact ⟨x.1, Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩, Subtype.ext rfl⟩
      rcases ih (Fintype.card E') hcard' rfl Wdel e₀' with
        ⟨x₁', hx₁', hx₁'e₀, hx₁'nn⟩ | ⟨y', hy', hy'e₀, hy'nn⟩
      · obtain ⟨x₁, hx₁, hx₁eq⟩ := hx₁'
        have hx₁e₀ : 0 < x₁ e₀ := by
          have h := congrFun hx₁eq e₀'; change x₁ e₀ = x₁' e₀' at h; exact h ▸ hx₁'e₀
        by_cases hx₁f : 0 ≤ x₁ f
        · left
          refine ⟨x₁, hx₁, hx₁e₀, fun e => ?_⟩
          by_cases hef : e = f
          · subst hef; exact hx₁f
          · have he' : e ∉ ({f} : Finset E) := by simp [hef]
            have h := congrFun hx₁eq ⟨e, he'⟩; change x₁ e = x₁' ⟨e, he'⟩ at h
            exact h ▸ hx₁'nn ⟨e, he'⟩
        · push Not at hx₁f
          rcases ih (Fintype.card E') hcard' rfl Wcon e₀' with
            ⟨x₂', hx₂', hx₂'e₀, hx₂'nn⟩ | ⟨y', hy', hy'e₀, hy'nn⟩
          · left
            obtain ⟨x₂, ⟨hx₂, hx₂f⟩, hx₂eq⟩ := hx₂'
            have hx₂f0 : x₂ f = 0 := hx₂f
            refine ⟨x₂, hx₂, ?_, fun e => ?_⟩
            · have h := congrFun hx₂eq e₀'; change x₂ e₀ = x₂' e₀' at h; exact h ▸ hx₂'e₀
            · by_cases hef : e = f
              · subst hef; rw [hx₂f0]
              · have he' : e ∉ ({f} : Finset E) := by simp [hef]
                have h := congrFun hx₂eq ⟨e, he'⟩; change x₂ e = x₂' ⟨e, he'⟩ at h
                exact h ▸ hx₂'nn ⟨e, he'⟩
          · right
            let L : (E → 𝕜) → 𝕜 := fun x => ∑ e' : E', x e'.1 * y' e'
            have hLx₁_pos : 0 < L x₁ := by
              have hterm_nn : ∀ e' : E', 0 ≤ x₁ e'.1 * y' e' := by
                intro e'
                have hx' : 0 ≤ x₁ e'.1 := by
                  have h := congrFun hx₁eq e'; change x₁ e'.1 = x₁' e' at h
                  exact h ▸ hx₁'nn e'
                exact mul_nonneg hx' (hy'nn e')
              have hterm_e₀ : 0 < x₁ e₀'.1 * y' e₀' := mul_pos hx₁e₀ hy'e₀
              have hle : x₁ e₀'.1 * y' e₀' ≤ L x₁ :=
                Finset.single_le_sum (fun e' _ => hterm_nn e') (Finset.mem_univ e₀')
              linarith
            let y : E → 𝕜 := fun e => if h : e = f then -(L x₁) / x₁ f else y' ⟨e, by simp [h]⟩
            refine ⟨y, ?_, ?_, ?_⟩
            · intro x hx
              have hx₁f_ne : x₁ f ≠ 0 := ne_of_lt hx₁f
              let z : E → 𝕜 := x - (x f / x₁ f) • x₁
              have hzW : z ∈ W := W.sub_mem hx (W.smul_mem _ hx₁)
              have hzf : z f = 0 := by
                simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [hx₁f_ne]
                ring
              have hzcon : resLin z ∈ Wcon := ⟨z, ⟨hzW, hzf⟩, rfl⟩
              have hLz : L z = 0 := hy' (resLin z) hzcon
              have hLx : L x = (x f / x₁ f) * L x₁ := by
                have hdiff : L z = L x - (x f / x₁ f) * L x₁ := by
                  simp only [L, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
                    Finset.sum_sub_distrib]
                  congr 1
                  have hmul : ∀ e' : E', x f / x₁ f * x₁ e'.1 * y' e' =
                      (x f / x₁ f) * (x₁ e'.1 * y' e') := fun e' => by ring
                  simp_rw [hmul, ← Finset.mul_sum]
                linarith
              rw [hsum_split x y]
              have hsum_y : ∑ e' : E', x e'.1 * y e'.1 = L x := by
                refine Finset.sum_congr rfl fun e' _ => ?_
                have hne : e'.1 ≠ f := by simpa using e'.2
                simp [y, hne]
              rw [hsum_y, hLx]
              simp only [y, ↓reduceDIte]
              field_simp [hx₁f_ne]
              ring
            · simp only [y, hf.symm, ↓reduceDIte]; exact hy'e₀
            · intro e
              by_cases hef : e = f
              · subst hef
                simp only [y, ↓reduceDIte]
                have hneg_pos : 0 < -x₁ e := neg_pos.mpr hx₁f
                have hdiv : -(L x₁) / x₁ e = L x₁ / (-x₁ e) := by
                  rw [neg_div, div_neg]
                rw [hdiv]
                exact le_of_lt (div_pos hLx₁_pos hneg_pos)
              · simp only [y, hef, ↓reduceDIte]; exact hy'nn ⟨e, by simp [hef]⟩
      · right
        let y : E → 𝕜 := fun e => if h : e = f then 0 else y' ⟨e, by simp [h]⟩
        refine ⟨y, ?_, ?_, ?_⟩
        · intro x hx
          rw [hsum_split x y]
          simp only [y, ↓reduceDIte, mul_zero, zero_add]
          have hsum_y : ∑ e' : E', x e'.1 * (if h : e'.1 = f then 0 else y' ⟨e'.1, by simp [h]⟩) =
              ∑ e' : E', (resLin x) e' * y' e' := by
            refine Finset.sum_congr rfl fun e' _ => ?_
            have hne : e'.1 ≠ f := by simpa using e'.2
            simp [resLin, hne]
          rw [hsum_y]
          exact hy' (resLin x) ⟨x, hx, rfl⟩
        · simp only [y, hf.symm, ↓reduceDIte]; exact hy'e₀
        · intro e
          by_cases hef : e = f
          · simp [y, hef]
          · simp only [y, hef, ↓reduceDIte]; exact hy'nn ⟨e, by simp [hef]⟩
    · push Not at hother
      by_cases hex : ∃ x ∈ W, x e₀ ≠ 0
      · obtain ⟨x, hx, hxe₀⟩ := hex
        left
        rcases lt_or_gt_of_ne hxe₀ with hneg | hpos
        · refine ⟨-x, W.neg_mem hx, neg_pos.mpr hneg, fun e => ?_⟩
          rw [hother e]; exact le_of_lt (neg_pos.mpr hneg)
        · refine ⟨x, hx, hpos, fun e => ?_⟩
          rw [hother e]; exact le_of_lt hpos
      · push Not at hex
        right
        refine ⟨fun _ => 1, ?_, zero_lt_one, fun _ => zero_le_one⟩
        intro x hx
        have hx0 : ∀ e : E, x e = 0 := fun e => by rw [hother e]; exact hex x hx
        simp [hx0]

/-- Algebraic Farkas lemma for any subspace `W ≤ (E → 𝕜)` over any ordered field `𝕜`. -/
theorem linearSubspace_farkas {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype E] (W : Submodule 𝕜 (E → 𝕜)) (e₀ : E) :
    Xor (∃ x ∈ W, 0 < x e₀ ∧ ∀ e : E, 0 ≤ x e)
      (∃ y ∈ orthSubspace W, 0 < y e₀ ∧ ∀ e : E, 0 ≤ y e) := by
  have hexcl : ¬ ((∃ x ∈ W, 0 < x e₀ ∧ ∀ e : E, 0 ≤ x e) ∧
      (∃ y ∈ orthSubspace W, 0 < y e₀ ∧ ∀ e : E, 0 ≤ y e)) := by
    rintro ⟨⟨x, hx, hxe₀, hxnn⟩, ⟨y, hy, hye₀, hynn⟩⟩
    have hsum0 : ∑ e : E, x e * y e = 0 := hy x hx
    have hpos : 0 < x e₀ * y e₀ := mul_pos hxe₀ hye₀
    have hle : x e₀ * y e₀ ≤ ∑ e : E, x e * y e :=
      Finset.single_le_sum (fun e _ => mul_nonneg (hxnn e) (hynn e)) (Finset.mem_univ e₀)
    linarith
  rcases linearSubspace_farkas_raw (Fintype.card E) rfl W e₀ with hL | hR
  · exact Or.inl ⟨hL, fun hR => hexcl ⟨hL, hR⟩⟩
  · exact Or.inr ⟨hR, fun hL => hexcl ⟨hL, hR⟩⟩

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.linearSubspace_farkas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linearSubspace_farkas

/-- Helper: orthogonal vectors in `E → 𝕜` have orthogonal sign vectors. -/
private lemma orth_signVec_of_dot_zero {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Fintype E] {x y : E → 𝕜} (hdot : ∑ e : E, x e * y e = 0) :
    Orth (signVec x) (signVec y) := by
  by_contra hnot
  rcases exists_pos_nonneg_of_not_orth hnot with ⟨hnn, e₁, he₁⟩ | ⟨hnn, e₁, he₁⟩
  · have hterm_nn : ∀ e : E, 0 ≤ x e * y e := by
      intro e
      by_contra hneg; push Not at hneg
      have : signVec x e * signVec y e = .neg := by
        rw [signVec, signVec, ← Sign.ofOrdered_mul, Sign.ofOrdered_neg hneg]
      exact hnn e this
    have hterm_pos : 0 < x e₁ * y e₁ := by
      rw [signVec, signVec, ← Sign.ofOrdered_mul] at he₁
      exact Sign.ofOrdered_eq_pos_iff.mp he₁
    have hle : x e₁ * y e₁ ≤ ∑ e : E, x e * y e :=
      Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e₁)
    linarith
  · have hterm_nn : ∀ e : E, 0 ≤ (-x e) * y e := by
      intro e
      by_contra hneg; push Not at hneg
      have : (-signVec x) e * signVec y e = .neg := by
        rw [neg_vec_apply, signVec, signVec, ← Sign.ofOrdered_neg_arg, ← Sign.ofOrdered_mul,
          Sign.ofOrdered_neg hneg]
      exact hnn e this
    have hterm_pos : 0 < (-x e₁) * y e₁ := by
      rw [neg_vec_apply, signVec, signVec, ← Sign.ofOrdered_neg_arg, ← Sign.ofOrdered_mul] at he₁
      exact Sign.ofOrdered_eq_pos_iff.mp he₁
    have hdot' : ∑ e : E, (-x e) * y e = 0 := by
      have : ∀ e : E, (-x e) * y e = -(x e * y e) := fun e => by ring
      simp_rw [this, Finset.sum_neg_distrib, hdot, neg_zero]
    have hle : (-x e₁) * y e₁ ≤ ∑ e : E, (-x e) * y e :=
      Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e₁)
    linarith

/-- Exact orthogonal duality for representable oriented matroids over any ordered field `𝕜`:
`(linearSubspaceOM W).dual = linearSubspaceOM (orthSubspace W)`. -/
theorem linearSubspaceOM_dual {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype E] [DecidableEq E] (W : Submodule 𝕜 (E → 𝕜)) :
    (linearSubspaceOM W).dual = linearSubspaceOM (orthSubspace W) := by
  ext Y
  constructor
  · intro hY
    let A : Finset E := Finset.univ.filter fun e => Y e = .neg
    let reorLin : (E → 𝕜) →ₗ[𝕜] (E → 𝕜) :=
      { toFun := fun v e => if e ∈ A then -(v e) else v e
        map_add' := fun u v => by
          funext e; by_cases h : e ∈ A
          · simp [h]; ring
          · simp [h]
        map_smul' := fun c v => by funext e; by_cases h : e ∈ A <;> simp [h] }
    have hreor_sign : ∀ v : E → 𝕜, signVec (reorLin v) = reorVec A (signVec v) := by
      intro v; funext e; by_cases h : e ∈ A
      · simp [signVec, reorLin, reorVec, h, Sign.ofOrdered_neg_arg]
      · simp [signVec, reorLin, reorVec, h]
    have hreor_dot : ∀ u v : E → 𝕜,
        ∑ e : E, reorLin u e * reorLin v e = ∑ e : E, u e * v e := by
      intro u v
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e ∈ A <;> simp [reorLin, h]
    let W' : Submodule 𝕜 (E → 𝕜) := W.map reorLin
    let Y' : E → Sign := reorVec A Y
    have hY'nn : IsNonneg Y' := by
      intro e; unfold Y' reorVec
      split_ifs with heA
      · rw [(Finset.mem_filter.mp heA).2]; decide
      · intro hneg; exact heA (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hneg⟩)
    let R : Finset E := supp Y'
    let E_R := {e : E // e ∈ R}
    let resR : (E → 𝕜) →ₗ[𝕜] (E_R → 𝕜) :=
      { toFun := fun v e => v e.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let W_R : Submodule 𝕜 (E_R → 𝕜) := W'.map resR
    have hex_yr : ∀ r : E_R, ∃ y : E → 𝕜, y ∈ orthSubspace W' ∧
        0 < y r.1 ∧ (∀ e ∈ R, 0 ≤ y e) ∧ (∀ e ∉ R, y e = 0) := by
      intro r
      rcases (linearSubspace_farkas W_R r) with
        ⟨⟨x', hx', hx'r, hx'nn⟩, _⟩ | ⟨⟨y', hy', hy'r, hy'nn⟩, _⟩
      · exfalso
        obtain ⟨x, ⟨x₀, hx₀, rfl⟩, hx'eq⟩ := hx'
        have horth : Orth (signVec (reorLin x₀)) Y' := by
          rw [hreor_sign, orth_reorVec]
          exact hY (signVec x₀) ⟨x₀, hx₀, rfl⟩
        apply not_orth_of_nonneg_prod (X := signVec (reorLin x₀)) (Y := Y') (e₀ := r.1) _ _ horth
        · intro e
          by_cases heR : e ∈ R
          · have hx_nn : 0 ≤ reorLin x₀ e := by
              have h := congrFun hx'eq ⟨e, heR⟩; change reorLin x₀ e = x' ⟨e, heR⟩ at h
              exact h ▸ hx'nn ⟨e, heR⟩
            have hXnn : signVec (reorLin x₀) e ≠ .neg := by
              rw [signVec]
              intro hneg
              have := Sign.ofOrdered_eq_neg_iff.mp hneg
              linarith
            exact Sign.ne_neg_of_ne_neg_mul hXnn (hY'nn e)
          · have hY'e : Y' e = .zero := by
              by_contra hne; exact heR (mem_supp.mpr hne)
            rw [hY'e, Sign.mul_zero']; decide
        · have hxr : 0 < reorLin x₀ r.1 := by
            have h := congrFun hx'eq r; change reorLin x₀ r.1 = x' r at h; exact h ▸ hx'r
          have hXr : signVec (reorLin x₀) r.1 = .pos := Sign.ofOrdered_pos hxr
          have hY'r : Y' r.1 = .pos := by
            have hne : Y' r.1 ≠ .zero := mem_supp.mp r.2
            cases hv : Y' r.1 with
            | neg => exact absurd hv (hY'nn r.1)
            | zero => exact absurd hv hne
            | pos => rfl
          rw [hXr, hY'r]; rfl
      · let y : E → 𝕜 := fun e => if h : e ∈ R then y' ⟨e, h⟩ else 0
        refine ⟨y, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hsum_eq : ∑ e : E, x e * y e = ∑ e : E_R, resR x e * y' e := by
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            · refine Finset.sum_bij (fun e he => ⟨e, he⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun e _ => ⟨e.1, e.2, Subtype.ext rfl⟩) (fun e he => by simp [y, resR, he])
            · intro e _ heR; simp [y, heR]
          rw [hsum_eq]
          exact hy' (resR x) ⟨x, hx, rfl⟩
        · simp only [y, r.2, ↓reduceDIte]; exact hy'r
        · intro e heR; simp only [y, heR, ↓reduceDIte]; exact hy'nn ⟨e, heR⟩
        · intro e heR; simp [y, heR]
    choose yr hyr_orth hyr_pos hyr_nn hyr_zero using hex_yr
    let y' : E → 𝕜 := ∑ r : E_R, yr r
    have hy'_orth : y' ∈ orthSubspace W' :=
      (orthSubspace W').sum_mem fun r _ => hyr_orth r
    have hy'_sign : signVec y' = Y' := by
      funext e
      by_cases heR : e ∈ R
      · have hpos : 0 < y' e := by
          simp only [y', Finset.sum_apply]
          have hle : yr ⟨e, heR⟩ e ≤ ∑ r : E_R, yr r e :=
            Finset.single_le_sum (fun r _ => hyr_nn r e heR) (Finset.mem_univ (⟨e, heR⟩ : E_R))
          linarith [hyr_pos ⟨e, heR⟩]
        have hY'e : Y' e = .pos := by
          have hne : Y' e ≠ .zero := mem_supp.mp heR
          cases hv : Y' e with
          | neg => exact absurd hv (hY'nn e)
          | zero => exact absurd hv hne
          | pos => rfl
        rw [signVec, Sign.ofOrdered_pos hpos, hY'e]
      · have hzero : y' e = 0 := by
          simp only [y', Finset.sum_apply]
          exact Finset.sum_eq_zero fun r _ => hyr_zero r e heR
        have hY'e : Y' e = .zero := by
          by_contra hne; exact heR (mem_supp.mpr hne)
        rw [signVec, hzero, Sign.ofOrdered_zero, hY'e]
    refine ⟨reorLin y', ?_, ?_⟩
    · intro x hx
      rw [← hreor_dot x (reorLin y')]
      have hinv : reorLin (reorLin y') = y' := by
        funext e; by_cases h : e ∈ A <;> simp [reorLin, h]
      rw [hinv]
      exact hy'_orth (reorLin x) ⟨x, hx, rfl⟩
    · rw [hreor_sign, hy'_sign]
      exact (reorVec_invol A Y).symm
  · rintro ⟨y, hy, rfl⟩ X ⟨x, hx, rfl⟩
    exact orth_signVec_of_dot_zero (hy x hx)

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.linearSubspaceOM_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linearSubspaceOM_dual

end LinearSubspaceOM

section GraphicOMAndDigraphMinty

/-- A finite directed multigraph (self-loops and parallel arcs allowed). -/
structure MultiDigraph (V A : Type*) where
  /-- Source (tail) vertex of each arc. -/
  src : A → V
  /-- Target (head) vertex of each arc. -/
  tgt : A → V

variable {V A : Type*}

/-- Integer coboundary sign vector `δ_D(φ)(a) = sign(φ(tgt a) - φ(src a))`. -/
def coboundaryInt (D : MultiDigraph V A) (φ : V → ℤ) : A → Sign :=
  fun a => Sign.ofInt (φ (D.tgt a) - φ (D.src a))

/-- Signed cut vector `signedCut D U` leaving shore `U : Finset V`. -/
def signedCut [DecidableEq V] (D : MultiDigraph V A) (U : Finset V) : A → Sign :=
  fun a =>
    if D.src a ∈ U ∧ D.tgt a ∉ U then .pos
    else if D.src a ∉ U ∧ D.tgt a ∈ U then .neg
    else .zero

/-- Arcs leaving shore `U` (`δ⁺(U)`). -/
def outArcs [DecidableEq V] [Fintype A] (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∈ U ∧ D.tgt a ∉ U

/-- Arcs entering shore `U` (`δ⁻(U)`). -/
def inArcs [DecidableEq V] [Fintype A] (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∉ U ∧ D.tgt a ∈ U

/-- Dicut shore predicate: nonempty outgoing cut with zero incoming arcs. -/
def IsDicutShore [DecidableEq V] [Fintype A] (D : MultiDigraph V A) (U : Finset V) : Prop :=
  (outArcs D U).Nonempty ∧ inArcs D U = ∅

/-- Linear coboundary map `δ_D : (V → 𝕜) →ₗ[𝕜] (A → 𝕜)`. -/
def coboundaryMap (𝕜 : Type*) [Field 𝕜] (D : MultiDigraph V A) : (V → 𝕜) →ₗ[𝕜] (A → 𝕜) where
  toFun := fun φ a => φ (D.tgt a) - φ (D.src a)
  map_add' := fun φ ψ => by funext a; simp only [Pi.add_apply]; ring
  map_smul' := fun c φ => by
    funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Cut (coboundary) subspace `W_cut(D, 𝕜) = range(δ_D) ≤ (A → 𝕜)`. -/
def cutSubspace (𝕜 : Type*) [Field 𝕜] (D : MultiDigraph V A) : Submodule 𝕜 (A → 𝕜) :=
  LinearMap.range (coboundaryMap 𝕜 D)

/-- Graphic covector set `{δ_D(φ) | φ : V → ℤ}`. -/
def graphicCovectors (D : MultiDigraph V A) : Set (A → Sign) :=
  {X | ∃ φ : V → ℤ, X = coboundaryInt D φ}

private lemma signedCut_eq_coboundaryInt [DecidableEq V] (D : MultiDigraph V A) (U : Finset V) :
    signedCut D U = coboundaryInt D (fun v => if v ∈ U then 0 else 1) := by
  funext a
  unfold signedCut coboundaryInt Sign.ofInt
  by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U <;> simp [hs, ht]

/-- Direct integer-potential proof that `graphicCovectors D` satisfies `(V0)–(V3)`. -/
theorem graphicOM_is_om [Fintype A] [DecidableEq A] (D : MultiDigraph V A) :
    IsCovectorSystem (graphicCovectors D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_⟩
    funext a; simp [coboundaryInt, Sign.ofInt]
  · rintro X ⟨φ, rfl⟩
    refine ⟨fun v => -φ v, ?_⟩
    funext a
    simp only [neg_vec_apply, coboundaryInt, Sign.ofInt_eq_ofOrdered_rat, Int.cast_sub,
      Int.cast_neg]
    have heq : (-(φ (D.tgt a) : ℚ)) - (-(φ (D.src a) : ℚ)) = -((φ (D.tgt a) : ℚ) - φ (D.src a)) :=
      by ring
    rw [heq, Sign.ofOrdered_neg_arg]
  · rintro X Y ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    let M : ℤ := 1 + ∑ a : A, |ψ (D.tgt a) - ψ (D.src a)|
    refine ⟨fun v => M * φ v + ψ v, ?_⟩
    have hM_ge : ∀ a : A, 1 + |ψ (D.tgt a) - ψ (D.src a)| ≤ M := by
      intro a
      have hterm : |ψ (D.tgt a) - ψ (D.src a)| ≤ ∑ b : A, |ψ (D.tgt b) - ψ (D.src b)| :=
        Finset.single_le_sum (f := fun b => |ψ (D.tgt b) - ψ (D.src b)|)
          (fun b _ => abs_nonneg _) (Finset.mem_univ a)
      linarith
    funext a
    have hdiff : (M * φ (D.tgt a) + ψ (D.tgt a)) - (M * φ (D.src a) + ψ (D.src a)) =
        M * (φ (D.tgt a) - φ (D.src a)) + (ψ (D.tgt a) - ψ (D.src a)) := by ring
    simp only [comp, coboundaryInt, hdiff]
    rcases lt_trichotomy (φ (D.tgt a) - φ (D.src a)) 0 with hneg | hzero | hpos
    · have hle : φ (D.tgt a) - φ (D.src a) ≤ -1 := by omega
      have hM_pos : 0 < M := by
        have := hM_ge a; have := abs_nonneg (ψ (D.tgt a) - ψ (D.src a)); linarith
      have hmul : M * (φ (D.tgt a) - φ (D.src a)) ≤ -M := by nlinarith
      have habs : ψ (D.tgt a) - ψ (D.src a) ≤ |ψ (D.tgt a) - ψ (D.src a)| := le_abs_self _
      have hsum_neg : M * (φ (D.tgt a) - φ (D.src a)) + (ψ (D.tgt a) - ψ (D.src a)) < 0 := by
        linarith [hM_ge a]
      have h1 : Sign.ofInt (φ (D.tgt a) - φ (D.src a)) = .neg := by
        rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_neg (by exact_mod_cast hneg)
      have h2 : Sign.ofInt (M * (φ (D.tgt a) - φ (D.src a)) + (ψ (D.tgt a) - ψ (D.src a))) =
          .neg := by
        rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_neg (by exact_mod_cast hsum_neg)
      simp [h1, h2]
    · simp [hzero, Sign.ofInt]
    · have hge : 1 ≤ φ (D.tgt a) - φ (D.src a) := by omega
      have hM_pos : 0 < M := by
        have := hM_ge a; have := abs_nonneg (ψ (D.tgt a) - ψ (D.src a)); linarith
      have hmul : M ≤ M * (φ (D.tgt a) - φ (D.src a)) := by nlinarith
      have habs : -(ψ (D.tgt a) - ψ (D.src a)) ≤ |ψ (D.tgt a) - ψ (D.src a)| := neg_le_abs _
      have hsum_pos : 0 < M * (φ (D.tgt a) - φ (D.src a)) + (ψ (D.tgt a) - ψ (D.src a)) := by
        linarith [hM_ge a]
      have h1 : Sign.ofInt (φ (D.tgt a) - φ (D.src a)) = .pos := by
        rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_pos (by exact_mod_cast hpos)
      have h2 : Sign.ofInt (M * (φ (D.tgt a) - φ (D.src a)) + (ψ (D.tgt a) - ψ (D.src a))) =
          .pos := by
        rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_pos (by exact_mod_cast hsum_pos)
      simp [h1, h2]
  · rintro X Y ⟨φ, rfl⟩ ⟨ψ, rfl⟩ e he
    let dφ : ℤ := φ (D.tgt e) - φ (D.src e)
    let dψ : ℤ := ψ (D.tgt e) - ψ (D.src e)
    have he_prod : Sign.ofInt dφ * Sign.ofInt dψ = .neg := mem_sep.mp he
    have hcases : (0 < dφ ∧ dψ < 0) ∨ (dφ < 0 ∧ 0 < dψ) := by
      rcases (Sign.mul_eq_neg_iff (Sign.ofInt dφ) (Sign.ofInt dψ)).mp he_prod with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sign.ofInt_eq_ofOrdered_rat, Sign.ofOrdered_eq_pos_iff] at h1
        rw [Sign.ofInt_eq_ofOrdered_rat, Sign.ofOrdered_eq_neg_iff] at h2
        exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · rw [Sign.ofInt_eq_ofOrdered_rat, Sign.ofOrdered_eq_neg_iff] at h1
        rw [Sign.ofInt_eq_ofOrdered_rat, Sign.ofOrdered_eq_pos_iff] at h2
        exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have ha_pos : 0 < |dψ| := by
      rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> exact abs_pos.mpr (by omega)
    have hb_pos : 0 < |dφ| := by
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> exact abs_pos.mpr (by omega)
    let χ : V → ℤ := fun v => |dψ| * φ v + |dφ| * ψ v
    refine ⟨coboundaryInt D χ, ⟨χ, rfl⟩, ?_, ?_⟩
    · have hze : χ (D.tgt e) - χ (D.src e) = 0 := by
        have hlin : χ (D.tgt e) - χ (D.src e) = |dψ| * dφ + |dφ| * dψ := by
          dsimp [χ, dφ, dψ]; ring
        rw [hlin]
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_neg h2, abs_of_pos h1]; ring
        · rw [abs_of_pos h2, abs_of_neg h1]; ring
      simp [coboundaryInt, hze, Sign.ofInt]
    · intro f hf
      have hlin : χ (D.tgt f) - χ (D.src f) =
          |dψ| * (φ (D.tgt f) - φ (D.src f)) + |dφ| * (ψ (D.tgt f) - ψ (D.src f)) := by
        dsimp [χ]; ring
      have hf_not : coboundaryInt D φ f * coboundaryInt D ψ f ≠ .neg :=
        fun h => hf (mem_sep.mpr h)
      simp only [coboundaryInt, comp, hlin]
      rcases lt_trichotomy (φ (D.tgt f) - φ (D.src f)) 0 with hneg | hzero | hpos
      · have h1 : Sign.ofInt (φ (D.tgt f) - φ (D.src f)) = .neg := by
          rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_neg (by exact_mod_cast hneg)
        have hψ_le : ψ (D.tgt f) - ψ (D.src f) ≤ 0 := by
          by_contra hposψ; push Not at hposψ
          have h2 : Sign.ofInt (ψ (D.tgt f) - ψ (D.src f)) = .pos := by
            rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_pos (by exact_mod_cast hposψ)
          exact hf_not (by simp only [coboundaryInt, h1, h2]; rfl)
        have hsum :
            |dψ| * (φ (D.tgt f) - φ (D.src f)) + |dφ| * (ψ (D.tgt f) - ψ (D.src f)) < 0 := by
          nlinarith
        have h2 : Sign.ofInt (|dψ| * (φ (D.tgt f) - φ (D.src f)) +
            |dφ| * (ψ (D.tgt f) - ψ (D.src f))) = .neg := by
          rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_neg (by exact_mod_cast hsum)
        simp [h1, h2]
      · simp only [hzero, mul_zero, zero_add]
        have h0 : Sign.ofInt 0 = .zero := rfl
        simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, Sign.ofInt_eq_ofOrdered_rat,
          Int.cast_mul, Sign.ofOrdered_mul]
        have hq : (0 : ℚ) < ((|dφ| : ℤ) : ℚ) := by exact_mod_cast hb_pos
        rw [Sign.ofOrdered_pos hq, Sign.pos_mul']
      · have h1 : Sign.ofInt (φ (D.tgt f) - φ (D.src f)) = .pos := by
          rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_pos (by exact_mod_cast hpos)
        have hψ_ge : 0 ≤ ψ (D.tgt f) - ψ (D.src f) := by
          by_contra hnegψ; push Not at hnegψ
          have h2 : Sign.ofInt (ψ (D.tgt f) - ψ (D.src f)) = .neg := by
            rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_neg (by exact_mod_cast hnegψ)
          exact hf_not (by simp only [coboundaryInt, h1, h2]; rfl)
        have hsum :
            0 < |dψ| * (φ (D.tgt f) - φ (D.src f)) + |dφ| * (ψ (D.tgt f) - ψ (D.src f)) := by
          nlinarith
        have h2 : Sign.ofInt (|dψ| * (φ (D.tgt f) - φ (D.src f)) +
            |dφ| * (ψ (D.tgt f) - ψ (D.src f))) = .pos := by
          rw [Sign.ofInt_eq_ofOrdered_rat]; exact Sign.ofOrdered_pos (by exact_mod_cast hsum)
        simp [h1, h2]

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.graphicOM_is_om' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graphicOM_is_om

/-- Canonical graphic oriented matroid `OM(D)` of a finite multidigraph `D`. -/
def graphicOM [Fintype A] [DecidableEq A] (D : MultiDigraph V A) : OrientedMatroid A :=
  let h := graphicOM_is_om D
  ⟨graphicCovectors D, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Exact equivalence between the integer-potential graphic oriented matroid `graphicOM D`
and the rational coboundary-subspace oriented matroid `linearSubspaceOM (cutSubspace ℚ D)`. -/
theorem graphicOM_eq_linearSubspaceOM [Finite V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) :
    graphicOM D = linearSubspaceOM (cutSubspace ℚ D) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  ext X
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨coboundaryMap ℚ D (fun v => (φ v : ℚ)), ⟨fun v => (φ v : ℚ), rfl⟩, ?_⟩
    funext a
    simp [coboundaryInt, coboundaryMap, signVec, Sign.ofInt_eq_ofOrdered_rat]
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    let d : ℕ := ∏ v : V, (φ v).den
    have hd_pos : 0 < d := Finset.prod_pos fun v _ => (φ v).pos
    let ψ : V → ℤ := fun v => (φ v).num * ∏ u ∈ Finset.univ.erase v, ((φ u).den : ℤ)
    have hψ_cast : ∀ v : V, (ψ v : ℚ) = (d : ℚ) * φ v := by
      intro v
      have hden_ne : ((φ v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (φ v).pos)
      have hd_eq : (d : ℚ) = ((φ v).den : ℚ) * ∏ u ∈ Finset.univ.erase v, ((φ u).den : ℚ) := by
        dsimp only [d]
        rw [← Finset.mul_prod_erase Finset.univ (fun u => (φ u).den) (Finset.mem_univ v)]
        push_cast; rfl
      have hrat : ((φ v).den : ℚ) * φ v = ((φ v).num : ℚ) := by
        have hnd := Rat.num_div_den (φ v)
        calc ((φ v).den : ℚ) * φ v
            = ((φ v).den : ℚ) * (((φ v).num : ℚ) / ((φ v).den : ℚ)) := by rw [hnd]
          _ = ((φ v).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc (ψ v : ℚ)
          = ((φ v).num : ℚ) * ∏ u ∈ Finset.univ.erase v, ((φ u).den : ℚ) := by
            simp [ψ]
        _ = (((φ v).den : ℚ) * φ v) * ∏ u ∈ Finset.univ.erase v, ((φ u).den : ℚ) := by
            rw [hrat]
        _ = (((φ v).den : ℚ) * ∏ u ∈ Finset.univ.erase v, ((φ u).den : ℚ)) * φ v := by ring
        _ = (d : ℚ) * φ v := by rw [← hd_eq]
    refine ⟨ψ, ?_⟩
    funext a
    simp only [signVec, coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, coboundaryInt,
      Sign.ofInt_eq_ofOrdered_rat, Int.cast_sub, hψ_cast]
    have hfac : (d : ℚ) * φ (D.tgt a) - (d : ℚ) * φ (D.src a) =
        (d : ℚ) * (φ (D.tgt a) - φ (D.src a)) := by ring
    rw [hfac, Sign.ofOrdered_mul, Sign.ofOrdered_pos (Nat.cast_pos.mpr hd_pos), Sign.pos_mul']

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.graphicOM_eq_linearSubspaceOM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graphicOM_eq_linearSubspaceOM

/-- Directed endpoints `(start, end)` of a signed arc step `(a, dir)`. -/
def stepEnd (D : MultiDigraph V A) (step : A × Bool) : V × V :=
  if step.2 then (D.src step.1, D.tgt step.1) else (D.tgt step.1, D.src step.1)

/-- Predicate that a list of signed steps forms a valid walk from `u` to `v`. -/
def IsSignedWalk (D : MultiDigraph V A) : V → V → List (A × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: ws => (stepEnd D s).1 = u ∧ IsSignedWalk D (stepEnd D s).2 v ws

/-- Ordered list of vertices visited along a signed walk starting at `u`. -/
def walkVerts (D : MultiDigraph V A) (u : V) : List (A × Bool) → List V
  | [] => [u]
  | s :: ws => u :: walkVerts D (stepEnd D s).2 ws

/-- Signed cycle vector associated with closing a walk `w` from `D.tgt e₀` to `D.src e₀` by `e₀`. -/
def signedCycleVec [DecidableEq A] (e₀ : A) (w : List (A × Bool)) : A → Sign :=
  fun a =>
    if a = e₀ then .pos
    else if (a, true) ∈ w then .pos
    else if (a, false) ∈ w then .neg
    else .zero

/-- A vertex-simple signed walk from `D.tgt e₀` to `D.src e₀` avoiding `e₀`. -/
def IsSimpleClosingWalk (D : MultiDigraph V A) (e₀ : A) (w : List (A × Bool)) : Prop :=
  IsSignedWalk D (D.tgt e₀) (D.src e₀) w ∧
    (walkVerts D (D.tgt e₀) w).Nodup ∧
    ∀ s ∈ w, s.1 ≠ e₀

/-- Elementary signed cycle of `D`: vector of a closed vertex-simple signed walk (up to sign). -/
def IsElementarySignedCycle [DecidableEq A] (D : MultiDigraph V A) (C : A → Sign) : Prop :=
  ∃ (e₀ : A) (w : List (A × Bool)),
    IsSimpleClosingWalk D e₀ w ∧ (C = signedCycleVec e₀ w ∨ C = -signedCycleVec e₀ w)

/-- Elementary signed cut (bond) of `D`: support-minimal nonzero `signedCut D U`. -/
def IsElementarySignedCut [DecidableEq V] [Fintype A] (D : MultiDigraph V A) (K : A → Sign) :
    Prop :=
  (∃ U : Finset V, K = signedCut D U) ∧
    (K ≠ fun _ => .zero) ∧
    ∀ U' : Finset V, signedCut D U' ≠ (fun _ => .zero) →
      supp (signedCut D U') ⊆ supp K → supp (signedCut D U') = supp K

private lemma walkVerts_mem_head (D : MultiDigraph V A) (u : V) (w : List (A × Bool)) :
    u ∈ walkVerts D u w := by
  cases w <;> simp [walkVerts]

private lemma walkVerts_mem_end (D : MultiDigraph V A) {u v : V} {w : List (A × Bool)}
    (hw : IsSignedWalk D u v w) : v ∈ walkVerts D u w := by
  induction w generalizing u with
  | nil => simp [IsSignedWalk] at hw; simp [walkVerts, hw]
  | cons s ws ih =>
    obtain ⟨_, hws⟩ := hw
    exact List.mem_cons_of_mem u (ih hws)

private lemma walkVerts_mem_step_ends (D : MultiDigraph V A) {u v : V} {w : List (A × Bool)}
    (hw : IsSignedWalk D u v w) {s : A × Bool} (hs : s ∈ w) :
    (stepEnd D s).1 ∈ walkVerts D u w ∧ (stepEnd D s).2 ∈ walkVerts D u w := by
  induction w generalizing u with
  | nil => simp at hs
  | cons s₀ ws ih =>
    obtain ⟨h1, hws⟩ := hw
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨by rw [h1]; exact walkVerts_mem_head D u (s :: ws),
        List.mem_cons_of_mem u (walkVerts_mem_head D (stepEnd D s).2 ws)⟩
    · obtain ⟨ha, hb⟩ := ih hws hmem
      exact ⟨List.mem_cons_of_mem u ha, List.mem_cons_of_mem u hb⟩

private lemma exists_suffix_of_mem_walkVerts (D : MultiDigraph V A) {u v y : V}
    {w : List (A × Bool)} (hw : IsSignedWalk D u v w) (hy : y ∈ walkVerts D u w) :
    ∃ w' : List (A × Bool), w'.length ≤ w.length ∧ (∀ s ∈ w', s ∈ w) ∧ IsSignedWalk D y v w' := by
  induction w generalizing u with
  | nil =>
    simp only [walkVerts, List.mem_singleton] at hy
    subst hy
    exact ⟨[], le_rfl, fun _ h => h, hw⟩
  | cons s ws ih =>
    obtain ⟨h1, hws⟩ := hw
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨s :: ws, le_rfl, fun _ h => h, ⟨h1, hws⟩⟩
    · obtain ⟨w', hlen, hsub, hw'⟩ := ih hws hmem
      exact ⟨w', Nat.le_succ_of_le hlen, fun t ht => List.mem_cons_of_mem s (hsub t ht), hw'⟩

private lemma exists_nodup_subwalk (D : MultiDigraph V A) {u v : V} (P : A × Bool → Prop)
    {w : List (A × Bool)} (hw : IsSignedWalk D u v w) (hP : ∀ s ∈ w, P s) :
    ∃ w' : List (A × Bool), IsSignedWalk D u v w' ∧ (walkVerts D u w').Nodup ∧
      (∀ s ∈ w', P s) := by
  classical
  have hex : ∃ n : ℕ, ∃ w' : List (A × Bool),
      w'.length = n ∧ IsSignedWalk D u v w' ∧ (∀ s ∈ w', P s) :=
    ⟨w.length, w, rfl, hw, hP⟩
  let nmin := Nat.find hex
  obtain ⟨w', hlen, hw', hPw'⟩ := Nat.find_spec hex
  refine ⟨w', hw', ?_, hPw'⟩
  by_contra hnot
  have hshorter : ∀ (x : V) (l : List (A × Bool)),
      IsSignedWalk D x v l → ¬ (walkVerts D x l).Nodup →
      ∃ l' : List (A × Bool), l'.length < l.length ∧ (∀ s ∈ l', s ∈ l) ∧ IsSignedWalk D x v l' := by
    intro x l
    induction l generalizing x with
    | nil => intro _ hnd; exact absurd (List.nodup_singleton x) hnd
    | cons s ws ih =>
      intro hl hnd
      obtain ⟨h1, hws⟩ := hl
      rw [walkVerts, List.nodup_cons] at hnd
      by_cases hws_nd : (walkVerts D (stepEnd D s).2 ws).Nodup
      · have hxmem : x ∈ walkVerts D (stepEnd D s).2 ws := by
          by_contra hnotmem; exact hnd ⟨hnotmem, hws_nd⟩
        obtain ⟨l', hl'len, hl'sub, hl'walk⟩ := exists_suffix_of_mem_walkVerts D hws hxmem
        exact ⟨l', Nat.lt_succ_of_le hl'len, fun t ht => List.mem_cons_of_mem s (hl'sub t ht),
          hl'walk⟩
      · obtain ⟨l', hl'len, hl'sub, hl'walk⟩ := ih (stepEnd D s).2 hws hws_nd
        exact ⟨s :: l', Nat.succ_lt_succ hl'len,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem s (hl'sub t hmem),
          ⟨h1, hl'walk⟩⟩
  obtain ⟨w'', hlt, hsub, hw''⟩ := hshorter u w' hw' hnot
  have hlt_min : w''.length < nmin := by dsimp only [nmin]; omega
  exact Nat.find_min hex hlt_min ⟨w'', rfl, hw'', fun s hs => hPw' s (hsub s hs)⟩

private lemma arcs_nodup_of_walkVerts_nodup (D : MultiDigraph V A) {u v : V}
    {w : List (A × Bool)} (hw : IsSignedWalk D u v w) (hnd : (walkVerts D u w).Nodup) :
    (w.map Prod.fst).Nodup := by
  induction w generalizing u with
  | nil => simp
  | cons s ws ih =>
    obtain ⟨h1, hws⟩ := hw
    rw [walkVerts, List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hws hnd.2⟩
    intro hmem
    obtain ⟨s', hs'mem, hs'eq⟩ := List.mem_map.mp hmem
    obtain ⟨he1, he2⟩ := walkVerts_mem_step_ends D hws hs'mem
    have humem : u ∈ walkVerts D (stepEnd D s).2 ws := by
      rw [← h1]
      cases hs2 : s.2 <;> cases hs'2 : s'.2 <;>
        simp only [stepEnd, hs2, hs'2, ↓reduceIte, Bool.false_eq_true, hs'eq] at he1 he2 ⊢
      · exact he1
      · exact he2
      · exact he2
      · exact he1
    exact hnd.1 humem

private lemma walkVerts_append_cons (D : MultiDigraph V A) {u v : V}
    {w₁ w₂ : List (A × Bool)} {s : A × Bool} (hw : IsSignedWalk D u v (w₁ ++ s :: w₂)) :
    walkVerts D u (w₁ ++ s :: w₂) = walkVerts D u w₁ ++ walkVerts D (stepEnd D s).2 w₂ ∧
    IsSignedWalk D u (stepEnd D s).1 w₁ ∧
    IsSignedWalk D (stepEnd D s).2 v w₂ := by
  induction w₁ generalizing u with
  | nil =>
    obtain ⟨h1, h2⟩ := hw
    exact ⟨rfl, h1.symm, h2⟩
  | cons s₀ ws ih =>
    obtain ⟨h1, hws⟩ := hw
    obtain ⟨hv, hw1, hw2⟩ := ih hws
    exact ⟨by simp [walkVerts, hv], ⟨h1, hw1⟩, hw2⟩

private lemma walk_potential_telescope (D : MultiDigraph V A) (φ : V → ℤ) {u v : V}
    {w : List (A × Bool)} (hw : IsSignedWalk D u v w) :
    (w.map fun s => (if s.2 then (1 : ℤ) else -1) * (φ (D.tgt s.1) - φ (D.src s.1))).sum =
      φ v - φ u := by
  induction w generalizing u with
  | nil =>
    simp [IsSignedWalk] at hw
    simp [hw]
  | cons s ws ih =>
    obtain ⟨h1, hws⟩ := hw
    rw [List.map_cons, List.sum_cons, ih hws]
    cases hs : s.2 <;> simp only [stepEnd, hs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
      rw [← h1] <;> ring

private lemma signedCycleVec_mem_dual [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    {e₀ : A} {w : List (A × Bool)} (hw : IsSimpleClosingWalk D e₀ w) :
    signedCycleVec e₀ w ∈ (graphicOM D).dual.covectors := by
  rintro X ⟨φ, rfl⟩
  have hnd_arcs : (w.map Prod.fst).Nodup := arcs_nodup_of_walkVerts_nodup D hw.1 hw.2.1
  have hsum_w :
      ∑ a ∈ (w.map Prod.fst).toFinset,
        (signedCycleVec e₀ w a).toInt * (φ (D.tgt a) - φ (D.src a)) =
      (w.map fun s => (if s.2 then (1 : ℤ) else -1) * (φ (D.tgt s.1) - φ (D.src s.1))).sum := by
    have haux : ∀ l : List (A × Bool),
        (l.map Prod.fst).Nodup → (∀ s ∈ l, s.1 ≠ e₀) → (∀ s ∈ l, s ∈ w) →
        (∀ s ∈ l, ∀ b : Bool, (s.1, b) ∈ w → b = s.2) →
        ∑ a ∈ (l.map Prod.fst).toFinset,
          (signedCycleVec e₀ w a).toInt * (φ (D.tgt a) - φ (D.src a)) =
        (l.map fun s => (if s.2 then (1 : ℤ) else -1) * (φ (D.tgt s.1) - φ (D.src s.1))).sum := by
      intro l
      induction l with
      | nil => intro _ _ _ _; simp
      | cons s ls ih =>
        intro hnd hne hsub huniq
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        rw [List.map_cons, List.sum_cons]
        congr 1
        · have hsne : s.1 ≠ e₀ := hne s List.mem_cons_self
          have hsw : s ∈ w := hsub s List.mem_cons_self
          cases hs2 : s.2
          · have hnottrue : (s.1, true) ∉ w := by
              intro ht
              have := huniq s List.mem_cons_self true ht
              rw [hs2] at this; exact absurd this (by decide)
            have hfalse : (s.1, false) ∈ w := by rwa [← hs2]
            simp [signedCycleVec, hsne, hnottrue, hfalse, Sign.toInt]
          · have htrue : (s.1, true) ∈ w := by rwa [← hs2]
            simp [signedCycleVec, hsne, htrue, Sign.toInt]
        · exact ih hnd.2 (fun t ht => hne t (List.mem_cons_of_mem s ht))
            (fun t ht => hsub t (List.mem_cons_of_mem s ht))
            (fun t ht => huniq t (List.mem_cons_of_mem s ht))
    refine haux w hnd_arcs hw.2.2 (fun _ h => h) ?_
    intro s hs b hb
    have huniq_list : ∀ l : List (A × Bool), (l.map Prod.fst).Nodup →
        ∀ p q, p ∈ l → q ∈ l → p.1 = q.1 → p = q := by
      intro l
      induction l with
      | nil => intro _ _ _ hp; simp at hp
      | cons x xs ih =>
        intro hnd p q hp hq hpq
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨q, hq', hpq.symm⟩)
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨p, hp', hpq⟩)
        · exact ih hnd.2 p q hp' hq' hpq
    have := huniq_list w hnd_arcs (s.1, b) s hb hs rfl
    exact congrArg Prod.snd this
  have hdot : ∑ a : A, (signedCycleVec e₀ w a).toInt * (φ (D.tgt a) - φ (D.src a)) = 0 := by
    let S : Finset A := insert e₀ (w.map Prod.fst).toFinset
    have hS : ∑ a : A, (signedCycleVec e₀ w a).toInt * (φ (D.tgt a) - φ (D.src a)) =
        ∑ a ∈ S, (signedCycleVec e₀ w a).toInt * (φ (D.tgt a) - φ (D.src a)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS => ?_
      have hane : a ≠ e₀ := fun h => haS (h ▸ Finset.mem_insert_self _ _)
      have hanot : a ∉ w.map Prod.fst := fun h =>
        haS (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
      have hnt : (a, true) ∉ w := fun h => hanot (List.mem_map.mpr ⟨(a, true), h, rfl⟩)
      have hnf : (a, false) ∉ w := fun h => hanot (List.mem_map.mpr ⟨(a, false), h, rfl⟩)
      simp [signedCycleVec, hane, hnt, hnf, Sign.toInt]
    have he₀not : e₀ ∉ (w.map Prod.fst).toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hmem
      exact hw.2.2 s hs hseq
    rw [hS, Finset.sum_insert he₀not, hsum_w, walk_potential_telescope D φ hw.1]
    simp only [signedCycleVec, ↓reduceIte, Sign.toInt]
    ring
  have hdot_rat : ∑ a : A, ((φ (D.tgt a) - φ (D.src a) : ℤ) : ℚ) *
      ((signedCycleVec e₀ w a).toInt : ℚ) = 0 := by
    have hcomm : ∑ a : A, (φ (D.tgt a) - φ (D.src a)) * (signedCycleVec e₀ w a).toInt = 0 := by
      simpa [mul_comm] using hdot
    exact_mod_cast hcomm
  have hsign_int : ∀ s : Sign, Sign.ofOrdered (s.toInt : ℚ) = s := by
    intro s; cases s <;> simp [Sign.toInt, Sign.ofOrdered]
  have h1 : coboundaryInt D φ = signVec (fun a => ((φ (D.tgt a) - φ (D.src a) : ℤ) : ℚ)) := by
    funext a; simp [coboundaryInt, signVec, Sign.ofInt_eq_ofOrdered_rat]
  have h2 : signedCycleVec e₀ w = signVec (fun a => ((signedCycleVec e₀ w a).toInt : ℚ)) := by
    funext a; simp [signVec, hsign_int]
  rw [h1, h2]
  exact orth_signVec_of_dot_zero hdot_rat

private lemma signedCycleVec_isCircuit [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) {e₀ : A} {w : List (A × Bool)} (hw : IsSimpleClosingWalk D e₀ w) :
    IsCircuit (graphicOM D) (signedCycleVec e₀ w) := by
  classical
  have hmem : signedCycleVec e₀ w ∈ (graphicOM D).dual.covectors :=
    signedCycleVec_mem_dual D hw
  have hne : signedCycleVec e₀ w ≠ fun _ => .zero := by
    intro h0
    have := congrFun h0 e₀
    simp [signedCycleVec] at this
  refine ⟨hmem, hne, ?_⟩
  intro Y hY hYne hYsub
  by_contra hneq
  have hex : ∃ a ∈ supp (signedCycleVec e₀ w), Y a = .zero := by
    by_contra hall; push Not at hall
    exact hneq (Finset.Subset.antisymm hYsub fun a ha => mem_supp.mpr (hall a ha))
  have hsupp_eq : supp (signedCycleVec e₀ w) = insert e₀ (w.map Prod.fst).toFinset := by
    ext a
    simp only [mem_supp, signedCycleVec, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    by_cases hae : a = e₀
    · simp [hae]
    · simp only [hae, ↓reduceIte, false_or]
      constructor
      · intro hne0
        split_ifs at hne0 with h1 h2
        · exact ⟨(a, true), h1, rfl⟩
        · exact ⟨(a, false), h2, rfl⟩
        · exact absurd rfl hne0
      · rintro ⟨⟨a', b⟩, hmem, rfl⟩
        cases b
        · split_ifs <;> simp_all
        · simp [hmem]
  have hcut_kills : ∀ (w₁ w₂ : List (A × Bool)) (s : A × Bool),
      w = w₁ ++ s :: w₂ →
      let U : Finset V := (walkVerts D (D.tgt e₀) w₁).toFinset
      (signedCut D U e₀ ≠ .zero) ∧
      (signedCut D U s.1 ≠ .zero) ∧
      (∀ t ∈ w₁, signedCut D U t.1 = .zero) ∧
      (∀ t ∈ w₂, signedCut D U t.1 = .zero) := by
    intro w₁ w₂ s hw_split
    have hsplit := walkVerts_append_cons D (hw_split ▸ hw.1)
    have hnd_split : (walkVerts D (D.tgt e₀) w₁ ++ walkVerts D (stepEnd D s).2 w₂).Nodup :=
      hsplit.1 ▸ (hw_split ▸ hw.2.1)
    have hdisj : ∀ x ∈ walkVerts D (D.tgt e₀) w₁, x ∉ walkVerts D (stepEnd D s).2 w₂ :=
      fun x hx hy => (List.nodup_append.mp hnd_split).2.2 x hx x hy rfl
    have hsrc_not : D.src e₀ ∉ walkVerts D (D.tgt e₀) w₁ :=
      fun hmem => hdisj (D.src e₀) hmem (walkVerts_mem_end D hsplit.2.2)
    have htgt_in : D.tgt e₀ ∈ walkVerts D (D.tgt e₀) w₁ :=
      walkVerts_mem_head D (D.tgt e₀) w₁
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [signedCut, hsrc_not, htgt_in]
    · have hs1_in : (stepEnd D s).1 ∈ walkVerts D (D.tgt e₀) w₁ :=
        walkVerts_mem_end D hsplit.2.1
      have hs2_not : (stepEnd D s).2 ∉ walkVerts D (D.tgt e₀) w₁ :=
        fun hmem => hdisj (stepEnd D s).2 hmem (walkVerts_mem_head D (stepEnd D s).2 w₂)
      cases hs2 : s.2 <;> simp only [stepEnd, hs2, ↓reduceIte, Bool.false_eq_true] at hs1_in hs2_not
      · simp [signedCut, hs1_in, hs2_not]
      · simp [signedCut, hs1_in, hs2_not]
    · intro t ht
      obtain ⟨h1, h2⟩ := walkVerts_mem_step_ends D hsplit.2.1 ht
      cases ht2 : t.2 <;> simp only [stepEnd, ht2, ↓reduceIte, Bool.false_eq_true] at h1 h2 <;>
        simp [signedCut, h1, h2]
    · intro t ht
      obtain ⟨h1, h2⟩ := walkVerts_mem_step_ends D hsplit.2.2 ht
      have h1U : (stepEnd D t).1 ∉ walkVerts D (D.tgt e₀) w₁ := fun hm => hdisj _ hm h1
      have h2U : (stepEnd D t).2 ∉ walkVerts D (D.tgt e₀) w₁ := fun hm => hdisj _ hm h2
      cases ht2 : t.2 <;> simp only [stepEnd, ht2, ↓reduceIte, Bool.false_eq_true] at h1U h2U <;>
        simp [signedCut, h1U, h2U]
  have hYe₀_zero : Y e₀ = .zero := by
    obtain ⟨a, ha, hYa⟩ := hex
    by_cases hae : a = e₀
    · exact hae ▸ hYa
    · rw [hsupp_eq, Finset.mem_insert] at ha
      rcases ha with rfl | hamem
      · exact absurd rfl hae
      · obtain ⟨s, hsmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hamem)
        obtain ⟨w₁, w₂, hw_split⟩ := List.append_of_mem hsmem
        obtain ⟨hKe₀, _, hKw₁, hKw₂⟩ := hcut_kills w₁ w₂ s hw_split
        let U : Finset V := (walkVerts D (D.tgt e₀) w₁).toFinset
        have hKmem : signedCut D U ∈ (graphicOM D).covectors :=
          ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
        have hother_zero : ∀ b : A, b ≠ e₀ → signedCut D U b * Y b = .zero := by
          intro b hbne
          by_cases hYb : Y b = .zero
          · rw [hYb, Sign.mul_zero']
          · have hb_supp : b ∈ insert e₀ (w.map Prod.fst).toFinset :=
              hsupp_eq ▸ hYsub (mem_supp.mpr hYb)
            rcases Finset.mem_insert.mp hb_supp with rfl | hbmem
            · exact absurd rfl hbne
            · obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hbmem)
              rw [hw_split, List.mem_append, List.mem_cons] at htmem
              rcases htmem with htw₁ | rfl | htw₂
              · rw [hKw₁ t htw₁, Sign.zero_mul']
              · rw [hYa, Sign.mul_zero']
              · rw [hKw₂ t htw₂, Sign.zero_mul']
        rcases hY (signedCut D U) hKmem with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
        · rcases (Sign.mul_eq_zero_iff _ _).mp (h0 e₀) with hK0 | hY0
          · exact absurd hK0 hKe₀
          · exact hY0
        · exfalso
          have h1eq : e₁ = e₀ := by
            by_contra hne1; rw [hother_zero e₁ hne1] at h₁; exact absurd h₁ (by decide)
          have h2eq : e₂ = e₀ := by
            by_contra hne2; rw [hother_zero e₂ hne2] at h₂; exact absurd h₂ (by decide)
          rw [h1eq] at h₁; rw [h2eq] at h₂; rw [h₁] at h₂; exact absurd h₂ (by decide)
  apply hYne
  funext b
  by_cases hbe : b = e₀
  · exact hbe ▸ hYe₀_zero
  · by_contra hYb
    have hb_supp : b ∈ insert e₀ (w.map Prod.fst).toFinset :=
      hsupp_eq ▸ hYsub (mem_supp.mpr hYb)
    rcases Finset.mem_insert.mp hb_supp with rfl | hbmem
    · exact hbe rfl
    · obtain ⟨s, hsmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hbmem)
      obtain ⟨w₁, w₂, hw_split⟩ := List.append_of_mem hsmem
      obtain ⟨_, hKs, hKw₁, hKw₂⟩ := hcut_kills w₁ w₂ s hw_split
      let U : Finset V := (walkVerts D (D.tgt e₀) w₁).toFinset
      have hKmem : signedCut D U ∈ (graphicOM D).covectors :=
        ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
      have hother_zero : ∀ c : A, c ≠ s.1 → signedCut D U c * Y c = .zero := by
        intro c hcne
        by_cases hYc : Y c = .zero
        · rw [hYc, Sign.mul_zero']
        · have hc_supp : c ∈ insert e₀ (w.map Prod.fst).toFinset :=
            hsupp_eq ▸ hYsub (mem_supp.mpr hYc)
          rcases Finset.mem_insert.mp hc_supp with rfl | hcmem
          · rw [hYe₀_zero, Sign.mul_zero']
          · obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcmem)
            rw [hw_split, List.mem_append, List.mem_cons] at htmem
            rcases htmem with htw₁ | rfl | htw₂
            · rw [hKw₁ t htw₁, Sign.zero_mul']
            · exact absurd rfl hcne
            · rw [hKw₂ t htw₂, Sign.zero_mul']
      rcases hY (signedCut D U) hKmem with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
      · rcases (Sign.mul_eq_zero_iff _ _).mp (h0 s.1) with hK0 | hY0
        · exact hKs hK0
        · exact hYb hY0
      · have h1eq : e₁ = s.1 := by
          by_contra hne1; rw [hother_zero e₁ hne1] at h₁; exact absurd h₁ (by decide)
        have h2eq : e₂ = s.1 := by
          by_contra hne2; rw [hother_zero e₂ hne2] at h₂; exact absurd h₂ (by decide)
        rw [h1eq] at h₁; rw [h2eq] at h₂; rw [h₁] at h₂; exact absurd h₂ (by decide)

/-- Direct `Relation.ReflTransGen` BFS proof of Minty's 3-Color Painting Lemma on arbitrary
multidigraphs: for every partition `A = R ⊔ B ⊔ G` and `e₀ ∈ R`, **exactly one** holds:
1. There is a signed cut `signedCut D U` (`K e₀ = +`, `K|_G = 0`, `K|_R ≥ 0`), OR
2. There is an elementary signed cycle `C` (`C e₀ = +`, `C|_B = 0`, `C|_R ≥ 0`). -/
theorem digraph_minty_bfs [Finite V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (R B G : Finset A)
    (hRB : Disjoint R B) (hRG : Disjoint R G) (hBG : Disjoint B G)
    (huniv : R ∪ B ∪ G = Finset.univ) {e₀ : A} (he₀ : e₀ ∈ R) :
    Xor
      (∃ U : Finset V, signedCut D U e₀ = .pos ∧
        (∀ g ∈ G, signedCut D U g = .zero) ∧ (∀ r ∈ R, signedCut D U r ≠ .neg))
      (∃ C : A → Sign, IsElementarySignedCycle D C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hexcl : ¬ ((∃ U : Finset V, signedCut D U e₀ = .pos ∧
        (∀ g ∈ G, signedCut D U g = .zero) ∧ (∀ r ∈ R, signedCut D U r ≠ .neg)) ∧
      (∃ C : A → Sign, IsElementarySignedCycle D C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg))) := by
    rintro ⟨⟨U, hUe₀, hUG, hUR⟩, ⟨C, ⟨e₁, w, hw, hCeq⟩, hCe₀, hCB, hCR⟩⟩
    have hCdual : C ∈ (graphicOM D).dual.covectors := by
      rcases hCeq with rfl | rfl
      · exact signedCycleVec_mem_dual D hw
      · exact (graphicOM D).dual.neg_mem (signedCycleVec_mem_dual D hw)
    have hKmem : signedCut D U ∈ (graphicOM D).covectors :=
      ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
    apply not_orth_of_nonneg_prod (X := signedCut D U) (Y := C) (e₀ := e₀) _ _ (hCdual _ hKmem)
    · intro a
      have ha : a ∈ R ∪ B ∪ G := by rw [huniv]; exact Finset.mem_univ a
      rcases Finset.mem_union.mp ha with haRB | haG
      · rcases Finset.mem_union.mp haRB with haR | haB
        · exact Sign.ne_neg_of_ne_neg_mul (hUR a haR) (hCR a haR)
        · rw [hCB a haB, Sign.mul_zero']; decide
      · rw [hUG a haG, Sign.zero_mul']; decide
    · rw [hUe₀, hCe₀]; rfl
  let Allowed : A × Bool → Prop := fun s =>
    s.1 ≠ e₀ ∧ ((s.2 = true ∧ (s.1 ∈ R ∨ s.1 ∈ G)) ∨ (s.2 = false ∧ s.1 ∈ G))
  let Step : V → V → Prop := fun u v =>
    ∃ s : A × Bool, Allowed s ∧ (stepEnd D s).1 = u ∧ (stepEnd D s).2 = v
  by_cases hreach : Relation.ReflTransGen Step (D.tgt e₀) (D.src e₀)
  · right
    have hex_walk : ∀ u v : V, Relation.ReflTransGen Step u v →
        ∃ w : List (A × Bool), IsSignedWalk D u v w ∧ ∀ s ∈ w, Allowed s := by
      intro u v h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], rfl, fun _ hs => by simp at hs⟩
      | @head x y hxy _ ih =>
        obtain ⟨s, hAs, h1, h2⟩ := hxy
        obtain ⟨ws, hws, hAws⟩ := ih
        refine ⟨s :: ws, ⟨h1, h2 ▸ hws⟩, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact hAs
        · exact hAws t hmem
    obtain ⟨w₀, hw₀, hAw₀⟩ := hex_walk (D.tgt e₀) (D.src e₀) hreach
    obtain ⟨w, hw, hnd, hAw⟩ := exists_nodup_subwalk D Allowed hw₀ hAw₀
    have hsimple : IsSimpleClosingWalk D e₀ w := ⟨hw, hnd, fun s hs => (hAw s hs).1⟩
    have hR : ∃ C : A → Sign, IsElementarySignedCycle D C ∧ C e₀ = .pos ∧
        (∀ b ∈ B, C b = .zero) ∧ (∀ r ∈ R, C r ≠ .neg) := by
      refine ⟨signedCycleVec e₀ w, ⟨e₀, w, hsimple, Or.inl rfl⟩, ?_, ?_, ?_⟩
      · simp [signedCycleVec]
      · intro b hb
        have hbne : b ≠ e₀ := fun h => Finset.disjoint_left.mp hRB he₀ (h ▸ hb)
        have hnt : (b, true) ∉ w := by
          intro hmem
          rcases (hAw _ hmem).2 with ⟨_, hbR | hbG⟩ | ⟨hbad, _⟩
          · exact Finset.disjoint_left.mp hRB hbR hb
          · exact Finset.disjoint_left.mp hBG hb hbG
          · simp at hbad
        have hnf : (b, false) ∉ w := by
          intro hmem
          rcases (hAw _ hmem).2 with ⟨hbad, _⟩ | ⟨_, hbG⟩
          · simp at hbad
          · exact Finset.disjoint_left.mp hBG hb hbG
        simp [signedCycleVec, hbne, hnt, hnf]
      · intro r hr
        by_cases hre : r = e₀
        · simp [signedCycleVec, hre]
        · have hnf : (r, false) ∉ w := by
            intro hmem
            rcases (hAw _ hmem).2 with ⟨hbad, _⟩ | ⟨_, hrG⟩
            · simp at hbad
            · exact Finset.disjoint_left.mp hRG hr hrG
          unfold signedCycleVec
          simp only [hre, hnf, ↓reduceIte]
          split_ifs <;> decide
    exact ⟨hR, fun hL => hexcl ⟨hL, hR⟩⟩
  · left
    let U : Finset V := Finset.univ.filter fun v => ¬ Relation.ReflTransGen Step (D.tgt e₀) v
    have hL : ∃ U : Finset V, signedCut D U e₀ = .pos ∧
        (∀ g ∈ G, signedCut D U g = .zero) ∧ (∀ r ∈ R, signedCut D U r ≠ .neg) := by
      refine ⟨U, ?_, ?_, ?_⟩
      · have hs : D.src e₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩
        have ht : D.tgt e₀ ∉ U := by
          simp [U, Relation.ReflTransGen.refl]
        simp [signedCut, hs, ht]
      · intro g hg
        have hgne : g ≠ e₀ := fun h => Finset.disjoint_left.mp hRG he₀ (h ▸ hg)
        have hfwd : Relation.ReflTransGen Step (D.tgt e₀) (D.src g) →
            Relation.ReflTransGen Step (D.tgt e₀) (D.tgt g) := fun h =>
          Relation.ReflTransGen.tail h ⟨(g, true), ⟨hgne, Or.inl ⟨rfl, Or.inr hg⟩⟩, rfl, rfl⟩
        have hrev : Relation.ReflTransGen Step (D.tgt e₀) (D.tgt g) →
            Relation.ReflTransGen Step (D.tgt e₀) (D.src g) := fun h =>
          Relation.ReflTransGen.tail h ⟨(g, false), ⟨hgne, Or.inr ⟨rfl, hg⟩⟩, rfl, rfl⟩
        have hiff : D.src g ∈ U ↔ D.tgt g ∈ U := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ht => h (hrev ht), fun h hs => h (hfwd hs)⟩
        unfold signedCut
        by_cases hs : D.src g ∈ U
        · have ht : D.tgt g ∈ U := hiff.mp hs; simp [hs, ht]
        · have ht : D.tgt g ∉ U := fun h => hs (hiff.mpr h); simp [hs, ht]
      · intro r hr
        by_cases hre : r = e₀
        · subst hre
          have hs : D.src r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩
          have ht : D.tgt r ∉ U := by simp [U, Relation.ReflTransGen.refl]
          simp [signedCut, hs, ht]
        · have hfwd : Relation.ReflTransGen Step (D.tgt e₀) (D.src r) →
              Relation.ReflTransGen Step (D.tgt e₀) (D.tgt r) := fun h =>
            Relation.ReflTransGen.tail h ⟨(r, true), ⟨hre, Or.inl ⟨rfl, Or.inl hr⟩⟩, rfl, rfl⟩
          unfold signedCut
          split_ifs with h1 h2
          · decide
          · exfalso
            have hsrc_reach : Relation.ReflTransGen Step (D.tgt e₀) (D.src r) := by
              have h21 := h2.1
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h21
              exact h21
            have htgt_not : ¬ Relation.ReflTransGen Step (D.tgt e₀) (D.tgt r) :=
              (Finset.mem_filter.mp h2.2).2
            exact htgt_not (hfwd hsrc_reach)
          · decide
    exact ⟨hL, fun hR => hexcl ⟨hL, hR⟩⟩

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.digraph_minty_bfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digraph_minty_bfs

/-- Exact identification of circuits of `graphicOM D` with elementary signed cycles of `D`. -/
theorem graphicOM_circuit_iff_elementaryCycle [Finite V] [Fintype A]
    [DecidableEq A] (D : MultiDigraph V A) (C : A → Sign) :
    IsCircuit (graphicOM D) C ↔ IsElementarySignedCycle D C := by
  classical
  constructor
  · intro hC
    have hne : (supp C).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hC.2.1 hempty
    obtain ⟨e₀, he₀⟩ := hne
    have hCe₀_ne : C e₀ ≠ .zero := mem_supp.mp he₀
    suffices ∀ C' : A → Sign, IsCircuit (graphicOM D) C' → C' e₀ = .pos →
        IsElementarySignedCycle D C' by
      cases hval : C e₀ with
      | zero => exact absurd hval hCe₀_ne
      | pos => exact this C hC hval
      | neg =>
        have hnegC : IsCircuit (graphicOM D) (-C) := by
          refine ⟨(graphicOM D).dual.neg_mem hC.1, ?_, fun W hW hWne hsub => ?_⟩
          · intro h0; apply hC.2.1
            rw [← neg_neg_vec C, h0]; funext _; rfl
          · rw [supp_neg] at hsub ⊢; exact hC.2.2 W hW hWne hsub
        obtain ⟨e₁, w, hw, heq⟩ := this (-C) hnegC (by rw [neg_vec_apply, hval]; rfl)
        refine ⟨e₁, w, hw, ?_⟩
        rcases heq with h1 | h2
        · right; rw [← neg_neg_vec C, h1]
        · left; rw [← neg_neg_vec C, h2, neg_neg_vec]
    intro C' hC' hC'e₀
    let R : Finset A := {e₀}
    let G : Finset A := (supp C').erase e₀
    let B : Finset A := Finset.univ \ supp C'
    have hRB : Disjoint R B := by
      rw [Finset.disjoint_left]
      intro a haR haB
      rw [Finset.mem_singleton.mp haR] at haB
      exact (Finset.mem_sdiff.mp haB).2 (mem_supp.mpr (by rw [hC'e₀]; decide))
    have hRG : Disjoint R G := by
      rw [Finset.disjoint_left]
      intro a haR haG
      exact (Finset.mem_erase.mp haG).1 (Finset.mem_singleton.mp haR)
    have hBG : Disjoint B G := by
      rw [Finset.disjoint_left]
      intro a haB haG
      exact (Finset.mem_sdiff.mp haB).2 (Finset.mem_erase.mp haG).2
    have huniv : R ∪ B ∪ G = Finset.univ := by
      ext a
      simp only [R, B, G, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_univ, true_and, iff_true]
      by_cases hae : a = e₀
      · exact Or.inl (Or.inl hae)
      · by_cases haS : a ∈ supp C'
        · exact Or.inr ⟨hae, haS⟩
        · exact Or.inl (Or.inr haS)
    rcases digraph_minty_bfs D R B G hRB hRG hBG huniv (Finset.mem_singleton_self e₀) with
      ⟨⟨U, hUe₀, hUG, _⟩, _⟩ | ⟨⟨C₂, hC₂elem, hC₂e₀, hC₂B, _⟩, _⟩
    · exfalso
      have hKmem : signedCut D U ∈ (graphicOM D).covectors :=
        ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
      apply not_orth_of_nonneg_prod (X := signedCut D U) (Y := C') (e₀ := e₀) _ _ (hC'.1 _ hKmem)
      · intro a
        by_cases hae : a = e₀
        · subst hae; rw [hUe₀, hC'e₀]; decide
        · by_cases haS : a ∈ supp C'
          · rw [hUG a (Finset.mem_erase.mpr ⟨hae, haS⟩), Sign.zero_mul']; decide
          · have hCa : C' a = .zero := by by_contra hne0; exact haS (mem_supp.mpr hne0)
            rw [hCa, Sign.mul_zero']; decide
      · rw [hUe₀, hC'e₀]; rfl
    · obtain ⟨e₁, w, hw, hC₂eq⟩ := hC₂elem
      have hC₂circ : IsCircuit (graphicOM D) C₂ := by
        rcases hC₂eq with rfl | rfl
        · exact signedCycleVec_isCircuit D hw
        · refine ⟨(graphicOM D).dual.neg_mem (signedCycleVec_mem_dual D hw), ?_,
            fun W hW hWne hsub => ?_⟩
          · intro h0
            have hcirc := signedCycleVec_isCircuit D hw
            apply hcirc.2.1; rw [← neg_neg_vec (signedCycleVec e₁ w), h0]; funext _; rfl
          · rw [supp_neg] at hsub ⊢; exact (signedCycleVec_isCircuit D hw).2.2 W hW hWne hsub
      have hsub : supp C₂ ⊆ supp C' := by
        intro a ha
        by_contra hanot
        have haB : a ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hanot⟩
        exact mem_supp.mp ha (hC₂B a haB)
      have hsuppeq : supp C₂ = supp C' := hC'.2.2 C₂ hC₂circ.1 hC₂circ.2.1 hsub
      rcases cocircuit_eq_or_neg_of_supp_eq (graphicOM D).dual hC' hC₂circ hsuppeq.symm with
        rfl | hneg
      · exact ⟨e₁, w, hw, hC₂eq⟩
      · exfalso
        have := congrFun hneg e₀
        rw [hC'e₀, neg_vec_apply, hC₂e₀] at this
        exact absurd this (by decide)
  · rintro ⟨e₀, w, hw, rfl | rfl⟩
    · exact signedCycleVec_isCircuit D hw
    · have hcirc := signedCycleVec_isCircuit D hw
      refine ⟨(graphicOM D).dual.neg_mem hcirc.1, ?_, fun W hW hWne hsub => ?_⟩
      · intro h0; apply hcirc.2.1
        rw [← neg_neg_vec (signedCycleVec e₀ w), h0]; funext _; rfl
      · rw [supp_neg] at hsub ⊢; exact hcirc.2.2 W hW hWne hsub

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.graphicOM_circuit_iff_elementaryCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graphicOM_circuit_iff_elementaryCycle

/-- Exact identification of cocircuits of `graphicOM D` with elementary signed cuts (bonds)
of `D`. -/
theorem graphicOM_cocircuit_iff_elementaryCut [Finite V] [DecidableEq V] [Fintype A]
    [DecidableEq A] (D : MultiDigraph V A) (K : A → Sign) :
    IsCocircuit (graphicOM D) K ↔ IsElementarySignedCut D K := by
  have : Fintype V := Fintype.ofFinite V
  have hex_cut_sub : ∀ X ∈ (graphicOM D).covectors, ∀ e₀ : A, X e₀ = .pos →
      ∃ U : Finset V, signedCut D U e₀ = .pos ∧ supp (signedCut D U) ⊆ supp X := by
    intro X hX e₀ hXe₀
    let R : Finset A := {e₀}
    let B : Finset A := (supp X).erase e₀
    let G : Finset A := Finset.univ \ supp X
    have hRB : Disjoint R B := by
      rw [Finset.disjoint_left]; intro a haR haB
      exact (Finset.mem_erase.mp haB).1 (Finset.mem_singleton.mp haR)
    have hRG : Disjoint R G := by
      rw [Finset.disjoint_left]; intro a haR haG
      rw [Finset.mem_singleton.mp haR] at haG
      exact (Finset.mem_sdiff.mp haG).2 (mem_supp.mpr (by rw [hXe₀]; decide))
    have hBG : Disjoint B G := by
      rw [Finset.disjoint_left]; intro a haB haG
      exact (Finset.mem_sdiff.mp haG).2 (Finset.mem_erase.mp haB).2
    have huniv : R ∪ B ∪ G = Finset.univ := by
      ext a
      simp only [R, B, G, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hae : a = e₀
      · exact Or.inl (Or.inl hae)
      · by_cases haS : a ∈ supp X
        · exact Or.inl (Or.inr ⟨hae, haS⟩)
        · exact Or.inr haS
    rcases digraph_minty_bfs D R B G hRB hRG hBG huniv (Finset.mem_singleton_self e₀) with
      ⟨⟨U, hUe₀, hUG, _⟩, _⟩ | ⟨⟨C, hCelem, hCe₀, hCB, _⟩, _⟩
    · refine ⟨U, hUe₀, fun a ha => ?_⟩
      by_contra hanot
      exact mem_supp.mp ha (hUG a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hanot⟩))
    · exfalso
      have hCcirc : IsCircuit (graphicOM D) C :=
        (graphicOM_circuit_iff_elementaryCycle D C).mpr hCelem
      apply not_orth_of_nonneg_prod (X := X) (Y := C) (e₀ := e₀) _ _ (hCcirc.1 X hX)
      · intro a
        by_cases hae : a = e₀
        · subst hae; rw [hXe₀, hCe₀]; decide
        · by_cases haS : a ∈ supp X
          · rw [hCB a (Finset.mem_erase.mpr ⟨hae, haS⟩), Sign.mul_zero']; decide
          · have hXa : X a = .zero := by by_contra hne0; exact haS (mem_supp.mpr hne0)
            rw [hXa, Sign.zero_mul']; decide
      · rw [hXe₀, hCe₀]; rfl
  constructor
  · intro hK
    have hne : (supp K).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hK.2.1 hempty
    obtain ⟨e₀, he₀⟩ := hne
    have hKe₀_ne : K e₀ ≠ .zero := mem_supp.mp he₀
    have hex_U : ∃ U : Finset V, K = signedCut D U := by
      cases hval : K e₀ with
      | zero => exact absurd hval hKe₀_ne
      | pos =>
        obtain ⟨U, hUe₀, hUsub⟩ := hex_cut_sub K hK.1 e₀ hval
        have hUmem : signedCut D U ∈ (graphicOM D).covectors :=
          ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
        have hUne : signedCut D U ≠ fun _ => .zero := fun h0 => by
          have := congrFun h0 e₀; rw [hUe₀] at this; exact absurd this (by decide)
        have hsuppeq : supp (signedCut D U) = supp K := hK.2.2 _ hUmem hUne hUsub
        have hUcoc : IsCocircuit (graphicOM D) (signedCut D U) :=
          ⟨hUmem, hUne, fun W hW hWne hWsub =>
            (hK.2.2 W hW hWne (hsuppeq ▸ hWsub)).trans hsuppeq.symm⟩
        rcases cocircuit_eq_or_neg_of_supp_eq (graphicOM D) hK hUcoc hsuppeq.symm with
          heq | hneg
        · exact ⟨U, heq⟩
        · exfalso
          have := congrFun hneg e₀
          rw [hval, neg_vec_apply, hUe₀] at this
          exact absurd this (by decide)
      | neg =>
        have hnegK : -K ∈ (graphicOM D).covectors := (graphicOM D).neg_mem hK.1
        obtain ⟨U, hUe₀, hUsub⟩ := hex_cut_sub (-K) hnegK e₀ (by rw [neg_vec_apply, hval]; rfl)
        rw [supp_neg] at hUsub
        have hUmem : signedCut D U ∈ (graphicOM D).covectors :=
          ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
        have hUne : signedCut D U ≠ fun _ => .zero := fun h0 => by
          have := congrFun h0 e₀; rw [hUe₀] at this; exact absurd this (by decide)
        have hsuppeq : supp (signedCut D U) = supp K := hK.2.2 _ hUmem hUne hUsub
        have hUcoc : IsCocircuit (graphicOM D) (signedCut D U) :=
          ⟨hUmem, hUne, fun W hW hWne hWsub =>
            (hK.2.2 W hW hWne (hsuppeq ▸ hWsub)).trans hsuppeq.symm⟩
        rcases cocircuit_eq_or_neg_of_supp_eq (graphicOM D) hK hUcoc hsuppeq.symm with
          heq | hneg
        · exact ⟨U, heq⟩
        · refine ⟨Finset.univ \ U, ?_⟩
          rw [hneg]
          funext a
          simp only [neg_vec_apply, signedCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U <;> simp [hs, ht] <;> rfl
    refine ⟨hex_U, hK.2.1, fun U' hU'ne hU'sub => ?_⟩
    exact hK.2.2 (signedCut D U')
      ⟨fun v => if v ∈ U' then 0 else 1, signedCut_eq_coboundaryInt D U'⟩ hU'ne hU'sub
  · rintro ⟨⟨U, rfl⟩, hKne, hKmin⟩
    refine ⟨⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩, hKne, ?_⟩
    intro W hW hWne hWsub
    have hWne_supp : (supp W).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hWne hempty
    obtain ⟨e₀, he₀⟩ := hWne_supp
    have hWe₀ : W e₀ ≠ .zero := mem_supp.mp he₀
    have hex_U' : ∃ U' : Finset V, signedCut D U' e₀ = .pos ∧ supp (signedCut D U') ⊆ supp W := by
      cases hval : W e₀ with
      | zero => exact absurd hval hWe₀
      | pos => exact hex_cut_sub W hW e₀ hval
      | neg =>
        obtain ⟨U', h1, h2⟩ :=
          hex_cut_sub (-W) ((graphicOM D).neg_mem hW) e₀ (by rw [neg_vec_apply, hval]; rfl)
        rw [supp_neg] at h2
        exact ⟨U', h1, h2⟩
    obtain ⟨U', hU'e₀, hU'sub⟩ := hex_U'
    have hU'ne : signedCut D U' ≠ fun _ => .zero := fun h0 => by
      have := congrFun h0 e₀; rw [hU'e₀] at this; exact absurd this (by decide)
    have hU'eq : supp (signedCut D U') = supp (signedCut D U) :=
      hKmin U' hU'ne (hU'sub.trans hWsub)
    exact Finset.Subset.antisymm hWsub (hU'eq ▸ hU'sub)

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.graphicOM_cocircuit_iff_elementaryCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graphicOM_cocircuit_iff_elementaryCut

end GraphicOMAndDigraphMinty

/-! ## Section 3: Cross-Target Cycle–Cut Unification (`Woodall` ↔ `NL` ↔ `CH` ↔ `PlanarDuality`) -/

section CycleCutUnification

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Positive circuit of `M`: a nonnegative circuit (`C ≥ 0`, minimal nonzero in `M.dual`). -/
def IsPosCircuit (M : OrientedMatroid E) (C : E → Sign) : Prop :=
  IsCircuit M C ∧ IsNonneg C

/-- Positive cocircuit of `M`: a nonnegative cocircuit (`D ≥ 0`, minimal nonzero in `M`). -/
def IsPosCocircuit (M : OrientedMatroid E) (D : E → Sign) : Prop :=
  IsCocircuit M D ∧ IsNonneg D

/-- Acyclic oriented matroid: admits no positive circuit. -/
def IsAcyclic (M : OrientedMatroid E) : Prop :=
  ∀ C : E → Sign, ¬ IsPosCircuit M C

/-- Totally cyclic oriented matroid: admits no positive cocircuit. -/
def IsTotallyCyclic (M : OrientedMatroid E) : Prop :=
  ∀ D : E → Sign, ¬ IsPosCocircuit M D

/-- Cyclic part `E_cyc(M)`: elements belonging to some positive circuit of `M`. -/
noncomputable def cycPart (M : OrientedMatroid E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ C : E → Sign, IsPosCircuit M C ∧ C e = .pos

/-- Acyclic part `E_acyc(M)`: elements belonging to some positive cocircuit of `M`. -/
noncomputable def acycPart (M : OrientedMatroid E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ D : E → Sign, IsPosCocircuit M D ∧ D e = .pos

private lemma isCocircuit_dual_iff (M : OrientedMatroid E) (C : E → Sign) :
    IsCocircuit M.dual C ↔ IsCircuit M C := Iff.rfl

private lemma isCircuit_dual_iff (M : OrientedMatroid E) (D : E → Sign) :
    IsCircuit M.dual D ↔ IsCocircuit M D := by
  have hdd : orthComp M.dual.covectors = M.covectors :=
    congrArg OrientedMatroid.covectors (om_dual_dual M)
  simp [IsCircuit, IsCocircuit, hdd]

private lemma isPosCocircuit_dual_iff (M : OrientedMatroid E) (C : E → Sign) :
    IsPosCocircuit M.dual C ↔ IsPosCircuit M C := Iff.rfl

private lemma isPosCircuit_dual_iff (M : OrientedMatroid E) (D : E → Sign) :
    IsPosCircuit M.dual D ↔ IsPosCocircuit M D := by
  simp [IsPosCircuit, IsPosCocircuit, isCircuit_dual_iff]

private lemma isAcyclic_iff_exists_pos {F : Type*} [Fintype F] [DecidableEq F]
    (N : OrientedMatroid F) : IsAcyclic N ↔ ∃ X ∈ N.covectors, IsPos X := by
  constructor
  · intro hN
    have hvec : ∀ r ∈ (Finset.univ : Finset F), ∃ Z ∈ N.covectors,
        Z r = .pos ∧ (∀ b ∈ (∅ : Finset F), Z b = .zero) ∧
        (∀ f ∈ (Finset.univ : Finset F), Z f ≠ .neg) := by
      intro r _
      rcases om_minty_painting_lemma N Finset.univ ∅ ∅
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        (Finset.disjoint_empty_left _) (by simp) (Finset.mem_univ r) with
        ⟨⟨D, hD, hDr, _, hDR⟩, _⟩ | ⟨⟨C, hC, _, _, hCR⟩, _⟩
      · exact ⟨D, hD.1, hDr, fun _ hb => absurd hb (Finset.notMem_empty _), hDR⟩
      · exact absurd ⟨hC, fun x => hCR x (Finset.mem_univ x)⟩ (hN C)
    obtain ⟨X, hX, hXpos, _, _⟩ := exists_comp_finset N.zero_mem
      (fun h1 h2 => N.comp_mem h1 h2) Finset.univ ∅ hvec Finset.univ (Finset.Subset.refl _)
    exact ⟨X, hX, fun e => hXpos e (Finset.mem_univ e)⟩
  · rintro ⟨X, hX, hXpos⟩ C ⟨hC, hCnn⟩
    have hne : (supp C).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hC.2.1 hempty
    obtain ⟨e₀, he₀⟩ := hne
    have hCe₀ : C e₀ = .pos := by
      have h0 := mem_supp.mp he₀
      cases hv : C e₀ with
      | neg => exact absurd hv (hCnn e₀)
      | zero => exact absurd hv h0
      | pos => rfl
    exact not_orth_of_nonneg_prod
      (fun e => Sign.ne_neg_of_ne_neg_mul (by rw [hXpos e]; decide) (hCnn e))
      (by rw [hXpos e₀, hCe₀]; rfl) (hC.1 X hX)

/-- Canonical acyclic–totally-cyclic decomposition for all finite oriented matroids:
1. `E = cycPart M ⊔ acycPart M` is a partition of the ground set,
2. `cycPart M.dual = acycPart M` and `acycPart M.dual = cycPart M`,
3. `IsAcyclic M ↔ ∃ X ∈ M.covectors, IsPos X`,
4. `IsAcyclic M ↔ IsTotallyCyclic M.dual`,
5. `IsTotallyCyclic M ↔ ∃ Y ∈ M.dual.covectors, IsPos Y`,
6. `M.delete (acycPart M)` is totally cyclic and `M.contract (cycPart M)` is acyclic. -/
theorem om_acyclic_totallyCyclic_decomposition (M : OrientedMatroid E) :
    Disjoint (cycPart M) (acycPart M) ∧
    cycPart M ∪ acycPart M = Finset.univ ∧
    cycPart M.dual = acycPart M ∧
    acycPart M.dual = cycPart M ∧
    (IsAcyclic M ↔ ∃ X ∈ M.covectors, IsPos X) ∧
    (IsAcyclic M ↔ IsTotallyCyclic M.dual) ∧
    (IsTotallyCyclic M ↔ ∃ Y ∈ M.dual.covectors, IsPos Y) ∧
    IsTotallyCyclic (M.delete (acycPart M)) ∧
    IsAcyclic (M.contract (cycPart M)) := by
  classical
  have hdisj : Disjoint (cycPart M) (acycPart M) := by
    rw [Finset.disjoint_left]
    intro e heC heA
    simp only [cycPart, acycPart, Finset.mem_filter, Finset.mem_univ, true_and] at heC heA
    obtain ⟨C, hC, hCe⟩ := heC
    obtain ⟨D, hD, hDe⟩ := heA
    exact not_orth_of_nonneg_prod (fun x => Sign.ne_neg_of_ne_neg_mul (hD.2 x) (hC.2 x))
      (by rw [hDe, hCe]; rfl) (hC.1.1 D hD.1.1)
  have hunion : cycPart M ∪ acycPart M = Finset.univ := by
    ext e
    simp only [cycPart, acycPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases om_minty_painting_lemma M Finset.univ ∅ ∅
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (by simp) (Finset.mem_univ e) with
      ⟨⟨D, hD, hDe, _, hDR⟩, _⟩ | ⟨⟨C, hC, hCe, _, hCR⟩, _⟩
    · exact Or.inr ⟨D, ⟨hD, fun x => hDR x (Finset.mem_univ x)⟩, hDe⟩
    · exact Or.inl ⟨C, ⟨hC, fun x => hCR x (Finset.mem_univ x)⟩, hCe⟩
  have hswap1 : cycPart M.dual = acycPart M := by
    ext e
    simp [cycPart, acycPart, isPosCircuit_dual_iff]
  have hswap2 : acycPart M.dual = cycPart M := by
    ext e
    simp [cycPart, acycPart, isPosCocircuit_dual_iff]
  have hacyc_dual : IsAcyclic M ↔ IsTotallyCyclic M.dual := by
    simp [IsAcyclic, IsTotallyCyclic, isPosCocircuit_dual_iff]
  have htot_pos : IsTotallyCyclic M ↔ ∃ Y ∈ M.dual.covectors, IsPos Y := by
    have h1 : IsTotallyCyclic M ↔ IsAcyclic M.dual := by
      simp [IsAcyclic, IsTotallyCyclic, isPosCircuit_dual_iff]
    rw [h1, isAcyclic_iff_exists_pos M.dual]
  have hdel_tot : IsTotallyCyclic (M.delete (acycPart M)) := by
    intro D' ⟨hD'coc, hD'nn⟩
    have hne : (supp D').Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hD'coc.2.1 hempty
    obtain ⟨e₀, he₀⟩ := hne
    have hD'e₀ : D' e₀ = .pos := by
      have h0 := mem_supp.mp he₀
      cases hv : D' e₀ with
      | neg => exact absurd hv (hD'nn e₀)
      | zero => exact absurd hv h0
      | pos => rfl
    have he₀C : e₀.1 ∈ cycPart M := by
      have : e₀.1 ∈ cycPart M ∪ acycPart M := by rw [hunion]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp this with hC | hA
      · exact hC
      · exact absurd hA e₀.2
    obtain ⟨C, hCpos, hCe₀⟩ := (Finset.mem_filter.mp he₀C).2
    obtain ⟨D, hDmem, hDeq⟩ := hD'coc.1
    apply not_orth_of_nonneg_prod (X := D) (Y := C) (e₀ := e₀.1) _ _ (hCpos.1.1 D hDmem)
    · intro e
      cases hCe : C e with
      | neg => exact absurd hCe (hCpos.2 e)
      | zero => rw [Sign.mul_zero']; decide
      | pos =>
        have heC : e ∈ cycPart M :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, C, hCpos, hCe⟩
        have heNotA : e ∉ acycPart M := Finset.disjoint_left.mp hdisj heC
        have hDe : D e ≠ .neg := by
          rw [← hDeq ⟨e, heNotA⟩]; exact hD'nn ⟨e, heNotA⟩
        rw [Sign.mul_pos']; exact hDe
    · rw [← hDeq e₀, hD'e₀, hCe₀]; rfl
  have hcon_acyc : IsAcyclic (M.contract (cycPart M)) := by
    rw [isAcyclic_iff_exists_pos (M.contract (cycPart M))]
    have hvec : ∀ r ∈ acycPart M, ∃ Z ∈ M.covectors,
        Z r = .pos ∧ (∀ c ∈ cycPart M, Z c = .zero) ∧ (∀ f ∈ acycPart M, Z f ≠ .neg) := by
      intro r hr
      obtain ⟨D, hDpos, hDr⟩ := (Finset.mem_filter.mp hr).2
      refine ⟨D, hDpos.1.1, hDr, fun c hc => ?_, fun f _ => hDpos.2 f⟩
      cases hDc : D c with
      | neg => exact absurd hDc (hDpos.2 c)
      | zero => rfl
      | pos =>
        have hcA : c ∈ acycPart M := Finset.mem_filter.mpr ⟨Finset.mem_univ c, D, hDpos, hDc⟩
        exact absurd hcA (Finset.disjoint_left.mp hdisj hc)
    obtain ⟨X, hXmem, hXA, hXC, _⟩ := exists_comp_finset M.zero_mem
      (fun h1 h2 => M.comp_mem h1 h2) (acycPart M) (cycPart M) hvec (acycPart M)
      (Finset.Subset.refl _)
    refine ⟨fun x => X x.1, ⟨X, hXmem, hXC, fun _ => rfl⟩, fun x => ?_⟩
    have hxA : x.1 ∈ acycPart M := by
      have : x.1 ∈ cycPart M ∪ acycPart M := by rw [hunion]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp this with hC | hA
      · exact absurd hC x.2
      · exact hA
    exact hXA x.1 hxA
  exact ⟨hdisj, hunion, hswap1, hswap2, isAcyclic_iff_exists_pos M, hacyc_dual, htot_pos, hdel_tot,
    hcon_acyc⟩

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.om_acyclic_totallyCyclic_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms om_acyclic_totallyCyclic_decomposition

/-- Oriented matroid feedback set: hits every positive circuit of `M`. -/
def IsOMFeedbackSet (M : OrientedMatroid E) (F : Finset E) : Prop :=
  ∀ C : E → Sign, IsPosCircuit M C → (F ∩ supp C).Nonempty

/-- Oriented matroid dijoin: hits every positive cocircuit of `M`. -/
def IsOMDijoin (M : OrientedMatroid E) (J : Finset E) : Prop :=
  ∀ D : E → Sign, IsPosCocircuit M D → (J ∩ supp D).Nonempty

/-- Loopless oriented matroid: every element appears in the support of some covector. -/
def IsOMLoopless (M : OrientedMatroid E) : Prop :=
  ∀ e : E, ∃ X ∈ M.covectors, X e ≠ .zero

/-- Coloopless (bridgeless) oriented matroid: `M.dual` is loopless. -/
def IsOMColoopless (M : OrientedMatroid E) : Prop :=
  IsOMLoopless M.dual

/-- Inclusion-minimal feedback set of `M`. -/
def IsMinimalOMFeedbackSet (M : OrientedMatroid E) (F : Finset E) : Prop :=
  IsOMFeedbackSet M F ∧ ∀ F' : Finset E, F' ⊂ F → ¬ IsOMFeedbackSet M F'

/-- Inclusion-minimal dijoin of `M`. -/
def IsMinimalOMDijoin (M : OrientedMatroid E) (J : Finset E) : Prop :=
  IsOMDijoin M J ∧ ∀ J' : Finset E, J' ⊂ J → ¬ IsOMDijoin M J'

/-- Exact feedback-set characterizations and minimal-feedback reorientation theorem:
1. `IsOMFeedbackSet M F ↔ IsAcyclic (M.delete F)`,
2. `IsOMFeedbackSet M F ↔ IsOMDijoin M.dual F`,
3. If `M` is loopless and `F` is an inclusion-minimal feedback set, then `M.reorient F` is
   acyclic. -/
theorem om_minimal_feedback_reorient_acyclic (M : OrientedMatroid E) (F : Finset E) :
    (IsOMFeedbackSet M F ↔ IsAcyclic (M.delete F)) ∧
    (IsOMFeedbackSet M F ↔ IsOMDijoin M.dual F) ∧
    (IsOMLoopless M → IsMinimalOMFeedbackSet M F → IsAcyclic (M.reorient F)) := by
  have hfas_del : IsOMFeedbackSet M F ↔ IsAcyclic (M.delete F) := by
    constructor
    · intro hF C' ⟨hC'circ, hC'nn⟩
      let C : E → Sign := fun e => if h : e ∈ F then .zero else C' ⟨e, h⟩
      have hCmem : C ∈ M.dual.covectors := by
        intro W hW
        have hWdel : (fun x : {e : E // e ∉ F} => W x.1) ∈ (M.delete F).covectors :=
          ⟨W, hW, fun _ => rfl⟩
        rcases hC'circ.1 _ hWdel with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
        · left; intro e
          by_cases heF : e ∈ F
          · simp [C, heF, Sign.mul_zero']
          · simpa [C, heF] using h0 ⟨e, heF⟩
        · right
          exact ⟨⟨e₁.1, by simpa [C, e₁.2] using h₁⟩, ⟨e₂.1, by simpa [C, e₂.2] using h₂⟩⟩
      have hne : (supp C').Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
        exact hC'circ.2.1 hempty
      obtain ⟨e₀, he₀⟩ := hne
      have hCe₀ : C e₀.1 ≠ .zero := by
        simp only [C, e₀.2, ↓reduceDIte]; exact mem_supp.mp he₀
      obtain ⟨C₀, hC₀circ, hC₀conf, _⟩ := conformal_cocircuit_of_covector M.dual hCmem hCe₀
      have hCnn : IsNonneg C := fun e => by
        by_cases heF : e ∈ F
        · simp [C, heF]
        · simp only [C, heF, ↓reduceDIte]; exact hC'nn ⟨e, heF⟩
      have hC₀pos : IsPosCircuit M C₀ := ⟨hC₀circ, conformal_isNonneg hC₀conf hCnn⟩
      obtain ⟨f, hf⟩ := hF C₀ hC₀pos
      obtain ⟨hfF, hfC₀⟩ := Finset.mem_inter.mp hf
      have hfC : f ∈ supp C := conformal_supp_subset hC₀conf hfC₀
      exact mem_supp.mp hfC (by simp [C, hfF])
    · intro hacyc C ⟨hCcirc, hCnn⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let C' : {e : E // e ∉ F} → Sign := fun x => C x.1
      have hC'mem : C' ∈ (M.delete F).dual.covectors := by
        rintro X' ⟨W, hW, hWeq⟩
        rcases hCcirc.1 W hW with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
        · left; intro x; rw [hWeq x]; exact h0 x.1
        · right
          have h1notF : e₁ ∉ F := by
            intro h1F
            have h1supp : e₁ ∈ supp C := mem_supp.mpr (fun h0 => by
              rw [h0, Sign.mul_zero'] at h₁; exact absurd h₁ (by decide))
            have : e₁ ∈ F ∩ supp C := Finset.mem_inter.mpr ⟨h1F, h1supp⟩
            rw [hempty] at this; exact Finset.notMem_empty e₁ this
          have h2notF : e₂ ∉ F := by
            intro h2F
            have h2supp : e₂ ∈ supp C := mem_supp.mpr (fun h0 => by
              rw [h0, Sign.mul_zero'] at h₂; exact absurd h₂ (by decide))
            have : e₂ ∈ F ∩ supp C := Finset.mem_inter.mpr ⟨h2F, h2supp⟩
            rw [hempty] at this; exact Finset.notMem_empty e₂ this
          exact ⟨⟨⟨e₁, h1notF⟩, by rw [hWeq]; exact h₁⟩, ⟨⟨e₂, h2notF⟩, by rw [hWeq]; exact h₂⟩⟩
      have hne : (supp C).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at h0
        exact hCcirc.2.1 h0
      obtain ⟨e₀, he₀⟩ := hne
      have he₀notF : e₀ ∉ F := by
        intro h0F
        have : e₀ ∈ F ∩ supp C := Finset.mem_inter.mpr ⟨h0F, he₀⟩
        rw [hempty] at this; exact Finset.notMem_empty e₀ this
      have hCe₀ : C e₀ ≠ .zero := mem_supp.mp he₀
      obtain ⟨C₀', hC₀'circ, hC₀'conf, _⟩ :=
        conformal_cocircuit_of_covector (M.delete F).dual hC'mem (e₀ := ⟨e₀, he₀notF⟩) hCe₀
      exact hacyc C₀' ⟨hC₀'circ, conformal_isNonneg hC₀'conf fun x => hCnn x.1⟩
  have hfas_dual : IsOMFeedbackSet M F ↔ IsOMDijoin M.dual F := by
    simp [IsOMFeedbackSet, IsOMDijoin, isPosCocircuit_dual_iff]
  refine ⟨hfas_del, hfas_dual, ?_⟩
  intro hloopless ⟨hF, hFmin⟩
  have hdel_acyc : IsAcyclic (M.delete F) := hfas_del.mp hF
  obtain ⟨X', hX'mem, hX'pos⟩ := (om_acyclic_totallyCyclic_decomposition (M.delete F)).2.2.2.2.1.mp
    hdel_acyc
  obtain ⟨X, hXmem, hXeq⟩ := hX'mem
  have hX_out : ∀ e : E, e ∉ F → X e = .pos := fun e he =>
    (hXeq ⟨e, he⟩).symm.trans (hX'pos ⟨e, he⟩)
  have hX_in : ∀ f ∈ F, X f = .neg := by
    intro f hf
    have hnot : ¬ IsOMFeedbackSet M (F.erase f) := hFmin (F.erase f) (Finset.erase_ssubset hf)
    unfold IsOMFeedbackSet at hnot
    push Not at hnot
    obtain ⟨C, hCpos, hCempty⟩ := hnot
    have hCf_supp : f ∈ supp C := by
      obtain ⟨g, hg⟩ := hF C hCpos
      obtain ⟨hgF, hgC⟩ := Finset.mem_inter.mp hg
      by_cases hgf : g = f
      · exact hgf ▸ hgC
      · exfalso
        have : g ∈ F.erase f ∩ supp C :=
          Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hgf, hgF⟩, hgC⟩
        rw [hCempty] at this
        exact Finset.notMem_empty g this
    have hex_other : ∃ e₁ ∈ supp C, e₁ ≠ f := by
      by_contra hnone; push Not at hnone
      obtain ⟨W, hWmem, hWf⟩ := hloopless f
      have hCf : C f ≠ .zero := mem_supp.mp hCf_supp
      rcases hCpos.1.1 W hWmem with h0 | ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
      · rcases (Sign.mul_eq_zero_iff _ _).mp (h0 f) with hW0 | hC0
        · exact hWf hW0
        · exact hCf hC0
      · have h1eq : e₁ = f := hnone e₁ (mem_supp.mpr fun h0 => by
          rw [h0, Sign.mul_zero'] at h₁; exact absurd h₁ (by decide))
        have h2eq : e₂ = f := hnone e₂ (mem_supp.mpr fun h0 => by
          rw [h0, Sign.mul_zero'] at h₂; exact absurd h₂ (by decide))
        rw [h1eq] at h₁; rw [h2eq] at h₂; rw [h₁] at h₂; exact absurd h₂ (by decide)
    obtain ⟨e₁, he₁C, he₁ne⟩ := hex_other
    have he₁notF : e₁ ∉ F := by
      intro he₁F
      have : e₁ ∈ F.erase f ∩ supp C :=
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨he₁ne, he₁F⟩, he₁C⟩
      rw [hCempty] at this; exact Finset.notMem_empty e₁ this
    have hCe₁_pos : C e₁ = .pos := by
      have h0 := mem_supp.mp he₁C
      cases hv : C e₁ with
      | neg => exact absurd hv (hCpos.2 e₁)
      | zero => exact absurd hv h0
      | pos => rfl
    have hprod_pos : X e₁ * C e₁ = .pos := by
      rw [hX_out e₁ he₁notF, hCe₁_pos]; rfl
    rcases hCpos.1.1 X hXmem with h0 | ⟨_, ⟨e₂, he₂⟩⟩
    · have := h0 e₁; rw [hprod_pos] at this; exact absurd this (by decide)
    · have hCe₂_pos : C e₂ = .pos := by
        cases hv : C e₂ with
        | neg => exact absurd hv (hCpos.2 e₂)
        | zero => rw [hv, Sign.mul_zero'] at he₂; exact absurd he₂ (by decide)
        | pos => rfl
      have hXe₂_neg : X e₂ = .neg := by
        rw [hCe₂_pos, Sign.mul_pos'] at he₂; exact he₂
      have he₂F : e₂ ∈ F := by
        by_contra hnotF
        rw [hX_out e₂ hnotF] at hXe₂_neg; exact absurd hXe₂_neg (by decide)
      have he₂eq : e₂ = f := by
        by_contra hne
        have : e₂ ∈ F.erase f ∩ supp C :=
          Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, he₂F⟩,
            mem_supp.mpr (by rw [hCe₂_pos]; decide)⟩
        rw [hCempty] at this; exact Finset.notMem_empty e₂ this
      exact he₂eq ▸ hXe₂_neg
  rw [(om_acyclic_totallyCyclic_decomposition (M.reorient F)).2.2.2.2.1]
  refine ⟨reorVec F X, ?_, fun e => ?_⟩
  · change reorVec F (reorVec F X) ∈ M.covectors
    rw [reorVec_invol]; exact hXmem
  · unfold reorVec
    split_ifs with heF
    · rw [hX_in e heF]; rfl
    · exact hX_out e heF

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.om_minimal_feedback_reorient_acyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms om_minimal_feedback_reorient_acyclic

/-- Dual minimal-dijoin reorientation theorem: reorienting an inclusion-minimal dijoin of any
coloopless (bridgeless) oriented matroid yields a totally cyclic oriented matroid. -/
theorem om_minimal_dijoin_reorient_totallyCyclic (M : OrientedMatroid E) (J : Finset E)
    (hcoloopless : IsOMColoopless M) (hmin : IsMinimalOMDijoin M J) :
    IsTotallyCyclic (M.reorient J) := by
  have hminF : IsMinimalOMFeedbackSet M.dual J := by
    refine ⟨(om_minimal_feedback_reorient_acyclic M.dual J).2.1.mpr
        (by rw [om_dual_dual]; exact hmin.1),
      fun F' hF' hfas => hmin.2 F' hF' ?_⟩
    have := (om_minimal_feedback_reorient_acyclic M.dual F').2.1.mp hfas
    rwa [om_dual_dual] at this
  have hacyc : IsAcyclic (M.dual.reorient J) :=
    (om_minimal_feedback_reorient_acyclic M.dual J).2.2 hcoloopless hminF
  rw [← om_reorient_dual] at hacyc
  have htot := (om_acyclic_totallyCyclic_decomposition (M.reorient J).dual).2.2.2.2.2.1.mp hacyc
  rwa [om_dual_dual] at htot

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.om_minimal_dijoin_reorient_totallyCyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms om_minimal_dijoin_reorient_totallyCyclic

/-- Minimum weight `τ_dc(M, w)` of a positive cocircuit (dicut) of `M`. -/
noncomputable def minDicutWeight (M : OrientedMatroid E) (w : E → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : E → Sign, IsPosCocircuit M D ∧ ∑ e ∈ supp D, w e = k}

/-- Minimum weight `τ_cyc(M, w)` of a positive circuit (directed cycle) of `M`. -/
noncomputable def minCycleWeight (M : OrientedMatroid E) (w : E → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : E → Sign, IsPosCircuit M C ∧ ∑ e ∈ supp C, w e = k}

/-- Weighted packing of `k` dijoins respecting capacities `w : E → ℕ`. -/
def HasWeightedDijoinPacking (M : OrientedMatroid E) (w : E → ℕ) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset E,
    (∀ i : Fin k, IsOMDijoin M (J i)) ∧
    ∀ e : E, (Finset.univ.filter fun i : Fin k => e ∈ J i).card ≤ w e

/-- Weighted packing of `k` feedback sets respecting capacities `w : E → ℕ`. -/
def HasWeightedFASPacking (M : OrientedMatroid E) (w : E → ℕ) (k : ℕ) : Prop :=
  ∃ F : Fin k → Finset E,
    (∀ i : Fin k, IsOMFeedbackSet M (F i)) ∧
    ∀ e : E, (Finset.univ.filter fun i : Fin k => e ∈ F i).card ≤ w e

/-- Maximum weighted dijoin packing number `ν_dj(M, w)`. -/
noncomputable def maxDijoinPack (M : OrientedMatroid E) (w : E → ℕ) : ℕ :=
  sSup {k : ℕ | HasWeightedDijoinPacking M w k}

/-- Maximum weighted feedback-set packing number `ν_fas(M, w)`. -/
noncomputable def maxFASPack (M : OrientedMatroid E) (w : E → ℕ) : ℕ :=
  sSup {k : ℕ | HasWeightedFASPacking M w k}

/-- Exact weighted Woodall ↔ Feedback-Set Duality for all finite oriented matroids and all
weight functions `w : E → ℕ`:
`τ_dc(M, w) = τ_cyc(M*, w)` and `ν_dj(M, w) = ν_fas(M*, w)`, together with the weak packing
upper bound `k ≤ ∑ e ∈ supp D, w e`. -/
theorem om_woodall_fas_duality (M : OrientedMatroid E) (w : E → ℕ) :
    minDicutWeight M w = minCycleWeight M.dual w ∧
    (∀ k : ℕ, HasWeightedDijoinPacking M w k ↔ HasWeightedFASPacking M.dual w k) ∧
    maxDijoinPack M w = maxFASPack M.dual w ∧
    (∀ (k : ℕ) (D : E → Sign), HasWeightedDijoinPacking M w k → IsPosCocircuit M D →
      k ≤ ∑ e ∈ supp D, w e) := by
  have htau : minDicutWeight M w = minCycleWeight M.dual w := by
    simp [minDicutWeight, minCycleWeight, isPosCircuit_dual_iff]
  have hpack : ∀ k : ℕ, HasWeightedDijoinPacking M w k ↔ HasWeightedFASPacking M.dual w k := by
    intro k
    have hiff : ∀ S : Finset E, IsOMDijoin M S ↔ IsOMFeedbackSet M.dual S := by
      intro S
      have := (om_minimal_feedback_reorient_acyclic M.dual S).2.1
      rw [om_dual_dual] at this
      exact this.symm
    simp [HasWeightedDijoinPacking, HasWeightedFASPacking, hiff]
  have hnu : maxDijoinPack M w = maxFASPack M.dual w := by
    unfold maxDijoinPack maxFASPack
    congr 1; ext k; exact hpack k
  refine ⟨htau, hpack, hnu, ?_⟩
  rintro k D ⟨J, hJ, hcap⟩ hD
  have h1 : k ≤ ∑ i : Fin k, ∑ e ∈ supp D, (if e ∈ J i then (1 : ℕ) else 0) := by
    calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin k, ∑ e ∈ supp D, (if e ∈ J i then (1 : ℕ) else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨e, he⟩ := hJ i D hD
          obtain ⟨heJ, heD⟩ := Finset.mem_inter.mp he
          have hle : (if e ∈ J i then (1 : ℕ) else 0) ≤
              ∑ x ∈ supp D, (if x ∈ J i then (1 : ℕ) else 0) :=
            Finset.single_le_sum (f := fun x => if x ∈ J i then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) heD
          simpa [heJ] using hle
  calc k ≤ ∑ i : Fin k, ∑ e ∈ supp D, (if e ∈ J i then (1 : ℕ) else 0) := h1
    _ = ∑ e ∈ supp D, ∑ i : Fin k, (if e ∈ J i then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ e ∈ supp D, (Finset.univ.filter fun i : Fin k => e ∈ J i).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ e ∈ supp D, w e := Finset.sum_le_sum fun e _ => hcap e

/-- info: 'DATG.Core.OrientedMatroidsAndMinty.om_woodall_fas_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms om_woodall_fas_duality

end CycleCutUnification

section PlanarCombMapAndNL

/-! ### Self-Contained Oriented Combinatorial Maps, Genus-`0` Duality, & Neumann–Lara Bridge -/

/-- Orbit equivalence relation of a permutation `π : Equiv.Perm D`. -/
def orbitSetoid {D : Type*} (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨fun x => Equiv.Perm.SameCycle.refl π x, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Quotient type of orbits of `π : Equiv.Perm D`. -/
abbrev Orbit {D : Type*} (π : Equiv.Perm D) : Type _ := Quotient (orbitSetoid π)

/-- Canonical projection of a dart to its `π`-orbit. -/
def orbitOf {D : Type*} (π : Equiv.Perm D) (d : D) : Orbit π :=
  Quotient.mk (orbitSetoid π) d

/-- A finite combinatorial map (rotation system) on dart set `D`. -/
structure CombMap (D : Type*) [Fintype D] [DecidableEq D] where
  /-- Fixed-point-free edge-reversal involution `α`. -/
  α : Equiv.Perm D
  /-- Vertex cyclic rotation permutation `σ`. -/
  σ : Equiv.Perm D
  /-- `α` is an involution (`α (α d) = d`). -/
  α_invol : ∀ d : D, α (α d) = d
  /-- `α` has no fixed points. -/
  α_ne : ∀ d : D, α d ≠ d

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Face permutation `φ := σ⁻¹ * α` tracing the left face of each dart. -/
def φ (M : CombMap D) : Equiv.Perm D := M.σ⁻¹ * M.α

/-- Vertices of `M` (orbits of `σ`). -/
abbrev Vertex (M : CombMap D) : Type _ := Orbit M.σ

/-- Edges of `M` (orbits of `α`). -/
abbrev Edge (M : CombMap D) : Type _ := Orbit M.α

/-- Faces of `M` (orbits of `φ`). -/
abbrev Face (M : CombMap D) : Type _ := Orbit M.φ

/-- Vertex incident to dart `d`. -/
def vertOf (M : CombMap D) (d : D) : M.Vertex := orbitOf M.σ d

/-- Edge containing dart `d`. -/
def edgeOf (M : CombMap D) (d : D) : M.Edge := orbitOf M.α d

/-- Left face incident to dart `d`. -/
def faceOf (M : CombMap D) (d : D) : M.Face := orbitOf M.φ d

/-- Connected-component equivalence relation generated by `σ` and `α`. -/
def compRel (M : CombMap D) : D → D → Prop :=
  Relation.EqvGen fun x y => y = M.σ x ∨ y = M.α x

/-- Setoid of connected components of `M`. -/
def compSetoid (M : CombMap D) : Setoid D where
  r := M.compRel
  iseqv := Relation.EqvGen.is_equivalence _

/-- Connected components of `M`. -/
abbrev Comp (M : CombMap D) : Type _ := Quotient M.compSetoid

/-- Number of vertices `V(M)`. -/
noncomputable def numVertices (M : CombMap D) : ℕ := Nat.card M.Vertex

/-- Number of edges `E(M)`. -/
noncomputable def numEdges (M : CombMap D) : ℕ := Nat.card M.Edge

/-- Number of faces `F(M)`. -/
noncomputable def numFaces (M : CombMap D) : ℕ := Nat.card M.Face

/-- Number of connected components `C(M)`. -/
noncomputable def numComps (M : CombMap D) : ℕ := Nat.card M.Comp

/-- Euler characteristic `χ(M) = V(M) - E(M) + F(M)`. -/
noncomputable def eulerChar (M : CombMap D) : ℤ :=
  (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)

/-- Genus-`0` (planar) combinatorial map predicate: `V - E + F = 2 * C`. -/
def IsPlanarMap (M : CombMap D) : Prop :=
  M.eulerChar = 2 * (M.numComps : ℤ)

/-- Exact `90°`-CW dual combinatorial map `M*` with `α* = α` and `σ* = φ = σ⁻¹ * α`. -/
def dualMap (M : CombMap D) : CombMap D where
  α := M.α
  σ := M.φ
  α_invol := M.α_invol
  α_ne := M.α_ne

end CombMap

/-- An oriented combinatorial map: a `CombMap D` with a dart orientation `dir : D → Bool`
assigning opposite orientations to opposite darts `d` and `α d`. -/
structure OrientedCombMap (D : Type*) [Fintype D] [DecidableEq D] extends CombMap D where
  /-- Edge orientation (`true` on the forward dart, `false` on the reverse dart). -/
  dir : D → Bool
  /-- Opposite darts carry opposite orientations. -/
  dir_α : ∀ d : D, dir (α d) = !dir d

namespace OrientedCombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Forward darts (one per edge) of an oriented combinatorial map. -/
abbrev FwdDarts (M : OrientedCombMap D) : Type _ := {d : D // M.dir d = true}

/-- Exact `90°`-CW dual oriented combinatorial map `M*` sharing the same forward darts. -/
abbrev dualOrientedMap (M : OrientedCombMap D) : OrientedCombMap D where
  toCombMap := M.toCombMap.dualMap
  dir := M.dir
  dir_α := M.dir_α

/-- Primal multidigraph `D(M)` on `(M.Vertex, M.FwdDarts)`. -/
def toMultiDigraph (M : OrientedCombMap D) : MultiDigraph M.Vertex M.FwdDarts where
  src := fun e => M.vertOf e.1
  tgt := fun e => M.vertOf (M.α e.1)

/-- Dual dicut outgoing arcs `δ*⁺(U)` of a face subset `U`. -/
def dualOutDarts (M : OrientedCombMap D) [DecidableEq M.Face] (U : Finset M.Face) :
    Finset M.FwdDarts :=
  Finset.univ.filter fun e => M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U

/-- Dual dicut incoming arcs `δ*⁻(U)` of a face subset `U`. -/
def dualInDarts (M : OrientedCombMap D) [DecidableEq M.Face] (U : Finset M.Face) :
    Finset M.FwdDarts :=
  Finset.univ.filter fun e => M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U

/-- Proper nonempty dual dicut shore `U ⊆ F(M)` with `δ*⁻(U) = ∅`. -/
def IsDualDicutShore (M : OrientedCombMap D) [DecidableEq M.Face] (U : Finset M.Face) : Prop :=
  U.Nonempty ∧ (∃ f : M.Face, f ∉ U) ∧ M.dualInDarts U = ∅

/-- Dual dijoin: edge subset meeting every proper nonempty dual dicut of `M*`. -/
def IsDualDijoin (M : OrientedCombMap D) [DecidableEq M.Face] (J : Finset M.FwdDarts) : Prop :=
  ∀ U : Finset M.Face, M.IsDualDicutShore U → (J ∩ M.dualOutDarts U).Nonempty

/-- Undirected degree of a face `f` in an edge subset `J` of `M*` (counting half-edge incidences,
so dual self-loops / primal bridges contribute `2`). -/
noncomputable def dualUndirDeg (M : OrientedCombMap D) (J : Finset M.FwdDarts)
    (f : M.Face) : ℕ := by
  classical
  exact (J.filter fun e => M.faceOf e.1 = f).card + (J.filter fun e => M.faceOf (M.α e.1) = f).card

/-- Eulerian (even-degree) subgraph of the dual map `M*`. -/
def IsDualEulerian (M : OrientedCombMap D) (J : Finset M.FwdDarts) : Prop :=
  ∀ f : M.Face, Even (M.dualUndirDeg J f)

end OrientedCombMap

private lemma vertOf_σ {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (d : D) :
    M.vertOf (M.σ d) = M.vertOf d :=
  Quotient.sound ⟨-1, by simp⟩

private lemma vertOf_σ_inv {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (d : D) :
    M.vertOf (M.σ⁻¹ d) = M.vertOf d :=
  Quotient.sound ⟨1, by simp⟩

private lemma faceOf_σ_inv_eq_faceOf_α {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d : D) : M.faceOf (M.σ⁻¹ d) = M.faceOf (M.α d) := by
  apply Quotient.sound
  refine ⟨-1, ?_⟩
  change M.φ⁻¹ (M.σ⁻¹ d) = M.α d
  have hαinv : M.α⁻¹ = M.α := by
    ext x; apply M.α.injective; simp [M.α_invol]
  change (M.σ⁻¹ * M.α)⁻¹ (M.σ⁻¹ d) = M.α d
  simp [mul_inv_rev, hαinv]

/-- Universal all-genus dart orthogonality over `ℤ` (4-line permutation proof). -/
private lemma combMap_dart_orth_int {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (φ : M.Vertex → ℤ) (ψ : M.Face → ℤ) :
    ∑ e : M.FwdDarts, (φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1)) *
      (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) = 0 := by
  let f : D → ℤ := fun d =>
    (φ (M.vertOf (M.α d)) - φ (M.vertOf d)) * (ψ (M.faceOf (M.α d)) - ψ (M.faceOf d))
  have hf_α : ∀ d : D, f (M.α d) = f d := by
    intro d; simp only [f, M.α_invol]; ring
  have hdouble : ∑ d : D, f d = 2 * ∑ e : M.FwdDarts, f e.1 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset D)
      (fun d => M.dir d = true) f).symm
    have htrue : ∑ d ∈ Finset.univ.filter (fun d => M.dir d = true), f d =
        ∑ e : M.FwdDarts, f e.1 := by
      refine Finset.sum_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hfalse : ∑ d ∈ Finset.univ.filter (fun d => ¬ M.dir d = true), f d =
        ∑ e : M.FwdDarts, f e.1 := by
      refine Finset.sum_bij (fun d hd => ⟨M.α d, by
        have hnd : ¬ M.dir d = true := (Finset.mem_filter.mp hd).2
        have hdir : M.dir d = false := Bool.eq_false_iff.mpr hnd
        rw [M.dir_α, hdir]; rfl⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun d₁ _ d₂ _ h => M.α.injective (congrArg Subtype.val h))
        (fun e _ => ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [M.dir_α, e.2]; decide⟩, Subtype.ext (M.α_invol e.1)⟩)
        (fun d _ => (hf_α d).symm)
    rw [hpart, htrue, hfalse]; ring
  have hsum_α1 : ∑ d : D, φ (M.vertOf (M.α d)) * ψ (M.faceOf (M.α d)) =
      ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf d) :=
    Equiv.sum_comp M.α (fun d => φ (M.vertOf d) * ψ (M.faceOf d))
  have hsum_α2 : ∑ d : D, φ (M.vertOf (M.α d)) * ψ (M.faceOf d) =
      ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf (M.α d)) := by
    have h := Equiv.sum_comp M.α (fun d => φ (M.vertOf d) * ψ (M.faceOf (M.α d)))
    simpa only [M.α_invol] using h
  have hsum_σ : ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf d) =
      ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf (M.α d)) := by
    calc ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf d)
        = ∑ d : D, φ (M.vertOf (M.σ⁻¹ d)) * ψ (M.faceOf (M.σ⁻¹ d)) :=
          (Equiv.sum_comp M.σ⁻¹ (fun d => φ (M.vertOf d) * ψ (M.faceOf d))).symm
      _ = ∑ d : D, φ (M.vertOf d) * ψ (M.faceOf (M.α d)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [vertOf_σ_inv, faceOf_σ_inv_eq_faceOf_α]
  have hzero : ∑ d : D, f d = 0 := by
    have hexpand : ∀ d : D, f d =
        (φ (M.vertOf (M.α d)) * ψ (M.faceOf (M.α d)) + φ (M.vertOf d) * ψ (M.faceOf d)) -
        (φ (M.vertOf (M.α d)) * ψ (M.faceOf d) + φ (M.vertOf d) * ψ (M.faceOf (M.α d))) :=
      fun d => by simp only [f]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum_α1, hsum_α2, hsum_σ]; ring
  have h2 : 2 * ∑ e : M.FwdDarts, f e.1 = 0 := hdouble.symm.trans hzero
  change ∑ e : M.FwdDarts, f e.1 = 0
  omega

/-- Universal all-genus dart orthogonality over any commutative ring `R`, together with the
oriented matroid inclusion `L(OM(M*)) ⊆ L(OM(M))⊥` at every genus `g ≥ 0`. -/
theorem combMap_dart_orthogonality {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) :
    (∀ (R : Type*) [CommRing R] (φ : M.Vertex → R) (ψ : M.Face → R),
      ∑ e : M.FwdDarts, (φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1)) *
        (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) = 0) ∧
    (graphicOM M.dualOrientedMap.toMultiDigraph).covectors ⊆
      (graphicOM M.toMultiDigraph).dual.covectors := by
  classical
  have hVfin : Fintype M.Vertex := Fintype.ofFinite _
  have hFfin : Fintype M.Face := Fintype.ofFinite _
  refine ⟨?_, ?_⟩
  · intro R _ φ ψ
    have hbasis : ∀ (v : M.Vertex) (f : M.Face),
        ∑ e : M.FwdDarts,
          ((if M.vertOf (M.α e.1) = v then (1 : R) else 0) -
            (if M.vertOf e.1 = v then (1 : R) else 0)) *
          ((if M.faceOf (M.α e.1) = f then (1 : R) else 0) -
            (if M.faceOf e.1 = f then (1 : R) else 0)) = 0 := by
      intro v f
      have hint := combMap_dart_orth_int M (fun x => if x = v then 1 else 0)
        (fun y => if y = f then 1 else 0)
      have hcast := congrArg (Int.castRingHom R) hint
      simpa only [map_sum, map_mul, map_sub, map_zero, apply_ite (Int.castRingHom R), map_one]
        using hcast
    have hφ : ∀ x : M.Vertex, φ x = ∑ v : M.Vertex, φ v * (if x = v then (1 : R) else 0) := by
      intro x; simp
    have hψ : ∀ y : M.Face, ψ y = ∑ f : M.Face, ψ f * (if y = f then (1 : R) else 0) := by
      intro y; simp
    have hexpand : ∀ e : M.FwdDarts,
        (φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1)) *
          (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) =
        ∑ v : M.Vertex, ∑ f : M.Face, φ v * ψ f *
          (((if M.vertOf (M.α e.1) = v then (1 : R) else 0) -
              (if M.vertOf e.1 = v then (1 : R) else 0)) *
            ((if M.faceOf (M.α e.1) = f then (1 : R) else 0) -
              (if M.faceOf e.1 = f then (1 : R) else 0))) := by
      intro e
      have h1 : φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) =
          ∑ v : M.Vertex, φ v * ((if M.vertOf (M.α e.1) = v then (1 : R) else 0) -
            (if M.vertOf e.1 = v then (1 : R) else 0)) := by
        rw [hφ (M.vertOf (M.α e.1)), hφ (M.vertOf e.1), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      have h2 : ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1) =
          ∑ f : M.Face, ψ f * ((if M.faceOf (M.α e.1) = f then (1 : R) else 0) -
            (if M.faceOf e.1 = f then (1 : R) else 0)) := by
        rw [hψ (M.faceOf (M.α e.1)), hψ (M.faceOf e.1), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [← Finset.mul_sum, hbasis v f, mul_zero]
  · rintro Y ⟨ψ, rfl⟩ X ⟨φ, rfl⟩
    have hq : ∑ e : M.FwdDarts,
        ((φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) : ℤ) : ℚ) *
        ((ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1) : ℤ) : ℚ) = 0 := by
      exact_mod_cast combMap_dart_orth_int M φ ψ
    have hXeq : coboundaryInt M.toMultiDigraph φ =
        signVec (fun e : M.FwdDarts => ((φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) : ℤ) : ℚ)) := by
      funext e
      change Sign.ofInt (φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1)) = _
      exact Sign.ofInt_eq_ofOrdered_rat _
    have hYeq : coboundaryInt M.dualOrientedMap.toMultiDigraph ψ =
        signVec (fun e : M.FwdDarts => ((ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1) : ℤ) : ℚ)) := by
      funext e
      change Sign.ofInt (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) = _
      exact Sign.ofInt_eq_ofOrdered_rat _
    rw [hXeq, hYeq]
    exact orth_signVec_of_dot_zero hq

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.combMap_dart_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms combMap_dart_orthogonality

/-- Dimension formula `finrank 𝕜 W⊥ + finrank 𝕜 W = |E|` over any field `𝕜`. -/
private lemma finrank_orthSubspace_add {𝕜 E : Type*} [Field 𝕜] [Fintype E]
    (W : Submodule 𝕜 (E → 𝕜)) :
    Module.finrank 𝕜 (orthSubspace W) + Module.finrank 𝕜 W = Fintype.card E := by
  classical
  let ev : (E → 𝕜) →ₗ[𝕜] (W →ₗ[𝕜] 𝕜) :=
    { toFun := fun y =>
        { toFun := fun x => ∑ e : E, x.1 e * y e
          map_add' := fun x₁ x₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hmul : ∀ e : E, c * x.1 e * y e = c * (x.1 e * y e) := fun e => by ring
            simp_rw [hmul, ← Finset.mul_sum] }
      map_add' := fun y₁ y₂ => by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        have hmul : ∀ e : E, x.1 e * (c * y e) = c * (x.1 e * y e) := fun e => by ring
        simp_rw [hmul, ← Finset.mul_sum] }
  have hker : LinearMap.ker ev = orthSubspace W := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, ev, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h x hx; exact h ⟨x, hx⟩
    · intro h x; exact h x.1 x.2
  have hsurj : Function.Surjective ev := by
    intro ℓ
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ℓ
    refine ⟨fun e => g (Pi.single e (1 : 𝕜)), ?_⟩
    ext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ e : E, x.1 e • Pi.single e (1 : 𝕜) = x.1 := by
      funext e₀
      simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ e : E, x.1 e * g (Pi.single e (1 : 𝕜))
        = ∑ e : E, g (x.1 e • Pi.single e (1 : 𝕜)) :=
          Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul]
      _ = g (∑ e : E, x.1 e • Pi.single e (1 : 𝕜)) := (map_sum g _ _).symm
      _ = g x.1 := by rw [hsum]
      _ = (g ∘ₗ W.subtype) x := rfl
      _ = ℓ x := by rw [hg]
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, hker, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one,
    Module.finrank_pi] at h1
  omega

/-- Exact cardinality of forward darts equals the number of edges `E(M)`. -/
private lemma card_fwdDarts_eq_numEdges {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) : Fintype.card M.FwdDarts = M.numEdges := by
  have hpow : ∀ k : ℤ, M.α ^ k = 1 ∨ M.α ^ k = M.α := by
    have hsq : M.α * M.α = 1 := by ext d; simp [Equiv.Perm.mul_apply, M.α_invol]
    have hnat : ∀ n : ℕ, M.α ^ n = 1 ∨ M.α ^ n = M.α := by
      intro n
      induction n with
      | zero => exact Or.inl (pow_zero _)
      | succ n ih =>
        rcases ih with h | h
        · right; rw [pow_succ, h, one_mul]
        · left; rw [pow_succ, h, hsq]
    intro k
    have hinv : M.α⁻¹ = M.α := by ext d; apply M.α.injective; simp [M.α_invol]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast]; exact hnat n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hinv]; exact hnat n
  let toFwd : D → M.FwdDarts := fun d =>
    if h : M.dir d = true then ⟨d, h⟩
    else ⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩
  have htoFwd_α : ∀ d : D, toFwd (M.α d) = toFwd d := by
    intro d
    by_cases hd : M.dir d = true
    · have hnd : ¬ M.dir (M.α d) = true := by rw [M.dir_α, hd]; decide
      simp [toFwd, hd, hnd, M.α_invol]
    · have hαd : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
      simp [toFwd, hd, hαd]
  let invEdge : M.Edge → M.FwdDarts := Quotient.lift toFwd fun d₁ d₂ hsc => by
    obtain ⟨k, hk⟩ := hsc
    rcases hpow k with h1 | h2
    · rw [h1, Equiv.Perm.coe_one, id_eq] at hk; rw [hk]
    · rw [h2] at hk; rw [← hk, htoFwd_α]
  let equiv : M.FwdDarts ≃ M.Edge :=
    { toFun := fun e => M.edgeOf e.1
      invFun := invEdge
      left_inv := fun e => by simp [invEdge, CombMap.edgeOf, orbitOf, toFwd, e.2]
      right_inv := fun x => by
        refine Quotient.inductionOn x fun d => ?_
        change M.edgeOf (toFwd d).1 = M.edgeOf d
        by_cases hd : M.dir d = true
        · simp [toFwd, hd]
        · simp only [toFwd, hd]
          exact Quotient.sound ⟨1, by simp [M.α_invol]⟩ }
  rw [CombMap.numEdges, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr equiv

/-- The dual map has the exact same connected components as `M`. -/
private lemma dualMap_compRel_eq {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    M.dualMap.compRel = M.compRel := by
  have hσinv : ∀ x : D, M.σ (M.σ⁻¹ x) = x := fun x => by
    change (M.σ * M.σ⁻¹) x = x; rw [mul_inv_cancel]; rfl
  have hinvσ : ∀ x : D, M.σ⁻¹ (M.σ x) = x := fun x => by
    change (M.σ⁻¹ * M.σ) x = x; rw [inv_mul_cancel]; rfl
  have hα_rel : ∀ d : D, M.compRel d (M.α d) := fun d => Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hσ_rel : ∀ d : D, M.compRel d (M.σ d) := fun d => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hσ_inv_rel : ∀ d : D, M.compRel d (M.σ⁻¹ d) := fun d => by
    have h := Relation.EqvGen.symm _ _ (hσ_rel (M.σ⁻¹ d))
    rwa [hσinv] at h
  have hφ_rel : ∀ d : D, M.compRel d (M.φ d) := fun d =>
    Relation.EqvGen.trans _ _ _ (hα_rel d) (hσ_inv_rel (M.α d))
  have hα_dual : ∀ d : D, M.dualMap.compRel d (M.α d) :=
    fun d => Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hφ_dual : ∀ d : D, M.dualMap.compRel d (M.φ d) :=
    fun d => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hσ_dual : ∀ d : D, M.dualMap.compRel d (M.σ d) := fun d => by
    have hstep : M.φ (M.α (M.σ d)) = d := by
      change M.σ⁻¹ (M.α (M.α (M.σ d))) = d
      rw [M.α_invol, hinvσ]
    have h1 := Relation.EqvGen.trans _ _ _ (hα_dual (M.σ d)) (hφ_dual (M.α (M.σ d)))
    rw [hstep] at h1
    exact Relation.EqvGen.symm _ _ h1
  funext x y
  apply propext
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact hφ_rel a
      · exact hα_rel a
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact hσ_dual a
      · exact hα_dual a
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma dualOrientedMap_numComps_eq {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) : M.dualOrientedMap.numComps = M.numComps := by
  have hrel : ∀ x y : D, M.dualOrientedMap.compRel x y ↔ M.compRel x y := by
    have heq : M.dualOrientedMap.compRel = M.compRel := dualMap_compRel_eq M.toCombMap
    intro x y; rw [heq]
  let e : M.dualOrientedMap.Comp ≃ M.Comp :=
    { toFun := Quotient.lift (Quotient.mk M.compSetoid) fun _ _ h =>
        Quotient.sound ((hrel _ _).mp h)
      invFun := Quotient.lift (Quotient.mk M.dualOrientedMap.compSetoid) fun _ _ h =>
        Quotient.sound ((hrel _ _).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  exact Nat.card_congr e

/-- For any connected oriented combinatorial map `M` (`M.numComps = 1`) and any field `𝕜`,
`finrank 𝕜 (cutSubspace 𝕜 M) = V(M) - 1` and `1 ≤ V(M)`. -/
private lemma finrank_cutSubspace_connected {D : Type*} [Fintype D] [DecidableEq D]
    (𝕜 : Type*) [Field 𝕜] (M : OrientedCombMap D) (hconn : M.numComps = 1) :
    Module.finrank 𝕜 (cutSubspace 𝕜 M.toMultiDigraph) = M.numVertices - 1 ∧
      1 ≤ M.numVertices := by
  classical
  have hVfin : Fintype M.Vertex := Fintype.ofFinite _
  obtain ⟨hsub, ⟨c₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hconn
  obtain ⟨d₀, _⟩ := Quotient.exists_rep c₀
  have hVne : Nonempty M.Vertex := ⟨M.vertOf d₀⟩
  have hVpos : 1 ≤ M.numVertices := by
    rw [CombMap.numVertices, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr hVne
  have hker : LinearMap.ker (coboundaryMap 𝕜 M.toMultiDigraph) =
      Submodule.span 𝕜 {fun _ : M.Vertex => (1 : 𝕜)} := by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hφ
      have hα_eq : ∀ d : D, φ (M.vertOf (M.α d)) = φ (M.vertOf d) := by
        intro d
        by_cases hd : M.dir d = true
        · have h0 := congrFun hφ ⟨d, hd⟩
          change φ (M.vertOf (M.α d)) - φ (M.vertOf d) = 0 at h0
          exact sub_eq_zero.mp h0
        · have hαd : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
          have h0 := congrFun hφ ⟨M.α d, hαd⟩
          change φ (M.vertOf (M.α (M.α d))) - φ (M.vertOf (M.α d)) = 0 at h0
          rw [M.α_invol] at h0
          exact (sub_eq_zero.mp h0).symm
      have hcomp_eq : ∀ d₁ d₂ : D, M.compRel d₁ d₂ → φ (M.vertOf d₁) = φ (M.vertOf d₂) := by
        intro d₁ d₂ hrel
        induction hrel with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact (vertOf_σ M.toCombMap a).symm ▸ rfl
          · exact (hα_eq a).symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      refine ⟨φ (M.vertOf d₀), ?_⟩
      funext v
      obtain ⟨d, rfl⟩ := Quotient.exists_rep v
      have hq : (Quotient.mk M.compSetoid d₀ : M.Comp) = Quotient.mk M.compSetoid d :=
        hsub.elim _ _
      have hrel : M.compRel d₀ d := Quotient.exact hq
      have heq := hcomp_eq d₀ d hrel
      simpa [CombMap.vertOf, orbitOf] using heq
    · rintro ⟨c, rfl⟩
      funext e
      simp [coboundaryMap, OrientedCombMap.toMultiDigraph]
  have hone_ne : (fun _ : M.Vertex => (1 : 𝕜)) ≠ 0 := by
    intro h0
    have := congrFun h0 (M.vertOf d₀)
    exact one_ne_zero this
  have hker_rank : Module.finrank 𝕜 (LinearMap.ker (coboundaryMap 𝕜 M.toMultiDigraph)) = 1 := by
    rw [hker, finrank_span_singleton hone_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundaryMap 𝕜 M.toMultiDigraph)
  rw [hker_rank, Module.finrank_pi, ← Nat.card_eq_fintype_card] at hrn
  exact ⟨by change Module.finrank 𝕜 (LinearMap.range (coboundaryMap 𝕜 M.toMultiDigraph)) =
      Nat.card M.Vertex - 1; omega, hVpos⟩

/-- Exact genus-`0` oriented matroid duality for connected planar oriented combinatorial maps:
`graphicOM M.dualOrientedMap.toMultiDigraph = (graphicOM M.toMultiDigraph).dual`
(`OM(M*) = OM(M)*`). -/
theorem planar_combMap_om_dual_eq {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hplanar : M.IsPlanarMap) :
    graphicOM M.dualOrientedMap.toMultiDigraph = (graphicOM M.toMultiDigraph).dual := by
  have hle : cutSubspace ℚ M.dualOrientedMap.toMultiDigraph ≤
      orthSubspace (cutSubspace ℚ M.toMultiDigraph) := by
    rintro _ ⟨ψ, rfl⟩ _ ⟨φ, rfl⟩
    exact (combMap_dart_orthogonality M).1 ℚ φ ψ
  have hconn_dual : M.dualOrientedMap.numComps = 1 := by
    rw [dualOrientedMap_numComps_eq]; exact hconn
  obtain ⟨hrankM, hVpos⟩ := finrank_cutSubspace_connected ℚ M hconn
  obtain ⟨hrankM', hFpos⟩ := finrank_cutSubspace_connected ℚ M.dualOrientedMap hconn_dual
  have horth_rank := finrank_orthSubspace_add (cutSubspace ℚ M.toMultiDigraph)
  rw [card_fwdDarts_eq_numEdges M, hrankM] at horth_rank
  have heuler : (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 := by
    have h := hplanar; unfold CombMap.IsPlanarMap CombMap.eulerChar at h
    rw [hconn] at h; simpa using h
  have hF_eq : M.dualOrientedMap.numVertices = M.numFaces := rfl
  have hrank_eq : Module.finrank ℚ (cutSubspace ℚ M.dualOrientedMap.toMultiDigraph) =
      Module.finrank ℚ (orthSubspace (cutSubspace ℚ M.toMultiDigraph)) := by
    rw [hrankM', hF_eq]
    omega
  have hsub_eq : cutSubspace ℚ M.dualOrientedMap.toMultiDigraph =
      orthSubspace (cutSubspace ℚ M.toMultiDigraph) :=
    Submodule.eq_of_le_of_finrank_eq hle hrank_eq
  rw [graphicOM_eq_linearSubspaceOM M.dualOrientedMap.toMultiDigraph,
    graphicOM_eq_linearSubspaceOM M.toMultiDigraph, hsub_eq, ← linearSubspaceOM_dual]

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.planar_combMap_om_dual_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_combMap_om_dual_eq

/-- Coboundary support of a vertex `k`-coloring `φ : V → Fin k`: all non-monochromatic arcs. -/
def coboundarySupp {V A : Type*} [Fintype A] (D : MultiDigraph V A) {k : ℕ}
    (φ : V → Fin k) : Finset A :=
  Finset.univ.filter fun a => φ (D.src a) ≠ φ (D.tgt a)

private lemma mem_coboundarySupp {V A : Type*} [Fintype A] (D : MultiDigraph V A) {k : ℕ}
    (φ : V → Fin k) (a : A) : a ∈ coboundarySupp D φ ↔ φ (D.src a) ≠ φ (D.tgt a) := by
  simp [coboundarySupp]

/-- Acyclic `k`-coloring predicate: no positive circuit (directed cycle) is monochromatic. -/
def IsAcyclicColoring {V A : Type*} [Fintype A] [DecidableEq A] (D : MultiDigraph V A) {k : ℕ}
    (φ : V → Fin k) : Prop :=
  ∀ C : A → Sign, IsPosCircuit (graphicOM D) C →
    ¬ ∃ c : Fin k, ∀ a ∈ supp C, φ (D.src a) = c ∧ φ (D.tgt a) = c

/-- Dichromatic number bound `vecChi(D) ≤ k`: `D` admits an acyclic `k`-coloring. -/
def vecChiLe {V A : Type*} [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, IsAcyclicColoring D φ

/-- Exact oriented-matroid characterization of dichromatic number `vecChi(D) ≤ k`:
a coloring `φ : V → Fin k` is acyclic iff its coboundary support is a feedback arc set of `D`. -/
theorem vecChiLe_iff_exists_coloring_fas {V A : Type*} [Finite V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (k : ℕ) :
    vecChiLe D k ↔ ∃ φ : V → Fin k, IsOMFeedbackSet (graphicOM D) (coboundarySupp D φ) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun C hCpos => ?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hconst_arc : ∀ a ∈ supp C, φ (D.src a) = φ (D.tgt a) := by
      intro a ha
      by_contra hne
      have : a ∈ coboundarySupp D φ ∩ supp C :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩, ha⟩
      rw [hempty] at this
      exact Finset.notMem_empty a this
    obtain ⟨e₀, w, hw, hCeq⟩ := (graphicOM_circuit_iff_elementaryCycle D C).mp hCpos.1
    have hsupp_eq : supp C = insert e₀ (w.map Prod.fst).toFinset := by
      have hsc : supp C = supp (signedCycleVec e₀ w) := by
        rcases hCeq with rfl | rfl
        · rfl
        · exact supp_neg _
      rw [hsc]
      ext a
      simp only [mem_supp, signedCycleVec, Finset.mem_insert, List.mem_toFinset, List.mem_map]
      by_cases hae : a = e₀
      · simp [hae]
      · simp only [hae, ↓reduceIte, false_or]
        constructor
        · intro hne0
          split_ifs at hne0 with h1 h2
          · exact ⟨(a, true), h1, rfl⟩
          · exact ⟨(a, false), h2, rfl⟩
          · exact absurd rfl hne0
        · rintro ⟨⟨a', b⟩, hmem, rfl⟩
          cases b
          · split_ifs <;> simp_all
          · simp [hmem]
    have hwalk_const : ∀ (u v : V) (l : List (A × Bool)),
        IsSignedWalk D u v l → (∀ s ∈ l, φ (D.src s.1) = φ (D.tgt s.1)) →
        ∀ s ∈ l, φ (D.src s.1) = φ u ∧ φ (D.tgt s.1) = φ u := by
      intro u v l
      induction l generalizing u with
      | nil => intro _ _ _ hs; simp at hs
      | cons s₀ ls ih =>
        intro hl hall s hs
        obtain ⟨h1, hls⟩ := hl
        have hs₀_eq : φ (D.src s₀.1) = φ (D.tgt s₀.1) := hall s₀ List.mem_cons_self
        have hu_next : φ (stepEnd D s₀).2 = φ u := by
          cases hs0 : s₀.2 <;> simp only [stepEnd, hs0, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
          · rw [← h1, hs₀_eq]
          · rw [← h1, hs₀_eq]
        rcases List.mem_cons.mp hs with rfl | hmem
        · cases hs0 : s.2 <;> simp only [stepEnd, hs0, ↓reduceIte, Bool.false_eq_true] at h1
          · exact ⟨hs₀_eq.trans (h1 ▸ rfl), h1 ▸ rfl⟩
          · exact ⟨h1 ▸ rfl, hs₀_eq.symm.trans (h1 ▸ rfl)⟩
        · obtain ⟨ha, hb⟩ :=
            ih (stepEnd D s₀).2 hls (fun t ht => hall t (List.mem_cons_of_mem s₀ ht)) s hmem
          exact ⟨ha.trans hu_next, hb.trans hu_next⟩
    apply hφ C hCpos
    refine ⟨φ (D.tgt e₀), fun a ha => ?_⟩
    rw [hsupp_eq, Finset.mem_insert] at ha
    rcases ha with rfl | hamem
    · have he₀_eq := hconst_arc a (by rw [hsupp_eq]; exact Finset.mem_insert_self _ _)
      exact ⟨he₀_eq, rfl⟩
    · obtain ⟨s, hsmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hamem)
      exact hwalk_const (D.tgt e₀) (D.src e₀) w hw.1
        (fun t ht => hconst_arc t.1 (by
          rw [hsupp_eq]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨t, ht, rfl⟩)))) s hsmem
  · rintro ⟨φ, hF⟩
    refine ⟨φ, fun C hCpos hmono => ?_⟩
    obtain ⟨c, hc⟩ := hmono
    obtain ⟨a, ha⟩ := hF C hCpos
    obtain ⟨haCob, haC⟩ := Finset.mem_inter.mp ha
    have hne : φ (D.src a) ≠ φ (D.tgt a) := (Finset.mem_filter.mp haCob).2
    obtain ⟨h1, h2⟩ := hc a haC
    exact hne (h1.trans h2.symm)

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.vecChiLe_iff_exists_coloring_fas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecChiLe_iff_exists_coloring_fas

/-- Exact identification of oriented-matroid dijoins of `graphicOM D` with shore-based dijoins. -/
theorem isOMDijoin_graphicOM_iff_dicutShore {V A : Type*} [Finite V] [DecidableEq V] [Fintype A]
    [DecidableEq A] (D : MultiDigraph V A) (J : Finset A) :
    IsOMDijoin (graphicOM D) J ↔ ∀ U : Finset V, IsDicutShore D U → (J ∩ outArcs D U).Nonempty := by
  constructor
  · intro hJ U ⟨hout, hin⟩
    have hKmem : signedCut D U ∈ (graphicOM D).covectors :=
      ⟨fun v => if v ∈ U then 0 else 1, signedCut_eq_coboundaryInt D U⟩
    have hKnn : IsNonneg (signedCut D U) := by
      intro a hneg
      have ha_in : a ∈ inArcs D U := by
        unfold signedCut at hneg
        by_cases h1 : D.src a ∈ U ∧ D.tgt a ∉ U
        · simp [h1] at hneg
        · by_cases h2 : D.src a ∉ U ∧ D.tgt a ∈ U
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩
          · simp [h1, h2] at hneg
      rw [hin] at ha_in
      exact Finset.notMem_empty a ha_in
    obtain ⟨a₀, ha₀⟩ := hout
    have ha₀_pos : signedCut D U a₀ = .pos := by
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp ha₀).2
      simp [signedCut, hs, ht]
    obtain ⟨K₀, hK₀coc, hK₀conf, _⟩ :=
      conformal_cocircuit_of_covector (graphicOM D) hKmem (by rw [ha₀_pos]; decide)
    have hK₀pos : IsPosCocircuit (graphicOM D) K₀ := ⟨hK₀coc, conformal_isNonneg hK₀conf hKnn⟩
    obtain ⟨a, ha⟩ := hJ K₀ hK₀pos
    obtain ⟨haJ, haK₀⟩ := Finset.mem_inter.mp ha
    have haK : a ∈ supp (signedCut D U) := conformal_supp_subset hK₀conf haK₀
    have ha_out : a ∈ outArcs D U := by
      have hne := mem_supp.mp haK
      have hnn := hKnn a
      unfold signedCut at hne hnn
      split_ifs at hne hnn with h1 h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩
      · exact absurd rfl hnn
      · exact absurd rfl hne
    exact ⟨a, Finset.mem_inter.mpr ⟨haJ, ha_out⟩⟩
  · intro hJ K ⟨hKcoc, hKnn⟩
    obtain ⟨⟨U, rfl⟩, hKne, _⟩ := (graphicOM_cocircuit_iff_elementaryCut D K).mp hKcoc
    have hsupp_eq : supp (signedCut D U) = outArcs D U := by
      ext a
      simp only [mem_supp, outArcs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnn := hKnn a
      unfold signedCut at hnn ⊢
      split_ifs at hnn ⊢ with h1 h2
      · simp [h1]
      · exact absurd rfl hnn
      · simp [h1]
    have hin : inArcs D U = ∅ := by
      ext a
      simp only [inArcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h2
      have hneg : signedCut D U a = .neg := by simp [signedCut, h2]
      exact hKnn a hneg
    have hout : (outArcs D U).Nonempty := by
      rw [← hsupp_eq]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      exact hKne hempty
    rw [hsupp_eq]
    exact hJ U ⟨hout, hin⟩

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.isOMDijoin_graphicOM_iff_dicutShore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOMDijoin_graphicOM_iff_dicutShore

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private lemma zmod2_sub_eq_one_iff (a b : ZMod 2) :
    a - b = 1 ↔ (b = 0 ∧ a ≠ 0) ∨ (b ≠ 0 ∧ a = 0) := by
  revert a b; decide

/-- Exact genus-`0` `ZMod 2` cycle–cut duality: on any connected planar oriented combinatorial
map `M`, an edge subset `J` is an Eulerian (even-degree) subgraph of `M*` iff `J` is the support
of a primal cut `signedCut M.toMultiDigraph U`. -/
theorem planar_dualEulerian_iff_primalCut {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hplanar : M.IsPlanarMap)
    (J : Finset M.FwdDarts) :
    M.IsDualEulerian J ↔
      ∃ U : Finset M.Vertex,
        by classical exact J = supp (signedCut M.toMultiDigraph U) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hVfin : Fintype M.Vertex := Fintype.ofFinite _
  have hFfin : Fintype M.Face := Fintype.ofFinite _
  have hle : cutSubspace (ZMod 2) M.toMultiDigraph ≤
      orthSubspace (cutSubspace (ZMod 2) M.dualOrientedMap.toMultiDigraph) := by
    rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
    change ∑ e : M.FwdDarts, (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) *
      (φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1)) = 0
    have h := (combMap_dart_orthogonality M).1 (ZMod 2) φ ψ
    simpa only [mul_comm] using h
  have hconn_dual : M.dualOrientedMap.numComps = 1 := by
    rw [dualOrientedMap_numComps_eq]; exact hconn
  obtain ⟨hrankM, hVpos⟩ := finrank_cutSubspace_connected (ZMod 2) M hconn
  obtain ⟨hrankM', hFpos⟩ := finrank_cutSubspace_connected (ZMod 2) M.dualOrientedMap hconn_dual
  have horth_rank :=
    finrank_orthSubspace_add (cutSubspace (ZMod 2) M.dualOrientedMap.toMultiDigraph)
  rw [card_fwdDarts_eq_numEdges M, hrankM'] at horth_rank
  have heuler : (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 := by
    have h := hplanar; unfold CombMap.IsPlanarMap CombMap.eulerChar at h
    rw [hconn] at h; simpa using h
  have hF_eq : M.dualOrientedMap.numVertices = M.numFaces := rfl
  have hrank_eq : Module.finrank (ZMod 2) (cutSubspace (ZMod 2) M.toMultiDigraph) =
      Module.finrank (ZMod 2)
        (orthSubspace (cutSubspace (ZMod 2) M.dualOrientedMap.toMultiDigraph)) := by
    rw [hrankM]; rw [hF_eq] at horth_rank; omega
  have hsub_eq : cutSubspace (ZMod 2) M.toMultiDigraph =
      orthSubspace (cutSubspace (ZMod 2) M.dualOrientedMap.toMultiDigraph) :=
    Submodule.eq_of_le_of_finrank_eq hle hrank_eq
  let χ : M.FwdDarts → ZMod 2 := fun e => if e ∈ J then 1 else 0
  have hdot_deg : ∀ ψ : M.Face → ZMod 2,
      ∑ e : M.FwdDarts,
        (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) * χ e =
      ∑ f : M.Face, ψ f * (M.dualUndirDeg J f : ZMod 2) := by
    intro ψ
    have hterm : ∀ e : M.FwdDarts,
        (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) * χ e =
        ∑ f : M.Face, ψ f *
          ((if M.faceOf (M.α e.1) = f then χ e else 0) +
            (if M.faceOf e.1 = f then χ e else 0)) := by
      intro e
      rw [zmod2_sub_eq_add, add_mul]
      simp [Finset.sum_add_distrib, mul_add]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    have h1 : ∑ e : M.FwdDarts, (if M.faceOf (M.α e.1) = f then χ e else 0) =
        ((J.filter fun e => M.faceOf (M.α e.1) = f).card : ZMod 2) := by
      have hcard : (J.filter fun e => M.faceOf (M.α e.1) = f).card =
          ∑ e : M.FwdDarts, (if M.faceOf (M.α e.1) = f then (if e ∈ J then 1 else 0) else 0) := by
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ J)]
        · refine Finset.sum_congr rfl fun e he => by simp [he]
        · intro e _ heJ; simp [heJ]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hf : M.faceOf (M.α e.1) = f <;> by_cases heJ : e ∈ J <;> simp [χ, hf, heJ]
    have h2 : ∑ e : M.FwdDarts, (if M.faceOf e.1 = f then χ e else 0) =
        ((J.filter fun e => M.faceOf e.1 = f).card : ZMod 2) := by
      have hcard : (J.filter fun e => M.faceOf e.1 = f).card =
          ∑ e : M.FwdDarts, (if M.faceOf e.1 = f then (if e ∈ J then 1 else 0) else 0) := by
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ J)]
        · refine Finset.sum_congr rfl fun e he => by simp [he]
        · intro e _ heJ; simp [heJ]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hf : M.faceOf e.1 = f <;> by_cases heJ : e ∈ J <;> simp [χ, hf, heJ]
    rw [h1, h2]
    unfold OrientedCombMap.dualUndirDeg
    simp only [Nat.cast_add, add_comm]
  have heul_iff : M.IsDualEulerian J ↔
      χ ∈ orthSubspace (cutSubspace (ZMod 2) M.dualOrientedMap.toMultiDigraph) := by
    constructor
    · rintro heul _ ⟨ψ, rfl⟩
      change ∑ e : M.FwdDarts, (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) * χ e = 0
      rw [hdot_deg ψ]
      refine Finset.sum_eq_zero fun f _ => ?_
      have h0 : (M.dualUndirDeg J f : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff (M.dualUndirDeg J f) 2).mpr (even_iff_two_dvd.mp (heul f))
      rw [h0, mul_zero]
    · intro horth f
      let ψ : M.Face → ZMod 2 := fun g => if g = f then 1 else 0
      have h0 : ∑ e : M.FwdDarts, (ψ (M.faceOf (M.α e.1)) - ψ (M.faceOf e.1)) * χ e = 0 :=
        horth (coboundaryMap (ZMod 2) M.dualOrientedMap.toMultiDigraph ψ) ⟨ψ, rfl⟩
      rw [hdot_deg ψ] at h0
      have hsingle : ∑ g : M.Face, ψ g * (M.dualUndirDeg J g : ZMod 2) =
          (M.dualUndirDeg J f : ZMod 2) := by
        simp [ψ]
      rw [hsingle] at h0
      exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (M.dualUndirDeg J f) 2).mp h0)
  have hcut_iff : χ ∈ cutSubspace (ZMod 2) M.toMultiDigraph ↔
      ∃ U : Finset M.Vertex, J = supp (signedCut M.toMultiDigraph U) := by
    constructor
    · rintro ⟨φ, hφ⟩
      let U : Finset M.Vertex := Finset.univ.filter fun v => φ v = 0
      refine ⟨U, ?_⟩
      ext e
      have heq := congrFun hφ e
      change φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) = χ e at heq
      simp only [mem_supp, signedCut, OrientedCombMap.toMultiDigraph, U, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases heJ : e ∈ J
      · have h1 : φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) = 1 := by simpa [χ, heJ] using heq
        rcases (zmod2_sub_eq_one_iff _ _).mp h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simp [heJ, hs, ht]
        · simp [heJ, hs, ht]
      · have h0 : φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) = 0 := by simpa [χ, heJ] using heq
        have hnot1 : φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) ≠ 1 := by
          rw [h0]; exact zero_ne_one
        have hboth := mt (zmod2_sub_eq_one_iff _ _).mpr hnot1
        push Not at hboth
        simp only [heJ, false_iff, not_not]
        split_ifs with h1 h2
        · exact absurd (hboth.1 h1.1) h1.2
        · exact absurd h2.2 (hboth.2 h2.1)
        · rfl
    · rintro ⟨U, rfl⟩
      let φ : M.Vertex → ZMod 2 := fun v => if v ∈ U then 0 else 1
      refine ⟨φ, ?_⟩
      funext e
      change φ (M.vertOf (M.α e.1)) - φ (M.vertOf e.1) =
        if e ∈ supp (signedCut M.toMultiDigraph U) then 1 else 0
      simp only [mem_supp, signedCut, OrientedCombMap.toMultiDigraph, φ]
      by_cases hs : M.vertOf e.1 ∈ U <;> by_cases ht : M.vertOf (M.α e.1) ∈ U <;>
        simp [hs, ht]
  rw [heul_iff, ← hsub_eq, hcut_iff]

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.planar_dualEulerian_iff_primalCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planar_dualEulerian_iff_primalCut

private lemma mem_outArcs {V A : Type*} [DecidableEq V] [Fintype A] (D : MultiDigraph V A)
    (U : Finset V) (a : A) : a ∈ outArcs D U ↔ D.src a ∈ U ∧ D.tgt a ∉ U := by
  simp [outArcs]

/-- Exact cross-target unification theorem (`Neumann–Lara` ↔ `Woodall` / `PlanarDuality`):
For every connected planar oriented combinatorial map `M`, the following are equivalent:
1. `vecChi(M) ≤ 2` (`M` admits an acyclic `2`-coloring),
2. `M*` contains an **Eulerian (even-degree) oriented-matroid dijoin**,
3. `M*` contains an **Eulerian (even-degree) shore-based dijoin** (`IsDualDijoin`). -/
theorem nl_planar_eulerian_dijoin_duality {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hplanar : M.IsPlanarMap) :
    (vecChiLe M.toMultiDigraph 2 ↔
      ∃ J : Finset M.FwdDarts,
        M.IsDualEulerian J ∧ IsOMDijoin (graphicOM M.dualOrientedMap.toMultiDigraph) J) ∧
    (vecChiLe M.toMultiDigraph 2 ↔
      ∃ J : Finset M.FwdDarts,
        M.IsDualEulerian J ∧ by classical exact M.IsDualDijoin J) := by
  classical
  have hFfin : Fintype M.Face := Fintype.ofFinite _
  have hVfin : Fintype M.Vertex := Fintype.ofFinite _
  have hom_dual : graphicOM M.dualOrientedMap.toMultiDigraph =
      (graphicOM M.toMultiDigraph).dual := planar_combMap_om_dual_eq M hconn hplanar
  have h2_iff : vecChiLe M.toMultiDigraph 2 ↔
      ∃ U : Finset M.Vertex,
        IsOMFeedbackSet (graphicOM M.toMultiDigraph) (supp (signedCut M.toMultiDigraph U)) := by
    rw [vecChiLe_iff_exists_coloring_fas]
    constructor
    · rintro ⟨φ, hφ⟩
      let U : Finset M.Vertex := Finset.univ.filter fun v => φ v = 0
      refine ⟨U, ?_⟩
      have hsupp : supp (signedCut M.toMultiDigraph U) = coboundarySupp M.toMultiDigraph φ := by
        ext e
        rw [mem_supp, mem_coboundarySupp]
        simp only [signedCut, OrientedCombMap.toMultiDigraph, U, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hfin2 : ∀ a b : Fin 2, (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) ↔ a ≠ b := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        by_cases hne : φ (M.vertOf e.1) ≠ φ (M.vertOf (M.α e.1))
        · rcases (hfin2 _ _).mpr hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2, h2.symm]
          · simp [h1, h2]
        · have heq : φ (M.vertOf e.1) = φ (M.vertOf (M.α e.1)) := not_not.mp hne
          simp [heq]
      rwa [hsupp]
    · rintro ⟨U, hU⟩
      let φ : M.Vertex → Fin 2 := fun v => if v ∈ U then 0 else 1
      refine ⟨φ, ?_⟩
      have hsupp : coboundarySupp M.toMultiDigraph φ = supp (signedCut M.toMultiDigraph U) := by
        ext e
        rw [mem_coboundarySupp, mem_supp]
        simp only [signedCut, OrientedCombMap.toMultiDigraph, φ]
        by_cases hs : M.vertOf e.1 ∈ U <;> by_cases ht : M.vertOf (M.α e.1) ∈ U <;> simp [hs, ht]
      rwa [hsupp]
  have hpart1 : vecChiLe M.toMultiDigraph 2 ↔
      ∃ J : Finset M.FwdDarts,
        M.IsDualEulerian J ∧ IsOMDijoin (graphicOM M.dualOrientedMap.toMultiDigraph) J := by
    rw [h2_iff]
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨supp (signedCut M.toMultiDigraph U),
        (planar_dualEulerian_iff_primalCut M hconn hplanar _).mpr ⟨U, rfl⟩, ?_⟩
      rw [hom_dual]
      exact (om_minimal_feedback_reorient_acyclic (graphicOM M.toMultiDigraph) _).2.1.mp hU
    · rintro ⟨J, hJeul, hJdij⟩
      obtain ⟨U, rfl⟩ := (planar_dualEulerian_iff_primalCut M hconn hplanar J).mp hJeul
      rw [hom_dual] at hJdij
      exact ⟨U, (om_minimal_feedback_reorient_acyclic (graphicOM M.toMultiDigraph) _).2.1.mpr hJdij⟩
  have hconn_dual : M.dualOrientedMap.numComps = 1 := by
    rw [dualOrientedMap_numComps_eq]; exact hconn
  have hdij_iff : ∀ J : Finset M.FwdDarts,
      IsOMDijoin (graphicOM M.dualOrientedMap.toMultiDigraph) J ↔ M.IsDualDijoin J := by
    intro J
    rw [isOMDijoin_graphicOM_iff_dicutShore]
    constructor
    · intro hJ U ⟨hUne, ⟨f₀, hf₀⟩, hUin⟩
      have hout_ne : (outArcs M.dualOrientedMap.toMultiDigraph U).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hker : (fun f : M.Face => if f ∈ U then (0 : ℚ) else 1) ∈
            LinearMap.ker (coboundaryMap ℚ M.dualOrientedMap.toMultiDigraph) := by
          funext e
          change (if M.faceOf (M.α e.1) ∈ U then (0 : ℚ) else 1) -
            (if M.faceOf e.1 ∈ U then (0 : ℚ) else 1) = 0
          by_cases hs : M.faceOf e.1 ∈ U <;> by_cases ht : M.faceOf (M.α e.1) ∈ U
          · simp [hs, ht]
          · exfalso
            have : e ∈ outArcs M.dualOrientedMap.toMultiDigraph U :=
              (mem_outArcs M.dualOrientedMap.toMultiDigraph U e).mpr ⟨hs, ht⟩
            rw [hempty] at this; exact Finset.notMem_empty e this
          · exfalso
            have : e ∈ M.dualInDarts U := by
              rw [OrientedCombMap.dualInDarts, Finset.mem_filter]
              exact ⟨Finset.mem_univ e, hs, ht⟩
            rw [hUin] at this; exact Finset.notMem_empty e this
          · simp [hs, ht]
        obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hconn_dual
        obtain ⟨f₁, hf₁⟩ := hUne
        obtain ⟨d₁, rfl⟩ := Quotient.exists_rep f₁
        obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f₀
        have hq : (Quotient.mk M.dualOrientedMap.compSetoid d₁ : M.dualOrientedMap.Comp) =
            Quotient.mk M.dualOrientedMap.compSetoid d₀ := hsub.elim _ _
        have hrel : M.dualOrientedMap.compRel d₁ d₀ := Quotient.exact hq
        let φ : M.Face → ℚ := fun f => if f ∈ U then 0 else 1
        have hα_eq : ∀ d : D, φ (M.faceOf (M.α d)) = φ (M.faceOf d) := by
          intro d
          by_cases hd : M.dir d = true
          · exact sub_eq_zero.mp (congrFun hker ⟨d, hd⟩)
          · have hαd : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
            have h0 : φ (M.faceOf (M.α (M.α d))) = φ (M.faceOf (M.α d)) :=
              sub_eq_zero.mp (congrFun hker ⟨M.α d, hαd⟩)
            rw [M.α_invol] at h0; exact h0.symm
        have hwalk : ∀ a b : D, M.dualOrientedMap.compRel a b →
            φ (M.faceOf a) = φ (M.faceOf b) := by
          intro a b hr
          induction hr with
          | rel x y hxy =>
            rcases hxy with rfl | rfl
            · have : M.faceOf (M.φ x) = M.faceOf x := Quotient.sound ⟨-1, by simp⟩
              exact this.symm ▸ rfl
            · exact (hα_eq x).symm
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        have hval := hwalk d₁ d₀ hrel
        change (if Quotient.mk (orbitSetoid M.φ) d₁ ∈ U then (0 : ℚ) else 1) =
          (if Quotient.mk (orbitSetoid M.φ) d₀ ∈ U then (0 : ℚ) else 1) at hval
        simp [hf₁, hf₀] at hval
      exact hJ U ⟨hout_ne, hUin⟩
    · intro hJ U ⟨hout, hin⟩
      obtain ⟨e, he⟩ := hout
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
      exact hJ U ⟨⟨M.faceOf e.1, hs⟩, ⟨M.faceOf (M.α e.1), ht⟩, hin⟩
  exact ⟨hpart1, hpart1.trans (exists_congr fun J => and_congr_right fun _ => hdij_iff J)⟩

/--
info: 'DATG.Core.OrientedMatroidsAndMinty.nl_planar_eulerian_dijoin_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_planar_eulerian_dijoin_duality

end PlanarCombMapAndNL

end DATG.Core.OrientedMatroidsAndMinty
