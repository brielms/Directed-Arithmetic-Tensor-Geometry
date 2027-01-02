/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Real-Weighted BCCT Residual Inequality, Theorem A, and Theorem B

Self-contained pure-Mathlib formalization of:
1. Reflexive oriented relations, set image `setOut`, weighted 1-step boundary `b₁`, and
   submodularity (`b₁_submodular`).
2. Oriented extensions `IsExt`, Left-Galois residual `residual`, rootedness (`residual_rooted`),
   and oriented extension property of `RA` (`residualExpand_isExt`).
3. Pair energy `Φ`, saturation `IsSaturated`, and the real-weighted tournament base case
   (`residual_energy_le_of_tournament`).
4. Real-weighted Hall transport (`exists_real_hall_transport`) via finite floor/ceil lifting,
   Mathlib's finite Hall marriage theorem, and sequential compactness on `V × V → ℝ`.
5. Full real-weighted BCCT residual inequality `Φ A w (residual A H) ≤ Φ A w H`
   (`residual_energy_le_of_saturated`).
6. Real-weighted Seymour Second Neighborhood Theorem (`exists_real_weighted_snc`,
   `exists_real_weighted_snc_nonneg`) and **Theorem B**
   (`theoremB_nonSymplectic_twoSlot_tightRooted`, `theoremB_exists_tightRooted_all_vertices`):
   non-symplectic 2-slot tight-rooted-set closure at every vertex.
7. **Theorem A** (`theoremA_kernel_subset_span`, `theoremA_rowConstDet_and_trace_zero`,
   `nonSymplectic_twoSlot_closure`): the 4-line non-symplectic linear-algebra tight-rooted-set
   criterion over any field `K` and any `m ≥ 2`, giving `K_i ⊆ span(chosen rows at X \ {i})`,
   `tr(Δ P⁻¹) = 0`, square-zero `(Δ P⁻¹)² = 0`, and `RowConstDet` (`det(P + t Δ) = det P`).
-/

open scoped BigOperators Matrix Topology
open Filter

namespace WeightedBCCT

/-! ## Section 1: Reflexive Oriented Relations, Set Image, Boundary `b₁`, and Submodularity -/

/-- A reflexive binary relation on a vertex type `V`. -/
@[ext]
structure ReflRel (V : Type*) where
  /-- Underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity of the relation. -/
  refl : ∀ v : V, rel v v

/-- A reflexive oriented relation on a vertex type `V`: reflexive and antisymmetric. -/
@[ext]
structure OrientedRel (V : Type*) extends ReflRel V where
  /-- Antisymmetry (no opposite arcs between distinct vertices). -/
  oriented : ∀ u v : V, u ≠ v → rel u v → ¬ rel v u

section BasicCombinatorics

variable {V : Type*} [Fintype V]

/-- Out-image of a vertex subset `X` under an arbitrary binary relation `R`. -/
noncomputable def relOut (R : V → V → Prop) (X : Finset V) : Finset V :=
  open Classical in Finset.univ.filter fun y => ∃ x ∈ X, R x y

/-- Out-image `XA` of a vertex subset `X` under an oriented reflexive relation `A`. -/
noncomputable def setOut (A : OrientedRel V) (X : Finset V) : Finset V :=
  relOut A.rel X

/-- Row (closed out-neighborhood) `vH = {y : H.rel v y}` of vertex `v` in `H`. -/
noncomputable def row (H : OrientedRel V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun y => H.rel v y

/-- Total vertex weight `w(X) = ∑ y ∈ X, w y`. -/
def weightSum (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ X, w y

/-- Weighted 1-step boundary `b₁ A w X = ∑ y ∈ setOut A X \ X, w y`. -/
noncomputable def b₁ [DecidableEq V] (A : OrientedRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ setOut A X \ X, w y

private lemma mem_relOut {R : V → V → Prop} {X : Finset V} {y : V} :
    y ∈ relOut R X ↔ ∃ x ∈ X, R x y := by
  classical
  simp [relOut]

private lemma mem_setOut {A : OrientedRel V} {X : Finset V} {y : V} :
    y ∈ setOut A X ↔ ∃ x ∈ X, A.rel x y :=
  mem_relOut

private lemma mem_row {H : OrientedRel V} {v y : V} :
    y ∈ row H v ↔ H.rel v y := by
  classical
  simp [row]

private lemma self_mem_row (H : OrientedRel V) (v : V) : v ∈ row H v :=
  mem_row.mpr (H.refl v)

private lemma subset_relOut {R : ReflRel V} (X : Finset V) : X ⊆ relOut R.rel X :=
  fun x hx => mem_relOut.mpr ⟨x, hx, R.refl x⟩

private lemma subset_setOut (A : OrientedRel V) (X : Finset V) : X ⊆ setOut A X :=
  subset_relOut (R := A.toReflRel) X

private lemma relOut_mono {R : V → V → Prop} {X Y : Finset V} (hXY : X ⊆ Y) :
    relOut R X ⊆ relOut R Y := fun _ hy => by
  rcases mem_relOut.mp hy with ⟨x, hx, hxy⟩
  exact mem_relOut.mpr ⟨x, hXY hx, hxy⟩

private lemma setOut_mono (A : OrientedRel V) {X Y : Finset V} (hXY : X ⊆ Y) :
    setOut A X ⊆ setOut A Y :=
  relOut_mono hXY

private lemma setOut_union [DecidableEq V] (A : OrientedRel V) (X Y : Finset V) :
    setOut A (X ∪ Y) = setOut A X ∪ setOut A Y := by
  ext y
  simp only [mem_setOut, Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hxy⟩
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨x, hx, hxy⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · exact ⟨x, Or.inl hx, hxy⟩
    · exact ⟨x, Or.inr hx, hxy⟩

private lemma setOut_inter_subset [DecidableEq V] (A : OrientedRel V) (X Y : Finset V) :
    setOut A (X ∩ Y) ⊆ setOut A X ∩ setOut A Y :=
  Finset.subset_inter (setOut_mono A Finset.inter_subset_left)
    (setOut_mono A Finset.inter_subset_right)

private lemma setOut_singleton_eq_row (A : OrientedRel V) (v : V) :
    setOut A {v} = row A v := by
  ext y
  simp [mem_setOut, mem_row]

private lemma b₁_eq_weightSum_sub [DecidableEq V] (A : OrientedRel V) (w : V → ℝ) (X : Finset V) :
    b₁ A w X = weightSum w (setOut A X) - weightSum w X := by
  have hpart : weightSum w X + b₁ A w X = weightSum w (setOut A X) := by
    simp only [weightSum, b₁]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (subset_setOut A X)]
  linarith

private lemma b₁_sub_b₁_setOut [DecidableEq V] (A : OrientedRel V) (w : V → ℝ) (X : Finset V) :
    b₁ A w X - b₁ A w (setOut A X) =
      2 * weightSum w (setOut A X) - weightSum w (setOut A (setOut A X)) - weightSum w X := by
  rw [b₁_eq_weightSum_sub, b₁_eq_weightSum_sub]
  ring

private lemma b₁_nonneg [DecidableEq V] (A : OrientedRel V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (X : Finset V) : 0 ≤ b₁ A w X :=
  Finset.sum_nonneg fun y _ => hw y

/-- **Submodularity of the Weighted 1-Step Boundary `b₁`:**
For any reflexive oriented relation `A` and nonnegative real vertex weights `w : V → ℝ`,
`b₁ A w (X ∩ Y) + b₁ A w (X ∪ Y) ≤ b₁ A w X + b₁ A w Y`. -/
theorem b₁_submodular [DecidableEq V] (A : OrientedRel V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (X Y : Finset V) :
    b₁ A w (X ∩ Y) + b₁ A w (X ∪ Y) ≤ b₁ A w X + b₁ A w Y := by
  rw [b₁_eq_weightSum_sub, b₁_eq_weightSum_sub, b₁_eq_weightSum_sub, b₁_eq_weightSum_sub]
  have hmodXY : weightSum w (X ∪ Y) + weightSum w (X ∩ Y) = weightSum w X + weightSum w Y :=
    Finset.sum_union_inter
  have hmodOut :
      weightSum w (setOut A X ∪ setOut A Y) + weightSum w (setOut A X ∩ setOut A Y) =
        weightSum w (setOut A X) + weightSum w (setOut A Y) :=
    Finset.sum_union_inter
  have hinter : weightSum w (setOut A (X ∩ Y)) ≤ weightSum w (setOut A X ∩ setOut A Y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (setOut_inter_subset A X Y) (fun _ _ _ => hw _)
  have hunion : weightSum w (setOut A (X ∪ Y)) = weightSum w (setOut A X ∪ setOut A Y) := by
    rw [setOut_union]
  linarith

/-- info: 'WeightedBCCT.b₁_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b₁_submodular

end BasicCombinatorics

/-! ## Section 2: Oriented Extensions, Left-Galois Residual `R`, Rootedness, and `RA` -/

section ResidualTheory

variable {V : Type*}

/-- `H` is an oriented reflexive extension of `A` (`A ⊆ H`). -/
def IsExt (A H : OrientedRel V) : Prop :=
  ∀ u v : V, A.rel u v → H.rel u v

private lemma isExt_refl (A : OrientedRel V) : IsExt A A :=
  fun _ _ h => h

private lemma isExt_trans {A H₁ H₂ : OrientedRel V} (h₁ : IsExt A H₁) (h₂ : IsExt H₁ H₂) :
    IsExt A H₂ :=
  fun u v huv => h₂ u v (h₁ u v huv)

/-- Left-Galois residual `R = A \ H`, defined with `v →_R y ↔ y = v ∨ ∀ u, u →_A v → u →_H y`.
Whenever `IsExt A H`, the disjunct `y = v` is redundant so `row (residual A H) v = ⋂_{u→_A v} uH`.
Without needing an `IsExt` proof argument, `residual A H` is unconditionally reflexive and
oriented. -/
def residual (A H : OrientedRel V) : OrientedRel V where
  rel v y := y = v ∨ ∀ u : V, A.rel u v → H.rel u y
  refl _ := Or.inl rfl
  oriented u v huv h1 h2 := by
    have h1' : H.rel u v := by
      rcases h1 with rfl | h1
      · exact (huv rfl).elim
      · exact h1 u (A.refl u)
    have h2' : H.rel v u := by
      rcases h2 with rfl | h2
      · exact (huv rfl).elim
      · exact h2 v (A.refl v)
    exact H.oriented u v huv h1' h2'

/-- Under `IsExt A H`, `(residual A H).rel v y` coincides with `∀ u, A.rel u v → H.rel u y`. -/
theorem residual_rel_iff {A H : OrientedRel V} (hExt : IsExt A H) (v y : V) :
    (residual A H).rel v y ↔ ∀ u : V, A.rel u v → H.rel u y := by
  constructor
  · rintro (rfl | h) u huv
    · exact hExt u y huv
    · exact h u huv
  · exact Or.inr

/-- info: 'WeightedBCCT.residual_rel_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms residual_rel_iff

/-- Relation inclusion `A R ⊆ H`: if `u →_A v` and `v →_R y`, then `u →_H y`. -/
theorem relComp_A_residual_subset {A H : OrientedRel V} (hExt : IsExt A H) {u v y : V}
    (huv : A.rel u v) (hvy : (residual A H).rel v y) : H.rel u y :=
  (residual_rel_iff hExt v y).mp hvy u huv

/-- info: 'WeightedBCCT.relComp_A_residual_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms relComp_A_residual_subset

private lemma residual_subset_rel {A H : OrientedRel V} {v y : V}
    (hvy : (residual A H).rel v y) : H.rel v y := by
  rcases hvy with rfl | h
  · exact H.refl _
  · exact h v (A.refl v)

private lemma residual_mono_rel {A H₁ H₂ : OrientedRel V} (hExt : IsExt H₁ H₂) {v y : V}
    (hvy : (residual A H₁).rel v y) : (residual A H₂).rel v y := by
  rcases hvy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr fun u huv => hExt u y (h u huv)

/-- Expanded residual `R A`: `u →_{RA} w ↔ ∃ v, u →_R v ∧ v →_A w`.
Whenever `IsExt A H`, `RA` is an oriented reflexive extension of `A`. -/
def residualExpand (A H : OrientedRel V) (hExt : IsExt A H) : OrientedRel V where
  rel u w := ∃ v : V, (residual A H).rel u v ∧ A.rel v w
  refl u := ⟨u, (residual A H).refl u, A.refl u⟩
  oriented u v huv h1 h2 := by
    rcases h1 with ⟨x, hux, hxv⟩
    rcases h2 with ⟨y, hvy, hyu⟩
    have hyx : H.rel y x := relComp_A_residual_subset hExt hyu hux
    have hxy : H.rel x y := relComp_A_residual_subset hExt hxv hvy
    have heqxy : x = y := by
      by_contra hne
      exact H.oriented x y hne hxy hyx
    subst heqxy
    have huxH : H.rel u x := residual_subset_rel hux
    have hxuH : H.rel x u := hExt x u hyu
    have hequx : u = x := by
      by_contra hne
      exact H.oriented u x hne huxH hxuH
    have hvxH : H.rel v x := residual_subset_rel hvy
    have hxvH : H.rel x v := hExt x v hxv
    have heqvx : v = x := by
      by_contra hne
      exact H.oriented v x hne hvxH hxvH
    exact huv (hequx.trans heqvx.symm)

/-- **`RA` is an oriented reflexive extension of `A`.** -/
theorem residualExpand_isExt {A H : OrientedRel V} (hExt : IsExt A H) :
    IsExt A (residualExpand A H hExt) :=
  fun u _ huv => ⟨u, (residual A H).refl u, huv⟩

/-- info: 'WeightedBCCT.residualExpand_isExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residualExpand_isExt

section FiniteResidual

variable [Fintype V]

private lemma row_residual_subset_row (A H : OrientedRel V) (v : V) :
    row (residual A H) v ⊆ row H v :=
  fun _ hy => mem_row.mpr (residual_subset_rel (mem_row.mp hy))

private lemma row_residual_mono {A H₁ H₂ : OrientedRel V} (hExt : IsExt H₁ H₂) (v : V) :
    row (residual A H₁) v ⊆ row (residual A H₂) v :=
  fun _ hy => mem_row.mpr (residual_mono_rel hExt (mem_row.mp hy))

private lemma row_mono {H₁ H₂ : OrientedRel V} (hExt : IsExt H₁ H₂) (v : V) :
    row H₁ v ⊆ row H₂ v :=
  fun _ hy => mem_row.mpr (hExt v _ (mem_row.mp hy))

/-- Row identity for `RA`: the row of `residualExpand A H hExt` at `v` is `setOut A (row R v)`. -/
theorem row_residualExpand {A H : OrientedRel V} (hExt : IsExt A H) (v : V) :
    row (residualExpand A H hExt) v = setOut A (row (residual A H) v) := by
  ext y
  simp only [mem_row, mem_setOut, residualExpand]

/-- info: 'WeightedBCCT.row_residualExpand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms row_residualExpand

/-- **Rootedness of the Left-Galois Residual `R`:**
For every oriented extension `H ⊇ A` and every vertex `v`, `v ∈ R_v` and `v ∉ (R_v \ {v}) A`. -/
theorem residual_rooted [DecidableEq V] {A H : OrientedRel V} (hExt : IsExt A H) (v : V) :
    v ∈ row (residual A H) v ∧ v ∉ setOut A ((row (residual A H) v).erase v) := by
  refine ⟨self_mem_row (residual A H) v, ?_⟩
  intro hv
  rcases mem_setOut.mp hv with ⟨x, hx, hxv⟩
  rcases Finset.mem_erase.mp hx with ⟨hxv_ne, hxR⟩
  have hvxH : H.rel v x := residual_subset_rel (mem_row.mp hxR)
  have hxvH : H.rel x v := hExt x v hxv
  exact H.oriented x v hxv_ne hxvH hvxH

/-- info: 'WeightedBCCT.residual_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_rooted

/-- Finite encoding of `OrientedRel V` via its relation graph in `Finset (V × V)`. -/
private noncomputable def orientedRelToFinset (H : OrientedRel V) : Finset (V × V) :=
  open Classical in Finset.univ.filter fun p : V × V => H.rel p.1 p.2

private lemma orientedRelToFinset_injective :
    Function.Injective (orientedRelToFinset (V := V)) := by
  intro H₁ H₂ hEq
  classical
  ext u v
  have h := Finset.ext_iff.mp hEq (u, v)
  simpa [orientedRelToFinset] using h

private noncomputable instance instFintypeOrientedRel : Fintype (OrientedRel V) :=
  have : Finite (OrientedRel V) :=
    Finite.of_injective orientedRelToFinset orientedRelToFinset_injective
  Fintype.ofFinite (OrientedRel V)

/-- Replace row `u` of `H` by a vertex subset `T` containing `u` with no opposite arcs `y →_H u`
for `y ∈ T \ {u}`. Works uniformly for both row enlargement and row shrinkage. -/
def setRow [DecidableEq V] (H : OrientedRel V) (u : V) (T : Finset V) (hu : u ∈ T)
    (hor : ∀ y ∈ T, y ≠ u → ¬ H.rel y u) : OrientedRel V where
  rel a b := if a = u then b ∈ T else H.rel a b
  refl a := by
    by_cases ha : a = u
    · subst ha; simpa using hu
    · simp [ha, H.refl a]
  oriented a b hab h1 h2 := by
    by_cases ha : a = u
    · subst ha
      have hb : b ≠ a := hab.symm
      simp only [↓reduceIte] at h1
      simp only [hb, ↓reduceIte] at h2
      exact hor b h1 hb h2
    · by_cases hb : b = u
      · subst hb
        simp only [ha, ↓reduceIte] at h1
        simp only [↓reduceIte] at h2
        exact hor a h2 ha h1
      · simp only [ha, ↓reduceIte] at h1
        simp only [hb, ↓reduceIte] at h2
        exact H.oriented a b hab h1 h2

private lemma row_setRow_self [DecidableEq V] (H : OrientedRel V) (u : V) (T : Finset V)
    (hu : u ∈ T) (hor : ∀ y ∈ T, y ≠ u → ¬ H.rel y u) :
    row (setRow H u T hu hor) u = T := by
  ext y
  simp [mem_row, setRow]

private lemma row_setRow_ne [DecidableEq V] (H : OrientedRel V) {u v : V} (hvu : v ≠ u)
    (T : Finset V) (hu : u ∈ T) (hor : ∀ y ∈ T, y ≠ u → ¬ H.rel y u) :
    row (setRow H u T hu hor) v = row H v := by
  ext y
  simp [mem_row, setRow, hvu]

private lemma isExt_setRow_of_subset [DecidableEq V] (H : OrientedRel V) (u : V) (T : Finset V)
    (hsub : row H u ⊆ T) (hor : ∀ y ∈ T, y ≠ u → ¬ H.rel y u) :
    IsExt H (setRow H u T (hsub (self_mem_row H u)) hor) := by
  intro a b hab
  by_cases ha : a = u
  · subst ha
    simpa [setRow] using hsub (mem_row.mpr hab)
  · simp [setRow, ha, hab]

end FiniteResidual

end ResidualTheory

/-! ## Section 3: Pair Energy `Φ`, Saturation, and Weighted Tournament Base Case -/

section EnergyAndTournament

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pair energy `Φ A w H = ∑ v, w v * b₁ A w (row H v)`. -/
noncomputable def Φ (A : OrientedRel V) (w : V → ℝ) (H : OrientedRel V) : ℝ :=
  ∑ v : V, w v * b₁ A w (row H v)

/-- `H` is `b₁ A w`-saturated: `H` is an oriented extension of `A`, and no admissible row
enlargement `T ⊇ row H u` (preserving orientation) strictly lowers `b₁ A w`. -/
def IsSaturated (A : OrientedRel V) (w : V → ℝ) (H : OrientedRel V) : Prop :=
  IsExt A H ∧
    ∀ (u : V) (T : Finset V),
      row H u ⊆ T → (∀ y ∈ T, y ≠ u → ¬ H.rel y u) →
        b₁ A w (row H u) ≤ b₁ A w T

/-- `H` is a reflexive tournament: every pair of distinct vertices is comparable in `H`. -/
def IsTournament (H : OrientedRel V) : Prop :=
  ∀ u v : V, u ≠ v → H.rel u v ∨ H.rel v u

private noncomputable def boundaryPairs (A F : OrientedRel V) : Finset (V × V) :=
  Finset.univ.filter fun p : V × V => p.2 ∈ setOut A (row F p.1) \ row F p.1

private lemma energy_eq_sum_boundaryPairs (A : OrientedRel V) (w : V → ℝ) (F : OrientedRel V) :
    Φ A w F = ∑ p ∈ boundaryPairs A F, w p.1 * w p.2 := by
  rw [boundaryPairs, Finset.sum_filter, Fintype.sum_prod_type, Φ]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  rw [b₁, Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  ext y
  simp

/-- **Real-Weighted Tournament Base Case:**
For every reflexive oriented relation `A`, nonnegative real vertex weights `w : V → ℝ`, and
tournament extension `H ⊇ A`, `Φ A w (residual A H) ≤ Φ A w H` via an explicit injective
weight-preserving boundary charging map whose branch disjointness uses orientedness of `RA`. -/
theorem residual_energy_le_of_tournament {A H : OrientedRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hExt : IsExt A H) (hT : IsTournament H) :
    Φ A w (residual A H) ≤ Φ A w H := by
  classical
  let BR : Finset (V × V) := boundaryPairs A (residual A H)
  let BH : Finset (V × V) := boundaryPairs A H
  rw [energy_eq_sum_boundaryPairs A w (residual A H), energy_eq_sum_boundaryPairs A w H]
  change ∑ p ∈ BR, w p.1 * w p.2 ≤ ∑ p ∈ BH, w p.1 * w p.2
  let f : V × V → V × V := fun p => if H.rel p.2 p.1 then p else (p.2, p.1)
  have hf_mem : ∀ p ∈ BR, f p ∈ BH := by
    rintro ⟨v, y⟩ hp
    rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2 with ⟨hyOut, hyNotR⟩
    have hvy_ne : v ≠ y := fun hEq => hyNotR (hEq ▸ self_mem_row (residual A H) v)
    by_cases hyv : H.rel y v
    · simp only [f, hyv, ↓reduceIte, BH, boundaryPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff]
      refine ⟨setOut_mono A (row_residual_subset_row A H v) hyOut, ?_⟩
      intro hyH
      exact H.oriented v y hvy_ne (mem_row.mp hyH) hyv
    · simp only [f, hyv, ↓reduceIte, BH, boundaryPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff]
      have hvyH : H.rel v y := (hT v y hvy_ne).resolve_right hyv
      have hnotAll : ¬ ∀ u : V, A.rel u v → H.rel u y := fun hall =>
        hyNotR (mem_row.mpr ((residual_rel_iff hExt v y).mpr hall))
      push Not at hnotAll
      rcases hnotAll with ⟨u, huvA, hnotHuy⟩
      have huy_ne : u ≠ y := fun hEq => hnotHuy (hEq ▸ H.refl u)
      have hyuH : H.rel y u := (hT u y huy_ne).resolve_left hnotHuy
      refine ⟨mem_setOut.mpr ⟨u, mem_row.mpr hyuH, huvA⟩, ?_⟩
      intro hvHy
      exact hyv (mem_row.mp hvHy)
  let hRA := residualExpand A H hExt
  have hBR_RA : ∀ p ∈ BR, p.1 ≠ p.2 ∧ hRA.rel p.1 p.2 := by
    rintro ⟨v, y⟩ hp
    rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2 with ⟨hyOut, hyNotR⟩
    refine ⟨fun hEq => hyNotR (hEq ▸ self_mem_row (residual A H) v), ?_⟩
    rcases mem_setOut.mp hyOut with ⟨z, hzR, hzy⟩
    exact ⟨z, mem_row.mp hzR, hzy⟩
  have hf_inj : Set.InjOn f BR := by
    rintro ⟨v₁, y₁⟩ hp₁ ⟨v₂, y₂⟩ hp₂ hEq
    by_cases h1 : H.rel y₁ v₁ <;> by_cases h2 : H.rel y₂ v₂
    · simpa [f, h1, h2] using hEq
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact (hRA.oriented v₁ y₁ (hBR_RA _ hp₁).1 (hBR_RA _ hp₁).2 (hBR_RA _ hp₂).2).elim
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact (hRA.oriented y₁ v₁ (hBR_RA _ hp₂).1 (hBR_RA _ hp₂).2 (hBR_RA _ hp₁).2).elim
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
  have hf_wt : ∀ p ∈ BR, w p.1 * w p.2 = w (f p).1 * w (f p).2 := by
    rintro ⟨v, y⟩ _
    by_cases h : H.rel y v
    · simp [f, h]
    · simp [f, h, mul_comm]
  calc
    ∑ p ∈ BR, w p.1 * w p.2
      = ∑ p ∈ BR, w (f p).1 * w (f p).2 := Finset.sum_congr rfl hf_wt
    _ = ∑ q ∈ BR.image f, w q.1 * w q.2 :=
        (Finset.sum_image (f := fun q : V × V => w q.1 * w q.2) hf_inj).symm
    _ ≤ ∑ q ∈ BH, w q.1 * w q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => mul_nonneg (hw q.1) (hw q.2))
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact hf_mem p hp

/-- info: 'WeightedBCCT.residual_energy_le_of_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_energy_le_of_tournament

end EnergyAndTournament

/-! ## Section 4: Real-Weighted Hall Transport via Finite Lifting & Compactness -/

section RealHallTransport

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

private lemma card_multSet [DecidableEq V] (S : Finset V) (c : V → ℕ) :
    (multSet S c).card = ∑ v ∈ S, c v := by
  rw [multSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpu hpv
    rcases Finset.mem_image.mp hpu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hpv with ⟨j, _, hEq⟩
    exact huv (Prod.mk.inj hEq).1.symm

/-- Bipartite neighborhood `N_E(S) ⊆ X` of a subset `S` under relation `E`. -/
noncomputable def hallNbr (X : Finset V) (E : V → V → Prop) (S : Finset V) : Finset V :=
  open Classical in X.filter fun x => ∃ u ∈ S, E u x

private lemma mem_hallNbr {X : Finset V} {E : V → V → Prop} {S : Finset V} {x : V} :
    x ∈ hallNbr X E S ↔ x ∈ X ∧ ∃ u ∈ S, E u x := by
  classical
  simp [hallNbr]

/-- **Real-Weighted Hall Transport Theorem (Continuous Feasibility / Max-Flow):**
For finite sets `U, X ⊆ V`, relation `E : V → V → Prop`, and nonnegative real weights `w : V → ℝ`
satisfying the weighted Hall condition `∀ S ⊆ U, ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr X E S, w x`, there
exists a nonnegative real transport `f : V → V → ℝ` supported on `E` with exact row supplies
`∑ x ∈ X, f u x = w u` (`u ∈ U`) and bounded column loads `∑ u ∈ U, f u x ≤ w x` (`x ∈ X`). -/
theorem exists_real_hall_transport (U X : Finset V) (E : V → V → Prop)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hHall : ∀ S : Finset V, S ⊆ U → ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr X E S, w x) :
    ∃ f : V → V → ℝ,
      (∀ u x : V, 0 ≤ f u x) ∧
      (∀ u x : V, ¬ E u x → f u x = 0) ∧
      (∀ u ∈ U, ∑ x ∈ X, f u x = w u) ∧
      (∀ x ∈ X, ∑ u ∈ U, f u x ≤ w x) := by
  classical
  -- Step 1: For every scale `m = k + 1 ≥ 1`, floor/ceil rounding preserves integer Hall.
  have hApprox : ∀ k : ℕ, ∃ g : V × V → ℝ,
      (∀ p : V × V, 0 ≤ g p ∧ g p ≤ w p.1) ∧
      (∀ u x : V, ¬ E u x → g (u, x) = 0) ∧
      (∀ u ∈ U, ∑ x ∈ X, g (u, x) = (⌊((k + 1 : ℕ) : ℝ) * w u⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
      (∀ x ∈ X, ∑ u ∈ U, g (u, x) ≤ (⌈((k + 1 : ℕ) : ℝ) * w x⌉₊ : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    intro k
    let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let a : V → ℕ := fun u => ⌊(m : ℝ) * w u⌋₊
    let b : V → ℕ := fun x => ⌈(m : ℝ) * w x⌉₊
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
              ≤ ∑ u ∈ S, (m : ℝ) * w u :=
                Finset.sum_le_sum fun u _ => Nat.floor_le (mul_nonneg hm_pos.le (hw u))
            _ = (m : ℝ) * ∑ u ∈ S, w u := (Finset.mul_sum S w (m : ℝ)).symm
            _ ≤ (m : ℝ) * ∑ x ∈ NS, w x :=
                mul_le_mul_of_nonneg_left (hHall S hSU) hm_pos.le
            _ = ∑ x ∈ NS, (m : ℝ) * w x := Finset.mul_sum NS w (m : ℝ)
            _ ≤ ∑ x ∈ NS, (b x : ℝ) := Finset.sum_le_sum fun x _ => Nat.le_ceil _
        exact Nat.cast_le.mp hReal
      exact hT_le.trans hSum_le
    obtain ⟨matchFn, hmatch_inj, hmatch_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHallNat
    let cnt : V → V → ℕ := fun u x =>
      ((Finset.univ : Finset {p : V × ℕ // p ∈ L}).filter
        fun p => p.1.1 = u ∧ (matchFn p).1 = x).card
    let g : V × V → ℝ := fun p => (cnt p.1 p.2 : ℝ) / (m : ℝ)
    have hcnt_zero_of_not_E : ∀ u x : V, ¬ E u x → cnt u x = 0 := by
      intro u x hnotE
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro p _ hcond
      rcases hcond with ⟨hu, hx⟩
      have hmem := (mem_multSet.mp (hmatch_mem p)).1
      have hEp : E p.1.1 (matchFn p).1 := (Finset.mem_filter.mp hmem).2
      rw [hu, hx] at hEp
      exact hnotE hEp
    have hcnt_row_sum : ∀ u ∈ U, ∑ x ∈ X, cnt u x = a u := by
      intro u huU
      let Lu : Finset {p : V × ℕ // p ∈ L} := Finset.univ.filter fun p => p.1.1 = u
      have hpart :
          ∑ x ∈ X, (Lu.filter fun p => (matchFn p).1 = x).card = Lu.card := by
        symm
        refine Finset.card_eq_sum_card_fiberwise fun p _ => ?_
        exact (Finset.mem_filter.mp (mem_multSet.mp (hmatch_mem p)).1).1
      have hcongr : ∀ x ∈ X, cnt u x = (Lu.filter fun p => (matchFn p).1 = x).card := by
        intro x _
        apply congrArg Finset.card
        ext p
        simp [Lu]
      rw [Finset.sum_congr rfl hcongr, hpart]
      have hcard_Lu : Lu.card = (Finset.range (a u)).card := by
        refine Finset.card_bij (fun p _ => p.1.2) ?_ ?_ ?_
        · intro p hp
          have hpu : p.1.1 = u := (Finset.mem_filter.mp hp).2
          have hlt := (mem_multSet.mp p.2).2
          rw [hpu] at hlt
          exact Finset.mem_range.mpr hlt
        · intro p₁ hp₁ p₂ hp₂ h2
          apply Subtype.ext
          apply Prod.ext
          · exact (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
          · exact h2
        · intro i hi
          have hmem : (u, i) ∈ L := mem_multSet.mpr ⟨huU, Finset.mem_range.mp hi⟩
          exact ⟨⟨(u, i), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hcard_Lu, Finset.card_range]
    have hcnt_col_sum : ∀ x ∈ X, ∑ u ∈ U, cnt u x ≤ b x := by
      intro x _
      let Rx : Finset {p : V × ℕ // p ∈ L} := Finset.univ.filter fun p => (matchFn p).1 = x
      have hpart :
          ∑ u ∈ U, (Rx.filter fun p => p.1.1 = u).card = Rx.card := by
        symm
        refine Finset.card_eq_sum_card_fiberwise fun p _ => (mem_multSet.mp p.2).1
      have hcongr : ∀ u ∈ U, cnt u x = (Rx.filter fun p => p.1.1 = u).card := by
        intro u _
        apply congrArg Finset.card
        ext p
        simp [Rx, and_comm]
      rw [Finset.sum_congr rfl hcongr, hpart]
      have hcard_le : Rx.card ≤ (Finset.range (b x)).card := by
        refine Finset.card_le_card_of_injOn (fun p => (matchFn p).2) ?_ ?_
        · intro p hp
          have hpx : (matchFn p).1 = x := (Finset.mem_filter.mp hp).2
          have hlt := (mem_multSet.mp (hmatch_mem p)).2
          rw [hpx] at hlt
          exact Finset.mem_range.mpr hlt
        · intro p₁ hp₁ p₂ hp₂ h2
          apply hmatch_inj
          apply Prod.ext
          · exact (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
          · exact h2
      simpa only [Finset.card_range] using hcard_le
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, x⟩
      refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, ?_⟩
      by_cases huU : u ∈ U
      · by_cases hxX : x ∈ X
        · have hle_a : cnt u x ≤ a u := by
            rw [← hcnt_row_sum u huU]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxX
          have hle_mw : (cnt u x : ℝ) ≤ (m : ℝ) * w u :=
            (Nat.cast_le.mpr hle_a).trans (Nat.floor_le (mul_nonneg hm_pos.le (hw u)))
          exact (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm] using hle_mw)
        · have h0 : cnt u x = 0 := by
            apply Finset.card_eq_zero.mpr
            rw [Finset.filter_eq_empty_iff]
            intro p _ hcond
            have hx_in := (Finset.mem_filter.mp (mem_multSet.mp (hmatch_mem p)).1).1
            rw [hcond.2] at hx_in
            exact hxX hx_in
          simp [g, h0, hw u]
      · have h0 : cnt u x = 0 := by
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro p _ hcond
          have hu_in := (mem_multSet.mp p.2).1
          rw [hcond.1] at hu_in
          exact huU hu_in
        simp [g, h0, hw u]
    · intro u x hnotE
      simp [g, hcnt_zero_of_not_E u x hnotE]
    · intro u huU
      simp only [g, ← Finset.sum_div, ← Nat.cast_sum, hcnt_row_sum u huU, a, m]
    · intro x hxX
      simp only [g, ← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_col_sum x hxX)) hm_pos.le
  -- Step 2: Extract a convergent subsequence on the finite compact box over `U ×ˢ X`.
  choose gSeq hg_box hg_zero hg_row hg_col using hApprox
  let pairs : Finset (V × V) := U ×ˢ X
  let gSub : ℕ → {p : V × V // p ∈ pairs} → ℝ := fun k q => gSeq k q.1
  let box : Set ({p : V × V // p ∈ pairs} → ℝ) :=
    Set.pi Set.univ fun q : {p : V × V // p ∈ pairs} => Set.Icc (0 : ℝ) (w q.1.1)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hgSub_mem : ∀ k : ℕ, gSub k ∈ box := fun k q _ => hg_box k q.1
  obtain ⟨fSub, hfSub_mem, φ, hφ_mono, hf_tendsto⟩ := hbox_compact.tendsto_subseq hgSub_mem
  let f : V → V → ℝ := fun u x => if h : (u, x) ∈ pairs then fSub ⟨(u, x), h⟩ else 0
  have hf_pt : ∀ u ∈ U, ∀ x ∈ X, Tendsto (fun n => gSeq (φ n) (u, x)) atTop (𝓝 (f u x)) := by
    intro u hu x hx
    have hmem : (u, x) ∈ pairs := Finset.mem_product.mpr ⟨hu, hx⟩
    have hpt := (tendsto_pi_nhds.mp hf_tendsto) ⟨(u, x), hmem⟩
    simpa only [f, hmem, ↓reduceDIte, gSub, Function.comp_apply] using hpt
  have hφ_top : Tendsto (fun n : ℕ => ((φ n + 1 : ℕ) : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => φ n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ_of_le (hφ_mono.id_le n)) tendsto_id
    exact tendsto_natCast_atTop_atTop.comp hnat
  have hinv_zero : Tendsto (fun n : ℕ => (((φ n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hφ_top
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u x
    by_cases hmem : (u, x) ∈ pairs
    · simp only [f, hmem, ↓reduceDIte]
      exact (hfSub_mem ⟨(u, x), hmem⟩ (Set.mem_univ _)).1
    · simp [f, hmem]
  · intro u x hnotE
    by_cases hmem : (u, x) ∈ pairs
    · rcases Finset.mem_product.mp hmem with ⟨huU, hxX⟩
      have hconst : Tendsto (fun n => gSeq (φ n) (u, x)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [hg_zero _ u x hnotE] using tendsto_const_nhds
      exact tendsto_nhds_unique (hf_pt u huU x hxX) hconst
    · simp [f, hmem]
  · intro u huU
    have hsum_lim :
        Tendsto (fun n => ∑ x ∈ X, gSeq (φ n) (u, x)) atTop (𝓝 (∑ x ∈ X, f u x)) :=
      tendsto_finsetSum X fun x hx => hf_pt u huU x hx
    have hlo_lim :
        Tendsto (fun n => w u - (((φ n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (w u)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv_zero
    have hwu_lim :
        Tendsto (fun n => ∑ x ∈ X, gSeq (φ n) (u, x)) atTop (𝓝 (w u)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds ?_ ?_
      · intro n
        dsimp only
        rw [hg_row (φ n) u huU]
        have hm_pos : (0 : ℝ) < ((φ n + 1 : ℕ) : ℝ) := by positivity
        have hlt : ((φ n + 1 : ℕ) : ℝ) * w u - 1 ≤ (⌊((φ n + 1 : ℕ) : ℝ) * w u⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one (((φ n + 1 : ℕ) : ℝ) * w u)]
        calc
          w u - (((φ n + 1 : ℕ) : ℝ))⁻¹
            = (((φ n + 1 : ℕ) : ℝ) * w u - 1) / ((φ n + 1 : ℕ) : ℝ) := by
              field_simp [hm_pos.ne']
          _ ≤ (⌊((φ n + 1 : ℕ) : ℝ) * w u⌋₊ : ℝ) / ((φ n + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hlt hm_pos.le
      · intro n
        dsimp only
        rw [hg_row (φ n) u huU]
        have hm_pos : (0 : ℝ) < ((φ n + 1 : ℕ) : ℝ) := by positivity
        have hle : (⌊((φ n + 1 : ℕ) : ℝ) * w u⌋₊ : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) * w u :=
          Nat.floor_le (mul_nonneg hm_pos.le (hw u))
        exact (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm] using hle)
    exact tendsto_nhds_unique hsum_lim hwu_lim
  · intro x hxX
    have hsum_lim :
        Tendsto (fun n => ∑ u ∈ U, gSeq (φ n) (u, x)) atTop (𝓝 (∑ u ∈ U, f u x)) :=
      tendsto_finsetSum U fun u hu => hf_pt u hu x hxX
    have hhi_lim :
        Tendsto (fun n => w x + (((φ n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (w x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
    refine le_of_tendsto_of_tendsto hsum_lim hhi_lim (Eventually.of_forall fun n => ?_)
    have hm_pos : (0 : ℝ) < ((φ n + 1 : ℕ) : ℝ) := by positivity
    have hlt : (⌈((φ n + 1 : ℕ) : ℝ) * w x⌉₊ : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) * w x + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hm_pos.le (hw x))).le
    calc
      ∑ u ∈ U, gSeq (φ n) (u, x)
        ≤ (⌈((φ n + 1 : ℕ) : ℝ) * w x⌉₊ : ℝ) / ((φ n + 1 : ℕ) : ℝ) := hg_col (φ n) x hxX
      _ ≤ (((φ n + 1 : ℕ) : ℝ) * w x + 1) / ((φ n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlt hm_pos.le
      _ = w x + (((φ n + 1 : ℕ) : ℝ))⁻¹ := by field_simp [hm_pos.ne']

/-- info: 'WeightedBCCT.exists_real_hall_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_hall_transport

end RealHallTransport

/-! ## Section 5: Full Real-Weighted BCCT Residual Inequality -/

section RealWeightedBCCT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Submodular monotone descent along `row R x ⊆ T ⊆ row R' x` when `H` is saturated
and `H ⊆ H'`. -/
private lemma b₁_residual_le_of_between {A H H' : OrientedRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hSat : IsSaturated A w H) (hHH' : IsExt H H')
    (x : V) {T : Finset V} (hlo : row (residual A H) x ⊆ T)
    (hhi : T ⊆ row (residual A H') x) :
    b₁ A w (row (residual A H) x) ≤ b₁ A w T := by
  classical
  have hExtA' : IsExt A H' := isExt_trans hSat.1 hHH'
  let inA : Finset V := Finset.univ.filter fun u => A.rel u x
  -- Iteratively intersect `T` with `row H u` for `u ∈ F ⊆ inA`.
  have hstep : ∀ F : Finset V, F ⊆ inA →
      ∃ S : Finset V, S ⊆ T ∧ (∀ y ∈ T, (∀ u ∈ F, y ∈ row H u) → y ∈ S) ∧
        (∀ y ∈ S, ∀ u ∈ F, y ∈ row H u) ∧ b₁ A w S ≤ b₁ A w T := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨T, Finset.Subset.refl _, fun _ hy _ => hy,
        fun _ _ _ h => (Finset.notMem_empty _ h).elim, le_rfl⟩
    | @insert u F huF ih =>
      intro hFinA
      have hFsub : F ⊆ inA := Finset.Subset.trans (Finset.subset_insert u F) hFinA
      obtain ⟨S, hST, hSin, hSall, hSb⟩ := ih hFsub
      have huA : A.rel u x := (Finset.mem_filter.mp (hFinA (Finset.mem_insert_self u F))).2
      have hS_sub_R' : S ⊆ row (residual A H') x := Finset.Subset.trans hST hhi
      have hor_u : ∀ y ∈ row H u ∪ S, y ≠ u → ¬ H.rel y u := by
        intro y hy hyu hHyu
        rcases Finset.mem_union.mp hy with hyHu | hyS
        · exact H.oriented u y hyu.symm (mem_row.mp hyHu) hHyu
        · have hH'uy : H'.rel u y :=
            relComp_A_residual_subset hExtA' huA (mem_row.mp (hS_sub_R' hyS))
          exact H'.oriented u y hyu.symm hH'uy (hHH' y u hHyu)
      have hsat_u : b₁ A w (row H u) ≤ b₁ A w (row H u ∪ S) :=
        hSat.2 u (row H u ∪ S) Finset.subset_union_left hor_u
      have hsubm := b₁_submodular A hw (row H u) S
      have hle_S : b₁ A w (row H u ∩ S) ≤ b₁ A w S := by linarith
      refine ⟨row H u ∩ S, Finset.Subset.trans Finset.inter_subset_right hST, ?_, ?_,
        hle_S.trans hSb⟩
      · intro y hyT hall
        exact Finset.mem_inter.mpr ⟨hall u (Finset.mem_insert_self u F),
          hSin y hyT fun v hvF => hall v (Finset.mem_insert_of_mem hvF)⟩
      · intro y hy v hv
        rcases Finset.mem_inter.mp hy with ⟨hyHu, hyS⟩
        rcases Finset.mem_insert.mp hv with rfl | hvF
        · exact hyHu
        · exact hSall y hyS v hvF
  obtain ⟨S, hST, hSin, hSall, hSb⟩ := hstep inA (Finset.Subset.refl _)
  have hS_eq : S = row (residual A H) x := by
    ext y
    constructor
    · intro hyS
      refine mem_row.mpr ((residual_rel_iff hSat.1 x y).mpr fun u hux => ?_)
      exact mem_row.mp (hSall y hyS u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩))
    · intro hyR
      refine hSin y (hlo hyR) fun u hu => ?_
      have hux : A.rel u x := (Finset.mem_filter.mp hu).2
      exact mem_row.mpr (relComp_A_residual_subset hSat.1 hux (mem_row.mp hyR))
  rwa [← hS_eq]

/-- Number of ordered non-adjacent distinct vertex pairs in `H`. -/
private noncomputable def missingCount (H : OrientedRel V) : ℕ :=
  open Classical in
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ H.rel p.1 p.2 ∧ ¬ H.rel p.2 p.1).card

/-- **Full Real-Weighted BCCT Residual Inequality:**
For EVERY reflexive oriented relation `A`, EVERY nonnegative real vertex weight `w : V → ℝ`
(in particular every positive real weight `∀ v, 0 < w v`), and EVERY `b₁ A w`-saturated oriented
extension `H ⊇ A`,
`Φ A w (residual A H) ≤ Φ A w H`. -/
theorem residual_energy_le_of_saturated {A H : OrientedRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hSat : IsSaturated A w H) :
    Φ A w (residual A H) ≤ Φ A w H := by
  classical
  -- Strong induction on the number of missing unordered pairs in `H`.
  suffices hInd : ∀ m : ℕ, ∀ H : OrientedRel V,
      missingCount H = m → IsSaturated A w H → Φ A w (residual A H) ≤ Φ A w H from
    hInd (missingCount H) H rfl hSat
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm hH
    let missSet : OrientedRel V → Finset (V × V) := fun G =>
      open Classical in
      Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.rel p.1 p.2 ∧ ¬ G.rel p.2 p.1
    have hmiss_card : ∀ G : OrientedRel V, (missSet G).card = missingCount G := fun _ => rfl
    by_cases hm0 : m = 0
    · -- Base case: `H` is a tournament extension.
      have hT : IsTournament H := by
        intro u v huv
        by_contra hnone
        push Not at hnone
        have hpos : 0 < missingCount H := by
          rw [← hmiss_card]
          exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, huv, hnone.1, hnone.2⟩⟩
        omega
      exact residual_energy_le_of_tournament hw hH.1 hT
    · -- Inductive step: pick a missing pair `(z, u₀)`.
      have hnonempty : (missSet H).Nonempty :=
        Finset.card_pos.mp (by rw [hmiss_card, hm]; omega)
      obtain ⟨⟨z, u₀⟩, hzu₀⟩ := hnonempty
      have hzu₀' := (Finset.mem_filter.mp hzu₀).2
      let U : Finset V := Finset.univ.filter fun u => u ≠ z ∧ ¬ H.rel z u ∧ ¬ H.rel u z
      have hu₀U : u₀ ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu₀'.1.symm, hzu₀'.2.1, hzu₀'.2.2⟩
      -- Feasible extensions `H' ⊇ H` fixing `v ∉ U` and adding `u → z` for all `u ∈ U`.
      let feasible : Finset (OrientedRel V) :=
        Finset.univ.filter fun H' =>
          IsExt H H' ∧ (∀ v : V, v ∉ U → row H' v = row H v) ∧ (∀ u ∈ U, z ∈ row H' u)
      let Hbase : OrientedRel V :=
        { rel := fun a b => H.rel a b ∨ (a ∈ U ∧ b = z)
          refl := fun a => Or.inl (H.refl a)
          oriented := fun a b hab h1 h2 => by
            rcases h1 with h1 | ⟨haU, rfl⟩ <;> rcases h2 with h2 | ⟨hbU, hEq⟩
            · exact H.oriented a b hab h1 h2
            · subst hEq
              exact (Finset.mem_filter.mp hbU).2.2.1 h1
            · exact (Finset.mem_filter.mp haU).2.2.1 h2
            · exact hab hEq }
      have hbase_mem : Hbase ∈ feasible := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => Or.inl h, ?_, ?_⟩
        · intro v hvU
          ext y
          simp only [mem_row, Hbase]
          exact ⟨fun h => h.resolve_right fun h' => hvU h'.1, Or.inl⟩
        · intro u huU
          exact mem_row.mpr (Or.inr ⟨huU, rfl⟩)
      -- Minimize the unweighted boundary sum `ψ(H') = ∑ v, b₁ A w (row H' v)` over `feasible`.
      let psi : OrientedRel V → ℝ := fun H' => ∑ v : V, b₁ A w (row H' v)
      obtain ⟨H', hH'_mem, hH'_min⟩ := feasible.exists_min_image psi ⟨Hbase, hbase_mem⟩
      have hH'_props := (Finset.mem_filter.mp hH'_mem).2
      have hHH' : IsExt H H' := hH'_props.1
      have hH'_extA : IsExt A H' := isExt_trans hH.1 hHH'
      have hH'_fix : ∀ v : V, v ∉ U → row H' v = row H v := hH'_props.2.1
      have hH'_z : ∀ u ∈ U, z ∈ row H' u := hH'_props.2.2
      -- 1. `H'` is saturated everywhere.
      have hH'_sat : IsSaturated A w H' := by
        refine ⟨hH'_extA, fun u T hsubT horT => ?_⟩
        by_cases huU : u ∈ U
        · let H'' := setRow H' u T (hsubT (self_mem_row H' u)) horT
          have hH'_H'' : IsExt H' H'' := isExt_setRow_of_subset H' u T hsubT horT
          have hH''_mem : H'' ∈ feasible := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isExt_trans hHH' hH'_H'', ?_, ?_⟩
            · intro v hvU
              have hvu : v ≠ u := fun hEq => hvU (hEq ▸ huU)
              rw [row_setRow_ne H' hvu, hH'_fix v hvU]
            · intro v hvU
              exact row_mono hH'_H'' v (hH'_z v hvU)
          have hpsi_le : psi H' ≤ psi H'' := hH'_min H'' hH''_mem
          have hpsi_H'' :
              psi H'' = b₁ A w T + ∑ v ∈ Finset.univ.erase u, b₁ A w (row H' v) := by
            simp only [psi]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), row_setRow_self]
            congr 1
            exact Finset.sum_congr rfl fun v hv => by
              rw [row_setRow_ne H' (Finset.ne_of_mem_erase hv)]
          have hpsi_H' :
              psi H' = b₁ A w (row H' u) + ∑ v ∈ Finset.univ.erase u, b₁ A w (row H' v) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
          linarith
        · rw [hH'_fix u huU] at hsubT ⊢
          exact hH.2 u T hsubT fun y hy hyu hHyu => horT y hy hyu (hHH' y u hHyu)
      -- 2. Strictly fewer missing pairs in `H'`, so the induction hypothesis applies.
      have hmiss_lt : missingCount H' < m := by
        rw [← hm, ← hmiss_card, ← hmiss_card]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1,
            fun h => hp'.2.1 (hHH' _ _ h), fun h => hp'.2.2 (hHH' _ _ h)⟩
        · intro hEq
          have hmem : (z, u₀) ∈ missSet H' := by
            rw [hEq]; exact hzu₀
          exact (Finset.mem_filter.mp hmem).2.2.2 (mem_row.mp (hH'_z u₀ hu₀U))
      have hIH : Φ A w (residual A H') ≤ Φ A w H' :=
        ih (missingCount H') hmiss_lt H' rfl hH'_sat
      -- 3. Verify the real-weighted Hall condition from `U` to `Finset.univ`.
      let Hz : Finset V := row H z
      let E : V → V → Prop := fun u x => x ∈ setOut A {u} \ setOut A Hz
      have hHall : ∀ S : Finset V, S ⊆ U →
          ∑ u ∈ S, w u ≤ ∑ x ∈ hallNbr Finset.univ E S, w x := by
        intro S hSU
        have hNS : hallNbr Finset.univ E S = setOut A S \ setOut A Hz := by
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
          have huU := (Finset.mem_filter.mp (hSU huS)).2
          exact huU.2.1 (mem_row.mp huHz)
        have hor_z : ∀ y ∈ Hz ∪ S, y ≠ z → ¬ H.rel y z := by
          intro y hy hyz hHyz
          rcases Finset.mem_union.mp hy with hyHz | hyS
          · exact H.oriented z y hyz.symm (mem_row.mp hyHz) hHyz
          · exact (Finset.mem_filter.mp (hSU hyS)).2.2.2 hHyz
        have hsat_z : b₁ A w Hz ≤ b₁ A w (Hz ∪ S) :=
          hH.2 z (Hz ∪ S) Finset.subset_union_left hor_z
        rw [b₁_eq_weightSum_sub, b₁_eq_weightSum_sub] at hsat_z
        have hW_union : weightSum w (Hz ∪ S) = weightSum w Hz + weightSum w S :=
          Finset.sum_union hdisj.symm
        have hOut_part :
            setOut A (Hz ∪ S) = setOut A Hz ∪ (setOut A S \ setOut A Hz) := by
          rw [setOut_union, Finset.union_sdiff_self_eq_union]
        have hW_out :
            weightSum w (setOut A (Hz ∪ S)) =
              weightSum w (setOut A Hz) + weightSum w (setOut A S \ setOut A Hz) := by
          rw [hOut_part]
          exact Finset.sum_union disjoint_sdiff_self_right
        change weightSum w S ≤ weightSum w (setOut A S \ setOut A Hz)
        linarith
      obtain ⟨f, hf_nn, hf_supp, hf_row, hf_col⟩ :=
        exists_real_hall_transport U Finset.univ E hw hHall
      -- 4. Pointwise bound: for every `u ∈ U` and `x` with `E u x`, `gH u ≤ gR x`.
      let gH : V → ℝ := fun u => b₁ A w (row H' u) - b₁ A w (row H u)
      let gR : V → ℝ := fun x => b₁ A w (row (residual A H') x) - b₁ A w (row (residual A H) x)
      have hgR_nn : ∀ x : V, 0 ≤ gR x := fun x => by
        have hle := b₁_residual_le_of_between hw hH hHH' x
          (row_residual_mono hHH' x) (Finset.Subset.refl _)
        dsimp only [gR]
        linarith
      have hpair : ∀ u ∈ U, ∀ x : V, E u x → gH u ≤ gR x := by
        intro u huU x hEux
        rcases Finset.mem_sdiff.mp hEux with ⟨hx_Au, hx_not_AHz⟩
        have hAux : A.rel u x := by
          rw [setOut_singleton_eq_row] at hx_Au
          exact mem_row.mp hx_Au
        have hz_R'x : z ∈ row (residual A H') x := by
          refine mem_row.mpr ((residual_rel_iff hH'_extA x z).mpr fun y hyx => ?_)
          have hy_not_Hz : y ∉ Hz := fun hyHz =>
            hx_not_AHz (mem_setOut.mpr ⟨y, hyHz, hyx⟩)
          have hyz_ne : y ≠ z := fun hEq => hy_not_Hz (hEq ▸ self_mem_row H z)
          have hnot_zy : ¬ H.rel z y := fun hzy => hy_not_Hz (mem_row.mpr hzy)
          by_cases hyz : H.rel y z
          · exact hHH' y z hyz
          · exact mem_row.mp (hH'_z y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz_ne,
              hnot_zy, hyz⟩))
        have hR'x_sub_H'u : row (residual A H') x ⊆ row H' u := fun y hy =>
          mem_row.mpr (relComp_A_residual_subset hH'_extA hAux (mem_row.mp hy))
        let Su : Finset V := row H u ∪ row (residual A H') x
        have hSu_sub_H'u : Su ⊆ row H' u :=
          Finset.union_subset (row_mono hHH' u) hR'x_sub_H'u
        have hu_mem_Su : u ∈ Su := Finset.mem_union_left _ (self_mem_row H u)
        have hor_Su : ∀ y ∈ Su, y ≠ u → ¬ H'.rel y u := fun y hy hyu hH'yu =>
          H'.oriented u y hyu.symm (mem_row.mp (hSu_sub_H'u hy)) hH'yu
        let Hstar := setRow H' u Su hu_mem_Su hor_Su
        have hHstar_mem : Hstar ∈ feasible := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro a b hab
            by_cases ha : a = u
            · subst ha
              simp only [Hstar, setRow, ↓reduceIte]
              exact Finset.mem_union_left _ (mem_row.mpr hab)
            · change (if a = u then b ∈ Su else H'.rel a b)
              simp [ha, hHH' a b hab]
          · intro v hvU
            have hvu : v ≠ u := fun hEq => hvU (hEq ▸ huU)
            rw [row_setRow_ne H' hvu, hH'_fix v hvU]
          · intro v hvU
            by_cases hvu : v = u
            · subst hvu
              rw [row_setRow_self]
              exact Finset.mem_union_right _ hz_R'x
            · rw [row_setRow_ne H' hvu]
              exact hH'_z v hvU
        have hpsi_le : psi H' ≤ psi Hstar := hH'_min Hstar hHstar_mem
        have hpsi_star :
            psi Hstar = b₁ A w Su + ∑ v ∈ Finset.univ.erase u, b₁ A w (row H' v) := by
          simp only [psi]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), row_setRow_self]
          congr 1
          exact Finset.sum_congr rfl fun v hv => by
            rw [row_setRow_ne H' (Finset.ne_of_mem_erase hv)]
        have hpsi_H' :
            psi H' = b₁ A w (row H' u) + ∑ v ∈ Finset.univ.erase u, b₁ A w (row H' v) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
        have hH'_le_union : b₁ A w (row H' u) ≤ b₁ A w (row H u ∪ row (residual A H') x) := by
          dsimp only [Su] at hpsi_star
          linarith
        have hRx_sub_Hu : row (residual A H) x ⊆ row H u := fun y hy =>
          mem_row.mpr (relComp_A_residual_subset hH.1 hAux (mem_row.mp hy))
        have hR_le_inter : b₁ A w (row (residual A H) x) ≤
            b₁ A w (row (residual A H') x ∩ row H u) :=
          b₁_residual_le_of_between hw hH hHH' x
            (Finset.subset_inter (row_residual_mono hHH' x) hRx_sub_Hu)
            Finset.inter_subset_left
        have hsubm := b₁_submodular A hw (row (residual A H') x) (row H u)
        rw [Finset.union_comm] at hsubm
        dsimp only [gH, gR]
        linarith
      -- 5. Sum pointwise transport using `f` to get `Φ(H') - Φ(H) ≤ Φ(R') - Φ(R)`.
      have htransport : ∑ u ∈ U, w u * gH u ≤ ∑ x : V, w x * gR x := by
        calc
          ∑ u ∈ U, w u * gH u
            = ∑ u ∈ U, (∑ x : V, f u x) * gH u :=
                Finset.sum_congr rfl fun u hu => by rw [hf_row u hu]
          _ = ∑ u ∈ U, ∑ x : V, f u x * gH u :=
                Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
          _ ≤ ∑ u ∈ U, ∑ x : V, f u x * gR x := by
                refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun x _ => ?_
                by_cases hE : E u x
                · exact mul_le_mul_of_nonneg_left (hpair u hu x hE) (hf_nn u x)
                · rw [hf_supp u x hE, zero_mul, zero_mul]
          _ = ∑ x : V, ∑ u ∈ U, f u x * gR x := Finset.sum_comm
          _ = ∑ x : V, (∑ u ∈ U, f u x) * gR x :=
                Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ x : V, w x * gR x :=
                Finset.sum_le_sum fun x _ =>
                  mul_le_mul_of_nonneg_right (hf_col x (Finset.mem_univ x)) (hgR_nn x)
      have hdiff_H : Φ A w H' - Φ A w H = ∑ u ∈ U, w u * gH u := by
        simp only [Φ, gH, ← Finset.sum_sub_distrib]
        have hterm : ∀ v : V,
            w v * b₁ A w (row H' v) - w v * b₁ A w (row H v) =
              if v ∈ U then w v * (b₁ A w (row H' v) - b₁ A w (row H v)) else 0 := by
          intro v
          by_cases hv : v ∈ U
          · simp [hv, mul_sub]
          · simp [hv, hH'_fix v hv]
        rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_filter]
        congr 1
        ext v
        simp
      have hdiff_R : Φ A w (residual A H') - Φ A w (residual A H) = ∑ x : V, w x * gR x := by
        simp only [Φ, gR, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm
      linarith

/-- info: 'WeightedBCCT.residual_energy_le_of_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_energy_le_of_saturated

/-- Existence of a global `Φ A w`-minimizing oriented extension of `A`. -/
theorem exists_min_energy_ext (A : OrientedRel V) (w : V → ℝ) :
    ∃ H : OrientedRel V, IsExt A H ∧ ∀ H' : OrientedRel V, IsExt A H' → Φ A w H ≤ Φ A w H' := by
  classical
  let exts : Finset (OrientedRel V) := Finset.univ.filter (IsExt A)
  have hA_mem : A ∈ exts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isExt_refl A⟩
  obtain ⟨H, hH_mem, hH_min⟩ := exts.exists_min_image (Φ A w) ⟨A, hA_mem⟩
  exact ⟨H, (Finset.mem_filter.mp hH_mem).2,
    fun H' hH' => hH_min H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩)⟩

/-- info: 'WeightedBCCT.exists_min_energy_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_min_energy_ext

/-- Every global `Φ A w`-minimizing oriented extension is `b₁ A w`-saturated when `∀ v, 0 < w v`. -/
theorem isSaturated_of_min_energy {A H : OrientedRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v) (hExt : IsExt A H)
    (hMin : ∀ H' : OrientedRel V, IsExt A H' → Φ A w H ≤ Φ A w H') :
    IsSaturated A w H := by
  refine ⟨hExt, fun u T hsub hor => ?_⟩
  let H' := setRow H u T (hsub (self_mem_row H u)) hor
  have hH'_ext : IsExt A H' := isExt_trans hExt (isExt_setRow_of_subset H u T hsub hor)
  have hle : Φ A w H ≤ Φ A w H' := hMin H' hH'_ext
  have h1 : Φ A w H = w u * b₁ A w (row H u) +
      ∑ v ∈ Finset.univ.erase u, w v * b₁ A w (row H v) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have h2 : Φ A w H' = w u * b₁ A w T +
      ∑ v ∈ Finset.univ.erase u, w v * b₁ A w (row H v) := by
    simp only [Φ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), row_setRow_self]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by
      rw [row_setRow_ne H (Finset.ne_of_mem_erase hv)]
  have hmul : w u * b₁ A w (row H u) ≤ w u * b₁ A w T := by linarith
  exact le_of_mul_le_mul_left hmul (hw u)

/-- info: 'WeightedBCCT.isSaturated_of_min_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isSaturated_of_min_energy

end RealWeightedBCCT

/-! ## Section 6: Real-Weighted SNC (`q = 2`) & Theorem B (2-Slot Tight-Rooted-Set Closure) -/

section WeightedSNCAndTheoremB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict first out-neighborhood `N_v = {y ≠ v : A.rel v y}`. -/
noncomputable def strictOutN (A : OrientedRel V) (v : V) : Finset V :=
  (row A v).erase v

/-- Strict second out-neighborhood `S_v = setOut A (row A v) \ row A v`. -/
noncomputable def secondOutN (A : OrientedRel V) (v : V) : Finset V :=
  setOut A (row A v) \ row A v

private lemma mem_strictOutN {A : OrientedRel V} {v y : V} :
    y ∈ strictOutN A v ↔ y ≠ v ∧ A.rel v y := by
  simp [strictOutN, mem_row]

private lemma weightSum_strictOutN_eq_b₁ (A : OrientedRel V) (w : V → ℝ) (v : V) :
    weightSum w (strictOutN A v) = b₁ A w {v} := by
  simp only [weightSum, b₁, strictOutN, setOut_singleton_eq_row]
  congr 1
  ext y
  simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton, and_comm]

private lemma weightSum_secondOutN_eq_b₁ (A : OrientedRel V) (w : V → ℝ) (v : V) :
    weightSum w (secondOutN A v) = b₁ A w (row A v) := rfl

/-- **Theorem B (Non-Symplectic 2-Slot Tight-Rooted-Set Closure at Every Vertex):**
Let `A` be a finite reflexive oriented relation with positive real vertex weights `w : V → ℝ`
(`∀ v, 0 < w v`). Suppose `H` minimizes `Φ A w` among oriented extensions of `A`, and
`∀ X, b₁ A w (setOut A X) ≤ b₁ A w X` (equivalently `∀ X, 0 ≤ 2 w(XA) - w(XA²) - w(X)`).
Then `Φ A w H = Φ A w (R A) = Φ A w R`, and for EVERY vertex `i : V`, `R_i = row (residual A H) i`
is a tight rooted set at `i`:
1. `i ∈ R_i` and `i ∉ setOut A (R_i.erase i)` (rooted at `i`),
2. `b₁ A w (setOut A R_i) = b₁ A w R_i`, and
3. `2 w(R_i A) - w(R_i A²) - w(R_i) = 0`. -/
theorem theoremB_nonSymplectic_twoSlot_tightRooted {A H : OrientedRel V} {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v) (hExt : IsExt A H)
    (hMin : ∀ H' : OrientedRel V, IsExt A H' → Φ A w H ≤ Φ A w H')
    (hContract : ∀ X : Finset V, b₁ A w (setOut A X) ≤ b₁ A w X) :
    Φ A w H = Φ A w (residualExpand A H hExt) ∧
    Φ A w (residualExpand A H hExt) = Φ A w (residual A H) ∧
    ∀ i : V,
      i ∈ row (residual A H) i ∧
      i ∉ setOut A ((row (residual A H) i).erase i) ∧
      b₁ A w (setOut A (row (residual A H) i)) = b₁ A w (row (residual A H) i) ∧
      2 * weightSum w (setOut A (row (residual A H) i)) -
        weightSum w (setOut A (setOut A (row (residual A H) i))) -
        weightSum w (row (residual A H) i) = 0 := by
  have hSat : IsSaturated A w H := isSaturated_of_min_energy hw hExt hMin
  have hR_le_H : Φ A w (residual A H) ≤ Φ A w H :=
    residual_energy_le_of_saturated (fun v => (hw v).le) hSat
  have hH_le_RA : Φ A w H ≤ Φ A w (residualExpand A H hExt) :=
    hMin (residualExpand A H hExt) (residualExpand_isExt hExt)
  have hRA_le_R : Φ A w (residualExpand A H hExt) ≤ Φ A w (residual A H) := by
    simp only [Φ]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [row_residualExpand hExt v]
    exact mul_le_mul_of_nonneg_left (hContract (row (residual A H) v)) (hw v).le
  have hEq1 : Φ A w H = Φ A w (residualExpand A H hExt) := by linarith
  have hEq2 : Φ A w (residualExpand A H hExt) = Φ A w (residual A H) := by linarith
  have hsum_zero :
      ∑ v : V, w v * (b₁ A w (row (residual A H) v) - b₁ A w (setOut A (row (residual A H) v))) =
        0 := by
    have hdiff :
        ∑ v : V, w v * (b₁ A w (row (residual A H) v) - b₁ A w (setOut A (row (residual A H) v))) =
          Φ A w (residual A H) - Φ A w (residualExpand A H hExt) := by
      simp only [Φ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [row_residualExpand hExt v, mul_sub]
    linarith
  have hterm_nn : ∀ v ∈ (Finset.univ : Finset V),
      0 ≤ w v * (b₁ A w (row (residual A H) v) - b₁ A w (setOut A (row (residual A H) v))) :=
    fun v _ => mul_nonneg (hw v).le (sub_nonneg.mpr (hContract (row (residual A H) v)))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  refine ⟨hEq1, hEq2, fun i => ?_⟩
  have hi_mul := hterm_zero i (Finset.mem_univ i)
  have hi_sub : b₁ A w (row (residual A H) i) - b₁ A w (setOut A (row (residual A H) i)) = 0 :=
    (mul_eq_zero.mp hi_mul).resolve_left (hw i).ne'
  have hi_eq : b₁ A w (setOut A (row (residual A H) i)) = b₁ A w (row (residual A H) i) := by
    linarith
  have hroot := residual_rooted hExt i
  refine ⟨hroot.1, hroot.2, hi_eq, ?_⟩
  rw [← b₁_sub_b₁_setOut]
  linarith

/-- info: 'WeightedBCCT.theoremB_nonSymplectic_twoSlot_tightRooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremB_nonSymplectic_twoSlot_tightRooted

/-- **Theorem B (Existential Form):**
If `A` satisfies `∀ X, 0 ≤ 2 w(XA) - w(XA²) - w(X)` for positive real weights `w : V → ℝ`, then
there exists an oriented extension `H ⊇ A` whose residual rows `R_i = row (residual A H) i` form
a tight rooted set at EVERY vertex `i : V`. -/
theorem theoremB_exists_tightRooted_all_vertices (A : OrientedRel V) {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v)
    (hNonneg : ∀ X : Finset V,
      0 ≤ 2 * weightSum w (setOut A X) - weightSum w (setOut A (setOut A X)) - weightSum w X) :
    ∃ H : OrientedRel V, IsExt A H ∧
      ∀ i : V,
        i ∈ row (residual A H) i ∧
        i ∉ setOut A ((row (residual A H) i).erase i) ∧
        b₁ A w (setOut A (row (residual A H) i)) = b₁ A w (row (residual A H) i) ∧
        2 * weightSum w (setOut A (row (residual A H) i)) -
          weightSum w (setOut A (setOut A (row (residual A H) i))) -
          weightSum w (row (residual A H) i) = 0 := by
  obtain ⟨H, hExt, hMin⟩ := exists_min_energy_ext A w
  have hContract : ∀ X : Finset V, b₁ A w (setOut A X) ≤ b₁ A w X := fun X => by
    have h := hNonneg X
    rw [← b₁_sub_b₁_setOut] at h
    linarith
  have hB := theoremB_nonSymplectic_twoSlot_tightRooted hw hExt hMin hContract
  exact ⟨H, hExt, hB.2.2⟩

/-- info: 'WeightedBCCT.theoremB_exists_tightRooted_all_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremB_exists_tightRooted_all_vertices

/-- **Real-Weighted Expanding Subset Theorem (Positive In-Degree):**
Every nonempty finite reflexive oriented relation `A` with positive real weights `w : V → ℝ` in
which every vertex has a strict in-neighbor admits a nonempty proper subset `X ⊆ V` satisfying
`b₁ A w X ≤ b₁ A w (setOut A X)`. -/
theorem exists_real_weighted_expanding_subset [Nonempty V] (A : OrientedRel V) {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v) (hind : ∀ v : V, ∃ u : V, u ≠ v ∧ A.rel u v) :
    ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧ b₁ A w X ≤ b₁ A w (setOut A X) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨H, hExt, hMin⟩ := exists_min_energy_ext A w
  have hSat : IsSaturated A w H := isSaturated_of_min_energy hw hExt hMin
  have hR_le_H : Φ A w (residual A H) ≤ Φ A w H :=
    residual_energy_le_of_saturated (fun v => (hw v).le) hSat
  have hH_le_RA : Φ A w H ≤ Φ A w (residualExpand A H hExt) :=
    hMin (residualExpand A H hExt) (residualExpand_isExt hExt)
  have hRA_lt_R : Φ A w (residualExpand A H hExt) < Φ A w (residual A H) := by
    simp only [Φ]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro v _
    rw [row_residualExpand hExt v]
    have hRne : (row (residual A H) v).Nonempty := ⟨v, self_mem_row (residual A H) v⟩
    have hRprop : row (residual A H) v ≠ Finset.univ := by
      obtain ⟨u, huv_ne, huvA⟩ := hind v
      intro hEq
      have huR : u ∈ row (residual A H) v := hEq.symm ▸ Finset.mem_univ u
      have hvuH : H.rel v u := residual_subset_rel (mem_row.mp huR)
      exact H.oriented u v huv_ne (hExt u v huvA) hvuH
    exact mul_lt_mul_of_pos_left (hcontra _ hRne hRprop) (hw v)
  linarith

/-- info: 'WeightedBCCT.exists_real_weighted_expanding_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_weighted_expanding_subset

/-! ### Direct Real-Weighted Seacrest Arc-Deletion Reduction to SNC (`q = 2`) -/

private def IsSNCCounterexample {W : Type*} [Fintype W] [DecidableEq W]
    (A : OrientedRel W) (w : W → ℝ) : Prop :=
  ∀ v : W, weightSum w (secondOutN A v) < weightSum w (strictOutN A v)

private noncomputable def strictArcSet {W : Type*} [Fintype W] (A : OrientedRel W) :
    Finset (W × W) :=
  open Classical in Finset.univ.filter fun p : W × W => p.1 ≠ p.2 ∧ A.rel p.1 p.2

private lemma mem_strictArcSet {W : Type*} [Fintype W] {A : OrientedRel W} {p : W × W} :
    p ∈ strictArcSet A ↔ p.1 ≠ p.2 ∧ A.rel p.1 p.2 := by
  classical
  simp [strictArcSet]

private noncomputable def strictArcCount {W : Type*} [Fintype W] (A : OrientedRel W) : ℕ :=
  (strictArcSet A).card

private def comapOriented {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (A : OrientedRel W₂) :
    OrientedRel W₁ where
  rel u v := A.rel (e u) (e v)
  refl u := A.refl (e u)
  oriented u v huv := A.oriented (e u) (e v) (fun h => huv (e.injective h))

private def induceOriented {W : Type*} (A : OrientedRel W) (S : Finset W) :
    OrientedRel {x : W // x ∈ S} where
  rel u v := A.rel u.1 v.1
  refl u := A.refl u.1
  oriented u v huv := A.oriented u.1 v.1 (fun h => huv (Subtype.ext h))

private lemma isSNCCounterexample_comap {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] (e : W₁ ≃ W₂) {A : OrientedRel W₂} {w : W₂ → ℝ}
    (hbad : IsSNCCounterexample A w) :
    IsSNCCounterexample (comapOriented e A) (fun v => w (e v)) := by
  intro v
  have h1 : weightSum (fun x => w (e x)) (strictOutN (comapOriented e A) v) =
      weightSum w (strictOutN A (e v)) := by
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases mem_strictOutN.mp hy with ⟨hyv, hvy⟩
      exact mem_strictOutN.mpr ⟨fun h => hyv (e.injective h), hvy⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro y hy
      rcases mem_strictOutN.mp hy with ⟨hyv, hvy⟩
      refine ⟨e.symm y, mem_strictOutN.mpr ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · intro h; exact hyv (by rw [← e.apply_symm_apply y, h])
      · simpa [comapOriented] using hvy
  have h2 : weightSum (fun x => w (e x)) (secondOutN (comapOriented e A) v) =
      weightSum w (secondOutN A (e v)) := by
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
      rcases mem_setOut.mp hy2 with ⟨u, hu, huy⟩
      have hvu : (comapOriented e A).rel v u := mem_row.mp hu
      refine Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨e u, mem_row.mpr hvu, huy⟩, ?_⟩
      intro hmem
      have hvy : A.rel (e v) (e y) := mem_row.mp hmem
      exact hy1 (mem_row.mpr hvy)
    · intro _ _ _ _ h; exact e.injective h
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
      rcases mem_setOut.mp hy2 with ⟨u, hu, huy⟩
      have hvu : A.rel (e v) u := mem_row.mp hu
      refine ⟨e.symm y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · exact mem_setOut.mpr ⟨e.symm u, mem_row.mpr (by simpa [comapOriented] using hvu),
          by simpa [comapOriented] using huy⟩
      · intro hmem
        have hvy : (comapOriented e A).rel v (e.symm y) := mem_row.mp hmem
        exact hy1 (mem_row.mpr (by simpa [comapOriented] using hvy))
  rw [h1, h2]
  exact hbad (e v)

private lemma isSNCCounterexample_induce_of_outClosed {W : Type*} [Fintype W] [DecidableEq W]
    {A : OrientedRel W} {w : W → ℝ} (hbad : IsSNCCounterexample A w) {S : Finset W}
    (hclosed : setOut A S ⊆ S) :
    IsSNCCounterexample (induceOriented A S) (fun x => w x.1) := by
  intro v
  have h1 : weightSum (fun x => w x.1) (strictOutN (induceOriented A S) v) =
      weightSum w (strictOutN A v.1) := by
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases mem_strictOutN.mp hy with ⟨hyv, hvy⟩
      exact mem_strictOutN.mpr ⟨fun h => hyv (Subtype.ext h), hvy⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rcases mem_strictOutN.mp hy with ⟨hyv, hvy⟩
      have hyS : y ∈ S := hclosed (mem_setOut.mpr ⟨v.1, v.2, hvy⟩)
      exact ⟨⟨y, hyS⟩, mem_strictOutN.mpr ⟨fun h => hyv (congrArg Subtype.val h), hvy⟩, rfl⟩
  have h2 : weightSum (fun x => w x.1) (secondOutN (induceOriented A S) v) =
      weightSum w (secondOutN A v.1) := by
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
      rcases mem_setOut.mp hy2 with ⟨u, hu, huy⟩
      have hvu : (induceOriented A S).rel v u := mem_row.mp hu
      refine Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨u.1, mem_row.mpr hvu, huy⟩, ?_⟩
      intro hmem
      have hvy : A.rel v.1 y.1 := mem_row.mp hmem
      exact hy1 (mem_row.mpr hvy)
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
      rcases mem_setOut.mp hy2 with ⟨u, hu, huy⟩
      have hvu : A.rel v.1 u := mem_row.mp hu
      have huS : u ∈ S := hclosed (mem_setOut.mpr ⟨v.1, v.2, hvu⟩)
      have hyS : y ∈ S := hclosed (mem_setOut.mpr ⟨u, huS, huy⟩)
      refine ⟨⟨y, hyS⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
      · exact mem_setOut.mpr ⟨⟨u, huS⟩, mem_row.mpr hvu, huy⟩
      · intro hmem
        have hvy : (induceOriented A S).rel v ⟨y, hyS⟩ := mem_row.mp hmem
        exact hy1 (mem_row.mpr hvy)
  rw [h1, h2]
  exact hbad v.1

/-- Direct real-weighted Seacrest arc-deletion augmentation for `q = 2`: on an arc-minimal SNC
counterexample `A` with nonempty boundary `E = setOut A S \ S`, we obtain
`b₁ A w (setOut A S) < b₁ A w S`. -/
private lemma seacrest_strict_contraction_of_arcMinimal {W : Type*} [Fintype W] [DecidableEq W]
    {A : OrientedRel W} {w : W → ℝ} (hw : ∀ v : W, 0 ≤ w v)
    (hbad : IsSNCCounterexample A w)
    (hmin : ∀ A' : OrientedRel W, IsSNCCounterexample A' w → strictArcCount A ≤ strictArcCount A')
    {S : Finset W} (hEne : (setOut A S \ S).Nonempty) :
    b₁ A w (setOut A S) < b₁ A w S := by
  classical
  let E : Finset W := setOut A S \ S
  let I : Finset W := S.filter fun x => ∃ u ∈ S, u ≠ x ∧ A.rel u x
  let pot : Finset W → ℝ := fun T => weightSum w (setOut A T \ (I ∪ T))
  -- Augmentation step: for every proper `T ⊂ E`, find nonempty `Q ⊆ E \ T` with
  -- `pot (T ∪ Q) < pot T + weightSum w Q`.
  have haug_step : ∀ T : Finset W, T ⊆ E → T ≠ E →
      ∃ Q : Finset W, Q.Nonempty ∧ Q ⊆ E \ T ∧ pot (T ∪ Q) < pot T + weightSum w Q := by
    intro T hTE hTne
    have hET_ne : (E \ T).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hET
      exact hTne (Finset.Subset.antisymm hTE hET)
    obtain ⟨e₀, he₀⟩ := hET_ne
    have he₀E : e₀ ∈ E := (Finset.mem_sdiff.mp he₀).1
    rcases mem_setOut.mp (Finset.mem_sdiff.mp he₀E).1 with ⟨s₀, hs₀S, hs₀e₀⟩
    have hs₀e₀_ne : s₀ ≠ e₀ := fun hEq => (Finset.mem_sdiff.mp he₀E).2 (hEq ▸ hs₀S)
    -- Delete all strict arcs from `S` to `E \ T`.
    let A' : OrientedRel W :=
      { rel := fun a b => A.rel a b ∧ ¬ (a ∈ S ∧ b ∈ E \ T)
        refl := fun a => ⟨A.refl a, fun ⟨haS, haET⟩ =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haET).1).2 haS⟩
        oriented := fun a b hab h1 h2 => A.oriented a b hab h1.1 h2.1 }
    have hsubA' : ∀ a b : W, A'.rel a b → A.rel a b := fun _ _ h => h.1
    have hlt_arcs : strictArcCount A' < strictArcCount A := by
      unfold strictArcCount
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun p hp => ?_, fun hEq => ?_⟩
      · rcases mem_strictArcSet.mp hp with ⟨hne, hrel⟩
        exact mem_strictArcSet.mpr ⟨hne, hrel.1⟩
      · have hmem : (s₀, e₀) ∈ strictArcSet A' := by
          rw [hEq]
          exact mem_strictArcSet.mpr ⟨hs₀e₀_ne, hs₀e₀⟩
        exact (mem_strictArcSet.mp hmem).2.2 ⟨hs₀S, he₀⟩
    have hnotbad : ¬ IsSNCCounterexample A' w := fun hbad' =>
      (Nat.not_le_of_gt hlt_arcs) (hmin A' hbad')
    unfold IsSNCCounterexample at hnotbad
    push Not at hnotbad
    obtain ⟨v, hvGood⟩ := hnotbad
    -- `v` must have lost a strict outgoing arc, so `v ∈ S` and `Q = N_v ∩ (E \ T)` is nonempty.
    have hlost : ∃ q₀ : W, q₀ ∈ strictOutN A v ∧ q₀ ∉ strictOutN A' v := by
      by_contra hnone
      push Not at hnone
      have hout_eq : strictOutN A' v = strictOutN A v := by
        ext x
        exact ⟨fun hx => mem_strictOutN.mpr ⟨(mem_strictOutN.mp hx).1, (mem_strictOutN.mp hx).2.1⟩,
          hnone x⟩
      have hrow_eq : row A' v = row A v := by
        ext x
        by_cases hxv : x = v
        · subst hxv; simp [self_mem_row]
        · have hx' : x ∈ strictOutN A' v ↔ x ∈ strictOutN A v := by rw [hout_eq]
          simpa [mem_strictOutN, mem_row, hxv] using hx'
      have hsec_sub : secondOutN A' v ⊆ secondOutN A v := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
        rw [hrow_eq] at hy2 hy1
        rcases mem_setOut.mp hy2 with ⟨u, hu, huy⟩
        exact Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨u, hu, huy.1⟩, hy1⟩
      have hsec_le : weightSum w (secondOutN A' v) ≤ weightSum w (secondOutN A v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsec_sub (fun _ _ _ => hw _)
      have hvBad := hbad v
      rw [hout_eq] at hvGood
      linarith
    obtain ⟨q₀, hq₀_in, hq₀_not⟩ := hlost
    rcases mem_strictOutN.mp hq₀_in with ⟨hq₀v_ne, hvq₀A⟩
    have hvcut : v ∈ S ∧ q₀ ∈ E \ T := by
      by_contra hnot
      exact hq₀_not (mem_strictOutN.mpr ⟨hq₀v_ne, hvq₀A, hnot⟩)
    have hvS : v ∈ S := hvcut.1
    let Q : Finset W := strictOutN A v ∩ (E \ T)
    have hQne : Q.Nonempty := ⟨q₀, Finset.mem_inter.mpr ⟨hq₀_in, hvcut.2⟩⟩
    have hQsub : Q ⊆ E \ T := Finset.inter_subset_right
    have hQout : Q ⊆ strictOutN A v := Finset.inter_subset_left
    have hQdisj : Disjoint Q (I ∪ T) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxIT
      rcases Finset.mem_sdiff.mp (hQsub hxQ) with ⟨hxE, hxnotT⟩
      have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hxE).2
      rcases Finset.mem_union.mp hxIT with hxI | hxT
      · exact hxnotS (Finset.mem_filter.mp hxI).1
      · exact hxnotT hxT
    have hout'_eq : strictOutN A' v = strictOutN A v \ Q := by
      ext x
      simp only [Finset.mem_sdiff, mem_strictOutN, Q, Finset.mem_inter, A']
      constructor
      · rintro ⟨hxv, hvx, hnot⟩
        exact ⟨⟨hxv, hvx⟩, fun ⟨_, hxET⟩ => hnot ⟨hvS, hxET⟩⟩
      · rintro ⟨⟨hxv, hvx⟩, hnot⟩
        exact ⟨hxv, hvx, fun ⟨_, hxET⟩ => hnot ⟨⟨hxv, hvx⟩, hxET⟩⟩
    have hout_sum :
        weightSum w (strictOutN A' v) + weightSum w Q = weightSum w (strictOutN A v) := by
      simp only [weightSum, hout'_eq]
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hQout]
    have hstrict_cover : strictOutN A v ⊆ (I ∪ T) ∪ Q := by
      intro x hx
      rcases mem_strictOutN.mp hx with ⟨hxv, hvx⟩
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxS, v, hvS, hxv.symm, hvx⟩))
      · have hxE : x ∈ E := Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨v, hvS, hvx⟩, hxS⟩
        by_cases hxT : x ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxT)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxE, hxT⟩⟩)
    have hsrc_cover : ∀ u ∈ S, ∀ x : W, u ≠ x → A'.rel u x → x ∈ I ∪ T := by
      intro u huS x hux hrel
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, u, huS, hux, hrel.1⟩)
      · have hxE : x ∈ E := Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨u, huS, hrel.1⟩, hxS⟩
        by_cases hxT : x ∈ T
        · exact Finset.mem_union_right _ hxT
        · exact (hrel.2 ⟨huS, Finset.mem_sdiff.mpr ⟨hxE, hxT⟩⟩).elim
    have hsec'_cover : secondOutN A' v ⊆ (I ∪ T) ∪ setOut A T := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx2, hx1⟩
      rcases mem_setOut.mp hx2 with ⟨u, hu, hux⟩
      have huv_ne : v ≠ u := fun hEq => hx1 (mem_row.mpr (hEq ▸ hux))
      have hux_ne : u ≠ x := fun hEq => hx1 (hEq ▸ hu)
      have huIT : u ∈ I ∪ T := hsrc_cover v hvS u huv_ne (mem_row.mp hu)
      rcases Finset.mem_union.mp huIT with huI | huT
      · exact Finset.mem_union_left _ (hsrc_cover u (Finset.mem_filter.mp huI).1 x hux_ne hux)
      · exact Finset.mem_union_right _ (mem_setOut.mpr ⟨u, huT, hux.1⟩)
    let B : Finset W := Q ∩ setOut A T
    let C : Finset W := setOut A Q \ ((I ∪ T ∪ Q) ∪ setOut A T)
    have hgain : secondOutN A' v \ secondOutN A v ⊆ B := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxNew, hxNotOld⟩
      rcases Finset.mem_sdiff.mp hxNew with ⟨hx2', hx1'⟩
      rcases mem_setOut.mp hx2' with ⟨u, hu', hux'⟩
      have hx2 : x ∈ setOut A (row A v) :=
        mem_setOut.mpr ⟨u, mem_row.mpr (hsubA' v u (mem_row.mp hu')), hsubA' u x hux'⟩
      have hx1 : x ∈ row A v := by
        by_contra hnot
        exact hxNotOld (Finset.mem_sdiff.mpr ⟨hx2, hnot⟩)
      have hxv_ne : x ≠ v := fun hEq => hx1' (hEq ▸ self_mem_row A' v)
      have hxOut : x ∈ strictOutN A v := mem_strictOutN.mpr ⟨hxv_ne, mem_row.mp hx1⟩
      have hxQ : x ∈ Q := by
        by_contra hnotQ
        have hxOut' : x ∈ strictOutN A' v := by
          rw [hout'_eq]; exact Finset.mem_sdiff.mpr ⟨hxOut, hnotQ⟩
        exact hx1' (mem_row.mpr (mem_strictOutN.mp hxOut').2)
      refine Finset.mem_inter.mpr ⟨hxQ, ?_⟩
      rcases Finset.mem_union.mp (hsec'_cover hxNew) with hxIT | hxAT
      · exact (Finset.disjoint_left.mp hQdisj hxQ hxIT).elim
      · exact hxAT
    have hloss : C ⊆ secondOutN A v \ secondOutN A' v := by
      intro x hxC
      rcases Finset.mem_sdiff.mp hxC with ⟨hxAQ, hxNot⟩
      rcases mem_setOut.mp hxAQ with ⟨u, huQ, hux⟩
      rcases mem_strictOutN.mp (hQout huQ) with ⟨huv_ne, hvuA⟩
      have hx2 : x ∈ setOut A (row A v) := mem_setOut.mpr ⟨u, mem_row.mpr hvuA, hux⟩
      have hxNot1 : x ∉ row A v := by
        intro hx1
        by_cases hxv : x = v
        · subst hxv
          exact A.oriented x u huv_ne.symm hvuA hux
        · have hxCov := hstrict_cover (mem_strictOutN.mpr ⟨hxv, mem_row.mp hx1⟩)
          exact hxNot (Finset.mem_union_left _ hxCov)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx2, hxNot1⟩, ?_⟩
      intro hxNew
      rcases Finset.mem_union.mp (hsec'_cover hxNew) with hxIT | hxAT
      · exact hxNot (Finset.mem_union_left _ (Finset.mem_union_left _ hxIT))
      · exact hxNot (Finset.mem_union_right _ hxAT)
    -- Compare `weightSum w (secondOutN A' v)` and `weightSum w (secondOutN A v)`.
    have hsec_ineq :
        weightSum w (secondOutN A' v) + weightSum w C ≤
          weightSum w (secondOutN A v) + weightSum w B := by
      have hdisj_C : Disjoint (secondOutN A' v ∩ secondOutN A v) C := by
        rw [Finset.disjoint_left]
        intro x hx hxC
        exact (Finset.mem_sdiff.mp (hloss hxC)).2 (Finset.mem_inter.mp hx).1
      have hsub_old : (secondOutN A' v ∩ secondOutN A v) ∪ C ⊆ secondOutN A v :=
        Finset.union_subset Finset.inter_subset_right
          (Finset.Subset.trans hloss Finset.sdiff_subset)
      have hdisj_is : Disjoint (secondOutN A' v ∩ secondOutN A v)
          (secondOutN A' v \ secondOutN A v) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hpart_new :
          weightSum w (secondOutN A' v) =
            weightSum w (secondOutN A' v ∩ secondOutN A v) +
              weightSum w (secondOutN A' v \ secondOutN A v) := by
        have hunion_eq :
            (secondOutN A' v ∩ secondOutN A v) ∪ (secondOutN A' v \ secondOutN A v) =
              secondOutN A' v := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        simp only [weightSum]
        rw [← Finset.sum_union hdisj_is, hunion_eq]
      have h1 : weightSum w (secondOutN A' v ∩ secondOutN A v) + weightSum w C ≤
          weightSum w (secondOutN A v) := by
        simp only [weightSum]
        rw [← Finset.sum_union hdisj_C]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_old (fun _ _ _ => hw _)
      have h2 : weightSum w (secondOutN A' v \ secondOutN A v) ≤ weightSum w B :=
        Finset.sum_le_sum_of_subset_of_nonneg hgain (fun _ _ _ => hw _)
      linarith
    -- Compute `pot (T ∪ Q) - pot T = weightSum w C - weightSum w B`.
    have hpot_diff : pot (T ∪ Q) + weightSum w B = pot T + weightSum w C := by
      let oldSet : Finset W := setOut A T \ (I ∪ T)
      let newSet : Finset W := setOut A (T ∪ Q) \ (I ∪ (T ∪ Q))
      have hdisj_newB : Disjoint newSet B := by
        rw [Finset.disjoint_left]
        intro x hxNew hxB
        have hxQ : x ∈ Q := (Finset.mem_inter.mp hxB).1
        exact (Finset.mem_sdiff.mp hxNew).2
          (Finset.mem_union_right _ (Finset.mem_union_right _ hxQ))
      have hdisj_oldC : Disjoint oldSet C := by
        rw [Finset.disjoint_left]
        intro x hxOld hxC
        exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxOld).1)
      have hset_eq : newSet ∪ B = oldSet ∪ C := by
        ext x
        simp only [newSet, oldSet, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
          setOut_union]
        constructor
        · rintro (⟨hxAT | hxAQ, hxNot⟩ | ⟨hxQ, hxAT⟩)
          · exact Or.inl ⟨hxAT, fun h => hxNot (by tauto)⟩
          · by_cases hxAT : x ∈ setOut A T
            · exact Or.inl ⟨hxAT, fun h => hxNot (by tauto)⟩
            · exact Or.inr ⟨hxAQ, by tauto⟩
          · exact Or.inl ⟨hxAT,
              fun h => Finset.disjoint_left.mp hQdisj hxQ (Finset.mem_union.mpr h)⟩
        · rintro (⟨hxAT, hxNotIT⟩ | ⟨hxAQ, hxNotAll⟩)
          · by_cases hxQ : x ∈ Q
            · exact Or.inr ⟨hxQ, hxAT⟩
            · exact Or.inl ⟨Or.inl hxAT, by tauto⟩
          · exact Or.inl ⟨Or.inr hxAQ, by tauto⟩
      change weightSum w newSet + weightSum w B = weightSum w oldSet + weightSum w C
      simp only [weightSum]
      rw [← Finset.sum_union hdisj_newB, ← Finset.sum_union hdisj_oldC, hset_eq]
    have hvBad := hbad v
    refine ⟨Q, hQne, hQsub, ?_⟩
    linarith
  -- Induct on `(E \ T).card` from `T = ∅` to `T = E` to get `pot E < weightSum w E`.
  have hpot_lt : ∀ k : ℕ, ∀ T : Finset W, T ⊆ E → (E \ T).card = k →
      (T.Nonempty → pot T < weightSum w T) → pot E < weightSum w E := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro T hTE hk hTlt
      by_cases hTE_eq : T = E
      · subst hTE_eq
        exact hTlt hEne
      · obtain ⟨Q, hQne, hQsub, hQlt⟩ := haug_step T hTE hTE_eq
        have hTQ_sub : T ∪ Q ⊆ E :=
          Finset.union_subset hTE (Finset.Subset.trans hQsub Finset.sdiff_subset)
        have hdisj_TQ : Disjoint T Q := by
          rw [Finset.disjoint_right]
          intro x hxQ
          exact (Finset.mem_sdiff.mp (hQsub hxQ)).2
        have hk' : (E \ (T ∪ Q)).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left, ?_⟩
          intro hEq
          obtain ⟨q, hqQ⟩ := hQne
          have hmem : q ∈ E \ (T ∪ Q) := by
            rw [hEq]; exact hQsub hqQ
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ hqQ)
        have hTQ_lt : pot (T ∪ Q) < weightSum w (T ∪ Q) := by
          have hsum_TQ : weightSum w (T ∪ Q) = weightSum w T + weightSum w Q :=
            Finset.sum_union hdisj_TQ
          by_cases hTne : T.Nonempty
          · have h1 := hTlt hTne
            linarith
          · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
            have hpot0 : pot ∅ = 0 := by
              simp only [pot, weightSum]
              have hemp : setOut A (∅ : Finset W) = ∅ := by
                ext x; simp [mem_setOut]
              simp [hemp]
            subst hTempty
            have hW0 : weightSum w (∅ : Finset W) = 0 := by simp [weightSum]
            linarith
        exact ih (E \ (T ∪ Q)).card hk' (T ∪ Q) hTQ_sub rfl (fun _ => hTQ_lt)
  have hpotE_lt : pot E < weightSum w E :=
    hpot_lt (E \ ∅).card ∅ (Finset.empty_subset E) rfl (fun h => (Finset.not_nonempty_empty h).elim)
  have hsub_b : setOut A (setOut A S) \ setOut A S ⊆ setOut A E \ (I ∪ E) := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
    rcases mem_setOut.mp hy2 with ⟨z, hz, hzy⟩
    have hzNotS : z ∉ S := fun hzS => hy1 (mem_setOut.mpr ⟨z, hzS, hzy⟩)
    have hzE : z ∈ E := Finset.mem_sdiff.mpr ⟨hz, hzNotS⟩
    refine Finset.mem_sdiff.mpr ⟨mem_setOut.mpr ⟨z, hzE, hzy⟩, ?_⟩
    intro hyIE
    rcases Finset.mem_union.mp hyIE with hyI | hyE
    · exact hy1 (subset_setOut A S (Finset.mem_filter.mp hyI).1)
    · exact hy1 (Finset.mem_sdiff.mp hyE).1
  have hle_pot : b₁ A w (setOut A S) ≤ pot E :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_b (fun _ _ _ => hw _)
  exact lt_of_le_of_lt hle_pot hpotE_lt

/-- **Real-Weighted Seymour Second Neighborhood Theorem (`q = 2`, positive weights):**
Every finite nonempty reflexive oriented relation `A` with positive real vertex weights
`w : V → ℝ` (`∀ v, 0 < w v`) has a vertex `v` satisfying `w(N_v) ≤ w(S_v)`. -/
theorem exists_real_weighted_snc [Nonempty V] (A : OrientedRel V) {w : V → ℝ}
    (hw : ∀ v : V, 0 < w v) :
    ∃ v : V, weightSum w (strictOutN A v) ≤ weightSum w (secondOutN A v) := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hbad0 : IsSNCCounterexample A w := hcontra
  -- Choose a counterexample minimizing `|V| = n` on `Fin n`, and then `strictArcCount`.
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ (G : OrientedRel (Fin n)) (ι : Fin n → V), IsSNCCounterexample G (fun i => w (ι i))
  have hex : ∃ n, P n := by
    let e := (Fintype.equivFin V).symm
    exact ⟨Fintype.card V, Fintype.card_pos, comapOriented e A, e,
      isSNCCounterexample_comap e hbad0⟩
  let n : ℕ := Nat.find hex
  obtain ⟨hn, G₁, ι, hG₁bad⟩ := Nat.find_spec hex
  let w' : Fin n → ℝ := fun i => w (ι i)
  have hw' : ∀ i : Fin n, 0 < w' i := fun i => hw (ι i)
  have harcs : ∃ a : ℕ, ∃ G : OrientedRel (Fin n),
      IsSNCCounterexample G w' ∧ strictArcCount G = a :=
    ⟨strictArcCount G₁, G₁, hG₁bad, rfl⟩
  obtain ⟨G, hGbad, hGcard⟩ := Nat.find_spec harcs
  have hGmin : ∀ G' : OrientedRel (Fin n), IsSNCCounterexample G' w' →
      strictArcCount G ≤ strictArcCount G' := fun G' hbad' => by
    rw [hGcard]
    exact Nat.find_min' harcs ⟨G', hbad', rfl⟩
  -- Minimality of `n` implies every nonempty proper subset has nonempty boundary.
  have hbnd : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (setOut G S \ S).Nonempty := by
    intro S hSne hSprop
    by_contra hEmpty
    have hclosed : setOut G S ⊆ S := by
      intro y hy
      by_contra hyS
      exact hEmpty ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyS⟩⟩
    let k : ℕ := Fintype.card {x : Fin n // x ∈ S}
    have hk_pos : 0 < k := by
      dsimp only [k]
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr hSne
    have hk_lt : k < n := by
      dsimp only [k]
      rw [Fintype.card_coe]
      simpa only [Fintype.card_fin] using (Finset.card_lt_iff_ne_univ S).mpr hSprop
    let eS := (Fintype.equivFin {x : Fin n // x ∈ S}).symm
    have hPk : P k := ⟨hk_pos, comapOriented eS (induceOriented G S), fun i => ι (eS i).1,
      isSNCCounterexample_comap eS (isSNCCounterexample_induce_of_outClosed hGbad hclosed)⟩
    exact (Nat.not_le_of_gt hk_lt) (Nat.find_min' hex hPk)
  -- Every vertex has a strict in-neighbor.
  have hind : ∀ v : Fin n, ∃ u : Fin n, u ≠ v ∧ G.rel u v := by
    intro v
    have hout_ne : (strictOutN G v).Nonempty := by
      by_contra hE
      have h0 : weightSum w' (strictOutN G v) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp [weightSum]
      have hnn : 0 ≤ weightSum w' (secondOutN G v) :=
        Finset.sum_nonneg fun y _ => (hw' y).le
      linarith [hGbad v]
    obtain ⟨z, hz⟩ := hout_ne
    have hzv : z ≠ v := (mem_strictOutN.mp hz).1
    have hne : (Finset.univ.erase v : Finset (Fin n)).Nonempty :=
      ⟨z, Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩⟩
    have hprop : (Finset.univ.erase v : Finset (Fin n)) ≠ Finset.univ := fun hEq =>
      Finset.notMem_erase v Finset.univ (hEq.symm ▸ Finset.mem_univ v)
    obtain ⟨x, hx⟩ := hbnd (Finset.univ.erase v) hne hprop
    rcases Finset.mem_sdiff.mp hx with ⟨hxOut, hxNot⟩
    have hxv : x = v := by
      by_contra hne'
      exact hxNot (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ x⟩)
    rcases mem_setOut.mp hxOut with ⟨u, hu, hux⟩
    exact ⟨u, (Finset.mem_erase.mp hu).1, hxv ▸ hux⟩
  -- Contradiction between Seacrest strict contraction and `exists_real_weighted_expanding_subset`.
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hXne, hXprop, hexp⟩ := exists_real_weighted_expanding_subset G hw' hind
  have hlt := seacrest_strict_contraction_of_arcMinimal (fun i => (hw' i).le) hGbad hGmin
    (hbnd X hXne hXprop)
  linarith

/-- info: 'WeightedBCCT.exists_real_weighted_snc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_weighted_snc

/-- **Real-Weighted Seymour Second Neighborhood Theorem (`q = 2`, nonnegative weights):**
Extension of `exists_real_weighted_snc` to arbitrary nonnegative real weights `∀ v, 0 ≤ w v`. -/
theorem exists_real_weighted_snc_nonneg [Nonempty V] (A : OrientedRel V) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, weightSum w (strictOutN A v) ≤ weightSum w (secondOutN A v) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun v => weightSum w (strictOutN A v) - weightSum w (secondOutN A v)) Finset.univ_nonempty
  set δ : ℝ := weightSum w (strictOutN A v₀) - weightSum w (secondOutN A v₀)
  have hδ_pos : 0 < δ := sub_pos.mpr (hcontra v₀)
  set ε : ℝ := δ / (2 * ((Fintype.card V : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  let w' : V → ℝ := fun v => w v + ε
  have hw'_pos : ∀ v : V, 0 < w' v := fun v => by linarith [hw v]
  obtain ⟨v, hv⟩ := exists_real_weighted_snc A hw'_pos
  have hgap : δ ≤ weightSum w (strictOutN A v) - weightSum w (secondOutN A v) :=
    hv₀_min v (Finset.mem_univ v)
  have hcard_le : (secondOutN A v).card ≤ Fintype.card V := Finset.card_le_univ _
  have hw'1 : weightSum w' (strictOutN A v) =
      weightSum w (strictOutN A v) + ((strictOutN A v).card : ℝ) * ε := by
    simp [weightSum, w', Finset.sum_add_distrib]
  have hw'2 : weightSum w' (secondOutN A v) =
      weightSum w (secondOutN A v) + ((secondOutN A v).card : ℝ) * ε := by
    simp [weightSum, w', Finset.sum_add_distrib]
  rw [hw'1, hw'2] at hv
  have hcard_real : ((secondOutN A v).card : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard_le
  have hε_bound : ((secondOutN A v).card : ℝ) * ε < δ := by
    have h1 : ((secondOutN A v).card : ℝ) * ε ≤ (Fintype.card V : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hcard_real hε_pos.le
    have h2 : (Fintype.card V : ℝ) * ε < δ := by
      dsimp only [ε]
      have hden : (0 : ℝ) < 2 * ((Fintype.card V : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    exact lt_of_le_of_lt h1 h2
  have hnn_card : (0 : ℝ) ≤ ((strictOutN A v).card : ℝ) * ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  linarith

/-- info: 'WeightedBCCT.exists_real_weighted_snc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_weighted_snc_nonneg

end WeightedSNCAndTheoremB

/-! ## Section 7: Theorem A (All `m ≥ 2` Linear-Algebra Tight-Rooted-Set Certificate) -/

section TheoremA

section SubspaceDims

variable {V : Type*} {K : Type*} [Field K]

/-- Ambient `m`-slot row vector space `(V × Fin m × Fin r) → K`. -/
abbrev RowVec (V : Type*) (m r : ℕ) (K : Type*) := (V × Fin m × Fin r) → K

/-- Target column vector space `(V × Fin r) → K`. -/
abbrev ColVec (V : Type*) (r : ℕ) (K : Type*) := (V × Fin r) → K

/-- Index set `V × Fin (m - 1) × Fin r` of the `(m - 1)` head slots per vertex. -/
abbrev HeadIdx (V : Type*) (m r : ℕ) := V × Fin (m - 1) × Fin r

/-- Domain subspace `Dom(S) = {ℓ ∈ RowVec V m r K | supp(ℓ) ⊆ S}`. -/
def domSub (m r : ℕ) (S : Finset V) : Submodule K (RowVec V m r K) where
  carrier := {ℓ | ∀ v : V, v ∉ S → ∀ (h : Fin m) (a : Fin r), ℓ (v, h, a) = 0}
  add_mem' h1 h2 v hv h a := by simp [h1 v hv h a, h2 v hv h a]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ h1 v hv h a := by simp [h1 v hv h a]

/-- Codomain subspace `Cod(T) = {v ∈ ColVec V r K | supp(v) ⊆ T}`. -/
def codSub (r : ℕ) (T : Finset V) : Submodule K (ColVec V r K) where
  carrier := {v | ∀ z : V, z ∉ T → ∀ a : Fin r, v (z, a) = 0}
  add_mem' h1 h2 z hz a := by simp [h1 z hz a, h2 z hz a]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ h1 z hz a := by simp [h1 z hz a]

/-- Kernel subspace `L(S) = Dom(S) ∩ ker G`. -/
def kernelSub {m r : ℕ} (G : RowVec V m r K →ₗ[K] ColVec V r K) (S : Finset V) :
    Submodule K (RowVec V m r K) :=
  domSub m r S ⊓ LinearMap.ker G

/-- Linear projection `headProj` onto the first `m - 1` (head) slots of `RowVec V m r K`. -/
def headProj (m r : ℕ) : RowVec V m r K →ₗ[K] (HeadIdx V m r → K) where
  toFun ℓ idx := ℓ (idx.1, Fin.castLE (Nat.sub_le m 1) idx.2.1, idx.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Global square head matrix `P` whose `(j, α)`-th row is `headProj (chosen j α)`. -/
def headMatrix {m r : ℕ} (chosen : V → Fin (m - 1) × Fin r → RowVec V m r K) :
    Matrix (HeadIdx V m r) (HeadIdx V m r) K :=
  fun rowIdx colIdx => headProj m r (chosen rowIdx.1 rowIdx.2) colIdx

/-- Diagonal head block `P_{i,i}` of `headMatrix chosen` at vertex `i`. -/
def diagHeadBlock {m r : ℕ} (chosen : V → Fin (m - 1) × Fin r → RowVec V m r K) (i : V) :
    Matrix (Fin (m - 1) × Fin r) (Fin (m - 1) × Fin r) K :=
  fun α β => headMatrix chosen (i, α) (i, β)

private lemma finrank_domSub (m r : ℕ) (S : Finset V) :
    Module.finrank K (domSub (K := K) m r S) = m * r * S.card := by
  classical
  let e : domSub (K := K) m r S ≃ₗ[K] ({v : V // v ∈ S} × Fin m × Fin r → K) :=
    { toFun := fun ℓ q => ℓ.1 (q.1.1, q.2.1, q.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨fun p => if hp : p.1 ∈ S then g (⟨p.1, hp⟩, p.2.1, p.2.2) else 0,
         fun v hv h a => by simp [hv]⟩
      left_inv := fun ℓ => by
        apply Subtype.ext
        funext ⟨v, h, a⟩
        by_cases hv : v ∈ S
        · simp [hv]
        · simp [hv, ℓ.2 v hv h a]
      right_inv := fun g => by
        funext ⟨⟨v, hv⟩, h, a⟩
        simp [hv] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin]
  ring

private lemma finrank_codSub (r : ℕ) (T : Finset V) :
    Module.finrank K (codSub (K := K) r T) = r * T.card := by
  classical
  let e : codSub (K := K) r T ≃ₗ[K] ({z : V // z ∈ T} × Fin r → K) :=
    { toFun := fun v q => v.1 (q.1.1, q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨fun p => if hp : p.1 ∈ T then g (⟨p.1, hp⟩, p.2) else 0,
         fun z hz a => by simp [hz]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext ⟨z, a⟩
        by_cases hz : z ∈ T
        · simp [hz]
        · simp [hz, v.2 z hz a]
      right_inv := fun g => by
        funext ⟨⟨z, hz⟩, a⟩
        simp [hz] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

end SubspaceDims

section SupportAndFinrank

variable {V : Type*} [Fintype V]
variable {K : Type*} [Field K]

/-- Tightness defect `d(X) = m |XA| - |XAB| - (m - 1) |X|` (in `ℤ`). -/
noncomputable def tightDefect (A B : ReflRel V) (m : ℕ) (X : Finset V) : ℤ :=
  (m : ℤ) * (relOut A.rel X).card -
    (relOut B.rel (relOut A.rel X)).card -
    ((m - 1 : ℕ) : ℤ) * X.card

/-- `G : RowVec V m r K →ₗ[K] ColVec V r K` is `B`-supported if `G(Dom(S)) ⊆ Cod(SB)`
for every `S : Finset V`. -/
def IsBSupported {m r : ℕ} (B : ReflRel V) (G : RowVec V m r K →ₗ[K] ColVec V r K) : Prop :=
  ∀ S : Finset V, ∀ ℓ ∈ domSub (K := K) m r S, G ℓ ∈ codSub (K := K) r (relOut B.rel S)

/-- Restriction of a `B`-supported linear map `G` to `Dom(S) → Cod(SB)`. -/
def restrictG {m r : ℕ} (B : ReflRel V) (G : RowVec V m r K →ₗ[K] ColVec V r K)
    (hB : IsBSupported B G) (S : Finset V) :
    domSub (K := K) m r S →ₗ[K] codSub (K := K) r (relOut B.rel S) where
  toFun ℓ := ⟨G ℓ.1, hB S ℓ.1 ℓ.2⟩
  map_add' _ _ := Subtype.ext (G.map_add _ _)
  map_smul' _ _ := Subtype.ext (G.map_smul _ _)

private lemma finrank_kernelSub_of_surjective {m r : ℕ} {B : ReflRel V}
    {G : RowVec V m r K →ₗ[K] ColVec V r K} (hB : IsBSupported B G) {S : Finset V}
    (hOnto : Function.Surjective (restrictG B G hB S)) :
    r * (relOut B.rel S).card + Module.finrank K (kernelSub G S) = m * r * S.card := by
  have hker_equiv : LinearMap.ker (restrictG B G hB S) ≃ₗ[K] kernelSub G S :=
    { toFun := fun u => ⟨u.1.1, u.1.2, by
        have hu : restrictG B G hB S u.1 = 0 := u.2
        exact congrArg Subtype.val hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, Subtype.ext u.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker (restrictG B G hB S)
  rw [LinearMap.range_eq_top.mpr hOnto, finrank_top, finrank_codSub, finrank_domSub,
    hker_equiv.finrank_eq] at hrn
  exact hrn

end SupportAndFinrank

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*} [Field K]

/-- A subset `X ⊆ V` is a **tight rooted set at `i`** for `(A, B, m)` if `i ∈ X`,
`i ∉ (X \ {i}) A`, and `d(X) = m |XA| - |XAB| - (m - 1) |X| = 0`. -/
def IsTightRootedSet (A B : ReflRel V) (m : ℕ) (i : V) (X : Finset V) : Prop :=
  i ∈ X ∧ i ∉ relOut A.rel (X.erase i) ∧ tightDefect A B m X = 0

/-- Root kernel subspace `K_i = L(iA \ {i})`: rows in `L(iA)` vanishing at coordinate `i`. -/
noncomputable def rootKernelSub {m r : ℕ} (A : ReflRel V)
    (G : RowVec V m r K →ₗ[K] ColVec V r K) (i : V) : Submodule K (RowVec V m r K) :=
  kernelSub G ((relOut A.rel {i}).erase i)

/-- Automatic coordinate-`i` vanishing on `X \ {i}` from local row support `chosen x α ∈ L(xA)`
and rootedness `i ∉ (X \ {i}) A`. -/
theorem headProj_eq_zero_of_rooted {m r : ℕ} {A : ReflRel V}
    {G : RowVec V m r K →ₗ[K] ColVec V r K} {i : V} {X : Finset V}
    {chosen : V → Fin (m - 1) × Fin r → RowVec V m r K}
    (hRoot : i ∉ relOut A.rel (X.erase i))
    (hLocal : ∀ x ∈ X, ∀ α, chosen x α ∈ kernelSub G (relOut A.rel {x})) :
    ∀ x ∈ X.erase i, ∀ α β, headProj m r (chosen x α) (i, β) = 0 := by
  intro x hx α β
  have hxX : x ∈ X := Finset.mem_of_mem_erase hx
  have hi_not : i ∉ relOut A.rel {x} := by
    intro hi
    rcases mem_relOut.mp hi with ⟨a, ha, hai⟩
    rw [Finset.mem_singleton.mp ha] at hai
    exact hRoot (mem_relOut.mpr ⟨x, hx, hai⟩)
  exact (hLocal x hxX α).1 i hi_not _ _

/-- info: 'WeightedBCCT.headProj_eq_zero_of_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms headProj_eq_zero_of_rooted

/-- **Theorem A (Part 1 — 4-Line Non-Symplectic Tight-Rooted-Set Inclusion, All `m ≥ 2`):**
Over any field `K`, for any `m ≥ 2`, block size `r`, reflexive relations `A, B`, and `B`-supported
map `G`: if `X` is a tight rooted set at `i` (`i ∈ X`, `i ∉ (X \ {i}) A`, `d(X) = 0`),
`G|_{Dom(XA)} → Cod(XAB)` is surjective, the chosen rows at `X` are linearly independent in
`L(XA)`, their head block `P_{i,i}` at `i` is invertible, and chosen rows at `X \ {i}` vanish in
the head slots at `i`, then `K_i ⊆ span(chosen rows at X \ {i})`. -/
theorem theoremA_kernel_subset_span {m r : ℕ} {A B : ReflRel V}
    {G : RowVec V m r K →ₗ[K] ColVec V r K} {i : V} {X : Finset V}
    {chosen : V → Fin (m - 1) × Fin r → RowVec V m r K}
    (hTR : IsTightRootedSet A B m i X)
    (hB : IsBSupported B G)
    (hOnto : Function.Surjective (restrictG B G hB (relOut A.rel X)))
    (hMem : ∀ x ∈ X, ∀ α, chosen x α ∈ kernelSub G (relOut A.rel X))
    (hZeroI : ∀ x ∈ X.erase i, ∀ α β, headProj m r (chosen x α) (i, β) = 0)
    (hIndep : LinearIndependent K
      (fun p : {x : V // x ∈ X} × (Fin (m - 1) × Fin r) => chosen p.1.1 p.2))
    (hHeadInv : IsUnit (diagHeadBlock chosen i).det) :
    rootKernelSub A G i ≤
      Submodule.span K (Set.range fun p : {x : V // x ∈ X.erase i} × (Fin (m - 1) × Fin r) =>
        chosen p.1.1 p.2) := by
  -- Line 1: Dimension equality `span(chosen rows at X) = L(XA)` from `d(X) = 0`.
  let fullSpan : Submodule K (RowVec V m r K) :=
    Submodule.span K (Set.range fun p : {x : V // x ∈ X} × (Fin (m - 1) × Fin r) =>
      chosen p.1.1 p.2)
  have hfull_le : fullSpan ≤ kernelSub G (relOut A.rel X) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨x, hx⟩, α⟩, rfl⟩
    exact hMem x hx α
  have hcard_eq : m * (relOut A.rel X).card =
      (relOut B.rel (relOut A.rel X)).card + (m - 1) * X.card := by
    have hdef : tightDefect A B m X = 0 := hTR.2.2
    unfold tightDefect at hdef
    omega
  have hfin_L : Module.finrank K (kernelSub G (relOut A.rel X)) = (m - 1) * r * X.card := by
    have hrn := finrank_kernelSub_of_surjective hB hOnto
    have hmul : m * r * (relOut A.rel X).card =
        r * (relOut B.rel (relOut A.rel X)).card + (m - 1) * r * X.card := by
      calc
        m * r * (relOut A.rel X).card
          = r * (m * (relOut A.rel X).card) := by ring
        _ = r * ((relOut B.rel (relOut A.rel X)).card + (m - 1) * X.card) := by rw [hcard_eq]
        _ = r * (relOut B.rel (relOut A.rel X)).card + (m - 1) * r * X.card := by ring
    omega
  have hfin_span : Module.finrank K fullSpan = (m - 1) * r * X.card := by
    rw [finrank_span_eq_card hIndep, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hfull_eq : fullSpan = kernelSub G (relOut A.rel X) :=
    Submodule.eq_of_le_of_finrank_eq hfull_le (hfin_span.trans hfin_L.symm)
  -- Line 2: Every `ℓ ∈ K_i` lies in `L(XA) = span(chosen rows at X)`.
  intro ℓ hℓ
  have hℓ_in_L : ℓ ∈ kernelSub G (relOut A.rel X) := by
    refine ⟨fun v hv h a => hℓ.1 v ?_ h a, hℓ.2⟩
    intro hv_er
    apply hv
    have hv_iA : v ∈ relOut A.rel {i} := Finset.mem_of_mem_erase hv_er
    exact relOut_mono (Finset.singleton_subset_iff.mpr hTR.1) hv_iA
  rw [← hfull_eq, Submodule.mem_span_range_iff_exists_fun] at hℓ_in_L
  obtain ⟨c, hc_eq⟩ := hℓ_in_L
  -- Line 3: Evaluate the coordinate-`i` head block; invertibility of `P_{i,i}` forces `c_i = 0`.
  let ci : Fin (m - 1) × Fin r → K := fun α => c (⟨i, hTR.1⟩, α)
  have hvec_zero : Matrix.vecMul ci (diagHeadBlock chosen i) = 0 := by
    funext β
    have hLHS : headProj m r ℓ (i, β) = 0 :=
      hℓ.1 i (Finset.notMem_erase i _) _ _
    have hRHS : headProj m r ℓ (i, β) = Matrix.vecMul ci (diagHeadBlock chosen i) β := by
      rw [← hc_eq, map_sum]
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨i, hTR.1⟩ : {x : V // x ∈ X})]
      · rfl
      · intro x _ hxi
        refine Finset.sum_eq_zero fun α _ => ?_
        have hx_er : x.1 ∈ X.erase i :=
          Finset.mem_erase.mpr ⟨fun h => hxi (Subtype.ext h), x.2⟩
        rw [hZeroI x.1 hx_er α β, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hRHS, hLHS]
    rfl
  have hci_zero : ci = 0 := by
    have h := congrArg (fun v => Matrix.vecMul v (diagHeadBlock chosen i)⁻¹) hvec_zero
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hHeadInv, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h
    exact h
  -- Line 4: Drop the zero `x = i` terms; `ℓ ∈ span(chosen rows at X \ {i})`.
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun p => c (⟨p.1.1, Finset.mem_of_mem_erase p.1.2⟩, p.2), ?_⟩
  rw [← hc_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hTR.1⟩ : {x : V // x ∈ X}))]
  have hfirst_zero :
      ∑ α : Fin (m - 1) × Fin r, c (⟨i, hTR.1⟩, α) • chosen i α = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have h0 : c (⟨i, hTR.1⟩, α) = 0 := congrFun hci_zero α
    rw [h0, zero_smul]
  rw [hfirst_zero, zero_add]
  refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_of_mem_erase x.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h),
      Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ hEq
    exact Subtype.ext (congrArg (fun z : {x : V // x ∈ X} => z.1) hEq)
  · intro x hx
    have hxi : x.1 ≠ i := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxi, x.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩

/-- info: 'WeightedBCCT.theoremA_kernel_subset_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremA_kernel_subset_span

/-- Determinant of `1 + C` equals `1` over ANY field `K` whenever `C` is supported strictly in
block-row `i` with zero `(i, i)` diagonal block. -/
private lemma det_one_add_blockRowI_offDiag {α : Type*} [Fintype α] [DecidableEq α]
    (i : V) (C : Matrix (V × α) (V × α) K)
    (hC : ∀ rIdx cIdx : V × α, C rIdx cIdx ≠ 0 → rIdx.1 = i ∧ cIdx.1 ≠ i) :
    (1 + C).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (V × α))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun idx _ => ?_
    have hC0 : C idx idx = 0 := by
      by_contra hne
      exact (hC idx idx hne).2 (hC idx idx hne).1
    simp [hC0]
  · intro σ _ hσ1
    suffices hprod : ∏ idx : V × α, (1 + C) (σ idx) idx = 0 by
      rw [hprod, smul_zero]
    by_contra hnz
    have hfac : ∀ idx : V × α, (1 + C) (σ idx) idx ≠ 0 :=
      fun idx => fun h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ idx) h0)
    -- Step 1: Every `r` with `r.1 ≠ i` must satisfy `σ.symm r = r`, i.e., `σ r = r`.
    have hfix_ne : ∀ r : V × α, r.1 ≠ i → σ r = r := by
      intro r hri
      have hnz' := hfac (σ.symm r)
      rw [σ.apply_symm_apply] at hnz'
      have hCr0 : C r (σ.symm r) = 0 := by
        by_contra hne
        exact hri (hC r (σ.symm r) hne).1
      rw [Matrix.add_apply, hCr0, add_zero, Matrix.one_apply] at hnz'
      have hr_eq : r = σ.symm r := by
        by_contra hne
        exact hnz' (by simp [hne])
      have := congrArg σ hr_eq
      simpa using this
    -- Step 2: Therefore `σ` maps `{r : r.1 = i}` into `{r : r.1 = i}`, forcing `σ r = r` there too.
    have hfix_all : ∀ idx : V × α, σ idx = idx := by
      intro idx
      by_cases hi : idx.1 = i
      · have hnz' := hfac idx
        have hC0 : C (σ idx) idx = 0 := by
          by_contra hne
          exact (hC (σ idx) idx hne).2 hi
        rw [Matrix.add_apply, hC0, add_zero, Matrix.one_apply] at hnz'
        by_contra hne
        exact hnz' (by simp [hne])
      · exact hfix_ne idx hi
    exact hσ1 (Equiv.ext hfix_all)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Theorem A (Part 2 — `tr(Δ P⁻¹) = 0`, Square-Zero `(Δ P⁻¹)² = 0`, and `RowConstDet` at `i`):**
Under the hypotheses of `theoremA_kernel_subset_span` plus invertibility of the global head matrix
`P = headMatrix chosen`, EVERY row-`i` perturbation matrix `Δ` whose rows at vertex `i` come from
`headProj(K_i)` satisfies:
1. `(Δ * P⁻¹).trace = 0`,
2. `(Δ * P⁻¹) * (Δ * P⁻¹) = 0`, and
3. `∀ t : K, (P + t • Δ).det = P.det` (`RowConstDet` over any field `K`, any characteristic). -/
theorem theoremA_rowConstDet_and_trace_zero {m r : ℕ} {A B : ReflRel V}
    {G : RowVec V m r K →ₗ[K] ColVec V r K} {i : V} {X : Finset V}
    {chosen : V → Fin (m - 1) × Fin r → RowVec V m r K}
    (hTR : IsTightRootedSet A B m i X)
    (hB : IsBSupported B G)
    (hOnto : Function.Surjective (restrictG B G hB (relOut A.rel X)))
    (hMem : ∀ x ∈ X, ∀ α, chosen x α ∈ kernelSub G (relOut A.rel X))
    (hZeroI : ∀ x ∈ X.erase i, ∀ α β, headProj m r (chosen x α) (i, β) = 0)
    (hIndep : LinearIndependent K
      (fun p : {x : V // x ∈ X} × (Fin (m - 1) × Fin r) => chosen p.1.1 p.2))
    (hHeadInv : IsUnit (diagHeadBlock chosen i).det)
    (hPInv : IsUnit (headMatrix chosen).det)
    (Δ : Matrix (HeadIdx V m r) (HeadIdx V m r) K)
    (hZeroOther : ∀ j : V, j ≠ i → ∀ α col, Δ (j, α) col = 0)
    (hRowI : ∀ α : Fin (m - 1) × Fin r,
      ∃ ℓ ∈ rootKernelSub A G i, ∀ col, Δ (i, α) col = headProj m r ℓ col) :
    (Δ * (headMatrix chosen)⁻¹).trace = 0 ∧
    (Δ * (headMatrix chosen)⁻¹) * (Δ * (headMatrix chosen)⁻¹) = 0 ∧
    ∀ t : K, (headMatrix chosen + t • Δ).det = (headMatrix chosen).det := by
  classical
  have hSpan := theoremA_kernel_subset_span hTR hB hOnto hMem hZeroI hIndep hHeadInv
  -- Extract expansion coefficients for each row `(i, α)` of `Δ` in rows of `P` at `X \ {i}`.
  have hCoeff : ∀ α : Fin (m - 1) × Fin r,
      ∃ coeff : {x : V // x ∈ X.erase i} × (Fin (m - 1) × Fin r) → K,
        ∀ col : HeadIdx V m r,
          Δ (i, α) col = ∑ p, coeff p * headMatrix chosen (p.1.1, p.2) col := by
    intro α
    obtain ⟨ℓ, hℓK, hΔrow⟩ := hRowI α
    have hℓ_span := hSpan hℓK
    rw [Submodule.mem_span_range_iff_exists_fun] at hℓ_span
    obtain ⟨coeff, hcoeff⟩ := hℓ_span
    refine ⟨coeff, fun col => ?_⟩
    rw [hΔrow col, ← hcoeff, map_sum]
    simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, headMatrix]
  choose coeff hcoeff using hCoeff
  -- Assemble the strictly off-diagonal block-row-`i` matrix `C` with `Δ = C * P`.
  let P := headMatrix chosen
  let C : Matrix (HeadIdx V m r) (HeadIdx V m r) K := fun rIdx cIdx =>
    if rIdx.1 = i then
      if hc : cIdx.1 ∈ X.erase i then coeff rIdx.2 (⟨cIdx.1, hc⟩, cIdx.2) else 0
    else 0
  have hC_supp : ∀ rIdx cIdx : HeadIdx V m r, C rIdx cIdx ≠ 0 → rIdx.1 = i ∧ cIdx.1 ≠ i := by
    intro rIdx cIdx hnz
    by_cases hr : rIdx.1 = i
    · refine ⟨hr, ?_⟩
      by_cases hc : cIdx.1 ∈ X.erase i
      · exact (Finset.mem_erase.mp hc).1
      · exfalso
        apply hnz
        dsimp only [C]
        split_ifs
        rfl
    · exfalso
      apply hnz
      dsimp only [C]
      split_ifs
      rfl
  have hΔ_eq : Δ = C * P := by
    ext ⟨j, α⟩ col
    by_cases hj : j = i
    · subst hj
      rw [hcoeff α col, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      symm
      calc
        ∑ v : V, ∑ β : Fin (m - 1) × Fin r, C (j, α) (v, β) * P (v, β) col
          = ∑ v ∈ X.erase j, ∑ β : Fin (m - 1) × Fin r,
              C (j, α) (v, β) * P (v, β) col := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
              refine Finset.sum_eq_zero fun β _ => ?_
              dsimp only [C]
              split_ifs <;> exact zero_mul _
        _ = ∑ v : {x : V // x ∈ X.erase j}, ∑ β : Fin (m - 1) × Fin r,
              coeff α (v, β) * P (v.1, β) col := by
              rw [← Finset.sum_coe_sort (X.erase j)]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun β _ => ?_
              dsimp only [C]
              have hv2 : v.1 ∈ X.erase j := v.2
              split_ifs with h1
              · rfl
              · exact (h1 rfl).elim
    · rw [hZeroOther j hj α col, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [C]
      split_ifs
      exact zero_mul _
  have hΔPinv : Δ * P⁻¹ = C := by
    rw [hΔ_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPInv, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `tr(Δ P⁻¹) = tr(C) = 0`.
    rw [hΔPinv, Matrix.trace]
    refine Finset.sum_eq_zero fun idx _ => ?_
    by_contra hne
    exact (hC_supp idx idx hne).2 (hC_supp idx idx hne).1
  · -- 2. `(Δ P⁻¹)² = C² = 0`.
    rw [hΔPinv]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : C a k = 0
    · rw [h1, zero_mul]
    · have hk : k.1 ≠ i := (hC_supp a k h1).2
      have h2 : C k b = 0 := by
        dsimp only [C]
        rw [ite_eq_right_iff]
        intro heq
        exact (hk heq).elim
      rw [h2, mul_zero]
  · -- 3. `det(P + t Δ) = det((1 + t C) P) = det(1 + t C) det(P) = det(P)`.
    intro t
    have hfac : P + t • Δ = (1 + t • C) * P := by
      rw [hΔ_eq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hfac, Matrix.det_mul]
    have htC : ∀ rIdx cIdx : HeadIdx V m r, (t • C) rIdx cIdx ≠ 0 → rIdx.1 = i ∧ cIdx.1 ≠ i := by
      intro rIdx cIdx hnz
      apply hC_supp rIdx cIdx
      intro h0
      exact hnz (by simp [h0])
    rw [det_one_add_blockRowI_offDiag i (t • C) htC, one_mul]

/-- info: 'WeightedBCCT.theoremA_rowConstDet_and_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremA_rowConstDet_and_trace_zero

/-- **Grand Unified Non-Symplectic 2-Slot Closure (Theorem B + Theorem A, `m = 2, B = A`):**
For any finite reflexive oriented relation `A` satisfying `∀ X, |X A²| + |X| ≤ 2 |X A|`,
Theorem B (at unit weights `w ≡ 1`) yields an oriented extension `H ⊇ A` whose residual rows
`R_i = row (residual A H) i` are `m = 2, B = A` tight rooted sets at EVERY vertex `i : V`,
immediately firing Theorem A (`K_i ⊆ span(chosen rows at R_i \ {i})`, `tr(Δ P⁻¹) = 0`, and
`RowConstDet`) without any symplectic form. -/
theorem nonSymplectic_twoSlot_closure (A : OrientedRel V)
    (hTwoSlot : ∀ X : Finset V, (setOut A (setOut A X)).card + X.card ≤ 2 * (setOut A X).card) :
    ∃ H : OrientedRel V, IsExt A H ∧
      ∀ i : V, IsTightRootedSet A.toReflRel A.toReflRel 2 i (row (residual A H) i) := by
  have hNonneg : ∀ X : Finset V,
      0 ≤ 2 * weightSum (fun _ => (1 : ℝ)) (setOut A X) -
        weightSum (fun _ => (1 : ℝ)) (setOut A (setOut A X)) -
        weightSum (fun _ => (1 : ℝ)) X := by
    intro X
    have hcard : ((setOut A (setOut A X)).card + X.card : ℝ) ≤ (2 * (setOut A X).card : ℝ) := by
      exact_mod_cast hTwoSlot X
    simp only [weightSum, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  obtain ⟨H, hExt, hAll⟩ :=
    theoremB_exists_tightRooted_all_vertices A (w := fun _ => (1 : ℝ))
      (fun _ => zero_lt_one) hNonneg
  refine ⟨H, hExt, fun i => ?_⟩
  rcases hAll i with ⟨hi_mem, hi_not, _, htightR⟩
  refine ⟨hi_mem, hi_not, ?_⟩
  simp only [weightSum, Finset.sum_const, nsmul_eq_mul, mul_one] at htightR
  have htightZ :
      (2 : ℤ) * (relOut A.rel (row (residual A H) i)).card -
        (relOut A.rel (relOut A.rel (row (residual A H) i))).card -
        ((2 - 1 : ℕ) : ℤ) * (row (residual A H) i).card = 0 := by
    have hcast :
        (((2 : ℤ) * (relOut A.rel (row (residual A H) i)).card -
          (relOut A.rel (relOut A.rel (row (residual A H) i))).card -
          ((2 - 1 : ℕ) : ℤ) * (row (residual A H) i).card : ℤ) : ℝ) = 0 := by
      push_cast
      change 2 * ((setOut A (row (residual A H) i)).card : ℝ) -
          ((setOut A (setOut A (row (residual A H) i))).card : ℝ) -
          1 * ((row (residual A H) i).card : ℝ) = 0
      linarith
    exact_mod_cast hcast
  exact htightZ

/-- info: 'WeightedBCCT.nonSymplectic_twoSlot_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonSymplectic_twoSlot_closure

end TheoremA

end WeightedBCCT
