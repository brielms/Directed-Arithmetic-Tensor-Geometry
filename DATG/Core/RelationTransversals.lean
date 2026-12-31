/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SymplecticTwoRelation
import DATG.Core.LayeredGirth
import Mathlib.Tactic

/-!
# DATG.Core.RelationTransversals — Simultaneous Two-Sided Weighted Hall & Distance-Interval Witnesses

Pure finite-relation and directed-distance-layer transversal engine built directly on the
unconditional reflexive two-relation theorem (`DATG.Core.SymplecticTwoRelation.twoRelationIneq_proved`)
and directed distance layers (`DATG.Core.LayeredGirth`):

1. **Simultaneous Two-Sided Weighted Hall Theorem (`exists_joint_hall_row`):**
   For any nonempty finite set `V`, reflexive compatible relations `A, B` (`A ∩ Bᵀ ⊆ Δ`), and
   nonnegative real weights `w : V → ℝ`, there exists a single row `i : V` satisfying ALL
   simultaneous two-sided weighted Hall inequalities
   `w(X) + w(Y) ≤ w(B[X] ∪ A[Y])` for every `X ⊆ A(i) \ {i}` and `Y ⊆ B(i) \ {i}`.
2. **General-Radius Forward & Backward Distance-Interval Witnesses (`distance_interval_witnesses`):**
   For any `QFree D (a + b)` digraph (`a, b ≥ 1`) and nonnegative real weights `w`, both
   `∃ i, w(D_a⁺(i)) ≤ w(D_{a+b}⁺(i) \ D_b⁺(i))` and
   `∃ j, w(D_a⁻(j)) ≤ w(D_{a+b}⁺(j) \ D_b⁺(j))` hold, each with its full row-wise Hall
   refinement (`exists_forward_distance_hall_row`, `exists_backward_distance_hall_row`).
3. **Sharp Quantifier & Ordering Obstructions:**
   - `fixed_order_product_deficit_one`: for every `q ≥ 3`, `q` reflexive relations on the directed
     `(q + 1)`-cycle (`QFree` of order `q`) with positive integer weights have exact deficit `1` on
     every single row under the fixed-order Boolean product `R_0 R_1 ⋯ R_{q-1}`.
   - `common_shell_ratio_exact` & `common_shell_ratio_vanishes`: for every `q ≥ 3` and `m ≥ 3`,
     the hub-lane digraph on `m (q - 1)` vertices has girth `2 (q - 1)` (hence `QFree` of order
     `2 (q - 1) - 1 ≥ q`) and strictly positive integer weights where every vertex `v` has some
     layer `2 ≤ j ≤ q` with `w(L_j⁺(v)) / w(L_1⁺(v)) = 1 / (m - 1)`, showing that no universal
     positive common-shell witness factor exists.
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Core.RelationTransversals

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.SymplecticTwoRelation

/-! ## Section 1: Simultaneous Two-Sided Weighted Hall Theorem -/

section SimultaneousHall

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row neighborhood `R(i) = {j | R i j}` of a relation `R`. -/
noncomputable def relRow (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter fun j => R i j

/-- Off-diagonal row neighborhood `R(i) \ {i}` of a relation `R`. -/
noncomputable def relOffRow (R : V → V → Prop) (i : V) : Finset V :=
  (relRow R i).erase i

/-- Relational image `R[S] = ⋃_{x ∈ S} R(x)`. -/
noncomputable def relImg (R : V → V → Prop) (S : Finset V) : Finset V :=
  S.biUnion (relRow R)

omit [DecidableEq V] in
@[simp]
lemma mem_relRow {R : V → V → Prop} {i j : V} :
    j ∈ relRow R i ↔ R i j := by
  simp [relRow]

@[simp]
lemma mem_relOffRow {R : V → V → Prop} {i j : V} :
    j ∈ relOffRow R i ↔ j ≠ i ∧ R i j := by
  simp [relOffRow, mem_relRow]

@[simp]
lemma mem_relImg {R : V → V → Prop} {S : Finset V} {y : V} :
    y ∈ relImg R S ↔ ∃ x ∈ S, R x y := by
  simp [relImg, mem_relRow]

/-- **Simultaneous Two-Sided Weighted Hall Theorem:**
For any nonempty finite type `V`, reflexive compatible relations `A, B` (`A u v ∧ B v u → u = v`),
and nonnegative real weights `w`, there exists a single vertex `i : V` such that for EVERY
`X ⊆ A(i) \ {i}` and `Y ⊆ B(i) \ {i}`, `w(X) + w(Y) ≤ w(B[X] ∪ A[Y])`. -/
theorem exists_joint_hall_row.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (A B : V → V → Prop) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v)
    (hA : ∀ v, A v v) (hB : ∀ v, B v v)
    (hCompat : ∀ u v, A u v → B v u → u = v) :
    ∃ i : V, ∀ (X Y : Finset V),
      X ⊆ relOffRow A i → Y ⊆ relOffRow B i →
      (∑ x ∈ X, w x) + (∑ y ∈ Y, w y) ≤
        ∑ z ∈ relImg B X ∪ relImg A Y, w z := by
  by_contra hno
  push Not at hno
  choose X Y hXA hYB hbad using hno
  let A' : V → V → Prop := fun i j => j = i ∨ j ∈ X i
  let B' : V → V → Prop := fun i j => j = i ∨ j ∈ Y i
  have hA'_refl : ∀ v, A' v v := fun _ => Or.inl rfl
  have hB'_refl : ∀ v, B' v v := fun _ => Or.inl rfl
  have hA'_sub : ∀ u v, A' u v → A u v := by
    intro u v h
    rcases h with rfl | hv
    · exact hA v
    · exact (mem_relOffRow.mp (hXA u hv)).2
  have hB'_sub : ∀ u v, B' u v → B u v := by
    intro u v h
    rcases h with rfl | hv
    · exact hB v
    · exact (mem_relOffRow.mp (hYB u hv)).2
  have hCompat' : ∀ u v, A' u v → B' v u → u = v := fun u v h1 h2 =>
    hCompat u v (hA'_sub u v h1) (hB'_sub v u h2)
  obtain ⟨i, hi⟩ := twoRelationIneq_proved V A' B' w hw hA'_refl hB'_refl hCompat'
  have hi_not_X : i ∉ X i := fun hm => (mem_relOffRow.mp (hXA i hm)).1 rfl
  have hi_not_Y : i ∉ Y i := fun hm => (mem_relOffRow.mp (hYB i hm)).1 rfl
  have hA'_eq : ∀ {inst : DecidablePred (fun j => A' i j)},
      @Finset.filter V (fun j => A' i j) inst Finset.univ = insert i (X i) := by
    intro _; ext j; simp [A']
  have hB'_eq : ∀ {inst : DecidablePred (fun j => B' i j)},
      @Finset.filter V (fun j => B' i j) inst Finset.univ = insert i (Y i) := by
    intro _; ext j; simp [B']
  have hi_not_img : i ∉ relImg B (X i) ∪ relImg A (Y i) := by
    intro hm
    rcases Finset.mem_union.mp hm with hBX | hAY
    · rcases mem_relImg.mp hBX with ⟨x, hx, hBxi⟩
      have hxA := mem_relOffRow.mp (hXA i hx)
      exact hxA.1 (hCompat i x hxA.2 hBxi).symm
    · rcases mem_relImg.mp hAY with ⟨y, hy, hAyi⟩
      have hyB := mem_relOffRow.mp (hYB i hy)
      exact hyB.1 (hCompat y i hAyi hyB.2)
  have hProd_sub :
      ∀ {inst : DecidablePred (fun j => (∃ k, A' i k ∧ B' k j) ∨ (∃ k, B' i k ∧ A' k j))},
      @Finset.filter V (fun j => (∃ k, A' i k ∧ B' k j) ∨ (∃ k, B' i k ∧ A' k j)) inst Finset.univ ⊆
        insert i (relImg B (X i) ∪ relImg A (Y i)) := by
    intro _ j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨k, hAik, hBkj⟩ | ⟨k, hBik, hAkj⟩
    · rcases hAik with rfl | hkX
      · rcases hBkj with rfl | hjY
        · exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_relImg.mpr ⟨j, hjY, hA j⟩))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (mem_relImg.mpr ⟨k, hkX, hB'_sub k j hBkj⟩))
    · rcases hBik with rfl | hkY
      · rcases hAkj with rfl | hjX
        · exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_relImg.mpr ⟨j, hjX, hB j⟩))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (mem_relImg.mpr ⟨k, hkY, hA'_sub k j hAkj⟩))
  rw [hA'_eq, hB'_eq, Finset.sum_insert hi_not_X, Finset.sum_insert hi_not_Y] at hi
  have hsum_le :
      ∀ {inst : DecidablePred (fun j => (∃ k, A' i k ∧ B' k j) ∨ (∃ k, B' i k ∧ A' k j))},
        ∑ j ∈ @Finset.filter V (fun j => (∃ k, A' i k ∧ B' k j) ∨ (∃ k, B' i k ∧ A' k j)) inst
            Finset.univ, w j ≤
          w i + ∑ z ∈ relImg B (X i) ∪ relImg A (Y i), w z := fun {inst} => by
    rw [← Finset.sum_insert hi_not_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg (@hProd_sub inst) (fun z _ _ => hw z)
  have hi' := le_trans hi (add_le_add hsum_le le_rfl)
  have hbad_i := hbad i
  linarith

end SimultaneousHall

/-! ## Section 2: General-Radius Forward & Backward Distance-Interval Witnesses -/

section DistanceIntervals

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma reachLe_antisymm_of_qFree {D : Digraph V} {a b : ℕ} (hQ : QFree D (a + b))
    {u v : V} (h1 : ReachLe D a u v) (h2 : ReachLe D b v u) : u = v := by
  by_contra hne
  rcases h1 with ⟨m₁, hm₁, hw₁⟩
  rcases h2 with ⟨m₂, hm₂, hw₂⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    subst hm0
    exact hne hw₁
  exact hQ (m₁ + m₂) (by omega) (by omega) ⟨u, reachIn_trans hw₁ hw₂⟩

/-- **Forward Distance-Interval Hall Theorem:**
For any finite nonempty `QFree D (a + b)` digraph and nonnegative real weights `w`, there exists
a row `i : V` satisfying the simultaneous two-sided Hall inequalities for the distance balls
`B_a⁺` and `B_b⁺`, and in particular `w(D_a⁺(i)) ≤ w(D_{a+b}⁺(i) \ D_b⁺(i))`. -/
theorem exists_forward_distance_hall_row.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {a b : ℕ} (hQ : QFree D (a + b)) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ i : V,
      (∀ (X Y : Finset V),
        X ⊆ outBall D i a \ {i} → Y ⊆ outBall D i b \ {i} →
        wSet w X + wSet w Y ≤
          wSet w (relImg (ReachLe D b) X ∪ relImg (ReachLe D a) Y)) ∧
      wSet w (outBall D i a \ {i}) ≤ wSet w (outBall D i (a + b) \ outBall D i b) := by
  let A : V → V → Prop := ReachLe D a
  let B : V → V → Prop := ReachLe D b
  have hCompat : ∀ u v, A u v → B v u → u = v := fun u v h1 h2 =>
    reachLe_antisymm_of_qFree hQ h1 h2
  obtain ⟨i, hi⟩ := exists_joint_hall_row A B w hw (reachLe_refl D a) (reachLe_refl D b) hCompat
  have hOffA : relOffRow A i = outBall D i a \ {i} := by
    ext j; simp [mem_relOffRow, mem_outBall, dirDist_le_coe_iff, A, and_comm]
  have hOffB : relOffRow B i = outBall D i b \ {i} := by
    ext j; simp [mem_relOffRow, mem_outBall, dirDist_le_coe_iff, B, and_comm]
  refine ⟨i, fun X Y hX hY => hi X Y (hOffA.symm ▸ hX) (hOffB.symm ▸ hY), ?_⟩
  have hfull := hi (relOffRow A i) (relOffRow B i) Subset.rfl Subset.rfl
  have hImgSub : relImg B (relOffRow A i) ∪ relImg A (relOffRow B i) ⊆ outBall D i (a + b) \ {i} := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_outBall, dirDist_le_coe_iff]
      rcases Finset.mem_union.mp hy with hBX | hAY
      · rcases mem_relImg.mp hBX with ⟨x, hx, ⟨m₂, hm₂, hw₂⟩⟩
        rcases (mem_relOffRow.mp hx).2 with ⟨m₁, hm₁, hw₁⟩
        exact ⟨m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
      · rcases mem_relImg.mp hAY with ⟨x, hx, ⟨m₂, hm₂, hw₂⟩⟩
        rcases (mem_relOffRow.mp hx).2 with ⟨m₁, hm₁, hw₁⟩
        exact ⟨m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
    · rw [Finset.mem_singleton]
      rintro rfl
      rcases Finset.mem_union.mp hy with hBX | hAY
      · rcases mem_relImg.mp hBX with ⟨x, hx, hBxy⟩
        have hxA := mem_relOffRow.mp hx
        exact hxA.1 (hCompat y x hxA.2 hBxy).symm
      · rcases mem_relImg.mp hAY with ⟨x, hx, hAxy⟩
        have hxB := mem_relOffRow.mp hx
        exact hxB.1 (hCompat x y hAxy hxB.2)
  have hle_union :
      wSet w (relImg B (relOffRow A i) ∪ relImg A (relOffRow B i)) ≤
        wSet w (outBall D i (a + b) \ {i}) :=
    Finset.sum_le_sum_of_subset_of_nonneg hImgSub (fun v _ _ => hw v)
  have hsplit :
      wSet w (outBall D i (a + b) \ {i}) =
        wSet w (outBall D i (a + b) \ outBall D i b) + wSet w (outBall D i b \ {i}) := by
    unfold wSet
    have hEq :
        (outBall D i (a + b) \ outBall D i b) ∪ (outBall D i b \ {i}) =
          outBall D i (a + b) \ {i} := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨hab, hnb⟩ | ⟨hb, hne⟩)
        · exact ⟨hab, fun hvi => hnb (hvi ▸ self_mem_outBall D i b)⟩
        · exact ⟨outBall_mono D i (Nat.le_add_left b a) hb, hne⟩
      · rintro ⟨hab, hne⟩
        by_cases hb : v ∈ outBall D i b
        · exact Or.inr ⟨hb, hne⟩
        · exact Or.inl ⟨hab, hb⟩
    have hDisj : Disjoint (outBall D i (a + b) \ outBall D i b) (outBall D i b \ {i}) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
    rw [← hEq, Finset.sum_union hDisj]
  rw [hOffA, hOffB] at hfull
  change wSet w (outBall D i a \ {i}) + wSet w (outBall D i b \ {i}) ≤
      wSet w (relImg B (outBall D i a \ {i}) ∪ relImg A (outBall D i b \ {i})) at hfull
  rw [hOffA, hOffB] at hle_union
  linarith

/-- **Backward Distance-Interval Hall Theorem:**
For any finite nonempty `QFree D (a + b)` digraph and nonnegative real weights `w`, there exists
a row `j : V` satisfying the simultaneous two-sided Hall inequalities for `B_a⁻` and
`V \ D_{a+b}⁺`, and in particular `w(D_a⁻(j)) ≤ w(D_{a+b}⁺(j) \ D_b⁺(j))`. -/
theorem exists_backward_distance_hall_row.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {a b : ℕ} (hQ : QFree D (a + b)) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    let B : V → V → Prop := fun u v => v = u ∨ ¬ ReachLe D (a + b) u v
    ∃ j : V,
      (∀ (X Y : Finset V),
        X ⊆ inBall D j a \ {j} → Y ⊆ Finset.univ \ outBall D j (a + b) →
        wSet w X + wSet w Y ≤
          wSet w (relImg B X ∪ relImg (fun u v => ReachLe D a v u) Y)) ∧
      wSet w (inBall D j a \ {j}) ≤ wSet w (outBall D j (a + b) \ outBall D j b) := by
  dsimp only
  let A : V → V → Prop := fun u v => ReachLe D a v u
  let B : V → V → Prop := fun u v => v = u ∨ ¬ ReachLe D (a + b) u v
  have hA_refl : ∀ v, A v v := reachLe_refl D a
  have hB_refl : ∀ v, B v v := fun _ => Or.inl rfl
  have hCompat : ∀ u v, A u v → B v u → u = v := by
    intro u v hAuv hBvu
    rcases hBvu with rfl | hnot
    · rfl
    · rcases hAuv with ⟨m, hm, hw1⟩
      exact (hnot ⟨m, by omega, hw1⟩).elim
  obtain ⟨j, hj⟩ := exists_joint_hall_row A B w hw hA_refl hB_refl hCompat
  have hOffA : relOffRow A j = inBall D j a \ {j} := by
    ext v; simp [mem_relOffRow, mem_inBall, dirDist_le_coe_iff, A, and_comm]
  have hOffB : relOffRow B j = Finset.univ \ outBall D j (a + b) := by
    ext v
    simp only [mem_relOffRow, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_outBall,
      dirDist_le_coe_iff, B]
    constructor
    · rintro ⟨hne, rfl | hnot⟩
      · exact (hne rfl).elim
      · exact hnot
    · intro hnot
      exact ⟨fun hEq => hnot (hEq ▸ reachLe_refl D (a + b) j), Or.inr hnot⟩
  refine ⟨j, fun X Y hX hY => hj X Y (hOffA.symm ▸ hX) (hOffB.symm ▸ hY), ?_⟩
  have hfull := hj (relOffRow A j) (relOffRow B j) Subset.rfl Subset.rfl
  have hImgSub :
      relImg B (relOffRow A j) ∪ relImg A (relOffRow B j) ⊆ Finset.univ \ outBall D j b := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvb => ?_⟩
    have hreach_b : ReachLe D b j v := (dirDist_le_coe_iff D).mp ((mem_outBall D).mp hvb)
    rcases Finset.mem_union.mp hv with hBX | hAY
    · rcases mem_relImg.mp hBX with ⟨k, hk, hBkv⟩
      have hkA := mem_relOffRow.mp hk
      rcases hkA.2 with ⟨m₁, hm₁, hw₁⟩
      rcases hreach_b with ⟨m₂, hm₂, hw₂⟩
      rcases hBkv with rfl | hnot
      · exact hkA.1 (reachLe_antisymm_of_qFree hQ ⟨m₁, hm₁, hw₁⟩ ⟨m₂, hm₂, hw₂⟩)
      · exact hnot ⟨m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
    · rcases mem_relImg.mp hAY with ⟨k, hk, hAkv⟩
      have hkB := mem_relOffRow.mp hk
      rcases hreach_b with ⟨m₁, hm₁, hw₁⟩
      rcases hAkv with ⟨m₂, hm₂, hw₂⟩
      rcases hkB.2 with rfl | hnot
      · exact hkB.1 rfl
      · exact hnot ⟨m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
  have hle_img :
      wSet w (relImg B (relOffRow A j) ∪ relImg A (relOffRow B j)) ≤
        wSet w (Finset.univ \ outBall D j b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hImgSub (fun v _ _ => hw v)
  have hcomp_split :
      wSet w (Finset.univ \ outBall D j b) =
        wSet w (Finset.univ \ outBall D j (a + b)) +
          wSet w (outBall D j (a + b) \ outBall D j b) := by
    unfold wSet
    have hEq :
        (Finset.univ \ outBall D j (a + b)) ∪ (outBall D j (a + b) \ outBall D j b) =
          Finset.univ \ outBall D j b := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (hnot | ⟨_, hnb⟩)
        · exact fun hb => hnot (outBall_mono D j (Nat.le_add_left b a) hb)
        · exact hnb
      · intro hnb
        by_cases hab : v ∈ outBall D j (a + b)
        · exact Or.inr ⟨hab, hnb⟩
        · exact Or.inl hab
    have hDisj :
        Disjoint (Finset.univ \ outBall D j (a + b)) (outBall D j (a + b) \ outBall D j b) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
    rw [← hEq, Finset.sum_union hDisj]
  rw [hOffA, hOffB] at hfull hle_img
  change wSet w (inBall D j a \ {j}) + wSet w (Finset.univ \ outBall D j (a + b)) ≤
      wSet w (relImg B (inBall D j a \ {j}) ∪ relImg A (Finset.univ \ outBall D j (a + b))) at hfull
  linarith

/-- **General-Radius Forward & Backward Distance-Interval Witnesses:**
If `D` is `QFree D (a + b)` (`a, b ≥ 1`) and `w ≥ 0`, then:
1. There exists `i : V` with `w(D_a⁺(i)) ≤ w(D_{a+b}⁺(i) \ D_b⁺(i))`.
2. There exists `j : V` with `w(D_a⁻(j)) ≤ w(D_{a+b}⁺(j) \ D_b⁺(j))`. -/
theorem distance_interval_witnesses.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hQ : QFree D (a + b)) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ i : V,
      wSet w (outBall D i a \ {i}) ≤ wSet w (outBall D i (a + b) \ outBall D i b)) ∧
    (∃ j : V,
      wSet w (inBall D j a \ {j}) ≤ wSet w (outBall D j (a + b) \ outBall D j b)) := by
  obtain ⟨i, _, hi⟩ := exists_forward_distance_hall_row D hQ hw
  obtain ⟨j, _, hj⟩ := exists_backward_distance_hall_row D hQ hw
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end DistanceIntervals

/-! ## Section 3: Fixed-Order Product Obstruction (Deficit 1 on Every Row) -/

section FixedOrderObstruction

/-- Directed `(q + 1)`-cycle on `Fin (q + 1)`. -/
def dirCycleDigraph (q : ℕ) : Digraph (Fin (q + 1)) where
  adj i j := j.val = (i.val + 1) % (q + 1) ∧ i ≠ j
  loopless _ h := h.2 rfl

private lemma dirCycleDigraph_adj_iff {q : ℕ} (hq : 1 ≤ q) (i j : Fin (q + 1)) :
    (dirCycleDigraph q).adj i j ↔ j.val = (i.val + 1) % (q + 1) := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun hEq => ?_⟩
    subst hEq
    by_cases hlt : i.val + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hiq : i.val = q := by omega
      rw [hiq, Nat.mod_self] at h; omega

private lemma reachIn_dirCycleDigraph {q : ℕ} (hq : 1 ≤ q) {m : ℕ} {i j : Fin (q + 1)}
    (h : ReachIn (dirCycleDigraph q) m i j) :
    j.val = (i.val + m) % (q + 1) := by
  induction m generalizing i with
  | zero =>
    change i = j at h
    subst h
    simpa using (Nat.mod_eq_of_lt i.2).symm
  | succ m ih =>
    rcases h with ⟨k, hik, hkj⟩
    have hk : k.val = (i.val + 1) % (q + 1) := (dirCycleDigraph_adj_iff hq i k).mp hik
    have hj := ih hkj
    rw [hj, hk, Nat.mod_add_mod, Nat.add_assoc, add_comm 1 m]

/-- The directed `(q + 1)`-cycle is `QFree _ q`. -/
theorem dirCycleDigraph_qFree {q : ℕ} (hq : 1 ≤ q) : QFree (dirCycleDigraph q) q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  have hmod := reachIn_dirCycleDigraph hq hcyc
  have hdv : q + 1 ∣ m := by
    have h1 : (v.val + m) % (q + 1) = v.val % (q + 1) := by
      rw [← hmod, Nat.mod_eq_of_lt v.2]
    have h2 : v.val + m ≡ v.val + 0 [MOD (q + 1)] := h1
    have h3 : m ≡ 0 [MOD (q + 1)] := Nat.ModEq.add_left_cancel' v.val h2
    exact Nat.dvd_of_mod_eq_zero h3
  have hle := Nat.le_of_dvd (by omega) hdv
  omega

/-- Edge-color assignment on the directed `(q + 1)`-cycle (`q ≥ 3`) for the fixed-order obstruction:
edge `i → i + 1` receives colors `{i, i + 1}` for `i < q - 1`, `{q - 2, q - 1}` for `i = q - 1`,
and `{0, 1}` for `i = q`. -/
def fixedOrderColor (q : ℕ) (i : Fin (q + 1)) (c : Fin q) : Prop :=
  if i.val < q - 1 then c.val = i.val ∨ c.val = i.val + 1
  else if i.val = q - 1 then c.val = q - 2 ∨ c.val = q - 1
  else c.val = 0 ∨ c.val = 1

/-- The `q` reflexive relations on `Fin (q + 1)` induced by `fixedOrderColor`. -/
def fixedOrderRel (q : ℕ) (c : Fin q) (i j : Fin (q + 1)) : Prop :=
  j = i ∨ ((dirCycleDigraph q).adj i j ∧ fixedOrderColor q i c)

/-- Ordered Boolean product `R_0 R_1 ⋯ R_{q-1}` of a `Fin q`-indexed family of relations. -/
def orderedRelProd {V : Type*} {q : ℕ} (R : Fin q → V → V → Prop) (i j : V) : Prop :=
  ∃ x : Fin (q + 1) → V,
    x ⟨0, Nat.zero_lt_succ q⟩ = i ∧
    x ⟨q, Nat.lt_succ_self q⟩ = j ∧
    ∀ c : Fin q, R c (x c.castSucc) (x c.succ)

/-- Exponential weights `w_0 = 2^q - 1`, `w_i = 2^{q - i}` (`1 ≤ i ≤ q`). -/
def fixedOrderWeight (q : ℕ) (i : Fin (q + 1)) : ℕ :=
  if i.val = 0 then 2 ^ q - 1 else 2 ^ (q - i.val)

private lemma fixedOrderColor_card {q : ℕ} (hq : 3 ≤ q) (i : Fin (q + 1)) :
    (Finset.univ.filter fun c : Fin q => fixedOrderColor q i c).card = 2 := by
  by_cases h1 : i.val < q - 1
  · let c0 : Fin q := ⟨i.val, by omega⟩
    let c1 : Fin q := ⟨i.val + 1, by omega⟩
    have hEq : (Finset.univ.filter fun c : Fin q => fixedOrderColor q i c) = {c0, c1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixedOrderColor, h1, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c0, c1]
    rw [hEq, Finset.card_pair]
    intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  · by_cases h2 : i.val = q - 1
    · let c0 : Fin q := ⟨q - 2, by omega⟩
      let c1 : Fin q := ⟨q - 1, by omega⟩
      have hEq : (Finset.univ.filter fun c : Fin q => fixedOrderColor q i c) = {c0, c1} := by
        ext c
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          c0, c1]
        dsimp only [fixedOrderColor]
        rw [ite_eq_right h1, ite_eq_left h2]
      rw [hEq, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
    · let c0 : Fin q := ⟨0, by omega⟩
      let c1 : Fin q := ⟨1, by omega⟩
      have hEq : (Finset.univ.filter fun c : Fin q => fixedOrderColor q i c) = {c0, c1} := by
        ext c
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          c0, c1]
        dsimp only [fixedOrderColor]
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [hEq, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp [c0, c1] at this; omega

private lemma fixedOrderProd_lt_q {q : ℕ} (hq : 3 ≤ q) {i j : Fin (q + 1)} (hi : i.val < q) :
    (orderedRelProd (fixedOrderRel q) i j ∧ j ≠ i) ↔ i.val < j.val := by
  constructor
  · rintro ⟨⟨x, hx0, hxq, hstep⟩, hne⟩
    have hno_wrap : ∀ t : Fin (q + 1), i.val ≤ (x t).val ∧
        ((x t).val = q → t.val ≥ q - 1) := by
      intro t
      induction t using Fin.induction with
      | zero =>
        change i.val ≤ (x ⟨0, Nat.zero_lt_succ q⟩).val ∧
          ((x ⟨0, Nat.zero_lt_succ q⟩).val = q → (0 : ℕ) ≥ q - 1)
        rw [hx0]
        exact ⟨le_rfl, fun h => by omega⟩
      | succ c ih =>
        rcases hstep c with heq | ⟨hadj, hcol⟩
        · rw [heq]
          exact ⟨ih.1, fun h => by
            have h1 := ih.2 h
            change q - 1 ≤ c.val at h1
            change q - 1 ≤ c.val + 1
            omega⟩
        · have hmod := (dirCycleDigraph_adj_iff (by omega) _ _).mp hadj
          by_cases hxq_prev : (x c.castSucc).val = q
          · have hc_ge : q - 1 ≤ c.val := ih.2 hxq_prev
            have hcol_q : c.val = 0 ∨ c.val = 1 := by
              have h1 : ¬ (x c.castSucc).val < q - 1 := by omega
              have h2 : ¬ (x c.castSucc).val = q - 1 := by omega
              simpa [fixedOrderColor, h1, h2] using hcol
            omega
          · have hlt : (x c.castSucc).val + 1 < q + 1 := by omega
            have hval : (x c.succ).val = (x c.castSucc).val + 1 := by
              rw [hmod, Nat.mod_eq_of_lt hlt]
            refine ⟨by omega, fun hq_now => ?_⟩
            have hprev_eq : (x c.castSucc).val = q - 1 := by omega
            have h1 : ¬ (x c.castSucc).val < q - 1 := by omega
            have hcol_prev : c.val = q - 2 ∨ c.val = q - 1 := by
              simpa [fixedOrderColor, h1, hprev_eq] using hcol
            simp only [Fin.val_succ]
            omega
    have hge := (hno_wrap ⟨q, Nat.lt_succ_self q⟩).1
    rw [hxq] at hge
    have hne_val : j.val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  · intro hlt
    refine ⟨?_, fun h => by subst h; omega⟩
    let x : Fin (q + 1) → Fin (q + 1) := fun t =>
      if t.val ≤ i.val then i
      else if t.val ≤ j.val then t
      else j
    refine ⟨x, ?_, ?_, ?_⟩
    · apply Fin.ext; simp [x]
    · apply Fin.ext
      dsimp [x]
      have h1 : ¬ q ≤ i.val := by omega
      by_cases h2 : q ≤ j.val
      · have hjq : j.val = q := by omega
        simp [h1, hjq]
      · simp [h1, h2]
    · intro c
      by_cases h1 : c.val < i.val
      · left; apply Fin.ext
        dsimp only [x]
        have ha : c.castSucc.val ≤ i.val := by change c.val ≤ i.val; omega
        have hb : c.succ.val ≤ i.val := by change c.val + 1 ≤ i.val; omega
        rw [ite_eq_left ha, ite_eq_left hb]
      · by_cases h2 : c.val < j.val
        · right
          have hxc : (x c.castSucc).val = c.val := by
            dsimp only [x]
            by_cases hc : c.castSucc.val ≤ i.val
            · rw [ite_eq_left hc]; change c.val ≤ i.val at hc; omega
            · have hjc : c.castSucc.val ≤ j.val := by change c.val ≤ j.val; omega
              rw [ite_eq_right hc, ite_eq_left hjc]; rfl
          have hxcs : (x c.succ).val = c.val + 1 := by
            dsimp only [x]
            have ha : ¬ c.succ.val ≤ i.val := by change ¬ c.val + 1 ≤ i.val; omega
            have hb : c.succ.val ≤ j.val := by change c.val + 1 ≤ j.val; omega
            rw [ite_eq_right ha, ite_eq_left hb]; rfl
          refine ⟨(dirCycleDigraph_adj_iff (by omega) _ _).mpr ?_, ?_⟩
          · rw [hxcs, hxc, Nat.mod_eq_of_lt (by omega)]
          · unfold fixedOrderColor
            rw [hxc]
            by_cases hc1 : c.val < q - 1
            · rw [ite_eq_left hc1]; exact Or.inl rfl
            · have hc2 : c.val = q - 1 := by omega
              rw [ite_eq_right hc1, ite_eq_left hc2]; exact Or.inr hc2
        · left; apply Fin.ext
          dsimp only [x]
          have ha1 : ¬ c.castSucc.val ≤ i.val := by change ¬ c.val ≤ i.val; omega
          have hb1 : ¬ c.succ.val ≤ i.val := by change ¬ c.val + 1 ≤ i.val; omega
          have hb2 : ¬ c.succ.val ≤ j.val := by change ¬ c.val + 1 ≤ j.val; omega
          rw [ite_eq_right hb1, ite_eq_right hb2, ite_eq_right ha1]
          by_cases ha2 : c.castSucc.val ≤ j.val
          · rw [ite_eq_left ha2]; change c.val ≤ j.val at ha2; change j.val = c.val; omega
          · rw [ite_eq_right ha2]

private lemma fixedOrderProd_eq_q {q : ℕ} (hq : 3 ≤ q) (j : Fin (q + 1)) :
    (orderedRelProd (fixedOrderRel q) ⟨q, Nat.lt_succ_self q⟩ j ∧ j ≠ ⟨q, Nat.lt_succ_self q⟩) ↔
      j.val < q := by
  constructor
  · rintro ⟨_, hne⟩
    have : j.val ≠ q := fun h => hne (Fin.ext h)
    omega
  · intro hj
    refine ⟨?_, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    let x : Fin (q + 1) → Fin (q + 1) := fun t =>
      if t.val = 0 then ⟨q, Nat.lt_succ_self q⟩
      else if t.val ≤ j.val + 1 then ⟨t.val - 1, by omega⟩
      else j
    refine ⟨x, ?_, ?_, ?_⟩
    · apply Fin.ext; simp [x]
    · apply Fin.ext
      dsimp only [x]
      have hq0 : ¬ q = 0 := by omega
      rw [ite_eq_right hq0]
      by_cases hle : q ≤ j.val + 1
      · rw [ite_eq_left hle]; dsimp only; omega
      · rw [ite_eq_right hle]
    · intro c
      by_cases hc0 : c.val = 0
      · right
        have hxc : x c.castSucc = ⟨q, Nat.lt_succ_self q⟩ := by
          dsimp only [x]
          have hc0' : c.castSucc.val = 0 := hc0
          rw [ite_eq_left hc0']
        have hxcs : x c.succ = ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp only [x]
          have h1 : ¬ c.succ.val = 0 := by change ¬ c.val + 1 = 0; omega
          have h2 : c.succ.val ≤ j.val + 1 := by change c.val + 1 ≤ j.val + 1; omega
          rw [ite_eq_right h1, ite_eq_left h2]
          change c.val + 1 - 1 = 0; omega
        rw [hxc, hxcs]
        refine ⟨(dirCycleDigraph_adj_iff (by omega) _ _).mpr (by simp), ?_⟩
        have h1 : ¬ q < q - 1 := by omega
        have h2 : ¬ q = q - 1 := by omega
        simp [fixedOrderColor, h1, h2, hc0]
      · by_cases hcj : c.val ≤ j.val
        · right
          have hxc : (x c.castSucc).val = c.val - 1 := by
            dsimp only [x]
            have h0 : ¬ c.castSucc.val = 0 := hc0
            have hle : c.castSucc.val ≤ j.val + 1 := by change c.val ≤ j.val + 1; omega
            rw [ite_eq_right h0, ite_eq_left hle]; rfl
          have hxcs : (x c.succ).val = c.val := by
            dsimp only [x]
            have h1 : ¬ c.succ.val = 0 := by change ¬ c.val + 1 = 0; omega
            have h2 : c.succ.val ≤ j.val + 1 := by change c.val + 1 ≤ j.val + 1; omega
            rw [ite_eq_right h1, ite_eq_left h2]
            change c.val + 1 - 1 = c.val; omega
          refine ⟨(dirCycleDigraph_adj_iff (by omega) _ _).mpr ?_, ?_⟩
          · rw [hxcs, hxc]
            have hsum : c.val - 1 + 1 = c.val := by omega
            rw [hsum, Nat.mod_eq_of_lt (by omega)]
          · unfold fixedOrderColor
            rw [hxc]
            have h1 : c.val - 1 < q - 1 := by omega
            have h2 : c.val - 1 + 1 = c.val := by omega
            simp [h1, h2]
        · left; apply Fin.ext
          dsimp only [x]
          have h0 : ¬ c.castSucc.val = 0 := hc0
          have h1 : ¬ c.succ.val = 0 := by change ¬ c.val + 1 = 0; omega
          have h2 : ¬ c.succ.val ≤ j.val + 1 := by change ¬ c.val + 1 ≤ j.val + 1; omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h0]
          by_cases h3 : c.castSucc.val ≤ j.val + 1
          · rw [ite_eq_left h3]; change c.val ≤ j.val + 1 at h3; change j.val = c.val - 1; omega
          · rw [ite_eq_right h3]

private lemma sum_pow_two_range (k : ℕ) :
    ∑ m ∈ Finset.range k, 2 ^ m = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- **Fixed-Order Product Deficit-One Obstruction (§6.1):**
For every `q ≥ 3`, the `q` reflexive relations `fixedOrderRel q` on `Fin (q + 1)` have union of
off-diagonal arcs equal to the directed `(q + 1)`-cycle (`QFree` of order `q`), strictly positive
weights `fixedOrderWeight q`, and EVERY single row `i` has fixed-order off-diagonal product weight
strictly one less than its sum of off-diagonal demands:
`w((R_0 ⋯ R_{q-1})(i) \ {i}) + 1 = ∑ c, w(R_c(i) \ {i})`. -/
theorem fixed_order_product_deficit_one {q : ℕ} (hq : 3 ≤ q) :
    QFree (dirCycleDigraph q) q ∧
    (∀ c : Fin q, ∀ i : Fin (q + 1), fixedOrderRel q c i i) ∧
    (∀ i : Fin (q + 1), 0 < fixedOrderWeight q i) ∧
    ∀ i : Fin (q + 1),
      (∑ j ∈ relOffRow (orderedRelProd (fixedOrderRel q)) i, fixedOrderWeight q j) + 1 =
        ∑ c : Fin q, ∑ j ∈ relOffRow (fixedOrderRel q c) i, fixedOrderWeight q j := by
  refine ⟨dirCycleDigraph_qFree (by omega), fun _ _ => Or.inl rfl, fun i => ?_, fun i => ?_⟩
  · unfold fixedOrderWeight
    split_ifs
    · have : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact Nat.one_le_two_pow
  · let nxt : Fin (q + 1) := ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
    have hdemand :
        ∑ c : Fin q, ∑ j ∈ relOffRow (fixedOrderRel q c) i, fixedOrderWeight q j =
          2 * fixedOrderWeight q nxt := by
      have hterm : ∀ c : Fin q,
          ∑ j ∈ relOffRow (fixedOrderRel q c) i, fixedOrderWeight q j =
            if fixedOrderColor q i c then fixedOrderWeight q nxt else 0 := by
        intro c
        by_cases hc : fixedOrderColor q i c
        · have hset : relOffRow (fixedOrderRel q c) i = {nxt} := by
            ext j
            simp only [mem_relOffRow, fixedOrderRel, Finset.mem_singleton, nxt]
            constructor
            · rintro ⟨hne, rfl | ⟨hadj, _⟩⟩
              · exact (hne rfl).elim
              · exact Fin.ext ((dirCycleDigraph_adj_iff (by omega) i j).mp hadj)
            · rintro rfl
              have hadj : (dirCycleDigraph q).adj i ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ :=
                (dirCycleDigraph_adj_iff (by omega) i _).mpr rfl
              exact ⟨fun hEq => by rw [hEq] at hadj; exact (dirCycleDigraph q).loopless i hadj,
                Or.inr ⟨hadj, hc⟩⟩
          rw [hset, Finset.sum_singleton, ite_eq_left hc]
        · have hset : relOffRow (fixedOrderRel q c) i = ∅ := by
            ext j
            simp only [mem_relOffRow, fixedOrderRel, Finset.notMem_empty, iff_false]
            rintro ⟨hne, rfl | ⟨_, hc'⟩⟩
            · exact hne rfl
            · exact hc hc'
          rw [hset, Finset.sum_empty, ite_eq_right hc]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, fixedOrderColor_card hq i, smul_eq_mul]
    rw [hdemand]
    by_cases hi : i.val < q
    · have hprod_set :
          relOffRow (orderedRelProd (fixedOrderRel q)) i =
            Finset.univ.filter fun j : Fin (q + 1) => i.val < j.val := by
        ext j
        simp only [mem_relOffRow, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [and_comm]
        exact fixedOrderProd_lt_q hq hi
      rw [hprod_set]
      have hsum_eq :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => i.val < j.val), fixedOrderWeight q j =
            ∑ m ∈ Finset.range (q - i.val), 2 ^ m := by
        refine Finset.sum_bij (fun j _ => q - j.val) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := (Finset.mem_filter.mp hj₁).2
          have := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          refine ⟨⟨q - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          have hj0 : j.val ≠ 0 := by omega
          simp [fixedOrderWeight, hj0]
      rw [hsum_eq, sum_pow_two_range]
      have hnxt_val : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hwnxt : fixedOrderWeight q nxt = 2 ^ (q - (i.val + 1)) := by
        simp [fixedOrderWeight, hnxt_val]
      rw [hwnxt]
      have hexp : q - i.val = (q - (i.val + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      have hpos : 1 ≤ 2 * 2 ^ (q - (i.val + 1)) := by
        have := @Nat.one_le_two_pow (q - (i.val + 1)); omega
      omega
    · have hiq : i = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (by dsimp only; omega)
      subst hiq
      have hprod_set :
          relOffRow (orderedRelProd (fixedOrderRel q)) ⟨q, Nat.lt_succ_self q⟩ =
            Finset.univ.filter fun j : Fin (q + 1) => j.val < q := by
        ext j
        simp only [mem_relOffRow, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [and_comm]
        exact fixedOrderProd_eq_q hq j
      rw [hprod_set]
      let z0 : Fin (q + 1) := ⟨0, by omega⟩
      have hz0_mem : z0 ∈ Finset.univ.filter fun j : Fin (q + 1) => j.val < q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [z0]; omega⟩
      rw [← Finset.add_sum_erase _ _ hz0_mem]
      have herase_sum :
          ∑ j ∈ (Finset.univ.filter fun j : Fin (q + 1) => j.val < q).erase z0,
              fixedOrderWeight q j =
            ∑ m ∈ Finset.range (q - 1), 2 ^ (m + 1) := by
        refine Finset.sum_bij (fun j _ => q - 1 - j.val) ?_ ?_ ?_ ?_
        · intro j hj
          have h1 := Finset.mem_erase.mp hj
          have hj0 : j.val ≠ 0 := fun h => h1.1 (Fin.ext h)
          have hjq := (Finset.mem_filter.mp h1.2).2
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁).2).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂).2).2
          exact Fin.ext (by omega)
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          refine ⟨⟨q - 1 - m, by omega⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩, by dsimp only; omega⟩
          · intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro j hj
          have h1 := Finset.mem_erase.mp hj
          have hj0 : j.val ≠ 0 := fun h => h1.1 (Fin.ext h)
          have hjq := (Finset.mem_filter.mp h1.2).2
          have hexp : q - j.val = (q - 1 - j.val) + 1 := by omega
          simp [fixedOrderWeight, hj0, hexp]
      rw [herase_sum]
      have hpow_shift : ∑ m ∈ Finset.range (q - 1), 2 ^ (m + 1) = 2 * (2 ^ (q - 1) - 1) := by
        have h1 : ∀ m, 2 ^ (m + 1) = 2 * 2 ^ m := fun m => pow_succ' 2 m
        simp_rw [h1, ← Finset.mul_sum, sum_pow_two_range]
      rw [hpow_shift]
      have hnxt0 : nxt.val = 0 := by dsimp [nxt]; exact Nat.mod_self (q + 1)
      have hwnxt : fixedOrderWeight q nxt = 2 ^ q - 1 := by simp [fixedOrderWeight, hnxt0]
      have hwz0 : fixedOrderWeight q z0 = 2 ^ q - 1 := by simp [fixedOrderWeight, z0]
      rw [hwnxt, hwz0]
      have hpow_q : 2 ^ q = 2 * 2 ^ (q - 1) := by
        have : q = (q - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hge1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
      omega

end FixedOrderObstruction

/-! ## Section 4: Common-Shell Hub-Lane Obstruction (Unbounded Ratio Collapse) -/

section CommonShellObstruction

/-- Hub-lane digraph on `Fin m × Fin (q - 1)` (`q ≥ 3, m ≥ 3`):
- hub `(i, 0)` sends to lane start `(j, 1)` for every `j ≠ i`;
- lane vertex `(i, a)` (`a ≥ 1`) advances along lane `i` to `(i, (a + 1) % (q - 1))`. -/
def hubLaneDigraph (q m : ℕ) (hq : 3 ≤ q) : Digraph (Fin m × Fin (q - 1)) where
  adj u v :=
    if u.2.val = 0 then u.1 ≠ v.1 ∧ v.2.val = 1
    else v.1 = u.1 ∧ v.2.val = (u.2.val + 1) % (q - 1)
  loopless u h := by
    by_cases h0 : u.2.val = 0
    · simp only [h0, ↓reduceIte] at h
      exact h.1 rfl
    · simp only [h0, ↓reduceIte] at h
      by_cases hlt : u.2.val + 1 < q - 1
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have heq : u.2.val + 1 = q - 1 := by omega
        rw [heq, Nat.mod_self] at h; omega

/-- Strictly positive hub-lane weights: lane starts (`a = 1`) have mass `1`, all other vertices
have mass `(m - 1)^2`. -/
def hubLaneWeight (q m : ℕ) : Fin m × Fin (q - 1) → ℝ :=
  fun u => if u.2.val = 1 then 1 else ((m - 1 : ℝ) ^ 2)

private lemma hubLane_walk_snd {q m : ℕ} (hq : 3 ≤ q) {k : ℕ} {u v : Fin m × Fin (q - 1)}
    (h : ReachIn (hubLaneDigraph q m hq) k u v) :
    v.2.val = (u.2.val + k) % (q - 1) := by
  induction k generalizing u with
  | zero =>
    change u = v at h
    subst h
    simpa using (Nat.mod_eq_of_lt u.2.2).symm
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    have hw2 : w.2.val = (u.2.val + 1) % (q - 1) := by
      dsimp [hubLaneDigraph] at huw
      split_ifs at huw with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        exact huw.2
      · exact huw.2
    rw [ih hwv, hw2, Nat.mod_add_mod, Nat.add_assoc, add_comm 1 k]

private lemma hubLane_walk_stay_lane {q m : ℕ} (hq : 3 ≤ q) {k : ℕ} {u v : Fin m × Fin (q - 1)}
    (h : ReachIn (hubLaneDigraph q m hq) k u v)
    (hu : 1 ≤ u.2.val) (hk : u.2.val + k ≤ q - 1) :
    v.1 = u.1 := by
  induction k generalizing u with
  | zero =>
    change u = v at h
    rw [h]
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    have hu0 : u.2.val ≠ 0 := by omega
    dsimp [hubLaneDigraph] at huw
    rw [ite_eq_right hu0] at huw
    rcases huw with ⟨hw1, hw2⟩
    cases k with
    | zero =>
      change w = v at hwv
      rw [← hwv, hw1]
    | succ k' =>
      have hlt : u.2.val + 1 < q - 1 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hw2
      rw [ih hwv (by omega) (by omega), hw1]

private lemma reachIn_cast_len {V : Type*} {G : Digraph V} {m₁ m₂ : ℕ} {u v : V}
    (hm : m₁ = m₂) (h : ReachIn G m₁ u v) : ReachIn G m₂ u v := hm ▸ h

private lemma hubLane_walk_eq_t_ne_fst {q m : ℕ} (hq : 3 ≤ q) {u v : Fin m × Fin (q - 1)}
    (h : ReachIn (hubLaneDigraph q m hq) (q - 1) u v) :
    v.1 ≠ u.1 := by
  by_cases hu0 : u.2.val = 0
  · obtain ⟨w, huw, hwv⟩ : ∃ w, (hubLaneDigraph q m hq).adj u w ∧
        ReachIn (hubLaneDigraph q m hq) (q - 2) w v :=
      reachIn_cast_len (by omega : q - 1 = (q - 2) + 1) h
    dsimp [hubLaneDigraph] at huw
    rw [ite_eq_left hu0] at huw
    have hv1 := hubLane_walk_stay_lane hq hwv (by omega) (by omega)
    rw [hv1]
    exact Ne.symm huw.1
  · let k₁ : ℕ := q - 1 - u.2.val
    let k₂ : ℕ := u.2.val - 1
    have hwalk_split : ∀ {a b : ℕ} {x z : Fin m × Fin (q - 1)},
        ReachIn (hubLaneDigraph q m hq) (a + b) x z →
        ∃ y, ReachIn (hubLaneDigraph q m hq) a x y ∧ ReachIn (hubLaneDigraph q m hq) b y z := by
      intro a b
      induction a with
      | zero => intro x z hx; exact ⟨x, rfl, by simpa using hx⟩
      | succ a ih =>
        intro x z hx
        rw [Nat.succ_add] at hx
        rcases hx with ⟨y₁, hxy, hyz⟩
        obtain ⟨y, hy1, hy2⟩ := ih hyz
        exact ⟨y, ⟨y₁, hxy, hy1⟩, hy2⟩
    have h' : ReachIn (hubLaneDigraph q m hq) (k₁ + (k₂ + 1)) u v :=
      reachIn_cast_len (by omega) h
    obtain ⟨hub, h1, h2⟩ := hwalk_split h'
    have hhub1 : hub.1 = u.1 := hubLane_walk_stay_lane hq h1 (by omega) (by omega)
    have hhub2 : hub.2.val = 0 := by
      have := hubLane_walk_snd hq h1
      have hsum : u.2.val + k₁ = q - 1 := by omega
      rw [hsum, Nat.mod_self] at this
      exact this
    rcases h2 with ⟨w, hhw, hwv⟩
    dsimp [hubLaneDigraph] at hhw
    rw [ite_eq_left hhub2] at hhw
    have hv1 := hubLane_walk_stay_lane hq hwv (by omega) (by omega)
    rw [hv1, ← hhub1]
    exact Ne.symm hhw.1

/-- The hub-lane digraph is `QFree` of order `2 * (q - 1) - 1` (hence `QFree` of order `q`). -/
theorem hubLaneDigraph_qFree {q m : ℕ} (hq : 3 ≤ q) :
    QFree (hubLaneDigraph q m hq) (2 * (q - 1) - 1) := by
  intro L hL1 hLmax ⟨u, hcyc⟩
  have hsnd := hubLane_walk_snd hq hcyc
  have hdvd : q - 1 ∣ L := by
    have h1 : (u.2.val + L) % (q - 1) = u.2.val % (q - 1) := by
      rw [← hsnd, Nat.mod_eq_of_lt u.2.2]
    have h2 : u.2.val + L ≡ u.2.val + 0 [MOD (q - 1)] := h1
    have h3 : L ≡ 0 [MOD (q - 1)] := Nat.ModEq.add_left_cancel' u.2.val h2
    exact Nat.dvd_of_mod_eq_zero h3
  rcases hdvd with ⟨c, rfl⟩
  have hc : c = 1 := by
    have hc_pos : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      subst this; simp at hL1
    have hc_lt2 : c < 2 := by
      by_contra hge2
      have : 2 * (q - 1) ≤ (q - 1) * c := by nlinarith
      omega
    omega
  subst hc
  rw [mul_one] at hcyc
  exact hubLane_walk_eq_t_ne_fst hq hcyc rfl

private lemma hubLane_walk_along_lane {q m : ℕ} (hq : 3 ≤ q) (i : Fin m)
    {a k : ℕ} (ha : 1 ≤ a) (ha_lt : a < q - 1) (hak : a + k ≤ q - 1) :
    ReachIn (hubLaneDigraph q m hq) k (i, ⟨a, ha_lt⟩)
      (i, ⟨(a + k) % (q - 1), Nat.mod_lt _ (by omega)⟩) := by
  induction k generalizing a with
  | zero =>
    change (i, (⟨a, ha_lt⟩ : Fin (q - 1))) = (i, ⟨(a + 0) % (q - 1), Nat.mod_lt _ (by omega)⟩)
    exact Prod.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt ha_lt]))
  | succ k ih =>
    by_cases hlt : a + 1 < q - 1
    · refine ⟨(i, ⟨a + 1, hlt⟩), ?_, ?_⟩
      · dsimp [hubLaneDigraph]
        have ha0 : ¬ a = 0 := by omega
        simp [ha0, Nat.mod_eq_of_lt hlt]
      · have hnext := ih (a := a + 1) (by omega) hlt (by omega)
        have hsum : a + 1 + k = a + (k + 1) := by omega
        simpa [hsum] using hnext
    · have hk0 : k = 0 := by omega
      subst hk0
      have ha1 : a + 1 = q - 1 := by omega
      refine ⟨(i, ⟨0, by omega⟩), ?_, ?_⟩
      · dsimp [hubLaneDigraph]
        have ha0 : ¬ a = 0 := by omega
        simp [ha0, ha1]
      · change (i, (⟨0, by omega⟩ : Fin (q - 1))) =
          (i, ⟨(a + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩)
        exact Prod.ext rfl (Fin.ext (by simp [ha1]))

/-- **Exact Hub-Lane Common-Shell Obstruction (§6.1):**
For every `q ≥ 3` and `m ≥ 3`, `hubLaneDigraph q m hq` is `QFree _ (2 * (q - 1) - 1)` (hence
`QFree _ q`), `hubLaneWeight q m` is strictly positive, and EVERY vertex `v` admits a distance
layer `j` with `2 ≤ j ≤ q` satisfying
`(m - 1 : ℝ) * w(L_j⁺(v)) = w(L_1⁺(v))` (ratio `1 / (m - 1)`). -/
theorem common_shell_ratio_exact {q m : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) :
    let D := hubLaneDigraph q m hq
    let w := hubLaneWeight q m
    QFree D (2 * (q - 1) - 1) ∧
    QFree D q ∧
    (∀ v, 0 < w v) ∧
    ∀ v, ∃ j : ℕ, 2 ≤ j ∧ j ≤ q ∧
      ((m : ℝ) - 1) * wSet w (outLayer D v j) = wSet w (outLayer D v 1) := by
  dsimp only
  let D := hubLaneDigraph q m hq
  let w := hubLaneWeight q m
  have hQ_big : QFree D (2 * (q - 1) - 1) := hubLaneDigraph_qFree hq
  have hQ_q : QFree D q := fun L hL1 hLq => hQ_big L hL1 (by omega)
  have hw_pos : ∀ v, 0 < w v := by
    intro v; unfold w hubLaneWeight
    split_ifs
    · exact zero_lt_one
    · have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact pow_pos hm1 2
  refine ⟨hQ_big, hQ_q, hw_pos, fun ⟨i, a⟩ => ?_⟩
  by_cases ha0 : a.val = 0
  · -- Hub vertex `(i, 0)`: layer 1 has weight `m - 1`, layer `q` is `{(i, 1)}` of weight `1`.
    refine ⟨q, by omega, le_rfl, ?_⟩
    have hL1 : outLayer D (i, a) 1 =
        (Finset.univ.erase i).image (fun j : Fin m => (j, (⟨1, by omega⟩ : Fin (q - 1)))) := by
      ext ⟨j, b⟩
      simp only [outLayer_one, Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      dsimp [D, hubLaneDigraph]
      rw [ite_eq_left ha0]
      constructor
      · rintro ⟨hij, hb1⟩
        exact ⟨j, Ne.symm hij, Prod.ext rfl (Fin.ext hb1.symm)⟩
      · rintro ⟨j', hj', hEq⟩
        have hj1 : j' = j := congrArg Prod.fst hEq
        have hb1 : (1 : ℕ) = b.val := congrArg (fun p => p.2.val) hEq
        exact ⟨Ne.symm (hj1 ▸ hj'), hb1.symm⟩
    have hLq : outLayer D (i, a) q = {(i, ⟨1, by omega⟩)} := by
      ext ⟨j, b⟩
      simp only [mem_outLayer, dirDist_eq_coe_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hwq, hmin⟩
        have hb1 : b.val = 1 := by
          have hs := hubLane_walk_snd hq hwq
          rw [ha0, zero_add] at hs
          have hmod : q % (q - 1) = 1 := by
            have h1 : q = (q - 1) + 1 := by omega
            calc q % (q - 1) = ((q - 1) + 1) % (q - 1) := by rw [← h1]
              _ = 1 % (q - 1) := Nat.add_mod_left (q - 1) 1
              _ = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hs, hmod]
        have hji : j = i := by
          by_contra hne
          have h1 : HasDirWalk D (i, a) (j, b) 1 := by
            rw [hasDirWalk_one_iff]
            dsimp [D, hubLaneDigraph]
            rw [ite_eq_left ha0]
            exact ⟨Ne.symm hne, hb1⟩
          exact hmin 1 (by omega) h1
        exact Prod.ext hji (Fin.ext hb1)
      · rintro hEq
        have hji : j = i := congrArg Prod.fst hEq
        have hb1 : b = ⟨1, by omega⟩ := congrArg Prod.snd hEq
        rw [hji, hb1]
        constructor
        · -- Construct a `q`-step walk `(i, 0) → (j₁, 1) ⇝ (j₁, 0) → (i, 1)` for `j₁ ≠ i`.
          have hex_j : ∃ j₁ : Fin m, j₁ ≠ i := by
            by_cases hi0 : i.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
          obtain ⟨j₁, hj₁⟩ := hex_j
          have hstep1 : D.adj (i, a) (j₁, ⟨1, by omega⟩) := by
            dsimp [D, hubLaneDigraph]; rw [ite_eq_left ha0]; exact ⟨Ne.symm hj₁, rfl⟩
          have hlane : ReachIn D (q - 2) (j₁, ⟨1, by omega⟩) (j₁, ⟨0, by omega⟩) := by
            have h := hubLane_walk_along_lane (m := m) hq j₁ (a := 1) (k := q - 2)
              (by omega) (by omega) (by omega)
            have hmod : (1 + (q - 2)) % (q - 1) = 0 := by
              have : 1 + (q - 2) = q - 1 := by omega
              rw [this, Nat.mod_self]
            simpa [hmod] using h
          have hstep2 : D.adj (j₁, ⟨0, by omega⟩) (i, ⟨1, by omega⟩) := by
            dsimp [D, hubLaneDigraph]; simp [hj₁]
          have hwalk : ReachIn D (1 + (q - 2) + 1) (i, a) (i, ⟨1, by omega⟩) :=
            reachIn_trans (reachIn_trans ((hasDirWalk_one_iff D _ _).mpr hstep1) hlane)
              ((hasDirWalk_one_iff D _ _).mpr hstep2)
          exact reachIn_cast_len (by omega) hwalk
        · intro k hkq hkwalk
          have hsnd := hubLane_walk_snd hq hkwalk
          rw [ha0, zero_add] at hsnd
          have hk1 : k = 1 := by
            by_cases hklt : k < q - 1
            · rw [Nat.mod_eq_of_lt hklt] at hsnd; exact hsnd.symm
            · have hkeq : k = q - 1 := by omega
              rw [hkeq, Nat.mod_self] at hsnd; dsimp only at hsnd; omega
          subst hk1
          have hadj := (hasDirWalk_one_iff D _ _).mp hkwalk
          dsimp [D, hubLaneDigraph] at hadj
          rw [ite_eq_left ha0] at hadj
          exact hadj.1 rfl
    have hwL1 : wSet w (outLayer D (i, a) 1) = (m : ℝ) - 1 := by
      unfold wSet
      rw [hL1, Finset.sum_image]
      · have hconst : ∀ j ∈ Finset.univ.erase i, w (j, (⟨1, by omega⟩ : Fin (q - 1))) = 1 :=
          fun _ _ => by simp [w, hubLaneWeight]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      · intro j₁ _ j₂ _ hEq; exact congrArg Prod.fst hEq
    have hwLq : wSet w (outLayer D (i, a) q) = 1 := by
      unfold wSet
      rw [hLq, Finset.sum_singleton]
      simp [w, hubLaneWeight]
    rw [hwL1, hwLq, mul_one]
  · -- Lane vertex `(i, a)` (`1 ≤ a < q - 1`): layer 1 has weight `(m - 1)^2`,
    -- layer `q - a` (`2 ≤ q - a ≤ q - 1`) is `{(j, 1) | j ≠ i}` of weight `m - 1`.
    refine ⟨q - a.val, by omega, by omega, ?_⟩
    let nxtSnd : Fin (q - 1) := ⟨(a.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩
    have hL1 : outLayer D (i, a) 1 = {(i, nxtSnd)} := by
      ext ⟨j, b⟩
      simp only [outLayer_one, Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
      dsimp [D, hubLaneDigraph]
      rw [ite_eq_right ha0]
      constructor
      · rintro ⟨hji, hb⟩
        exact Prod.ext hji (Fin.ext hb)
      · intro hEq
        exact ⟨congrArg Prod.fst hEq, congrArg (fun p => p.2.val) hEq⟩
    have hnxt_ne1 : nxtSnd.val ≠ 1 := by
      dsimp [nxtSnd]
      by_cases hlt : a.val + 1 < q - 1
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : a.val + 1 = q - 1 := by omega
        rw [heq, Nat.mod_self]; omega
    have hwL1 : wSet w (outLayer D (i, a) 1) = ((m : ℝ) - 1) ^ 2 := by
      unfold wSet
      rw [hL1, Finset.sum_singleton]
      simp [w, hubLaneWeight, hnxt_ne1]
    have hLj : outLayer D (i, a) (q - a.val) =
        (Finset.univ.erase i).image (fun j : Fin m => (j, (⟨1, by omega⟩ : Fin (q - 1)))) := by
      ext ⟨j, b⟩
      simp only [mem_outLayer, dirDist_eq_coe_iff, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hwj, hmin⟩
        have hb1 : b.val = 1 := by
          have hs := hubLane_walk_snd hq hwj
          have hsum : a.val + (q - a.val) = (q - 1) + 1 := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hs
          exact hs
        have hji : j ≠ i := by
          intro hEq
          subst hEq
          have hwj' : ReachIn D ((q - 1 - a.val) + 1) (j, a) (j, b) :=
            reachIn_cast_len (by omega) hwj
          rcases (hasDirWalk_succ_iff_snoc D (j, a) (j, b) (q - 1 - a.val)).mp hwj' with
            ⟨hub, h1, h2⟩
          have ha_lt : a.val < q - 1 := a.2
          have hhub1 : hub.1 = j := hubLane_walk_stay_lane hq h1 (by dsimp only; omega) (by dsimp only; omega)
          have hhub2 : hub.2.val = 0 := by
            have := hubLane_walk_snd hq h1
            have hsum : a.val + (q - 1 - a.val) = q - 1 := by omega
            rw [hsum, Nat.mod_self] at this
            exact this
          dsimp [D, hubLaneDigraph] at h2
          rw [ite_eq_left hhub2] at h2
          exact h2.1 hhub1
        exact ⟨j, hji, Prod.ext rfl (Fin.ext hb1.symm)⟩
      · rintro ⟨j', hj', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        constructor
        · have hlane : ReachIn D (q - 1 - a.val) (i, a) (i, ⟨0, by omega⟩) := by
            have h := hubLane_walk_along_lane (m := m) hq i (a := a.val) (k := q - 1 - a.val)
              (by omega) a.2 (by omega)
            have hmod : (a.val + (q - 1 - a.val)) % (q - 1) = 0 := by
              have : a.val + (q - 1 - a.val) = q - 1 := by omega
              rw [this, Nat.mod_self]
            simpa [hmod] using h
          have hstep : D.adj (i, ⟨0, by omega⟩) (j', ⟨1, by omega⟩) := by
            dsimp [D, hubLaneDigraph]; simp [Ne.symm hj']
          have hwalk := reachIn_trans hlane ((hasDirWalk_one_iff D _ _).mpr hstep)
          exact reachIn_cast_len (by omega) hwalk
        · intro k hk hkw
          have ha_lt : a.val < q - 1 := a.2
          have hstay := hubLane_walk_stay_lane hq hkw (by dsimp only; omega) (by dsimp only; omega)
          exact hj' hstay
    have hwLj : wSet w (outLayer D (i, a) (q - a.val)) = (m : ℝ) - 1 := by
      unfold wSet
      rw [hLj, Finset.sum_image]
      · have hconst : ∀ j ∈ Finset.univ.erase i, w (j, (⟨1, by omega⟩ : Fin (q - 1))) = 1 :=
          fun _ _ => by simp [w, hubLaneWeight]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      · intro j₁ _ j₂ _ hEq; exact congrArg Prod.fst hEq
    rw [hwL1, hwLj]
    ring

/-- **Common-Shell Witness Ratio Vanishes (§6.1):**
For every `q ≥ 3` and every `ε > 0`, there exists a finite nonempty `QFree D q` digraph with
strictly positive weights `w` such that EVERY vertex `v` has some layer `j ∈ {2, ..., q}` with
`w(L_j⁺(v)) < ε * w(L_1⁺(v))`. -/
theorem common_shell_ratio_vanishes {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (D : Digraph V) (w : V → ℝ),
      QFree D q ∧ (∀ v, 0 < w v) ∧
      ∀ v, ∃ j : ℕ, 2 ≤ j ∧ j ≤ q ∧
        wSet w (outLayer D v j) < ε * wSet w (outLayer D v 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let m : ℕ := max 3 (k + 2)
  have hm : 3 ≤ m := le_max_left 3 (k + 2)
  have hm_gt : 1 / ε < (m : ℝ) - 1 := by
    have hk_le : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast le_max_right 3 (k + 2)
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hne : Nonempty (Fin m × Fin (q - 1)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨_, hQ, hw_pos, hratio⟩ := common_shell_ratio_exact hq hm
  refine ⟨Fin m × Fin (q - 1), inferInstance, inferInstance, hne,
    hubLaneDigraph q m hq, hubLaneWeight q m, hQ, hw_pos, fun v => ?_⟩
  obtain ⟨j, hj2, hjq, heq⟩ := hratio v
  refine ⟨j, hj2, hjq, ?_⟩
  have hL1_pos : 0 < wSet (hubLaneWeight q m) (outLayer (hubLaneDigraph q m hq) v 1) := by
    have hnonempty : (outLayer (hubLaneDigraph q m hq) v 1).Nonempty := by
      rw [outLayer_one]
      rcases v with ⟨i, a⟩
      by_cases ha0 : a.val = 0
      · let j₁ : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hji : i ≠ j₁ := by
          dsimp only [j₁]; split_ifs with h
          · intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
          · intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
        refine ⟨(j₁, ⟨1, by omega⟩), ?_⟩
        simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
        dsimp [hubLaneDigraph]; rw [ite_eq_left ha0]; exact ⟨hji, rfl⟩
      · refine ⟨(i, ⟨(a.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩), ?_⟩
        simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
        dsimp [hubLaneDigraph]; rw [ite_eq_right ha0]; exact ⟨rfl, rfl⟩
    exact Finset.sum_pos (fun u _ => hw_pos u) hnonempty
  have hinv : 1 < ε * ((m : ℝ) - 1) := by
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hlt : wSet (hubLaneWeight q m) (outLayer (hubLaneDigraph q m hq) v 1) <
      ε * ((m : ℝ) - 1) * wSet (hubLaneWeight q m) (outLayer (hubLaneDigraph q m hq) v 1) := by
    nlinarith
  have hpos_L : 0 < wSet (hubLaneWeight q m) (outLayer (hubLaneDigraph q m hq) v j) := by
    nlinarith
  nlinarith

end CommonShellObstruction

end DATG.Core.RelationTransversals
