/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality

/-!
# DATG.Core.MapContraction — Edge Contraction, Exact Deletion–Contraction Duality & Genus Preservation on Combinatorial Maps

Pure, maximum-generality finite combinatorial-map edge-contraction engine built directly on top of
`DATG.Core.PlanarDuality.CombMap` and `OrientedCombMap` — zero problem-specific specializations:

1. **Combinatorial-Map Edge Contraction (`contractEdge`) & Exact Deletion–Contraction Duality (`Section 1`):**
   - Contracts an arbitrary edge `{d₀, M.α d₀}` of `M : CombMap D` on the surviving dart subtype
     `{d : D // d ≠ d₀ ∧ d ≠ M.α d₀}` via permutation-cycle surgery
     `σ' := spliceOutPair (M.σ * Equiv.swap d₀ (M.α d₀)) (M.α_ne d₀).symm`.
   - Exact face-permutation identity `contractEdge_φ`:
     `(contractEdge M d₀).φ = spliceOutPair M.φ (M.α_ne d₀).symm`.
   - Exact two-way deletion–contraction duality as literal `CombMap` equalities:
     * `contractEdge_dualMap`: `(contractEdge M d₀).dualMap = M.dualMap.deleteEdge d₀`,
     * `deleteEdge_dualMap`: `(M.deleteEdge d₀).dualMap = contractEdge M.dualMap d₀`.

2. **Universal Edge-Contraction Genus Monotonicity & Planarity Heredity (`Section 2`):**
   - `contractEdge_numEdges`: `(contractEdge M d₀).numEdges + 1 = M.numEdges` (`E' = E - 1`).
   - `contractEdge_faceOf_eq_iff`: exact face-orbit correspondence on surviving darts.
   - `contractEdge_genus_step`: `2 * C - χ ∈ {2 * C' - χ', 2 * C' - χ' + 2}`.
   - `contractEdge_genus_le`: `(contractEdge M d₀).genus ≤ M.genus` (valid for ALL edges).
   - `planar_contractEdge_isPlanar`: contracting ANY edge of a planar `CombMap` yields a planar
     `CombMap`.

3. **Exact Non-Loop Edge-Contraction Invariants & Vertex-Orbit Merging (`Section 3`):**
   - For every non-isolated non-loop edge (`IsNonLoop M d₀` and `¬ IsIsolatedEdge M d₀`):
     * `contractEdge_numVertices`: `(contractEdge M d₀).numVertices + 1 = M.numVertices` (`V' = V - 1`),
     * `contractEdge_numFaces`: `(contractEdge M d₀).numFaces = M.numFaces` (`F' = F`),
     * `contractEdge_numComps`: `(contractEdge M d₀).numComps = M.numComps` (`C' = C`),
     * `contractEdge_eulerChar`: `(contractEdge M d₀).eulerChar = M.eulerChar`.
   - Exact isolated-edge drops (`V' + 2 = V`, `E' + 1 = E`, `F' + 1 = F`, `C' + 1 = C`, `χ' + 2 = χ`).
   - For EVERY non-loop edge (isolated or non-isolated):
     * `contractEdge_genus_eq`: `(contractEdge M d₀).genus = M.genus` (exact genus preservation!),
     * `contractEdge_isPlanar_iff`: `(contractEdge M d₀).IsPlanarMap ↔ M.IsPlanarMap`,
     * `contractEdge_vertOf_eq_iff`: exact vertex-orbit merging law on surviving darts.

4. **Oriented Combinatorial-Map Contraction (`Section 4`):**
   - `contractEdgeOriented` and `deleteEdgeOriented`, preserving `dir` on surviving darts, with
     exact duality `(contractEdgeOriented M d₀).dualOrientedMap = deleteEdgeOriented M.dualOrientedMap d₀`
     and full genus / planarity inheritance.
-/

namespace DATG.Core.MapContraction

open scoped Classical
open DATG.Core.PlanarDuality

/-! ## Section 1: Edge Contraction & Exact Deletion–Contraction Duality -/

section ContractionDef

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Non-loop edge predicate: the two opposite darts `d₀` and `M.α d₀` belong to distinct vertices. -/
def IsNonLoop (M : CombMap D) (d₀ : D) : Prop :=
  M.vertOf d₀ ≠ M.vertOf (M.α d₀)

/-- Isolated-edge predicate: both darts `d₀` and `M.α d₀` are fixed points of `M.σ` (an edge whose
endpoints both have degree `1`, forming an isolated two-dart connected component). -/
def IsIsolatedEdge (M : CombMap D) (d₀ : D) : Prop :=
  M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀

lemma isNonLoop_iff_not_sameCycle (M : CombMap D) (d₀ : D) :
    IsNonLoop M d₀ ↔ ¬ M.σ.SameCycle d₀ (M.α d₀) := by
  unfold IsNonLoop CombMap.vertOf
  exact not_congr orbitOf_eq_iff

lemma isNonLoop_α (M : CombMap D) {d₀ : D} (h : IsNonLoop M d₀) :
    IsNonLoop M (M.α d₀) := by
  unfold IsNonLoop at h ⊢
  rw [M.α_invol]
  exact h.symm

lemma isNonLoop_of_isIsolatedEdge (M : CombMap D) {d₀ : D} (h : IsIsolatedEdge M d₀) :
    IsNonLoop M d₀ := by
  rw [isNonLoop_iff_not_sameCycle]
  intro hsc
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ d₀ (M.α d₀)).mp hsc
  have hpow : ∀ k : ℕ, (M.σ ^ k) d₀ = d₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h.1]
  exact (M.α_ne d₀).symm ((hpow n).symm.trans hn)

/-- Contract the edge `{d₀, M.α d₀}` of a combinatorial map `M` via exact permutation surgery:
the involution `α` restricts to surviving darts and the vertex rotation splices `{d₀, M.α d₀}` out
of `M.σ * Equiv.swap d₀ (M.α d₀)`. -/
def contractEdge (M : CombMap D) (d₀ : D) : CombMap {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} where
  α := (M.deleteEdge d₀).α
  σ := spliceOutPair (M.σ * Equiv.swap d₀ (M.α d₀)) (M.α_ne d₀).symm
  α_invol := (M.deleteEdge d₀).α_invol
  α_ne := (M.deleteEdge d₀).α_ne

@[simp]
lemma contractEdge_α_val (M : CombMap D) (d₀ : D) (x : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    ((contractEdge M d₀).α x).1 = M.α x.1 := rfl

lemma contractEdge_σ (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).σ =
      spliceOutPair (M.σ * Equiv.swap d₀ (M.α d₀)) (M.α_ne d₀).symm := rfl

/-- **Exact Face-Permutation Identity for `contractEdge`:**
`(contractEdge M d₀).φ = spliceOutPair M.φ (M.α_ne d₀).symm`. -/
theorem contractEdge_φ (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).φ = spliceOutPair M.φ (M.α_ne d₀).symm := by
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  let τ : Equiv.Perm D := M.σ * Equiv.swap d₀ d₁
  have hτ_inv : τ⁻¹ = Equiv.swap d₀ d₁ * M.σ⁻¹ := by
    ext z
    simp [τ, Equiv.Perm.mul_apply]
  have hτ_inv_d0 : τ⁻¹ d₀ = Equiv.swap d₀ d₁ (M.φ d₁) := by
    rw [hτ_inv, Equiv.Perm.mul_apply, CombMap.φ_apply, show M.α d₁ = d₀ from M.α_invol d₀]
  have hτ_inv_d1 : τ⁻¹ d₁ = Equiv.swap d₀ d₁ (M.φ d₀) := by
    rw [hτ_inv, Equiv.Perm.mul_apply, CombMap.φ_apply]
  have hτ_inv_α : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
      τ⁻¹ (M.α x.1) = Equiv.swap d₀ d₁ (M.φ x.1) := fun x => by
    rw [hτ_inv, Equiv.Perm.mul_apply, CombMap.φ_apply]
  ext x
  change ((spliceOutPair τ hne)⁻¹ ((contractEdge M d₀).α x)).1 =
    (spliceOutPair M.φ hne x).1
  rw [spliceOutPair_inv, spliceOutPair_apply_val, spliceOutPair_apply_val]
  change (if τ⁻¹ (M.α x.1) = d₀ then
      if τ⁻¹ d₀ = d₁ then τ⁻¹ d₁ else τ⁻¹ d₀
    else if τ⁻¹ (M.α x.1) = d₁ then
      if τ⁻¹ d₁ = d₀ then τ⁻¹ d₀ else τ⁻¹ d₁
    else τ⁻¹ (M.α x.1)) =
    (if M.φ x.1 = d₀ then
      if M.φ d₀ = d₁ then M.φ d₁ else M.φ d₀
    else if M.φ x.1 = d₁ then
      if M.φ d₁ = d₀ then M.φ d₀ else M.φ d₁
    else M.φ x.1)
  rw [hτ_inv_α x, hτ_inv_d0, hτ_inv_d1]
  have haux : ∀ (u v w : D),
      (u = d₀ → v ≠ d₀) → (u = d₀ → v = d₁ → w ≠ d₀ ∧ w ≠ d₁) →
      (u = d₁ → w ≠ d₁) → (u = d₁ → w = d₀ → v ≠ d₀ ∧ v ≠ d₁) →
      (if Equiv.swap d₀ d₁ u = d₀ then
        if Equiv.swap d₀ d₁ w = d₁ then Equiv.swap d₀ d₁ v else Equiv.swap d₀ d₁ w
      else if Equiv.swap d₀ d₁ u = d₁ then
        if Equiv.swap d₀ d₁ v = d₀ then Equiv.swap d₀ d₁ w else Equiv.swap d₀ d₁ v
      else Equiv.swap d₀ d₁ u) =
      (if u = d₀ then
        if v = d₁ then w else v
      else if u = d₁ then
        if w = d₀ then v else w
      else u) := by
    intro u v w hv0 hvw hw1 hwv
    by_cases hu0 : u = d₀
    · rw [hu0, Equiv.swap_apply_left, ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left rfl]
      have hv_ne0 : v ≠ d₀ := hv0 hu0
      by_cases hv1 : v = d₁
      · obtain ⟨hw_ne0, hw_ne1⟩ := hvw hu0 hv1
        rw [hv1, Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_left rfl,
          Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_ne1]
      · rw [Equiv.swap_apply_of_ne_of_ne hv_ne0 hv1, ite_eq_right hv_ne0, ite_eq_right hv1]
    · by_cases hu1 : u = d₁
      · rw [hu1, Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
        have hw_ne1 : w ≠ d₁ := hw1 hu1
        by_cases hw0 : w = d₀
        · obtain ⟨hv_ne0, hv_ne1⟩ := hwv hu1 hw0
          rw [hw0, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_left rfl,
            Equiv.swap_apply_of_ne_of_ne hv_ne0 hv_ne1]
        · rw [Equiv.swap_apply_of_ne_of_ne hw0 hw_ne1, ite_eq_right hw_ne1, ite_eq_right hw0]
      · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1, ite_eq_right hu0, ite_eq_right hu1,
          ite_eq_right hu0, ite_eq_right hu1]
  exact haux (M.φ x.1) (M.φ d₀) (M.φ d₁)
    (fun hx0 h => x.2.1 (M.φ.injective (hx0.trans h.symm)))
    (fun hx0 h01 => ⟨fun h => x.2.2 (M.φ.injective (hx0.trans h.symm)),
                     fun h => hne (M.φ.injective (h01.trans h.symm))⟩)
    (fun hx1 h => x.2.2 (M.φ.injective (hx1.trans h.symm)))
    (fun hx1 h10 => ⟨fun h => hne.symm (M.φ.injective (h10.trans h.symm)),
                     fun h => x.2.1 (M.φ.injective (hx1.trans h.symm))⟩)

/-- **Exact Deletion–Contraction Duality (Primal Contraction = Dual Deletion):**
for EVERY finite combinatorial map `M` and EVERY dart `d₀ : D`,
`(contractEdge M d₀).dualMap = M.dualMap.deleteEdge d₀`. -/
theorem contractEdge_dualMap (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).dualMap = M.dualMap.deleteEdge d₀ := by
  cases M with
  | mk α σ hinv hne =>
    unfold CombMap.dualMap CombMap.deleteEdge
    congr 1
    exact contractEdge_φ ⟨α, σ, hinv, hne⟩ d₀

/-- **Exact Deletion–Contraction Duality (Primal Deletion = Dual Contraction):**
for EVERY finite combinatorial map `M` and EVERY dart `d₀ : D`,
`(M.deleteEdge d₀).dualMap = contractEdge M.dualMap d₀`. -/
theorem deleteEdge_dualMap (M : CombMap D) (d₀ : D) :
    (M.deleteEdge d₀).dualMap = contractEdge M.dualMap d₀ := by
  cases M with
  | mk α σ hinv hne =>
    unfold CombMap.dualMap contractEdge
    congr 1
    exact CombMap.deleteEdge_φ ⟨α, σ, hinv, hne⟩ d₀

end ContractionDef

/-! ## Section 2: Universal Edge-Contraction Invariants, Genus Monotonicity & Planarity Heredity -/

section UniversalContraction

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma contractEdge_card (M : CombMap D) (d₀ : D) :
    Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} + 2 = Fintype.card D :=
  M.deleteEdge_card d₀

/-- Contracting any edge decreases the number of edges by exactly `1`: `E' + 1 = E`. -/
theorem contractEdge_numEdges (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).numEdges + 1 = M.numEdges := by
  rw [← (contractEdge M d₀).dualMap_numEdges_eq, contractEdge_dualMap, ← M.dualMap_numEdges_eq]
  exact M.dualMap.deleteEdge_numEdges d₀

/-- Exact subtraction form of `contractEdge_numEdges`: `E' = E - 1`. -/
theorem contractEdge_numEdges_eq_sub (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).numEdges = M.numEdges - 1 := by
  have h := contractEdge_numEdges M d₀
  omega

/-- Surviving darts lie on the same face after contracting `{d₀, M.α d₀}` iff they lay on the same
face in `M`. -/
theorem contractEdge_faceOf_eq_iff (M : CombMap D) (d₀ : D)
    (x y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    (contractEdge M d₀).faceOf x = (contractEdge M d₀).faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
  simp only [CombMap.faceOf, orbitOf_eq_iff, contractEdge_φ]
  exact spliceOutPair_sameCycle_iff M.φ (M.α_ne d₀).symm x y

/-- **Exact `contractEdge` Genus-Drop Step (All Edges, Loop or Non-Loop):**
`2 * C(M) - χ(M) ∈ {2 * C(M / e) - χ(M / e), 2 * C(M / e) - χ(M / e) + 2}`. -/
theorem contractEdge_genus_step (M : CombMap D) (d₀ : D) :
    let M' := contractEdge M d₀
    let g2 := 2 * (M.numComps : ℤ) - M.eulerChar
    let g2' := 2 * (M'.numComps : ℤ) - M'.eulerChar
    g2 = g2' ∨ g2 = g2' + 2 := by
  intro M' g2 g2'
  have hdual := M.dualMap.deleteEdge_genus_step d₀
  dsimp only at hdual
  have hC1 : M.dualMap.numComps = M.numComps := M.dualMap_numComps_eq
  have hE1 : M.dualMap.eulerChar = M.eulerChar := M.dualMap_eulerChar_eq
  have hC2 : (M.dualMap.deleteEdge d₀).numComps = (contractEdge M d₀).numComps := by
    rw [← contractEdge_dualMap M d₀]
    exact (contractEdge M d₀).dualMap_numComps_eq
  have hE2 : (M.dualMap.deleteEdge d₀).eulerChar = (contractEdge M d₀).eulerChar := by
    rw [← contractEdge_dualMap M d₀]
    exact (contractEdge M d₀).dualMap_eulerChar_eq
  rw [hC1, hE1, hC2, hE2] at hdual
  exact hdual

/-- **Universal Genus Monotonicity under Edge Contraction:**
for EVERY combinatorial map `M` and EVERY edge `{d₀, M.α d₀}`,
`genus (contractEdge M d₀) ≤ genus M`. -/
theorem contractEdge_genus_le (M : CombMap D) (d₀ : D) :
    (contractEdge M d₀).genus ≤ M.genus := by
  have heul := M.euler_poincare_formula
  have heul' := (contractEdge M d₀).euler_poincare_formula
  rcases contractEdge_genus_step M d₀ with h | h <;> omega

/-- **Planarity Heredity under Edge Contraction:**
contracting ANY edge of a planar combinatorial map yields a planar combinatorial map. -/
theorem planar_contractEdge_isPlanar {M : CombMap D} (hP : M.IsPlanarMap) (d₀ : D) :
    (contractEdge M d₀).IsPlanarMap := by
  rw [← CombMap.dualMap_isPlanar_iff, contractEdge_dualMap]
  exact CombMap.isPlanarMap_deleteEdge ((CombMap.dualMap_isPlanar_iff M).mpr hP) d₀

end UniversalContraction

/-! ## Section 3: Exact Non-Loop Contraction Invariants & Vertex-Orbit Merging -/

section NonLoopContraction

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper translating `M.φ` fixed points and 2-cycles on `{d₀, M.α d₀}` into `M.σ`. -/
private lemma phi_fixed_and_twoCycle_iff (M : CombMap D) (d₀ : D) :
    (M.φ d₀ = d₀ ↔ M.σ d₀ = M.α d₀) ∧
    (M.φ (M.α d₀) = M.α d₀ ↔ M.σ (M.α d₀) = d₀) ∧
    ((M.φ d₀ = M.α d₀ ∧ M.φ (M.α d₀) = d₀) ↔ IsIsolatedEdge M d₀) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h
    · have := congrArg M.σ h
      simpa [CombMap.φ_apply] using this.symm
    · rw [CombMap.φ_apply]
      exact M.σ.injective (by simpa using h.symm)
  · constructor <;> intro h
    · have := congrArg M.σ h
      simpa [CombMap.φ_apply, M.α_invol] using this.symm
    · rw [CombMap.φ_apply, M.α_invol]
      exact M.σ.injective (by simpa using h.symm)
  · unfold IsIsolatedEdge
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · have := congrArg M.σ h2
        simpa [CombMap.φ_apply, M.α_invol] using this.symm
      · have := congrArg M.σ h1
        simpa [CombMap.φ_apply] using this.symm
    · refine ⟨?_, ?_⟩
      · rw [CombMap.φ_apply]
        exact M.σ.injective (by simpa using h2.symm)
      · rw [CombMap.φ_apply, M.α_invol]
        exact M.σ.injective (by simpa using h1.symm)

/-- For every non-loop edge `d₀`, `M.φ` has neither `d₀` nor `M.α d₀` as a fixed point. -/
private lemma phi_ne_self_of_nonLoop {M : CombMap D} {d₀ : D} (hnl : IsNonLoop M d₀) :
    M.φ d₀ ≠ d₀ ∧ M.φ (M.α d₀) ≠ M.α d₀ := by
  rw [isNonLoop_iff_not_sameCycle] at hnl
  have ⟨h0, h1, _⟩ := phi_fixed_and_twoCycle_iff M d₀
  refine ⟨fun h => hnl ?_, fun h => hnl ?_⟩
  · exact (h0.mp h) ▸ sameCycle_apply M.σ d₀
  · exact ((h1.mp h) ▸ sameCycle_apply M.σ (M.α d₀)).symm

/-- Exact vertex-count drop for a non-isolated non-loop edge: `V' + 1 = V`. -/
theorem contractEdge_numVertices {M : CombMap D} {d₀ : D}
    (hnl : IsNonLoop M d₀) (hniso : ¬ IsIsolatedEdge M d₀) :
    (contractEdge M d₀).numVertices + 1 = M.numVertices := by
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hnotsc : ¬ M.σ.SameCycle d₀ d₁ := (isNonLoop_iff_not_sameCycle M d₀).mp hnl
  let τ : Equiv.Perm D := M.σ * Equiv.swap d₀ d₁
  have hτ_d0 : τ d₀ = M.σ d₁ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ_d1 : τ d₁ = M.σ d₀ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ_ne0 : τ d₀ ≠ d₀ := by
    rw [hτ_d0]
    intro h
    exact hnotsc (h ▸ sameCycle_apply M.σ d₁).symm
  have hτ_ne1 : τ d₁ ≠ d₁ := by
    rw [hτ_d1]
    intro h
    exact hnotsc (h ▸ sameCycle_apply M.σ d₀)
  have hτ_no2 : ¬ (τ d₀ = d₁ ∧ τ d₁ = d₀) := by
    rw [hτ_d0, hτ_d1]
    rintro ⟨h1, h0⟩
    exact hniso ⟨h0, h1⟩
  have hswap := numOrbits_mul_swap M.σ hne
  have hsplice := numOrbits_spliceOutPair τ hne
  simp only [hnotsc, ite_false] at hswap
  simp only [hτ_ne0, hτ_ne1, hτ_no2, and_false, false_and, or_self, ite_false] at hsplice
  change (numOrbits τ : ℤ) = (numOrbits M.σ : ℤ) + -1 at hswap
  change numOrbits (spliceOutPair τ hne) + 1 = numOrbits M.σ
  omega

/-- Exact subtraction form of `contractEdge_numVertices`: `V' = V - 1`. -/
theorem contractEdge_numVertices_eq_sub {M : CombMap D} {d₀ : D}
    (hnl : IsNonLoop M d₀) (hniso : ¬ IsIsolatedEdge M d₀) :
    (contractEdge M d₀).numVertices = M.numVertices - 1 := by
  have h := contractEdge_numVertices hnl hniso
  omega

/-- Exact face-count invariance for a non-isolated non-loop edge: `F' = F` (unconditionally,
whether or not `d₀` and `M.α d₀` share a face!). -/
theorem contractEdge_numFaces {M : CombMap D} {d₀ : D}
    (hnl : IsNonLoop M d₀) (hniso : ¬ IsIsolatedEdge M d₀) :
    (contractEdge M d₀).numFaces = M.numFaces := by
  have hne : d₀ ≠ M.α d₀ := (M.α_ne d₀).symm
  have ⟨hφ0, hφ1⟩ := phi_ne_self_of_nonLoop hnl
  have hφ2 : ¬ (M.φ d₀ = M.α d₀ ∧ M.φ (M.α d₀) = d₀) := by
    rw [(phi_fixed_and_twoCycle_iff M d₀).2.2]
    exact hniso
  have hsplice := numOrbits_spliceOutPair M.φ hne
  simp only [hφ0, hφ1, hφ2, and_false, false_and, or_self, ite_false] at hsplice
  have hF' : (contractEdge M d₀).numFaces = numOrbits (spliceOutPair M.φ hne) := by
    unfold CombMap.numFaces
    rw [contractEdge_φ]
  change (contractEdge M d₀).numFaces = numOrbits M.φ
  omega

/-- Exact connected-component invariance for a non-isolated non-loop edge: `C' = C`. -/
theorem contractEdge_numComps {M : CombMap D} {d₀ : D}
    (hnl : IsNonLoop M d₀) (hniso : ¬ IsIsolatedEdge M d₀) :
    (contractEdge M d₀).numComps = M.numComps := by
  have ⟨hφ0, hφ1⟩ := phi_ne_self_of_nonLoop hnl
  have hφ2 : ¬ (M.φ d₀ = M.α d₀ ∧ M.φ (M.α d₀) = d₀) := by
    rw [(phi_fixed_and_twoCycle_iff M d₀).2.2]
    exact hniso
  have hnot_dual_φ : ¬ M.dualMap.φ.SameCycle d₀ (M.α d₀) := by
    rw [M.dualMap_φ]
    intro hsc
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow (M.α * M.σ * M.α) d₀ (M.α d₀)).mp hsc
    have hpow : ∀ k : ℕ, ((M.α * M.σ * M.α) ^ k) d₀ = M.α ((M.σ ^ k) (M.α d₀)) := fun k => by
      induction k with
      | zero => simp [M.α_invol]
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        simp [Equiv.Perm.mul_apply, M.α_invol]
    rw [hpow n] at hn
    have hσ_eq : (M.σ ^ n) (M.α d₀) = d₀ := by
      have := congrArg M.α hn
      simpa [M.α_invol] using this
    exact (isNonLoop_iff_not_sameCycle M d₀).mp hnl
      ((sameCycle_iff_exists_nat_pow M.σ (M.α d₀) d₀).mpr ⟨n, hσ_eq⟩).symm
  have hdich := M.dualMap.deleteEdge_nondeg_dichotomy d₀ hφ0 hφ1 hφ2
  rcases hdich with hc0 | ⟨_, hφ_sc, _⟩
  · have hC1 : M.dualMap.numComps = M.numComps := M.dualMap_numComps_eq
    have hC2 : (M.dualMap.deleteEdge d₀).numComps = (contractEdge M d₀).numComps := by
      rw [← contractEdge_dualMap M d₀]
      exact (contractEdge M d₀).dualMap_numComps_eq
    rw [hC1, hC2] at hc0
    omega
  · exact (hnot_dual_φ hφ_sc).elim

/-- Exact Euler-characteristic invariance for every non-isolated non-loop edge: `χ' = χ`. -/
theorem contractEdge_eulerChar {M : CombMap D} {d₀ : D}
    (hnl : IsNonLoop M d₀) (hniso : ¬ IsIsolatedEdge M d₀) :
    (contractEdge M d₀).eulerChar = M.eulerChar := by
  unfold CombMap.eulerChar
  have hV := contractEdge_numVertices hnl hniso
  have hE := contractEdge_numEdges M d₀
  have hF := contractEdge_numFaces hnl hniso
  omega

/-- Exact invariants when contracting an isolated edge (`M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀`):
the two-dart component disappears (`V' + 2 = V`, `E' + 1 = E`, `F' + 1 = F`, `C' + 1 = C`,
`χ' + 2 = χ`, and `genus' = genus`). -/
theorem contractEdge_isolated_invariants {M : CombMap D} {d₀ : D} (hiso : IsIsolatedEdge M d₀) :
    (contractEdge M d₀).numVertices + 2 = M.numVertices ∧
    (contractEdge M d₀).numEdges + 1 = M.numEdges ∧
    (contractEdge M d₀).numFaces + 1 = M.numFaces ∧
    (contractEdge M d₀).numComps + 1 = M.numComps ∧
    (contractEdge M d₀).eulerChar + 2 = M.eulerChar ∧
    (contractEdge M d₀).genus = M.genus := by
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hnl : IsNonLoop M d₀ := isNonLoop_of_isIsolatedEdge M hiso
  have hnotsc : ¬ M.σ.SameCycle d₀ d₁ := (isNonLoop_iff_not_sameCycle M d₀).mp hnl
  let τ : Equiv.Perm D := M.σ * Equiv.swap d₀ d₁
  have hτ_d0 : τ d₀ = d₁ := by
    change M.σ (Equiv.swap d₀ d₁ d₀) = d₁
    rw [Equiv.swap_apply_left]
    exact hiso.2
  have hτ_d1 : τ d₁ = d₀ := by
    change M.σ (Equiv.swap d₀ d₁ d₁) = d₀
    rw [Equiv.swap_apply_right]
    exact hiso.1
  have hV : (contractEdge M d₀).numVertices + 2 = M.numVertices := by
    have hswap := numOrbits_mul_swap M.σ hne
    have hsplice := numOrbits_spliceOutPair τ hne
    simp only [hnotsc, ite_false] at hswap
    simp only [hτ_d0, hτ_d1, hne, hne.symm, and_self, and_false, false_and, or_true,
      ite_false, ite_true] at hsplice
    change (numOrbits τ : ℤ) = (numOrbits M.σ : ℤ) + -1 at hswap
    change numOrbits (spliceOutPair τ hne) + 2 = numOrbits M.σ
    omega
  have hE : (contractEdge M d₀).numEdges + 1 = M.numEdges := contractEdge_numEdges M d₀
  have hφ_swap : M.φ d₀ = d₁ ∧ M.φ d₁ = d₀ := (phi_fixed_and_twoCycle_iff M d₀).2.2.mpr hiso
  have hF : (contractEdge M d₀).numFaces + 1 = M.numFaces := by
    have hsplice := numOrbits_spliceOutPair M.φ hne
    simp only [hφ_swap.1, hφ_swap.2, hne, hne.symm, and_self, and_false, false_and, or_true,
      ite_false, ite_true] at hsplice
    have hF' : (contractEdge M d₀).numFaces = numOrbits (spliceOutPair M.φ hne) := by
      unfold CombMap.numFaces; rw [contractEdge_φ]
    change (contractEdge M d₀).numFaces + 1 = numOrbits M.φ
    omega
  have hC : (contractEdge M d₀).numComps + 1 = M.numComps := by
    -- In `M.dualMap`, `σ* = M.φ` swaps `d₀` and `d₁`, so `{d₀, d₁}` is an isolated loop in `M*`!
    -- Deleting it drops `numComps` by `1` via `deleteEdge_genus_step`? Better: compute directly!
    have hstep := M.dualMap.deleteEdge_genus_step d₀
    rw [← contractEdge_dualMap M d₀] at hstep
    -- First compute `χ' + 2 = χ` directly from `hV`, `hE`, `hF`!
    have hχ : (contractEdge M d₀).eulerChar + 2 = M.eulerChar := by
      unfold CombMap.eulerChar; omega
    -- Wait: we also need `C' + 1 = C` directly without relying on `hstep` alone!
    -- Show `M.compRel d₀ z ↔ z = d₀ ∨ z = d₁` and biject `M'.Comp ≃ {c : M.Comp // c ≠ M.compOf d₀}`!
    have hcomp_iso : ∀ z : D, M.compRel d₀ z → z = d₀ ∨ z = d₁ := by
      intro z hz
      exact (CombMap.compRel_invariant (P := fun x => x = d₀ ∨ x = d₁)
        (fun x => by
          constructor
          · rintro (rfl | rfl); exact Or.inl hiso.1; exact Or.inr hiso.2
          · rintro (h | h)
            · left; exact M.σ.injective (h.trans hiso.1.symm)
            · right; exact M.σ.injective (h.trans hiso.2.symm))
        (fun x => by
          constructor
          · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_invol d₀)
          · rintro (h | h)
            · right; simpa [d₁, M.α_invol] using congrArg M.α h
            · left; exact M.α.injective h)
        hz).mp (Or.inl rfl)
    -- On surviving darts `x : D'`, `(contractEdge M d₀).σ x = M.σ x` because `M.σ` fixes `d₀, d₁`!
    have hσ_agree : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, ((contractEdge M d₀).σ x).1 = M.σ x.1 := by
      intro x
      change (spliceOutPair τ hne x).1 = M.σ x.1
      rw [spliceOutPair_apply_val]
      have hτx : τ x.1 = M.σ x.1 := by
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
      have hx0 : M.σ x.1 ≠ d₀ := fun h => x.2.1 (M.σ.injective (h.trans hiso.1.symm))
      have hx1 : M.σ x.1 ≠ d₁ := fun h => x.2.2 (M.σ.injective (h.trans hiso.2.symm))
      simp [hτx, hx0, hx1]
    have hle : ∀ {x y : {d : D // d ≠ d₀ ∧ d ≠ d₁}},
        (contractEdge M d₀).compRel x y → M.compRel x.1 y.1 := by
      intro x y h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · rw [hσ_agree u]; exact M.compRel_σ u.1
        · exact M.compRel_α u.1
      | refl u => exact Relation.EqvGen.refl u.1
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have havoid : ∀ u v : D, M.compRel u v → u ≠ d₀ ∧ u ≠ d₁ → v ≠ d₀ ∧ v ≠ d₁ := by
      intro u v huv hu
      by_contra hv
      push Not at hv
      have hdv : M.compRel d₀ v := by
        by_cases h0 : v = d₀
        · rw [h0]; exact Relation.EqvGen.refl d₀
        · rw [hv h0]; exact M.compRel_α d₀
      rcases hcomp_iso u (Relation.EqvGen.trans _ _ _ hdv (Relation.EqvGen.symm _ _ huv)) with h | h
      · exact hu.1 h
      · exact hu.2 h
    have hlift : ∀ x y : D, M.compRel x y →
        ∀ (hx : x ≠ d₀ ∧ x ≠ d₁) (hy : y ≠ d₀ ∧ y ≠ d₁),
          (contractEdge M d₀).compRel ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel u v huv =>
        intro hu hv
        rcases huv with rfl | rfl
        · have hstep' : (⟨M.σ u, hv⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁}) =
              (contractEdge M d₀).σ ⟨u, hu⟩ := Subtype.ext (hσ_agree ⟨u, hu⟩).symm
          rw [hstep']; exact (contractEdge M d₀).compRel_σ ⟨u, hu⟩
        · exact (contractEdge M d₀).compRel_α (⟨u, hu⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁})
      | refl u => intro hu _; exact Relation.EqvGen.refl (⟨u, hu⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁})
      | symm _ _ _ ih => intro hu hv; exact Relation.EqvGen.symm _ _ (ih hv hu)
      | @trans u v w huv _ ih1 ih2 =>
        intro hu hw
        have hv : v ≠ d₀ ∧ v ≠ d₁ := havoid u v huv hu
        exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
    have hno : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.compOf x.1 ≠ M.compOf d₀ := fun x heq => by
      rcases hcomp_iso x.1 (M.compOf_eq_iff.mp heq).symm with h | h
      · exact x.2.1 h
      · exact x.2.2 h
    let ι : (contractEdge M d₀).Comp → {c : M.Comp // c ≠ M.compOf d₀} :=
      Quotient.lift (fun x => ⟨M.compOf x.1, hno x⟩) fun x y h =>
        Subtype.ext (M.compOf_eq_iff.mpr (hle h))
    have hbij : Function.Bijective ι := by
      constructor
      · intro c₁ c₂ h
        obtain ⟨x, rfl⟩ := (contractEdge M d₀).compOf_surjective c₁
        obtain ⟨y, rfl⟩ := (contractEdge M d₀).compOf_surjective c₂
        exact (contractEdge M d₀).compOf_eq_iff.mpr
          (hlift x.1 y.1 (M.compOf_eq_iff.mp (congrArg Subtype.val h)) x.2 y.2)
      · rintro ⟨c, hc⟩
        obtain ⟨z, rfl⟩ := M.compOf_surjective c
        have hz0 : z ≠ d₀ := fun h => hc (by rw [h])
        have hz1 : z ≠ d₁ := fun h => hc (by rw [h]; exact M.compOf_α d₀)
        exact ⟨(contractEdge M d₀).compOf ⟨z, hz0, hz1⟩, Subtype.ext rfl⟩
    have hcard := Fintype.card_congr (Equiv.ofBijective ι hbij)
    have hsplit : Fintype.card {c : M.Comp // c ≠ M.compOf d₀} + 1 = M.numComps := by
      have hcomp := Fintype.card_subtype_compl (p := fun c : M.Comp => c = M.compOf d₀)
      have h1 : Fintype.card {c : M.Comp // c = M.compOf d₀} = 1 := Fintype.card_unique
      have hle' : Fintype.card {c : M.Comp // c = M.compOf d₀} ≤ Fintype.card M.Comp :=
        Fintype.card_subtype_le _
      change Fintype.card {c : M.Comp // ¬ c = M.compOf d₀} + 1 = Fintype.card M.Comp
      omega
    change Fintype.card (contractEdge M d₀).Comp + 1 = M.numComps
    rw [hcard]
    exact hsplit
  have hχ : (contractEdge M d₀).eulerChar + 2 = M.eulerChar := by
    unfold CombMap.eulerChar; omega
  have hg : (contractEdge M d₀).genus = M.genus := by
    have he1 := M.euler_poincare_formula
    have he2 := (contractEdge M d₀).euler_poincare_formula
    omega
  exact ⟨hV, hE, hF, hC, hχ, hg⟩

/-- **Exact Genus Invariance for Every Non-Loop Edge Contraction (Isolated or Non-Isolated):**
for EVERY combinatorial map `M` and EVERY non-loop edge `{d₀, M.α d₀}`,
`(contractEdge M d₀).genus = M.genus`. -/
theorem contractEdge_genus_eq {M : CombMap D} {d₀ : D} (hnl : IsNonLoop M d₀) :
    (contractEdge M d₀).genus = M.genus := by
  by_cases hiso : IsIsolatedEdge M d₀
  · exact (contractEdge_isolated_invariants hiso).2.2.2.2.2
  · have hχ := contractEdge_eulerChar hnl hiso
    have hC := contractEdge_numComps hnl hiso
    have he1 := M.euler_poincare_formula
    have he2 := (contractEdge M d₀).euler_poincare_formula
    omega

/-- **Exact Planarity Equivalence for Every Non-Loop Edge Contraction:**
`(contractEdge M d₀).IsPlanarMap ↔ M.IsPlanarMap`. -/
theorem contractEdge_isPlanar_iff {M : CombMap D} {d₀ : D} (hnl : IsNonLoop M d₀) :
    (contractEdge M d₀).IsPlanarMap ↔ M.IsPlanarMap := by
  rw [CombMap.isPlanarMap_iff_genus_zero, CombMap.isPlanarMap_iff_genus_zero,
    contractEdge_genus_eq hnl]

/-- **Exact Vertex-Orbit Merging Law for Non-Loop Edge Contraction:**
for any non-loop edge `{d₀, M.α d₀}`, two surviving darts `x, y` lie at the same vertex of
`contractEdge M d₀` iff either they lay at the same vertex of `M`, or both belonged to the
merged endpoint pair `{M.vertOf d₀, M.vertOf (M.α d₀)}`. -/
theorem contractEdge_vertOf_eq_iff {M : CombMap D} {d₀ : D} (hnl : IsNonLoop M d₀)
    (x y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    (contractEdge M d₀).vertOf x = (contractEdge M d₀).vertOf y ↔
      M.vertOf x.1 = M.vertOf y.1 ∨
      ((M.vertOf x.1 = M.vertOf d₀ ∨ M.vertOf x.1 = M.vertOf (M.α d₀)) ∧
       (M.vertOf y.1 = M.vertOf d₀ ∨ M.vertOf y.1 = M.vertOf (M.α d₀))) := by
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hnotsc : ¬ M.σ.SameCycle d₀ d₁ := (isNonLoop_iff_not_sameCycle M d₀).mp hnl
  let τ : Equiv.Perm D := M.σ * Equiv.swap d₀ d₁
  rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, contractEdge_σ]
  change (spliceOutPair τ hne).SameCycle x y ↔ _
  rw [spliceOutPair_sameCycle_iff τ hne]
  simp only [CombMap.vertOf, orbitOf_eq_iff]
  -- Establish exact cycle-merging characterization for `τ = M.σ * swap d₀ d₁`.
  have hτ_ne : ∀ z : D, z ≠ d₀ → z ≠ d₁ → τ z = M.σ z := fun z hz0 hz1 => by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  have hτ_d0 : τ d₀ = M.σ d₁ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ_d1 : τ d₁ = M.σ d₀ := by simp [τ, Equiv.Perm.mul_apply]
  have hfollow : ∀ u v : D, M.σ.SameCycle u v →
      (∀ z : D, M.σ.SameCycle u z → z ≠ d₀ ∧ z ≠ d₁) → τ.SameCycle u v := by
    intro u v huv havoid
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ u v).mp huv
    have hagree : ∀ k : ℕ, (τ ^ k) u = (M.σ ^ k) u := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have ⟨h0', h1'⟩ := havoid ((M.σ ^ k) u) ((sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨k, rfl⟩)
        exact hτ_ne _ h0' h1'
    exact (sameCycle_iff_exists_nat_pow τ u v).mpr ⟨n, (hagree n).trans hn⟩
  have hreach_side : ∀ (u v : D), ¬ M.σ.SameCycle u v →
      τ v = M.σ u → (∀ z, z ≠ u → z ≠ v → τ z = M.σ z) →
      ∀ z : D, M.σ.SameCycle u z → τ.SameCycle v z := by
    intro u v hnuv hvu hother z huz
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ u z).mp huz
    have hind : ∀ k : ℕ, (∀ j, 0 < j → j < k → (M.σ ^ j) u ≠ u) →
        0 < k → (τ ^ k) v = (M.σ ^ k) u := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ k ih =>
        intro hno _
        by_cases hk0 : k = 0
        · subst hk0; simpa using hvu
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          rw [pow_succ', Equiv.Perm.mul_apply, ih (fun j hj hjk => hno j hj (by omega)) hkpos,
            pow_succ', Equiv.Perm.mul_apply]
          exact hother _ (hno k hkpos (by omega))
            (fun heq => hnuv ((sameCycle_iff_exists_nat_pow M.σ u v).mpr ⟨k, heq⟩))
    by_cases hzu : z = u
    · rw [hzu]
      have hPer : ∃ p : ℕ, 0 < p ∧ (M.σ ^ p) u = u := by
        obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (M.σ ^ k) u)
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm heq.symm (by omega)
        refine ⟨j - i, by omega, (M.σ ^ i).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq.symm
      let p := Nat.find hPer
      have hp : 0 < p ∧ (M.σ ^ p) u = u := Nat.find_spec hPer
      have hpmin : ∀ j, 0 < j → j < p → (M.σ ^ j) u ≠ u := fun j hj hjp hju =>
        Nat.find_min hPer hjp ⟨hj, hju⟩
      exact (sameCycle_iff_exists_nat_pow τ v u).mpr ⟨p, (hind p hpmin hp.1).trans hp.2⟩
    · have hQex : ∃ m : ℕ, (M.σ ^ m) u = z := ⟨n, hn⟩
      let m := Nat.find hQex
      have hm : (M.σ ^ m) u = z := Nat.find_spec hQex
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        exact hzu (by simpa using hm.symm)
      have hno : ∀ j, 0 < j → j < m → (M.σ ^ j) u ≠ u := by
        intro j hj hjm hju
        have hsub : (M.σ ^ (m - j)) u = z := by
          have h1 : (M.σ ^ (m - j)) ((M.σ ^ j) u) = (M.σ ^ m) u := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjm)]
          rw [hju] at h1
          exact h1.trans hm
        exact Nat.find_min hQex (by omega : m - j < m) hsub
      exact (sameCycle_iff_exists_nat_pow τ v z).mpr ⟨m, (hind m hno hmpos).trans hm⟩
  have hreach_0 : ∀ z : D, M.σ.SameCycle d₀ z → τ.SameCycle d₁ z :=
    hreach_side d₀ d₁ hnotsc hτ_d1 hτ_ne
  have hreach_1 : ∀ z : D, M.σ.SameCycle d₁ z → τ.SameCycle d₀ z :=
    hreach_side d₁ d₀ (fun h => hnotsc h.symm) hτ_d0 (fun z hz1 hz0 => hτ_ne z hz0 hz1)
  have hmerge : τ.SameCycle d₀ d₁ := hreach_1 d₁ (Equiv.Perm.SameCycle.refl M.σ d₁)
  constructor
  · intro hxy
    let R : D → Prop := fun z => M.σ.SameCycle z d₀ ∨ M.σ.SameCycle z d₁
    have hstep : ∀ z : D, M.σ.SameCycle z (τ z) ∨ (R z ∧ R (τ z)) := fun z => by
      by_cases hz0 : z = d₀
      · rw [hz0]
        refine Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl M.σ d₀), Or.inr ?_⟩
        rw [hτ_d0]; exact (sameCycle_apply M.σ d₁).symm
      · by_cases hz1 : z = d₁
        · rw [hz1]
          refine Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl M.σ d₁), Or.inl ?_⟩
          rw [hτ_d1]; exact (sameCycle_apply M.σ d₀).symm
        · left; rw [hτ_ne z hz0 hz1]; exact sameCycle_apply M.σ z
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow τ x.1 y.1).mp hxy
    rw [← hn]
    clear hn hxy y
    induction n with
    | zero => left; simpa using Equiv.Perm.SameCycle.refl M.σ x.1
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h1 | ⟨hxR, hnR⟩
      · rcases hstep ((τ ^ n) x.1) with h2 | ⟨hnR, hsR⟩
        · exact Or.inl (h1.trans h2)
        · refine Or.inr ⟨?_, hsR⟩
          rcases hnR with h0' | h1'
          · exact Or.inl (h1.trans h0')
          · exact Or.inr (h1.trans h1')
      · rcases hstep ((τ ^ n) x.1) with h2 | ⟨_, hsR⟩
        · refine Or.inr ⟨hxR, ?_⟩
          rcases hnR with h0' | h1'
          · exact Or.inl (h2.symm.trans h0')
          · exact Or.inr (h2.symm.trans h1')
        · exact Or.inr ⟨hxR, hsR⟩
  · rintro (hsame | ⟨hxR, hyR⟩)
    · by_cases hx0 : M.σ.SameCycle d₀ x.1
      · exact (hreach_0 x.1 hx0).symm.trans (hreach_0 y.1 (hx0.trans hsame))
      · by_cases hx1 : M.σ.SameCycle d₁ x.1
        · exact (hreach_1 x.1 hx1).symm.trans (hreach_1 y.1 (hx1.trans hsame))
        · exact hfollow x.1 y.1 hsame fun z hxz =>
            ⟨fun h0' => hx0 (h0' ▸ hxz).symm, fun h1' => hx1 (h1' ▸ hxz).symm⟩
    · rcases hxR with hx0 | hx1 <;> rcases hyR with hy0 | hy1
      · exact (hreach_0 x.1 hx0.symm).symm.trans (hreach_0 y.1 hy0.symm)
      · exact (hreach_0 x.1 hx0.symm).symm.trans (hmerge.symm.trans (hreach_1 y.1 hy1.symm))
      · exact (hreach_1 x.1 hx1.symm).symm.trans (hmerge.trans (hreach_0 y.1 hy0.symm))
      · exact (hreach_1 x.1 hx1.symm).symm.trans (hreach_1 y.1 hy1.symm)

end NonLoopContraction

/-! ## Section 4: Oriented Combinatorial-Map Contraction & Deletion Duality -/

section OrientedContraction

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Delete the edge `{d₀, M.α d₀}` from an oriented combinatorial map `M`, restricting `dir` to
surviving darts. -/
def deleteEdgeOriented (M : OrientedCombMap D) (d₀ : D) :
    OrientedCombMap {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} where
  toCombMap := M.toCombMap.deleteEdge d₀
  dir x := M.dir x.1
  dir_α x := M.dir_α x.1

/-- Contract the edge `{d₀, M.α d₀}` of an oriented combinatorial map `M`, restricting `dir` to
surviving darts. -/
def contractEdgeOriented (M : OrientedCombMap D) (d₀ : D) :
    OrientedCombMap {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} where
  toCombMap := contractEdge M.toCombMap d₀
  dir x := M.dir x.1
  dir_α x := M.dir_α x.1

/-- Exact oriented deletion–contraction duality (primal contraction = dual deletion). -/
theorem contractEdgeOriented_dual (M : OrientedCombMap D) (d₀ : D) :
    (contractEdgeOriented M d₀).dualOrientedMap = deleteEdgeOriented M.dualOrientedMap d₀ := by
  have h : (contractEdgeOriented M d₀).dualOrientedMap.toCombMap =
      (deleteEdgeOriented M.dualOrientedMap d₀).toCombMap :=
    contractEdge_dualMap M.toCombMap d₀
  cases h1 : (contractEdgeOriented M d₀).dualOrientedMap
  cases h2 : deleteEdgeOriented M.dualOrientedMap d₀
  rw [h1, h2] at h
  dsimp only at h
  subst h
  have hdir : (contractEdgeOriented M d₀).dualOrientedMap.dir =
      (deleteEdgeOriented M.dualOrientedMap d₀).dir := rfl
  rw [h1, h2] at hdir
  dsimp only at hdir
  subst hdir
  rfl

/-- Exact oriented deletion–contraction duality (primal deletion = dual contraction). -/
theorem deleteEdgeOriented_dual (M : OrientedCombMap D) (d₀ : D) :
    (deleteEdgeOriented M d₀).dualOrientedMap = contractEdgeOriented M.dualOrientedMap d₀ := by
  have h : (deleteEdgeOriented M d₀).dualOrientedMap.toCombMap =
      (contractEdgeOriented M.dualOrientedMap d₀).toCombMap :=
    deleteEdge_dualMap M.toCombMap d₀
  cases h1 : (deleteEdgeOriented M d₀).dualOrientedMap
  cases h2 : contractEdgeOriented M.dualOrientedMap d₀
  rw [h1, h2] at h
  dsimp only at h
  subst h
  have hdir : (deleteEdgeOriented M d₀).dualOrientedMap.dir =
      (contractEdgeOriented M.dualOrientedMap d₀).dir := rfl
  rw [h1, h2] at hdir
  dsimp only at hdir
  subst hdir
  rfl

/-- Contracting any edge of a planar oriented combinatorial map yields a planar oriented map. -/
theorem planar_contractEdgeOriented_isPlanar {M : OrientedCombMap D} (hP : M.IsPlanarMap) (d₀ : D) :
    (contractEdgeOriented M d₀).IsPlanarMap :=
  planar_contractEdge_isPlanar hP d₀

/-- Contracting any non-loop edge of an oriented combinatorial map preserves genus exactly. -/
theorem contractEdgeOriented_genus_eq {M : OrientedCombMap D} {d₀ : D}
    (hnl : IsNonLoop M.toCombMap d₀) :
    (contractEdgeOriented M d₀).genus = M.genus :=
  contractEdge_genus_eq hnl

end OrientedContraction

end DATG.Core.MapContraction
