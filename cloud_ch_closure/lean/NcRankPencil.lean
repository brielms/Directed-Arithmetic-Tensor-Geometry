/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Theorem C: All-Size Sufficiency of the Graph-Defined Linear Pencil `D_r` and Subspace Functional

This self-contained module formalizes over an arbitrary field `K`, finite vertex type `V`, and
reflexive compatible relations `A, B`:

1. **Rooted Fibers, Zero-Sum Submodules `W_v`, and Local Excess `a_j`:**
   For root `i : V` and `J : Finset V`, sets `I = insert i J`, `X_i = N_i`, `X_j = jA` (`j ∈ J`),
   `F_v = {j ∈ I | v ∈ X_j}`, `W_v = {x : I → K | supp(x) ⊆ F_v ∧ ∑ j, x j = 0}`, and
   `a_j = m |N_j| - |N_j B|`.
2. **Graph-Defined Linear Pencil `D_r` and Subspace Shrinkage Bound (All-Size Lower Bound):**
   Defines the linear map `D_r G` at arbitrary block size `r : ℕ`, output sum
   `S_z = ⨆ (v : V) (_ : B v z), U v`, and base-field score
   `subspaceScore B m U = m * ∑ v, finrank (U v) - ∑ z, finrank (S_z)`, proving
   `r * subspaceScore B m U ≤ finrank (ker (D_r G))` for every `r` and every realization `G`.
3. **Exact Link to `ONTO`, Stacked Left Kernels `L_j` / `K_i`, `(P | Q)`, and `RowConstDet`:**
   Establishes the canonical linear equivalence `ker (D_r G) ≃ₗ[K] ker (sumMap)` and proves that
   under local `ONTO` and diagonal surjectivity, `finrank (ker (D_r G)) ≥ r * ∑_{j ∈ I} a_j`
   forces `K_i ≤ rowSpanJ sol J`, which implies nilpotency `(X P⁻¹)^2 = 0`, trace vanishing
   `trace (X P⁻¹) = 0`, and exact determinant constancy `det (P + t • X) = det P` for every
   `i`-row kernel perturbation `X` and every `t : K` — yielding the all-size sufficiency
   corollary from any base-field subspace witness.
4. **Exact Embedding of Theorem A Tight Rooted Sets into Theorem C:**
   Proves that any tight rooted set `X` at `i` satisfies `subspaceScore B m W ≥ ∑_{j ∈ X} a_j`
   for `J = X.erase i` and full `U_v = W_v`.
5. **In-Kernel `C_4` Calibration Verification:**
   Certifies over every field `K` that `C_4` with `m = 3, B = A + (0, 2)` at root `0` achieves
   `subspaceScore = 3 = ∑ a_j` (and hence all-size `RowConstDet`), contrasted with `B = A` where
   `subspaceScore = 3 < 4 = ∑ a_j`.
-/

namespace NcRankPencil

/-! ## Section 1: Reflexive Compatible Relations, Neighborhoods, Fibers, and `W_v` -/

/-- Reflexive compatible relations `A, B` on `V`: both are reflexive, `A ∩ Bᵀ = Δ`, and
`iB \ {i} ⊆ N_i B` for every `i : V`. -/
structure CompatibleRel {V : Type*} (A B : V → V → Prop) : Prop where
  /-- `A` is reflexive. -/
  reflA : ∀ v, A v v
  /-- `B` is reflexive. -/
  reflB : ∀ v, B v v
  /-- `A ∩ Bᵀ = Δ`: there are no opposite off-diagonal pairs `(u, v) ∈ A` and `(v, u) ∈ B`. -/
  disj : ∀ u v, A u v → B v u → u = v
  /-- `iB \ {i} ⊆ N_i B`: every off-diagonal `B`-out-neighbor factors through `N_i`. -/
  stepB : ∀ i z, B i z → z ≠ i → ∃ v, v ≠ i ∧ A i v ∧ B v z

/-- Strict `A`-out-neighborhood `N_i = {v ≠ i | A i v}`. -/
def outNbr {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ i ∧ A i v)

/-- Closed `A`-out-neighborhood `jA = {v | A j v}`. -/
def closedOutNbr {V : Type*} [Fintype V]
    (A : V → V → Prop) [DecidableRel A] (j : V) : Finset V :=
  Finset.univ.filter (fun v => A j v)

/-- Relational image `S R = {z | ∃ v ∈ S, R v z}`. -/
def relImage {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun z => ∃ v ∈ S, R v z)

/-- Rooted family `X_j`: `N_i` when `j = i`, and `jA` when `j ≠ i`. -/
def rootedX {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i j : V) : Finset V :=
  if j = i then outNbr A i else closedOutNbr A j

/-- Fiber `F_v = {j ∈ I | v ∈ X_j}` viewed as a finset in `↥(insert i J)`. -/
def fiberSet {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i : V) (J : Finset V) (v : V) :
    Finset ↥(insert i J) :=
  Finset.univ.filter (fun j => v ∈ rootedX A i j.val)

/-- Output fiber `G_z = {j ∈ I | z ∈ X_j B}` viewed as a finset in `↥(insert i J)`. -/
def outFiberSet {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] (i : V) (J : Finset V) (z : V) :
    Finset ↥(insert i J) :=
  Finset.univ.filter (fun j => ∃ v, B v z ∧ v ∈ rootedX A i j.val)

/-- Local excess `a_j = m * |N_j| - |N_j B|`. -/
def aVal {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] (m : ℕ) (j : V) : ℤ :=
  (m : ℤ) * ((outNbr A j).card : ℤ) - ((relImage B (outNbr A j)).card : ℤ)

/-- Zero-sum subspace supported on a finset `S` inside `α → K`. -/
def zeroSumSubmodule (K : Type*) [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) : Submodule K (α → K) where
  carrier := {x | (∀ a, x a ≠ 0 → a ∈ S) ∧ ∑ a, x a = 0}
  zero_mem' := by
    refine ⟨fun a ha => (ha rfl).elim, ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    refine ⟨fun a ha => ?_, ?_⟩
    · by_cases hxa : x a = 0
      · apply hy.1 a
        intro hya
        exact ha (by simp [hxa, hya])
      · exact hx.1 a hxa
    · simp [Finset.sum_add_distrib, hx.2, hy.2]
  smul_mem' := by
    intro c x hx
    refine ⟨fun a ha => hx.1 a (fun hxa => ha (by simp [hxa])), ?_⟩
    simp [← Finset.mul_sum, hx.2]

/-- Fiber zero-sum submodule `W_v ≤ (I → K)` at vertex `v`. -/
def WSubmodule (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i : V) (J : Finset V) (v : V) :
    Submodule K (↥(insert i J) → K) :=
  zeroSumSubmodule K (fiberSet A i J v)

lemma mem_outNbr {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} [DecidableRel A] {i v : V} :
    v ∈ outNbr A i ↔ v ≠ i ∧ A i v := by
  simp [outNbr]

lemma mem_closedOutNbr {V : Type*} [Fintype V]
    {A : V → V → Prop} [DecidableRel A] {j v : V} :
    v ∈ closedOutNbr A j ↔ A j v := by
  simp [closedOutNbr]

lemma mem_relImage {V : Type*} [Fintype V]
    {R : V → V → Prop} [DecidableRel R] {S : Finset V} {z : V} :
    z ∈ relImage R S ↔ ∃ v ∈ S, R v z := by
  simp [relImage]

lemma not_mem_outNbr_self {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (j : V) :
    j ∉ outNbr A j := by
  simp [outNbr]

lemma closedOutNbr_eq_insert_outNbr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] (hcompat : CompatibleRel A B) (j : V) :
    closedOutNbr A j = insert j (outNbr A j) := by
  ext v
  simp only [closedOutNbr, outNbr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hv
    by_cases h : v = j
    · exact Or.inl h
    · exact Or.inr ⟨h, hv⟩
  · rintro (rfl | ⟨_, hv⟩)
    · exact hcompat.reflA v
    · exact hv

lemma card_closedOutNbr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] (hcompat : CompatibleRel A B) (j : V) :
    (closedOutNbr A j).card = (outNbr A j).card + 1 := by
  rw [closedOutNbr_eq_insert_outNbr hcompat j,
    Finset.card_insert_of_notMem (not_mem_outNbr_self A j)]

lemma not_mem_relImage_outNbr_self {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (hcompat : CompatibleRel A B) (j : V) :
    j ∉ relImage B (outNbr A j) := by
  simp only [mem_relImage, mem_outNbr, not_exists, not_and]
  intro v ⟨hvne, hav⟩ hbv
  exact hvne (hcompat.disj j v hav hbv).symm

lemma relImage_closedOutNbr_eq_insert {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (hcompat : CompatibleRel A B) (j : V) :
    relImage B (closedOutNbr A j) = insert j (relImage B (outNbr A j)) := by
  ext z
  simp only [mem_relImage, mem_closedOutNbr, mem_outNbr, Finset.mem_insert]
  constructor
  · rintro ⟨v, hav, hbv⟩
    by_cases hzj : z = j
    · exact Or.inl hzj
    · refine Or.inr ?_
      by_cases hvj : v = j
      · subst hvj
        obtain ⟨u, hune, hau, hbu⟩ := hcompat.stepB v z hbv hzj
        exact ⟨u, ⟨hune, hau⟩, hbu⟩
      · exact ⟨v, ⟨hvj, hav⟩, hbv⟩
  · rintro (rfl | ⟨v, ⟨_, hav⟩, hbv⟩)
    · exact ⟨z, hcompat.reflA z, hcompat.reflB z⟩
    · exact ⟨v, hav, hbv⟩

lemma card_relImage_closedOutNbr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (hcompat : CompatibleRel A B) (j : V) :
    (relImage B (closedOutNbr A j)).card = (relImage B (outNbr A j)).card + 1 := by
  rw [relImage_closedOutNbr_eq_insert hcompat j,
    Finset.card_insert_of_notMem (not_mem_relImage_outNbr_self hcompat j)]

lemma zeroSumSubmodule_mono {K : Type*} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    {S T : Finset α} (hST : S ⊆ T) :
    zeroSumSubmodule K S ≤ zeroSumSubmodule K T := by
  intro x hx
  exact ⟨fun a ha => hST (hx.1 a ha), hx.2⟩

lemma zeroSumSubmodule_eq_bot_of_card_le_one {K : Type*} [Field K]
    {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} (hS : S.card ≤ 1) :
    zeroSumSubmodule K S = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext a
  by_cases ha : a ∈ S
  · have hsum : ∑ b ∈ S, x b = 0 := by
      rw [← hx.2]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro b _ hb
      by_contra hxb
      exact hb (hx.1 b hxb)
    have hSeq : S = {a} := by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨a, ha⟩))
      rw [hb] at ha ⊢
      rw [Finset.mem_singleton.mp ha]
    rw [hSeq, Finset.sum_singleton] at hsum
    exact hsum
  · by_contra hxa
    exact ha (hx.1 a hxa)

/-- Dimension formula for the zero-sum subspace supported on `S`: `finrank = |S| - 1`
(in `ℕ`, valid for both empty and nonempty `S`). -/
theorem finrank_zeroSumSubmodule (K : Type*) [Field K]
    {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Module.finrank K (zeroSumSubmodule K S) = S.card - 1 := by
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hS
    let sumLin : (↥S → K) →ₗ[K] K :=
      { toFun := fun y => ∑ a : ↥S, y a
        map_add' := fun y₁ y₂ => by simp [Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [Finset.mul_sum] }
    let e : zeroSumSubmodule K S ≃ₗ[K] LinearMap.ker sumLin :=
      { toFun := fun x =>
          ⟨fun a => x.val a.val, by
            change ∑ a : ↥S, x.val a.val = 0
            rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => x.val a)]
            rw [← x.2.2]
            apply Finset.sum_subset (Finset.subset_univ S)
            intro a _ ha
            by_contra hxa
            exact ha (x.2.1 a hxa)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          ⟨fun a => if h : a ∈ S then y.val ⟨a, h⟩ else 0, by
            refine ⟨fun a ha => ?_, ?_⟩
            · by_contra hna
              exact ha (by simp [hna])
            · have hsub : ∑ a : α, (if h : a ∈ S then y.val ⟨a, h⟩ else 0) =
                  ∑ a ∈ S, (if h : a ∈ S then y.val ⟨a, h⟩ else 0) := by
                symm
                apply Finset.sum_subset (Finset.subset_univ S)
                intro a _ ha
                simp [ha]
              rw [hsub, ← Finset.sum_attach S]
              have hval : (∑ a ∈ S.attach, (if h : a.val ∈ S then y.val ⟨a.val, h⟩ else 0)) =
                  ∑ a : ↥S, y.val a := by
                rw [Finset.univ_eq_attach]
                refine Finset.sum_congr rfl ?_
                intro a _
                simp [a.2]
              rw [hval]
              exact y.2⟩
        left_inv := fun x => by
          ext a
          by_cases ha : a ∈ S
          · simp [ha]
          · simp only [ha, ↓reduceDIte]
            by_contra hxa
            exact ha (x.2.1 a (Ne.symm hxa))
        right_inv := fun y => by
          ext ⟨a, ha⟩
          simp [ha] }
    have hsurj : Function.Surjective sumLin := by
      intro c
      refine ⟨fun a => if a.val = a₀ then c else 0, ?_⟩
      change ∑ a : ↥S, (if a.val = a₀ then c else 0) = c
      have hmem : (⟨a₀, ha₀⟩ : ↥S) ∈ (Finset.univ : Finset ↥S) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨a₀, ha₀⟩]
      · simp
      · intro a _ hne
        have : a.val ≠ a₀ := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hnot
        exact (hnot hmem).elim
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    have hrange : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_coe] at hrn
    rw [e.finrank_eq]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    rw [zeroSumSubmodule_eq_bot_of_card_le_one (by simp)]
    simp

/--
info: 'NcRankPencil.finrank_zeroSumSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_zeroSumSubmodule

lemma finrank_WSubmodule (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i : V) (J : Finset V) (v : V) :
    Module.finrank K (WSubmodule K A i J v) = (fiberSet A i J v).card - 1 :=
  finrank_zeroSumSubmodule K (fiberSet A i J v)

/-! ## Section 2: Graph-Defined Linear Pencil `D_r` and Subspace Functional `σ_i(J)` -/

/-- Domain of the block-size `r` graph-defined linear pencil `D_r`. -/
abbrev DrDom (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (i : V) (J : Finset V) (m r : ℕ) :=
  (v : V) → Fin m → Fin r → WSubmodule K A i J v

/-- Codomain of the block-size `r` graph-defined linear pencil `D_r`. -/
abbrev DrCod (K : Type*) {V : Type*} [DecidableEq V]
    (i : V) (J : Finset V) (r : ℕ) :=
  V → Fin r → (↥(insert i J) → K)

/-- The graph-defined linear pencil `D_r G` at block size `r : ℕ`, implementing the transpose
action `∑_{v : B v z} ∑_{h, c'} G_{h,v,z}(c', c) * x_{v,h,c'}` on each coordinate `j ∈ I`. -/
def D_r {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) :
    DrDom K A i J m r →ₗ[K] DrCod K i J r where
  toFun x z c j :=
    ∑ v ∈ Finset.univ.filter (fun v => B v z),
      ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c * (x v h c').val j
  map_add' x y := by
    ext z c j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext z c j
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro c' _
    ring

/-- Output subspace sum `S_z = ⨆ (v : V) (_ : B v z), U v` at vertex `z`. -/
def outputSum {K : Type*} [Field K] {V : Type*} [DecidableEq V]
    {i : V} {J : Finset V}
    (B : V → V → Prop) (U : V → Submodule K (↥(insert i J) → K)) (z : V) :
    Submodule K (↥(insert i J) → K) :=
  ⨆ (v : V) (_ : B v z), U v

/-- Base-field subspace shrinkage score `m * ∑ v, dim(U_v) - ∑ z, dim(S_z)`. -/
noncomputable def subspaceScore {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {i : V} {J : Finset V}
    (B : V → V → Prop) (m : ℕ) (U : V → Submodule K (↥(insert i J) → K)) : ℤ :=
  (m : ℤ) * (∑ v : V, (Module.finrank K (U v) : ℤ)) -
    ∑ z : V, (Module.finrank K (outputSum B U z) : ℤ)

/-! ## Section 3: Theorem C (Part 1) — All-Size Rank-Nullity Shrinkage Lower Bound -/

/-- Exact natural-number all-size shrinkage bound on `finrank (ker (D_r G))`:
for every block size `r`, every realization `G`, and every subspace tuple `U v ≤ W_v`,
`r * m * ∑ v, finrank (U v) ≤ r * ∑ z, finrank (S_z) + finrank (ker (D_r G))`. -/
theorem finrank_ker_Dr_ge_of_subspaceTuple_nat
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K)
    (U : V → Submodule K (↥(insert i J) → K))
    (hU : ∀ v, U v ≤ WSubmodule K A i J v) :
    r * m * (∑ v : V, Module.finrank K (U v)) ≤
      r * (∑ z : V, Module.finrank K (outputSum B U z)) +
        Module.finrank K (LinearMap.ker (D_r A B m r i J G)) := by
  let DomU := (v : V) → Fin m → Fin r → U v
  let codSub : Submodule K (DrCod K i J r) :=
    { carrier := {y | ∀ z c, y z c ∈ outputSum B U z}
      zero_mem' := fun z _ => (outputSum B U z).zero_mem
      add_mem' := fun hx hy z c => (outputSum B U z).add_mem (hx z c) (hy z c)
      smul_mem' := fun a _ hx z c => (outputSum B U z).smul_mem a (hx z c) }
  let eCod : codSub ≃ₗ[K] ((z : V) → Fin r → outputSum B U z) :=
    { toFun := fun y z c => ⟨y.val z c, y.2 z c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun z c => (y z c).val, fun z c => (y z c).2⟩
      left_inv := fun y => by ext z c j; rfl
      right_inv := fun y => by ext z c j; rfl }
  have hfinDom : Module.finrank K DomU = r * m * (∑ v : V, Module.finrank K (U v)) := by
    simp only [DomU, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    ring
  have hfinCod : Module.finrank K codSub = r * (∑ z : V, Module.finrank K (outputSum B U z)) := by
    rw [eCod.finrank_eq]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  let emb : DomU →ₗ[K] DrDom K A i J m r :=
    { toFun := fun x v h c => ⟨(x v h c).val, hU v (x v h c).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : DomU →ₗ[K] DrCod K i J r := (D_r A B m r i J G).comp emb
  have hrange : LinearMap.range f ≤ codSub := by
    rintro _ ⟨x, rfl⟩ z c
    have hvec : D_r A B m r i J G (emb x) z c =
        ∑ v ∈ Finset.univ.filter (fun v => B v z),
          ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c • (x v h c').val := by
      ext j
      simp [D_r, emb]
    change D_r A B m r i J G (emb x) z c ∈ outputSum B U z
    rw [hvec]
    refine Submodule.sum_mem _ ?_
    intro v hv
    have hbv : B v z := (Finset.mem_filter.mp hv).2
    refine Submodule.sum_mem _ ?_
    intro h _
    refine Submodule.sum_mem _ ?_
    intro c' _
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hbv (x v h c').2)
  have hker_le : Module.finrank K (LinearMap.ker f) ≤
      Module.finrank K (LinearMap.ker (D_r A B m r i J G)) := by
    let incl : LinearMap.ker f →ₗ[K] LinearMap.ker (D_r A B m r i J G) :=
      { toFun := fun x => ⟨emb x.val, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y hxy
      apply Subtype.ext
      ext v h c j
      have hval := congrArg (fun z : LinearMap.ker (D_r A B m r i J G) => z.val) hxy
      have hpt := congrFun (congrFun (congrFun hval v) h) c
      exact congrFun (congrArg Subtype.val hpt) j
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank K (LinearMap.range f) ≤ Module.finrank K codSub :=
    Submodule.finrank_mono hrange
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfinDom] at hrn
  rw [← hfinCod]
  omega

/--
info: 'NcRankPencil.finrank_ker_Dr_ge_of_subspaceTuple_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_Dr_ge_of_subspaceTuple_nat

/-- All-size rank-nullity shrinkage theorem in `ℤ`:
`r * subspaceScore B m U ≤ finrank (ker (D_r G))` for every block size `r` and realization `G`. -/
theorem finrank_ker_Dr_ge_of_subspaceTuple
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K)
    (U : V → Submodule K (↥(insert i J) → K))
    (hU : ∀ v, U v ≤ WSubmodule K A i J v) :
    (r : ℤ) * subspaceScore B m U ≤
      (Module.finrank K (LinearMap.ker (D_r A B m r i J G)) : ℤ) := by
  have hnat := finrank_ker_Dr_ge_of_subspaceTuple_nat A B m r i J G U hU
  have hz : ((r * m * ∑ v : V, Module.finrank K (U v) : ℕ) : ℤ) ≤
      ((r * (∑ z : V, Module.finrank K (outputSum B U z)) +
        Module.finrank K (LinearMap.ker (D_r A B m r i J G)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  push_cast at hz
  unfold subspaceScore
  linarith

/--
info: 'NcRankPencil.finrank_ker_Dr_ge_of_subspaceTuple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_Dr_ge_of_subspaceTuple

/-- All-size kernel threshold from a base-field subspace witness: if `subspaceScore B m U ≥ ∑ a_j`,
then `finrank (ker (D_r G)) ≥ r * ∑ a_j` holds at every block size `r : ℕ` and every `G`. -/
theorem finrank_ker_Dr_ge_target_all_sizes
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K)
    (U : V → Submodule K (↥(insert i J) → K))
    (hU : ∀ v, U v ≤ WSubmodule K A i J v)
    (hscore : ∑ j ∈ insert i J, aVal A B m j ≤ subspaceScore B m U) :
    (r : ℤ) * (∑ j ∈ insert i J, aVal A B m j) ≤
      (Module.finrank K (LinearMap.ker (D_r A B m r i J G)) : ℤ) := by
  have h1 : (r : ℤ) * (∑ j ∈ insert i J, aVal A B m j) ≤ (r : ℤ) * subspaceScore B m U :=
    mul_le_mul_of_nonneg_left hscore (Int.natCast_nonneg r)
  exact le_trans h1 (finrank_ker_Dr_ge_of_subspaceTuple A B m r i J G U hU)

/--
info: 'NcRankPencil.finrank_ker_Dr_ge_target_all_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_Dr_ge_target_all_sizes

/-! ## Section 4: Exact Link to `ONTO`, Stacked Left Kernels, `(P | Q)`, and `RowConstDet` -/

/-- Ambient row space `V → Fin m → Fin r → K` of an `m`-slot block-size-`r` matrix row. -/
abbrev RowSpace (K : Type*) (V : Type*) (m r : ℕ) :=
  V → Fin m → Fin r → K

/-- Left kernel `L(S)` of the stacked `B`-supported block matrix `G` supported on `S ⊆ V`. -/
def leftKernel {K : Type*} [Field K] {V : Type*} [Fintype V]
    (B : V → V → Prop) [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (S : Finset V) :
    Submodule K (RowSpace K V m r) where
  carrier := {u | (∀ v h c', u v h c' ≠ 0 → v ∈ S) ∧
    ∀ z c, ∑ v ∈ Finset.univ.filter (fun v => B v z),
      ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c * u v h c' = 0}
  zero_mem' := ⟨fun _ _ _ h => (h rfl).elim, fun _ _ => by simp⟩
  add_mem' := by
    intro u₁ u₂ hu₁ hu₂
    refine ⟨fun v h c' hne => ?_, fun z c => ?_⟩
    · by_cases h1 : u₁ v h c' = 0
      · exact hu₂.1 v h c' (fun h2 => hne (by simp [h1, h2]))
      · exact hu₁.1 v h c' h1
    · simp [mul_add, Finset.sum_add_distrib, hu₁.2 z c, hu₂.2 z c]
  smul_mem' := by
    intro a u hu
    refine ⟨fun v h c' hne => hu.1 v h c' (fun h0 => hne (by simp [h0])), fun z c => ?_⟩
    have hpull : (∑ v ∈ Finset.univ.filter (fun v => B v z),
        ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c * (a * u v h c')) =
        a * (∑ v ∈ Finset.univ.filter (fun v => B v z),
          ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c * u v h c') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro h _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro c' _
      ring
    simpa [Pi.smul_apply, smul_eq_mul, hpull] using congrArg (a * ·) (hu.2 z c)

/-- Local evaluation map `(S × Fin m × Fin r → K) → (S B × Fin r → K)` for `G`. -/
def localEval {K : Type*} [Field K] {V : Type*} [Fintype V]
    (B : V → V → Prop) [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (S : Finset V) :
    (↥S → Fin m → Fin r → K) →ₗ[K] (↥(relImage B S) → Fin r → K) where
  toFun u z c :=
    ∑ v : ↥S, if B v.val z.val then
      ∑ h : Fin m, ∑ c' : Fin r, G h v.val z.val c' c * u v h c'
    else 0
  map_add' u₁ u₂ := by
    ext z c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    split_ifs
    · simp [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' a u := by
    ext z c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro h _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro c' _
      ring
    · simp

/-- Canonical linear equivalence `L(S) ≃ₗ[K] ker (localEval B G S)`. -/
def leftKernelEquivKerLocalEval {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (B : V → V → Prop) [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (S : Finset V) :
    leftKernel B G S ≃ₗ[K] LinearMap.ker (localEval B G S) where
  toFun u :=
    ⟨fun v h c' => u.val v.val h c', by
      ext z c
      change (∑ v : ↥S, if B v.val z.val then
          ∑ h : Fin m, ∑ c' : Fin r, G h v.val z.val c' c * u.val v.val h c' else 0) = 0
      rw [Finset.univ_eq_attach, Finset.sum_attach S
        (fun v => if B v z.val then
          ∑ h : Fin m, ∑ c' : Fin r, G h v z.val c' c * u.val v h c' else 0)]
      have h1 : (∑ v ∈ S, if B v z.val then
            ∑ h : Fin m, ∑ c' : Fin r, G h v z.val c' c * u.val v h c' else 0) =
          ∑ v ∈ Finset.univ, if B v z.val then
            ∑ h : Fin m, ∑ c' : Fin r, G h v z.val c' c * u.val v h c' else 0 := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro v _ hvS
        split_ifs
        · refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun c' _ => ?_
          have hu0 : u.val v h c' = 0 := by
            by_contra hne
            exact hvS (u.2.1 v h c' hne)
          simp [hu0]
        · rfl
      rw [h1, ← Finset.sum_filter]
      exact u.2.2 z.val c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u :=
    ⟨fun v h c' => if hv : v ∈ S then u.val ⟨v, hv⟩ h c' else 0, by
      refine ⟨fun v h c' hne => ?_, fun z c => ?_⟩
      · by_contra hv
        exact hne (by simp [hv])
      · by_cases hz : z ∈ relImage B S
        · have hker : (∑ v : ↥S, if B v.val z then
              ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * u.val v h c' else 0) = 0 := by
            exact congrFun (congrFun u.2 ⟨z, hz⟩) c
          rw [Finset.sum_filter]
          have hsub : (∑ v : V, if B v z then
                ∑ h : Fin m, ∑ c' : Fin r,
                  G h v z c' c * (if hv : v ∈ S then u.val ⟨v, hv⟩ h c' else 0)
              else 0) =
              ∑ v ∈ S, if B v z then
                ∑ h : Fin m, ∑ c' : Fin r,
                  G h v z c' c * (if hv : v ∈ S then u.val ⟨v, hv⟩ h c' else 0)
              else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro v _ hvS
            simp [hvS]
          rw [hsub, ← Finset.sum_attach S, ← Finset.univ_eq_attach]
          calc
            (∑ x : ↥S, if B x.val z then
                ∑ h : Fin m, ∑ c' : Fin r,
                  G h x.val z c' c * (if hv : x.val ∈ S then u.val ⟨x.val, hv⟩ h c' else 0)
                else 0)
                = ∑ v : ↥S, if B v.val z then
                    ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * u.val v h c' else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp [v.2]
            _ = 0 := hker
        · refine Finset.sum_eq_zero fun v hv => ?_
          have hbv : B v z := (Finset.mem_filter.mp hv).2
          have hvS : v ∉ S := fun hvS => hz (mem_relImage.mpr ⟨v, hvS, hbv⟩)
          simp [hvS]⟩
  left_inv u := by
    ext v h c'
    by_cases hv : v ∈ S
    · simp [hv]
    · simp only [hv, ↓reduceDIte]
      by_contra hne
      exact hv (u.2.1 v h c' (Ne.symm hne))
  right_inv u := by
    ext ⟨v, hv⟩ h c'
    simp [hv]

/-- Diagonal evaluation map at vertex `j`: `(Fin m → Fin r → K) → (Fin r → K)`. -/
def diagEval {K : Type*} [Field K] {V : Type*} {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V) :
    (Fin m → Fin r → K) →ₗ[K] (Fin r → K) where
  toFun u c := ∑ h : Fin m, ∑ c' : Fin r, G h j j c' c * u h c'
  map_add' u₁ u₂ := by
    ext c
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring

/-- Local `ONTO` condition at vertex `j`: `localEval B G (outNbr A j)` is surjective. -/
def IsLocalOnto {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V) : Prop :=
  Function.Surjective (localEval B G (outNbr A j))

/-- Diagonal surjectivity at vertex `j`: `diagEval G j` is surjective. -/
def DiagSurj {K : Type*} [Field K] {V : Type*} {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V) : Prop :=
  Function.Surjective (diagEval G j)

/-- Any invertible diagonal block `G h₀ j j` guarantees `DiagSurj G j`. -/
lemma diagSurj_of_isUnit {K : Type*} [Field K] {V : Type*} {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V)
    (hunit : ∃ h₀ : Fin m, IsUnit (G h₀ j j)) :
    DiagSurj G j := by
  classical
  obtain ⟨h₀, hu⟩ := hunit
  have hdet : IsUnit (G h₀ j j).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : (G h₀ j j)⁻¹ * G h₀ j j = 1 := Matrix.nonsing_inv_mul _ hdet
  intro y
  refine ⟨fun h c' => if h = h₀ then ∑ c : Fin r, y c * (G h₀ j j)⁻¹ c c' else 0, ?_⟩
  ext c
  change (∑ h : Fin m, ∑ c' : Fin r,
    G h j j c' c * (if h = h₀ then ∑ d : Fin r, y d * (G h₀ j j)⁻¹ d c' else 0)) = y c
  rw [Finset.sum_eq_single h₀]
  · simp only [↓reduceIte]
    calc
      ∑ c' : Fin r, G h₀ j j c' c * ∑ d : Fin r, y d * (G h₀ j j)⁻¹ d c'
          = ∑ c' : Fin r, ∑ d : Fin r, y d * ((G h₀ j j)⁻¹ d c' * G h₀ j j c' c) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ d : Fin r, y d * ∑ c' : Fin r, (G h₀ j j)⁻¹ d c' * G h₀ j j c' c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ = ∑ d : Fin r, y d * ((G h₀ j j)⁻¹ * G h₀ j j) d c := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp [Matrix.mul_apply]
      _ = ∑ d : Fin r, y d * (1 : Matrix (Fin r) (Fin r) K) d c := by rw [hmul]
      _ = y c := by simp [Matrix.one_apply]
  · intro h _ hne
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ h₀)).elim

/-- Exact dimension of `L(S)` when `localEval B G S` is surjective. -/
theorem finrank_leftKernel_of_surjective {K : Type*} [Field K] {V : Type*} [Fintype V]
    (B : V → V → Prop) [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (S : Finset V)
    (hsurj : Function.Surjective (localEval B G S)) :
    Module.finrank K (leftKernel B G S) + r * (relImage B S).card = r * m * S.card := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker (localEval B G S)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  rw [(leftKernelEquivKerLocalEval B G S).finrank_eq]
  have hdom : Module.finrank K (↥S → Fin m → Fin r → K) = r * m * S.card := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
    ring
  have hcod : Module.finrank K (↥(relImage B S) → Fin r → K) = r * (relImage B S).card := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
    ring
  rw [hdom, hcod] at hrn
  omega

/--
info: 'NcRankPencil.finrank_leftKernel_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_leftKernel_of_surjective

/-- Under local `ONTO` at `j`, `finrank (L(N_j)) = r * a_j`. -/
theorem finrank_leftKernel_outNbr_of_onto {K : Type*} [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V)
    (honto : IsLocalOnto A B G j) :
    (Module.finrank K (leftKernel B G (outNbr A j)) : ℤ) = (r : ℤ) * aVal A B m j := by
  have h := finrank_leftKernel_of_surjective B G (outNbr A j) honto
  have hz : ((Module.finrank K (leftKernel B G (outNbr A j)) +
      r * (relImage B (outNbr A j)).card : ℕ) : ℤ) = ((r * m * (outNbr A j).card : ℕ) : ℤ) :=
    congrArg Nat.cast h
  push_cast at hz
  unfold aVal
  linarith

/--
info: 'NcRankPencil.finrank_leftKernel_outNbr_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_leftKernel_outNbr_of_onto

/-- Local `ONTO` at `j` plus diagonal surjectivity yields `ONTO` on `jA = closedOutNbr A j`. -/
theorem surjective_localEval_closedOutNbr_of_onto {K : Type*} [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {m r : ℕ}
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) (j : V)
    (hcompat : CompatibleRel A B) (honto : IsLocalOnto A B G j) (hdiag : DiagSurj G j) :
    Function.Surjective (localEval B G (closedOutNbr A j)) := by
  intro y
  have hj_img : j ∈ relImage B (closedOutNbr A j) :=
    mem_relImage.mpr ⟨j, mem_closedOutNbr.mpr (hcompat.reflA j), hcompat.reflB j⟩
  obtain ⟨uDiag, huDiag⟩ := hdiag (y ⟨j, hj_img⟩)
  have hsub_img : relImage B (outNbr A j) ⊆ relImage B (closedOutNbr A j) := by
    rw [relImage_closedOutNbr_eq_insert hcompat j]
    exact Finset.subset_insert j _
  let yRem : ↥(relImage B (outNbr A j)) → Fin r → K := fun z c =>
    y ⟨z.val, hsub_img z.2⟩ c -
      if B j z.val then ∑ h : Fin m, ∑ c' : Fin r, G h j z.val c' c * uDiag h c' else 0
  obtain ⟨uNbr, huNbr⟩ := honto yRem
  let u : ↥(closedOutNbr A j) → Fin m → Fin r → K := fun v =>
    if hv : v.val = j then uDiag
    else uNbr ⟨v.val, mem_outNbr.mpr ⟨hv, mem_closedOutNbr.mp v.2⟩⟩
  refine ⟨u, ?_⟩
  ext z c
  rcases z with ⟨z, hz⟩
  change (∑ v : ↥(closedOutNbr A j), if B v.val z then
      ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * u v h c' else 0) = y ⟨z, hz⟩ c
  have hj_closed : j ∈ closedOutNbr A j := mem_closedOutNbr.mpr (hcompat.reflA j)
  let term : V → K := fun v =>
    if hv : v ∈ closedOutNbr A j then
      (if B v z then
        ∑ h : Fin m, ∑ c' : Fin r, G h v z c' c * u ⟨v, hv⟩ h c' else 0)
    else 0
  have hsplit : (∑ v : ↥(closedOutNbr A j), if B v.val z then
        ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * u v h c' else 0) =
      (if B j z then
          ∑ h : Fin m, ∑ c' : Fin r, G h j z c' c * uDiag h c' else 0) +
      (∑ v : ↥(outNbr A j), if B v.val z then
          ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * uNbr v h c' else 0) := by
    have hstep1 : (∑ v : ↥(closedOutNbr A j), if B v.val z then
          ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * u v h c' else 0) =
        ∑ v ∈ closedOutNbr A j, term v := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (closedOutNbr A j) term]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [term, v.2]
    rw [hstep1, closedOutNbr_eq_insert_outNbr hcompat j,
      Finset.sum_insert (not_mem_outNbr_self A j)]
    congr 1
    · simp [term, hj_closed, u]
    · rw [Finset.univ_eq_attach, ← Finset.sum_attach (outNbr A j) term]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv_closed : v.val ∈ closedOutNbr A j :=
        mem_closedOutNbr.mpr (mem_outNbr.mp v.2).2
      have hv_ne : v.val ≠ j := (mem_outNbr.mp v.2).1
      simp [term, hv_closed, u, hv_ne]
  rw [hsplit]
  by_cases hzj : z = j
  · have hzero : (∑ v : ↥(outNbr A j), if B v.val z then
        ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * uNbr v h c' else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hnb : ¬ B v.val z := by
        rw [hzj]
        intro hbv
        have hv := mem_outNbr.mp v.2
        exact hv.1 (hcompat.disj j v.val hv.2 hbv).symm
      simp [hnb]
    rw [hzero, add_zero]
    subst hzj
    simp only [hcompat.reflB z, ↓reduceIte]
    exact congrFun huDiag c
  · have hz_out : z ∈ relImage B (outNbr A j) := by
      rw [relImage_closedOutNbr_eq_insert hcompat j, Finset.mem_insert] at hz
      exact hz.resolve_left hzj
    have hnbr_eq : (∑ v : ↥(outNbr A j), if B v.val z then
          ∑ h : Fin m, ∑ c' : Fin r, G h v.val z c' c * uNbr v h c' else 0) =
        yRem ⟨z, hz_out⟩ c :=
      congrFun (congrFun huNbr ⟨z, hz_out⟩) c
    rw [hnbr_eq]
    simp [yRem]

/--
info: 'NcRankPencil.surjective_localEval_closedOutNbr_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms surjective_localEval_closedOutNbr_of_onto

/-- Under compatibility, local `ONTO`, and diagonal surjectivity at `j`,
`finrank (L(jA)) = r * (k + a_j)` for `m = k + 1` slots. -/
theorem finrank_leftKernel_closedOutNbr_of_onto {K : Type*} [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K) (j : V)
    (hcompat : CompatibleRel A B) (honto : IsLocalOnto A B G j) (hdiag : DiagSurj G j) :
    (Module.finrank K (leftKernel B G (closedOutNbr A j)) : ℤ) =
      (r : ℤ) * ((k : ℤ) + aVal A B (k + 1) j) := by
  have hsurj := surjective_localEval_closedOutNbr_of_onto G j hcompat honto hdiag
  have h := finrank_leftKernel_of_surjective B G (closedOutNbr A j) hsurj
  rw [card_closedOutNbr hcompat j, card_relImage_closedOutNbr hcompat j] at h
  have hz : ((Module.finrank K (leftKernel B G (closedOutNbr A j)) +
      r * ((relImage B (outNbr A j)).card + 1) : ℕ) : ℤ) =
      ((r * (k + 1) * ((outNbr A j).card + 1) : ℕ) : ℤ) :=
    congrArg Nat.cast h
  push_cast at hz
  unfold aVal
  push_cast
  linarith

/--
info: 'NcRankPencil.finrank_leftKernel_closedOutNbr_of_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_leftKernel_closedOutNbr_of_onto

/-- Sum map `Σ_full : (∀ j : ↥I, L(X_j)) → RowSpace` summing rows across `I = insert i J`. -/
def sumMap {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) :
    (∀ j : ↥(insert i J), leftKernel B G (rootedX A i j.val)) →ₗ[K] RowSpace K V m r where
  toFun u v h c' := ∑ j : ↥(insert i J), (u j).val v h c'
  map_add' u₁ u₂ := by
    ext v h c'
    simp [Finset.sum_add_distrib]
  map_smul' a u := by
    ext v h c'
    simp [Finset.mul_sum]

/-- Exact canonical linear equivalence `ker (D_r G) ≃ₗ[K] ker (sumMap)`:
elements of `ker (D_r G)` are literally tuples `(u_j ∈ L(X_j))_{j ∈ I}` summing to `0`. -/
def kerDrEquivKerSumMap {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) :
    LinearMap.ker (D_r A B m r i J G) ≃ₗ[K] LinearMap.ker (sumMap A B m r i J G) where
  toFun x :=
    ⟨fun j =>
        ⟨fun v h c' => (x.val v h c').val j, by
          refine ⟨fun v h c' hne => ?_, fun z c => ?_⟩
          · have hmem := (x.val v h c').2.1 j hne
            exact (Finset.mem_filter.mp hmem).2
          · exact congrFun (congrFun (congrFun x.2 z) c) j⟩,
      by
        ext v h c'
        exact (x.val v h c').2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u :=
    ⟨fun v h c' =>
        ⟨fun j => (u.val j).val v h c', by
          refine ⟨fun j hne => ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (u.val j).2.1 v h c' hne⟩
          · exact congrFun (congrFun (congrFun u.2 v) h) c'⟩,
      by
        ext z c j
        exact (u.val j).2.2 z c⟩
  left_inv x := by
    ext v h c' j
    rfl
  right_inv u := by
    ext j v h c'
    rfl

/-- `finrank (ker (D_r G)) = finrank (ker (sumMap))` at every block size `r`. -/
theorem finrank_ker_Dr_eq_finrank_ker_sumMap {K : Type*} [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m r : ℕ) (i : V) (J : Finset V)
    (G : Fin m → V → V → Matrix (Fin r) (Fin r) K) :
    Module.finrank K (LinearMap.ker (D_r A B m r i J G)) =
      Module.finrank K (LinearMap.ker (sumMap A B m r i J G)) :=
  (kerDrEquivKerSumMap A B m r i J G).finrank_eq

/--
info: 'NcRankPencil.finrank_ker_Dr_eq_finrank_ker_sumMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_Dr_eq_finrank_ker_sumMap

/-- An invertible `(P | Q)` block-matrix solution at slot count `m = k + 1` and block size `r`:
each vertex `j` carries `k * r` rows in `L(jA)` whose first `k` slots form an invertible
`(k n r) × (k n r)` matrix `P` and whose last slot forms `Q`. -/
structure PQSolution {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] (k r : ℕ)
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K) where
  /-- Full `(k + 1)`-slot rows indexed by `(j, t, c) ∈ V × Fin k × Fin r`. -/
  fullRow : (V × Fin k × Fin r) → RowSpace K V (k + 1) r
  /-- Every `(j, t, c)`-row lies in `L(jA)`. -/
  row_mem_leftKernel : ∀ j t c, fullRow (j, t, c) ∈ leftKernel B G (closedOutNbr A j)
  /-- The `P`-block (first `k` slots) is invertible as a matrix. -/
  isUnit_P : IsUnit (Matrix.of (fun (row col : V × Fin k × Fin r) =>
    fullRow row col.1 col.2.1.castSucc col.2.2))

/-- The invertible `(k n r) × (k n r)` matrix `P` of a `(P | Q)` solution. -/
def PQSolution.P {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    {G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K}
    (sol : PQSolution A B k r G) :
    Matrix (V × Fin k × Fin r) (V × Fin k × Fin r) K :=
  Matrix.of (fun row col => sol.fullRow row col.1 col.2.1.castSucc col.2.2)

/-- The `(k n r) × (n r)` matrix `Q` (last slot) of a `(P | Q)` solution. -/
def PQSolution.Q {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    {G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K}
    (sol : PQSolution A B k r G) :
    Matrix (V × Fin k × Fin r) (V × Fin r) K :=
  fun row col => sol.fullRow row col.1 (Fin.last k) col.2

/-- Span of the chosen `(P | Q)` rows indexed by `J × Fin k × Fin r`. -/
def PQSolution.rowSpanJ {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    {G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K}
    (sol : PQSolution A B k r G) (J : Finset V) :
    Submodule K (RowSpace K V (k + 1) r) :=
  Submodule.span K (Set.range (fun idx : ↥J × Fin k × Fin r =>
    sol.fullRow (idx.1.val, idx.2.1, idx.2.2)))

/-- Linear independence of the `(P | Q)` rows over `J` follows directly from invertibility of `P`,
giving `finrank (rowSpanJ sol J) = r * k * |J|`. -/
theorem finrank_rowSpanJ {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    {G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K}
    (sol : PQSolution A B k r G) (J : Finset V) :
    Module.finrank K (sol.rowSpanJ J) = r * k * J.card := by
  let f : (↥J × Fin k × Fin r) → RowSpace K V (k + 1) r :=
    fun idx => sol.fullRow (idx.1.val, idx.2.1, idx.2.2)
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : (V × Fin k × Fin r) → K := fun idx =>
      if h : idx.1 ∈ J then c (⟨idx.1, h⟩, idx.2.1, idx.2.2) else 0
    have hvP : Matrix.vecMul v sol.P = 0 := by
      ext col
      have hcol := congrFun (congrFun (congrFun hc col.1) col.2.1.castSucc) col.2.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
      change ∑ row : V × Fin k × Fin r, v row * sol.P row col = 0
      rw [← hcol]
      simp only [v, PQSolution.P, f]
      calc
        ∑ row : V × Fin k × Fin r,
            (if h : row.1 ∈ J then c (⟨row.1, h⟩, row.2.1, row.2.2) else 0) *
              sol.fullRow row col.1 col.2.1.castSucc col.2.2
            = ∑ j : V, ∑ t : Fin k, ∑ c' : Fin r,
                (if h : j ∈ J then c (⟨j, h⟩, t, c') else 0) *
                  sol.fullRow (j, t, c') col.1 col.2.1.castSucc col.2.2 := by
              rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun j => Fintype.sum_prod_type _)]
        _ = ∑ j ∈ J, ∑ t : Fin k, ∑ c' : Fin r,
              (if h : j ∈ J then c (⟨j, h⟩, t, c') else 0) *
                sol.fullRow (j, t, c') col.1 col.2.1.castSucc col.2.2 := by
              symm
              apply Finset.sum_subset (Finset.subset_univ J)
              intro j _ hj
              simp [hj]
        _ = ∑ j : ↥J, ∑ t : Fin k, ∑ c' : Fin r,
              c (j, t, c') * sol.fullRow (j.val, t, c') col.1 col.2.1.castSucc col.2.2 := by
              rw [Finset.univ_eq_attach, ← Finset.sum_attach J]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [j.2]
        _ = ∑ idx : ↥J × Fin k × Fin r,
              c idx * sol.fullRow (idx.1.val, idx.2.1, idx.2.2) col.1 col.2.1.castSucc col.2.2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Fintype.sum_prod_type]
    have hdet : IsUnit sol.P.det := (Matrix.isUnit_iff_isUnit_det _).mp sol.isUnit_P
    have hv0 : v = 0 := by
      have := congrArg (fun w => Matrix.vecMul w sol.P⁻¹) hvP
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
        Matrix.zero_vecMul] using this
    intro idx
    have hidx := congrFun hv0 (idx.1.val, idx.2.1, idx.2.2)
    simpa [v, idx.1.2] using hidx
  have hfin := finrank_span_eq_card hli
  change Module.finrank K (Submodule.span K (Set.range f)) = r * k * J.card
  rw [hfin]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

/--
info: 'NcRankPencil.finrank_rowSpanJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_rowSpanJ

/-- Core algebraic collapse: under compatibility, local `ONTO` on `I = insert i J`, and diagonal
surjectivity on `J`, hitting `finrank (ker (D_r G)) ≥ r * ∑_{j ∈ I} a_j` forces
`rowSpanJ sol J = range (sumMap)` and therefore `K_i = L(N_i) ≤ rowSpanJ sol J`. -/
theorem kernel_i_le_rowSpanJ_of_finrank_ker_Dr
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    (i : V) (J : Finset V) (hiJ : i ∉ J)
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K)
    (sol : PQSolution A B k r G)
    (hcompat : CompatibleRel A B)
    (honto : ∀ j ∈ insert i J, IsLocalOnto A B G j)
    (hdiag : ∀ j ∈ J, DiagSurj G j)
    (hker : (r : ℤ) * (∑ j ∈ insert i J, aVal A B (k + 1) j) ≤
      (Module.finrank K (LinearMap.ker (D_r A B (k + 1) r i J G)) : ℤ)) :
    leftKernel B G (outNbr A i) ≤ sol.rowSpanJ J := by
  let S := sumMap A B (k + 1) r i J G
  have hrow_le : sol.rowSpanJ J ≤ LinearMap.range S := by
    rw [PQSolution.rowSpanJ, Submodule.span_le]
    rintro _ ⟨⟨⟨j, hj⟩, t, c⟩, rfl⟩
    have hji : j ≠ i := fun h => hiJ (h ▸ hj)
    have hjI : j ∈ insert i J := Finset.mem_insert_of_mem hj
    let jIdx : ↥(insert i J) := ⟨j, hjI⟩
    let u : ∀ x : ↥(insert i J), leftKernel B G (rootedX A i x.val) := fun x =>
      if hx : x = jIdx then
        ⟨sol.fullRow (j, t, c), by
          have hX : rootedX A i x.val = closedOutNbr A j := by
            rw [hx]
            simp [jIdx, rootedX, hji]
          rw [hX]
          exact sol.row_mem_leftKernel j t c⟩
      else 0
    refine ⟨u, ?_⟩
    ext v h c'
    change (∑ x : ↥(insert i J), (u x).val v h c') = sol.fullRow (j, t, c) v h c'
    rw [Finset.sum_eq_single jIdx]
    · simp [u]
    · intro x _ hx
      simp [u, hx]
    · intro hnot
      exact (hnot (Finset.mem_univ jIdx)).elim
  have hdom_fin : (Module.finrank K (∀ j : ↥(insert i J),
        leftKernel B G (rootedX A i j.val)) : ℤ) =
      (r : ℤ) * (k : ℤ) * (J.card : ℤ) +
        (r : ℤ) * (∑ j ∈ insert i J, aVal A B (k + 1) j) := by
    rw [Module.finrank_pi_fintype]
    push_cast
    rw [Finset.univ_eq_attach, Finset.sum_attach (insert i J)
      (fun j => (Module.finrank K (leftKernel B G (rootedX A i j)) : ℤ)),
      Finset.sum_insert hiJ, Finset.sum_insert hiJ]
    have hi_term : (Module.finrank K (leftKernel B G (rootedX A i i)) : ℤ) =
        (r : ℤ) * aVal A B (k + 1) i := by
      have hXi : rootedX A i i = outNbr A i := by simp [rootedX]
      rw [hXi]
      exact finrank_leftKernel_outNbr_of_onto A B G i (honto i (Finset.mem_insert_self i J))
    have hJ_sum : (∑ j ∈ J, (Module.finrank K (leftKernel B G (rootedX A i j)) : ℤ)) =
        ∑ j ∈ J, ((r : ℤ) * ((k : ℤ) + aVal A B (k + 1) j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      have hXj : rootedX A i j = closedOutNbr A j := by simp [rootedX, hji]
      rw [hXj]
      exact finrank_leftKernel_closedOutNbr_of_onto G j hcompat
        (honto j (Finset.mem_insert_of_mem hj)) (hdiag j hj)
    rw [hi_term, hJ_sum]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    ring
  have hrn := LinearMap.finrank_range_add_finrank_ker S
  rw [← finrank_ker_Dr_eq_finrank_ker_sumMap A B (k + 1) r i J G] at hrn
  have hrnZ : (Module.finrank K (LinearMap.range S) : ℤ) +
      (Module.finrank K (LinearMap.ker (D_r A B (k + 1) r i J G)) : ℤ) =
      (r : ℤ) * (k : ℤ) * (J.card : ℤ) +
        (r : ℤ) * (∑ j ∈ insert i J, aVal A B (k + 1) j) := by
    have hcast : ((Module.finrank K (LinearMap.range S) +
        Module.finrank K (LinearMap.ker (D_r A B (k + 1) r i J G)) : ℕ) : ℤ) =
        ((Module.finrank K (∀ j : ↥(insert i J),
          leftKernel B G (rootedX A i j.val)) : ℕ) : ℤ) := congrArg Nat.cast hrn
    push_cast at hcast
    linarith
  have hrange_le_rkJ : Module.finrank K (LinearMap.range S) ≤ r * k * J.card := by
    have hleZ : (Module.finrank K (LinearMap.range S) : ℤ) ≤ ((r * k * J.card : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp hleZ
  have hfin_row : Module.finrank K (sol.rowSpanJ J) = r * k * J.card :=
    finrank_rowSpanJ sol J
  have hle_fin : Module.finrank K (LinearMap.range S) ≤ Module.finrank K (sol.rowSpanJ J) := by
    rw [hfin_row]
    exact hrange_le_rkJ
  have heq_sub : sol.rowSpanJ J = LinearMap.range S :=
    Submodule.eq_of_le_of_finrank_eq hrow_le
      (le_antisymm (Submodule.finrank_mono hrow_le) hle_fin)
  rw [heq_sub]
  intro w hw
  let iIdx : ↥(insert i J) := ⟨i, Finset.mem_insert_self i J⟩
  let u : ∀ x : ↥(insert i J), leftKernel B G (rootedX A i x.val) := fun x =>
    if hx : x = iIdx then
      ⟨w, by
        have hX : rootedX A i x.val = outNbr A i := by
          rw [hx]
          simp [iIdx, rootedX]
        rw [hX]
        exact hw⟩
    else 0
  refine ⟨u, ?_⟩
  ext v h c'
  change (∑ x : ↥(insert i J), (u x).val v h c') = w v h c'
  rw [Finset.sum_eq_single iIdx]
  · simp [u]
  · intro x _ hx
    simp [u, hx]
  · intro hnot
    exact (hnot (Finset.mem_univ iIdx)).elim

/--
info: 'NcRankPencil.kernel_i_le_rowSpanJ_of_finrank_ker_Dr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernel_i_le_rowSpanJ_of_finrank_ker_Dr

/-- An `i`-row kernel perturbation `X` of `P`: supported only in the `i`-block of rows, where
each `i`-row is the `P`-part of some vector in `K_i = L(N_i)`. -/
def IsKernelRowPerturbation {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] {k r : ℕ}
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K) (i : V)
    (X : Matrix (V × Fin k × Fin r) (V × Fin k × Fin r) K) : Prop :=
  (∀ j, j ≠ i → ∀ t c col, X (j, t, c) col = 0) ∧
    (∀ t c, ∃ w ∈ leftKernel B G (outNbr A i),
      ∀ col : V × Fin k × Fin r, X (i, t, c) col = w col.1 col.2.1.castSucc col.2.2)

/-- `RowConstDet` at root `i` for `(P | Q)`: every `i`-row kernel perturbation `X` satisfies
`(X P⁻¹)^2 = 0`, `trace (X P⁻¹) = 0`, and `det (P + t • X) = det P` for all `t : K`. -/
def RowConstDet {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] {k r : ℕ}
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K)
    (sol : PQSolution A B k r G) (i : V) : Prop :=
  ∀ X, IsKernelRowPerturbation A B G i X →
    (X * sol.P⁻¹) * (X * sol.P⁻¹) = 0 ∧
      Matrix.trace (X * sol.P⁻¹) = 0 ∧
      ∀ t : K, Matrix.det (sol.P + t • X) = Matrix.det sol.P

/-- Whenever `K_i ≤ rowSpanJ sol J` with `i ∉ J`, `RowConstDet` holds at root `i` over ANY
field `K` and ANY block size `r`. -/
theorem rowConstDet_of_kernel_le_rowSpanJ
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    {i : V} {J : Finset V} (hiJ : i ∉ J)
    {G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K}
    (sol : PQSolution A B k r G)
    (hle : leftKernel B G (outNbr A i) ≤ sol.rowSpanJ J) :
    RowConstDet A B G sol i := by
  intro X hX
  have hcoeff : ∀ t c, ∃ α : (↥J × Fin k × Fin r) → K,
      ∀ col : V × Fin k × Fin r,
        X (i, t, c) col = ∑ idx : ↥J × Fin k × Fin r,
          α idx * sol.P (idx.1.val, idx.2.1, idx.2.2) col := by
    intro t c
    obtain ⟨w, hwK, hwX⟩ := hX.2 t c
    have hwSpan : w ∈ sol.rowSpanJ J := hle hwK
    rw [PQSolution.rowSpanJ, Submodule.mem_span_range_iff_exists_fun] at hwSpan
    obtain ⟨α, hα⟩ := hwSpan
    refine ⟨α, fun col => ?_⟩
    rw [hwX col, ← hα]
    simp [Finset.sum_apply, PQSolution.P]
  choose α hα using hcoeff
  let Idx := V × Fin k × Fin r
  let C : Matrix Idx Idx K := fun row col =>
    if row.1 = i then
      if hcol : col.1 ∈ J then α row.2.1 row.2.2 (⟨col.1, hcol⟩, col.2.1, col.2.2) else 0
    else 0
  have hC_supp : ∀ row col : Idx, C row col ≠ 0 → row.1 = i ∧ col.1 ∈ J := by
    intro row col hne
    by_cases hr : row.1 = i
    · by_cases hc : col.1 ∈ J
      · exact ⟨hr, hc⟩
      · exact (hne (by simp [C, hr, hc])).elim
    · exact (hne (by simp [C, hr])).elim
  have hXeq : X = C * sol.P := by
    ext row col
    rcases row with ⟨j, t, c⟩
    rw [Matrix.mul_apply]
    by_cases hji : j = i
    · subst hji
      rw [hα t c col]
      calc
        ∑ idx : ↥J × Fin k × Fin r, α t c idx * sol.P (idx.1.val, idx.2.1, idx.2.2) col
            = ∑ v : ↥J, ∑ t' : Fin k, ∑ c' : Fin r,
                α t c (v, t', c') * sol.P (v.val, t', c') col := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _
        _ = ∑ v ∈ J, ∑ t' : Fin k, ∑ c' : Fin r,
              (if hv : v ∈ J then α t c (⟨v, hv⟩, t', c') else 0) * sol.P (v, t', c') col := by
              rw [Finset.univ_eq_attach, ← Finset.sum_attach J]
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [v.2]
        _ = ∑ v : V, ∑ t' : Fin k, ∑ c' : Fin r,
              (if hv : v ∈ J then α t c (⟨v, hv⟩, t', c') else 0) * sol.P (v, t', c') col := by
              apply Finset.sum_subset (Finset.subset_univ J)
              intro v _ hv
              simp [hv]
        _ = ∑ row' : Idx, C (j, t, c) row' * sol.P row' col := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Fintype.sum_prod_type]
              simp [C]
    · rw [hX.1 j hji t c col]
      symm
      refine Finset.sum_eq_zero fun row' _ => ?_
      simp [C, hji]
  have hdetP : IsUnit sol.P.det := (Matrix.isUnit_iff_isUnit_det _).mp sol.isUnit_P
  have hXPinv : X * sol.P⁻¹ = C := by
    rw [hXeq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetP, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hXPinv]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun mid _ => ?_
    by_cases h1 : C a mid = 0
    · simp [h1]
    · have hmidJ : mid.1 ∈ J := (hC_supp a mid h1).2
      have hmid_ne : mid.1 ≠ i := fun h => hiJ (h ▸ hmidJ)
      have h2 : C mid b = 0 := by simp [C, hmid_ne]
      simp [h2]
  · rw [hXPinv, Matrix.trace]
    refine Finset.sum_eq_zero fun idx _ => ?_
    change C idx idx = 0
    by_contra hne
    have ⟨h1, h2⟩ := hC_supp idx idx hne
    exact hiJ (h1 ▸ h2)
  · intro t
    have hfac : sol.P + t • X = (1 + t • C) * sol.P := by
      rw [hXeq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hfac, Matrix.det_mul]
    have hdet1 : Matrix.det (1 + t • C) = 1 := by
      let p : Idx → Prop := fun idx => idx.1 = i
      let e : {idx : Idx // p idx} ⊕ {idx : Idx // ¬ p idx} ≃ Idx := Equiv.sumCompl p
      have hreindex : Matrix.det (1 + t • C) =
          Matrix.det (Matrix.reindex e.symm e.symm (1 + t • C)) :=
        (Matrix.det_reindex_self e.symm (1 + t • C)).symm
      rw [hreindex]
      let Bblk : Matrix {idx : Idx // p idx} {idx : Idx // ¬ p idx} K :=
        fun a b => t * C a.val b.val
      have hblk : Matrix.reindex e.symm e.symm (1 + t • C) =
          Matrix.fromBlocks (1 : Matrix {idx : Idx // p idx} {idx : Idx // p idx} K)
            Bblk 0 (1 : Matrix {idx : Idx // ¬ p idx} {idx : Idx // ¬ p idx} K) := by
        ext (a | a) (b | b)
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
            Matrix.one_apply, e, Equiv.sumCompl_apply_inl]
          have hC0 : C a.val b.val = 0 := by
            by_contra hne
            have hbi : b.val.1 = i := b.2
            exact hiJ (hbi ▸ (hC_supp a.val b.val hne).2)
          have hiff : a.val = b.val ↔ a = b := Subtype.ext_iff.symm
          simp [hC0, hiff]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₂,
            Matrix.one_apply, e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          have hne : a.val ≠ b.val := fun h => b.2 (h ▸ a.2)
          simp [hne, Bblk]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₁,
            Matrix.one_apply, Matrix.zero_apply, e, Equiv.sumCompl_apply_inr,
            Equiv.sumCompl_apply_inl]
          have hne : a.val ≠ b.val := fun h => a.2 (h ▸ b.2)
          have hC0 : C a.val b.val = 0 := by
            by_contra hnz
            exact a.2 (hC_supp a.val b.val hnz).1
          simp [hne, hC0]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₂,
            Matrix.one_apply, e, Equiv.sumCompl_apply_inr]
          have hC0 : C a.val b.val = 0 := by
            by_contra hnz
            exact a.2 (hC_supp a.val b.val hnz).1
          have hiff : a.val = b.val ↔ a = b := Subtype.ext_iff.symm
          simp [hC0, hiff]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    rw [hdet1, one_mul]

/--
info: 'NcRankPencil.rowConstDet_of_kernel_le_rowSpanJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rowConstDet_of_kernel_le_rowSpanJ

/-- Direct implication from `finrank (ker (D_r G)) ≥ r * ∑ a_j` to `RowConstDet` at block
size `r`. -/
theorem rowConstDet_of_finrank_ker_Dr
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k r : ℕ}
    (i : V) (J : Finset V) (hiJ : i ∉ J)
    (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K)
    (sol : PQSolution A B k r G)
    (hcompat : CompatibleRel A B)
    (honto : ∀ j ∈ insert i J, IsLocalOnto A B G j)
    (hdiag : ∀ j ∈ J, DiagSurj G j)
    (hker : (r : ℤ) * (∑ j ∈ insert i J, aVal A B (k + 1) j) ≤
      (Module.finrank K (LinearMap.ker (D_r A B (k + 1) r i J G)) : ℤ)) :
    RowConstDet A B G sol i :=
  rowConstDet_of_kernel_le_rowSpanJ hiJ sol
    (kernel_i_le_rowSpanJ_of_finrank_ker_Dr i J hiJ G sol hcompat honto hdiag hker)

/--
info: 'NcRankPencil.rowConstDet_of_finrank_ker_Dr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rowConstDet_of_finrank_ker_Dr

/-- **Theorem C (All-Size Sufficiency Corollary):**
If there exists a base-field subspace tuple `U v ≤ W_v` achieving
`subspaceScore B (k + 1) U ≥ ∑_{j ∈ I} a_j`, then for EVERY block size `r : ℕ`, EVERY
realization `G`, and EVERY `ONTO` + `DiagSurj` invertible solution `(P | Q)`, `RowConstDet`
holds at root `i` (`(X P⁻¹)^2 = 0`, `trace (X P⁻¹) = 0`, and `det (P + t • X) = det P`). -/
theorem rowConstDet_all_sizes_of_subspaceWitness
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k : ℕ}
    (i : V) (J : Finset V) (hiJ : i ∉ J)
    (U : V → Submodule K (↥(insert i J) → K))
    (hU : ∀ v, U v ≤ WSubmodule K A i J v)
    (hscore : ∑ j ∈ insert i J, aVal A B (k + 1) j ≤ subspaceScore B (k + 1) U)
    (hcompat : CompatibleRel A B) :
    ∀ (r : ℕ) (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K)
      (sol : PQSolution A B k r G),
      (∀ j ∈ insert i J, IsLocalOnto A B G j) →
      (∀ j ∈ J, DiagSurj G j) →
      RowConstDet A B G sol i := by
  intro r G sol honto hdiag
  exact rowConstDet_of_finrank_ker_Dr i J hiJ G sol hcompat honto hdiag
    (finrank_ker_Dr_ge_target_all_sizes A B (k + 1) r i J G U hU hscore)

/--
info: 'NcRankPencil.rowConstDet_all_sizes_of_subspaceWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rowConstDet_all_sizes_of_subspaceWitness

/-! ## Section 5: Exact Embedding of Theorem A Tight Rooted Sets into Theorem C -/

/-- A Theorem A tight rooted set `X` at root `i` for relations `(A, B)` and slot count `m`:
`i ∈ X`, `i ∉ (X \ {i}) A`, `i ∉ (XA \ {i}) B`, and `m |XA| - |XAB| - (m - 1) |X| = 0`. -/
structure IsTightRootedSet {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (m : ℕ) (i : V) (X : Finset V) : Prop where
  /-- The root belongs to `X`. -/
  mem_root : i ∈ X
  /-- No vertex of `X \ {i}` has an `A`-arc into `i`. -/
  no_in_edge : ∀ j ∈ X.erase i, ¬ A j i
  /-- No vertex of `XA \ {i}` has a `B`-arc into `i`. -/
  no_B_return : ∀ v ∈ relImage A X, v ≠ i → ¬ B v i
  /-- Tight rooted deficit equation `m |XA| - |XAB| - (m - 1) |X| = 0`. -/
  tight_deficit :
    (m : ℤ) * ((relImage A X).card : ℤ) - ((relImage B (relImage A X)).card : ℤ) -
      ((m : ℤ) - 1) * (X.card : ℤ) = 0

/-- Helper: in `ℤ`, `(n - 1 : ℕ)` equals `(n : ℤ) - (if 0 < n then 1 else 0)`. -/
private lemma nat_sub_one_cast (n : ℕ) :
    ((n - 1 : ℕ) : ℤ) = (n : ℤ) - (if 0 < n then (1 : ℤ) else 0) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceIte]
    push_cast
    ring

/-- General lower bound for full `WSubmodule` on a rooted set `X` with `J = X.erase i`:
`subspaceScore B m W ≥ ∑_{j ∈ X} a_j - (m |XA| - |XAB| - (m - 1) |X|)`. -/
theorem subspaceScore_W_ge_sum_aVal_sub_deficit
    (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (m : ℕ) (i : V) (X : Finset V)
    (hcompat : CompatibleRel A B)
    (hiX : i ∈ X)
    (hnoIn : ∀ j ∈ X.erase i, ¬ A j i)
    (hnoRet : ∀ v ∈ relImage A X, v ≠ i → ¬ B v i) :
    (∑ j ∈ X, aVal A B m j) -
      ((m : ℤ) * ((relImage A X).card : ℤ) - ((relImage B (relImage A X)).card : ℤ) -
        ((m : ℤ) - 1) * (X.card : ℤ)) ≤
      subspaceScore B m (WSubmodule K A i (X.erase i)) := by
  let J := X.erase i
  have hI : insert i J = X := Finset.insert_erase hiX
  have hiJ : i ∉ J := Finset.notMem_erase i X
  -- Step 1: Exact sum of `finrank (W_v)` over `v : V`.
  have hsumW : (∑ v : V, (Module.finrank K (WSubmodule K A i J v) : ℤ)) =
      (∑ j ∈ X, ((outNbr A j).card : ℤ)) + (X.card : ℤ) - ((relImage A X).card : ℤ) := by
    have h1 : (∑ v : V, (Module.finrank K (WSubmodule K A i J v) : ℤ)) =
        (∑ v : V, ((fiberSet A i J v).card : ℤ)) -
          ((Finset.univ.filter (fun v : V => (fiberSet A i J v).Nonempty)).card : ℤ) := by
      simp only [finrank_WSubmodule, nat_sub_one_cast, Finset.sum_sub_distrib,
        Finset.card_pos, Finset.sum_boole]
    rw [h1]
    have hdouble : ∑ v : V, (fiberSet A i J v).card = ∑ j ∈ X, (rootedX A i j).card := by
      calc
        ∑ v : V, (fiberSet A i J v).card
            = ∑ v : V, ∑ j : ↥(insert i J), if v ∈ rootedX A i j.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [fiberSet, Finset.card_filter]
        _ = ∑ j : ↥(insert i J), ∑ v : V, if v ∈ rootedX A i j.val then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ j : ↥(insert i J), (rootedX A i j.val).card := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp
        _ = ∑ j ∈ insert i J, (rootedX A i j).card := by
              rw [Finset.univ_eq_attach, Finset.sum_attach (insert i J)
                (fun j => (rootedX A i j).card)]
        _ = ∑ j ∈ X, (rootedX A i j).card := by rw [hI]
    have hXsum : (∑ j ∈ X, ((rootedX A i j).card : ℤ)) =
        (∑ j ∈ X, ((outNbr A j).card : ℤ)) + (X.card : ℤ) - 1 := by
      have hX_eq : X = insert i J := hI.symm
      rw [hX_eq, Finset.sum_insert hiJ, Finset.sum_insert hiJ, Finset.card_insert_of_notMem hiJ]
      have hi0 : rootedX A i i = outNbr A i := by simp [rootedX]
      have hJ0 : ∑ j ∈ J, ((rootedX A i j).card : ℤ) =
          ∑ j ∈ J, (((outNbr A j).card : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hiJ (h ▸ hj)
        simp only [rootedX, hji, ↓reduceIte, card_closedOutNbr hcompat j]
        push_cast
        ring
      rw [hi0, hJ0, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have hsupp : Finset.univ.filter (fun v : V => (fiberSet A i J v).Nonempty) =
        (relImage A X).erase i := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, fiberSet,
        Finset.mem_erase, mem_relImage]
      constructor
      · rintro ⟨⟨j, hjI⟩, hv⟩
        have hjX : j ∈ X := hI ▸ hjI
        by_cases hji : j = i
        · subst hji
          simp only [rootedX, ↓reduceIte, mem_outNbr] at hv
          exact ⟨hv.1, j, hjX, hv.2⟩
        · simp only [rootedX, hji, ↓reduceIte, mem_closedOutNbr] at hv
          have hvi : v ≠ i := by
            intro h
            subst h
            exact hnoIn j (Finset.mem_erase.mpr ⟨hji, hjX⟩) hv
          exact ⟨hvi, j, hjX, hv⟩
      · rintro ⟨hvi, j, hjX, hav⟩
        have hjI : j ∈ insert i J := hI.symm ▸ hjX
        refine ⟨⟨j, hjI⟩, ?_⟩
        by_cases hji : j = i
        · subst hji
          simp [rootedX, mem_outNbr, hvi, hav]
        · simp [rootedX, hji, mem_closedOutNbr, hav]
    have hi_XA : i ∈ relImage A X := mem_relImage.mpr ⟨i, hiX, hcompat.reflA i⟩
    have hcard_supp : ((Finset.univ.filter (fun v : V => (fiberSet A i J v).Nonempty)).card : ℤ) =
        ((relImage A X).card : ℤ) - 1 := by
      rw [hsupp, Finset.card_erase_of_mem hi_XA]
      have hpos : 1 ≤ (relImage A X).card := Finset.card_pos.mpr ⟨i, hi_XA⟩
      omega
    have hdoubleZ : (∑ v : V, ((fiberSet A i J v).card : ℤ)) =
        ∑ j ∈ X, ((rootedX A i j).card : ℤ) := by
      have hc : ((∑ v : V, (fiberSet A i J v).card : ℕ) : ℤ) =
          ((∑ j ∈ X, (rootedX A i j).card : ℕ) : ℤ) := congrArg Nat.cast hdouble
      push_cast at hc
      exact hc
    rw [hdoubleZ, hXsum, hcard_supp]
    ring
  -- Step 2: Upper bound on `∑ z, finrank (S_z)` via `outFiberSet`.
  have hsumS : (∑ z : V, (Module.finrank K (outputSum B (WSubmodule K A i J) z) : ℤ)) ≤
      (∑ j ∈ X, ((relImage B (outNbr A j)).card : ℤ)) + (X.card : ℤ) -
        ((relImage B (relImage A X)).card : ℤ) := by
    have hS_le : ∀ z : V, Module.finrank K (outputSum B (WSubmodule K A i J) z) ≤
        (outFiberSet A B i J z).card - 1 := by
      intro z
      rw [← finrank_zeroSumSubmodule K (outFiberSet A B i J z)]
      refine Submodule.finrank_mono ?_
      refine iSup₂_le fun v hbv => zeroSumSubmodule_mono ?_
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hbv, (Finset.mem_filter.mp hj).2⟩
    have hle1 : (∑ z : V, (Module.finrank K (outputSum B (WSubmodule K A i J) z) : ℤ)) ≤
        (∑ z : V, ((outFiberSet A B i J z).card : ℤ)) -
          ((Finset.univ.filter (fun z : V => (outFiberSet A B i J z).Nonempty)).card : ℤ) := by
      calc
        ∑ z : V, (Module.finrank K (outputSum B (WSubmodule K A i J) z) : ℤ)
            ≤ ∑ z : V, (((outFiberSet A B i J z).card - 1 : ℕ) : ℤ) :=
              Finset.sum_le_sum fun z _ => Int.ofNat_le.mpr (hS_le z)
        _ = (∑ z : V, ((outFiberSet A B i J z).card : ℤ)) -
              ((Finset.univ.filter (fun z : V => (outFiberSet A B i J z).Nonempty)).card : ℤ) := by
              simp only [nat_sub_one_cast, Finset.sum_sub_distrib, Finset.card_pos,
                Finset.sum_boole]
    have hdoubleB : ∑ z : V, (outFiberSet A B i J z).card =
        ∑ j ∈ X, (relImage B (rootedX A i j)).card := by
      calc
        ∑ z : V, (outFiberSet A B i J z).card
            = ∑ z : V, ∑ j : ↥(insert i J),
                if ∃ v, B v z ∧ v ∈ rootedX A i j.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [outFiberSet, Finset.card_filter]
        _ = ∑ j : ↥(insert i J), ∑ z : V,
              if ∃ v, B v z ∧ v ∈ rootedX A i j.val then 1 else 0 := Finset.sum_comm
        _ = ∑ j : ↥(insert i J), (relImage B (rootedX A i j.val)).card := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [relImage, Finset.card_filter]
              refine Finset.sum_congr rfl fun z _ => ?_
              have hiff : (∃ v, B v z ∧ v ∈ rootedX A i j.val) ↔
                  ∃ v ∈ rootedX A i j.val, B v z := by
                constructor
                · rintro ⟨v, h1, h2⟩; exact ⟨v, h2, h1⟩
                · rintro ⟨v, h1, h2⟩; exact ⟨v, h2, h1⟩
              simp [hiff]
        _ = ∑ j ∈ insert i J, (relImage B (rootedX A i j)).card := by
              rw [Finset.univ_eq_attach, Finset.sum_attach (insert i J)
                (fun j => (relImage B (rootedX A i j)).card)]
        _ = ∑ j ∈ X, (relImage B (rootedX A i j)).card := by rw [hI]
    have hXBsum : (∑ j ∈ X, ((relImage B (rootedX A i j)).card : ℤ)) =
        (∑ j ∈ X, ((relImage B (outNbr A j)).card : ℤ)) + (X.card : ℤ) - 1 := by
      have hX_eq : X = insert i J := hI.symm
      rw [hX_eq, Finset.sum_insert hiJ, Finset.sum_insert hiJ, Finset.card_insert_of_notMem hiJ]
      have hi0 : relImage B (rootedX A i i) = relImage B (outNbr A i) := by simp [rootedX]
      have hJ0 : ∑ j ∈ J, ((relImage B (rootedX A i j)).card : ℤ) =
          ∑ j ∈ J, (((relImage B (outNbr A j)).card : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hiJ (h ▸ hj)
        simp only [rootedX, hji, ↓reduceIte, card_relImage_closedOutNbr hcompat j]
        push_cast
        ring
      rw [hi0, hJ0, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast
      ring
    have hsuppB : Finset.univ.filter (fun z : V => (outFiberSet A B i J z).Nonempty) =
        (relImage B (relImage A X)).erase i := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, outFiberSet,
        Finset.mem_erase]
      rw [mem_relImage]
      constructor
      · rintro ⟨⟨j, hjI⟩, v, hbv, hvX⟩
        have hjX : j ∈ X := hI ▸ hjI
        have hv_XA : v ∈ relImage A X := by
          rw [mem_relImage]
          by_cases hji : j = i
          · subst hji
            simp only [rootedX, ↓reduceIte, mem_outNbr] at hvX
            exact ⟨j, hjX, hvX.2⟩
          · simp only [rootedX, hji, ↓reduceIte, mem_closedOutNbr] at hvX
            exact ⟨j, hjX, hvX⟩
        have hvi : v ≠ i := by
          by_cases hji : j = i
          · subst hji
            simp only [rootedX, ↓reduceIte, mem_outNbr] at hvX
            exact hvX.1
          · simp only [rootedX, hji, ↓reduceIte, mem_closedOutNbr] at hvX
            intro h
            subst h
            exact hnoIn j (Finset.mem_erase.mpr ⟨hji, hjX⟩) hvX
        have hzi : z ≠ i := by
          intro h
          subst h
          exact hnoRet v hv_XA hvi hbv
        exact ⟨hzi, v, hv_XA, hbv⟩
      · rintro ⟨hzi, v, hv_XA, hbv⟩
        by_cases hvi : v = i
        · subst hvi
          obtain ⟨v', hv'ne, hav', hbv'⟩ := hcompat.stepB v z hbv hzi
          refine ⟨⟨v, Finset.mem_insert_self v J⟩, v', hbv', ?_⟩
          simp [rootedX, mem_outNbr, hv'ne, hav']
        · obtain ⟨j, hjX, hav⟩ := mem_relImage.mp hv_XA
          have hjI : j ∈ insert i J := hI.symm ▸ hjX
          refine ⟨⟨j, hjI⟩, v, hbv, ?_⟩
          by_cases hji : j = i
          · subst hji
            simp [rootedX, mem_outNbr, hvi, hav]
          · simp [rootedX, hji, mem_closedOutNbr, hav]
    have hi_XAB : i ∈ relImage B (relImage A X) :=
      mem_relImage.mpr ⟨i, mem_relImage.mpr ⟨i, hiX, hcompat.reflA i⟩, hcompat.reflB i⟩
    have hcard_suppB :
        ((Finset.univ.filter (fun z : V => (outFiberSet A B i J z).Nonempty)).card : ℤ) =
          ((relImage B (relImage A X)).card : ℤ) - 1 := by
      rw [hsuppB, Finset.card_erase_of_mem hi_XAB]
      have hpos : 1 ≤ (relImage B (relImage A X)).card := Finset.card_pos.mpr ⟨i, hi_XAB⟩
      omega
    have hdoubleBZ : (∑ z : V, ((outFiberSet A B i J z).card : ℤ)) =
        ∑ j ∈ X, ((relImage B (rootedX A i j)).card : ℤ) := by
      have hc : ((∑ z : V, (outFiberSet A B i J z).card : ℕ) : ℤ) =
          ((∑ j ∈ X, (relImage B (rootedX A i j)).card : ℕ) : ℤ) := congrArg Nat.cast hdoubleB
      push_cast at hc
      exact hc
    rw [hdoubleBZ, hXBsum, hcard_suppB] at hle1
    linarith
  -- Step 3: Combine into `subspaceScore B m W`.
  unfold subspaceScore
  rw [hsumW]
  have ha_sum : ∑ j ∈ X, aVal A B m j =
      (m : ℤ) * (∑ j ∈ X, ((outNbr A j).card : ℤ)) -
        ∑ j ∈ X, ((relImage B (outNbr A j)).card : ℤ) := by
    simp [aVal, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [ha_sum]
  linarith

/--
info: 'NcRankPencil.subspaceScore_W_ge_sum_aVal_sub_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subspaceScore_W_ge_sum_aVal_sub_deficit

/-- **Exact Embedding of Theorem A Tight Rooted Sets into Theorem C:**
Every tight rooted set `X` at root `i` satisfies `subspaceScore B m W ≥ ∑_{j ∈ X} a_j`
for `J = X.erase i` and full subspace tuple `U_v = W_v`. -/
theorem tightRootedSet_embeds_in_theoremC
    (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (m : ℕ) (i : V) (X : Finset V)
    (hcompat : CompatibleRel A B)
    (htight : IsTightRootedSet A B m i X) :
    ∑ j ∈ insert i (X.erase i), aVal A B m j ≤
      subspaceScore B m (WSubmodule K A i (X.erase i)) := by
  have hgen := subspaceScore_W_ge_sum_aVal_sub_deficit K m i X hcompat
    htight.mem_root htight.no_in_edge htight.no_B_return
  rw [htight.tight_deficit, sub_zero] at hgen
  rw [Finset.insert_erase htight.mem_root]
  exact hgen

/--
info: 'NcRankPencil.tightRootedSet_embeds_in_theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tightRootedSet_embeds_in_theoremC

/-- Corollary: a Theorem A tight rooted set at `i` forces `RowConstDet` at every block size `r`. -/
theorem rowConstDet_all_sizes_of_tightRootedSet
    {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {A B : V → V → Prop} [DecidableRel A] [DecidableRel B] {k : ℕ}
    (i : V) (X : Finset V)
    (hcompat : CompatibleRel A B)
    (htight : IsTightRootedSet A B (k + 1) i X) :
    ∀ (r : ℕ) (G : Fin (k + 1) → V → V → Matrix (Fin r) (Fin r) K)
      (sol : PQSolution A B k r G),
      (∀ j ∈ X, IsLocalOnto A B G j) →
      (∀ j ∈ X.erase i, DiagSurj G j) →
      RowConstDet A B G sol i := by
  intro r G sol honto hdiag
  have hI : insert i (X.erase i) = X := Finset.insert_erase htight.mem_root
  refine rowConstDet_all_sizes_of_subspaceWitness i (X.erase i) (Finset.notMem_erase i X)
    (WSubmodule K A i (X.erase i)) (fun _ => le_rfl)
    (tightRootedSet_embeds_in_theoremC K (k + 1) i X hcompat htight)
    hcompat r G sol ?_ hdiag
  intro j hj
  exact honto j (hI ▸ hj)

/--
info: 'NcRankPencil.rowConstDet_all_sizes_of_tightRootedSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rowConstDet_all_sizes_of_tightRootedSet

/-! ## Section 6: Concrete `C_4` Calibration Verification (In-Kernel, Over Arbitrary Field `K`) -/

/-- Reflexive directed 4-cycle `C_4` on `Fin 4`: `u → v` iff `u = v ∨ v = u + 1`. -/
def c4A (u v : Fin 4) : Prop := u = v ∨ v = u + 1

/-- Positive calibration relation `B = A + (0, 2)` on `C_4`. -/
def c4BPlus (u v : Fin 4) : Prop := c4A u v ∨ (u = 0 ∧ v = 2)

instance : DecidableRel c4A := fun u v => by unfold c4A; infer_instance
instance : DecidableRel c4BPlus := fun u v => by unfold c4BPlus; infer_instance

/-- Subset `J = {1, 2, 3}` for root `0` on `C_4`. -/
def c4J : Finset (Fin 4) := {1, 2, 3}

/-- `(c4A, c4BPlus)` is a reflexive compatible relation pair. -/
theorem c4_compatible : CompatibleRel c4A c4BPlus := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/--
info: 'NcRankPencil.c4_compatible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms c4_compatible

/-- On `C_4` with `m = 3` and `B = A + (0, 2)`, the local excess sum is `a_0 + a_1 + a_2 + a_3 = 3`
(`a = (1, 1, 1, 0)`). -/
theorem c4_sum_aVal_BPlus :
    ∑ j ∈ insert (0 : Fin 4) c4J, aVal c4A c4BPlus 3 j = 3 := by
  decide

/--
info: 'NcRankPencil.c4_sum_aVal_BPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_sum_aVal_BPlus

/-- On `C_4` with `m = 3` and `B = A`, the local excess sum is `a_0 + a_1 + a_2 + a_3 = 4`
(`a = (1, 1, 1, 1)`). -/
theorem c4_sum_aVal_A :
    ∑ j ∈ insert (0 : Fin 4) c4J, aVal c4A c4A 3 j = 4 := by
  decide

/--
info: 'NcRankPencil.c4_sum_aVal_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_sum_aVal_A

private lemma c4_fiber_card_0 : (fiberSet c4A 0 c4J 0).card = 1 := by decide
private lemma c4_fiber_card_1 : (fiberSet c4A 0 c4J 1).card = 2 := by decide
private lemma c4_fiber_card_2 : (fiberSet c4A 0 c4J 2).card = 2 := by decide
private lemma c4_fiber_card_3 : (fiberSet c4A 0 c4J 3).card = 2 := by decide

private lemma c4_fiber_inter_12_card :
    (fiberSet c4A 0 c4J 1 ∩ fiberSet c4A 0 c4J 2).card = 1 := by decide

private lemma c4_fiber_inter_23_card :
    (fiberSet c4A 0 c4J 2 ∩ fiberSet c4A 0 c4J 3).card = 1 := by decide

private lemma c4_W0_eq_bot (K : Type*) [Field K] :
    WSubmodule K c4A 0 c4J 0 = ⊥ :=
  zeroSumSubmodule_eq_bot_of_card_le_one (by rw [c4_fiber_card_0])

private lemma c4_W1_inf_W2 (K : Type*) [Field K] :
    WSubmodule K c4A 0 c4J 1 ⊓ WSubmodule K c4A 0 c4J 2 = ⊥ := by
  have hle : WSubmodule K c4A 0 c4J 1 ⊓ WSubmodule K c4A 0 c4J 2 ≤
      zeroSumSubmodule K (fiberSet c4A 0 c4J 1 ∩ fiberSet c4A 0 c4J 2) := by
    intro x hx
    exact ⟨fun a ha => Finset.mem_inter.mpr ⟨hx.1.1 a ha, hx.2.1 a ha⟩, hx.1.2⟩
  rw [zeroSumSubmodule_eq_bot_of_card_le_one (by rw [c4_fiber_inter_12_card])] at hle
  exact le_bot_iff.mp hle

private lemma c4_W2_inf_W3 (K : Type*) [Field K] :
    WSubmodule K c4A 0 c4J 2 ⊓ WSubmodule K c4A 0 c4J 3 = ⊥ := by
  have hle : WSubmodule K c4A 0 c4J 2 ⊓ WSubmodule K c4A 0 c4J 3 ≤
      zeroSumSubmodule K (fiberSet c4A 0 c4J 2 ∩ fiberSet c4A 0 c4J 3) := by
    intro x hx
    exact ⟨fun a ha => Finset.mem_inter.mpr ⟨hx.1.1 a ha, hx.2.1 a ha⟩, hx.1.2⟩
  rw [zeroSumSubmodule_eq_bot_of_card_le_one (by rw [c4_fiber_inter_23_card])] at hle
  exact le_bot_iff.mp hle

private lemma c4_finrank_W1_sup_W2 (K : Type*) [Field K] :
    Module.finrank K ↥(WSubmodule K c4A 0 c4J 1 ⊔ WSubmodule K c4A 0 c4J 2) = 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (WSubmodule K c4A 0 c4J 1) (WSubmodule K c4A 0 c4J 2)
  rw [c4_W1_inf_W2, finrank_bot, add_zero, finrank_WSubmodule, finrank_WSubmodule,
    c4_fiber_card_1, c4_fiber_card_2] at h
  exact h

private lemma c4_finrank_W2_sup_W3 (K : Type*) [Field K] :
    Module.finrank K ↥(WSubmodule K c4A 0 c4J 2 ⊔ WSubmodule K c4A 0 c4J 3) = 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (WSubmodule K c4A 0 c4J 2) (WSubmodule K c4A 0 c4J 3)
  rw [c4_W2_inf_W3, finrank_bot, add_zero, finrank_WSubmodule, finrank_WSubmodule,
    c4_fiber_card_2, c4_fiber_card_3] at h
  exact h

private lemma c4_outputSum_BPlus_0 (K : Type*) [Field K] :
    outputSum c4BPlus (WSubmodule K c4A 0 c4J) 0 = WSubmodule K c4A 0 c4J 3 := by
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    fin_cases v
    · change WSubmodule K c4A 0 c4J 0 ≤ _
      rw [c4_W0_eq_bot]; exact bot_le
    · exfalso; revert hv; decide
    · exfalso; revert hv; decide
    · exact le_rfl
  · exact le_iSup₂_of_le 3 (by decide) le_rfl

private lemma c4_outputSum_BPlus_1 (K : Type*) [Field K] :
    outputSum c4BPlus (WSubmodule K c4A 0 c4J) 1 = WSubmodule K c4A 0 c4J 1 := by
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    fin_cases v
    · change WSubmodule K c4A 0 c4J 0 ≤ _
      rw [c4_W0_eq_bot]; exact bot_le
    · exact le_rfl
    · exfalso; revert hv; decide
    · exfalso; revert hv; decide
  · exact le_iSup₂_of_le 1 (by decide) le_rfl

private lemma c4_outputSum_BPlus_2 (K : Type*) [Field K] :
    outputSum c4BPlus (WSubmodule K c4A 0 c4J) 2 =
      WSubmodule K c4A 0 c4J 1 ⊔ WSubmodule K c4A 0 c4J 2 := by
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    fin_cases v
    · change WSubmodule K c4A 0 c4J 0 ≤ _
      rw [c4_W0_eq_bot]; exact bot_le
    · exact le_sup_left
    · exact le_sup_right
    · exfalso; revert hv; decide
  · exact sup_le (le_iSup₂_of_le 1 (by decide) le_rfl) (le_iSup₂_of_le 2 (by decide) le_rfl)

private lemma c4_outputSum_BPlus_3 (K : Type*) [Field K] :
    outputSum c4BPlus (WSubmodule K c4A 0 c4J) 3 =
      WSubmodule K c4A 0 c4J 2 ⊔ WSubmodule K c4A 0 c4J 3 := by
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    fin_cases v
    · exfalso; revert hv; decide
    · exfalso; revert hv; decide
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup₂_of_le 2 (by decide) le_rfl) (le_iSup₂_of_le 3 (by decide) le_rfl)

private lemma c4_outputSum_A_eq_BPlus (K : Type*) [Field K] (z : Fin 4) :
    outputSum c4A (WSubmodule K c4A 0 c4J) z =
      outputSum c4BPlus (WSubmodule K c4A 0 c4J) z := by
  apply le_antisymm
  · exact iSup₂_le fun v hv => le_iSup₂_of_le v (Or.inl hv) le_rfl
  · refine iSup₂_le fun v hv => ?_
    rcases hv with hvA | ⟨rfl, rfl⟩
    · exact le_iSup₂_of_le v hvA le_rfl
    · rw [c4_W0_eq_bot]; exact bot_le

/-- **Exact `C_4` Calibration Identity (Over Every Field `K`):**
With `m = 3` and `B = A + (0, 2)` at root `0` and `J = {1, 2, 3}`, `subspaceScore = 3`. -/
theorem c4_subspaceScore_BPlus_eq_three (K : Type*) [Field K] :
    subspaceScore c4BPlus 3 (WSubmodule K c4A 0 c4J) = 3 := by
  unfold subspaceScore
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rw [finrank_WSubmodule, finrank_WSubmodule, finrank_WSubmodule, finrank_WSubmodule,
    c4_fiber_card_0, c4_fiber_card_1, c4_fiber_card_2, c4_fiber_card_3]
  rw [c4_outputSum_BPlus_0, c4_outputSum_BPlus_1, c4_outputSum_BPlus_2, c4_outputSum_BPlus_3]
  rw [finrank_WSubmodule, finrank_WSubmodule, c4_fiber_card_3, c4_fiber_card_1,
    c4_finrank_W1_sup_W2, c4_finrank_W2_sup_W3]
  norm_num

/--
info: 'NcRankPencil.c4_subspaceScore_BPlus_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_subspaceScore_BPlus_eq_three

/-- Positive `C_4` calibration (`m = 3, B = A + (0, 2)` at root `0`):
`subspaceScore = 3 = ∑ a_j` over every field `K`. -/
theorem c4_calibration_BPlus_passes (K : Type*) [Field K] :
    ∑ j ∈ insert (0 : Fin 4) c4J, aVal c4A c4BPlus 3 j ≤
      subspaceScore c4BPlus 3 (WSubmodule K c4A 0 c4J) := by
  rw [c4_sum_aVal_BPlus, c4_subspaceScore_BPlus_eq_three]

/--
info: 'NcRankPencil.c4_calibration_BPlus_passes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_calibration_BPlus_passes

/-- Sharp calibration contrast: on `C_4` with `m = 3` and unaugmented `B = A`,
`subspaceScore = 3 < 4 = ∑ a_j` over every field `K`. -/
theorem c4_calibration_A_strict_gap (K : Type*) [Field K] :
    subspaceScore c4A 3 (WSubmodule K c4A 0 c4J) <
      ∑ j ∈ insert (0 : Fin 4) c4J, aVal c4A c4A 3 j := by
  have heq : subspaceScore c4A 3 (WSubmodule K c4A 0 c4J) =
      subspaceScore c4BPlus 3 (WSubmodule K c4A 0 c4J) := by
    unfold subspaceScore
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [c4_outputSum_A_eq_BPlus K z]
  rw [heq, c4_subspaceScore_BPlus_eq_three, c4_sum_aVal_A]
  norm_num

/--
info: 'NcRankPencil.c4_calibration_A_strict_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_calibration_A_strict_gap

/-- All-size `RowConstDet` on the positive `C_4` calibration (`m = 3, B = A + (0, 2)` at root `0`)
over every field `K` and every block size `r : ℕ`. -/
theorem c4_calibration_BPlus_all_sizes_rowConstDet (K : Type*) [Field K] (r : ℕ)
    (G : Fin 3 → Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) K)
    (sol : PQSolution c4A c4BPlus 2 r G)
    (honto : ∀ j ∈ insert (0 : Fin 4) c4J, IsLocalOnto c4A c4BPlus G j)
    (hdiag : ∀ j ∈ c4J, DiagSurj G j) :
    RowConstDet c4A c4BPlus G sol 0 :=
  rowConstDet_all_sizes_of_subspaceWitness (0 : Fin 4) c4J (by decide)
    (WSubmodule K c4A 0 c4J) (fun _ => le_rfl) (c4_calibration_BPlus_passes K)
    c4_compatible r G sol honto hdiag

/--
info: 'NcRankPencil.c4_calibration_BPlus_all_sizes_rowConstDet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c4_calibration_BPlus_all_sizes_rowConstDet

end NcRankPencil
