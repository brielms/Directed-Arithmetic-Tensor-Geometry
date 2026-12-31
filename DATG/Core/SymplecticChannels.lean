/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# DATG.Core.SymplecticChannels — Multichannel Traced Symplectic Algebra, Cyclic-Support Bound & Rank Asymmetry

Pure linear-algebraic and polynomial multichannel symplectic engine over arbitrary fields `F`:

1. **Multichannel Traced Symplectic Form (`Section 1`):**
   On `ChanVec V r F = Fin r → Matrix V V F × Matrix V V F`, the commutator-like bilinear product
   `chanBracket x y = ∑ j, ((x j).1 * (y j).2 - (x j).2 * (y j).1)` and its traced form
   `chanSymp V r F x y = (chanBracket x y).trace`. Establishes alternation (including in
   characteristic `2`), nondegeneracy, trace-orthogonal complements `traceOrth`, symplectic
   orthogonal complements `sympOrth`, symplectic rank `sympRank`, monotonicity, radical
   invariance, isotropic codimension bounds, and transpose invariance (`sympRank_map_transposeChan`).
2. **Multichannel Symplectic Dimension Identity (`channel_defect_identity`, `Section 2`):**
   For an isotropic subspace `X`, channel subspaces `Z : Fin s → Submodule F (Matrix V V F)`,
   trace-orthogonal complements `R_a = traceOrth (Z a)`, tuples `P, E` satisfying `[P^a, E^b] = 0`,
   `[P^a, X] ⊆ Z_a`, `[X, E^a] ⊆ Z_a`, left/right channel maps `L, T`, evaluation map `Φ`,
   kernel `K = ker Φ`, intersection `H = X ∩ im L`, and sum `W = X + im L`, proves `H ≤ K`,
   the exact cleared-denominator dimension identity
   `2 dim(K / H) = 2 (r - s) |V|² + 2 dim ker L + 2 codim im Φ + (ρ(im L) - ρ(W⊥))`,
   and the upper bound replacing `ρ(W⊥)` by `ρ(im T)`.
3. **Cyclic-Support Vertex Bound (`cyclic_support_card_le`, `Section 3`):**
   Over any infinite field `F`, with `s = r`, coordinate pattern spaces `Z_a`, row-projection-closed
   isotropic `X` with zero odd diagonals, invertible odd-block stack `B₀ = oddStack P₀`, invertible
   diagonal vertex blocks `diagVertexBlock P₀ i`, and allowed perturbations `P^a = P₀^a + k_a`
   (`k_a ∈ K` for `a ∈ J`), proves that there exists an invertible allowed perturbation `P` with
   `2 * |cyclicVerts| + ρ(im T_E) ≤ 2 * codim im Φ + ρ(im L_P)` via shortest-cycle principal minors
   and multivariate polynomial nonvanishing.
4. **Exact `(16, 14)` Left-Right Trace-Pullback Rank Asymmetry (`left_right_trace_rank_separation_16_14`, `Section 4`):**
   Explicit `n = 4, r = 2` witness over ANY field `F` proving that left and right pullback ranks
   genuinely differ: exact maxima `16` vs `14`, attained on an explicit `{0, 1}` tuple, and
   reversed to `14` vs `16` under transposition.
-/

open Finset Matrix
open scoped BigOperators Classical Matrix

namespace DATG.Core.SymplecticChannels

/-! ## Section 1: Multichannel Traced Symplectic Space & Rank Primitives -/

section SymplecticSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [Field F]

/-- Multichannel paired matrix space `Fin r → Matrix V V F × Matrix V V F`:
`(x j).1` is odd block `j` and `(x j).2` is even block `j`. -/
abbrev ChanVec (V : Type*) (r : ℕ) (F : Type*) :=
  Fin r → Matrix V V F × Matrix V V F

/-- Matrix unit `e_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
def singleMat {α R : Type*} [DecidableEq α] [Zero R] [One R] (a b : α) : Matrix α α R :=
  fun i j => if i = a ∧ j = b then 1 else 0

lemma trace_mul_singleMat {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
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

/-- Channel bracket `[x, y] = ∑ j, (x_{j, odd} * y_{j, even} - x_{j, even} * y_{j, odd})`. -/
def chanBracket {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x y : ChanVec α r R) : Matrix α α R :=
  ∑ j : Fin r, ((x j).1 * (y j).2 - (x j).2 * (y j).1)

/-- Componentwise left multiplication of a channel tuple by a matrix `U`. -/
def leftMulChan {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (U : Matrix α α R) (x : ChanVec α r R) : ChanVec α r R :=
  fun j => (U * (x j).1, U * (x j).2)

/-- Componentwise right multiplication of a channel tuple by a matrix `U`. -/
def rightMulChan {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x : ChanVec α r R) (U : Matrix α α R) : ChanVec α r R :=
  fun j => ((x j).1 * U, (x j).2 * U)

/-- Componentwise transposition of a channel tuple. -/
def transposeChan {α R : Type*} {r : ℕ} (x : ChanVec α r R) : ChanVec α r R :=
  fun j => ((x j).1ᵀ, (x j).2ᵀ)

lemma chanBracket_add_left {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x₁ x₂ y : ChanVec α r R) :
    chanBracket (x₁ + x₂) y = chanBracket x₁ y + chanBracket x₂ y := by
  unfold chanBracket
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
  abel

lemma chanBracket_add_right {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x y₁ y₂ : ChanVec α r R) :
    chanBracket x (y₁ + y₂) = chanBracket x y₁ + chanBracket x y₂ := by
  unfold chanBracket
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
  abel

lemma chanBracket_smul_left {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (c : R) (x y : ChanVec α r R) :
    chanBracket (c • x) y = c • chanBracket x y := by
  unfold chanBracket
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, smul_sub]

lemma chanBracket_smul_right {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (c : R) (x y : ChanVec α r R) :
    chanBracket x (c • y) = c • chanBracket x y := by
  unfold chanBracket
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_sub]

lemma chanBracket_zero_left {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (y : ChanVec α r R) : chanBracket (0 : ChanVec α r R) y = 0 := by
  simp [chanBracket]

lemma chanBracket_zero_right {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x : ChanVec α r R) : chanBracket x (0 : ChanVec α r R) = 0 := by
  simp [chanBracket]

lemma chanBracket_sum_left {α R ι : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (s : Finset ι) (f : ι → ChanVec α r R) (y : ChanVec α r R) :
    chanBracket (∑ i ∈ s, f i) y = ∑ i ∈ s, chanBracket (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [chanBracket_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, chanBracket_add_left, ih, Finset.sum_insert ha]

lemma chanBracket_sum_right {α R ι : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x : ChanVec α r R) (s : Finset ι) (f : ι → ChanVec α r R) :
    chanBracket x (∑ i ∈ s, f i) = ∑ i ∈ s, chanBracket x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chanBracket_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, chanBracket_add_right, ih, Finset.sum_insert ha]

lemma chanBracket_leftMulChan {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (U : Matrix α α R) (x y : ChanVec α r R) :
    chanBracket (leftMulChan U x) y = U * chanBracket x y := by
  unfold chanBracket leftMulChan
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, mul_assoc]

lemma chanBracket_rightMulChan {α R : Type*} [Fintype α] [CommRing R] {r : ℕ}
    (x y : ChanVec α r R) (U : Matrix α α R) :
    chanBracket x (rightMulChan y U) = chanBracket x y * U := by
  unfold chanBracket rightMulChan
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_mul, mul_assoc]

/-- The traced symplectic bilinear form `ω(x, y) = tr [x, y]` on `ChanVec V r F`. -/
def chanSymp (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (F : Type*) [Field F] :
    ChanVec V r F →ₗ[F] ChanVec V r F →ₗ[F] F where
  toFun x :=
    { toFun := fun y => (chanBracket x y).trace
      map_add' := fun y₁ y₂ => by rw [chanBracket_add_right, Matrix.trace_add]
      map_smul' := fun c y => by rw [chanBracket_smul_right, Matrix.trace_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    change (chanBracket (x₁ + x₂) y).trace = (chanBracket x₁ y).trace + (chanBracket x₂ y).trace
    rw [chanBracket_add_left, Matrix.trace_add]
  map_smul' c x := by
    apply LinearMap.ext; intro y
    change (chanBracket (c • x) y).trace = c * (chanBracket x y).trace
    rw [chanBracket_smul_left, Matrix.trace_smul, smul_eq_mul]

lemma chanSymp_apply {r : ℕ} (x y : ChanVec V r F) :
    chanSymp V r F x y = (chanBracket x y).trace := rfl

lemma chanSymp_skew {r : ℕ} (x y : ChanVec V r F) :
    chanSymp V r F x y = -chanSymp V r F y x := by
  simp only [chanSymp_apply, chanBracket, Matrix.trace_sum, Matrix.trace_sub,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_comm (x j).1 (y j).2, Matrix.trace_mul_comm (x j).2 (y j).1]
  ring

lemma chanSymp_self {r : ℕ} (x : ChanVec V r F) :
    chanSymp V r F x x = 0 := by
  simp only [chanSymp_apply, chanBracket, Matrix.trace_sum, Matrix.trace_sub]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.trace_mul_comm (x j).1 (x j).2, sub_self]

lemma chanSymp_nondeg {r : ℕ} {x : ChanVec V r F}
    (h : ∀ y : ChanVec V r F, chanSymp V r F x y = 0) : x = 0 := by
  funext j
  have h1 : (x j).1 = 0 := by
    ext a b
    let y : ChanVec V r F := fun k => if k = j then (0, singleMat b a) else (0, 0)
    have hy := h y
    simp only [chanSymp_apply, chanBracket, Matrix.trace_sum] at hy
    rw [Finset.sum_eq_single j] at hy
    · simp only [y, ↓reduceIte, mul_zero, sub_zero, trace_mul_singleMat] at hy
      exact hy
    · intro k _ hk; simp [y, hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h2 : (x j).2 = 0 := by
    ext a b
    let y : ChanVec V r F := fun k => if k = j then (singleMat b a, 0) else (0, 0)
    have hy := h y
    simp only [chanSymp_apply, chanBracket, Matrix.trace_sum] at hy
    rw [Finset.sum_eq_single j] at hy
    · simp only [y, ↓reduceIte, mul_zero, zero_sub, Matrix.trace_neg, neg_eq_zero,
        trace_mul_singleMat] at hy
      exact hy
    · intro k _ hk; simp [y, hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact Prod.ext h1 h2

lemma chanSymp_transposeChan {r : ℕ} (x y : ChanVec V r F) :
    chanSymp V r F (transposeChan x) (transposeChan y) = chanSymp V r F x y := by
  simp only [chanSymp_apply, chanBracket, transposeChan, Matrix.trace_sum, Matrix.trace_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  have htr : ∀ A B : Matrix V V F, (Aᵀ * Bᵀ).trace = (A * B).trace := fun A B => by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  rw [htr, htr]

/-- Linear equivalence `transposeChan` on `ChanVec V r F`. -/
def transposeChanEquiv (V : Type*) (r : ℕ) (F : Type*) [Field F] :
    ChanVec V r F ≃ₗ[F] ChanVec V r F where
  toFun := transposeChan
  invFun := transposeChan
  left_inv x := by funext j; exact Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)
  right_inv x := by funext j; exact Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)
  map_add' x y := by funext j; exact Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _)
  map_smul' c x := by funext j; exact Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _)

/-- Dimension of `Matrix V V F` over `F`. -/
lemma finrank_matrix_sq (V : Type*) [Fintype V] (F : Type*) [Field F] :
    Module.finrank F (Matrix V V F) = (Fintype.card V) ^ 2 := by
  change Module.finrank F (V → V → F) = (Fintype.card V) ^ 2
  rw [Module.finrank_pi_fintype]
  simp [sq]

/-- Dimension of `ChanVec V r F` over `F`. -/
lemma finrank_chanVec (V : Type*) [Fintype V] (r : ℕ) (F : Type*) [Field F] :
    Module.finrank F (ChanVec V r F) = 2 * r * (Fintype.card V) ^ 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, finrank_matrix_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Trace-pairing linear isomorphism `Matrix V V F →ₗ[F] Dual F (Matrix V V F)`. -/
def tracePairing (V : Type*) [Fintype V] (F : Type*) [Field F] :
    Matrix V V F →ₗ[F] Module.Dual F (Matrix V V F) where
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

/-- Trace-orthogonal complement `Z^⊥ = {U | ∀ M ∈ Z, tr(U M) = 0}`. -/
def traceOrth (Z : Submodule F (Matrix V V F)) : Submodule F (Matrix V V F) where
  carrier := {U | ∀ M ∈ Z, (U * M).trace = 0}
  add_mem' ha hb M hM := by rw [add_mul, Matrix.trace_add, ha M hM, hb M hM, add_zero]
  zero_mem' M _ := by rw [zero_mul, Matrix.trace_zero]
  smul_mem' c U hU M hM := by rw [smul_mul_assoc, Matrix.trace_smul, hU M hM, smul_zero]

lemma mem_traceOrth {Z : Submodule F (Matrix V V F)} {U : Matrix V V F} :
    U ∈ traceOrth Z ↔ ∀ M ∈ Z, (U * M).trace = 0 := Iff.rfl

private lemma dualMap_subtype_surjective {M : Type*} [AddCommGroup M] [Module F M]
    (W : Submodule F M) : Function.Surjective W.subtype.dualMap := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let ret : M →ₗ[F] W := Submodule.projectionOnto W C hC
  have hret : ret.comp W.subtype = LinearMap.id :=
    LinearMap.ext fun w => Submodule.projectionOnto_apply_left hC w
  intro φ
  refine ⟨φ.comp ret, LinearMap.ext fun w => ?_⟩
  change φ (ret w.1) = φ w
  congr 1
  exact LinearMap.congr_fun hret w

/-- Exact trace-orthogonal dimension law over any field `F`: `dim Z^⊥ + dim Z = |V|²`. -/
theorem finrank_traceOrth_add (Z : Submodule F (Matrix V V F)) :
    Module.finrank F (traceOrth Z) + Module.finrank F Z = (Fintype.card V) ^ 2 := by
  have hinj : Function.Injective (tracePairing V F) := by
    intro A B hAB
    apply sub_eq_zero.mp
    ext a b
    have h0 := LinearMap.congr_fun (show tracePairing V F (A - B) = 0 by rw [map_sub, hAB, sub_self])
      (singleMat b a)
    change ((A - B) * singleMat b a).trace = 0 at h0
    rwa [trace_mul_singleMat] at h0
  have hdim_eq : Module.finrank F (Matrix V V F) = Module.finrank F (Module.Dual F (Matrix V V F)) :=
    (Subspace.dual_finrank_eq (K := F) (V := Matrix V V F)).symm
  have hsurj : Function.Surjective (tracePairing V F) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  let ψ : Matrix V V F →ₗ[F] Module.Dual F Z := Z.subtype.dualMap.comp (tracePairing V F)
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

/-- Symplectic orthogonal complement `W^⊥ = {z | ∀ w ∈ W, ω(z, w) = 0}`. -/
def sympOrth {r : ℕ} (W : Submodule F (ChanVec V r F)) : Submodule F (ChanVec V r F) where
  carrier := {z | ∀ w ∈ W, chanSymp V r F z w = 0}
  add_mem' ha hb w hw := by rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c z hz w hw := by rw [map_smul, LinearMap.smul_apply, hz w hw, smul_zero]

lemma mem_sympOrth {r : ℕ} {W : Submodule F (ChanVec V r F)} {z : ChanVec V r F} :
    z ∈ sympOrth W ↔ ∀ w ∈ W, chanSymp V r F z w = 0 := Iff.rfl

/-- Isotropic subspace predicate: `ω` vanishes identically on `X × X`. -/
def IsIsotropic {r : ℕ} (X : Submodule F (ChanVec V r F)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, chanSymp V r F x y = 0

/-- Restriction of `ω` to a subspace `W` as a linear map `W →ₗ[F] Dual F W`. -/
def restrictSymp {r : ℕ} (W : Submodule F (ChanVec V r F)) : W →ₗ[F] Module.Dual F W :=
  W.subtype.dualMap.comp ((chanSymp V r F).comp W.subtype)

/-- Rank `ρ(W)` of the restricted symplectic form `ω|_W`. -/
noncomputable def sympRank {r : ℕ} (W : Submodule F (ChanVec V r F)) : ℕ :=
  Module.finrank F (LinearMap.range (restrictSymp W))

lemma sympRank_add_finrank_inf_orth {r : ℕ} (W : Submodule F (ChanVec V r F)) :
    sympRank W + Module.finrank F (W ⊓ sympOrth W : Submodule F (ChanVec V r F)) =
      Module.finrank F W := by
  have hker : Module.finrank F (LinearMap.ker (restrictSymp W)) =
      Module.finrank F (W ⊓ sympOrth W : Submodule F (ChanVec V r F)) := by
    let e : LinearMap.ker (restrictSymp W) ≃ₗ[F] (W ⊓ sympOrth W : Submodule F (ChanVec V r F)) :=
      { toFun := fun w => ⟨w.1.1, w.1.2, fun z' hz' => LinearMap.congr_fun w.2 ⟨z', hz'⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, LinearMap.ext fun z' => w.2.2 z'.1 z'.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← hker]
  exact LinearMap.finrank_range_add_finrank_ker (restrictSymp W)

lemma finrank_sympOrth_add {r : ℕ} (W : Submodule F (ChanVec V r F)) :
    Module.finrank F (sympOrth W) + Module.finrank F W = 2 * r * (Fintype.card V) ^ 2 := by
  have hinj : Function.Injective (chanSymp V r F) := fun a b hab =>
    sub_eq_zero.mp (chanSymp_nondeg fun y => by
      rw [map_sub, LinearMap.sub_apply, hab, sub_self])
  have hdim_eq : Module.finrank F (ChanVec V r F) = Module.finrank F (Module.Dual F (ChanVec V r F)) :=
    (Subspace.dual_finrank_eq (K := F) (V := ChanVec V r F)).symm
  have hsurj : Function.Surjective (chanSymp V r F) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  let ψ : ChanVec V r F →ₗ[F] Module.Dual F W := W.subtype.dualMap.comp (chanSymp V r F)
  have hψ_surj : Function.Surjective ψ := (dualMap_subtype_surjective W).comp hsurj
  have hker : LinearMap.ker ψ = sympOrth W := by
    ext z
    simp only [LinearMap.mem_ker, mem_sympOrth]
    exact ⟨fun h w hw => LinearMap.congr_fun h ⟨w, hw⟩,
      fun h => LinearMap.ext fun w => h w.1 w.2⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
    hker, finrank_chanVec, add_comm] at hrn
  exact hrn

lemma sympOrth_sympOrth {r : ℕ} (W : Submodule F (ChanVec V r F)) :
    sympOrth (sympOrth W) = W := by
  have hle : W ≤ sympOrth (sympOrth W) := fun z hz z' hz' => by
    rw [chanSymp_skew, hz' z hz, neg_zero]
  have h1 := finrank_sympOrth_add W
  have h2 := finrank_sympOrth_add (sympOrth W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Exact rank difference between `W` and `W^⊥`: `ρ(W) + 2 r |V|² = ρ(W^⊥) + 2 dim W`. -/
lemma sympRank_add_ambient_eq {r : ℕ} (W : Submodule F (ChanVec V r F)) :
    sympRank W + 2 * r * (Fintype.card V) ^ 2 =
      sympRank (sympOrth W) + 2 * Module.finrank F W := by
  have h1 := sympRank_add_finrank_inf_orth W
  have h2 := sympRank_add_finrank_inf_orth (sympOrth W)
  rw [sympOrth_sympOrth, inf_comm] at h2
  have h3 := finrank_sympOrth_add W
  omega

lemma sympRank_mono {r : ℕ} {W' W : Submodule F (ChanVec V r F)} (h : W' ≤ W) :
    sympRank W' ≤ sympRank W := by
  let inc : W' →ₗ[F] W := Submodule.inclusion h
  have hfac : restrictSymp W' = inc.dualMap.comp ((restrictSymp W).comp inc) :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  dsimp only [sympRank]
  rw [hfac]
  calc Module.finrank F (LinearMap.range (inc.dualMap.comp ((restrictSymp W).comp inc)))
      ≤ Module.finrank F (LinearMap.range ((restrictSymp W).comp inc)) := by
        rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
    _ ≤ Module.finrank F (LinearMap.range (restrictSymp W)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

lemma finrank_pullback_symp {r : ℕ} {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (g : U →ₗ[F] ChanVec V r F) :
    Module.finrank F (LinearMap.range (g.dualMap.comp ((chanSymp V r F).comp g))) =
      sympRank (LinearMap.range g) := by
  let gR : U →ₗ[F] LinearMap.range g := g.rangeRestrict
  have hgR_surj : Function.Surjective gR := fun y =>
    ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩
  have hfac : g.dualMap.comp ((chanSymp V r F).comp g) =
      gR.dualMap.comp ((restrictSymp (LinearMap.range g)).comp gR) :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hdual_inj : Function.Injective gR.dualMap := fun φ ψ h => LinearMap.ext fun w => by
    obtain ⟨u, rfl⟩ := hgR_surj w
    exact LinearMap.congr_fun h u
  rw [hfac, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hgR_surj)]
  exact (Submodule.equivMapOfInjective gR.dualMap hdual_inj _).symm.finrank_eq

lemma sympRank_sup_of_le_orth {r : ℕ} {W₁ W₂ : Submodule F (ChanVec V r F)}
    (h2 : W₂ ≤ sympOrth (W₁ ⊔ W₂)) :
    sympRank (W₁ ⊔ W₂) = sympRank W₁ := by
  let g : (W₁ × W₂) →ₗ[F] ChanVec V r F := W₁.subtype.coprod W₂.subtype
  have hrg : LinearMap.range g = W₁ ⊔ W₂ := by
    apply le_antisymm
    · rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left x₁.2) (Submodule.mem_sup_right x₂.2)
    · intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
  rw [← hrg, ← finrank_pullback_symp g]
  have hmap_eq : g.dualMap.comp ((chanSymp V r F).comp g) =
      (LinearMap.fst F W₁ W₂).dualMap.comp ((restrictSymp W₁).comp (LinearMap.fst F W₁ W₂)) := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    apply LinearMap.ext; rintro ⟨y₁, y₂⟩
    change chanSymp V r F (x₁.1 + x₂.1) (y₁.1 + y₂.1) = chanSymp V r F x₁.1 y₁.1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have h1 : chanSymp V r F x₁.1 y₂.1 = 0 := by
      rw [chanSymp_skew, h2 y₂.2 x₁.1 (Submodule.mem_sup_left x₁.2), neg_zero]
    have h2' : chanSymp V r F x₂.1 y₁.1 = 0 := h2 x₂.2 y₁.1 (Submodule.mem_sup_left y₁.2)
    have h3 : chanSymp V r F x₂.1 y₂.1 = 0 := h2 x₂.2 y₂.1 (Submodule.mem_sup_right y₂.2)
    rw [h1, h2', h3]; ring
  rw [hmap_eq]
  have hfst_surj : Function.Surjective (LinearMap.fst F W₁ W₂) := fun x => ⟨(x, 0), rfl⟩
  have hdual_inj : Function.Injective (LinearMap.fst F W₁ W₂).dualMap := fun φ ψ h =>
    LinearMap.ext fun x => LinearMap.congr_fun h (x, 0)
  rw [LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hfst_surj)]
  exact (Submodule.equivMapOfInjective _ hdual_inj _).symm.finrank_eq

/-- Symplectic rank is subadditive on `ω`-orthogonal sums `W₁ ⊔ W₂`. -/
lemma sympRank_sup_le_of_orth {r : ℕ} {W₁ W₂ : Submodule F (ChanVec V r F)}
    (horth : W₁ ≤ sympOrth W₂) :
    sympRank (W₁ ⊔ W₂) ≤ sympRank W₁ + sympRank W₂ := by
  let g : (W₁ × W₂) →ₗ[F] ChanVec V r F := W₁.subtype.coprod W₂.subtype
  have hrg : LinearMap.range g = W₁ ⊔ W₂ := by
    apply le_antisymm
    · rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left x₁.2) (Submodule.mem_sup_right x₂.2)
    · intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
  rw [← hrg, ← finrank_pullback_symp g]
  let f1 : (W₁ × W₂) →ₗ[F] Module.Dual F (W₁ × W₂) :=
    (LinearMap.fst F W₁ W₂).dualMap.comp ((restrictSymp W₁).comp (LinearMap.fst F W₁ W₂))
  let f2 : (W₁ × W₂) →ₗ[F] Module.Dual F (W₁ × W₂) :=
    (LinearMap.snd F W₁ W₂).dualMap.comp ((restrictSymp W₂).comp (LinearMap.snd F W₁ W₂))
  have hsum : g.dualMap.comp ((chanSymp V r F).comp g) = f1 + f2 := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    apply LinearMap.ext; rintro ⟨y₁, y₂⟩
    change chanSymp V r F (x₁.1 + x₂.1) (y₁.1 + y₂.1) =
      chanSymp V r F x₁.1 y₁.1 + chanSymp V r F x₂.1 y₂.1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have h12 : chanSymp V r F x₁.1 y₂.1 = 0 := horth x₁.2 y₂.1 y₂.2
    have h21 : chanSymp V r F x₂.1 y₁.1 = 0 := by
      rw [chanSymp_skew, horth y₁.2 x₂.1 x₂.2, neg_zero]
    rw [h12, h21]; ring
  have hle_sup : LinearMap.range (f1 + f2) ≤ LinearMap.range f1 ⊔ LinearMap.range f2 := by
    rintro _ ⟨p, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨p, rfl⟩) (Submodule.mem_sup_right ⟨p, rfl⟩)
  have hr1 : Module.finrank F (LinearMap.range f1) = sympRank W₁ := by
    have hsurj : Function.Surjective (LinearMap.fst F W₁ W₂) := fun x => ⟨(x, 0), rfl⟩
    have hinj : Function.Injective (LinearMap.fst F W₁ W₂).dualMap := fun _ _ h =>
      LinearMap.ext fun x => LinearMap.congr_fun h (x, 0)
    dsimp only [f1]
    rw [LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    exact (Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq
  have hr2 : Module.finrank F (LinearMap.range f2) = sympRank W₂ := by
    have hsurj : Function.Surjective (LinearMap.snd F W₁ W₂) := fun x => ⟨(0, x), rfl⟩
    have hinj : Function.Injective (LinearMap.snd F W₁ W₂).dualMap := fun _ _ h =>
      LinearMap.ext fun x => LinearMap.congr_fun h (0, x)
    dsimp only [f2]
    rw [LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    exact (Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq
  rw [hsum]
  have hsup_le : Module.finrank F (LinearMap.range f1 ⊔ LinearMap.range f2 : Submodule F _) ≤
      Module.finrank F (LinearMap.range f1) + Module.finrank F (LinearMap.range f2) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f1) (LinearMap.range f2)
    omega
  calc Module.finrank F (LinearMap.range (f1 + f2))
      ≤ Module.finrank F (LinearMap.range f1 ⊔ LinearMap.range f2 : Submodule F _) :=
        Submodule.finrank_mono hle_sup
    _ ≤ Module.finrank F (LinearMap.range f1) + Module.finrank F (LinearMap.range f2) :=
        hsup_le
    _ = sympRank W₁ + sympRank W₂ := by rw [hr1, hr2]

set_option maxSynthPendingDepth 3 in
/-- If `W₀ ≤ W` is isotropic, then `sympRank W ≤ 2 * (dim W - dim W₀)`. -/
lemma sympRank_le_two_mul_codim_of_isotropic {r : ℕ} {W₀ W : Submodule F (ChanVec V r F)}
    (hle : W₀ ≤ W) (hiso : IsIsotropic W₀) :
    sympRank W ≤ 2 * (Module.finrank F W - Module.finrank F W₀) := by
  have hdim_le : Module.finrank F W₀ ≤ Module.finrank F W := Submodule.finrank_mono hle
  let f : W →ₗ[F] Module.Dual F W := restrictSymp W
  let K₀ : Submodule F W := W₀.comap W.subtype
  have hK₀_dim : Module.finrank F K₀ = Module.finrank F W₀ := by
    let e : K₀ ≃ₗ[F] W₀ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  -- Image of `K₀` under `f` lands in the kernel of `K₀.subtype.dualMap`, which has dim `dim W - dim W₀`.
  have hmap_le : K₀.map f ≤ LinearMap.ker K₀.subtype.dualMap := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.ext; intro y
    exact hiso x.1 hx y.1 y.2
  have hker_dim : Module.finrank F (LinearMap.ker K₀.subtype.dualMap) + Module.finrank F K₀ =
      Module.finrank F W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker K₀.subtype.dualMap
    rw [LinearMap.range_eq_top.mpr (dualMap_subtype_surjective K₀), finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, add_comm] at hrn
    exact hrn
  have hmap_dim : Module.finrank F (K₀.map f) ≤ Module.finrank F W - Module.finrank F W₀ := by
    have h1 := Submodule.finrank_mono hmap_le
    omega
  -- Pick a complement `C` of `K₀` in `W`; then `range f = K₀.map f ⊔ C.map f`.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K₀
  have hC_dim : Module.finrank F C = Module.finrank F W - Module.finrank F W₀ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    omega
  have hrg_eq : LinearMap.range f = K₀.map f ⊔ C.map f := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  dsimp only [sympRank]
  change Module.finrank F (LinearMap.range f) ≤ _
  rw [hrg_eq]
  have hle_sup := Submodule.finrank_sup_add_finrank_inf_eq (K₀.map f) (C.map f)
  have hC_map := Submodule.finrank_map_le f C
  omega

/-- Symplectic rank is invariant under componentwise transposition. -/
lemma sympRank_map_transposeChan {r : ℕ} (W : Submodule F (ChanVec V r F)) :
    sympRank (W.map (transposeChanEquiv V r F).toLinearMap) = sympRank W := by
  let e := transposeChanEquiv V r F
  let g : W →ₗ[F] ChanVec V r F := e.toLinearMap.comp W.subtype
  have hrg : LinearMap.range g = W.map e.toLinearMap := by
    ext z
    simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  rw [← hrg, ← finrank_pullback_symp g]
  have heq : g.dualMap.comp ((chanSymp V r F).comp g) = restrictSymp W := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact chanSymp_transposeChan x.1 y.1
  rw [heq]; rfl

end SymplecticSpace

/-! ## Section 2: Multichannel Symplectic Dimension Identity (7.1) -/

section ChannelIdentity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [Field F]

/-- Left multiplication operator `L(U) = ∑_a U_a P^a` on `∀ a, Z_a^⊥`. -/
def channelL {r s : ℕ} (Z : Fin s → Submodule F (Matrix V V F))
    (P : Fin s → ChanVec V r F) :
    (∀ a : Fin s, traceOrth (Z a)) →ₗ[F] ChanVec V r F where
  toFun U := ∑ a : Fin s, leftMulChan (U a).1 (P a)
  map_add' U₁ U₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    funext j; exact Prod.ext (add_mul _ _ _) (add_mul _ _ _)
  map_smul' c U := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    funext j; exact Prod.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)

/-- Right multiplication operator `T(U) = ∑_a E^a U_a` on `∀ a, Z_a^⊥`. -/
def channelT {r s : ℕ} (Z : Fin s → Submodule F (Matrix V V F))
    (E : Fin s → ChanVec V r F) :
    (∀ a : Fin s, traceOrth (Z a)) →ₗ[F] ChanVec V r F where
  toFun U := ∑ a : Fin s, rightMulChan (E a) (U a).1
  map_add' U₁ U₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    funext j; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' c U := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    funext j; exact Prod.ext (mul_smul_comm _ _ _) (mul_smul_comm _ _ _)

/-- Evaluation operator `Φ(x) = ([x, E^a])_a` from `X` into `∀ a, Z_a`. -/
def channelPhi {r s : ℕ} (Z : Fin s → Submodule F (Matrix V V F))
    (X : Submodule F (ChanVec V r F)) (E : Fin s → ChanVec V r F)
    (hXE : ∀ a : Fin s, ∀ x ∈ X, chanBracket x (E a) ∈ Z a) :
    X →ₗ[F] (∀ a : Fin s, Z a) where
  toFun x a := ⟨chanBracket x.1 (E a), hXE a x.1 x.2⟩
  map_add' x y := funext fun a => Subtype.ext (chanBracket_add_left x.1 y.1 (E a))
  map_smul' c x := funext fun a => Subtype.ext (chanBracket_smul_left c x.1 (E a))

/-- Ambient kernel `K = {x ∈ X | ∀ a, [x, E^a] = 0}` inside `ChanVec V r F`. -/
def channelKer {r s : ℕ} (X : Submodule F (ChanVec V r F))
    (E : Fin s → ChanVec V r F) : Submodule F (ChanVec V r F) where
  carrier := {x | x ∈ X ∧ ∀ a : Fin s, chanBracket x (E a) = 0}
  add_mem' ha hb := ⟨X.add_mem ha.1 hb.1, fun a => by rw [chanBracket_add_left, ha.2 a, hb.2 a, add_zero]⟩
  zero_mem' := ⟨X.zero_mem, fun a => chanBracket_zero_left (E a)⟩
  smul_mem' c x hx := ⟨X.smul_mem c hx.1, fun a => by rw [chanBracket_smul_left, hx.2 a, smul_zero]⟩

omit [DecidableEq V] in
lemma channelKer_eq_map_ker_phi {r s : ℕ} (Z : Fin s → Submodule F (Matrix V V F))
    (X : Submodule F (ChanVec V r F)) (E : Fin s → ChanVec V r F)
    (hXE : ∀ a : Fin s, ∀ x ∈ X, chanBracket x (E a) ∈ Z a) :
    channelKer X E = (LinearMap.ker (channelPhi Z X E hXE)).map X.subtype := by
  ext x
  simp only [channelKer, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
  constructor
  · rintro ⟨hxX, hbr⟩
    refine ⟨⟨x, hxX⟩, funext fun a => Subtype.ext (hbr a), rfl⟩
  · rintro ⟨⟨y, hyX⟩, hker, rfl⟩
    refine ⟨hyX, fun a => ?_⟩
    have := congrFun hker a
    exact congrArg Subtype.val this

/-- **Multichannel Symplectic Dimension Identity (Equation 7.1):**
Under `X` isotropic, `[P^a, E^b] = 0`, `[P^a, X] ⊆ Z_a`, `[X, E^a] ⊆ Z_a`, let
`K = channelKer X E`, `H = X ⊓ im L`, `W = X ⊔ im L`, and `codim Φ = dim ((∀ a, Z a) ⧸ im Φ)`.
Then `H ≤ K`,
`2 dim(K/H) = 2 (r - s) |V|² + 2 dim ker L + 2 codim im Φ + (ρ(im L) - ρ(W^⊥))`,
and replacing `ρ(W^⊥)` by `ρ(im T)` gives an upper bound (stated in both exact `ℕ` and `ℤ` forms). -/
theorem channel_defect_identity {r s : ℕ}
    (Z : Fin s → Submodule F (Matrix V V F))
    (X : Submodule F (ChanVec V r F))
    (P E : Fin s → ChanVec V r F)
    (hIso : IsIsotropic X)
    (hPE : ∀ a b : Fin s, chanBracket (P a) (E b) = 0)
    (hPX : ∀ a : Fin s, ∀ x ∈ X, chanBracket (P a) x ∈ Z a)
    (hXE : ∀ a : Fin s, ∀ x ∈ X, chanBracket x (E a) ∈ Z a) :
    let L := channelL Z P
    let T := channelT Z E
    let Φ := channelPhi Z X E hXE
    let K := channelKer X E
    let H := X ⊓ LinearMap.range L
    let W := X ⊔ LinearMap.range L
    let dimKH := Module.finrank F (K ⧸ H.comap K.subtype)
    let codimPhi := Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ)
    H ≤ K ∧
    (2 * dimKH + 2 * s * (Fintype.card V) ^ 2 + sympRank (sympOrth W) =
      2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
        2 * codimPhi + sympRank (LinearMap.range L)) ∧
    ((2 : ℤ) * (dimKH : ℤ) =
      2 * ((r : ℤ) - (s : ℤ)) * ((Fintype.card V : ℤ) ^ 2) +
        2 * (Module.finrank F (LinearMap.ker L) : ℤ) +
        2 * (codimPhi : ℤ) +
        ((sympRank (LinearMap.range L) : ℤ) - (sympRank (sympOrth W) : ℤ))) ∧
    (2 * dimKH + 2 * s * (Fintype.card V) ^ 2 + sympRank (LinearMap.range T) ≤
      2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
        2 * codimPhi + sympRank (LinearMap.range L)) := by
  dsimp only
  let L := channelL Z P
  let T := channelT Z E
  let Φ := channelPhi Z X E hXE
  let K := channelKer X E
  let H := X ⊓ LinearMap.range L
  let W := X ⊔ LinearMap.range L
  -- 1. `H ≤ K` by cross vanishing `[P^a, E^b] = 0`.
  have hHK : H ≤ K := by
    rintro x ⟨hxX, ⟨U, rfl⟩⟩
    refine ⟨hxX, fun b => ?_⟩
    change chanBracket (∑ a : Fin s, leftMulChan (U a).1 (P a)) (E b) = 0
    rw [chanBracket_sum_left]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [chanBracket_leftMulChan, hPE a b, mul_zero]
  -- 2. `X ≤ sympOrth W`, hence `sympRank W = sympRank (range L)`.
  have hX_orth : X ≤ sympOrth W := by
    intro x hxX z hzW
    rcases Submodule.mem_sup.mp hzW with ⟨x', hx'X, w, ⟨U, rfl⟩, rfl⟩
    rw [map_add, hIso x hxX x' hx'X, zero_add, chanSymp_skew]
    change -(chanBracket (∑ a : Fin s, leftMulChan (U a).1 (P a)) x).trace = 0
    rw [chanBracket_sum_left, Matrix.trace_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [chanBracket_leftMulChan]
    exact (U a).2 _ (hPX a x hxX)
  have hrank_W : sympRank W = sympRank (LinearMap.range L) := by
    have hcomm : W = LinearMap.range L ⊔ X := sup_comm _ _
    rw [hcomm, sympRank_sup_of_le_orth (hcomm ▸ hX_orth)]
  -- 3. `range T ≤ sympOrth W`, hence `sympRank (range T) ≤ sympRank (sympOrth W)`.
  have hT_orth : LinearMap.range T ≤ sympOrth W := by
    rintro _ ⟨U, rfl⟩ z hzW
    rcases Submodule.mem_sup.mp hzW with ⟨x, hxX, w, ⟨U', rfl⟩, rfl⟩
    rw [map_add]
    have h1 : chanSymp V r F (T U) x = 0 := by
      rw [chanSymp_skew]
      change -(chanBracket x (∑ a : Fin s, rightMulChan (E a) (U a).1)).trace = 0
      rw [chanBracket_sum_right, Matrix.trace_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [chanBracket_rightMulChan, Matrix.trace_mul_comm]
      exact (U a).2 _ (hXE a x hxX)
    have h2 : chanSymp V r F (T U) (L U') = 0 := by
      rw [chanSymp_skew]
      change -(chanBracket (∑ a : Fin s, leftMulChan (U' a).1 (P a))
        (∑ b : Fin s, rightMulChan (E b) (U b).1)).trace = 0
      rw [chanBracket_sum_left, Matrix.trace_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [chanBracket_sum_right, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [chanBracket_leftMulChan, chanBracket_rightMulChan, hPE a b, zero_mul, mul_zero,
        Matrix.trace_zero]
    rw [h1, h2, add_zero]
  have hrank_T : sympRank (LinearMap.range T) ≤ sympRank (sympOrth W) := sympRank_mono hT_orth
  -- 4. Assemble the six exact dimension equations.
  have hmod : Module.finrank F W + Module.finrank F H =
      Module.finrank F X + Module.finrank F (LinearMap.range L) :=
    Submodule.finrank_sup_add_finrank_inf_eq X (LinearMap.range L)
  have hrnL : Module.finrank F (LinearMap.range L) + Module.finrank F (LinearMap.ker L) =
      Module.finrank F (∀ a : Fin s, traceOrth (Z a)) :=
    LinearMap.finrank_range_add_finrank_ker L
  have hRZ : Module.finrank F (∀ a : Fin s, traceOrth (Z a)) +
      Module.finrank F (∀ a : Fin s, Z a) = s * (Fintype.card V) ^ 2 := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← Finset.sum_add_distrib]
    simp_rw [finrank_traceOrth_add]
    simp [Finset.sum_const, smul_eq_mul]
  have hrnPhi : Module.finrank F (LinearMap.range Φ) + Module.finrank F (LinearMap.ker Φ) =
      Module.finrank F X :=
    LinearMap.finrank_range_add_finrank_ker Φ
  have hK_dim : Module.finrank F K = Module.finrank F (LinearMap.ker Φ) := by
    have hEq : K = (LinearMap.ker Φ).map X.subtype := channelKer_eq_map_ker_phi Z X E hXE
    exact (LinearEquiv.ofEq K _ hEq).finrank_eq.trans (Submodule.finrank_map_subtype_eq _ _)
  have hcodim : Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ) +
      Module.finrank F (LinearMap.range Φ) = Module.finrank F (∀ a : Fin s, Z a) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range Φ)
  have hKH_dim : Module.finrank F (K ⧸ H.comap K.subtype) + Module.finrank F H =
      Module.finrank F K := by
    have hq := Submodule.finrank_quotient_add_finrank (H.comap K.subtype)
    have hcomap : Module.finrank F (H.comap K.subtype) = Module.finrank F H := by
      let e : H.comap K.subtype ≃ₗ[F] H :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hHK x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rwa [hcomap] at hq
  have hsymp := sympRank_add_ambient_eq W
  rw [hrank_W] at hsymp
  have h2s : 2 * s * (Fintype.card V) ^ 2 = 2 * (s * (Fintype.card V) ^ 2) := by ring
  have hnat :
      2 * Module.finrank F (K ⧸ H.comap K.subtype) + 2 * s * (Fintype.card V) ^ 2 +
          sympRank (sympOrth W) =
        2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
          2 * Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ) +
          sympRank (LinearMap.range L) := by
    omega
  refine ⟨hHK, hnat, ?_, ?_⟩
  · have hz :
        ((2 * Module.finrank F (K ⧸ H.comap K.subtype) + 2 * s * (Fintype.card V) ^ 2 +
            sympRank (sympOrth W) : ℕ) : ℤ) =
        ((2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
            2 * Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ) +
            sympRank (LinearMap.range L) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hz
    linarith
  · change 2 * Module.finrank F (K ⧸ H.comap K.subtype) + 2 * s * (Fintype.card V) ^ 2 +
        sympRank (LinearMap.range T) ≤
      2 * r * (Fintype.card V) ^ 2 + 2 * Module.finrank F (LinearMap.ker L) +
        2 * Module.finrank F ((∀ a : Fin s, Z a) ⧸ LinearMap.range Φ) +
        sympRank (LinearMap.range L)
    omega

end ChannelIdentity

/-! ## Section 3: Cyclic-Support Vertex Count Bound (7.2, §7.1) -/

section CyclicSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coordinate pattern subspace `{M : Matrix V V F | ∀ i j, ¬ pat i j → M i j = 0}`. -/
def coordMatSubspace (F : Type*) [Field F] (pat : V → V → Prop) :
    Submodule F (Matrix V V F) where
  carrier := {M | ∀ i j, ¬ pat i j → M i j = 0}
  add_mem' ha hb i j h := by simp [ha i j h, hb i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM i j h := by simp [hM i j h]

omit [Fintype V] [DecidableEq V] in
lemma mem_coordMatSubspace {F : Type*} [Field F] {pat : V → V → Prop} {M : Matrix V V F} :
    M ∈ coordMatSubspace F pat ↔ ∀ i j, ¬ pat i j → M i j = 0 := Iff.rfl

lemma mem_traceOrth_coordMatSubspace {F : Type*} [Field F] {pat : V → V → Prop}
    {U : Matrix V V F} :
    U ∈ traceOrth (coordMatSubspace F pat) ↔ ∀ i j, pat j i → U i j = 0 := by
  constructor
  · intro hU i j hpat
    have hZ : singleMat j i ∈ coordMatSubspace F pat := fun a b hnot => by
      dsimp [singleMat]; split_ifs with h
      · exact (hnot (h.1 ▸ h.2 ▸ hpat)).elim
      · rfl
    have htr := hU _ hZ
    rwa [trace_mul_singleMat] at htr
  · intro hzero M hM
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : pat j i
    · rw [hzero i j h, zero_mul]
    · rw [hM j i h, mul_zero]

/-- Row projection of a matrix onto a single row `i : V`. -/
def rowProjMat {R : Type*} [Zero R] (i : V) (M : Matrix V V R) : Matrix V V R :=
  fun a b => if a = i then M a b else 0

/-- Row projection of a channel tuple onto a single row `i : V` simultaneously in all channels. -/
def rowProjChan {r : ℕ} {R : Type*} [Zero R] (i : V) (x : ChanVec V r R) : ChanVec V r R :=
  fun h => (rowProjMat i (x h).1, rowProjMat i (x h).2)

lemma rowProjMat_mul {R : Type*} [CommRing R] (i : V) (A B : Matrix V V R) :
    rowProjMat i A * B = rowProjMat i (A * B) := by
  ext a b
  simp only [Matrix.mul_apply, rowProjMat]
  split_ifs with ha
  · rfl
  · simp

lemma chanBracket_rowProjChan {r : ℕ} {R : Type*} [CommRing R]
    (i : V) (x y : ChanVec V r R) :
    chanBracket (rowProjChan i x) y = rowProjMat i (chanBracket x y) := by
  ext a b
  simp only [chanBracket, rowProjChan, rowProjMat, Matrix.sum_apply, Matrix.sub_apply]
  split_ifs with ha
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [rowProjMat_mul, rowProjMat, ha]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [rowProjMat_mul, rowProjMat, ha]

/-- Horizontal concatenation `x_o : Matrix V (Fin r × V) R` of odd blocks of `x`. -/
def oddBlocks {r : ℕ} {R : Type*} (x : ChanVec V r R) : Matrix V (Fin r × V) R :=
  fun i p => (x p.1).1 i p.2

/-- Stacked odd blocks `B_P : Matrix (Fin r × V) (Fin r × V) R` of `P : Fin r → ChanVec V r R`. -/
def oddStack {r : ℕ} {R : Type*} (P : Fin r → ChanVec V r R) :
    Matrix (Fin r × V) (Fin r × V) R :=
  fun p q => (P p.1 q.1).1 p.2 q.2

/-- Diagonal `r × r` vertex block of `P` at vertex `i : V`. -/
def diagVertexBlock {r : ℕ} {R : Type*} (P : Fin r → ChanVec V r R) (i : V) :
    Matrix (Fin r) (Fin r) R :=
  fun a h => (P a h).1 i i

/-- Row-stacking of `U : Fin r → Matrix V V R` as `Matrix V (Fin r × V) R`. -/
def rowStack {r : ℕ} {R : Type*} (U : Fin r → Matrix V V R) : Matrix V (Fin r × V) R :=
  fun i p => U p.1 i p.2

lemma oddBlocks_channelL {r : ℕ} {F : Type*} [Field F]
    (Z : Fin r → Submodule F (Matrix V V F)) (P : Fin r → ChanVec V r F)
    (U : ∀ a : Fin r, traceOrth (Z a)) :
    oddBlocks (channelL Z P U) = rowStack (fun a => (U a).1) * oddStack P := by
  ext i ⟨h, k⟩
  simp only [oddBlocks, channelL, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Fintype.sum_prod_type, rowStack, oddStack]
  rw [Finset.sum_apply, Prod.fst_sum]
  simp only [Matrix.sum_apply, leftMulChan, Matrix.mul_apply]

lemma channelL_injective_of_isUnit_oddStack {r : ℕ} {F : Type*} [Field F]
    (Z : Fin r → Submodule F (Matrix V V F)) (P : Fin r → ChanVec V r F)
    (hB : IsUnit (oddStack P)) :
    Function.Injective (channelL Z P) := by
  rw [injective_iff_map_eq_zero]
  intro U hU
  have h1 : rowStack (fun a => (U a).1) * oddStack P = 0 := by
    rw [← oddBlocks_channelL, hU]; ext i p; rfl
  have h2 := congrArg (· * (oddStack P)⁻¹) h1
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
    Matrix.mul_one, Matrix.zero_mul] at h2
  funext a; apply Subtype.ext; ext i l
  exact congrFun (congrFun h2 i) (a, l)

/-- Allowed perturbation predicate: `P a = P₀ a + k a` with `k a ∈ K` for `a ∈ J` and `0` outside. -/
def IsAllowedUpdate {r : ℕ} {F : Type*} [Field F]
    (P₀ : Fin r → ChanVec V r F) (J : Finset (Fin r))
    (K : Submodule F (ChanVec V r F)) (P : Fin r → ChanVec V r F) : Prop :=
  ∃ k : Fin r → ChanVec V r F,
    (∀ a ∈ J, k a ∈ K) ∧ (∀ a ∉ J, k a = 0) ∧ ∀ a : Fin r, P a = P₀ a + k a

/-- Normalized support graph edge `i → j`: some `x ∈ K` and `a ∈ J` have
`(x_o * B₀⁻¹) i (a, j) ≠ 0`. -/
def normSupportAdj {r : ℕ} {F : Type*} [Field F]
    (P₀ : Fin r → ChanVec V r F) (J : Finset (Fin r))
    (K : Submodule F (ChanVec V r F)) (i j : V) : Prop :=
  ∃ x ∈ K, ∃ a ∈ J, (oddBlocks x * (oddStack P₀)⁻¹) i (a, j) ≠ 0

/-- A vertex `i` is cyclic in `(V, adj)` if there is a directed closed walk of length `m ≥ 1`
through `i` (loops `m = 1` allowed). -/
def IsCyclicVert (adj : V → V → Prop) (i : V) : Prop :=
  ∃ (m : ℕ) (hm : 1 ≤ m) (c : Fin m → V),
    c ⟨0, by omega⟩ = i ∧
    ∀ t : Fin m, adj (c t) (c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)

/-- Finset of all cyclic vertices of `(V, adj)`. -/
noncomputable def cyclicVerts (adj : V → V → Prop) : Finset V :=
  Finset.univ.filter (IsCyclicVert adj)

/-- Any nonzero multivariate polynomial over an infinite field has a nonvanishing evaluation. -/
theorem exists_eval_ne_zero_of_infinite {σ F : Type*} [Field F] [Infinite F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ y : σ → F, MvPolynomial.eval y p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun y => by rw [h y, map_zero])

/-- If every row of `M` outside `Set.range α` is the standard basis row `e_γ`, then
`M.det = (M.submatrix α α).det`. -/
private lemma det_eq_submatrix_det_of_offRange_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {m : ℕ} (α : Fin m ↪ ι) (M : Matrix ι ι R)
    (hoff : ∀ γ : ι, γ ∉ Set.range α → ∀ δ : ι, M γ δ = if γ = δ then 1 else 0) :
    M.det = (M.submatrix α α).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  let S : Finset ι := Finset.univ.map α
  let eSub : Fin m ≃ {x : ι // x ∈ S} :=
    { toFun := fun t => ⟨α t, Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x => (Finset.mem_map.mp x.2).choose
      left_inv := fun t => α.injective (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)).choose_spec.2
      right_inv := fun x => Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  let embedPerm : Equiv.Perm (Fin m) → Equiv.Perm ι := fun τ =>
    Equiv.Perm.ofSubtype (eSub.permCongr τ)
  have hembed_apply : ∀ (τ : Equiv.Perm (Fin m)) (t : Fin m),
      embedPerm τ (α t) = α (τ t) := by
    intro τ t
    dsimp [embedPerm]
    have hmem : α t ∈ S := Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hmem]
    change (eSub (τ (eSub.symm ⟨α t, hmem⟩))).1 = α (τ t)
    have hsym : eSub.symm ⟨α t, hmem⟩ = t := eSub.symm_apply_apply t
    rw [hsym]; rfl
  have hembed_off : ∀ (τ : Equiv.Perm (Fin m)) (γ : ι), γ ∉ S → embedPerm τ γ = γ :=
    fun τ γ hγ => Equiv.Perm.ofSubtype_apply_of_not_mem _ hγ
  have hembed_sign : ∀ τ : Equiv.Perm (Fin m), Equiv.Perm.sign (embedPerm τ) = Equiv.Perm.sign τ := by
    intro τ
    dsimp [embedPerm]
    rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  have hembed_inj : Function.Injective embedPerm := by
    intro τ₁ τ₂ h
    apply Equiv.ext; intro t
    have h1 := Equiv.congr_fun h (α t)
    rw [hembed_apply, hembed_apply] at h1
    exact α.injective h1
  let good : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ => ∀ γ : ι, γ ∉ S → σ γ = γ
  have hsum_good : ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ γ : ι, M (σ γ) γ =
      ∑ σ ∈ good, Equiv.Perm.sign σ • ∏ γ : ι, M (σ γ) γ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨γ, hγS, hne⟩ := hnot
    have hγ_range : γ ∉ Set.range α := by
      rintro ⟨t, rfl⟩; exact hγS (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    have hprod0 : ∏ δ : ι, M (σ δ) δ = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm γ)) ?_
      rw [Equiv.apply_symm_apply, hoff γ hγ_range (σ.symm γ)]
      have hne' : γ ≠ σ.symm γ := fun h => hne (by simpa using congrArg σ h)
      simp [hne']
    rw [hprod0, smul_zero]
  rw [hsum_good]
  symm
  refine Finset.sum_bij (fun τ _ => embedPerm τ) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ hγ => hembed_off τ γ hγ⟩
  · intro τ₁ _ τ₂ _ h; exact hembed_inj h
  · intro σ hσ
    have hfix : ∀ γ : ι, γ ∉ S → σ γ = γ := (Finset.mem_filter.mp hσ).2
    have hmemS : ∀ x : ι, σ x ∈ S ↔ x ∈ S := by
      intro x
      constructor
      · intro hσx; by_contra hnot
        rw [hfix x hnot] at hσx; exact hnot hσx
      · intro hx; by_contra hnot
        have hfix' : σ (σ x) = σ x := hfix (σ x) hnot
        have hxeq : σ x = x := σ.injective hfix'
        rw [hxeq] at hnot
        exact hnot hx
    let σSub : Equiv.Perm {x : ι // x ∈ S} := Equiv.Perm.subtypePerm σ hmemS
    let τ : Equiv.Perm (Fin m) := eSub.symm.permCongr σSub
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ S
    · rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
      rw [hembed_apply]
      change α (eSub.symm ⟨σ (eSub t).1, _⟩) = σ (α t)
      have h1 : (eSub (eSub.symm ⟨σ (eSub t).1, (hmemS _).mpr (eSub t).2⟩)).1 = σ (α t) := by
        rw [Equiv.apply_symm_apply]; rfl
      exact h1
    · rw [hembed_off τ x hx, hfix x hx]
  · intro τ _
    rw [hembed_sign]
    congr 1
    rw [← Finset.prod_mul_prod_compl S]
    have hcompl : ∏ γ ∈ Sᶜ, M (embedPerm τ γ) γ = 1 := by
      refine Finset.prod_eq_one fun γ hγ => ?_
      have hnotS : γ ∉ S := Finset.mem_compl.mp hγ
      have hnotR : γ ∉ Set.range α := by
        rintro ⟨t, rfl⟩; exact hnotS (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      rw [hembed_off τ γ hnotS, hoff γ hnotR γ, ite_eq_left rfl]
    rw [hcompl, mul_one]
    dsimp [S]
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [hembed_apply]

/-- Single-row determinant formula: when `M` is invertible, replacing row `α` of `M` by `v` gives
`det (M.updateRow α v) = (v ᵥ* M⁻¹) α * det M`. -/
private lemma det_updateRow_eq_vecMul_inv_mul_det {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] (M : Matrix ι ι F) (hM : IsUnit M) (α : ι) (v : ι → F) :
    (M.updateRow α v).det = (Matrix.vecMul v M⁻¹ α) * M.det := by
  have hdet_u : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let Q : Matrix ι ι F := M.updateRow α v * M⁻¹
  have hQ_det : Q.det = Matrix.vecMul v M⁻¹ α := by
    let emb : Fin 1 ↪ ι := ⟨fun _ => α, fun a b _ => Subsingleton.elim a b⟩
    have hoff : ∀ γ : ι, γ ∉ Set.range emb → ∀ δ : ι, Q γ δ = if γ = δ then 1 else 0 := by
      intro γ hγ δ
      have hne : γ ≠ α := fun h => hγ ⟨0, h.symm⟩
      have hmul : Q γ δ = (M * M⁻¹) γ δ := by
        simp only [Q, Matrix.mul_apply, Matrix.updateRow_apply, hne, ↓reduceIte]
      rw [hmul, Matrix.mul_nonsing_inv M hdet_u, Matrix.one_apply]
    have h1 := det_eq_submatrix_det_of_offRange_eq_one emb Q hoff
    rw [h1, Matrix.det_fin_one]
    change (M.updateRow α v * M⁻¹) α α = Matrix.vecMul v M⁻¹ α
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hmul_det : Q.det = (M.updateRow α v).det * (M⁻¹).det := Matrix.det_mul _ _
  have hinv_det : (M⁻¹).det * M.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul M hdet_u, Matrix.det_one]
  calc (M.updateRow α v).det
      = (M.updateRow α v).det * ((M⁻¹).det * M.det) := by rw [hinv_det, mul_one]
    _ = ((M.updateRow α v).det * (M⁻¹).det) * M.det := by ring
    _ = Q.det * M.det := by rw [hmul_det]
    _ = (Matrix.vecMul v M⁻¹ α) * M.det := by rw [hQ_det]

omit [Fintype V] [DecidableEq V] in
/-- Shortest-cycle principal minor nonvanishing: if `c : Fin m → V` is a shortest cycle through
`c 0` in `(V, adj)`, and `A : Matrix (Fin m) (Fin m) F` has `A t u ≠ 0 → adj (c t) (c u)` and
`A t (next t) ≠ 0`, then `A.det ≠ 0`. -/
private lemma shortest_cycle_det_ne_zero {F : Type*} [Field F] {adj : V → V → Prop}
    {m : ℕ} (hm : 1 ≤ m) (c : Fin m → V)
    (hmin : ∀ (m' : ℕ) (hm' : 1 ≤ m'), m' < m → ¬ ∃ c' : Fin m' → V,
      c' ⟨0, by omega⟩ = c ⟨0, by omega⟩ ∧
      ∀ t : Fin m', adj (c' t) (c' ⟨(t.1 + 1) % m', Nat.mod_lt _ (by omega)⟩))
    (hstep : ∀ t : Fin m, adj (c t) (c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (A : Matrix (Fin m) (Fin m) F)
    (hsupp : ∀ t u : Fin m, A t u ≠ 0 → adj (c t) (c u))
    (hcycle_nz : ∀ t : Fin m, A t ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ≠ 0) :
    A.det ≠ 0 := by
  let nxt : Equiv.Perm (Fin m) :=
    { toFun := fun t => ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun t => ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun t => by
        apply Fin.ext; dsimp only
        by_cases h : t.1 + 1 < m
        · rw [Nat.mod_eq_of_lt h]
          have : t.1 + 1 + m - 1 = t.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
        · have ht : t.1 = m - 1 := by omega
          rw [show t.1 + 1 = m by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega), ht]
      right_inv := fun t => by
        apply Fin.ext; dsimp only
        by_cases h : t.1 = 0
        · have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h, h1, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have h1 : (t.1 + m - 1) % m = t.1 - 1 := by
            rw [show t.1 + m - 1 = (t.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt t.2] }
  -- Key no-shortcut property from minimality of `m`.
  have hno_jump : ∀ t u : Fin m, adj (c t) (c u) →
      (u.1 = 0 → t.1 + 1 = m) ∧ (0 < u.1 → u.1 ≤ t.1 + 1) := by
    intro t u hadj
    constructor
    · intro hu0
      by_contra hne
      have hlt : t.1 + 1 < m := by omega
      apply hmin (t.1 + 1) (by omega) hlt
      refine ⟨fun k => c ⟨k.1, by omega⟩, rfl, fun k => ?_⟩
      by_cases hk : k.1 < t.1
      · have hm1 : (k.1 + 1) % (t.1 + 1) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hm1, hm2] using hstep ⟨k.1, by omega⟩
      · have hkt : k.1 = t.1 := by omega
        have hm1 : (k.1 + 1) % (t.1 + 1) = 0 := by rw [hkt, Nat.mod_self]
        have hu_eq : (⟨0, by omega⟩ : Fin m) = u := Fin.ext hu0.symm
        simpa [hm1, hkt, hu_eq] using hadj
    · intro hu_pos
      by_contra hgt
      push Not at hgt
      let L : ℕ := (t.1 + 1) + (m - u.1)
      have hL_pos : 1 ≤ L := by omega
      have hL_lt : L < m := by omega
      apply hmin L hL_pos hL_lt
      let c' : Fin L → V := fun k =>
        if k.1 ≤ t.1 then c ⟨k.1, by omega⟩ else c ⟨k.1 - (t.1 + 1) + u.1, by omega⟩
      refine ⟨c', by simp [c'], fun k => ?_⟩
      by_cases hk1 : k.1 < t.1
      · have hmod : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hmodm : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have ha : k.1 ≤ t.1 := by omega
        have hb : k.1 + 1 ≤ t.1 := by omega
        simpa [c', hmod, hmodm, ha, hb] using hstep ⟨k.1, by omega⟩
      · by_cases hk2 : k.1 = t.1
        · have hmod : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have ha : t.1 ≤ t.1 := le_rfl
          have hb : ¬ t.1 + 1 ≤ t.1 := by omega
          have hsub : t.1 + 1 - (t.1 + 1) + u.1 = u.1 := by omega
          simpa [c', hk2, hmod, ha, hb, hsub] using hadj
        · by_cases hk3 : k.1 + 1 < L
          · have hmod : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hk3
            have ha : ¬ k.1 ≤ t.1 := by omega
            have hb : ¬ k.1 + 1 ≤ t.1 := by omega
            have hidx : k.1 - (t.1 + 1) + u.1 + 1 < m := by omega
            have hmodm : (k.1 - (t.1 + 1) + u.1 + 1) % m = k.1 + 1 - (t.1 + 1) + u.1 := by
              rw [Nat.mod_eq_of_lt hidx]; omega
            simpa [c', hmod, ha, hb, hmodm] using hstep ⟨k.1 - (t.1 + 1) + u.1, by omega⟩
          · have hkeq : k.1 + 1 = L := by omega
            have hmod : (k.1 + 1) % L = 0 := by rw [hkeq, Nat.mod_self]
            have ha : ¬ k.1 ≤ t.1 := by omega
            have hidx : k.1 - (t.1 + 1) + u.1 = m - 1 := by omega
            have hmodm : (m - 1 + 1) % m = 0 := by
              rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            simpa [c', hmod, ha, hidx, hmodm] using hstep ⟨m - 1, by omega⟩
  -- Hence `nxt.symm` is the unique permutation with nonzero Leibniz term in `A.det`
  -- (since Mathlib's `Matrix.det_apply` uses `A (σ t) t`, i.e., `σ = nxt.symm`!).
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single nxt.symm]
  · have hprod_ne : ∏ t : Fin m, A (nxt.symm t) t ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
      have h1 := hcycle_nz (nxt.symm t)
      have h2 : (⟨((nxt.symm t).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t :=
        Equiv.apply_symm_apply nxt t
      rwa [h2] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign nxt.symm) with h1 | h1
    · rw [h1]; simpa using hprod_ne
    · rw [h1]; simpa using neg_ne_zero.mpr hprod_ne
  · intro σ _ hne
    suffices h0 : ∏ t : Fin m, A (σ t) t = 0 by rw [h0, smul_zero]
    by_contra hprod_ne
    have hall_adj : ∀ t : Fin m, adj (c t) (c (σ.symm t)) := fun t => by
      have hnz : A t (σ.symm t) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp hprod_ne (σ.symm t) (Finset.mem_univ _)
        rwa [Equiv.apply_symm_apply] at this
      exact hsupp t (σ.symm t) hnz
    apply hne
    have hσinv : σ.symm = nxt := by
      by_cases hm1 : m = 1
      · subst hm1; apply Equiv.ext; intro x; exact Subsingleton.elim _ _
      · have hval : ∀ k : ℕ, (hk : k < m - 1) → (σ.symm ⟨k, by omega⟩).1 = k + 1 := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            have hnj := hno_jump ⟨k, by omega⟩ (σ.symm ⟨k, by omega⟩) (hall_adj ⟨k, by omega⟩)
            have hne0 : (σ.symm ⟨k, by omega⟩).1 ≠ 0 := fun h0 => by
              have := hnj.1 h0; dsimp only at this; omega
            have hle : (σ.symm ⟨k, by omega⟩).1 ≤ k + 1 := hnj.2 (by omega)
            by_contra hlt_ne
            have hlt : (σ.symm ⟨k, by omega⟩).1 ≤ k := by omega
            let j : ℕ := (σ.symm ⟨k, by omega⟩).1 - 1
            have hj_eq := ih j (by omega) (by omega)
            have hfin_eq : σ.symm ⟨j, by omega⟩ = σ.symm ⟨k, by omega⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (σ.symm.injective hfin_eq)
            dsimp at this; omega
        ext t
        by_cases ht : t.1 < m - 1
        · rw [hval t.1 ht]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        · have hteq : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hteq]
          have hzero : (σ.symm ⟨m - 1, by omega⟩).1 = 0 := by
            by_contra hpos
            let j : ℕ := (σ.symm ⟨m - 1, by omega⟩).1 - 1
            have hj_lt : j < m - 1 := by omega
            have hj_eq := hval j hj_lt
            have hfin_eq : σ.symm ⟨j, by omega⟩ = σ.symm ⟨m - 1, by omega⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (σ.symm.injective hfin_eq)
            dsimp at this; omega
          rw [hzero]
          change 0 = (m - 1 + 1) % m
          rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    exact Equiv.symm_bijective.injective (by simpa using hσinv)
  · intro hm'; exact (hm' (Finset.mem_univ _)).elim

omit [Fintype V] [DecidableEq V] in
private lemma shortest_cycle_injective {adj : V → V → Prop}
    {m : ℕ} (hm : 1 ≤ m) (c : Fin m → V)
    (hm_min : ∀ (m' : ℕ) (hm' : 1 ≤ m'), m' < m → ¬ ∃ c' : Fin m' → V,
      c' ⟨0, by omega⟩ = c ⟨0, by omega⟩ ∧
      ∀ t : Fin m', adj (c' t) (c' ⟨(t.1 + 1) % m', Nat.mod_lt _ (by omega)⟩))
    (hcstep : ∀ t : Fin m, adj (c t) (c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    Function.Injective c := by
  intro t₁ t₂ heq
  by_contra hne
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · exact this (t₁ := t₂) (t₂ := t₁) heq.symm (Ne.symm hne) (by omega)
  by_cases ht10 : t₁.1 = 0
  · have hlt_m : t₂.1 < m := t₂.2
    apply hm_min t₂.1 (by omega) hlt_m
    refine ⟨fun k => c ⟨k.1, by omega⟩, rfl, fun k => ?_⟩
    by_cases hk : k.1 + 1 < t₂.1
    · have hm1 : (k.1 + 1) % t₂.1 = k.1 + 1 := Nat.mod_eq_of_lt hk
      have hm2 : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hm1, hm2] using hcstep ⟨k.1, by omega⟩
    · have hkeq : k.1 + 1 = t₂.1 := by omega
      have hm1 : (k.1 + 1) % t₂.1 = 0 := by rw [hkeq, Nat.mod_self]
      have hm2 : (k.1 + 1) % m = t₂.1 := by rw [hkeq, Nat.mod_eq_of_lt t₂.2]
      have ht1_eq : (⟨0, by omega⟩ : Fin m) = t₁ := Fin.ext ht10.symm
      have h1 := hcstep ⟨k.1, by omega⟩
      simpa [hm1, hm2, ht1_eq, heq] using h1
  · let L : ℕ := t₁.1 + (m - t₂.1)
    apply hm_min L (by omega) (by omega)
    let c' : Fin L → V := fun k =>
      if k.1 < t₁.1 then c ⟨k.1, by omega⟩ else c ⟨k.1 - t₁.1 + t₂.1, by omega⟩
    refine ⟨c', by simp [c', show 0 < t₁.1 by omega], fun k => ?_⟩
    by_cases hk1 : k.1 + 1 < t₁.1
    · have hm1 : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have ha : k.1 < t₁.1 := by omega
      simpa [c', hm1, hm2, ha, hk1] using hcstep ⟨k.1, by omega⟩
    · by_cases hk2 : k.1 + 1 = t₁.1
      · have hm1 : (k.1 + 1) % L = t₁.1 := by rw [hk2, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (k.1 + 1) % m = t₁.1 := by rw [hk2, Nat.mod_eq_of_lt t₁.2]
        have ha : k.1 < t₁.1 := by omega
        have hb : ¬ t₁.1 < t₁.1 := by omega
        have hsub : t₁.1 - t₁.1 + t₂.1 = t₂.1 := by omega
        have h1 := hcstep ⟨k.1, by omega⟩
        simpa [c', hm1, hm2, ha, hb, hsub, ← heq] using h1
      · by_cases hk3 : k.1 + 1 < L
        · have hm1 : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hk3
          have ha : ¬ k.1 < t₁.1 := by omega
          have hb : ¬ k.1 + 1 < t₁.1 := by omega
          have hidx : k.1 - t₁.1 + t₂.1 + 1 < m := by omega
          have hm2 : (k.1 - t₁.1 + t₂.1 + 1) % m = k.1 + 1 - t₁.1 + t₂.1 := by
            rw [Nat.mod_eq_of_lt hidx]; omega
          simpa [c', hm1, ha, hb, hm2] using hcstep ⟨k.1 - t₁.1 + t₂.1, by omega⟩
        · have hkeq : k.1 + 1 = L := by omega
          have hm1 : (k.1 + 1) % L = 0 := by rw [hkeq, Nat.mod_self]
          have ha : ¬ k.1 < t₁.1 := by omega
          have hb : 0 < t₁.1 := by omega
          have hidx : k.1 - t₁.1 + t₂.1 = m - 1 := by omega
          have hm2 : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          simpa [c', hm1, ha, hb, hidx, hm2] using hcstep ⟨m - 1, by omega⟩

/-- Coefficient of `∏ t : Fin (m - 1), X t` in the determinant of the `m × m` matrix whose
row `0` is `C (A 0 u)` and row `t + 1` is `δ_{t+1, u} + X t * C (A (t+1) u)` equals `A.det`. -/
private lemma coeff_prod_det_row_update {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) F) :
    let N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m - 1)) F) := fun t u =>
      if h : t.1 = 0 then MvPolynomial.C (A t u)
      else (if t = u then 1 else 0) + MvPolynomial.X ⟨t.1 - 1, by omega⟩ * MvPolynomial.C (A t u)
    N.det.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.det := by
  intro N
  let ones : Fin (m - 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  rw [Matrix.det_apply, Matrix.det_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.coeff_smul]
  congr 1
  -- Separate factor `t = σ.symm 0` (wait: factor `u` with `σ u = 0`) vs all other `u`.
  -- Reindex the product by `t = σ u` (`u = σ.symm t`)!
  have hprod_reidx : ∏ u : Fin m, N (σ u) u = ∏ t : Fin m, N t (σ.symm t) :=
    Fintype.prod_equiv σ _ _ fun u => by simp
  have hprod_reidxA : ∏ u : Fin m, A (σ u) u = ∏ t : Fin m, A t (σ.symm t) :=
    Fintype.prod_equiv σ _ _ fun u => by simp
  rw [hprod_reidx, hprod_reidxA]
  -- Split off `t = ⟨0, hm⟩`.
  let t0 : Fin m := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin m => N t (σ.symm t)) (Finset.mem_univ t0),
    ← Finset.mul_prod_erase Finset.univ (fun t : Fin m => A t (σ.symm t)) (Finset.mem_univ t0)]
  have hN0 : N t0 (σ.symm t0) = MvPolynomial.C (A t0 (σ.symm t0)) := by simp [N, t0]
  rw [hN0, MvPolynomial.coeff_C_mul]
  congr 1
  -- Reindex `Finset.univ.erase t0` by `k : Fin (m - 1) ↦ ⟨k.1 + 1, _⟩`.
  let emb : Fin (m - 1) → Fin m := fun k => ⟨k.1 + 1, by omega⟩
  have herase : Finset.univ.erase t0 = Finset.univ.image emb := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hne
      have hpos : 0 < t.1 := by
        by_contra h0; exact hne (Fin.ext (by dsimp only [t0]; omega))
      exact ⟨⟨t.1 - 1, by omega⟩, Fin.ext (by dsimp only [emb]; omega)⟩
    · rintro ⟨k, rfl⟩ h
      have := congrArg Fin.val h; dsimp [emb, t0] at this; omega
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [emb] at this; omega)
  rw [herase, Finset.prod_image (fun a _ b _ h => hemb_inj h),
    Finset.prod_image (fun a _ b _ h => hemb_inj h)]
  -- Now we need `[∏ X_k] ∏ k, (C (b k) + C (a k) * X k) = ∏ k, a k`.
  have hfactor : ∀ k : Fin (m - 1),
      N (emb k) (σ.symm (emb k)) =
        MvPolynomial.C (if emb k = σ.symm (emb k) then (1 : F) else 0) +
          MvPolynomial.C (A (emb k) (σ.symm (emb k))) * MvPolynomial.X k := by
    intro k
    dsimp only [N, emb]
    rw [dite_eq_right (Nat.succ_ne_zero k.1)]
    have hsub : (⟨k.1 + 1 - 1, by omega⟩ : Fin (m - 1)) = k := Fin.ext (by dsimp only; omega)
    rw [hsub]
    split_ifs <;> simp [mul_comm]
  simp_rw [hfactor]
  -- Expand `∏ k, (C (b k) + C (a k) * X k)` via `Finset.prod_add`!
  let bF : Fin (m - 1) → F := fun k => if emb k = σ.symm (emb k) then 1 else 0
  let aF : Fin (m - 1) → F := fun k => A (emb k) (σ.symm (emb k))
  change (∏ k : Fin (m - 1), (MvPolynomial.C (bF k) + MvPolynomial.C (aF k) * MvPolynomial.X k)).coeff ones =
    ∏ k : Fin (m - 1), aF k
  rw [Finset.prod_add, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (∅ : Finset (Fin (m - 1)))]
  · simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    have hmono : ∀ k : Fin (m - 1),
        MvPolynomial.C (aF k) * MvPolynomial.X k =
          MvPolynomial.monomial (Finsupp.single k 1) (aF k) := fun k => by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmono]
    have hprod_mono : ∀ (s : Finset (Fin (m - 1))),
        ∏ k ∈ s, MvPolynomial.monomial (Finsupp.single k 1) (aF k) =
          MvPolynomial.monomial (∑ k ∈ s, Finsupp.single k 1) (∏ k ∈ s, aF k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
          MvPolynomial.monomial_mul_monomial]
    rw [hprod_mono Finset.univ, MvPolynomial.coeff_monomial]
    have hsum_eq : ∑ k : Fin (m - 1), Finsupp.single k 1 = ones := by
      ext k; simp [ones, Finsupp.single_apply]
    rw [ite_eq_left hsum_eq]
  · intro s _ hs_ne
    have hmono : ∀ k : Fin (m - 1),
        MvPolynomial.C (aF k) * MvPolynomial.X k =
          MvPolynomial.monomial (Finsupp.single k 1) (aF k) := fun k => by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmono]
    have hprod_mono : ∀ (t : Finset (Fin (m - 1))),
        ∏ k ∈ t, MvPolynomial.monomial (Finsupp.single k 1) (aF k) =
          MvPolynomial.monomial (∑ k ∈ t, Finsupp.single k 1) (∏ k ∈ t, aF k) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
          MvPolynomial.monomial_mul_monomial]
    rw [hprod_mono (Finset.univ \ s), ← map_prod MvPolynomial.C, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    have hne_exp : ∑ k ∈ Finset.univ \ s, Finsupp.single k 1 ≠ ones := by
      obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
      intro hEq
      have h1 := congrFun (congrArg DFunLike.coe hEq) k₀
      have hnot : k₀ ∉ Finset.univ \ s := fun h => (Finset.mem_sdiff.mp h).2 hk₀
      simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply, hnot] at h1
    rw [ite_eq_right hne_exp, mul_zero]
  · intro hm'; exact (hm' (Finset.mem_univ _)).elim

/-- **Cyclic-Support Vertex Bound (Equation 7.2, §7.1):**
Over any infinite field `F`, with `s = r`, coordinate pattern spaces `Z_a = coordMatSubspace F (Zpat a)`,
isotropic `X` closed under row projection with zero odd diagonals, invertible `oddStack P₀` and
invertible `diagVertexBlock P₀ i`, and allowed updates `P a = P₀ a + k a` (`k a ∈ K` for `a ∈ J`),
there exists an allowed perturbation `P` with `IsUnit (oddStack P)` such that
`2 * |cyclicVerts| + ρ(im T_E) ≤ 2 * codim im Φ + ρ(im L_P)` (and `|cyclicVerts| ≤ dim(K / H_P)`). -/
theorem cyclic_support_card_le {r : ℕ} {F : Type*} [Field F] [Infinite F]
    (Zpat : Fin r → V → V → Prop)
    (X : Submodule F (ChanVec V r F))
    (P₀ E : Fin r → ChanVec V r F)
    (J : Finset (Fin r))
    (hIso : IsIsotropic X)
    (hRowX : ∀ i : V, ∀ x ∈ X, rowProjChan i x ∈ X)
    (hDiagX : ∀ x ∈ X, ∀ h : Fin r, ∀ i : V, (x h).1 i i = 0)
    (hPE : ∀ a b : Fin r, chanBracket (P₀ a) (E b) = 0)
    (hP₀X : ∀ a : Fin r, ∀ x ∈ X, chanBracket (P₀ a) x ∈ coordMatSubspace F (Zpat a))
    (hXE : ∀ a : Fin r, ∀ x ∈ X, chanBracket x (E a) ∈ coordMatSubspace F (Zpat a))
    (hKX : ∀ a ∈ J, ∀ k ∈ channelKer X E, ∀ x ∈ X,
      chanBracket k x ∈ coordMatSubspace F (Zpat a))
    (hP₀_odd : ∀ a h : Fin r, ∀ i j : V, i ≠ j → ¬ Zpat a i j → (P₀ a h).1 i j = 0)
    (hK_odd : ∀ a ∈ J, ∀ k ∈ channelKer X E, ∀ h : Fin r, ∀ i j : V,
      i ≠ j → ¬ Zpat a i j → (k h).1 i j = 0)
    (hB₀ : IsUnit (oddStack P₀))
    (hDiagP₀ : ∀ i : V, IsUnit (diagVertexBlock P₀ i)) :
    let Z : Fin r → Submodule F (Matrix V V F) := fun a => coordMatSubspace F (Zpat a)
    let K := channelKer X E
    let Φ := channelPhi Z X E hXE
    let T := channelT Z E
    let C := cyclicVerts (normSupportAdj P₀ J K)
    ∃ P : Fin r → ChanVec V r F,
      IsAllowedUpdate P₀ J K P ∧
      IsUnit (oddStack P) ∧
      C.card ≤ Module.finrank F (K ⧸ (X ⊓ LinearMap.range (channelL Z P)).comap K.subtype) ∧
      2 * C.card + sympRank (LinearMap.range T) ≤
        2 * Module.finrank F ((∀ a : Fin r, Z a) ⧸ LinearMap.range Φ) +
          sympRank (LinearMap.range (channelL Z P)) := by
  dsimp only
  let Z : Fin r → Submodule F (Matrix V V F) := fun a => coordMatSubspace F (Zpat a)
  let K := channelKer X E
  let Φ := channelPhi Z X E hXE
  let T := channelT Z E
  let adj := normSupportAdj P₀ J K
  let C := cyclicVerts adj
  -- Row projection preserves `K`.
  have hRowK : ∀ i : V, ∀ x ∈ K, rowProjChan i x ∈ K := by
    intro i x hx
    refine ⟨hRowX i x hx.1, fun b => ?_⟩
    rw [chanBracket_rowProjChan, hx.2 b]
    ext a c; simp [rowProjMat]
  -- Choose a finite basis of `K`.
  let dK : ℕ := Module.finrank F K
  let bK : Module.Basis (Fin dK) F K := Module.finBasis F K
  let σ := {a : Fin r // a ∈ J} × Fin dK
  -- Evaluate an assignment `y : σ → F` into an allowed perturbation `P_of y`.
  let kOf : (σ → F) → Fin r → ChanVec V r F := fun y a =>
    if ha : a ∈ J then ∑ l : Fin dK, y (⟨a, ha⟩, l) • (bK l).1 else 0
  let POf : (σ → F) → Fin r → ChanVec V r F := fun y a => P₀ a + kOf y a
  have hPOf_allowed : ∀ y : σ → F, IsAllowedUpdate P₀ J K (POf y) := fun y =>
    ⟨kOf y,
      fun a ha => by
        dsimp [kOf]; rw [dite_eq_left ha]
        exact Submodule.sum_mem K fun l _ => K.smul_mem _ (bK l).2,
      fun a ha => by dsimp [kOf]; rw [dite_eq_right ha],
      fun _ => rfl⟩
  -- Universal odd-stack matrix `B_univ` over `MvPolynomial σ F`.
  let R := MvPolynomial σ F
  let BUniv : Matrix (Fin r × V) (Fin r × V) R := fun p q =>
    MvPolynomial.C ((P₀ p.1 q.1).1 p.2 q.2) +
      if ha : p.1 ∈ J then
        ∑ l : Fin dK, MvPolynomial.X (⟨p.1, ha⟩, l) * MvPolynomial.C (((bK l).1 q.1).1 p.2 q.2)
      else 0
  have hBUniv_eval : ∀ y : σ → F, BUniv.map (MvPolynomial.eval y) = oddStack (POf y) := by
    intro y
    ext ⟨a, i⟩ ⟨h, j⟩
    change MvPolynomial.eval y (BUniv (a, i) (h, j)) = (P₀ a h).1 i j + (kOf y a h).1 i j
    dsimp only [BUniv, kOf]
    rw [map_add, MvPolynomial.eval_C]
    apply congrArg ((P₀ a h).1 i j + ·)
    by_cases ha : a ∈ J
    · rw [dite_eq_left ha, dite_eq_left ha, map_sum, Finset.sum_apply, Prod.fst_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Matrix.smul_apply]
    · rw [dite_eq_right ha, dite_eq_right ha, map_zero]; rfl
  have hp0_ne : BUniv.det ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval (0 : σ → F) BUniv.det = (oddStack P₀).det := by
      rw [RingHom.map_det]
      change (BUniv.map (MvPolynomial.eval (0 : σ → F))).det = (oddStack P₀).det
      rw [hBUniv_eval 0]
      have hP0 : POf 0 = P₀ := by funext a; simp [POf, kOf]
      rw [hP0]
    rw [h0, map_zero] at hev
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hB₀).ne_zero hev.symm
  -- For each cyclic vertex `i ∈ C`, extract a shortest cycle, a row-supported witness `w_i ∈ K`,
  -- a channel `a_i ∈ J`, and prove the single-row update determinant polynomial `q_i` is nonzero!
  have hex_witness : ∀ i ∈ C, ∃ (w : ChanVec V r F) (a : Fin r),
      w ∈ K ∧ (∀ j : V, j ≠ i → ∀ h : Fin r, ∀ k : V, (w h).1 j k = 0) ∧
      a ∈ J ∧
      (BUniv.updateRow (a, i) (fun col => MvPolynomial.C (oddBlocks w i col))).det ≠ 0 := by
    intro i hiC
    have hcyc_i : IsCyclicVert adj i := (Finset.mem_filter.mp hiC).2
    let m : ℕ := Nat.find hcyc_i
    obtain ⟨hm, c, hc0, hcstep⟩ := Nat.find_spec hcyc_i
    have hm_min : ∀ (m' : ℕ) (hm' : 1 ≤ m'), m' < m → ¬ ∃ c' : Fin m' → V,
        c' ⟨0, by omega⟩ = c ⟨0, by omega⟩ ∧
        ∀ t : Fin m', adj (c' t) (c' ⟨(t.1 + 1) % m', Nat.mod_lt _ (by omega)⟩) := by
      intro m' hm' hlt ⟨c', hc'0, hc'step⟩
      exact Nat.find_min hcyc_i hlt ⟨hm', c', hc'0.trans hc0, hc'step⟩
    have hc_inj : Function.Injective c := shortest_cycle_injective hm c hm_min hcstep
    -- For each `t : Fin m`, extract a row-supported witness `wt t ∈ K` and next channel `anxt t ∈ J`.
    have hstep_w : ∀ t : Fin m, ∃ (w : ChanVec V r F) (a : Fin r),
        w ∈ K ∧ (∀ j : V, j ≠ c t → ∀ h : Fin r, ∀ k : V, (w h).1 j k = 0) ∧
        a ∈ J ∧
        (oddBlocks w * (oddStack P₀)⁻¹) (c t) (a, c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠ 0 := by
      intro t
      obtain ⟨x, hxK, a, haJ, hnz⟩ := hcstep t
      refine ⟨rowProjChan (c t) x, a, hRowK (c t) x hxK, ?_, haJ, ?_⟩
      · intro j hj h k; simp [rowProjChan, rowProjMat, hj]
      · convert hnz using 1
        simp only [Matrix.mul_apply, oddBlocks, rowProjChan, rowProjMat, ↓reduceIte]
        rfl
    choose wt anxt hwtK hwt_row hanxtJ hwt_nz using hstep_w
    -- Assign channel `ach t ∈ J` to vertex `c t` from its incoming edge `prev t → t`.
    let prev : Fin m → Fin m := fun t => ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : ∀ t : Fin m,
        (⟨((prev t).1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
      intro t; apply Fin.ext; dsimp only [prev]
      by_cases h0 : t.1 = 0
      · have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h0, h1, show m - 1 + 1 = m by omega, Nat.mod_self]
      · have h1 : (t.1 + m - 1) % m = t.1 - 1 := by
          rw [show t.1 + m - 1 = (t.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt t.2]
    let ach : Fin m → Fin r := fun t => anxt (prev t)
    have hachJ : ∀ t : Fin m, ach t ∈ J := fun t => hanxtJ (prev t)
    have hwt_nz' : ∀ t : Fin m,
        (oddBlocks (wt t) * (oddStack P₀)⁻¹) (c t)
          (ach ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩,
            c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠ 0 := by
      intro t
      have hpr : prev ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = t := by
        apply Fin.ext; dsimp [prev]
        by_cases h : t.1 + 1 < m
        · rw [Nat.mod_eq_of_lt h, show t.1 + 1 + m - 1 = t.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
        · have ht : t.1 = m - 1 := by omega
          rw [show t.1 + 1 = m by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega), ht]
      dsimp [ach]; rw [hpr]; exact hwt_nz t
    let t0 : Fin m := ⟨0, by omega⟩
    have hc0' : c t0 = i := hc0
    refine ⟨wt t0, ach t0, hwtK t0, fun j hj h k => hwt_row t0 j (hc0'.symm ▸ hj) h k,
      hachJ t0, ?_⟩
    -- Build the `m × m` normalized update matrix `A` and prove `A.det ≠ 0`.
    let α : Fin m ↪ Fin r × V :=
      ⟨fun t => (ach t, c t), fun t₁ t₂ h => hc_inj (congrArg Prod.snd h)⟩
    let A : Matrix (Fin m) (Fin m) F := fun t u =>
      (oddBlocks (wt t) * (oddStack P₀)⁻¹) (c t) (α u)
    have hA_det : A.det ≠ 0 :=
      shortest_cycle_det_ne_zero hm c hm_min hcstep A
        (fun t u hnz => ⟨wt t, hwtK t, ach u, hachJ u, hnz⟩) hwt_nz'
    -- Specialize `R = MvPolynomial σ F` into `S := MvPolynomial (Fin (m - 1)) F`!
    let S := MvPolynomial (Fin (m - 1)) F
    let emb : Fin (m - 1) → Fin m := fun k => ⟨k.1 + 1, by omega⟩
    let specVar : σ → S := fun ⟨⟨a, _⟩, l⟩ =>
      ∑ k : Fin (m - 1),
        if ach (emb k) = a then
          MvPolynomial.X k * MvPolynomial.C (bK.repr ⟨wt (emb k), hwtK (emb k)⟩ l)
        else 0
    let φ : R →+* S := MvPolynomial.eval₂Hom MvPolynomial.C specVar
    intro hdet0
    have hφ0 : φ (BUniv.updateRow (ach t0, i)
        (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).det = 0 := by
      rw [hdet0, map_zero]
    -- Compute `M_spec := (BUniv.updateRow ...).map φ * ((oddStack P₀)⁻¹.map C)`.
    let B₀invS : Matrix (Fin r × V) (Fin r × V) S := (oddStack P₀)⁻¹.map MvPolynomial.C
    let Mspec : Matrix (Fin r × V) (Fin r × V) S :=
      ((BUniv.updateRow (ach t0, i)
        (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) * B₀invS
    -- Show `Mspec` has standard basis rows outside `Set.range α`, and `Mspec.submatrix α α = N`!
    have hφ_BUniv : ∀ (a : Fin r) (v : V) (q : Fin r × V),
        φ (BUniv (a, v) q) = MvPolynomial.C ((oddStack P₀) (a, v) q) +
          ∑ k : Fin (m - 1), if α (emb k) = (a, v) then
            MvPolynomial.X k * MvPolynomial.C (oddBlocks (wt (emb k)) (c (emb k)) q)
          else 0 := by
      intro a v q
      dsimp only [BUniv, φ]
      rw [map_add, MvPolynomial.eval₂Hom_C]
      congr 1
      by_cases ha : a ∈ J
      · rw [dite_eq_left ha, map_sum]
        have hterm : ∀ l : Fin dK,
            MvPolynomial.eval₂Hom MvPolynomial.C specVar
              (MvPolynomial.X (⟨a, ha⟩, l) * MvPolynomial.C (((bK l).1 q.1).1 v q.2)) =
            ∑ k : Fin (m - 1),
              (if ach (emb k) = a then
                MvPolynomial.X k *
                  MvPolynomial.C (bK.repr ⟨wt (emb k), hwtK (emb k)⟩ l * ((bK l).1 q.1).1 v q.2)
              else 0) := fun l => by
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [mul_assoc, map_mul]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hch : ach (emb k) = a
        · simp_rw [ite_eq_left hch]
          have hrepr : ∑ l : Fin dK,
              bK.repr ⟨wt (emb k), hwtK (emb k)⟩ l * ((bK l).1 q.1).1 v q.2 =
              ((wt (emb k) q.1).1 v q.2) := by
            have hval := congrArg (fun z : K => (z.1 q.1).1 v q.2)
              (bK.sum_repr ⟨wt (emb k), hwtK (emb k)⟩)
            simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Prod.fst_sum,
              Matrix.sum_apply, Pi.smul_apply, Prod.smul_fst, Matrix.smul_apply,
              smul_eq_mul] at hval
            exact hval
          have hsum_k : ∑ l : Fin dK,
              MvPolynomial.X k *
                MvPolynomial.C (bK.repr ⟨wt (emb k), hwtK (emb k)⟩ l * ((bK l).1 q.1).1 v q.2) =
              MvPolynomial.X k * MvPolynomial.C ((wt (emb k) q.1).1 v q.2) := by
            rw [← Finset.mul_sum, ← map_sum, hrepr]
          rw [hsum_k]
          by_cases hv : c (emb k) = v
          · have hα : α (emb k) = (a, v) := Prod.ext hch hv
            rw [ite_eq_left hα, hv]; rfl
          · have hα : α (emb k) ≠ (a, v) := fun h => hv (congrArg Prod.snd h)
            rw [ite_eq_right hα, hwt_row (emb k) v (Ne.symm hv) q.1 q.2, map_zero, mul_zero]
        · have hα : α (emb k) ≠ (a, v) := fun h => hch (congrArg Prod.fst h)
          simp [hch, hα]
      · rw [dite_eq_right ha, map_zero]
        symm; refine Finset.sum_eq_zero fun k _ => ?_
        have hα : α (emb k) ≠ (a, v) := fun h => by
          have h1 : ach (emb k) = a := congrArg Prod.fst h
          rw [← h1] at ha
          exact ha (hachJ (emb k))
        rw [ite_eq_right hα]
    have hP₀_mul_inv : ∀ p q : Fin r × V,
        ∑ u : Fin r × V, MvPolynomial.C ((oddStack P₀) p u) * B₀invS u q =
          if p = q then (1 : S) else 0 := by
      intro p q
      have h1 : (oddStack P₀ * (oddStack P₀)⁻¹) p q = if p = q then 1 else 0 := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB₀), Matrix.one_apply]
      have h2 : ∑ u : Fin r × V, MvPolynomial.C ((oddStack P₀) p u) * B₀invS u q =
          MvPolynomial.C ((oddStack P₀ * (oddStack P₀)⁻¹) p q) := by
        simp [B₀invS, Matrix.mul_apply, map_sum, map_mul]
      rw [h2, h1]; split_ifs <;> simp
    have hwt_mul_inv : ∀ (t : Fin m) (q : Fin r × V),
        ∑ u : Fin r × V, MvPolynomial.C (oddBlocks (wt t) (c t) u) * B₀invS u q =
          MvPolynomial.C ((oddBlocks (wt t) * (oddStack P₀)⁻¹) (c t) q) := by
      intro t q
      simp [B₀invS, Matrix.mul_apply, map_sum, map_mul]
    have hMspec_off : ∀ γ : Fin r × V, γ ∉ Set.range α → ∀ δ : Fin r × V,
        Mspec γ δ = if γ = δ then 1 else 0 := by
      intro ⟨a, v⟩ hnot δ
      have hne0 : (a, v) ≠ (ach t0, i) := fun h =>
        hnot ⟨t0, (show α t0 = (ach t0, i) from Prod.ext rfl hc0').trans h.symm⟩
      have hrow : ∀ q, ((BUniv.updateRow (ach t0, i)
          (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) (a, v) q =
          MvPolynomial.C ((oddStack P₀) (a, v) q) := fun q => by
        rw [Matrix.map_apply, Matrix.updateRow_ne hne0, hφ_BUniv]
        have hsum0 : ∑ k : Fin (m - 1), (if α (emb k) = (a, v) then
            MvPolynomial.X k * MvPolynomial.C (oddBlocks (wt (emb k)) (c (emb k)) q) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [ite_eq_right (fun h => hnot ⟨emb k, h⟩)]
        rw [hsum0, add_zero]
      change ∑ u : Fin r × V, _ * B₀invS u δ = _
      simp_rw [hrow]
      exact hP₀_mul_inv (a, v) δ
    have hMspec_sub : Mspec.submatrix α α = fun t u =>
        if h : t.1 = 0 then MvPolynomial.C (A t u)
        else (if t = u then 1 else 0) + MvPolynomial.X ⟨t.1 - 1, by omega⟩ * MvPolynomial.C (A t u) := by
      apply Matrix.ext; intro t u
      by_cases ht0 : t.1 = 0
      · have hteq : t = t0 := Fin.ext ht0
        subst hteq
        rw [dite_eq_left rfl]
        change ∑ q : Fin r × V, ((BUniv.updateRow (ach t0, i)
          (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) (α t0) q * B₀invS q (α u) = _
        have hα0 : α t0 = (ach t0, i) := Prod.ext rfl hc0'
        have hrow0 : ∀ q, ((BUniv.updateRow (ach t0, i)
            (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) (α t0) q =
            MvPolynomial.C (oddBlocks (wt t0) (c t0) q) := fun q => by
          rw [Matrix.map_apply, hα0, Matrix.updateRow_self, hc0']
          exact MvPolynomial.eval₂Hom_C _ _ _
        simp_rw [hrow0]
        exact hwt_mul_inv t0 (α u)
      · rw [dite_eq_right ht0]
        have hne0 : α t ≠ (ach t0, i) := fun h => ht0 (by
          have : t = t0 := α.injective (h.trans (Prod.ext rfl hc0'.symm))
          rw [this])
        let k₀ : Fin (m - 1) := ⟨t.1 - 1, by omega⟩
        have hemb_k0 : emb k₀ = t := Fin.ext (by dsimp [emb, k₀]; omega)
        have hrowt : ∀ q, ((BUniv.updateRow (ach t0, i)
            (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) (α t) q =
            MvPolynomial.C ((oddStack P₀) (α t) q) +
              MvPolynomial.X k₀ * MvPolynomial.C (oddBlocks (wt t) (c t) q) := fun q => by
          rw [Matrix.map_apply, Matrix.updateRow_ne hne0, hφ_BUniv]
          congr 1
          rw [Finset.sum_eq_single k₀]
          · rw [hemb_k0, ite_eq_left rfl]
          · intro k _ hk
            have hne : α (emb k) ≠ α t := fun h => hk (by
              have hv := congrArg Fin.val (α.injective h)
              dsimp only [emb] at hv
              apply Fin.ext; dsimp only [k₀]; omega)
            rw [ite_eq_right hne]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        change ∑ q : Fin r × V, ((BUniv.updateRow (ach t0, i)
          (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ) (α t) q * B₀invS q (α u) = _
        simp_rw [hrowt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hP₀_mul_inv (α t) (α u), hwt_mul_inv t (α u)]
        have hiff : α t = α u ↔ t = u := α.injective.eq_iff
        simp only [hiff, A, k₀]
    -- Compute `Mspec.det = 0` from `hφ0`, contradicting `coeff = A.det ≠ 0`!
    have hMspec_det0 : Mspec.det = 0 := by
      dsimp only [Mspec]
      rw [Matrix.det_mul]
      have hdet_map : ((BUniv.updateRow (ach t0, i)
          (fun col => MvPolynomial.C (oddBlocks (wt t0) i col))).map φ).det = 0 := by
        change (φ.mapMatrix _).det = 0
        rw [← RingHom.map_det]
        exact hφ0
      rw [hdet_map, zero_mul]
    rw [det_eq_submatrix_det_of_offRange_eq_one α Mspec hMspec_off, hMspec_sub] at hMspec_det0
    have hcoeff := coeff_prod_det_row_update hm A
    dsimp only at hcoeff
    have hzero : (0 : S).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = 0 := rfl
    rw [hMspec_det0, hzero] at hcoeff
    exact hA_det hcoeff.symm
  -- Choose witness `(w_i, a_i)` for every `i ∈ C` and form the product polynomial `Ptot`.
  choose wC aC hwCK hwC_row haCJ hqC_ne using hex_witness
  let qPoly : ∀ i ∈ C, R := fun i hi =>
    (BUniv.updateRow (aC i hi, i) (fun col => MvPolynomial.C (oddBlocks (wC i hi) i col))).det
  let Ptot : R := BUniv.det * ∏ i ∈ C.attach, qPoly i.1 i.2
  have hPtot_ne : Ptot ≠ 0 :=
    mul_ne_zero hp0_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hqC_ne i.1 i.2)
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_infinite hPtot_ne
  rw [map_mul, map_prod] at hy
  have hdetBP_ne : MvPolynomial.eval y BUniv.det ≠ 0 := left_ne_zero_of_mul hy
  have hqC_eval_ne : ∀ i (hi : i ∈ C), MvPolynomial.eval y (qPoly i hi) ≠ 0 := fun i hi =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) ⟨i, hi⟩ (Finset.mem_attach _ _)
  let P := POf y
  have hBP_unit : IsUnit (oddStack P) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [← hBUniv_eval y]
    change ((MvPolynomial.eval y).mapMatrix BUniv).det ≠ 0
    rw [← RingHom.map_det]
    exact hdetBP_ne
  -- Verify all hypotheses of (7.1) and off-diagonal / diagonal properties for `P`.
  have hP_PE : ∀ a b : Fin r, chanBracket (P a) (E b) = 0 := by
    intro a b
    rcases hPOf_allowed y with ⟨k, hkK, hk0, hPk⟩
    dsimp only [P]
    rw [hPk a, chanBracket_add_left, hPE a b, zero_add]
    by_cases ha : a ∈ J
    · exact (hkK a ha).2 b
    · rw [hk0 a ha, chanBracket_zero_left]
  have hP_PX : ∀ a : Fin r, ∀ x ∈ X, chanBracket (P a) x ∈ Z a := by
    intro a x hx
    rcases hPOf_allowed y with ⟨k, hkK, hk0, hPk⟩
    dsimp only [P]
    rw [hPk a, chanBracket_add_left]
    refine (Z a).add_mem (hP₀X a x hx) ?_
    by_cases ha : a ∈ J
    · exact hKX a ha (k a) (hkK a ha) x hx
    · rw [hk0 a ha, chanBracket_zero_left]; exact (Z a).zero_mem
  have hP_odd : ∀ a h : Fin r, ∀ i j : V, i ≠ j → ¬ Zpat a i j → (P a h).1 i j = 0 := by
    intro a h i j hij hnot
    rcases hPOf_allowed y with ⟨k, hkK, hk0, hPk⟩
    dsimp only [P]
    rw [hPk a]; simp only [Pi.add_apply, Prod.fst_add, Matrix.add_apply]
    rw [hP₀_odd a h i j hij hnot, zero_add]
    by_cases ha : a ∈ J
    · exact hK_odd a ha (k a) (hkK a ha) h i j hij hnot
    · rw [hk0 a ha]; rfl
  have hP_diag : ∀ i : V, diagVertexBlock P i = diagVertexBlock P₀ i := by
    intro i; ext a h
    rcases hPOf_allowed y with ⟨k, hkK, hk0, hPk⟩
    dsimp only [P]
    rw [diagVertexBlock, diagVertexBlock, hPk a]
    simp only [Pi.add_apply, Prod.fst_add, Matrix.add_apply]
    by_cases ha : a ∈ J
    · rw [hDiagX (k a) (hkK a ha).1 h i, add_zero]
    · rw [hk0 a ha]; simp
  -- Every `x ∈ X ∩ range (channelL Z P)` has zero `(a, i)` diagonal in `x_o * B_P⁻¹`.
  have hH_diag_zero : ∀ x ∈ X ⊓ LinearMap.range (channelL Z P),
      ∀ i : V, ∀ a : Fin r, (oddBlocks x * (oddStack P)⁻¹) i (a, i) = 0 := by
    rintro x ⟨hxX, ⟨U, rfl⟩⟩ i a
    have hmul : oddBlocks (channelL Z P U) * (oddStack P)⁻¹ = rowStack (fun b => (U b).1) := by
      rw [oddBlocks_channelL, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBP_unit), Matrix.mul_one]
    rw [hmul]
    change (U a).1 i i = 0
    have hvec : Matrix.vecMul (fun b : Fin r => (U b).1 i i) (diagVertexBlock P i) = 0 := by
      funext h
      have h0 := hDiagX (channelL Z P U) hxX h i
      have h0' : (oddBlocks (channelL Z P U)) i (h, i) = 0 := h0
      rw [oddBlocks_channelL, Matrix.mul_apply, Fintype.sum_prod_type] at h0'
      have hcollapse : ∑ b : Fin r, ∑ j : V, (U b).1 i j * (P b h).1 j i =
          ∑ b : Fin r, (U b).1 i i * (P b h).1 i i := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          by_cases hpat : Zpat b j i
          · rw [(mem_traceOrth_coordMatSubspace.mp (U b).2) i j hpat, zero_mul]
          · rw [hP_odd b h j i hji hpat, mul_zero]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      simpa [Matrix.vecMul, dotProduct, diagVertexBlock, rowStack, oddStack, hcollapse] using h0'
    have hunit_i : IsUnit (diagVertexBlock P i) := by rw [hP_diag i]; exact hDiagP₀ i
    have hinv := congrArg (fun v => Matrix.vecMul v (diagVertexBlock P i)⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_i),
      Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
    exact congrFun hinv a
  -- For every `i ∈ C`, `(oddBlocks (wC i hi) * (oddStack P)⁻¹) i (aC i hi, i) ≠ 0`.
  have hwC_diag_ne : ∀ i (hi : i ∈ C),
      (oddBlocks (wC i hi) * (oddStack P)⁻¹) i (aC i hi, i) ≠ 0 := by
    intro i hi
    have hne := hqC_eval_ne i hi
    dsimp only [qPoly] at hne
    rw [RingHom.map_det] at hne
    change ((BUniv.updateRow (aC i hi, i)
        (fun col => MvPolynomial.C (oddBlocks (wC i hi) i col))).map (MvPolynomial.eval y)).det ≠ 0 at hne
    have hmap_upd :
        (BUniv.updateRow (aC i hi, i)
          (fun col => MvPolynomial.C (oddBlocks (wC i hi) i col))).map (MvPolynomial.eval y) =
        (oddStack P).updateRow (aC i hi, i) (oddBlocks (wC i hi) i) := by
      rw [← hBUniv_eval y]
      ext p q
      by_cases hp : p = (aC i hi, i)
      · subst hp; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hp]
    rw [hmap_upd, det_updateRow_eq_vecMul_inv_mul_det (oddStack P) hBP_unit] at hne
    exact left_ne_zero_of_mul hne
  -- Therefore the cosets of `wC i hi` (`i ∈ C`) are linearly independent in `K ⧸ H_P`.
  let H := X ⊓ LinearMap.range (channelL Z P)
  let qMap : K →ₗ[F] (K ⧸ H.comap K.subtype) := Submodule.mkQ (H.comap K.subtype)
  have hlinInd : LinearIndependent F (fun i : C => qMap ⟨wC i.1 i.2, hwCK i.1 i.2⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hmemH : (∑ i : C, coeff i • wC i.1 i.2) ∈ H := by
      have h1 : qMap (∑ i : C, coeff i • ⟨wC i.1 i.2, hwCK i.1 i.2⟩) = 0 := by
        rw [map_sum]; simp_rw [map_smul]; exact hsum
      have h2 := (Submodule.Quotient.mk_eq_zero (H.comap K.subtype)).mp h1
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h2
    intro ⟨i, hi⟩
    have hzero := hH_diag_zero _ hmemH i (aC i hi)
    have hlin : (oddBlocks (∑ j : C, coeff j • wC j.1 j.2) * (oddStack P)⁻¹) i (aC i hi, i) =
        coeff ⟨i, hi⟩ * (oddBlocks (wC i hi) * (oddStack P)⁻¹) i (aC i hi, i) := by
      have hrow_sum : ∀ q : Fin r × V,
          oddBlocks (∑ j : C, coeff j • wC j.1 j.2) i q =
            coeff ⟨i, hi⟩ * oddBlocks (wC i hi) i q := fun q => by
        simp only [oddBlocks, Finset.sum_apply, Prod.fst_sum, Matrix.sum_apply,
          Pi.smul_apply, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · intro ⟨j, hj⟩ _ hne
          have hji : i ≠ j := fun h => hne (Subtype.ext h.symm)
          rw [hwC_row j hj i hji q.1 q.2, mul_zero]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      simp only [Matrix.mul_apply, hrow_sum, mul_assoc, ← Finset.mul_sum]
    rw [hlin] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (hwC_diag_ne i hi)
  have hC_le : C.card ≤ Module.finrank F (K ⧸ H.comap K.subtype) := by
    have hle := hlinInd.fintype_card_le_finrank
    simpa [Fintype.card_coe] using hle
  -- Apply `channel_defect_identity` at `P` (with `ker (channelL Z P) = ⊥`).
  have hker0 : Module.finrank F (LinearMap.ker (channelL Z P)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr (channelL_injective_of_isUnit_oddStack Z P hBP_unit), finrank_bot]
  have ⟨_, _, _, hbd⟩ := channel_defect_identity Z X P E hIso hP_PE hP_PX hXE
  rw [hker0, mul_zero, add_zero] at hbd
  refine ⟨P, hPOf_allowed y, hBP_unit, hC_le, ?_⟩
  change 2 * C.card + sympRank (LinearMap.range T) ≤
    2 * Module.finrank F ((∀ a : Fin r, Z a) ⧸ LinearMap.range Φ) +
      sympRank (LinearMap.range (channelL Z P))
  change 2 * Module.finrank F (K ⧸ H.comap K.subtype) + 2 * r * (Fintype.card V) ^ 2 +
      sympRank (LinearMap.range T) ≤
    2 * r * (Fintype.card V) ^ 2 +
      2 * Module.finrank F ((∀ a : Fin r, Z a) ⧸ LinearMap.range Φ) +
      sympRank (LinearMap.range (channelL Z P)) at hbd
  omega

end CyclicSupport

/-! ## Section 4: Exact `(16, 14)` Left-Right Trace-Pullback Rank Asymmetry (§7.2) -/

section RankSeparation1614

/-- Pattern `F₀ = {(0,1), (1,2), (3,1)}` on `Fin 4`. -/
def sepF0 (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 1)

/-- Pattern `F₁ = {(2,0), (0,2), (2,3), (3,0)}` on `Fin 4`. -/
def sepF1 (i j : Fin 4) : Prop :=
  (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

/-- Combined forbidden pattern `F = F₀ ∪ F₁` on `Fin 4`. -/
def sepF (i j : Fin 4) : Prop := sepF0 i j ∨ sepF1 i j

/-- Allowed channel support predicate for `D' : Fin 2 → ChanVec (Fin 4) 2 F`:
odd blocks are diagonal and even block `p` is supported on `Δ ∪ F_p`. -/
def IsSepSupported {F : Type*} [Field F] (D' : Fin 2 → ChanVec (Fin 4) 2 F) : Prop :=
  (∀ h p : Fin 2, ∀ i j : Fin 4, i ≠ j → (D' h p).1 i j = 0) ∧
  (∀ h : Fin 2, ∀ i j : Fin 4, i ≠ j → ¬ sepF0 i j → (D' h 0).2 i j = 0) ∧
  (∀ h : Fin 2, ∀ i j : Fin 4, i ≠ j → ¬ sepF1 i j → (D' h 1).2 i j = 0)

/-- Explicit `{0, 1}` witness tuple `D : Fin 2 → ChanVec (Fin 4) 2 F` attaining `(16, 14)` over
EVERY field `F`. -/
def sepWitness (F : Type*) [Field F] : Fin 2 → ChanVec (Fin 4) 2 F := fun h p =>
  (if p = h then (1 : Matrix (Fin 4) (Fin 4) F) else 0,
   fun i j =>
     if h = 1 ∧ p = 0 ∧ i = j then 1
     else if h = 0 ∧ p = 1 ∧ i = 2 ∧ j = 0 then 1
     else if h = 1 ∧ p = 1 ∧ i = 2 ∧ j = 3 then 1
     else if h = 1 ∧ p = 1 ∧ i = 0 ∧ j = 2 then 1
     else if h = 0 ∧ p = 0 ∧ i = 1 ∧ j = 2 then 1
     else 0)

lemma sepWitness_supported (F : Type*) [Field F] : IsSepSupported (sepWitness F) := by
  refine ⟨fun h p i j hij => ?_, fun h i j hij hnot => ?_, fun h i j hij hnot => ?_⟩
  · dsimp [sepWitness]; split_ifs
    · exact Matrix.one_apply_ne hij
    · rfl
  · dsimp [sepWitness]
    split_ifs with h1 h2 h3 h4 h5
    · exact (hij h1.2.2).elim
    · exact absurd h2.2.1 zero_ne_one
    · exact absurd h3.2.1 zero_ne_one
    · exact absurd h4.2.1 zero_ne_one
    · exact (hnot (Or.inr (Or.inl h5.2.2))).elim
    · rfl
  · dsimp [sepWitness]
    split_ifs with h1 h2 h3 h4 h5
    · exact absurd h1.2.1 one_ne_zero
    · exact (hnot (Or.inl h2.2.2)).elim
    · exact (hnot (Or.inr (Or.inr (Or.inl h3.2.2)))).elim
    · exact (hnot (Or.inr (Or.inl h4.2.2))).elim
    · exact absurd h5.2.1 one_ne_zero
    · rfl

/-- Constant channel subspace family `Z_0 = Z_1 = coordMatSubspace F sepF`. -/
abbrev sepZ (F : Type*) [Field F] : Fin 2 → Submodule F (Matrix (Fin 4) (Fin 4) F) :=
  fun _ => coordMatSubspace F sepF

/-- Transposed channel subspace family `Z^T`. -/
abbrev sepZT (F : Type*) [Field F] : Fin 2 → Submodule F (Matrix (Fin 4) (Fin 4) F) :=
  fun _ => coordMatSubspace F (fun i j => sepF j i)

private lemma sepR_entry_zero {F : Type*} [Field F]
    {U : traceOrth (coordMatSubspace F sepF)} {i j : Fin 4} (h : sepF j i) :
    U.1 i j = 0 :=
  (mem_traceOrth_coordMatSubspace.mp U.2) i j h

private lemma sepR_not_off_other {F : Type*} [Field F]
    {U : traceOrth (coordMatSubspace F sepF)} {i j : Fin 4} (hne : i ≠ j)
    (h1 : ¬ (i = 0 ∧ j = 1)) (h2 : ¬ (i = 1 ∧ j = 2)) (h3 : ¬ (i = 2 ∧ j = 3))
    (h4 : ¬ (i = 3 ∧ j = 0)) (h5 : ¬ (i = 3 ∧ j = 1)) : U.1 i j = 0 := by
  apply sepR_entry_zero
  fin_cases i <;> fin_cases j <;> simp_all [sepF, sepF0, sepF1]

private def sepDiagSub (F : Type*) [Field F] :
    Submodule F (∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)) where
  carrier := {U | ∀ h : Fin 2, ∀ i j : Fin 4, i ≠ j → (U h).1 i j = 0}
  add_mem' ha hb h i j hij := by simp [ha h i j hij, hb h i j hij]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c U hU h i j hij := by simp [hU h i j hij]

private def sepOffSub (F : Type*) [Field F] :
    Submodule F (∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)) where
  carrier := {U | ∀ h : Fin 2, ∀ i : Fin 4, (U h).1 i i = 0}
  add_mem' ha hb h i := by simp [ha h i, hb h i]
  zero_mem' _ _ := rfl
  smul_mem' c U hU h i := by simp [hU h i]

private lemma sepDiag_sup_sepOff (F : Type*) [Field F] :
    sepDiagSub F ⊔ sepOffSub F = ⊤ := by
  rw [eq_top_iff]
  intro U _
  let Udiag : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF) := fun h =>
    ⟨fun i j => if i = j then (U h).1 i j else 0,
      mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
        split_ifs with hij
        · exact sepR_entry_zero hpat
        · rfl⟩
  let Uoff : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF) := fun h =>
    ⟨fun i j => if i = j then 0 else (U h).1 i j,
      mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
        split_ifs with hij
        · rfl
        · exact sepR_entry_zero hpat⟩
  have hEq : Udiag + Uoff = U := by
    funext h; apply Subtype.ext; ext i j
    change (if i = j then (U h).1 i j else 0) + (if i = j then 0 else (U h).1 i j) = (U h).1 i j
    split_ifs <;> simp
  rw [← hEq]
  exact Submodule.add_mem_sup (fun h i j hij => ite_eq_right hij) (fun h i => ite_eq_left rfl)

private lemma sepDiagSub_finite (F : Type*) [Field F] :
    Module.Finite F (sepDiagSub F) := by
  let φ : sepDiagSub F →ₗ[F] (Fin 2 × Fin 4 → F) :=
    { toFun := fun U p => (U.1 p.1).1 p.2 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro U hU
    apply Subtype.ext; funext h; apply Subtype.ext; ext i j
    by_cases hij : i = j
    · subst hij; exact congrFun hU (h, i)
    · exact U.2 h i j hij
  exact Module.Finite.of_injective φ hinj

private lemma finrank_sepDiagSub_le (F : Type*) [Field F] :
    Module.finrank F (sepDiagSub F) ≤ 8 := by
  let φ : sepDiagSub F →ₗ[F] (Fin 2 × Fin 4 → F) :=
    { toFun := fun U p => (U.1 p.1).1 p.2 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro U hU
    apply Subtype.ext; funext h; apply Subtype.ext; ext i j
    by_cases hij : i = j
    · subst hij; exact congrFun hU (h, i)
    · exact U.2 h i j hij
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi_fintype] using hle

private lemma finrank_sepOffSub (F : Type*) [Field F] :
    Module.finrank F (sepOffSub F) = 10 := by
  let offPairs : Fin 5 → Fin 4 × Fin 4 := ![((0 : Fin 4), 1), (1, 2), (2, 3), (3, 0), (3, 1)]
  let φ : sepOffSub F →ₗ[F] (Fin 2 × Fin 5 → F) :=
    { toFun := fun U p => (U.1 p.1).1 (offPairs p.2).1 (offPairs p.2).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro U hU
      apply Subtype.ext; funext h; apply Subtype.ext; ext i j
      by_cases hij : i = j
      · subst hij; exact U.2 h i
      · fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | exact congrFun hU (h, 0)
          | exact congrFun hU (h, 1)
          | exact congrFun hU (h, 2)
          | exact congrFun hU (h, 3)
          | exact congrFun hU (h, 4)
          | exact sepR_entry_zero (by simp [sepF, sepF0, sepF1])
    · intro g
      let U : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF) := fun h =>
        ⟨fun i j =>
          if i = 0 ∧ j = 1 then g (h, 0)
          else if i = 1 ∧ j = 2 then g (h, 1)
          else if i = 2 ∧ j = 3 then g (h, 2)
          else if i = 3 ∧ j = 0 then g (h, 3)
          else if i = 3 ∧ j = 1 then g (h, 4)
          else 0,
          mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
            fin_cases i <;> fin_cases j <;> simp_all [sepF, sepF0, sepF1]⟩
      refine ⟨⟨U, fun h i => by fin_cases i <;> simp [U]⟩, ?_⟩
      funext ⟨h, k⟩
      change (U h).1 (offPairs k).1 (offPairs k).2 = g (h, k)
      fin_cases k <;> simp [offPairs, U]
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  simpa [Module.finrank_pi_fintype] using heq

set_option maxSynthPendingDepth 3 in
/-- Universal upper bound `sympRank (range (channelT (sepZ F) D')) ≤ 14` for EVERY supported tuple
`D'` over ANY field `F`. -/
theorem sep1614_right_rank_le {F : Type*} [Field F]
    {D' : Fin 2 → ChanVec (Fin 4) 2 F} (hD' : IsSepSupported D') :
    sympRank (LinearMap.range (channelT (sepZ F) D')) ≤ 14 := by
  let T := channelT (sepZ F) D'
  let Wdiag := (sepDiagSub F).map T
  let Woff := (sepOffSub F).map T
  have hrg : LinearMap.range T = Wdiag ⊔ Woff := by
    dsimp only [Wdiag, Woff]
    rw [← Submodule.map_sup, sepDiag_sup_sepOff, Submodule.map_top]
  -- Helper expanding `chanSymp (T U) (T V)`.
  have hform : ∀ U V : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF),
      chanSymp (Fin 4) 2 F (T U) (T V) =
        ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            ((D' h p).1 a a * (U h).1 a b * (D' h' p).2 b c * (V h').1 c a -
              (D' h p).2 c a * (U h).1 a b * (D' h' p).1 b b * (V h').1 b c) := by
    intro U V
    change (chanBracket (∑ h : Fin 2, rightMulChan (D' h) (U h).1)
      (∑ h' : Fin 2, rightMulChan (D' h') (V h').1)).trace = _
    rw [chanBracket_sum_left, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [chanBracket_sum_right, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [chanBracket, rightMulChan, Matrix.trace_sum, Matrix.trace_sub]
    refine Finset.sum_congr rfl fun p _ => ?_
    have htr1 : ((D' h p).1 * (U h).1 * ((D' h' p).2 * (V h').1)).trace =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (D' h p).1 a a * (U h).1 a b * (D' h' p).2 b c * (V h').1 c a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ c : Fin 4,
          (∑ x : Fin 4, (D' h p).1 a x * (U h).1 x c) = (D' h p).1 a a * (U h).1 a c := fun c => by
        rw [Finset.sum_eq_single a]
        · intro x _ hxa; rw [hD'.1 h p a x hxa.symm, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [h1, Finset.mul_sum, mul_assoc]
    have htr2 : ((D' h p).2 * (U h).1 * ((D' h' p).1 * (V h').1)).trace =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (D' h p).2 c a * (U h).1 a b * (D' h' p).1 b b * (V h').1 b c := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have h2 : ∀ b c : Fin 4,
          (∑ x : Fin 4, (D' h' p).1 b x * (V h').1 x c) = (D' h' p).1 b b * (V h').1 b c :=
        fun b c => by
          rw [Finset.sum_eq_single b]
          · intro x _ hxb; rw [hD'.1 h' p b x hxb.symm, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [h2, Finset.sum_mul, mul_assoc]
      trans ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (D' h p).2 c a * ((U h).1 a b * ((D' h' p).1 b b * (V h').1 b c))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    rw [htr1, htr2]
    simp only [← Finset.sum_sub_distrib]
  -- 1. `Wdiag ≤ sympOrth Woff`.
  have horth : Wdiag ≤ sympOrth Woff := by
    rintro _ ⟨U, hUd, rfl⟩ _ ⟨V, hVo, rfl⟩
    rw [hform U V]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hab : a = b
    · subst hab
      by_cases hca : c = a
      · subst hca; rw [hVo h' c]; simp
      · have ht1 : (D' h p).1 a a * (U h).1 a a * (D' h' p).2 a c * (V h').1 c a = 0 := by
          by_cases hp : sepF a c
          · rw [sepR_entry_zero hp, mul_zero]
          · fin_cases p
            · change (D' h 0).1 a a * (U h).1 a a * (D' h' 0).2 a c * (V h').1 c a = 0
              rw [hD'.2.1 h' a c (Ne.symm hca) (fun h0 => hp (Or.inl h0)), mul_zero, zero_mul]
            · change (D' h 1).1 a a * (U h).1 a a * (D' h' 1).2 a c * (V h').1 c a = 0
              rw [hD'.2.2 h' a c (Ne.symm hca) (fun h1 => hp (Or.inr h1)), mul_zero, zero_mul]
        have ht2 : (D' h p).2 c a * (U h).1 a a * (D' h' p).1 a a * (V h').1 a c = 0 := by
          by_cases hp : sepF c a
          · rw [sepR_entry_zero hp, mul_zero]
          · fin_cases p
            · change (D' h 0).2 c a * (U h).1 a a * (D' h' 0).1 a a * (V h').1 a c = 0
              rw [hD'.2.1 h c a hca (fun h0 => hp (Or.inl h0)), zero_mul, zero_mul, zero_mul]
            · change (D' h 1).2 c a * (U h).1 a a * (D' h' 1).1 a a * (V h').1 a c = 0
              rw [hD'.2.2 h c a hca (fun h1 => hp (Or.inr h1)), zero_mul, zero_mul, zero_mul]
        rw [ht1, ht2, sub_self]
    · rw [hUd h a b hab]; simp
  -- 2. `sympRank Wdiag ≤ 8`.
  have hr_diag : sympRank Wdiag ≤ 8 := by
    have : Module.Finite F (sepDiagSub F) := sepDiagSub_finite F
    have h1 := sympRank_add_finrank_inf_orth Wdiag
    have h2 : Module.finrank F Wdiag ≤ Module.finrank F (sepDiagSub F) :=
      Submodule.finrank_map_le T (sepDiagSub F)
    have h3 := finrank_sepDiagSub_le F
    omega
  -- 3. `sympRank Woff ≤ 6` via the codimension-3 isotropic subspace `K₀ ≤ sepOffSub F`!
  let ψ : sepOffSub F →ₗ[F] ((Fin 2 → F) × F) :=
    { toFun := fun U => (fun h => (U.1 h).1 2 3, ∑ h : Fin 2, (D' h 1).1 1 1 * (U.1 h).1 1 2)
      map_add' := fun U V => by
        apply Prod.ext
        · rfl
        · change ∑ h : Fin 2, (D' h 1).1 1 1 * ((U.1 h).1 1 2 + (V.1 h).1 1 2) =
            (∑ h : Fin 2, (D' h 1).1 1 1 * (U.1 h).1 1 2) +
            (∑ h : Fin 2, (D' h 1).1 1 1 * (V.1 h).1 1 2)
          simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c U => by
        apply Prod.ext
        · rfl
        · change ∑ h : Fin 2, (D' h 1).1 1 1 * (c * (U.1 h).1 1 2) =
            c * ∑ h : Fin 2, (D' h 1).1 1 1 * (U.1 h).1 1 2
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring }
  let K₀ : Submodule F (∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)) :=
    (LinearMap.ker ψ).map (sepOffSub F).subtype
  have hK₀_le : K₀ ≤ sepOffSub F := Submodule.map_subtype_le _ _
  have hK₀_iso : IsIsotropic (K₀.map T) := by
    rintro _ ⟨U, hUK, rfl⟩ _ ⟨V, hVK, rfl⟩
    rcases hUK with ⟨⟨U, hUo⟩, hUker, rfl⟩
    rcases hVK with ⟨⟨V, hVo⟩, hVker, rfl⟩
    have hU23 : ∀ h : Fin 2, (U h).1 2 3 = 0 := fun h => congrFun (congrArg Prod.fst hUker) h
    have hV23 : ∀ h : Fin 2, (V h).1 2 3 = 0 := fun h => congrFun (congrArg Prod.fst hVker) h
    have hU12 : ∑ h : Fin 2, (D' h 1).1 1 1 * (U h).1 1 2 = 0 := congrArg Prod.snd hUker
    have hV12 : ∑ h : Fin 2, (D' h 1).1 1 1 * (V h).1 1 2 = 0 := congrArg Prod.snd hVker
    change chanSymp (Fin 4) 2 F (T U) (T V) = 0
    rw [hform U V]
    -- Split the sum into Term 1 minus Term 2 and show each vanishes!
    have hterm_zero : ∀ (U₁ V₁ : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)),
        (∀ h i, (U₁ h).1 i i = 0) → (∀ h i, (V₁ h).1 i i = 0) →
        (∀ h, (U₁ h).1 2 3 = 0) → (∀ h, (V₁ h).1 2 3 = 0) →
        (∑ h : Fin 2, (D' h 1).1 1 1 * (U₁ h).1 1 2 = 0) →
        ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            (D' h p).1 a a * (U₁ h).1 a b * (D' h' p).2 b c * (V₁ h').1 c a = 0 := by
      intro U₁ V₁ hU1o hV1o hU1_23 hV1_23 hU1_12
      -- Pull `a, b, c, p` to the outside so `(a, b, c, p)` can be case-split!
      have hre : ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            (D' h p).1 a a * (U₁ h).1 a b * (D' h' p).2 b c * (V₁ h').1 c a =
          ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            (∑ h : Fin 2, (D' h p).1 a a * (U₁ h).1 a b) *
            (∑ h' : Fin 2, (D' h' p).2 b c * (V₁ h').1 c a) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        -- Swap `h, h'` inside `p, a, b, c`
        trans ∑ h : Fin 2, ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ h' : Fin 2,
            (D' h p).1 a a * ((U₁ h).1 a b * ((D' h' p).2 b c * (V₁ h').1 c a))
        · refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
      rw [hre]
      have hoff_mem : ∀ (W : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)),
          (∀ h i, (W h).1 i i = 0) → (∀ h, (W h).1 2 3 = 0) →
          ∀ h i j, (W h).1 i j ≠ 0 →
            (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by
        intro W hWo hW23 h i j hne
        by_contra hnot
        rcases not_or.mp hnot with ⟨h01, hrest1⟩
        rcases not_or.mp hrest1 with ⟨h12, hrest2⟩
        rcases not_or.mp hrest2 with ⟨h30, h31⟩
        apply hne
        by_cases hij : i = j
        · subst hij; exact hWo h i
        · by_cases h23 : i = 2 ∧ j = 3
          · rw [h23.1, h23.2]; exact hW23 h
          · exact sepR_not_off_other hij h01 h12 h23 h30 h31
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hU0 : ∀ h : Fin 2, (U₁ h).1 a b = 0
      · simp [hU0]
      · by_cases hV0 : ∀ h' : Fin 2, (V₁ h').1 c a = 0
        · simp [hV0]
        · push Not at hU0 hV0
          obtain ⟨h₀, hh₀⟩ := hU0
          obtain ⟨h₁, hh₁⟩ := hV0
          have hab := hoff_mem U₁ hU1o hU1_23 h₀ a b hh₀
          have hca := hoff_mem V₁ hV1o hV1_23 h₁ c a hh₁
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hca with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · fin_cases p
              · have hz : ∀ h', (D' h' 0).2 1 3 = 0 :=
                  fun h' => hD'.2.1 h' 1 3 (by decide) (by simp [sepF0])
                simp [hz]
              · have hz : ∀ h', (D' h' 1).2 1 3 = 0 :=
                  fun h' => hD'.2.2 h' 1 3 (by decide) (by simp [sepF1])
                simp [hz]
            · exact absurd h (by decide)
          · rcases hca with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
            · fin_cases p
              · have hz : ∀ h', (D' h' 0).2 2 0 = 0 :=
                  fun h' => hD'.2.1 h' 2 0 (by decide) (by simp [sepF0])
                simp [hz]
              · change (∑ h : Fin 2, (D' h 1).1 1 1 * (U₁ h).1 1 2) * _ = 0
                rw [hU1_12, zero_mul]
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · fin_cases p
              · have hz : ∀ h', (D' h' 0).2 2 3 = 0 :=
                  fun h' => hD'.2.1 h' 2 3 (by decide) (by simp [sepF0])
                simp [hz]
              · change (∑ h : Fin 2, (D' h 1).1 1 1 * (U₁ h).1 1 2) * _ = 0
                rw [hU1_12, zero_mul]
          · rcases hca with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
          · rcases hca with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    have ht1 := hterm_zero U V hUo hVo hU23 hV23 hU12
    have ht2 := hterm_zero V U hVo hUo hV23 hU23 hV12
    -- Match the sum of differences with `ht1 - ht2`.
    have hsplit :
        (∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          ((D' h p).1 a a * (U h).1 a b * (D' h' p).2 b c * (V h').1 c a -
            (D' h p).2 c a * (U h).1 a b * (D' h' p).1 b b * (V h').1 b c)) =
        (∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (D' h p).1 a a * (U h).1 a b * (D' h' p).2 b c * (V h').1 c a) -
        (∑ h' : Fin 2, ∑ h : Fin 2, ∑ p : Fin 2, ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
          (D' h' p).1 b b * (V h').1 b c * (D' h p).2 c a * (U h).1 a b) := by
      simp only [Finset.sum_sub_distrib]
      apply congrArg (_ - ·)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hsplit, ht1, ht2, sub_self]
  -- Bound `dim Woff - dim (K₀.map T) ≤ 3`.
  have hcodim_off : Module.finrank F Woff - Module.finrank F (K₀.map T) ≤ 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrg_le : Module.finrank F (LinearMap.range ψ) ≤ 3 := by
      have h1 := Submodule.finrank_le (LinearMap.range ψ)
      have h2 : Module.finrank F ((Fin 2 → F) × F) = 3 := by
        rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp
      omega
    have hK₀_dim : Module.finrank F K₀ = Module.finrank F (LinearMap.ker ψ) :=
      Submodule.finrank_map_subtype_eq _ _
    have hoff_dim := finrank_sepOffSub F
    -- `Woff / K₀.map T` is a quotient of `sepOffSub / K₀` which has dim ≤ 3.
    let T_off : sepOffSub F →ₗ[F] Woff :=
      LinearMap.codRestrict Woff (T.comp (sepOffSub F).subtype) (fun U => ⟨U.1, U.2, rfl⟩)
    have hT_off_surj : Function.Surjective T_off := by
      rintro ⟨_, ⟨U, hU, rfl⟩⟩; exact ⟨⟨U, hU⟩, rfl⟩
    let q : sepOffSub F →ₗ[F] (Woff ⧸ (K₀.map T).comap Woff.subtype) :=
      (Submodule.mkQ _).comp T_off
    have hq_surj : Function.Surjective q := (Submodule.mkQ_surjective _).comp hT_off_surj
    have hker_sub : LinearMap.ker ψ ≤ LinearMap.ker q := by
      intro U hU
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (T_off U) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨U.1, ⟨U, hU, rfl⟩, rfl⟩
    have hrnq := LinearMap.finrank_range_add_finrank_ker q
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top] at hrnq
    have hquot : Module.finrank F (Woff ⧸ (K₀.map T).comap Woff.subtype) +
        Module.finrank F (K₀.map T) = Module.finrank F Woff := by
      have h1 := Submodule.finrank_quotient_add_finrank ((K₀.map T).comap Woff.subtype)
      have h2 : Module.finrank F ((K₀.map T).comap Woff.subtype) = Module.finrank F (K₀.map T) := by
        let e : ((K₀.map T).comap Woff.subtype) ≃ₗ[F] (K₀.map T) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, Submodule.map_mono hK₀_le x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      rwa [h2] at h1
    have hle_ker := Submodule.finrank_mono hker_sub
    omega
  have hr_off : sympRank Woff ≤ 6 := by
    have h1 := sympRank_le_two_mul_codim_of_isotropic (Submodule.map_mono hK₀_le) hK₀_iso
    dsimp only [Woff] at hcodim_off ⊢
    omega
  rw [hrg]
  exact (sympRank_sup_le_of_orth horth).trans (by omega)

set_option maxSynthPendingDepth 3 in
/-- Universal upper bound `sympRank (range (channelL (sepZ F) D')) ≤ 16` for EVERY supported tuple
`D'` over ANY field `F`. -/
theorem sep1614_left_rank_le {F : Type*} [Field F]
    {D' : Fin 2 → ChanVec (Fin 4) 2 F} (hD' : IsSepSupported D') :
    sympRank (LinearMap.range (channelL (sepZ F) D')) ≤ 16 := by
  let L := channelL (sepZ F) D'
  let Wdiag := (sepDiagSub F).map L
  let Woff := (sepOffSub F).map L
  have hrg : LinearMap.range L = Wdiag ⊔ Woff := by
    dsimp only [Wdiag, Woff]
    rw [← Submodule.map_sup, sepDiag_sup_sepOff, Submodule.map_top]
  have hform : ∀ U V : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF),
      chanSymp (Fin 4) 2 F (L U) (L V) =
        ∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            ((U h).1 a b * (D' h p).1 b b * (V h').1 b c * (D' h' p).2 c a -
              (U h).1 a b * (D' h p).2 b c * (V h').1 c a * (D' h' p).1 a a) := by
    intro U V
    change (chanBracket (∑ h : Fin 2, leftMulChan (U h).1 (D' h))
      (∑ h' : Fin 2, leftMulChan (V h').1 (D' h'))).trace = _
    rw [chanBracket_sum_left, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [chanBracket_sum_right, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [chanBracket, leftMulChan, Matrix.trace_sum, Matrix.trace_sub]
    refine Finset.sum_congr rfl fun p _ => ?_
    have htr1 : ((U h).1 * (D' h p).1 * ((V h').1 * (D' h' p).2)).trace =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (U h).1 a b * (D' h p).1 b b * (V h').1 b c * (D' h' p).2 c a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ b : Fin 4,
          (∑ x : Fin 4, (U h).1 a x * (D' h p).1 x b) = (U h).1 a b * (D' h p).1 b b := fun b => by
        rw [Finset.sum_eq_single b]
        · intro x _ hxb; rw [hD'.1 h p x b hxb, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [h1, Finset.mul_sum, mul_assoc]
    have htr2 : ((U h).1 * (D' h p).2 * ((V h').1 * (D' h' p).1)).trace =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (U h).1 a b * (D' h p).2 b c * (V h').1 c a * (D' h' p).1 a a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : ∀ c : Fin 4,
          (∑ x : Fin 4, (V h').1 c x * (D' h' p).1 x a) = (V h').1 c a * (D' h' p).1 a a := fun c => by
        rw [Finset.sum_eq_single a]
        · intro x _ hxa; rw [hD'.1 h' p x a hxa, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [h2, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [htr1, htr2]
    simp only [← Finset.sum_sub_distrib]
  -- 1. `Wdiag ≤ sympOrth Woff`.
  have horth : Wdiag ≤ sympOrth Woff := by
    rintro _ ⟨U, hUd, rfl⟩ _ ⟨V, hVo, rfl⟩
    rw [hform U V]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hab : a = b
    · subst hab
      by_cases hca : c = a
      · subst hca; rw [hVo h' c]; simp
      · have ht1 : (U h).1 a a * (D' h p).1 a a * (V h').1 a c * (D' h' p).2 c a = 0 := by
          by_cases hp : sepF c a
          · rw [sepR_entry_zero hp, mul_zero, zero_mul]
          · fin_cases p
            · change (U h).1 a a * (D' h 0).1 a a * (V h').1 a c * (D' h' 0).2 c a = 0
              rw [hD'.2.1 h' c a hca (fun h0 => hp (Or.inl h0)), mul_zero]
            · change (U h).1 a a * (D' h 1).1 a a * (V h').1 a c * (D' h' 1).2 c a = 0
              rw [hD'.2.2 h' c a hca (fun h1 => hp (Or.inr h1)), mul_zero]
        have ht2 : (U h).1 a a * (D' h p).2 a c * (V h').1 c a * (D' h' p).1 a a = 0 := by
          by_cases hp : sepF a c
          · rw [sepR_entry_zero hp, mul_zero, zero_mul]
          · fin_cases p
            · change (U h).1 a a * (D' h 0).2 a c * (V h').1 c a * (D' h' 0).1 a a = 0
              rw [hD'.2.1 h a c (Ne.symm hca) (fun h0 => hp (Or.inl h0)), mul_zero, zero_mul, zero_mul]
            · change (U h).1 a a * (D' h 1).2 a c * (V h').1 c a * (D' h' 1).1 a a = 0
              rw [hD'.2.2 h a c (Ne.symm hca) (fun h1 => hp (Or.inr h1)), mul_zero, zero_mul, zero_mul]
        rw [ht1, ht2, sub_self]
    · rw [hUd h a b hab]; simp
  -- 2. `sympRank Wdiag ≤ 8`.
  have hr_diag : sympRank Wdiag ≤ 8 := by
    have : Module.Finite F (sepDiagSub F) := sepDiagSub_finite F
    have h1 := sympRank_add_finrank_inf_orth Wdiag
    have h2 : Module.finrank F Wdiag ≤ Module.finrank F (sepDiagSub F) :=
      Submodule.finrank_map_le L (sepDiagSub F)
    have h3 := finrank_sepDiagSub_le F
    omega
  -- 3. `sympRank Woff ≤ 8`: construct two linearly independent null vectors in `sepOffSub F`
  -- (one supported on `(0, 1)`, one supported on `(3, 0)`), giving `rank(pullback on sepOffSub) ≤ 8`!
  have hmk_single : ∀ (i₀ j₀ : Fin 4), ¬ sepF j₀ i₀ → i₀ ≠ j₀ → ∀ (c : Fin 2 → F),
      ∃ U : sepOffSub F, ∀ h i j, (U.1 h).1 i j = if i = i₀ ∧ j = j₀ then c h else 0 := by
    intro i₀ j₀ hnot hne c
    let U : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF) := fun h =>
      ⟨fun i j => if i = i₀ ∧ j = j₀ then c h else 0,
        mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
          split_ifs with h
          · exact (hnot (h.1 ▸ h.2 ▸ hpat)).elim
          · rfl⟩
    refine ⟨⟨U, fun h i => by
      dsimp [U]; split_ifs with h
      · exact (hne (h.1.symm.trans h.2)).elim
      · rfl⟩, fun h i j => rfl⟩
  have hex_c : ∀ a b : F, ∃ c : Fin 2 → F, c ≠ 0 ∧ c 0 * a + c 1 * b = 0 := by
    intro a b
    by_cases ha : a = 0
    · refine ⟨![1, 0], ?_, by simp [ha]⟩
      intro h; have := congrFun h 0; simp at this
    · refine ⟨![-b, a], ?_, by simp; ring⟩
      intro h; have := congrFun h 1; simp [ha] at this
  obtain ⟨cA, hcA_ne, hcA_eq⟩ := hex_c ((D' 0 1).1 1 1) ((D' 1 1).1 1 1)
  obtain ⟨cD, hcD_ne, hcD_eq⟩ := hex_c ((D' 0 1).2 0 2) ((D' 1 1).2 0 2)
  obtain ⟨uA, huA⟩ := hmk_single 0 1 (by simp [sepF, sepF0, sepF1]) (by decide) cA
  obtain ⟨uD, huD⟩ := hmk_single 3 0 (by simp [sepF, sepF0, sepF1]) (by decide) cD
  -- Check `uA` and `uD` are in the kernel of the pullback of `ω` along `L ∘ sepOffSub.subtype`!
  let gOff : sepOffSub F →ₗ[F] ChanVec (Fin 4) 2 F := L.comp (sepOffSub F).subtype
  let pb : sepOffSub F →ₗ[F] Module.Dual F (sepOffSub F) :=
    gOff.dualMap.comp ((chanSymp (Fin 4) 2 F).comp gOff)
  have hpb_uA : pb uA = 0 := by
    apply LinearMap.ext; intro V
    change chanSymp (Fin 4) 2 F (L uA.1) (L V.1) = 0
    rw [hform uA.1 V.1]
    have hre :
        (∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          ((uA.1 h).1 a b * (D' h p).1 b b * (V.1 h').1 b c * (D' h' p).2 c a -
            (uA.1 h).1 a b * (D' h p).2 b c * (V.1 h').1 c a * (D' h' p).1 a a)) =
        ∑ h' : Fin 2, ∑ p : Fin 2, ∑ c : Fin 4,
          ((∑ h : Fin 2, cA h * (D' h p).1 1 1) * ((V.1 h').1 1 c * (D' h' p).2 c 0) -
            (∑ h : Fin 2, cA h * (D' h p).2 1 c) * ((V.1 h').1 c 0 * (D' h' p).1 0 0)) := by
      -- Only `(a, b) = (0, 1)` survives in `uA`.
      have hsum_ab : ∀ h h' p,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            ((uA.1 h).1 a b * (D' h p).1 b b * (V.1 h').1 b c * (D' h' p).2 c a -
              (uA.1 h).1 a b * (D' h p).2 b c * (V.1 h').1 c a * (D' h' p).1 a a)) =
          ∑ c : Fin 4,
            (cA h * (D' h p).1 1 1 * ((V.1 h').1 1 c * (D' h' p).2 c 0) -
              cA h * (D' h p).2 1 c * ((V.1 h').1 c 0 * (D' h' p).1 0 0)) := fun h h' p => by
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [Finset.sum_eq_single (1 : Fin 4)]
          · refine Finset.sum_congr rfl fun c _ => by simp [huA]; ring
          · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [huA, hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
            simp [huA, ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hsum_ab]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hre]
    refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun c _ => ?_
    fin_cases p <;> fin_cases c
    · -- `p=0, c=0`: `V 1 0 = 0`, `V 0 0 = 0`
      simp [V.2 h' 0, sepR_entry_zero (U := V.1 h') (i := 1) (j := 0) (by simp [sepF, sepF0])]
    · -- `p=0, c=1`: `V 1 1 = 0`, `V 1 0 = 0`
      simp [V.2 h' 1, sepR_entry_zero (U := V.1 h') (i := 1) (j := 0) (by simp [sepF, sepF0])]
    · -- `p=0, c=2`: `D' h' 0 .2 2 0 = 0` (`2 0 ∉ F0`), `V 2 0 = 0`
      simp [hD'.2.1 h' 2 0 (by decide) (by simp [sepF0]),
        sepR_entry_zero (U := V.1 h') (i := 2) (j := 0) (by simp [sepF, sepF1])]
    · -- `p=0, c=3`: `V 1 3 = 0`, `D' h 0 .2 1 3 = 0`
      simp [sepR_entry_zero (U := V.1 h') (i := 1) (j := 3) (by simp [sepF, sepF0]),
        hD'.2.1 _ 1 3 (by decide) (by simp [sepF0])]
    · -- `p=1, c=0`: `V 1 0 = 0`, `V 0 0 = 0`
      simp [V.2 h' 0, sepR_entry_zero (U := V.1 h') (i := 1) (j := 0) (by simp [sepF, sepF0])]
    · -- `p=1, c=1`: `V 1 1 = 0`, `V 1 0 = 0`
      simp [V.2 h' 1, sepR_entry_zero (U := V.1 h') (i := 1) (j := 0) (by simp [sepF, sepF0])]
    · -- `p=1, c=2`: `∑ cA h * D' h 1 .1 1 1 = 0` by `hcA_eq`, `V 2 0 = 0`
      have hs : ∑ h : Fin 2, cA h * (D' h 1).1 1 1 = 0 := by
        rw [Fin.sum_univ_two]; exact hcA_eq
      simp [hs, sepR_entry_zero (U := V.1 h') (i := 2) (j := 0) (by simp [sepF, sepF1])]
    · -- `p=1, c=3`: `V 1 3 = 0`, `D' h 1 .2 1 3 = 0`
      simp [sepR_entry_zero (U := V.1 h') (i := 1) (j := 3) (by simp [sepF, sepF0]),
        hD'.2.2 _ 1 3 (by decide) (by simp [sepF1])]
  have hpb_uD : pb uD = 0 := by
    apply LinearMap.ext; intro V
    change chanSymp (Fin 4) 2 F (L uD.1) (L V.1) = 0
    rw [hform uD.1 V.1]
    have hre :
        (∑ h : Fin 2, ∑ h' : Fin 2, ∑ p : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          ((uD.1 h).1 a b * (D' h p).1 b b * (V.1 h').1 b c * (D' h' p).2 c a -
            (uD.1 h).1 a b * (D' h p).2 b c * (V.1 h').1 c a * (D' h' p).1 a a)) =
        ∑ h' : Fin 2, ∑ p : Fin 2, ∑ c : Fin 4,
          ((∑ h : Fin 2, cD h * (D' h p).1 0 0) * ((V.1 h').1 0 c * (D' h' p).2 c 3) -
            (∑ h : Fin 2, cD h * (D' h p).2 0 c) * ((V.1 h').1 c 3 * (D' h' p).1 3 3)) := by
      have hsum_ab : ∀ h h' p,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            ((uD.1 h).1 a b * (D' h p).1 b b * (V.1 h').1 b c * (D' h' p).2 c a -
              (uD.1 h).1 a b * (D' h p).2 b c * (V.1 h').1 c a * (D' h' p).1 a a)) =
          ∑ c : Fin 4,
            (cD h * (D' h p).1 0 0 * ((V.1 h').1 0 c * (D' h' p).2 c 3) -
              cD h * (D' h p).2 0 c * ((V.1 h').1 c 3 * (D' h' p).1 3 3)) := fun h h' p => by
        rw [Finset.sum_eq_single (3 : Fin 4)]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · refine Finset.sum_congr rfl fun c _ => by simp [huD]; ring
          · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [huD, hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
            simp [huD, ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hsum_ab]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hre]
    refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun c _ => ?_
    fin_cases p <;> fin_cases c
    · -- `p=0, c=0`: `V 0 0 = 0`, `V 0 3 = 0`
      simp [V.2 h' 0, sepR_entry_zero (U := V.1 h') (i := 0) (j := 3) (by simp [sepF, sepF1])]
    · -- `p=0, c=1`: `D' h' 0 .2 1 3 = 0`, `V 1 3 = 0`
      simp [hD'.2.1 h' 1 3 (by decide) (by simp [sepF0]),
        sepR_entry_zero (U := V.1 h') (i := 1) (j := 3) (by simp [sepF, sepF0])]
    · -- `p=0, c=2`: `V 0 2 = 0`, `D' h 0 .2 0 2 = 0`
      simp [sepR_entry_zero (U := V.1 h') (i := 0) (j := 2) (by simp [sepF, sepF1]),
        hD'.2.1 _ 0 2 (by decide) (by simp [sepF0])]
    · -- `p=0, c=3`: `V 0 3 = 0`, `V 3 3 = 0`
      simp [V.2 h' 3, sepR_entry_zero (U := V.1 h') (i := 0) (j := 3) (by simp [sepF, sepF1])]
    · -- `p=1, c=0`: `V 0 0 = 0`, `V 0 3 = 0`
      simp [V.2 h' 0, sepR_entry_zero (U := V.1 h') (i := 0) (j := 3) (by simp [sepF, sepF1])]
    · -- `p=1, c=1`: `D' h' 1 .2 1 3 = 0`, `V 1 3 = 0`
      simp [hD'.2.2 h' 1 3 (by decide) (by simp [sepF1]),
        sepR_entry_zero (U := V.1 h') (i := 1) (j := 3) (by simp [sepF, sepF0])]
    · -- `p=1, c=2`: `V 0 2 = 0`, `∑ cD h * D' h 1 .2 0 2 = 0` by `hcD_eq`
      have hs : ∑ h : Fin 2, cD h * (D' h 1).2 0 2 = 0 := by
        rw [Fin.sum_univ_two]; exact hcD_eq
      simp [hs, sepR_entry_zero (U := V.1 h') (i := 0) (j := 2) (by simp [sepF, sepF1])]
    · -- `p=1, c=3`: `V 0 3 = 0`, `V 3 3 = 0`
      simp [V.2 h' 3, sepR_entry_zero (U := V.1 h') (i := 0) (j := 3) (by simp [sepF, sepF1])]
  -- `uA` and `uD` are linearly independent in `ker pb`.
  have hker_ge2 : 2 ≤ Module.finrank F (LinearMap.ker pb) := by
    have hli : LinearIndependent F
        ![ (⟨uA, LinearMap.mem_ker.mpr hpb_uA⟩ : LinearMap.ker pb),
           ⟨uD, LinearMap.mem_ker.mpr hpb_uD⟩ ] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • uA + g 1 • uD = 0 := by
        have := congrArg Subtype.val hg
        simpa [Fin.sum_univ_two] using this
      have hg0 : g 0 = 0 := by
        obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Fin 2, cA h₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hcA_ne (funext hall)
        have hv := congrArg (fun z : sepOffSub F => (z.1 h₀).1 0 1) h0
        simp [huA, huD] at hv
        exact hv.resolve_right hh₀
      have hg1 : g 1 = 0 := by
        obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Fin 2, cD h₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hcD_ne (funext hall)
        have hv := congrArg (fun z : sepOffSub F => (z.1 h₀).1 3 0) h0
        simp [huA, huD] at hv
        exact hv.resolve_right hh₀
      intro i; fin_cases i; exact hg0; exact hg1
    simpa using hli.fintype_card_le_finrank
  have hr_off : sympRank Woff ≤ 8 := by
    have hrg_g : LinearMap.range gOff = Woff := by
      ext z
      simp only [gOff, Woff, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_map]
      exact ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
    rw [← hrg_g, ← finrank_pullback_symp gOff]
    have hrn := LinearMap.finrank_range_add_finrank_ker pb
    rw [finrank_sepOffSub F] at hrn
    change Module.finrank F (LinearMap.range pb) ≤ 8
    omega
  rw [hrg]
  exact (sympRank_sup_le_of_orth horth).trans (by omega)

/-- Helper: given a family of `m` vectors `v : Fin m → W` such that the Gram matrix
`G a b = ω(v a, v b)` is invertible (`∃ Ginv, G * Ginv = 1`), we have `m ≤ sympRank W`. -/
private lemma card_le_sympRank_of_gram_inv {r m : ℕ} {F : Type*} [Field F]
    {W : Submodule F (ChanVec (Fin 4) r F)} (v : Fin m → W)
    (Ginv : Matrix (Fin m) (Fin m) F)
    (hinv : (Matrix.of fun a b : Fin m => chanSymp (Fin 4) r F (v a).1 (v b).1) * Ginv = 1) :
    m ≤ sympRank W := by
  have hli : LinearIndependent F (fun a : Fin m => restrictSymp W (v a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : Matrix.vecMul c (Matrix.of fun a b : Fin m =>
        chanSymp (Fin 4) r F (v a).1 (v b).1) = 0 := by
      funext b
      have hb := LinearMap.congr_fun hc (v b)
      simpa [Matrix.vecMul, dotProduct, restrictSymp, LinearMap.sum_apply] using hb
    have h1 := congrArg (fun u => Matrix.vecMul u Ginv) hvec
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    intro a; exact congrFun h1 a
  have hle : Module.finrank F (Submodule.span F (Set.range fun a : Fin m => restrictSymp W (v a))) ≤
      sympRank W :=
    Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact ⟨v a, rfl⟩))
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
  exact hle

/-- Construct the basis element of `∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF)` putting `1`
at channel `h₀` and matrix entry `(a₀, b₀)`. -/
private def sepBasisElem (F : Type*) [Field F] (h₀ : Fin 2) (a₀ b₀ : Fin 4)
    (hnot : ¬ sepF b₀ a₀) : ∀ _ : Fin 2, traceOrth (coordMatSubspace F sepF) := fun h =>
  ⟨if h = h₀ then singleMat a₀ b₀ else 0,
    mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
      split_ifs with hh
      · dsimp [singleMat]; split_ifs with hij
        · exact (hnot (hij.1 ▸ hij.2 ▸ hpat)).elim
        · rfl
      · rfl⟩

/-- Computable integer version of the even-block entries of `sepWitness`. -/
private def sepEvenInt (h p : Fin 2) (i j : Fin 4) : ℤ :=
  if h == 1 && p == 0 && i == j then 1
  else if h == 0 && p == 1 && i == 2 && j == 0 then 1
  else if h == 1 && p == 1 && i == 2 && j == 3 then 1
  else if h == 1 && p == 1 && i == 0 && j == 2 then 1
  else if h == 0 && p == 0 && i == 1 && j == 2 then 1
  else 0

private lemma sepWitness_even_eq_intCast (F : Type*) [Field F] (h p : Fin 2) (i j : Fin 4) :
    (sepWitness F h p).2 i j = ((sepEvenInt h p i j : ℤ) : F) := by
  dsimp [sepWitness, sepEvenInt]
  fin_cases h <;> fin_cases p <;> fin_cases i <;> fin_cases j <;> simp

private def sepIdxL : Fin 16 → Fin 2 × Fin 4 × Fin 4 :=
  ![(0, 0, 0), (1, 0, 0),
    (0, 1, 1), (1, 1, 1),
    (0, 2, 2), (1, 2, 2),
    (0, 3, 3), (1, 3, 3),
    (0, 1, 2), (1, 0, 1),
    (0, 2, 3), (0, 3, 1),
    (1, 1, 2), (1, 3, 1),
    (1, 2, 3), (1, 3, 0)]

private def sepPairL : Fin 16 → Fin 16 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]

private def sepSignL : Fin 16 → ℤ :=
  ![1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1]

private def sepGramLInt (a b : Fin 16) : ℤ :=
  (if (sepIdxL a).2.2 == (sepIdxL b).2.1 then
    sepEvenInt (sepIdxL b).1 (sepIdxL a).1 (sepIdxL b).2.2 (sepIdxL a).2.1 else 0) -
  (if (sepIdxL b).2.2 == (sepIdxL a).2.1 then
    sepEvenInt (sepIdxL a).1 (sepIdxL b).1 (sepIdxL a).2.2 (sepIdxL b).2.1 else 0)

private lemma sepGramLInt_eq : ∀ a b : Fin 16,
    sepGramLInt a b = if (b == sepPairL a) then sepSignL a else 0 := by decide

private lemma sepPairL_inv : ∀ a : Fin 16, sepPairL (sepPairL a) = a := by decide

private lemma sepSignL_mul : ∀ a : Fin 16, sepSignL a * (-sepSignL (sepPairL a)) = 1 := by decide

private def sepIdxT : Fin 14 → Fin 2 × Fin 4 × Fin 4 :=
  ![(0, 0, 0), (1, 0, 0),
    (0, 1, 1), (1, 1, 1),
    (0, 2, 2), (1, 2, 2),
    (0, 3, 3), (1, 3, 3),
    (0, 2, 3), (0, 3, 1),
    (1, 2, 3), (1, 3, 0),
    (1, 1, 2), (0, 0, 1)]

private def sepPairT : Fin 14 → Fin 14 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12]

private def sepSignT : Fin 14 → ℤ :=
  ![1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1]

private def sepGramTInt (a b : Fin 14) : ℤ :=
  (if (sepIdxT b).2.2 == (sepIdxT a).2.1 then
    sepEvenInt (sepIdxT b).1 (sepIdxT a).1 (sepIdxT a).2.2 (sepIdxT b).2.1 else 0) -
  (if (sepIdxT a).2.2 == (sepIdxT b).2.1 then
    sepEvenInt (sepIdxT a).1 (sepIdxT b).1 (sepIdxT b).2.2 (sepIdxT a).2.1 else 0)

private lemma sepGramTInt_eq : ∀ a b : Fin 14,
    sepGramTInt a b = if (b == sepPairT a) then sepSignT a else 0 := by decide

private lemma sepPairT_inv : ∀ a : Fin 14, sepPairT (sepPairT a) = a := by decide

private lemma sepSignT_mul : ∀ a : Fin 14, sepSignT a * (-sepSignT (sepPairT a)) = 1 := by decide

/-- **Exact `(16, 14)` Left-Right Trace-Pullback Rank Separation (§7.2):**
Over EVERY field `F`, on `n = 4, r = 2` with the compatible pattern `sepF`:
1. The explicit `{0, 1}` tuple `sepWitness F` attains `sympRank (im L) = 16` and
   `sympRank (im T) = 14`;
2. Every tuple `D'` in the allowed family satisfies `sympRank (im L_{D'}) ≤ 16` and
   `sympRank (im T_{D'}) ≤ 14` (so `16` and `14` are the exact maxima);
3. Transposing both the pattern and the witness reverses the exact ranks to `14` and `16`. -/
theorem left_right_trace_rank_separation_16_14 (F : Type*) [Field F] :
    let Z := sepZ F
    let ZT := sepZT F
    let D := sepWitness F
    let DT : Fin 2 → ChanVec (Fin 4) 2 F := fun h => transposeChan (D h)
    IsSepSupported D ∧
    sympRank (LinearMap.range (channelL Z D)) = 16 ∧
    sympRank (LinearMap.range (channelT Z D)) = 14 ∧
    sympRank (LinearMap.range (channelL ZT DT)) = 14 ∧
    sympRank (LinearMap.range (channelT ZT DT)) = 16 ∧
    (∀ D' : Fin 2 → ChanVec (Fin 4) 2 F, IsSepSupported D' →
      sympRank (LinearMap.range (channelL Z D')) ≤ 16 ∧
      sympRank (LinearMap.range (channelT Z D')) ≤ 14) := by
  dsimp only
  let Z := sepZ F
  let ZT := sepZT F
  let D := sepWitness F
  let DT : Fin 2 → ChanVec (Fin 4) 2 F := fun h => transposeChan (D h)
  have hsm : ∀ a b c d : Fin 4,
      (singleMat a b : Matrix (Fin 4) (Fin 4) F) * singleMat c d =
        if b = c then singleMat a d else 0 := fun a b c d => by
    ext x y; simp only [Matrix.mul_apply, singleMat]
    by_cases hbc : b = c
    · subst hbc; rw [ite_eq_left rfl, Finset.sum_eq_single b]
      · simp only [and_true, true_and, mul_ite, mul_one, mul_zero, singleMat]
        by_cases hx : x = a <;> by_cases hy : y = d <;> simp [hx, hy]
      · intro k _ hkb; simp [hkb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right hbc]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkb : k = b
      · subst hkb; simp [hbc]
      · simp [hkb]
  -- Explicit formula for `ω(L(e_{h, a, b}), L(e_{h', c, d}))` and `ω(T(e_{h, a, b}), T(e_{h', c, d}))`.
  have hL_pair : ∀ (h h' : Fin 2) (a b c d : Fin 4) (hn1 : ¬ sepF b a) (hn2 : ¬ sepF d c),
      chanSymp (Fin 4) 2 F
        (channelL Z D (sepBasisElem F h a b hn1))
        (channelL Z D (sepBasisElem F h' c d hn2)) =
        (if b = c then (D h' h).2 d a else 0) - (if d = a then (D h h').2 b c else 0) := by
    intro h h' a b c d hn1 hn2
    have hL_eval : ∀ (h₀ : Fin 2) (a₀ b₀ : Fin 4) (hn : ¬ sepF b₀ a₀),
        channelL Z D (sepBasisElem F h₀ a₀ b₀ hn) = leftMulChan (singleMat a₀ b₀) (D h₀) := by
      intro h₀ a₀ b₀ hn
      change ∑ k : Fin 2, leftMulChan (sepBasisElem F h₀ a₀ b₀ hn k).1 (D k) = _
      rw [Finset.sum_eq_single h₀]
      · simp [sepBasisElem]
      · intro k _ hk; funext p; simp [sepBasisElem, leftMulChan, hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL_eval, hL_eval]
    simp only [chanSymp_apply, chanBracket, leftMulChan, Matrix.trace_sum, Matrix.trace_sub]
    have hterm1 : ∑ p : Fin 2, (singleMat a b * (D h p).1 * (singleMat c d * (D h' p).2)).trace =
        if b = c then (D h' h).2 d a else 0 := by
      rw [Finset.sum_eq_single h]
      · have h1 : (D h h).1 = 1 := by simp [D, sepWitness]
        rw [h1, mul_one, ← Matrix.mul_assoc, hsm a b c d]
        split_ifs
        · rw [Matrix.trace_mul_comm, trace_mul_singleMat]
        · rw [zero_mul, Matrix.trace_zero]
      · intro p _ hph
        have h0 : (D h p).1 = 0 := by simp [D, sepWitness, hph]
        rw [h0, mul_zero, zero_mul, Matrix.trace_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hterm2 : ∑ p : Fin 2, (singleMat a b * (D h p).2 * (singleMat c d * (D h' p).1)).trace =
        if d = a then (D h h').2 b c else 0 := by
      rw [Finset.sum_eq_single h']
      · have h1 : (D h' h').1 = 1 := by simp [D, sepWitness]
        rw [h1, mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsm c d a b]
        split_ifs
        · rw [Matrix.trace_mul_comm, trace_mul_singleMat]
        · rw [zero_mul, Matrix.trace_zero]
      · intro p _ hph
        have h0 : (D h' p).1 = 0 := by simp [D, sepWitness, hph]
        rw [h0, mul_zero, mul_zero, Matrix.trace_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_sub_distrib, hterm1, hterm2]
  have hT_pair : ∀ (h h' : Fin 2) (a b c d : Fin 4) (hn1 : ¬ sepF b a) (hn2 : ¬ sepF d c),
      chanSymp (Fin 4) 2 F
        (channelT Z D (sepBasisElem F h a b hn1))
        (channelT Z D (sepBasisElem F h' c d hn2)) =
        (if d = a then (D h' h).2 b c else 0) - (if b = c then (D h h').2 d a else 0) := by
    intro h h' a b c d hn1 hn2
    have hT_eval : ∀ (h₀ : Fin 2) (a₀ b₀ : Fin 4) (hn : ¬ sepF b₀ a₀),
        channelT Z D (sepBasisElem F h₀ a₀ b₀ hn) = rightMulChan (D h₀) (singleMat a₀ b₀) := by
      intro h₀ a₀ b₀ hn
      change ∑ k : Fin 2, rightMulChan (D k) (sepBasisElem F h₀ a₀ b₀ hn k).1 = _
      rw [Finset.sum_eq_single h₀]
      · simp [sepBasisElem]
      · intro k _ hk; funext p; simp [sepBasisElem, rightMulChan, hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hT_eval, hT_eval]
    simp only [chanSymp_apply, chanBracket, rightMulChan, Matrix.trace_sum, Matrix.trace_sub]
    have hterm1 : ∑ p : Fin 2, ((D h p).1 * singleMat a b * ((D h' p).2 * singleMat c d)).trace =
        if d = a then (D h' h).2 b c else 0 := by
      rw [Finset.sum_eq_single h]
      · have h1 : (D h h).1 = 1 := by simp [D, sepWitness]
        rw [h1, one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, hsm c d a b]
        split_ifs
        · rw [trace_mul_singleMat]
        · rw [mul_zero, Matrix.trace_zero]
      · intro p _ hph
        have h0 : (D h p).1 = 0 := by simp [D, sepWitness, hph]
        rw [h0, zero_mul, zero_mul, Matrix.trace_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hterm2 : ∑ p : Fin 2, ((D h p).2 * singleMat a b * ((D h' p).1 * singleMat c d)).trace =
        if b = c then (D h h').2 d a else 0 := by
      rw [Finset.sum_eq_single h']
      · have h1 : (D h' h').1 = 1 := by simp [D, sepWitness]
        rw [h1, one_mul, Matrix.mul_assoc, hsm a b c d]
        split_ifs
        · rw [trace_mul_singleMat]
        · rw [mul_zero, Matrix.trace_zero]
      · intro p _ hph
        have h0 : (D h' p).1 = 0 := by simp [D, sepWitness, hph]
        rw [h0, zero_mul, mul_zero, Matrix.trace_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_sub_distrib, hterm1, hterm2]
  -- Lower bound `16 ≤ sympRank (range (channelL Z D))` via 8 disjoint paired basis vectors!
  have hL_ge : 16 ≤ sympRank (LinearMap.range (channelL Z D)) := by
    have hokL : ∀ k : Fin 16, ¬ sepF (sepIdxL k).2.2 (sepIdxL k).2.1 := fun k => by
      fin_cases k <;> simp [sepIdxL, sepF, sepF0, sepF1]
    let vL : Fin 16 → LinearMap.range (channelL Z D) := fun k =>
      ⟨channelL Z D (sepBasisElem F (sepIdxL k).1 (sepIdxL k).2.1 (sepIdxL k).2.2 (hokL k)),
        ⟨_, rfl⟩⟩
    let gramL : Matrix (Fin 16) (Fin 16) F :=
      Matrix.of fun a b => chanSymp (Fin 4) 2 F (vL a).1 (vL b).1
    have hgramL_entry : ∀ a b : Fin 16,
        gramL a b = if b = sepPairL a then (sepSignL a : F) else 0 := fun a b => by
      have hcast : gramL a b = ((sepGramLInt a b : ℤ) : F) := by
        simp only [gramL, Matrix.of_apply, vL, hL_pair, sepGramLInt, D, sepWitness_even_eq_intCast,
          Int.cast_sub, beq_iff_eq]
        split_ifs <;> simp
      rw [hcast, sepGramLInt_eq a b]
      simp only [beq_iff_eq]
      split_ifs <;> simp
    have hGL_sq : gramL * (-gramL) = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (sepPairL a)]
      · rw [Matrix.neg_apply, hgramL_entry a (sepPairL a), hgramL_entry (sepPairL a) b,
          ite_eq_left rfl, sepPairL_inv a]
        by_cases hba : b = a
        · rw [hba, ite_eq_left rfl, ite_eq_left rfl]
          have h1 : ((sepSignL a * (-sepSignL (sepPairL a)) : ℤ) : F) = (1 : F) := by
            rw [sepSignL_mul a]; exact Int.cast_one
          simpa using h1
        · rw [ite_eq_right hba, ite_eq_right (Ne.symm hba), neg_zero, mul_zero]
      · intro c _ hc
        rw [hgramL_entry a c, ite_eq_right hc, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact card_le_sympRank_of_gram_inv vL (-gramL) hGL_sq
  -- Lower bound `14 ≤ sympRank (range (channelT Z D))` via 7 disjoint paired basis vectors!
  have hT_ge : 14 ≤ sympRank (LinearMap.range (channelT Z D)) := by
    have hokT : ∀ k : Fin 14, ¬ sepF (sepIdxT k).2.2 (sepIdxT k).2.1 := fun k => by
      fin_cases k <;> simp [sepIdxT, sepF, sepF0, sepF1]
    let vT : Fin 14 → LinearMap.range (channelT Z D) := fun k =>
      ⟨channelT Z D (sepBasisElem F (sepIdxT k).1 (sepIdxT k).2.1 (sepIdxT k).2.2 (hokT k)),
        ⟨_, rfl⟩⟩
    let gramT : Matrix (Fin 14) (Fin 14) F :=
      Matrix.of fun a b => chanSymp (Fin 4) 2 F (vT a).1 (vT b).1
    have hgramT_entry : ∀ a b : Fin 14,
        gramT a b = if b = sepPairT a then (sepSignT a : F) else 0 := fun a b => by
      have hcast : gramT a b = ((sepGramTInt a b : ℤ) : F) := by
        simp only [gramT, Matrix.of_apply, vT, hT_pair, sepGramTInt, D, sepWitness_even_eq_intCast,
          Int.cast_sub, beq_iff_eq]
        split_ifs <;> simp
      rw [hcast, sepGramTInt_eq a b]
      simp only [beq_iff_eq]
      split_ifs <;> simp
    have hGT_sq : gramT * (-gramT) = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (sepPairT a)]
      · rw [Matrix.neg_apply, hgramT_entry a (sepPairT a), hgramT_entry (sepPairT a) b,
          ite_eq_left rfl, sepPairT_inv a]
        by_cases hba : b = a
        · rw [hba, ite_eq_left rfl, ite_eq_left rfl]
          have h1 : ((sepSignT a * (-sepSignT (sepPairT a)) : ℤ) : F) = (1 : F) := by
            rw [sepSignT_mul a]; exact Int.cast_one
          simpa using h1
        · rw [ite_eq_right hba, ite_eq_right (Ne.symm hba), neg_zero, mul_zero]
      · intro c _ hc
        rw [hgramT_entry a c, ite_eq_right hc, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact card_le_sympRank_of_gram_inv vT (-gramT) hGT_sq
  have hL_eq : sympRank (LinearMap.range (channelL Z D)) = 16 :=
    le_antisymm (sep1614_left_rank_le (sepWitness_supported F)) hL_ge
  have hT_eq : sympRank (LinearMap.range (channelT Z D)) = 14 :=
    le_antisymm (sep1614_right_rank_le (sepWitness_supported F)) hT_ge
  -- Transpose duality swaps `range (channelL ZT DT)` with `(range (channelT Z D)).map transposeChan`
  -- and `range (channelT ZT DT)` with `(range (channelL Z D)).map transposeChan`!
  have htr_L : LinearMap.range (channelL ZT DT) =
      (LinearMap.range (channelT Z D)).map (transposeChanEquiv (Fin 4) 2 F).toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨U, rfl⟩
      let UT : ∀ _ : Fin 2, traceOrth (Z 0) := fun h =>
        ⟨(U h).1ᵀ, mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
          simpa using (mem_traceOrth_coordMatSubspace.mp (U h).2) j i hpat⟩
      refine ⟨channelT Z D UT, ⟨UT, rfl⟩, ?_⟩
      funext p
      apply Prod.ext
      · change ((∑ h : Fin 2, rightMulChan (D h) (UT h).1) p).1ᵀ =
            ((∑ h : Fin 2, leftMulChan (U h).1 (DT h)) p).1
        simp only [Finset.sum_apply, Prod.fst_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul, Matrix.transpose_transpose]
      · change ((∑ h : Fin 2, rightMulChan (D h) (UT h).1) p).2ᵀ =
            ((∑ h : Fin 2, leftMulChan (U h).1 (DT h)) p).2
        simp only [Finset.sum_apply, Prod.snd_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul, Matrix.transpose_transpose]
    · rintro ⟨_, ⟨U, rfl⟩, rfl⟩
      let UT : ∀ _ : Fin 2, traceOrth (ZT 0) := fun h =>
        ⟨(U h).1ᵀ, mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
          simpa using (mem_traceOrth_coordMatSubspace.mp (U h).2) j i hpat⟩
      refine ⟨UT, ?_⟩
      funext p
      apply Prod.ext
      · change ((∑ h : Fin 2, leftMulChan (UT h).1 (DT h)) p).1 =
            ((∑ h : Fin 2, rightMulChan (D h) (U h).1) p).1ᵀ
        simp only [Finset.sum_apply, Prod.fst_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul]
      · change ((∑ h : Fin 2, leftMulChan (UT h).1 (DT h)) p).2 =
            ((∑ h : Fin 2, rightMulChan (D h) (U h).1) p).2ᵀ
        simp only [Finset.sum_apply, Prod.snd_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul]
  have htr_T : LinearMap.range (channelT ZT DT) =
      (LinearMap.range (channelL Z D)).map (transposeChanEquiv (Fin 4) 2 F).toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨U, rfl⟩
      let UT : ∀ _ : Fin 2, traceOrth (Z 0) := fun h =>
        ⟨(U h).1ᵀ, mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
          simpa using (mem_traceOrth_coordMatSubspace.mp (U h).2) j i hpat⟩
      refine ⟨channelL Z D UT, ⟨UT, rfl⟩, ?_⟩
      funext p
      apply Prod.ext
      · change ((∑ h : Fin 2, leftMulChan (UT h).1 (D h)) p).1ᵀ =
            ((∑ h : Fin 2, rightMulChan (DT h) (U h).1) p).1
        simp only [Finset.sum_apply, Prod.fst_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul, Matrix.transpose_transpose]
      · change ((∑ h : Fin 2, leftMulChan (UT h).1 (D h)) p).2ᵀ =
            ((∑ h : Fin 2, rightMulChan (DT h) (U h).1) p).2
        simp only [Finset.sum_apply, Prod.snd_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul, Matrix.transpose_transpose]
    · rintro ⟨_, ⟨U, rfl⟩, rfl⟩
      let UT : ∀ _ : Fin 2, traceOrth (ZT 0) := fun h =>
        ⟨(U h).1ᵀ, mem_traceOrth_coordMatSubspace.mpr fun i j hpat => by
          simpa using (mem_traceOrth_coordMatSubspace.mp (U h).2) j i hpat⟩
      refine ⟨UT, ?_⟩
      funext p
      apply Prod.ext
      · change ((∑ h : Fin 2, rightMulChan (DT h) (UT h).1) p).1 =
            ((∑ h : Fin 2, leftMulChan (U h).1 (D h)) p).1ᵀ
        simp only [Finset.sum_apply, Prod.fst_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul]
      · change ((∑ h : Fin 2, rightMulChan (DT h) (UT h).1) p).2 =
            ((∑ h : Fin 2, leftMulChan (U h).1 (D h)) p).2ᵀ
        simp only [Finset.sum_apply, Prod.snd_sum, Matrix.transpose_sum, rightMulChan, leftMulChan,
          DT, UT, transposeChan, Matrix.transpose_mul]
  have hLT_eq : sympRank (LinearMap.range (channelL ZT DT)) = 14 := by
    rw [htr_L, sympRank_map_transposeChan, hT_eq]
  have hTT_eq : sympRank (LinearMap.range (channelT ZT DT)) = 16 := by
    rw [htr_T, sympRank_map_transposeChan, hL_eq]
  exact ⟨sepWitness_supported F, hL_eq, hT_eq, hLT_eq, hTT_eq,
    fun D' hD' => ⟨sep1614_left_rank_le hD', sep1614_right_rank_le hD'⟩⟩

end RankSeparation1614

end DATG.Core.SymplecticChannels
