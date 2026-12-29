/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.StationaryQuadratic

/-!
# DATG.Core.InhomogeneousSchur — Inhomogeneous Schur-Reward Compression, Diagonal Chain Conjugacy, Iterated Reward Towers, Separator Additivity, & Constructive Kac–Poisson Potentials

Sovereign, maximum-generality `DATG.Core` matrix and Markov-chain engine extending
`DATG.Core.StationaryQuadratic` and `DATG.Core.SchurMonotonicity` to inhomogeneous reward
vectors and coboundary leveling:

1. **Inhomogeneous Schur-Reward Operator & Stationary Conservation (`schurReward`):**
   - `blockVec g S` restricts a vertex function `g : V → ℝ` to a subset `S : Finset V`.
   - `schurReward P S g := g_S + P_{S, Sᶜ} (I - P_{Sᶜ, Sᶜ})⁻¹ g_{Sᶜ}` compresses any column reward
     `g` onto a retained set `S`.
   - Exact stationary conservation `π ⬝ᵥ g = (blockVec π S) ⬝ᵥ schurReward P S g`
     (`schurReward_stationary_conservation`) and coboundary invariance
     `π ⬝ᵥ g = (blockVec π S) ⬝ᵥ (schurReward P S g + (1 - schurTraceChain P S) *ᵥ hS)`
     (`schurReward_add_coboundary_conservation`), valid for arbitrary square matrices `P` with
     `Pᵀ *ᵥ π = π` and invertible `I - P_{Sᶜ, Sᶜ}` (no sign assumption required for conservation).
2. **Exact Diagonal-Scaling & Chain-1 / Chain-2 Conjugacy:**
   - General diagonal-conjugacy laws whenever `1 - L = (q • diagonal s) * (1 - P)` with `q ≠ 0`
     and `∀ i, s i ≠ 0`: stationary measure scaling `π i = m i * s i / ∑ k, m k * s k`,
     eliminated-block inverse scaling `(I - L_{II})⁻¹ = q⁻¹ • ((I - P_{II})⁻¹ * diag(s_I)⁻¹)`,
     Schur-trace conjugacy `1 - T_S^{(L)} = (q • diag(s_S)) * (1 - T_S^{(P)})`, and exact
     Schur-reward scaling `schurReward L S (s * g) = diag(s_S) * schurReward P S g`.
   - Exact instantiation to `weightBiasedMarkov D x` and `secondMarkov D q x` whenever
     `loadMatrix D q *ᵥ x = 1` (`q > 0, x > 0`).
3. **Crabtree–Haynsworth Iterated Reward Tower Law & Cut-Separator Branch Additivity:**
   - Bordered-matrix proof via `SchurMonotonicity.crabtree_haynsworth_quotient` showing that
     iterated reward compression `V → S → K` matches direct compression `V → K` verbatim
     (`schurReward_tower`).
   - Exact branch-additive decomposition `schurReward_separator_decomp` across any partition
     `Sᶜ = A ⊔ B` with zero cross-transitions `P_{AB} = 0, P_{BA} = 0` (plus irreducible
     stochastic specialization `schurReward_separator_decomp_of_irreducible`).
4. **Constructive Pinned M-Matrix Kac–Poisson Potential & Minimax Equivalence:**
   - Explicit pinned inverse-positivity `isInvNonneg_one_sub_schurTraceChain_compl_singleton` via
     `SchurMonotonicity.schurComp_inv_nonneg`.
   - Constructive pinned potential `exists_kac_poisson_potential`: pinning `h_S s₀ = 0` and setting
     `h_{S'} = (I - (T_S)_{S', S'})⁻¹ *ᵥ (c • 1 - (schurReward P S g)_{S'})` solves the exact
     Poisson equation `schurReward P S g + (1 - T_S) *ᵥ h_S = c • 1` with `c = (π ⬝ᵥ g) / π(S)`
     and proves the Kac return-time identity `1 + τ_{s₀} = π(S) / π s₀`.
   - Exact coboundary positivity equivalences (`dotProduct_nonneg_iff_exists_coboundary_nonneg`,
     `dotProduct_pos_iff_exists_coboundary_pos`).
-/

namespace DATG.Core.InhomogeneousSchur

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.SpectralPerron
open DATG.Core.StationaryQuadratic

/-! ## Section 1: Inhomogeneous Schur-Reward Operator & Stationary Conservation -/

section SchurRewardConservation

variable {V : Type*}

/-- Restriction of a vector `g : V → R` to a finite subset `S : Finset V`. -/
def blockVec {R : Type*} (g : V → R) (S : Finset V) : {i : V // i ∈ S} → R :=
  fun i => g i.1

@[simp]
lemma blockVec_apply {R : Type*} (g : V → R) (S : Finset V) (i : {x : V // x ∈ S}) :
    blockVec g S i = g i.1 := rfl

/-- Inhomogeneous Schur-compressed reward on retained subset `S`:
`schurReward P S g = g_S + P_{S, Sᶜ} (I - P_{Sᶜ, Sᶜ})⁻¹ g_{Sᶜ}`. -/
noncomputable def schurReward [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (S : Finset V) (g : V → ℝ) : {i : V // i ∈ S} → ℝ :=
  blockVec g S +
    (SchurMonotonicity.blockSub P S Sᶜ *
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹) *ᵥ blockVec g Sᶜ

lemma schurReward_add [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (S : Finset V) (g₁ g₂ : V → ℝ) :
    schurReward P S (g₁ + g₂) = schurReward P S g₁ + schurReward P S g₂ := by
  ext i
  have hblk : blockVec (g₁ + g₂) Sᶜ = blockVec g₁ Sᶜ + blockVec g₂ Sᶜ := rfl
  simp only [schurReward, hblk, Matrix.mulVec_add, Pi.add_apply, blockVec_apply]
  ring

lemma schurReward_smul [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (S : Finset V) (a : ℝ) (g : V → ℝ) :
    schurReward P S (a • g) = a • schurReward P S g := by
  ext i
  have hblk : blockVec (a • g) Sᶜ = a • blockVec g Sᶜ := rfl
  simp only [schurReward, hblk, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    blockVec_apply]
  ring

lemma schurReward_nonneg [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsNonneg P) {S : Finset V}
    (hN : IsNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹)
    {g : V → ℝ} (hg : ∀ i : V, 0 ≤ g i) (i : {x : V // x ∈ S}) :
    0 ≤ schurReward P S g i := by
  unfold schurReward
  simp only [Pi.add_apply, blockVec_apply]
  refine add_nonneg (hg i.1) ?_
  have hprod : ∀ a b, 0 ≤ (SchurMonotonicity.blockSub P S Sᶜ *
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹) a b := fun a b => by
    simp only [Matrix.mul_apply, SchurMonotonicity.blockSub_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP a.1 k.1) (hN k b)
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hprod i k) (hg k.1)

lemma dotProduct_split_compl [Fintype V] [DecidableEq V]
    (u v : V → ℝ) (S : Finset V) :
    dotProduct u v =
      dotProduct (blockVec u S) (blockVec v S) + dotProduct (blockVec u Sᶜ) (blockVec v Sᶜ) := by
  simp only [dotProduct, blockVec_apply]
  rw [← Finset.sum_add_sum_compl S (fun i => u i * v i)]
  congr 1
  · rw [Finset.univ_eq_attach, Finset.sum_attach S (fun i => u i * v i)]
  · rw [Finset.univ_eq_attach, Finset.sum_attach Sᶜ (fun i => u i * v i)]

/-- Transpose of a nonsingular matrix inverse equals the inverse of its transpose. -/
private lemma inv_transpose_eq [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : IsUnit A.det) :
    (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
  have hAT : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
  calc (Aᵀ)⁻¹ = (Aᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (Aᵀ)⁻¹ * (Aᵀ * (A⁻¹)ᵀ) := by rw [hmul]
    _ = ((Aᵀ)⁻¹ * Aᵀ) * (A⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * (A⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hAT]
    _ = (A⁻¹)ᵀ := Matrix.one_mul _

/-- Stationary measure elimination on the complement `Sᶜ`:
`π_{Sᶜ} = ((I - P_{Sᶜ, Sᶜ})⁻¹)ᵀ *ᵥ P_{S, Sᶜ}ᵀ *ᵥ π_S`. -/
theorem stationary_compl_eq [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} {S : Finset V}
    (hStat : Pᵀ *ᵥ π = π)
    (hInv : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det) :
    blockVec π Sᶜ =
      ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹)ᵀ *ᵥ
        ((SchurMonotonicity.blockSub P S Sᶜ)ᵀ *ᵥ blockVec π S) := by
  let D := SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ
  have hDT_eq : Dᵀ *ᵥ blockVec π Sᶜ = (SchurMonotonicity.blockSub P S Sᶜ)ᵀ *ᵥ blockVec π S := by
    ext i
    have hrow := congrFun hStat i.1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hrow
    have hsplit : ∑ j : V, P j i.1 * π j =
        (∑ j : {x : V // x ∈ S}, P j.1 i.1 * π j.1) +
        (∑ j : {x : V // x ∈ Sᶜ}, P j.1 i.1 * π j.1) := by
      rw [← Finset.sum_add_sum_compl S (fun j => P j i.1 * π j)]
      congr 1
      · rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => P j i.1 * π j)]
      · rw [Finset.univ_eq_attach, Finset.sum_attach Sᶜ (fun j => P j i.1 * π j)]
    have hD_eval : (Dᵀ *ᵥ blockVec π Sᶜ) i =
        π i.1 - ∑ j : {x : V // x ∈ Sᶜ}, P j.1 i.1 * π j.1 := by
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        SignedSupport.principalSub_apply, Matrix.sub_apply, Matrix.one_apply, blockVec_apply]
      have hterm : ∀ j : {x : V // x ∈ Sᶜ},
          ((if j.1 = i.1 then (1 : ℝ) else 0) - P j.1 i.1) * π j.1 =
            (if j = i then π j.1 else 0) - P j.1 i.1 * π j.1 := fun j => by
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp [hji, hne]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hD_eval]
    change π i.1 - ∑ j : {x : V // x ∈ Sᶜ}, P j.1 i.1 * π j.1 =
      ∑ j : {x : V // x ∈ S}, P j.1 i.1 * π j.1
    linarith
  have hDT_u : IsUnit Dᵀ.det := by simpa [Matrix.det_transpose] using hInv
  have hmul : (D⁻¹)ᵀ * Dᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv D hInv, Matrix.transpose_one]
  calc blockVec π Sᶜ
      = (1 : Matrix _ _ ℝ) *ᵥ blockVec π Sᶜ := (Matrix.one_mulVec _).symm
    _ = ((D⁻¹)ᵀ * Dᵀ) *ᵥ blockVec π Sᶜ := by rw [hmul]
    _ = (D⁻¹)ᵀ *ᵥ (Dᵀ *ᵥ blockVec π Sᶜ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (D⁻¹)ᵀ *ᵥ ((SchurMonotonicity.blockSub P S Sᶜ)ᵀ *ᵥ blockVec π S) := by rw [hDT_eq]

/-- Algebraic stationarity of `blockVec π S` under `schurTraceChain P S` (requiring only
`Pᵀ *ᵥ π = π` and invertibility of `I - P_{Sᶜ, Sᶜ}`). -/
theorem schurTraceChain_transpose_mulVec_blockVec [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} {S : Finset V}
    (hStat : Pᵀ *ᵥ π = π)
    (hInv : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det) :
    (schurTraceChain P S)ᵀ *ᵥ blockVec π S = blockVec π S := by
  have hQtm : ((1 : Matrix V V ℝ) - P)ᵀ *ᵥ π = 0 := by
    ext i
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.zero_apply]
    rw [congrFun hStat i, sub_self]
  have hInvT : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P)ᵀ Sᶜ).det := by
    rw [SignedSupport.principalSub_transpose, Matrix.det_transpose]
    exact hInv
  have helim := SchurMonotonicity.schurComp_mulVec_elimination ((1 : Matrix V V ℝ) - P)ᵀ S hInvT π
  have hzero : (SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - P) S)ᵀ *ᵥ blockVec π S = 0 := by
    rw [← SchurMonotonicity.schurComp_transpose]
    change SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - P)ᵀ S *ᵥ (fun i => π i.1) = 0
    rw [helim, hQtm]
    ext i
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero, sub_self]
  rw [← one_sub_schurTraceChain_eq_schurComp, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
  ext i
  have hi := congrFun hzero i
  simp only [Pi.sub_apply, Pi.zero_apply] at hi
  linarith

/-- **Inhomogeneous Stationary Conservation Law:**
`π ⬝ᵥ g = (blockVec π S) ⬝ᵥ schurReward P S g`. -/
theorem schurReward_stationary_conservation [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} (g : V → ℝ) {S : Finset V}
    (hStat : Pᵀ *ᵥ π = π)
    (hInv : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det) :
    dotProduct π g = dotProduct (blockVec π S) (schurReward P S g) := by
  rw [dotProduct_split_compl π g S, schurReward, dotProduct_add]
  congr 1
  rw [stationary_compl_eq hStat hInv]
  let N := (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹
  let B := SchurMonotonicity.blockSub P S Sᶜ
  calc dotProduct (Nᵀ *ᵥ (Bᵀ *ᵥ blockVec π S)) (blockVec g Sᶜ)
      = dotProduct ((Bᵀ *ᵥ blockVec π S) ᵥ* N) (blockVec g Sᶜ) := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct (Bᵀ *ᵥ blockVec π S) (N *ᵥ blockVec g Sᶜ) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct ((blockVec π S) ᵥ* B) (N *ᵥ blockVec g Sᶜ) := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct (blockVec π S) (B *ᵥ (N *ᵥ blockVec g Sᶜ)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct (blockVec π S) ((B * N) *ᵥ blockVec g Sᶜ) := by
          rw [Matrix.mulVec_mulVec]

/-- **Coboundary-Invariant Stationary Conservation Law:**
For every potential `hS : {i : V // i ∈ S} → ℝ`,
`π ⬝ᵥ g = (blockVec π S) ⬝ᵥ (schurReward P S g + (1 - schurTraceChain P S) *ᵥ hS)`. -/
theorem schurReward_add_coboundary_conservation [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {π : V → ℝ} (g : V → ℝ) {S : Finset V}
    (hStat : Pᵀ *ᵥ π = π)
    (hInv : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det)
    (hS : {i : V // i ∈ S} → ℝ) :
    dotProduct π g =
      dotProduct (blockVec π S)
        (schurReward P S g +
          ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - schurTraceChain P S) *ᵥ hS) := by
  rw [dotProduct_add, ← schurReward_stationary_conservation g hStat hInv]
  have hcob : dotProduct (blockVec π S)
      (((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - schurTraceChain P S) *ᵥ hS) = 0 := by
    have hTstat := schurTraceChain_transpose_mulVec_blockVec hStat hInv
    calc dotProduct (blockVec π S) (((1 : Matrix _ _ ℝ) - schurTraceChain P S) *ᵥ hS)
        = dotProduct (blockVec π S ᵥ* ((1 : Matrix _ _ ℝ) - schurTraceChain P S)) hS :=
            Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (((1 : Matrix _ _ ℝ) - schurTraceChain P S)ᵀ *ᵥ blockVec π S) hS := by
            rw [Matrix.mulVec_transpose]
      _ = dotProduct 0 hS := by
            congr 1
            ext i
            simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
              Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
            rw [congrFun hTstat i, sub_self]
      _ = 0 := by simp
  rw [hcob, add_zero]

end SchurRewardConservation

/-! ## Section 2: Exact Diagonal-Scaling & Chain-1 / Chain-2 Conjugacy -/

section DiagonalConjugacy

variable {V : Type*}

/-- **General Diagonal-Scaling Conjugacy:**
Whenever `1 - L = (q • diagonal s) * (1 - P)` with `q ≠ 0` and `∀ i, s i ≠ 0`:
1. Stationary measures scale by `s`: `Lᵀ *ᵥ m = m ↔ Pᵀ *ᵥ (fun i => m i * s i) = fun i => m i * s i`;
2. Complement-block invertibility matches and `(I - L_{Sᶜ, Sᶜ})⁻¹ = q⁻¹ • ((I - P_{Sᶜ, Sᶜ})⁻¹ * diag(s_{Sᶜ})⁻¹)`;
3. Schur-trace matrices satisfy `1 - T_S^{(L)} = (q • diag(s_S)) * (1 - T_S^{(P)})`;
4. Schur rewards satisfy `schurReward L S (fun i => s i * g i) = fun i => s i.1 * schurReward P S g i`. -/
theorem diagonal_conjugacy_schur [Fintype V] [DecidableEq V]
    {P L : Matrix V V ℝ} {q : ℝ} (hq : q ≠ 0) {s : V → ℝ} (hs : ∀ i : V, s i ≠ 0)
    (hconj : (1 : Matrix V V ℝ) - L = (q • Matrix.diagonal s) * ((1 : Matrix V V ℝ) - P))
    (S : Finset V) :
    (∀ m : V → ℝ, Lᵀ *ᵥ m = m ↔ Pᵀ *ᵥ (fun i => m i * s i) = fun i => m i * s i) ∧
    (IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ).det ↔
      IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det) ∧
    (IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det →
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ =
        q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
          Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹)) ∧
      (1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain L S =
        (q • Matrix.diagonal (blockVec s S)) *
          ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain P S) ∧
      ∀ g : V → ℝ,
        schurReward L S (fun i => s i * g i) =
          fun i => s i.1 * schurReward P S g i) := by
  have hentry : ∀ i j : V, ((1 : Matrix V V ℝ) - L) i j = q * s i * ((1 : Matrix V V ℝ) - P) i j := by
    intro i j
    have h := congrFun (congrFun hconj i) j
    simpa [Matrix.smul_mul, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc] using h
  have hstat_iff : ∀ m : V → ℝ,
      Lᵀ *ᵥ m = m ↔ Pᵀ *ᵥ (fun i => m i * s i) = fun i => m i * s i := by
    intro m
    have hkey : ((1 : Matrix V V ℝ) - L)ᵀ *ᵥ m =
        q • (((1 : Matrix V V ℝ) - P)ᵀ *ᵥ (fun i => m i * s i)) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hentry i j]; ring
    have hL_iff : Lᵀ *ᵥ m = m ↔ ((1 : Matrix V V ℝ) - L)ᵀ *ᵥ m = 0 := by
      constructor
      · intro h; ext i
        simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.zero_apply, congrFun h i, sub_self]
      · intro h; ext i
        have hi := congrFun h i
        simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.zero_apply] at hi
        linarith
    have hP_iff : Pᵀ *ᵥ (fun i => m i * s i) = (fun i => m i * s i) ↔
        ((1 : Matrix V V ℝ) - P)ᵀ *ᵥ (fun i => m i * s i) = 0 := by
      constructor
      · intro h; ext i
        simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.zero_apply, congrFun h i, sub_self]
      · intro h; ext i
        have hi := congrFun h i
        simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.zero_apply] at hi
        linarith
    rw [hL_iff, hP_iff, hkey, smul_eq_zero]
    exact ⟨fun h => h.resolve_left hq, Or.inr⟩
  let Ds_I : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ :=
    q • Matrix.diagonal (blockVec s Sᶜ)
  let Ds_I_inv : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ :=
    q⁻¹ • Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹)
  have hDs_mul : Ds_I * Ds_I_inv = 1 := by
    ext i j
    simp only [Ds_I, Ds_I_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, blockVec_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsi : s i.1 ≠ 0 := hs i.1
      field_simp [hq, hsi]
    · simp [hij]
  have hDs_det : IsUnit Ds_I.det := by
    have hdet1 : Ds_I.det * Ds_I_inv.det = 1 := by rw [← Matrix.det_mul, hDs_mul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hsub_eq : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ =
      Ds_I * SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ := by
    ext i j
    simp only [SignedSupport.principalSub_apply, Ds_I, Matrix.smul_mul, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, blockVec_apply, hentry i.1 j.1, mul_assoc]
  have hunit_iff : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ).det ↔
      IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det := by
    rw [hsub_eq, Matrix.det_mul, IsUnit.mul_iff]
    exact ⟨fun h => h.2, fun h => ⟨hDs_det, h⟩⟩
  refine ⟨hstat_iff, hunit_iff, fun hInvP => ?_⟩
  have hInvL : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ).det :=
    hunit_iff.mpr hInvP
  have hNL_eq : (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ =
      q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
        Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹)) := by
    have hmul : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ *
        ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv) = 1 := by
      rw [hsub_eq, Matrix.mul_assoc, ← Matrix.mul_assoc
        (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ),
        Matrix.mul_nonsing_inv _ hInvP, Matrix.one_mul, hDs_mul]
    have hinv : (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ =
        (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv := by
      calc (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹
          = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ *
              (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ *
                ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv)) := by
            rw [hmul]
        _ = ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ *
              SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) *
              ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv) := by
            rw [Matrix.nonsing_inv_mul _ hInvL]
        _ = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * Ds_I_inv :=
            Matrix.one_mul _
    rw [hinv]
    simp only [Ds_I_inv, Matrix.mul_smul]
  have hL_SI : SchurMonotonicity.blockSub L S Sᶜ =
      (q • Matrix.diagonal (blockVec s S)) * SchurMonotonicity.blockSub P S Sᶜ := by
    ext i j
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.mp j.2) (h ▸ i.2)
    have h := hentry i.1 j.1
    simp only [Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, zero_sub] at h
    simp only [SchurMonotonicity.blockSub_apply, Matrix.smul_mul, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, blockVec_apply]
    linarith
  have hL_IS : SchurMonotonicity.blockSub L Sᶜ S =
      (q • Matrix.diagonal (blockVec s Sᶜ)) * SchurMonotonicity.blockSub P Sᶜ S := by
    ext i j
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.mp i.2) (h.symm ▸ j.2)
    have h := hentry i.1 j.1
    simp only [Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, zero_sub] at h
    simp only [SchurMonotonicity.blockSub_apply, Matrix.smul_mul, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, blockVec_apply]
    linarith
  have hdiag_cancel :
      Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹) * Matrix.diagonal (blockVec s Sᶜ) =
        (1 : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hs i.1)]
    · simp [hij]
  refine ⟨hNL_eq, ?_, ?_⟩
  · rw [one_sub_schurTraceChain_eq_schurComp L S, one_sub_schurTraceChain_eq_schurComp P S]
    unfold SchurMonotonicity.schurComp
    have hSS : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) S =
        (q • Matrix.diagonal (blockVec s S)) * SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) S := by
      ext i j
      simp only [SignedSupport.principalSub_apply, Matrix.smul_mul, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, blockVec_apply, hentry i.1 j.1, mul_assoc]
    have hB12 : SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - L) S Sᶜ =
        (q • Matrix.diagonal (blockVec s S)) *
          SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ := by
      ext i j
      simp only [SchurMonotonicity.blockSub_apply, Matrix.smul_mul, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, blockVec_apply, hentry i.1 j.1, mul_assoc]
    have hB21 : SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - L) Sᶜ S =
        (q • Matrix.diagonal (blockVec s Sᶜ)) *
          SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S := by
      ext i j
      simp only [SchurMonotonicity.blockSub_apply, Matrix.smul_mul, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul, blockVec_apply, hentry i.1 j.1, mul_assoc]
    rw [hSS, hB12, hB21, hNL_eq]
    have hmid :
        ((q • Matrix.diagonal (blockVec s S)) *
            SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ) *
          (q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
            Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹))) *
          ((q • Matrix.diagonal (blockVec s Sᶜ)) *
            SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S) =
        (q • Matrix.diagonal (blockVec s S)) *
          (SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
            SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S) := by
      calc _
          = (q * (q⁻¹ * q)) • (Matrix.diagonal (blockVec s S) *
              SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ *
              (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
              (Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹) *
                Matrix.diagonal (blockVec s Sᶜ)) *
              SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = q • (Matrix.diagonal (blockVec s S) *
              (SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ *
                (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
                SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S)) := by
            rw [hdiag_cancel, Matrix.mul_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
            simp only [Matrix.mul_assoc]
        _ = (q • Matrix.diagonal (blockVec s S)) *
              (SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ *
                (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
                SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S) := by
            simp only [Matrix.smul_mul]
    rw [hmid, ← Matrix.mul_sub]
  · intro g
    ext i
    unfold schurReward
    rw [hL_SI, hNL_eq]
    have hdiag_g :
        Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹) *ᵥ
          blockVec (fun k => s k * g k) Sᶜ = blockVec g Sᶜ := by
      ext j
      simp only [Matrix.mulVec_diagonal, blockVec_apply]
      field_simp [hs j.1]
    have hterm :
        (((q • Matrix.diagonal (blockVec s S)) * SchurMonotonicity.blockSub P S Sᶜ) *
          (q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
            Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹)))) *ᵥ
          blockVec (fun k => s k * g k) Sᶜ =
        Matrix.diagonal (blockVec s S) *ᵥ
          ((SchurMonotonicity.blockSub P S Sᶜ *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹) *ᵥ blockVec g Sᶜ) := by
      have hmat :
          ((q • Matrix.diagonal (blockVec s S)) * SchurMonotonicity.blockSub P S Sᶜ) *
            (q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
              Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹))) =
          Matrix.diagonal (blockVec s S) *
            (SchurMonotonicity.blockSub P S Sᶜ *
              (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹) *
            Matrix.diagonal (fun j : {x : V // x ∈ Sᶜ} => (s j.1)⁻¹) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [inv_mul_cancel₀ hq, one_smul]
      rw [hmat, ← Matrix.mulVec_mulVec, hdiag_g, ← Matrix.mulVec_mulVec]
    rw [hterm]
    simp only [Pi.add_apply, blockVec_apply, Matrix.mulVec_diagonal]
    ring

/-- **Exact Chain-1 / Chain-2 Matrix Conjugacy Identity:**
Whenever `(I + q • A) *ᵥ x = 1` with `q > 0` and `∀ i, 0 < outMass D x i`,
`1 - secondMarkov D q x = (q • diagonal (outMass D x)) * (1 - weightBiasedMarkov D x)`. -/
theorem one_sub_secondMarkov_eq_conj_weightBiased [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℝ} {x : V → ℝ}
    (hs : ∀ i : V, 0 < outMass D x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1) :
    (1 : Matrix V V ℝ) - secondMarkov D q x =
      (q • Matrix.diagonal (outMass D x)) *
        ((1 : Matrix V V ℝ) - weightBiasedMarkov D x) := by
  ext i j
  have hrow : x i + q * outMass D x i = 1 := by
    have h := congrFun hload i
    rwa [loadMatrix_mulVec] at h
  simp only [Matrix.sub_apply, Matrix.one_apply, secondMarkov, Matrix.mul_diagonal,
    loadMatrix_apply, Matrix.smul_mul, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    weightBiasedMarkov, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, D.loopless i, mul_zero, add_zero, one_mul, sub_zero]
    linarith
  · simp only [hij, ↓reduceIte, zero_add, zero_sub]
    by_cases hadj : D.adj i j
    · simp only [hadj, ↓reduceIte, mul_one]
      have hsi : outMass D x i ≠ 0 := ne_of_gt (hs i)
      field_simp [hsi]
    · simp [hadj]

/-- **Chain-1 / Chain-2 Stationary Measure Conjugacy:**
`π i = m i * s i / ∑ k, m k * s k` for `m = dualProb π s` and normalized `∑ π = 1`. -/
theorem stationary_eq_dualProb_mul_outMass_div [Fintype V] [Nonempty V]
    {π s : V → ℝ} (hπ : ∀ i, 0 < π i) (hπ_sum : ∑ i : V, π i = 1) (hs : ∀ i, 0 < s i) :
    let m := dualProb π s
    (∑ k : V, m k * s k = (dualLambda π s)⁻¹) ∧
    ∀ i : V, π i = m i * s i / ∑ k : V, m k * s k := by
  dsimp only
  let m := dualProb π s
  have hΛ_pos : 0 < dualLambda π s := dualLambda_pos hπ hs
  have hterm : ∀ k : V, m k * s k = π k / dualLambda π s := fun k => by
    dsimp only [m, dualProb, dualMeasure]
    have hsk : s k ≠ 0 := ne_of_gt (hs k)
    have hΛ : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
    field_simp [hsk, hΛ]
  have hsum : ∑ k : V, m k * s k = (dualLambda π s)⁻¹ := by
    simp_rw [hterm, ← Finset.sum_div, hπ_sum, one_div]
  refine ⟨hsum, fun i => ?_⟩
  rw [hterm i, hsum, div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hΛ_pos)]

/-- **Full Chain-1 / Chain-2 Schur-Reward Conjugacy Theorem:**
Bundled specialization of `diagonal_conjugacy_schur` to `P = weightBiasedMarkov D x` and
`L = secondMarkov D q x`, including the exact `q = 3` stationary-score identity
`dotProduct π g_P = dotProduct m g_L / ∑ k, m k * s k = stationaryScore D x π`. -/
theorem secondMarkov_schurReward_conjugacy [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} (hq : 0 < q) {x π : V → ℝ}
    (hs : ∀ i : V, 0 < outMass D x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (S : Finset V)
    (hInvP : IsUnit (SignedSupport.principalSub
      ((1 : Matrix V V ℝ) - weightBiasedMarkov D x) Sᶜ).det) :
    let P := weightBiasedMarkov D x
    let L := secondMarkov D q x
    let s := outMass D x
    let m := dualProb π s
    (1 : Matrix V V ℝ) - L = (q • Matrix.diagonal s) * ((1 : Matrix V V ℝ) - P) ∧
    (∀ i : V, π i = m i * s i / ∑ k : V, m k * s k) ∧
    IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ).det ∧
    (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ =
      q⁻¹ • ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
        Matrix.diagonal (fun j : {u : V // u ∈ Sᶜ} => (s j.1)⁻¹)) ∧
    (1 : Matrix {u : V // u ∈ S} {u : V // u ∈ S} ℝ) - schurTraceChain L S =
      (q • Matrix.diagonal (blockVec s S)) *
        ((1 : Matrix {u : V // u ∈ S} {u : V // u ∈ S} ℝ) - schurTraceChain P S) ∧
    (∀ g : V → ℝ,
      schurReward L S (fun i => s i * g i) = fun i => s i.1 * schurReward P S g i) ∧
    (∀ g : V → ℝ,
      dotProduct π g = dotProduct m (fun i => s i * g i) / ∑ k : V, m k * s k) := by
  dsimp only
  let P := weightBiasedMarkov D x
  let L := secondMarkov D q x
  let s := outMass D x
  let m := dualProb π s
  have hconj : (1 : Matrix V V ℝ) - L = (q • Matrix.diagonal s) * ((1 : Matrix V V ℝ) - P) :=
    one_sub_secondMarkov_eq_conj_weightBiased hs hload
  obtain ⟨hsum_ms, hπ_eq⟩ := stationary_eq_dualProb_mul_outMass_div hπ_pos hπ_sum hs
  obtain ⟨_, hunit_iff, hrest⟩ :=
    diagonal_conjugacy_schur (ne_of_gt hq) (fun i => ne_of_gt (hs i)) hconj S
  obtain ⟨hNL, hT, hR⟩ := hrest hInvP
  refine ⟨hconj, hπ_eq, hunit_iff.mpr hInvP, hNL, hT, hR, fun g => ?_⟩
  simp only [dotProduct]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hπ_eq i]
  ring

end DiagonalConjugacy

/-! ## Section 3: Crabtree–Haynsworth Iterated Reward Tower Law & Cut-Separator Branch Additivity -/

section TowerAndSeparators

variable {V : Type*}

/-- Bordered `(V ⊕ Unit)` matrix encoding `(1 - P, -g; 0, 1)` for Schur-complement reward towers. -/
private def borderedRewardMat [DecidableEq V] (P : Matrix V V ℝ) (g : V → ℝ) :
    Matrix (Option V) (Option V) ℝ
  | some i, some j => ((1 : Matrix V V ℝ) - P) i j
  | some i, none => -g i
  | none, some _ => 0
  | none, none => 1

private def liftFinset [DecidableEq V] (S : Finset V) : Finset (Option V) :=
  insert none (S.map ⟨some, Option.some_injective V⟩)

private lemma mem_liftFinset_some [DecidableEq V] (S : Finset V) (i : V) :
    some i ∈ liftFinset S ↔ i ∈ S := by
  simp [liftFinset]

private lemma mem_liftFinset_none [DecidableEq V] (S : Finset V) :
    none ∈ liftFinset S :=
  Finset.mem_insert_self _ _

private lemma liftFinset_mono [DecidableEq V] {K S : Finset V} (hKS : K ⊆ S) :
    liftFinset K ⊆ liftFinset S := by
  intro x hx
  cases x with
  | none => exact mem_liftFinset_none S
  | some i => exact (mem_liftFinset_some S i).2 (hKS ((mem_liftFinset_some K i).1 hx))

private def liftComplEquiv [Fintype V] [DecidableEq V] (S : Finset V) :
    {x : Option V // x ∈ (liftFinset S)ᶜ} ≃ {v : V // v ∈ Sᶜ} where
  toFun x :=
    match h : x.1 with
    | none => absurd (h ▸ x.2) (by simp [mem_liftFinset_none])
    | some v => ⟨v, Finset.mem_compl.mpr fun hv =>
        (Finset.mem_compl.mp x.2) (h ▸ (mem_liftFinset_some S v).2 hv)⟩
  invFun v := ⟨some v.1, Finset.mem_compl.mpr fun hv =>
    (Finset.mem_compl.mp v.2) ((mem_liftFinset_some S v.1).1 hv)⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | none => exact absurd hx (by simp [mem_liftFinset_none])
    | some v => rfl
  right_inv v := rfl

private def liftOptionEquiv [DecidableEq V] (S : Finset V) :
    Option {v : V // v ∈ S} ≃ {x : Option V // x ∈ liftFinset S} where
  toFun
    | none => ⟨none, mem_liftFinset_none S⟩
    | some v => ⟨some v.1, (mem_liftFinset_some S v.1).2 v.2⟩
  invFun x :=
    match h : x.1 with
    | none => none
    | some v => some ⟨v, (mem_liftFinset_some S v).1 (h ▸ x.2)⟩
  left_inv
    | none => rfl
    | some _ => rfl
  right_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | none => rfl
    | some v => rfl

/-- The Schur complement of `borderedRewardMat P g` onto `liftFinset S` is the reindexed
bordered matrix of `(schurTraceChain P S, schurReward P S g)`. -/
private lemma schurComp_borderedRewardMat [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (g : V → ℝ) (S : Finset V) :
    (SchurMonotonicity.schurComp (borderedRewardMat P g) (liftFinset S)).submatrix
        (liftOptionEquiv S) (liftOptionEquiv S) =
      borderedRewardMat (schurTraceChain P S) (schurReward P S g) := by
  let eC := liftComplEquiv S
  have hD_eq : SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ =
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).submatrix eC eC := by
    ext a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a with
    | none => exact absurd ha (by simp [mem_liftFinset_none])
    | some u =>
      cases b with
      | none => exact absurd hb (by simp [mem_liftFinset_none])
      | some v => rfl
  have hD_inv : (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ)⁻¹ =
      ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹).submatrix eC eC := by
    rw [hD_eq, SchurMonotonicity.inv_submatrix_equiv]
  have hsum_compl : ∀ (f : {v : V // v ∈ Sᶜ} → ℝ),
      ∑ a : {x : Option V // x ∈ (liftFinset S)ᶜ}, f (eC a) = ∑ v : {v : V // v ∈ Sᶜ}, f v :=
    fun f => Equiv.sum_comp eC f
  ext a b
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [Matrix.submatrix_apply, SchurMonotonicity.schurComp, Matrix.sub_apply,
        Matrix.mul_apply, SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply,
        liftOptionEquiv, Equiv.coe_fn_mk]
      have h0 : ∑ x : {x : Option V // x ∈ (liftFinset S)ᶜ},
          (∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g none y.1 *
              (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ)⁻¹ y x) *
            borderedRewardMat P g x.1 none = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hinner : ∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g none y.1 *
              (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ)⁻¹ y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          rcases y with ⟨y, hy⟩
          cases y with
          | none => exact absurd hy (by simp [mem_liftFinset_none])
          | some _ => simp [borderedRewardMat]
        rw [hinner, zero_mul]
      rw [h0, sub_zero]
      rfl
    | some j =>
      simp only [Matrix.submatrix_apply, SchurMonotonicity.schurComp, Matrix.sub_apply,
        Matrix.mul_apply, SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply,
        liftOptionEquiv, Equiv.coe_fn_mk]
      have h0 : ∑ x : {x : Option V // x ∈ (liftFinset S)ᶜ},
          (∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g none y.1 *
              (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ)⁻¹ y x) *
            borderedRewardMat P g x.1 (some j.1) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hinner : ∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g none y.1 *
              (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset S)ᶜ)⁻¹ y x = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          rcases y with ⟨y, hy⟩
          cases y with
          | none => exact absurd hy (by simp [mem_liftFinset_none])
          | some _ => simp [borderedRewardMat]
        rw [hinner, zero_mul]
      rw [h0, sub_zero]
      rfl
  | some i =>
    cases b with
    | none =>
      simp only [Matrix.submatrix_apply, SchurMonotonicity.schurComp, Matrix.sub_apply,
        Matrix.mul_apply, SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply,
        liftOptionEquiv, Equiv.coe_fn_mk, hD_inv]
      have hterm : ∀ x : {x : Option V // x ∈ (liftFinset S)ᶜ},
          (∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g (some i.1) y.1 *
              (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ (eC y) (eC x)) *
            borderedRewardMat P g x.1 none =
          (∑ v : {v : V // v ∈ Sᶜ},
            P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v (eC x)) *
            g (eC x).1 := by
        intro x
        have hx_val : borderedRewardMat P g x.1 none = -g (eC x).1 := by
          rcases x with ⟨x, hx⟩
          cases x with
          | none => exact absurd hx (by simp [mem_liftFinset_none])
          | some u => rfl
        have hy_val : ∀ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g (some i.1) y.1 = -P i.1 (eC y).1 := fun y => by
          rcases y with ⟨y, hy⟩
          cases y with
          | none => exact absurd hy (by simp [mem_liftFinset_none])
          | some u =>
            have hne : i.1 ≠ u := fun h =>
              (Finset.mem_compl.mp hy) (h ▸ (mem_liftFinset_some S i.1).2 i.2)
            change ((1 : Matrix V V ℝ) - P) i.1 u = -P i.1 u
            simp [hne]
        rw [hx_val]
        simp_rw [hy_val, neg_mul, Finset.sum_neg_distrib, neg_mul_neg]
        congr 1
        exact hsum_compl fun v =>
          P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v (eC x)
      rw [Finset.sum_congr rfl fun x _ => hterm x,
        hsum_compl fun u =>
          (∑ v : {v : V // v ∈ Sᶜ},
            P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v u) * g u.1]
      change -g i.1 - _ = -schurReward P S g i
      unfold schurReward
      simp only [Pi.add_apply, blockVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        SchurMonotonicity.blockSub_apply]
      ring
    | some j =>
      simp only [Matrix.submatrix_apply, SchurMonotonicity.schurComp, Matrix.sub_apply,
        Matrix.mul_apply, SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply,
        liftOptionEquiv, Equiv.coe_fn_mk, hD_inv]
      have hterm : ∀ x : {x : Option V // x ∈ (liftFinset S)ᶜ},
          (∑ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g (some i.1) y.1 *
              (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ (eC y) (eC x)) *
            borderedRewardMat P g x.1 (some j.1) =
          (∑ v : {v : V // v ∈ Sᶜ},
            P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v (eC x)) *
            P (eC x).1 j.1 := by
        intro x
        have hx_val : borderedRewardMat P g x.1 (some j.1) = -P (eC x).1 j.1 := by
          rcases x with ⟨x, hx⟩
          cases x with
          | none => exact absurd hx (by simp [mem_liftFinset_none])
          | some u =>
            have hne : u ≠ j.1 := fun h =>
              (Finset.mem_compl.mp hx) (h.symm ▸ (mem_liftFinset_some S j.1).2 j.2)
            change ((1 : Matrix V V ℝ) - P) u j.1 = -P u j.1
            simp [hne]
        have hy_val : ∀ y : {x : Option V // x ∈ (liftFinset S)ᶜ},
            borderedRewardMat P g (some i.1) y.1 = -P i.1 (eC y).1 := fun y => by
          rcases y with ⟨y, hy⟩
          cases y with
          | none => exact absurd hy (by simp [mem_liftFinset_none])
          | some u =>
            have hne : i.1 ≠ u := fun h =>
              (Finset.mem_compl.mp hy) (h ▸ (mem_liftFinset_some S i.1).2 i.2)
            change ((1 : Matrix V V ℝ) - P) i.1 u = -P i.1 u
            simp [hne]
        rw [hx_val]
        simp_rw [hy_val, neg_mul, Finset.sum_neg_distrib, neg_mul_neg]
        congr 1
        exact hsum_compl fun v =>
          P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v (eC x)
      rw [Finset.sum_congr rfl fun x _ => hterm x,
        hsum_compl fun u =>
          (∑ v : {v : V // v ∈ Sᶜ},
            P i.1 v.1 * (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ v u) * P u.1 j.1]
      change ((1 : Matrix V V ℝ) - P) i.1 j.1 - _ =
        ((1 : Matrix {v : V // v ∈ S} {v : V // v ∈ S} ℝ) - schurTraceChain P S) i j
      unfold schurTraceChain
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
        SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply, Subtype.ext_iff]
      ring

/-- Reindexing commutes with `schurComp` along any bijection mapping subsets consistently. -/
private lemma schurComp_reindex {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    (M : Matrix W₂ W₂ ℝ) (e : W₁ ≃ W₂) (U₁ : Finset W₁) (U₂ : Finset W₂)
    (heU : ∀ x : W₁, x ∈ U₁ ↔ e x ∈ U₂) :
    let eU : {x : W₁ // x ∈ U₁} ≃ {y : W₂ // y ∈ U₂} :=
      { toFun := fun x => ⟨e x.1, (heU x.1).1 x.2⟩
        invFun := fun y => ⟨e.symm y.1, (heU (e.symm y.1)).2 (by simp [y.2])⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    SchurMonotonicity.schurComp (M.submatrix e e) U₁ =
      (SchurMonotonicity.schurComp M U₂).submatrix eU eU := by
  intro eU
  let eC : {x : W₁ // x ∈ U₁ᶜ} ≃ {y : W₂ // y ∈ U₂ᶜ} :=
    { toFun := fun x => ⟨e x.1, Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp x.2) ((heU x.1).2 h)⟩
      invFun := fun y => ⟨e.symm y.1, Finset.mem_compl.mpr fun h =>
        (Finset.mem_compl.mp y.2) (by simpa using (heU (e.symm y.1)).1 h)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  have hD : SignedSupport.principalSub (M.submatrix e e) U₁ᶜ =
      (SignedSupport.principalSub M U₂ᶜ).submatrix eC eC := by ext a b; rfl
  have hDinv : (SignedSupport.principalSub (M.submatrix e e) U₁ᶜ)⁻¹ =
      ((SignedSupport.principalSub M U₂ᶜ)⁻¹).submatrix eC eC := by
    rw [hD, SchurMonotonicity.inv_submatrix_equiv]
  ext i j
  simp only [SchurMonotonicity.schurComp, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    SignedSupport.principalSub_apply, SchurMonotonicity.blockSub_apply, hDinv]
  congr 1
  have hinner : ∀ a : {x : W₁ // x ∈ U₁ᶜ},
      (∑ b : {x : W₁ // x ∈ U₁ᶜ}, M (e i.1) (e b.1) *
        (SignedSupport.principalSub M U₂ᶜ)⁻¹ (eC b) (eC a)) * M (e a.1) (e j.1) =
      (∑ b : {y : W₂ // y ∈ U₂ᶜ}, M (e i.1) b.1 *
        (SignedSupport.principalSub M U₂ᶜ)⁻¹ b (eC a)) * M (eC a).1 (e j.1) := fun a => by
    congr 1
    exact Equiv.sum_comp eC fun b : {y : W₂ // y ∈ U₂ᶜ} =>
      M (e i.1) b.1 * (SignedSupport.principalSub M U₂ᶜ)⁻¹ b (eC a)
  rw [Finset.sum_congr rfl fun a _ => hinner a]
  exact Equiv.sum_comp eC fun a : {y : W₂ // y ∈ U₂ᶜ} =>
    (∑ b : {y : W₂ // y ∈ U₂ᶜ}, M (e i.1) b.1 *
      (SignedSupport.principalSub M U₂ᶜ)⁻¹ b a) * M a.1 (e j.1)

/-- **Crabtree–Haynsworth Iterated Reward Tower Law:**
For nested subsets `K ⊆ S` with invertible complement blocks `I - P_{Sᶜ, Sᶜ}` and `I - P_{Kᶜ, Kᶜ}`,
compressing `(P, g)` first onto `S` and then onto `K_S = nestedSub K S` yields the exact same
trace chain and compressed reward as compressing `(P, g)` directly onto `K`. -/
theorem schurReward_tower [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (g : V → ℝ) {K S : Finset V} (hKS : K ⊆ S)
    (hSc : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det)
    (hKc : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Kᶜ).det) :
    IsUnit (SignedSupport.principalSub
      ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain P S)
      (SchurMonotonicity.nestedSub K S)ᶜ).det ∧
    schurTraceChain (schurTraceChain P S) (SchurMonotonicity.nestedSub K S) =
      (schurTraceChain P K).submatrix
        (SchurMonotonicity.nestedSubEquiv hKS) (SchurMonotonicity.nestedSubEquiv hKS) ∧
    schurReward (schurTraceChain P S) (SchurMonotonicity.nestedSub K S) (schurReward P S g) =
      (schurReward P K g) ∘ (SchurMonotonicity.nestedSubEquiv hKS) := by
  have hDetLift : ∀ U : Finset V,
      IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Uᶜ).det →
      IsUnit (SignedSupport.principalSub (borderedRewardMat P g) (liftFinset U)ᶜ).det := by
    intro U hU
    have hEq : SignedSupport.principalSub (borderedRewardMat P g) (liftFinset U)ᶜ =
        (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Uᶜ).submatrix
          (liftComplEquiv U) (liftComplEquiv U) := by
      ext a b
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      cases a with
      | none => exact absurd ha (by simp [mem_liftFinset_none])
      | some u =>
        cases b with
        | none => exact absurd hb (by simp [mem_liftFinset_none])
        | some v => rfl
    rw [hEq, Matrix.det_submatrix_equiv_self]
    exact hU
  obtain ⟨hMidU, hQuotP⟩ :=
    SchurMonotonicity.crabtree_haynsworth_quotient ((1 : Matrix V V ℝ) - P) hKS hSc hKc
  have hMidU' : IsUnit (SignedSupport.principalSub
      ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain P S)
      (SchurMonotonicity.nestedSub K S)ᶜ).det := by
    rwa [one_sub_schurTraceChain_eq_schurComp P S]
  have hTrace : schurTraceChain (schurTraceChain P S) (SchurMonotonicity.nestedSub K S) =
      (schurTraceChain P K).submatrix
        (SchurMonotonicity.nestedSubEquiv hKS) (SchurMonotonicity.nestedSubEquiv hKS) := by
    rw [← one_sub_schurTraceChain_eq_schurComp P S,
      ← one_sub_schurTraceChain_eq_schurComp (schurTraceChain P S) _,
      ← one_sub_schurTraceChain_eq_schurComp P K] at hQuotP
    ext i j
    have hij := congrFun (congrFun hQuotP i) j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (SchurMonotonicity.nestedSubEquiv hKS).injective.eq_iff] at hij ⊢
    linarith
  refine ⟨hMidU', hTrace, ?_⟩
  obtain ⟨_, hQuotB⟩ := SchurMonotonicity.crabtree_haynsworth_quotient
    (borderedRewardMat P g) (liftFinset_mono hKS) (hDetLift S hSc) (hDetLift K hKc)
  let KS := SchurMonotonicity.nestedSub K S
  let eqS := liftOptionEquiv S
  have heU : ∀ x : Option {v : V // v ∈ S},
      x ∈ liftFinset KS ↔ eqS x ∈ SchurMonotonicity.nestedSub (liftFinset K) (liftFinset S) := by
    intro x
    cases x with
    | none =>
      simp [eqS, liftOptionEquiv, mem_liftFinset_none, SchurMonotonicity.nestedSub]
    | some v =>
      simp [eqS, liftOptionEquiv, mem_liftFinset_some, SchurMonotonicity.nestedSub, KS]
  have hStep1 := schurComp_borderedRewardMat (schurTraceChain P S) (schurReward P S g) KS
  rw [← schurComp_borderedRewardMat P g S] at hStep1
  have hRe := schurComp_reindex
    (SchurMonotonicity.schurComp (borderedRewardMat P g) (liftFinset S)) eqS
    (liftFinset KS) (SchurMonotonicity.nestedSub (liftFinset K) (liftFinset S)) heU
  rw [hRe, hQuotB] at hStep1
  have hDirect := schurComp_borderedRewardMat P g K
  ext i
  have hi := congrFun (congrFun hStep1 (some i)) none
  have hd := congrFun (congrFun hDirect (some (SchurMonotonicity.nestedSubEquiv hKS i))) none
  simp only [borderedRewardMat, Matrix.submatrix_apply] at hi hd
  change SchurMonotonicity.schurComp (borderedRewardMat P g) (liftFinset K)
      (liftOptionEquiv K (some (SchurMonotonicity.nestedSubEquiv hKS i)))
      (liftOptionEquiv K none) =
    -schurReward (schurTraceChain P S) KS (schurReward P S g) i at hi
  change schurReward (schurTraceChain P S) KS (schurReward P S g) i =
    schurReward P K g (SchurMonotonicity.nestedSubEquiv hKS i)
  linarith

/-- **Cut-Separator Branch Additivity for `schurReward` (General Invertible-Branch Form):**
If `Sᶜ = A ⊔ B` with zero cross-transitions `P_{AB} = 0, P_{BA} = 0` and both branch blocks
`I - P_{AA}`, `I - P_{BB}` are invertible, then `I - P_{Sᶜ, Sᶜ}` is invertible and
`schurReward P S g = g_S + (P_{S,A} (I - P_{A,A})⁻¹) *ᵥ g_A + (P_{S,B} (I - P_{B,B})⁻¹) *ᵥ g_B`. -/
theorem schurReward_separator_decomp [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (g : V → ℝ) {S A B : Finset V}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Sᶜ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, P a b = 0 ∧ P b a = 0)
    (hInvA : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A).det)
    (hInvB : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B).det) :
    IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det ∧
    schurReward P S g =
      blockVec g S +
        (SchurMonotonicity.blockSub P S A *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A)⁻¹) *ᵥ blockVec g A +
        (SchurMonotonicity.blockSub P S B *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B)⁻¹) *ᵥ blockVec g B := by
  have hAsub : A ⊆ Sᶜ := hcov ▸ Finset.subset_union_left
  have hBsub : B ⊆ Sᶜ := hcov ▸ Finset.subset_union_right
  have hSc_mem : ∀ x : {x : V // x ∈ Sᶜ}, x.1 ∈ A ∨ x.1 ∈ B := fun x =>
    Finset.mem_union.mp (hcov.symm ▸ x.2)
  let invA := (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A)⁻¹
  let invB := (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B)⁻¹
  let R : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ := fun i j =>
    if hiA : i.1 ∈ A then
      if hjA : j.1 ∈ A then invA ⟨i.1, hiA⟩ ⟨j.1, hjA⟩ else 0
    else if hiB : i.1 ∈ B then
      if hjB : j.1 ∈ B then invB ⟨i.1, hiB⟩ ⟨j.1, hjB⟩ else 0
    else 0
  let eAB : {x : V // x ∈ A} ⊕ {x : V // x ∈ B} ≃ {x : V // x ∈ Sᶜ} :=
    { toFun := fun
        | Sum.inl a => ⟨a.1, hAsub a.2⟩
        | Sum.inr b => ⟨b.1, hBsub b.2⟩
      invFun := fun x =>
        if hA : x.1 ∈ A then Sum.inl ⟨x.1, hA⟩
        else Sum.inr ⟨x.1, (hSc_mem x).resolve_left hA⟩
      left_inv := fun
        | Sum.inl a => by simp [a.2]
        | Sum.inr b => by
          have hnotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
          simp [hnotA]
      right_inv := fun x => by by_cases hA : x.1 ∈ A <;> simp [hA] }
  have hsum_Sc : ∀ f : {x : V // x ∈ Sᶜ} → ℝ,
      ∑ x : {x : V // x ∈ Sᶜ}, f x =
        (∑ a : {x : V // x ∈ A}, f ⟨a.1, hAsub a.2⟩) +
        (∑ b : {x : V // x ∈ B}, f ⟨b.1, hBsub b.2⟩) := fun f => by
    rw [← Equiv.sum_comp eAB f, Fintype.sum_sum_type]
    rfl
  have hMR : SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ * R = 1 := by
    ext i j
    simp only [Matrix.mul_apply, SignedSupport.principalSub_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [hsum_Sc]
    rcases hSc_mem i with hiA | hiB
    · have hiNotB : i.1 ∉ B := Finset.disjoint_left.mp hdisj hiA
      have hBzero : ∑ b : {x : V // x ∈ B}, ((1 : Matrix V V ℝ) - P) i.1 b.1 *
          R ⟨b.1, hBsub b.2⟩ j = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hib : i.1 ≠ b.1 := fun h => hiNotB (h ▸ b.2)
        simp [Matrix.sub_apply, hib, (hno i.1 hiA b.1 b.2).1]
      rw [hBzero, add_zero]
      rcases hSc_mem j with hjA | hjB
      · have hAeq : ∑ a : {x : V // x ∈ A}, ((1 : Matrix V V ℝ) - P) i.1 a.1 *
            R ⟨a.1, hAsub a.2⟩ j =
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A * invA) ⟨i.1, hiA⟩ ⟨j.1, hjA⟩ := by
          simp only [Matrix.mul_apply, SignedSupport.principalSub_apply]
          refine Finset.sum_congr rfl fun a _ => by simp [R, a.2, hjA]
        rw [hAeq, Matrix.mul_nonsing_inv _ hInvA]
        simp only [Matrix.one_apply, Subtype.mk.injEq]
      · have hjNotA : j.1 ∉ A := Finset.disjoint_right.mp hdisj hjB
        have hij : i.1 ≠ j.1 := fun h => hjNotA (h ▸ hiA)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => by simp [R, a.2, hjNotA]
    · have hiNotA : i.1 ∉ A := Finset.disjoint_right.mp hdisj hiB
      have hAzero : ∑ a : {x : V // x ∈ A}, ((1 : Matrix V V ℝ) - P) i.1 a.1 *
          R ⟨a.1, hAsub a.2⟩ j = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hia : i.1 ≠ a.1 := fun h => hiNotA (h ▸ a.2)
        simp [Matrix.sub_apply, hia, (hno a.1 a.2 i.1 hiB).2]
      rw [hAzero, zero_add]
      rcases hSc_mem j with hjA | hjB
      · have hjNotB : j.1 ∉ B := Finset.disjoint_left.mp hdisj hjA
        have hij : i.1 ≠ j.1 := fun h => hiNotA (h ▸ hjA)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
        simp [R, hbNotA, b.2, hjNotB]
      · have hBeq : ∑ b : {x : V // x ∈ B}, ((1 : Matrix V V ℝ) - P) i.1 b.1 *
            R ⟨b.1, hBsub b.2⟩ j =
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B * invB) ⟨i.1, hiB⟩ ⟨j.1, hjB⟩ := by
          simp only [Matrix.mul_apply, SignedSupport.principalSub_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
          simp [R, hbNotA, b.2, hjB]
        rw [hBeq, Matrix.mul_nonsing_inv _ hInvB]
        simp only [Matrix.one_apply, Subtype.mk.injEq]
  have hInvSc : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det := by
    have hdet1 : (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).det * R.det = 1 := by
      rw [← Matrix.det_mul, hMR, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hinv_eq : (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ = R := by
    calc (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹
        = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ * R) := by rw [hMR]
      _ = ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
            SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ) * R := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R := by rw [Matrix.nonsing_inv_mul _ hInvSc]
      _ = R := Matrix.one_mul R
  refine ⟨hInvSc, ?_⟩
  ext i
  unfold schurReward
  rw [hinv_eq]
  simp only [Pi.add_apply, blockVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    SchurMonotonicity.blockSub_apply]
  rw [add_assoc]
  congr 1
  rw [hsum_Sc]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [hsum_Sc]
    have hB0 : ∑ b : {x : V // x ∈ B}, P i.1 b.1 * R ⟨b.1, hBsub b.2⟩ ⟨a.1, hAsub a.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
      have haNotB : a.1 ∉ B := Finset.disjoint_left.mp hdisj a.2
      simp [R, hbNotA, b.2, haNotB]
    rw [hB0, add_zero]
    refine Finset.sum_congr rfl fun a' _ => by simp [R, a'.2, a.2, invA]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [hsum_Sc]
    have hA0 : ∑ a : {x : V // x ∈ A}, P i.1 a.1 * R ⟨a.1, hAsub a.2⟩ ⟨b.1, hBsub b.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
      simp [R, a.2, hbNotA]
    rw [hA0, zero_add]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have hb'NotA : b'.1 ∉ A := Finset.disjoint_right.mp hdisj b'.2
    simp [R, hb'NotA, b'.2, b.2, invB]

/-- **Irreducible Row-Stochastic Cut-Separator Branch Additivity for `schurReward`:**
Automatically deduces branch inverse-positivity from irreducibility and row-stochasticity via
`StationaryQuadratic.schurTraceChain_separator_decomp`. -/
theorem schurReward_separator_decomp_of_irreducible [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hIrr : IsIrreducible P)
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (g : V → ℝ) {S A B : Finset V} (hSne : S.Nonempty)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Sᶜ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, P a b = 0 ∧ P b a = 0) :
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A) ∧
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B) ∧
    schurReward P S g =
      blockVec g S +
        (SchurMonotonicity.blockSub P S A *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) A)⁻¹) *ᵥ blockVec g A +
        (SchurMonotonicity.blockSub P S B *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) B)⁻¹) *ᵥ blockVec g B := by
  obtain ⟨hInvA, hInvB, _⟩ := schurTraceChain_separator_decomp hIrr hP1 hSne hdisj hcov hno
  exact ⟨hInvA, hInvB, (schurReward_separator_decomp g hdisj hcov hno hInvA.1 hInvB.1).2⟩

end TowerAndSeparators

/-! ## Section 4: Constructive Pinned M-Matrix Kac–Poisson Potential & Minimax Equivalence -/

section KacPoissonPotential

variable {V : Type*}

/-- **Pinned Complement M-Matrix Invertibility for Schur Trace Chains:**
For any irreducible row-stochastic matrix `P`, nonempty retained set `S`, and anchor
`s₀ : {i : V // i ∈ S}`, the pinned complement block `I - (schurTraceChain P S)_{S', S'}`
(`S' = {s₀}ᶜ`) is inverse-positive (`IsInvNonneg`). -/
theorem isInvNonneg_one_sub_schurTraceChain_compl_singleton [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hIrr : IsIrreducible P)
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {S : Finset V} (hSne : S.Nonempty) (s₀ : {i : V // i ∈ S}) :
    SchurMonotonicity.IsInvNonneg
      (SignedSupport.principalSub
        ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - schurTraceChain P S)
        ({s₀} : Finset {i : V // i ∈ S})ᶜ) := by
  let K : Finset V := {s₀.1}
  have hKS : K ⊆ S := Finset.singleton_subset_iff.mpr s₀.2
  have hKne : K.Nonempty := Finset.singleton_nonempty s₀.1
  have hInvK := isInvNonneg_one_sub_principalSub_compl hIrr hP1 hKne
  have hInvS := isInvNonneg_one_sub_principalSub_compl hIrr hP1 hSne
  let D : Matrix {y : V // y ∈ Kᶜ} {y : V // y ∈ Kᶜ} ℝ :=
    SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Kᶜ
  let G_in_Kc : Finset {y : V // y ∈ Kᶜ} := Finset.univ.filter fun y => y.1 ∈ S
  let KS : Finset {y : V // y ∈ S} := SchurMonotonicity.nestedSub K S
  have hKS_eq : KS = ({s₀} : Finset {y : V // y ∈ S}) := by
    ext x
    simp only [KS, SchurMonotonicity.nestedSub, K, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let eG : {x : {y : V // y ∈ S} // x ∈ KSᶜ} ≃ {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc} :=
    { toFun := fun x =>
        ⟨⟨x.1.1, Finset.mem_compl.mpr fun hxK =>
            (Finset.mem_compl.mp x.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩,
          Finset.mem_compl.mpr fun hyKS =>
            (Finset.mem_compl.mp y.1.2) (Finset.mem_filter.mp hyKS).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let eF : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ} ≃ {z : V // z ∈ Sᶜ} :=
    { toFun := fun y =>
        ⟨y.1.1, Finset.mem_compl.mpr fun hyS =>
            (Finset.mem_compl.mp y.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩)⟩
      invFun := fun z =>
        ⟨⟨z.1, Finset.mem_compl.mpr fun hzK => (Finset.mem_compl.mp z.2) (hKS hzK)⟩,
          Finset.mem_compl.mpr fun hzG =>
            (Finset.mem_compl.mp z.2) (Finset.mem_filter.mp hzG).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hDF_eq : SignedSupport.principalSub D G_in_Kcᶜ =
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ).submatrix eF eF := by
    ext a b; rfl
  have hDF_u : IsUnit (SignedSupport.principalSub D G_in_Kcᶜ).det := by
    rw [hDF_eq, Matrix.det_submatrix_equiv_self]
    exact hInvS.1
  have hDF_inv : (SignedSupport.principalSub D G_in_Kcᶜ)⁻¹ =
      ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹).submatrix eF eF := by
    rw [hDF_eq, SchurMonotonicity.inv_submatrix_equiv]
  have hCG_inv : SchurMonotonicity.IsInvNonneg (SchurMonotonicity.schurComp D G_in_Kc) :=
    SchurMonotonicity.schurComp_inv_nonneg hInvK G_in_Kc hDF_u
  have hCG_eq : SignedSupport.principalSub
      (SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - P) S) KSᶜ =
      (SchurMonotonicity.schurComp D G_in_Kc).submatrix eG eG := by
    ext i j
    change ((1 : Matrix V V ℝ) - P) i.1.1 j.1.1 -
        (SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) S Sᶜ *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ *
          SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - P) Sᶜ S) i.1 j.1 =
      ((1 : Matrix V V ℝ) - P) i.1.1 j.1.1 -
        (SchurMonotonicity.blockSub D G_in_Kc G_in_Kcᶜ *
          (SignedSupport.principalSub D G_in_Kcᶜ)⁻¹ *
          SchurMonotonicity.blockSub D G_in_Kcᶜ G_in_Kc) (eG i) (eG j)
    congr 1
    simp only [Matrix.mul_apply, SchurMonotonicity.blockSub_apply, hDF_inv, Matrix.submatrix_apply]
    have hinner : ∀ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
        (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          D (eG i).1 b.1 *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ (eF b) (eF a)) *
          D a.1 (eG j).1 =
        (∑ b : {z : V // z ∈ Sᶜ},
          ((1 : Matrix V V ℝ) - P) i.1.1 b.1 *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ b (eF a)) *
          ((1 : Matrix V V ℝ) - P) (eF a).1 j.1.1 := fun a => by
      congr 1
      exact Equiv.sum_comp eF fun b : {z : V // z ∈ Sᶜ} =>
        ((1 : Matrix V V ℝ) - P) i.1.1 b.1 *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ b (eF a)
    symm
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    exact Equiv.sum_comp eF fun a : {z : V // z ∈ Sᶜ} =>
      (∑ b : {z : V // z ∈ Sᶜ},
        ((1 : Matrix V V ℝ) - P) i.1.1 b.1 *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - P) Sᶜ)⁻¹ b a) *
        ((1 : Matrix V V ℝ) - P) a.1 j.1.1
  rw [one_sub_schurTraceChain_eq_schurComp P S, ← hKS_eq, hCG_eq,
    SchurMonotonicity.isInvNonneg_reindex]
  exact hCG_inv

/-- **General Constructive Pinned M-Matrix Poisson Leveling & Kac Return-Time Identity:**
For any nonnegative matrix `T` on a finite type `W`, strictly positive left stationary vector
`μ > 0` (`Tᵀ *ᵥ μ = μ`), anchor `w₀ : W`, and inverse-positive pinned complement block
`I - T_{{w₀}ᶜ, {w₀}ᶜ}` (`N' := (I - T_{{w₀}ᶜ, {w₀}ᶜ})⁻¹ ≥ 0`):
- `τ := ∑ j ∈ {w₀}ᶜ, T w₀ j * (N' *ᵥ 1) j ≥ 0` satisfies the exact Kac identity
  `1 + τ = (∑ w, μ w) / μ w₀`;
- For every reward `f : W → ℝ`, setting `c := (f w₀ + ∑ j ∈ {w₀}ᶜ, T w₀ j * (N' *ᵥ f|_{{w₀}ᶜ}) j) / (1 + τ)`
  and pinning `h w₀ = 0`, `h|_{{w₀}ᶜ} = N' *ᵥ (c • 1 - f|_{{w₀}ᶜ})` solves the exact Poisson
  equation `f + (1 - T) *ᵥ h = fun _ => c` with `c = (μ ⬝ᵥ f) / (∑ w, μ w)`. -/
theorem pinned_mMatrix_poisson_leveling {W : Type*} [Fintype W] [DecidableEq W]
    {T : Matrix W W ℝ} (hT_nn : IsNonneg T)
    {μ : W → ℝ} (hμ_pos : ∀ w : W, 0 < μ w) (hTμ : Tᵀ *ᵥ μ = μ)
    (w₀ : W)
    (hInv : SchurMonotonicity.IsInvNonneg
      (SignedSupport.principalSub ((1 : Matrix W W ℝ) - T) ({w₀} : Finset W)ᶜ)) :
    let W' : Finset W := ({w₀} : Finset W)ᶜ
    let N' := (SignedSupport.principalSub ((1 : Matrix W W ℝ) - T) W')⁻¹
    let τ : ℝ := ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ fun _ => (1 : ℝ)) j
    0 ≤ τ ∧
    1 + τ = (∑ w : W, μ w) / μ w₀ ∧
    ∀ f : W → ℝ,
      let c : ℝ := (f w₀ + ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ blockVec f W') j) / (1 + τ)
      let h : W → ℝ := fun w => if hw : w ∈ W' then (N' *ᵥ fun j => c - f j.1) ⟨w, hw⟩ else 0
      h w₀ = 0 ∧
      c = dotProduct μ f / ∑ w : W, μ w ∧
      f + ((1 : Matrix W W ℝ) - T) *ᵥ h = fun _ => c := by
  dsimp only
  let W' : Finset W := ({w₀} : Finset W)ᶜ
  let N' := (SignedSupport.principalSub ((1 : Matrix W W ℝ) - T) W')⁻¹
  let τ : ℝ := ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ fun _ => (1 : ℝ)) j
  have hτ_nn : 0 ≤ τ :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hT_nn w₀ j.1) (Finset.sum_nonneg fun k _ => by simpa using hInv.2 j k)
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hμ_sum_pos : 0 < ∑ w : W, μ w :=
    Finset.sum_pos (fun w _ => hμ_pos w) ⟨w₀, Finset.mem_univ w₀⟩
  have hpois : ∀ f : W → ℝ,
      let c : ℝ := (f w₀ + ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ blockVec f W') j) / (1 + τ)
      let h : W → ℝ := fun w => if hw : w ∈ W' then (N' *ᵥ fun j => c - f j.1) ⟨w, hw⟩ else 0
      h w₀ = 0 ∧
      c = dotProduct μ f / ∑ w : W, μ w ∧
      f + ((1 : Matrix W W ℝ) - T) *ᵥ h = fun _ => c := by
    intro f
    dsimp only
    let c : ℝ := (f w₀ + ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ blockVec f W') j) / (1 + τ)
    let h : W → ℝ := fun w => if hw : w ∈ W' then (N' *ᵥ fun j => c - f j.1) ⟨w, hw⟩ else 0
    have hw₀_not : w₀ ∉ W' := by simp [W']
    have hh0 : h w₀ = 0 := by simp [h, hw₀_not]
    have hsplit_h : ∀ u : W, (((1 : Matrix W W ℝ) - T) *ᵥ h) u =
        ∑ y : {w : W // w ∈ W'}, ((1 : Matrix W W ℝ) - T) u y.1 *
          (N' *ᵥ fun j => c - f j.1) y := by
      intro u
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_sum_compl ({w₀} : Finset W), Finset.sum_singleton, hh0, mul_zero,
        zero_add]
      change ∑ y ∈ W', ((1 : Matrix W W ℝ) - T) u y * h y = _
      rw [← Finset.sum_attach W' (fun y => ((1 : Matrix W W ℝ) - T) u y * h y)]
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [h, y.2, Matrix.mulVec, dotProduct]
    have heq : f + ((1 : Matrix W W ℝ) - T) *ᵥ h = fun _ => c := by
      ext u
      simp only [Pi.add_apply]
      rw [hsplit_h u]
      by_cases hu : u ∈ W'
      · have hprod : ∑ y : {w : W // w ∈ W'}, ((1 : Matrix W W ℝ) - T) u y.1 *
            (N' *ᵥ fun j => c - f j.1) y =
            ((SignedSupport.principalSub ((1 : Matrix W W ℝ) - T) W' * N') *ᵥ
              fun j => c - f j.1) ⟨u, hu⟩ := by
          rw [← Matrix.mulVec_mulVec]
          rfl
        rw [hprod, Matrix.mul_nonsing_inv _ hInv.1, Matrix.one_mulVec]
        ring
      · have hu_eq : u = w₀ := by
          by_contra hne
          exact hu (Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hne))
        rw [hu_eq]
        have hlin : (N' *ᵥ fun j : {w : W // w ∈ W'} => c - f j.1) =
            c • (N' *ᵥ fun _ => (1 : ℝ)) - N' *ᵥ blockVec f W' := by
          have hvec : (fun j : {w : W // w ∈ W'} => c - f j.1) =
              c • (fun _ => (1 : ℝ)) - blockVec f W' := by ext j; simp
          rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul]
        have hsum_w0 : ∑ y : {w : W // w ∈ W'}, ((1 : Matrix W W ℝ) - T) w₀ y.1 *
            (N' *ᵥ fun j => c - f j.1) y =
            (∑ y : {w : W // w ∈ W'}, T w₀ y.1 * (N' *ᵥ blockVec f W') y) - c * τ := by
          have hterm : ∀ y : {w : W // w ∈ W'},
              ((1 : Matrix W W ℝ) - T) w₀ y.1 * (N' *ᵥ fun j => c - f j.1) y =
                T w₀ y.1 * (N' *ᵥ blockVec f W') y -
                  c * (T w₀ y.1 * (N' *ᵥ fun _ => (1 : ℝ)) y) := fun y => by
            have hne : w₀ ≠ y.1 := fun h => hw₀_not (h ▸ y.2)
            rw [hlin]
            simp only [Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, zero_sub,
              Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        rw [hsum_w0]
        have hc_mul : c * (1 + τ) =
            f w₀ + ∑ y : {w : W // w ∈ W'}, T w₀ y.1 * (N' *ᵥ blockVec f W') y :=
          div_mul_cancel₀ _ (ne_of_gt h1τ_pos)
        linarith
    have hc_eq : c = dotProduct μ f / ∑ w : W, μ w := by
      have hcob : dotProduct μ (((1 : Matrix W W ℝ) - T) *ᵥ h) = 0 := by
        calc dotProduct μ (((1 : Matrix W W ℝ) - T) *ᵥ h)
            = dotProduct (μ ᵥ* ((1 : Matrix W W ℝ) - T)) h := Matrix.dotProduct_mulVec _ _ _
          _ = dotProduct (((1 : Matrix W W ℝ) - T)ᵀ *ᵥ μ) h := by rw [Matrix.mulVec_transpose]
          _ = dotProduct 0 h := by
                congr 1; ext w
                simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
                  Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, congrFun hTμ w, sub_self]
          _ = 0 := by simp
      have hdot : dotProduct μ (f + ((1 : Matrix W W ℝ) - T) *ᵥ h) = dotProduct μ (fun _ => c) :=
        congrArg (dotProduct μ) heq
      rw [dotProduct_add, hcob, add_zero] at hdot
      have hrhs : dotProduct μ (fun _ => c) = (∑ w : W, μ w) * c := by
        simp only [dotProduct, ← Finset.sum_mul]
      rw [hrhs] at hdot
      exact eq_div_of_mul_eq (ne_of_gt hμ_sum_pos) (by linarith)
    exact ⟨hh0, hc_eq, heq⟩
  refine ⟨hτ_nn, ?_, hpois⟩
  -- Deduce `1 + τ = (∑ μ) / μ w₀` by evaluating the exact Poisson formula at `f = Pi.single w₀ 1`!
  have hsingle := (hpois (Pi.single w₀ (1 : ℝ))).2.1
  have hzero_W' : blockVec (Pi.single w₀ (1 : ℝ)) W' = 0 := by
    ext j
    have hne : j.1 ≠ w₀ := Finset.mem_singleton.not.mp (Finset.mem_compl.mp j.2)
    simp [blockVec_apply, Pi.single_eq_of_ne hne]
  have hsum_zero :
      ∑ j : {w : W // w ∈ W'}, T w₀ j.1 * (N' *ᵥ blockVec (Pi.single w₀ (1 : ℝ)) W') j = 0 := by
    rw [hzero_W', Matrix.mulVec_zero]
    simp
  have hdot_single : dotProduct μ (Pi.single w₀ (1 : ℝ)) = μ w₀ := by
    simp [dotProduct, Pi.single_apply]
  rw [Pi.single_eq_same, hsum_zero, add_zero, hdot_single] at hsingle
  have hμ0_ne : μ w₀ ≠ 0 := ne_of_gt (hμ_pos w₀)
  have hμs_ne : (∑ w : W, μ w) ≠ 0 := ne_of_gt hμ_sum_pos
  have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
  field_simp [hμ0_ne, hμs_ne, h1τ_ne] at hsingle ⊢
  linarith

/-- **Constructive Pinned M-Matrix Kac–Poisson Potential (`exists_kac_poisson_potential`):**
For any irreducible row-stochastic matrix `P`, positive stationary distribution `π`
(`Pᵀ *ᵥ π = π`, `∀ i, 0 < π i`), arbitrary column reward `g : V → ℝ`, nonempty retained set `S`,
and anchor `s₀ : {i : V // i ∈ S}`:
- Putting `T_S = schurTraceChain P S`, `S' = {s₀}ᶜ`, and `N_{S'} = (I - (T_S)_{S', S'})⁻¹ ≥ 0`,
  the pinned Kac return time `τ_{s₀} = ∑_{j ∈ S'} (T_S)_{s₀, j} (N_{S'} *ᵥ 1)_j ≥ 0` satisfies
  `1 + τ_{s₀} = (∑ i ∈ S, π i) / π s₀`;
- Pinning `h_S s₀ = 0` and `h_{S'} = N_{S'} *ᵥ (c • 1 - (schurReward P S g)_{S'})` with
  `c = (π ⬝ᵥ g) / (∑ i ∈ S, π i)` solves the exact Poisson equation
  `schurReward P S g + (1 - T_S) *ᵥ h_S = fun _ => (π ⬝ᵥ g) / (∑ i ∈ S, π i)`. -/
theorem exists_kac_poisson_potential [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hIrr : IsIrreducible P)
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {π : V → ℝ} (hπ_pos : ∀ i : V, 0 < π i) (hStat : Pᵀ *ᵥ π = π)
    (g : V → ℝ) {S : Finset V} (hSne : S.Nonempty) (s₀ : {i : V // i ∈ S}) :
    let T_S := schurTraceChain P S
    let S' : Finset {i : V // i ∈ S} := ({s₀} : Finset {i : V // i ∈ S})ᶜ
    let N' := (SignedSupport.principalSub ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) S')⁻¹
    let τ : ℝ := ∑ j : {x : {i : V // i ∈ S} // x ∈ S'}, T_S s₀ j.1 * (N' *ᵥ fun _ => (1 : ℝ)) j
    let c : ℝ := dotProduct π g / ∑ i ∈ S, π i
    SchurMonotonicity.IsInvNonneg
      (SignedSupport.principalSub ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) S') ∧
    0 ≤ τ ∧
    1 + τ = (∑ i ∈ S, π i) / π s₀.1 ∧
    ∃ hS : {i : V // i ∈ S} → ℝ,
      hS s₀ = 0 ∧
      (∀ x : {i : V // i ∈ S}, ∀ hx : x ∈ S',
        hS x = (N' *ᵥ fun j => c - schurReward P S g j.1) ⟨x, hx⟩) ∧
      schurReward P S g +
        ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) *ᵥ hS = fun _ => c := by
  dsimp only
  let T_S := schurTraceChain P S
  let S' : Finset {i : V // i ∈ S} := ({s₀} : Finset {i : V // i ∈ S})ᶜ
  let N' := (SignedSupport.principalSub ((1 : Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ) - T_S) S')⁻¹
  obtain ⟨hInvS, hT_nn, _, _, _, _, _⟩ :=
    schurTraceChain_stochastic_and_stationary hIrr hP1 hπ_pos hStat hSne
  have hT_stat : T_Sᵀ *ᵥ blockVec π S = blockVec π S :=
    schurTraceChain_transpose_mulVec_blockVec hStat hInvS.1
  have hInvPin := isInvNonneg_one_sub_schurTraceChain_compl_singleton hIrr hP1 hSne s₀
  obtain ⟨hτ_nn, hkac, hpois⟩ :=
    pinned_mMatrix_poisson_leveling hT_nn (fun i => hπ_pos i.1) hT_stat s₀ hInvPin
  have hsum_S : ∑ i : {x : V // x ∈ S}, π i.1 = ∑ i ∈ S, π i := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S π]
  obtain ⟨hh0, hc_eq, hpeq⟩ := hpois (schurReward P S g)
  have hcons : dotProduct π g = dotProduct (fun i : {x : V // x ∈ S} => π i.1) (schurReward P S g) :=
    schurReward_stationary_conservation g hStat hInvS.1
  rw [hsum_S] at hkac hc_eq
  rw [← hcons] at hc_eq
  let c₀ : ℝ := dotProduct π g / ∑ i ∈ S, π i
  let hS : {i : V // i ∈ S} → ℝ := fun w =>
    if hw : w ∈ S' then (N' *ᵥ fun j => c₀ - schurReward P S g j.1) ⟨w, hw⟩ else 0
  have hhS_eq :
      (fun w => if hw : w ∈ S' then
        (N' *ᵥ fun j =>
          ((schurReward P S g s₀ +
              ∑ j, T_S s₀ j.1 * (N' *ᵥ blockVec (schurReward P S g) S') j) /
            (1 + ∑ j, T_S s₀ j.1 * (N' *ᵥ fun _ => (1 : ℝ)) j)) -
            schurReward P S g j.1) ⟨w, hw⟩ else 0) = hS := by
    ext w
    dsimp only [hS, c₀]
    rw [hc_eq]
  rw [hhS_eq] at hh0 hpeq
  rw [hc_eq] at hpeq
  refine ⟨hInvPin, hτ_nn, hkac, hS, hh0, fun x hx => ?_, hpeq⟩
  simp only [hS, S', N', c₀, hx, ↓reduceDIte]
  rfl

/-- **Exact Coboundary Nonnegativity Equivalence:**
`0 ≤ π ⬝ᵥ g ↔ ∃ hS, ∀ i ∈ S, 0 ≤ (schurReward P S g + (1 - schurTraceChain P S) *ᵥ hS) i`. -/
theorem dotProduct_nonneg_iff_exists_coboundary_nonneg [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hIrr : IsIrreducible P)
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {π : V → ℝ} (hπ_pos : ∀ i : V, 0 < π i) (hStat : Pᵀ *ᵥ π = π)
    (g : V → ℝ) {S : Finset V} (hSne : S.Nonempty) :
    0 ≤ dotProduct π g ↔
      ∃ hS : {i : V // i ∈ S} → ℝ, ∀ i : {x : V // x ∈ S},
        0 ≤ (schurReward P S g +
          ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain P S) *ᵥ hS) i := by
  have hInvS := isInvNonneg_one_sub_principalSub_compl hIrr hP1 hSne
  have hπS_pos : 0 < ∑ i ∈ S, π i := Finset.sum_pos (fun i _ => hπ_pos i) hSne
  constructor
  · intro hnn
    rcases hSne with ⟨s₀_val, hs₀⟩
    obtain ⟨_, _, _, hS, _, _, heq⟩ :=
      exists_kac_poisson_potential hIrr hP1 hπ_pos hStat g ⟨s₀_val, hs₀⟩ ⟨s₀_val, hs₀⟩
    refine ⟨hS, fun i => ?_⟩
    rw [congrFun heq i]
    exact div_nonneg hnn (le_of_lt hπS_pos)
  · rintro ⟨hS, hpt⟩
    rw [schurReward_add_coboundary_conservation g hStat hInvS.1 hS]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hπ_pos i.1)) (hpt i)

/-- **Exact Coboundary Strict Positivity Equivalence:**
`0 < π ⬝ᵥ g ↔ ∃ hS, ∀ i ∈ S, 0 < (schurReward P S g + (1 - schurTraceChain P S) *ᵥ hS) i`. -/
theorem dotProduct_pos_iff_exists_coboundary_pos [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hIrr : IsIrreducible P)
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {π : V → ℝ} (hπ_pos : ∀ i : V, 0 < π i) (hStat : Pᵀ *ᵥ π = π)
    (g : V → ℝ) {S : Finset V} (hSne : S.Nonempty) :
    0 < dotProduct π g ↔
      ∃ hS : {i : V // i ∈ S} → ℝ, ∀ i : {x : V // x ∈ S},
        0 < (schurReward P S g +
          ((1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain P S) *ᵥ hS) i := by
  have hInvS := isInvNonneg_one_sub_principalSub_compl hIrr hP1 hSne
  have hπS_pos : 0 < ∑ i ∈ S, π i := Finset.sum_pos (fun i _ => hπ_pos i) hSne
  constructor
  · intro hpos
    rcases hSne with ⟨s₀_val, hs₀⟩
    obtain ⟨_, _, _, hS, _, _, heq⟩ :=
      exists_kac_poisson_potential hIrr hP1 hπ_pos hStat g ⟨s₀_val, hs₀⟩ ⟨s₀_val, hs₀⟩
    refine ⟨hS, fun i => ?_⟩
    rw [congrFun heq i]
    exact div_pos hpos hπS_pos
  · rintro ⟨hS, hpt⟩
    rw [schurReward_add_coboundary_conservation g hStat hInvS.1 hS]
    rcases hSne with ⟨s₀_val, hs₀⟩
    exact Finset.sum_pos (fun i _ => mul_pos (hπ_pos i.1) (hpt i))
      ⟨⟨s₀_val, hs₀⟩, Finset.mem_univ _⟩

end KacPoissonPotential

end DATG.Core.InhomogeneousSchur
