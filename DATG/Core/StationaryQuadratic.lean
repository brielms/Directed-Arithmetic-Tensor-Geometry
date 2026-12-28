/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.MeasuredStability
import DATG.Core.SpectralPerron
import DATG.Core.SchurMonotonicity
import DATG.Core.DirectedConnectivity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# DATG.Core.StationaryQuadratic — Weight-Biased Markov Chains, Stationary Quadratic Forms, Monotone Tilts, Four-Step Concentration, & Two-Block Biregular Density Laws

Maximum-generality sovereign `DATG.Core` engine for finite loopless, oriented, and `QFree(3)`
digraphs, exact load operators `M = I + q • A`, weight-biased and lazy stationary Markov chains,
rearrangement-based power-window lower bounds, four-step stationary concentration, regular-fiber
lexicographic compositions, and non-group biregular two-block density laws:

1. **General Weight-Biased Markov Chains, Monotone-`φ` Cut-Coupling, & Second Stationary Chain
   (`q > 0`, Zero Girth Assumption):**
   - Existence of strictly positive stationary law `π` for `weightBiasedMarkov D x` on any
     strongly connected digraph (`|V| ≥ 2`, `x > 0`), universal in/out ratio inequality
     `1 ≤ ∑ i, π i * (t i / s i)` (`0 ≤ J_t`) with exact equality characterization,
     upper-level-set flow imbalance `∑_{i ∈ U} x i * (t i - s i) ≥ 0`, and unconditional
     nonnegativity of monotone-`φ` tilted gaps `J_φ ≥ 0`.
   - Second stationary chain `L = (I + q A) diag(x)` whenever `(I + q A) *ᵥ x = 1` (`q > 0, x > 0`):
     row-stochasticity of `L`, exact dual stationarity `Lᵀ *ᵥ m = m`, `(I + q A)ᵀ *ᵥ m = h`,
     `C = mᵀ (I + q A) m = ∑ i, x i * h i ^ 2`, `0 < h i ≤ max 1 q`, and `1 ≤ σ * C`.
2. **General-`q` Quadratic Identity, Exponent-2 Non-Edge SOS, Finite Rearrangement, & `[0, 2]` Window:**
   - General-`q` oriented quadratic identity
     `mᵀ (I + q A) m = q / 2 + (1 - q / 2) ∑ m_i^2 - (q / 2) ∑_{nonedge} m_i m_j`
     (`stationaryQuad_oriented_eq`), specializing at `q = 3` to `C - 1 = ∑_{arc} - ∑_{nonedge}`.
   - Directed-edge identity `∑ i, x i * h i ^ 2 * (t i - s i) = ∑_{i → j} x i * x j * (h i - h j) ^ 2`
     and exact non-edge SOS `U_2 = 1 - C + (1/2) ∑_{nonedge} x i * x j * (h i - h j) ^ 2`.
   - Exact stationary-step `β`-identity, elementary symmetric pairing inequality on `(0, 3]`,
     explicit symmetric counter-monotone finite rearrangement inequality, unconditional lower
     bound `U_β ≥ 1 - C + E_{R, β}` for all `1 ≤ β ≤ 2` (with exact `β = 1` decomposition
     `S / Λ = 1 - C + E`), and the full `[0, 2]` + monotone-tilt criterion from `C ≤ 1`.
3. **All-`q` Markov Ceiling, Universal `(q + 1)`-Step Stationary Concentration, Full Motzkin–Straus & Turán:**
   - Universal all-`q` Markov ceiling `p v ≤ 1 / (q + 1)` and `q + 1 ≤ |V|` for ANY Markov chain
     supported on a `QFree(q)` digraph (`qStep_stationary_prob_le_inv_succ`).
   - Universal all-`q` (`q ≥ 3`) `(q + 1)`-step stationary concentration
     `(q + 1) * ∑ i, λ i * m i ^ 2 ≤ 1` with exact `C_{q+1}` equality rigidity
     (`qStep_stationary_concentration`), specializing at `q = 3` to `fourStep_stationary_concentration`.
   - Full Motzkin–Straus theorem (`motzkin_straus_cliqueFree`) for arbitrary clique-free number
     `ω + 1`, Turán's edge-count theorem (`turan_edge_bound`), weighted triangle-free bound
     `∑_{i → j} m i * m j ≤ 1 / 4`, and complete `C ≤ 1` / `[0, 2]` power-window closure for
     lexicographic compositions of arbitrary regular `QFree(3)` fibers over any strong
     shortcut-free `QFree(3)` base.
4. **Two-Block Biregular Global Density Law & Complete Two-Block Closure:**
   - Real-weighted second-neighborhood product constraint `max 0 (2p+q-1) * max 0 (p+2q-1) ≤ a * b`
     for arbitrary biregular two-block `QFree(3)` digraphs (zero group hypothesis).
   - Full negative-region elimination (`0 ≤ S`, strict for `p ≠ q`), cut and diameter-`≤ 5`
     refinements, exact three-triangle Bernstein cubic polarization certificate, and complete
     closure `2 * J_t ≤ (σ - 1) * Λ`, `C ≤ 1`, and `S_β ≥ 0` for all `0 ≤ β ≤ 2`.
-/

namespace DATG.Core.StationaryQuadratic

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.SpectralPerron

/-! ## Section 0: Shared Neighborhood, Connectivity, & Modular-Determinant Primitives -/

section Primitives

variable {V : Type*}

/-- Real `{0, 1}` adjacency matrix of a digraph `D : Digraph V`. -/
noncomputable abbrev adjMat (D : Digraph V) : Matrix V V ℝ :=
  SpectralPerron.adjMatrix D

/-- Load operator `M_q(D) = I + q • A(D)` for an arbitrary real parameter `q`. -/
noncomputable def loadMatrix [DecidableEq V] (D : Digraph V) (q : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + q • adjMat D

/-- Out-neighborhood mass `s_i = x(O_i)`. -/
noncomputable def outMass [Fintype V] (D : Digraph V) (x : V → ℝ) (i : V) : ℝ :=
  mass x (outNbhd D i)

/-- In-neighborhood mass `t_i = x(I_i)`. -/
noncomputable def inMass [Fintype V] (D : Digraph V) (x : V → ℝ) (i : V) : ℝ :=
  mass x (inNbhd D i)

/-- Non-neighborhood set `R_i = V \ ({i} ∪ O_i ∪ I_i)` of vertex `i`. -/
noncomputable def nonNbhd [Fintype V] [DecidableEq V] (D : Digraph V) (i : V) : Finset V :=
  Finset.univ \ ({i} ∪ outNbhd D i ∪ inNbhd D i)

/-- Non-neighborhood mass `r_i = x(R_i)`. -/
noncomputable def nonMass [Fintype V] [DecidableEq V] (D : Digraph V) (x : V → ℝ) (i : V) : ℝ :=
  mass x (nonNbhd D i)

/-- Symmetric non-edge predicate: `i ≠ j`, `¬ (i → j)`, and `¬ (j → i)`. -/
def NonEdge (D : Digraph V) (i j : V) : Prop :=
  i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i

lemma nonEdge_symm {D : Digraph V} {i j : V} : NonEdge D i j ↔ NonEdge D j i := by
  unfold NonEdge
  exact ⟨fun ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩, fun ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩

@[simp]
lemma mem_nonNbhd [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V} :
    j ∈ nonNbhd D i ↔ NonEdge D i j := by
  simp only [nonNbhd, NonEdge, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_singleton, mem_outNbhd, mem_inNbhd, not_or]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨Ne.symm h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h1, h2⟩, h3⟩⟩

lemma mem_nonNbhd_comm [Fintype V] [DecidableEq V] {D : Digraph V} {i j : V} :
    j ∈ nonNbhd D i ↔ i ∈ nonNbhd D j := by
  rw [mem_nonNbhd, mem_nonNbhd, nonEdge_symm]

lemma secondOutN_subset_nonNbhd [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : QFree D 3) (i : V) :
    secondOutN D i ⊆ nonNbhd D i := by
  intro j hj
  rcases mem_secondOutN.1 hj with ⟨hji, hnotij, u, hiu, huj⟩
  refine mem_nonNbhd.2 ⟨hji.symm, hnotij, ?_⟩
  intro hji_adj
  exact hQ 3 (by omega) (le_refl 3) ⟨i, ⟨u, hiu, ⟨j, huj, ⟨i, hji_adj, rfl⟩⟩⟩⟩

lemma loadMatrix_apply [DecidableEq V] (D : Digraph V) (q : ℝ) (i j : V) :
    loadMatrix D q i j = (if i = j then 1 else 0) + q * (if D.adj i j then 1 else 0) := by
  simp [loadMatrix, adjMat, SpectralPerron.adjMatrix, Matrix.one_apply]

lemma loadMatrix_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℝ) (x : V → ℝ) (i : V) :
    (loadMatrix D q *ᵥ x) i = x i + q * outMass D x i := by
  simp only [loadMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp only [Matrix.mulVec, dotProduct, adjMat, SpectralPerron.adjMatrix, outMass, mass]
  have hfilt : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
    ext j; simp [mem_outNbhd]
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma loadMatrix_transpose_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℝ)
    (m : V → ℝ) (i : V) :
    ((loadMatrix D q)ᵀ *ᵥ m) i = m i + q * inMass D m i := by
  simp only [loadMatrix, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjMat, SpectralPerron.adjMatrix,
    inMass, mass]
  have hfilt : inNbhd D i = Finset.univ.filter fun j => D.adj j i := by
    ext j; simp [mem_inNbhd]
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Exact neighborhood partition identity for any oriented digraph `D` and vertex function `x`. -/
lemma oriented_vertex_partition_sum [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (x : V → ℝ) (i : V) :
    mass x Finset.univ = x i + outMass D x i + inMass D x i + nonMass D x i := by
  have hdisj1 : Disjoint ({i} : Finset V) (outNbhd D i) := by
    rw [Finset.disjoint_singleton_left, mem_outNbhd]
    exact D.loopless i
  have hdisj2 : Disjoint ({i} ∪ outNbhd D i) (inNbhd D i) := by
    rw [Finset.disjoint_left]
    intro u hu hin
    rw [mem_inNbhd] at hin
    rcases Finset.mem_union.1 hu with hui | hout
    · rw [Finset.mem_singleton.1 hui] at hin
      exact D.loopless i hin
    · exact hOr i u (mem_outNbhd.1 hout) hin
  have hsub : {i} ∪ outNbhd D i ∪ inNbhd D i ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  have huniv : ({i} ∪ outNbhd D i ∪ inNbhd D i) ∪ nonNbhd D i = Finset.univ :=
    Finset.union_sdiff_of_subset hsub
  have hdisj3 : Disjoint ({i} ∪ outNbhd D i ∪ inNbhd D i) (nonNbhd D i) :=
    disjoint_sdiff_self_right
  unfold outMass inMass nonMass mass
  rw [← huniv, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_singleton]

/-- Strong connectivity on `|V| ≥ 2` guarantees nonempty out- and in-neighborhoods at every vertex. -/
lemma strong_card_ge_two_nbhd_nonempty [Fintype V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) :
    (∀ v : V, (outNbhd D v).Nonempty) ∧ (∀ v : V, (inNbhd D v).Nonempty) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro v
    obtain ⟨u, huv⟩ := exists_ne v
    have hreach : Relation.TransGen D.adj v u :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC v u)).resolve_left huv
    clear huv
    have hex : ∃ w, D.adj v w := by
      induction hreach with
      | single h => exact ⟨_, h⟩
      | tail _ _ ih => exact ih
    rcases hex with ⟨w, hvw⟩
    exact ⟨w, mem_outNbhd.2 hvw⟩
  · intro v
    obtain ⟨u, huv⟩ := exists_ne v
    have hreach : Relation.TransGen D.adj u v :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC u v)).resolve_left huv.symm
    cases hreach with
    | single h => exact ⟨u, mem_inNbhd.2 h⟩
    | tail _ hwv => exact ⟨_, mem_inNbhd.2 hwv⟩

/-- **General Integer-Matrix Modular Determinant Congruence (`I + q • A`):**
For EVERY finite square integer matrix `A : Matrix V V ℤ` and EVERY integer `q : ℤ`,
`det (I + q • A) ≡ 1 [ZMOD q]`. -/
theorem det_one_add_int_smul_modEq [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (q : ℤ) :
    ((1 : Matrix V V ℤ) + q • A).det ≡ 1 [ZMOD q] := by
  let m : ℕ := q.natAbs
  let φ : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hq0 : φ q = 0 := by
    change (q : ZMod m) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have hmap : φ.mapMatrix ((1 : Matrix V V ℤ) + q • A) = (1 : Matrix V V (ZMod m)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_add, map_mul, hq0, zero_mul, add_zero]
    split_ifs <;> simp
  have hdet_zmod : ((((1 : Matrix V V ℤ) + q • A).det : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
    change φ ((1 : Matrix V V ℤ) + q • A).det = φ 1
    rw [RingHom.map_det, hmap, Matrix.det_one, map_one]
  have hmod_m : ((1 : Matrix V V ℤ) + q • A).det ≡ 1 [ZMOD (m : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).1 hdet_zmod
  rw [Int.modEq_iff_dvd] at hmod_m ⊢
  exact (Int.natAbs_dvd.mp hmod_m)

/-- **General Integer-Matrix Signed Modular Determinant Congruence (`I + q • A - J`):**
For EVERY finite square integer matrix `A : Matrix V V ℤ` and EVERY integer `q : ℤ`,
`det (I + q • A - J) ≡ 1 - |V| [ZMOD q]`. -/
theorem det_one_add_int_smul_sub_allOnes_modEq [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (q : ℤ) :
    ((1 : Matrix V V ℤ) + q • A - SignedSupport.allOnes).det ≡
      1 - (Fintype.card V : ℤ) [ZMOD q] := by
  let m : ℕ := q.natAbs
  let φ : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hq0 : φ q = 0 := by
    change (q : ZMod m) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have hmap : φ.mapMatrix ((1 : Matrix V V ℤ) + q • A - SignedSupport.allOnes) =
      (1 : Matrix V V (ZMod m)) - SignedSupport.allOnes := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, SignedSupport.allOnes_apply, smul_eq_mul, map_sub,
      map_add, map_mul, map_one, hq0, zero_mul, add_zero]
  have hdet_zmod :
      ((((1 : Matrix V V ℤ) + q • A - SignedSupport.allOnes).det : ℤ) : ZMod m) =
        ((1 - (Fintype.card V : ℤ) : ℤ) : ZMod m) := by
    change φ ((1 : Matrix V V ℤ) + q • A - SignedSupport.allOnes).det = _
    rw [RingHom.map_det, hmap, SignedSupport.det_one_sub_allOnes]
    simp
  have hmod_m : ((1 : Matrix V V ℤ) + q • A - SignedSupport.allOnes).det ≡
      1 - (Fintype.card V : ℤ) [ZMOD (m : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).1 hdet_zmod
  rw [Int.modEq_iff_dvd] at hmod_m ⊢
  exact Int.natAbs_dvd.mp hmod_m

/-- **Unconditional Non-Vanishing of `det (I + q • A)` for Arbitrary Integer Matrices and `|q| ≥ 2`:** -/
theorem det_one_add_int_smul_ne_zero [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ |q|) :
    ((1 : Matrix V V ℤ) + q • A).det ≠ 0 := by
  intro h0
  have hmod := det_one_add_int_smul_modEq A q
  rw [h0, Int.modEq_iff_dvd, sub_zero] at hmod
  have hdvd : (q.natAbs : ℤ) ∣ 1 := Int.natAbs_dvd.mpr hmod
  have hle : (q.natAbs : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have habs : (q.natAbs : ℤ) = |q| := Int.natCast_natAbs q
  omega

/-- **Field Invertibility of `I + q • A` Over Any Characteristic-Zero Field (`|q| ≥ 2`):** -/
theorem isUnit_det_one_add_int_smul_field [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [CharZero K] (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ |q|) :
    IsUnit (((1 : Matrix V V ℤ) + q • A).map (Int.cast : ℤ → K)).det := by
  rw [isUnit_iff_ne_zero]
  have hmap : (((1 : Matrix V V ℤ) + q • A).map (Int.cast : ℤ → K)).det =
      ((((1 : Matrix V V ℤ) + q • A).det : ℤ) : K) :=
    (RingHom.map_det (Int.castRingHom K) ((1 : Matrix V V ℤ) + q • A)).symm
  rw [hmap]
  exact Int.cast_ne_zero.mpr (det_one_add_int_smul_ne_zero A hq)

/-- Modular determinant invertibility: for every integer `q ≥ 2` and any finite digraph `D`,
`det (I + q • A) ≠ 0` over `ℝ` (since `det (I + q • A) ≡ 1 (mod q)` over `ℤ`). -/
theorem det_loadMatrix_nat_ne_zero [Fintype V] [DecidableEq V] (D : Digraph V)
    {q : ℕ} (hq : 2 ≤ q) :
    (loadMatrix D (q : ℝ)).det ≠ 0 := by
  let AZ : Matrix V V ℤ := Matrix.of fun i j => if D.adj i j then 1 else 0
  have hcast : loadMatrix D (q : ℝ) = ((1 : Matrix V V ℤ) + (q : ℤ) • AZ).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [loadMatrix_apply, AZ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    split_ifs <;> simp
  rw [hcast]
  have hqabs : (2 : ℤ) ≤ |(q : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg q)]; exact_mod_cast hq
  exact isUnit_iff_ne_zero.mp (isUnit_det_one_add_int_smul_field (K := ℝ) AZ hqabs)

/-- Injectivity of `x ↦ (I + q • A) *ᵥ x` for every integer `q ≥ 2`. -/
theorem loadMatrix_nat_mulVec_injective [Fintype V] [DecidableEq V] (D : Digraph V)
    {q : ℕ} (hq : 2 ≤ q) {x y : V → ℝ}
    (heq : loadMatrix D (q : ℝ) *ᵥ x = loadMatrix D (q : ℝ) *ᵥ y) : x = y := by
  have hdet : IsUnit (loadMatrix D (q : ℝ)).det :=
    isUnit_iff_ne_zero.mpr (det_loadMatrix_nat_ne_zero D hq)
  calc x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((loadMatrix D (q : ℝ))⁻¹ * loadMatrix D (q : ℝ)) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (loadMatrix D (q : ℝ))⁻¹ *ᵥ (loadMatrix D (q : ℝ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (loadMatrix D (q : ℝ))⁻¹ *ᵥ (loadMatrix D (q : ℝ) *ᵥ y) := by rw [heq]
    _ = ((loadMatrix D (q : ℝ))⁻¹ * loadMatrix D (q : ℝ)) *ᵥ y := Matrix.mulVec_mulVec _ _ _
    _ = (1 : Matrix V V ℝ) *ᵥ y := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = y := Matrix.one_mulVec y

/-- **Irregular Real-Weighted `QFree(3)` Floor:**
For every finite nonempty `QFree(3)` digraph `D` (with NO regularity hypothesis!) and every
nonnegative vertex weight `w : V → ℝ`, there exists a vertex `v` satisfying
`w v + 2 * outMass D w v + inMass D w v ≤ mass w Finset.univ`. -/
theorem exists_weighted_qFree3_irregular_floor [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, w v + 2 * outMass D w v + inMass D w v ≤ mass w Finset.univ := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  obtain ⟨v, hv⟩ := exists_real_weighted_secondOutN_ge_outN hOr hw
  have hnon : outMass D w v ≤ nonMass D w v :=
    le_trans hv (Finset.sum_le_sum_of_subset_of_nonneg (secondOutN_subset_nonNbhd hQ v) (fun u _ _ => hw u))
  have hpart := oriented_vertex_partition_sum hOr w v
  exact ⟨v, by linarith⟩

/-- **Irregular Unweighted `QFree(3)` Cardinality Floor:**
Every finite nonempty `QFree(3)` digraph `D` contains a vertex `v` satisfying
`1 + 2 * |O_v| + |I_v| ≤ |V|`. -/
theorem exists_qFree3_irregular_card_floor [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : QFree D 3) :
    ∃ v : V, 1 + 2 * (outNbhd D v).card + (inNbhd D v).card ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_weighted_qFree3_irregular_floor hQ (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [mass, outMass, inMass, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hv
  exact ⟨v, by exact_mod_cast hv⟩

/-- For any `d`-regular finite nonempty `QFree(3)` digraph, `1 + 3 * d ≤ |V|` via the irregular
`QFree(3)` floor (`exists_qFree3_irregular_card_floor`). -/
theorem regular_qFree3_card_ge [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hQ : QFree D 3) {d : ℕ}
    (hreg : ∀ v : V, (outNbhd D v).card = d ∧ (inNbhd D v).card = d) :
    1 + 3 * d ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_qFree3_irregular_card_floor hQ
  rw [(hreg v).1, (hreg v).2] at hv
  omega

end Primitives

/-! ## Section 1: General Weight-Biased Markov Chains, Monotone-`φ` Cut-Coupling, & Second Stationary Chain -/

section Pillar1MarkovAndTilts

variable {V : Type*}

/-- Weight-biased Markov transition matrix `P i j = [i → j] * x j / x(O_i)`. -/
noncomputable def weightBiasedMarkov [Fintype V] (D : Digraph V) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if D.adj i j then x j / outMass D x i else 0

/-- Second (lazy/load-weighted) transition matrix `L = (I + q • A) * diag(x)`. -/
noncomputable def secondMarkov [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℝ)
    (x : V → ℝ) : Matrix V V ℝ :=
  loadMatrix D q * Matrix.diagonal x

/-- Dual (unnormalized) measure `ν i = π i / s i`. -/
noncomputable def dualMeasure (π s : V → ℝ) (i : V) : ℝ :=
  π i / s i

/-- Total dual mass `Λ = ∑ i, π i / s i`. -/
noncomputable def dualLambda [Fintype V] (π s : V → ℝ) : ℝ :=
  ∑ i : V, dualMeasure π s i

/-- Normalized dual stationary probability `m i = ν i / Λ`. -/
noncomputable def dualProb [Fintype V] (π s : V → ℝ) (i : V) : ℝ :=
  dualMeasure π s i / dualLambda π s

/-- Unnormalized dual potential `z i = π i / (x i * s i)`. -/
noncomputable def dualPotential (π x s : V → ℝ) (i : V) : ℝ :=
  π i / (x i * s i)

/-- Normalized dual potential `h i = m i / x i = z i / Λ`. -/
noncomputable def normPotential [Fintype V] (π x s : V → ℝ) (i : V) : ℝ :=
  dualProb π s i / x i

/-- Stationary incoming gap `J_t = ∑ i, π i * (t i - s i) / s i`. -/
noncomputable def incomingGap [Fintype V] (D : Digraph V) (x π : V → ℝ) : ℝ :=
  ∑ i : V, π i * ((inMass D x i - outMass D x i) / outMass D x i)

/-- Stationary non-neighbor score `S = ∑ i, π i * (r i - s i) / s i`. -/
noncomputable def stationaryScore [Fintype V] [DecidableEq V] (D : Digraph V)
    (x π : V → ℝ) : ℝ :=
  ∑ i : V, π i * ((nonMass D x i - outMass D x i) / outMass D x i)

/-- `φ`-tilted incoming gap `J_φ = (∑ i, x i * φ(z i) * (t i - s i)) / (∑ i, x i * s i * φ(z i))`. -/
noncomputable def tiltedGap [Fintype V] (D : Digraph V) (x z : V → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∑ i : V, x i * φ (z i) * (inMass D x i - outMass D x i)) /
    (∑ i : V, x i * outMass D x i * φ (z i))

/-- `φ`-tilted score `S_φ = (∑ i, x i * φ(z i) * (r i - s i)) / (∑ i, x i * s i * φ(z i))`. -/
noncomputable def tiltedScore [Fintype V] [DecidableEq V] (D : Digraph V)
    (x z : V → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∑ i : V, x i * φ (z i) * (nonMass D x i - outMass D x i)) /
    (∑ i : V, x i * outMass D x i * φ (z i))

/-- Stationary quadratic form `C = mᵀ (I + q • A) m = ∑ i, ∑ j, m i * M_q i j * m j`. -/
noncomputable def stationaryQuad [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℝ)
    (m : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, m i * loadMatrix D q i j * m j

/-- **General Equal-Marginal Ratio Inequality:** for any joint probability law `μ ≥ 0` on `V × V`
with matching row and column marginals (`∑ j, μ i j = ∑ j, μ j i`, `∑ i, ∑ j, μ i j = 1`) and any
strictly positive observable `g > 0`, `1 ≤ ∑ i, ∑ j, μ i j * (g j / g i)`, with equality iff
`g j = g i` on every pair `(i, j)` of positive mass `0 < μ i j`. -/
theorem stationary_ratio_ge_one_of_equal_marginals [Fintype V]
    {μ : V → V → ℝ} (hμ_nn : ∀ i j : V, 0 ≤ μ i j)
    (hμ_marg : ∀ i : V, ∑ j : V, μ i j = ∑ j : V, μ j i)
    (hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1)
    {g : V → ℝ} (hg : ∀ i : V, 0 < g i) :
    1 ≤ ∑ i : V, ∑ j : V, μ i j * (g j / g i) ∧
    (∑ i : V, ∑ j : V, μ i j * (g j / g i) = 1 ↔
      ∀ i j : V, 0 < μ i j → g j = g i) := by
  let gap : V → V → ℝ := fun i j => g j / g i - 1 - Real.log (g j / g i)
  have hgap_nn : ∀ i j : V, 0 ≤ gap i j := fun i j => by
    have hr : 0 < g j / g i := div_pos (hg j) (hg i)
    have hlog := Real.log_le_sub_one_of_pos hr
    dsimp only [gap]; linarith
  have hgap_eq0 : ∀ i j : V, gap i j = 0 ↔ g j = g i := by
    intro i j
    have hr : 0 < g j / g i := div_pos (hg j) (hg i)
    constructor
    · intro h0
      by_contra hne
      have hr_ne1 : g j / g i ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq (ne_of_gt (hg i))).1 h1)
      have hlog_ne0 : Real.log (g j / g i) ≠ 0 := by
        intro hl0
        have hexp := congrArg Real.exp hl0
        rw [Real.exp_log hr, Real.exp_zero] at hexp
        exact hr_ne1 hexp
      have hlt : Real.log (g j / g i) + 1 < Real.exp (Real.log (g j / g i)) :=
        Real.add_one_lt_exp hlog_ne0
      rw [Real.exp_log hr] at hlt
      dsimp only [gap] at h0
      linarith
    · intro heq
      dsimp only [gap]
      rw [heq, div_self (ne_of_gt (hg i)), Real.log_one]
      ring
  have hlog_cancel : ∑ i : V, ∑ j : V, μ i j * Real.log (g j / g i) = 0 := by
    have hsplit : ∀ i j : V, μ i j * Real.log (g j / g i) =
        μ i j * Real.log (g j) - μ i j * Real.log (g i) := fun i j => by
      rw [Real.log_div (ne_of_gt (hg j)) (ne_of_gt (hg i))]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, μ i j * Real.log (g j) =
        ∑ j : V, (∑ i : V, μ i j) * Real.log (g j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ i : V, ∑ j : V, μ i j * Real.log (g i) =
        ∑ i : V, (∑ j : V, μ i j) * Real.log (g i) :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [h1, h2]
    have heq : ∑ j : V, (∑ i : V, μ i j) * Real.log (g j) =
        ∑ i : V, (∑ j : V, μ i j) * Real.log (g i) :=
      Finset.sum_congr rfl fun i _ => by rw [hμ_marg i]
    linarith
  have hsum_gap : ∑ i : V, ∑ j : V, μ i j * gap i j =
      (∑ i : V, ∑ j : V, μ i j * (g j / g i)) - 1 := by
    have hrew : ∀ i j : V, μ i j * gap i j =
        μ i j * (g j / g i) - μ i j - μ i j * Real.log (g j / g i) := fun i j => by
      dsimp only [gap]; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    linarith
  have hsum_nn : 0 ≤ ∑ i : V, ∑ j : V, μ i j * gap i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hμ_nn i j) (hgap_nn i j)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq i j hpos
    have hsum0 : ∑ a : V, ∑ b : V, μ a b * gap a b = 0 := by linarith
    have hrow0 : ∑ b : V, μ i b * gap i b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (hμ_nn a b) (hgap_nn a b))).1
        hsum0 i (Finset.mem_univ i)
    have hterm0 : μ i j * gap i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hμ_nn i b) (hgap_nn i b))).1
        hrow0 j (Finset.mem_univ j)
    exact (hgap_eq0 i j).1 ((mul_eq_zero.1 hterm0).resolve_left (ne_of_gt hpos))
  · intro hconst
    have hsum0 : ∑ i : V, ∑ j : V, μ i j * gap i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (hμ_nn i j) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [(hgap_eq0 i j).2 (hconst i j hpos), mul_zero]
    linarith

lemma weightBiasedMarkov_isNonneg [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) : IsNonneg (weightBiasedMarkov D x) := by
  intro i j
  simp only [weightBiasedMarkov, Matrix.of_apply]
  split_ifs
  · exact div_nonneg (le_of_lt (hx j)) (mass_nonneg (fun v => le_of_lt (hx v)) _)
  · exact le_rfl

lemma weightBiasedMarkov_pos_iff [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) (i j : V) :
    0 < weightBiasedMarkov D x i j ↔ D.adj i j := by
  have hs_pos : 0 < outMass D x i := Finset.sum_pos (fun u _ => hx u) (hO i)
  simp only [weightBiasedMarkov, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => div_pos (hx j) hs_pos⟩
  · exact ⟨fun h0 => (lt_irrefl 0 h0).elim, fun h' => (h h').elim⟩

lemma weightBiasedMarkov_mulVec_ones [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) :
    weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  ext i
  have hs_pos : 0 < outMass D x i := Finset.sum_pos (fun u _ => hx u) (hO i)
  simp only [Matrix.mulVec, dotProduct, weightBiasedMarkov, Matrix.of_apply, mul_one]
  have hfilt : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
    ext j; simp [mem_outNbhd]
  calc ∑ j : V, (if D.adj i j then x j / outMass D x i else 0)
      = ∑ j ∈ outNbhd D i, x j / outMass D x i := by rw [hfilt, Finset.sum_filter]
    _ = outMass D x i / outMass D x i := by unfold outMass mass; rw [Finset.sum_div]
    _ = 1 := div_self (ne_of_gt hs_pos)

lemma weightBiasedMarkov_isIrreducible [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    IsIrreducible (weightBiasedMarkov D x) := by
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hA_irr : IsIrreducible (adjMatrix D) :=
    (isStronglyConnected_iff_isIrreducible_adjMatrix D hcard).1 hSC
  refine ⟨weightBiasedMarkov_isNonneg hx, fun i j => ?_⟩
  obtain ⟨k, hk, hpos⟩ := hA_irr.2 i j
  refine ⟨k, hk, ?_⟩
  rw [pow_apply_pos_iff_exists_walk (weightBiasedMarkov_isNonneg hx)]
  obtain ⟨w, hw0, hwlast, hsteps⟩ :=
    (pow_apply_pos_iff_exists_walk (adjMatrix_isNonneg D) k i j).1 hpos
  refine ⟨w, hw0, hwlast, fun t => ?_⟩
  exact (weightBiasedMarkov_pos_iff hx hO _ _).2 ((adjMatrix_pos_iff D _ _).1 (hsteps t))

/-- **Existence of Stationary Law for `weightBiasedMarkov`:** on every strongly connected finite
digraph with `|V| ≥ 2` and strictly positive weights `x > 0`, `weightBiasedMarkov D x` has a
strictly positive stationary probability `π` (`Pᵀ *ᵥ π = π`, `∑ i, π i = 1`, `P *ᵥ 1 = 1`). -/
theorem exists_weightBiased_stationary [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    let P := weightBiasedMarkov D x
    ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧
      Pᵀ *ᵥ π = π ∧ P *ᵥ (fun _ => 1) = fun _ => 1 := by
  dsimp only
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hP_irr := weightBiasedMarkov_isIrreducible hcard hSC hx
  have hP1 : weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = (1 : ℝ) • (fun _ => 1) := by
    simpa using weightBiasedMarkov_mulVec_ones hx hO
  have hρ1 : perronRoot (weightBiasedMarkov D x) = 1 :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hP_irr.1 (fun _ => zero_lt_one) hP1).symm
  obtain ⟨_, π, _, _, hπ_pos, hπ_sum, _, _, hPπ⟩ := perron_frobenius_exists_right_and_left hP_irr
  rw [hρ1, one_smul] at hPπ
  exact ⟨π, hπ_pos, hπ_sum, hPπ, weightBiasedMarkov_mulVec_ones hx hO⟩

/-- Uniqueness of the stationary probability distribution of `weightBiasedMarkov D x`. -/
theorem weightBiased_stationary_unique [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π₁ π₂ : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ₁_pos : ∀ i, 0 < π₁ i) (hπ₁_sum : ∑ i, π₁ i = 1)
    (hPπ₁ : (weightBiasedMarkov D x)ᵀ *ᵥ π₁ = π₁)
    (hπ₂_nn : ∀ i, 0 ≤ π₂ i) (hπ₂_sum : ∑ i, π₂ i = 1)
    (hPπ₂ : (weightBiasedMarkov D x)ᵀ *ᵥ π₂ = π₂) :
    π₂ = π₁ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hP_irr := weightBiasedMarkov_isIrreducible hcard hSC hx
  have hP1 : weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = (1 : ℝ) • (fun _ => 1) := by
    simpa using weightBiasedMarkov_mulVec_ones hx hO
  have hρ1 : perronRoot (weightBiasedMarkov D x) = 1 :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hP_irr.1 (fun _ => zero_lt_one) hP1).symm
  have hne : π₂ ≠ 0 := by
    intro h0; rw [h0] at hπ₂_sum; simp at hπ₂_sum
  have h1 : (weightBiasedMarkov D x)ᵀ *ᵥ π₁ = perronRoot (weightBiasedMarkov D x) • π₁ := by
    rw [hρ1, one_smul]; exact hPπ₁
  have h2 : (weightBiasedMarkov D x)ᵀ *ᵥ π₂ = (1 : ℝ) • π₂ := by rw [one_smul]; exact hPπ₂
  obtain ⟨_, _, c, _, hceq⟩ :=
    perron_frobenius_unique_nonneg_left_eigenvector hP_irr hπ₁_pos h1 hπ₂_nn hne h2
  have hc1 : c = 1 := by
    have hs : ∑ i : V, π₂ i = c * ∑ i : V, π₁ i := by
      rw [hceq]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hπ₂_sum, hπ₁_sum, mul_one] at hs
    exact hs.symm
  rw [hceq, hc1, one_smul]

/-- Balance identity for the dual measure `ν i = π i / s i`:
`ν j * s j = x j * ∑_{i → j} ν i` (equivalently `m j * s j = x j * m(I_j)`). -/
lemma dualMeasure_balance [Fintype V] {D : Digraph V} {x π : V → ℝ}
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) (j : V) :
    π j = x j * inMass D (dualMeasure π (outMass D x)) j := by
  have hj := congrFun hPπ j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov,
    Matrix.of_apply] at hj
  have hfilt : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
    ext i; simp [mem_inNbhd]
  rw [← hj]
  unfold inMass mass dualMeasure
  rw [hfilt, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma dualProb_pos [Fintype V] [Nonempty V] {π s : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hs : ∀ i, 0 < s i) (i : V) :
    0 < dualProb π s i := by
  have hΛ : 0 < dualLambda π s :=
    Finset.sum_pos (fun k _ => div_pos (hπ k) (hs k)) Finset.univ_nonempty
  exact div_pos (div_pos (hπ i) (hs i)) hΛ

lemma dualLambda_pos [Fintype V] [Nonempty V] {π s : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hs : ∀ i, 0 < s i) :
    0 < dualLambda π s :=
  Finset.sum_pos (fun k _ => div_pos (hπ k) (hs k)) Finset.univ_nonempty

lemma dualProb_sum_eq_one [Fintype V] [Nonempty V] {π s : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hs : ∀ i, 0 < s i) :
    ∑ i : V, dualProb π s i = 1 := by
  unfold dualProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (dualLambda_pos hπ hs))

lemma dualProb_balance [Fintype V] [Nonempty V] {D : Digraph V} {x π : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hs : ∀ i, 0 < outMass D x i)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) (j : V) :
    dualProb π (outMass D x) j * outMass D x j =
      x j * inMass D (dualProb π (outMass D x)) j := by
  have hΛ : dualLambda π (outMass D x) ≠ 0 := ne_of_gt (dualLambda_pos hπ hs)
  have hbal := dualMeasure_balance hPπ j
  have h1 : dualMeasure π (outMass D x) j * outMass D x j = π j :=
    div_mul_cancel₀ (π j) (ne_of_gt (hs j))
  have hin : inMass D (dualProb π (outMass D x)) j =
      inMass D (dualMeasure π (outMass D x)) j / dualLambda π (outMass D x) := by
    unfold inMass mass dualProb
    rw [Finset.sum_div]
  rw [hin]
  unfold dualProb
  rw [div_mul_eq_mul_div, h1, hbal]
  ring

/-- **Universal Stationary In/Out Ratio Inequality:** for every strongly connected finite digraph
with `|V| ≥ 2`, positive weights `x > 0`, and stationary probability `π` of `weightBiasedMarkov D x`,
`1 ≤ ∑ i, π i * (t i / s i)` (equivalently `0 ≤ incomingGap D x π`), with equality iff the dual
potential `z i = π i / (x i * s i)` is constant across all arcs (hence globally constant). -/
theorem stationary_inOut_ratio_ge_one_of_stat [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let t := inMass D x
    let z := dualPotential π x s
    (1 ≤ ∑ i : V, π i * (t i / s i)) ∧
    (0 ≤ incomingGap D x π) ∧
    ((∑ i : V, π i * (t i / s i) = 1) ↔ ∀ i j : V, D.adj i j → z j = z i) := by
  dsimp only
  let P := weightBiasedMarkov D x
  let s := outMass D x
  let t := inMass D x
  let z := dualPotential π x s
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hz_pos : ∀ i : V, 0 < z i := fun i => div_pos (hπ_pos i) (mul_pos (hx i) (hs_pos i))
  have hP_nn : IsNonneg P := weightBiasedMarkov_isNonneg hx
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hx hO
  let μ : V → V → ℝ := fun i j => π i * P i j
  have hμ_nn : ∀ i j, 0 ≤ μ i j := fun i j => mul_nonneg (le_of_lt (hπ_pos i)) (hP_nn i j)
  have hμ_row : ∀ i, ∑ j : V, μ i j = π i := fun i => by
    dsimp only [μ]
    rw [← Finset.mul_sum]
    have h1 := congrFun hP1 i
    simp only [Matrix.mulVec, dotProduct, mul_one] at h1
    rw [h1, mul_one]
  have hμ_col : ∀ j, ∑ i : V, μ i j = π j := fun j => by
    have h1 := congrFun hPπ j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1
    simpa only [μ, mul_comm] using h1
  have hμ_marg : ∀ i, ∑ j : V, μ i j = ∑ j : V, μ j i := fun i => (hμ_row i).trans (hμ_col i).symm
  have hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1 := by simp_rw [hμ_row]; exact hπ_sum
  obtain ⟨hle, heq⟩ := stationary_ratio_ge_one_of_equal_marginals hμ_nn hμ_marg hμ_tot hz_pos
  have hid : ∑ i : V, ∑ j : V, μ i j * (z j / z i) = ∑ j : V, π j * (t j / s j) := by
    have hterm : ∀ i j : V, μ i j * (z j / z i) =
        if D.adj i j then x i * (π j / s j) else 0 := fun i j => by
      simp only [μ, P, weightBiasedMarkov, Matrix.of_apply, z, dualPotential, s]
      split_ifs with h
      · have h1 : π i ≠ 0 := ne_of_gt (hπ_pos i)
        have h2 : x j ≠ 0 := ne_of_gt (hx j)
        have h3 : outMass D x i ≠ 0 := ne_of_gt (hs_pos i)
        have h4 : outMass D x j ≠ 0 := ne_of_gt (hs_pos j)
        have h5 : x i ≠ 0 := ne_of_gt (hx i)
        field_simp [h1, h2, h3, h4, h5]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    calc ∑ i : V, (if D.adj i j then x i * (π j / s j) else 0)
        = ∑ i ∈ inNbhd D j, x i * (π j / s j) := by rw [hin, Finset.sum_filter]
      _ = t j * (π j / s j) := by dsimp only [t, inMass, mass]; rw [← Finset.sum_mul]
      _ = π j * (t j / s j) := by ring
  rw [hid] at hle heq
  have hgap : incomingGap D x π = (∑ i : V, π i * (t i / s i)) - 1 := by
    unfold incomingGap
    have hsplit : ∀ i : V, π i * ((inMass D x i - outMass D x i) / outMass D x i) =
        π i * (t i / s i) - π i := fun i => by
      have hs0 : s i ≠ 0 := ne_of_gt (hs_pos i)
      dsimp only [t, s] at hs0 ⊢
      field_simp [hs0]
    simp_rw [hsplit, Finset.sum_sub_distrib, hπ_sum]
  refine ⟨hle, by linarith, heq.trans ?_⟩
  constructor
  · intro h i j hij
    exact h i j (mul_pos (hπ_pos i) ((weightBiasedMarkov_pos_iff hx hO i j).2 hij))
  · intro h i j hpos
    exact h i j ((weightBiasedMarkov_pos_iff hx hO i j).1
      (pos_of_mul_pos_right hpos (le_of_lt (hπ_pos i))))

/-- Existential form of the universal stationary in/out ratio inequality. -/
theorem stationary_inOut_ratio_ge_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    let P := weightBiasedMarkov D x
    let s := outMass D x
    let t := inMass D x
    ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧ Pᵀ *ᵥ π = π ∧
      (1 ≤ ∑ i : V, π i * (t i / s i)) ∧ (0 ≤ incomingGap D x π) ∧
      ((∑ i : V, π i * (t i / s i) = 1) ↔
        ∀ i j : V, D.adj i j → dualPotential π x s j = dualPotential π x s i) := by
  dsimp only
  obtain ⟨π, hπ_pos, hπ_sum, hPπ, _⟩ := exists_weightBiased_stationary hcard hSC hx
  obtain ⟨h1, h2, h3⟩ := stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ
  exact ⟨π, hπ_pos, hπ_sum, hPπ, h1, h2, h3⟩

/-- Double-counting identity: `∑ i, x i * (t i - s i) = 0` for any finite digraph `D` and weight `x`. -/
lemma sum_mul_inMass_sub_outMass_eq_zero [Fintype V] (D : Digraph V) (x : V → ℝ) :
    ∑ i : V, x i * (inMass D x i - outMass D x i) = 0 := by
  have hrew : ∀ i : V, x i * (inMass D x i - outMass D x i) =
      x i * inMass D x i - x i * outMass D x i := fun i => by ring
  simp_rw [hrew, Finset.sum_sub_distrib]
  have h1 : ∑ j : V, x j * inMass D x j =
      ∑ i : V, ∑ j : V, if D.adj i j then x i * x j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    unfold inMass mass
    rw [hin, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have h2 : ∑ i : V, x i * outMass D x i =
      ∑ i : V, ∑ j : V, if D.adj i j then x i * x j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    unfold outMass mass
    rw [hout, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2, sub_self]

/-- **Upper-Level-Set Flow-Imbalance Theorem (Zero Girth Assumption):**
On any strongly connected finite digraph (`|V| ≥ 2`) with positive weights `x > 0` and stationary
law `π` of `weightBiasedMarkov D x`, let `z i = π i / (x i * s i)` and `U = {i | c ≤ z i}` for any
threshold `c : ℝ`. Then `0 ≤ ∑ i ∈ U, x i * (t i - s i)`, with STRICT inequality `0 < ...` whenever
`U` is nonempty and proper (`U ≠ Finset.univ`). -/
theorem upperLevelSet_flow_imbalance_nonneg [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) (c : ℝ) :
    let U : Finset V := Finset.univ.filter fun i => c ≤ dualPotential π x (outMass D x) i
    0 ≤ ∑ i ∈ U, x i * (inMass D x i - outMass D x i) ∧
      (U.Nonempty → U ≠ Finset.univ →
        0 < ∑ i ∈ U, x i * (inMass D x i - outMass D x i)) := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let z := dualPotential π x s
  let U : Finset V := Finset.univ.filter fun i => c ≤ z i
  let Uc : Finset V := Finset.univ \ U
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hz_pos : ∀ i : V, 0 < z i := fun i => div_pos (hπ_pos i) (mul_pos (hx i) (hs_pos i))
  -- Circulation flow `f i j = [i → j] * (π i / s i) * x j`
  let f : V → V → ℝ := fun i j => if D.adj i j then dualMeasure π s i * x j else 0
  have hf_nn : ∀ i j, 0 ≤ f i j := fun i j => by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (div_nonneg (le_of_lt (hπ_pos i)) (le_of_lt (hs_pos i))) (le_of_lt (hx j))
    · exact le_rfl
  have hf_row : ∀ i, ∑ j : V, f i j = π i := fun i => by
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    calc ∑ j : V, f i j
        = ∑ j ∈ outNbhd D i, dualMeasure π s i * x j := by
            dsimp only [f]; rw [hout, Finset.sum_filter]
      _ = dualMeasure π s i * s i := by rw [← Finset.mul_sum]; rfl
      _ = π i := div_mul_cancel₀ (π i) (ne_of_gt (hs_pos i))
  have hf_col : ∀ j, ∑ i : V, f i j = π j := fun j => by
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    calc ∑ i : V, f i j
        = ∑ i ∈ inNbhd D j, dualMeasure π s i * x j := by
            dsimp only [f]; rw [hin, Finset.sum_filter]
      _ = x j * inMass D (dualMeasure π s) j := by
            unfold inMass mass; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = π j := (dualMeasure_balance hPπ j).symm
  -- Cut circulation balance: `∑ i ∈ Uc, ∑ j ∈ U, f i j = ∑ i ∈ U, ∑ j ∈ Uc, f i j`
  have hcut_bal : ∑ i ∈ Uc, ∑ j ∈ U, f i j = ∑ i ∈ U, ∑ j ∈ Uc, f i j := by
    have hdisj : Disjoint U Uc := disjoint_sdiff_self_right
    have huniv : U ∪ Uc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    have hA : ∑ j ∈ U, π j = (∑ i ∈ U, ∑ j ∈ U, f i j) + ∑ i ∈ Uc, ∑ j ∈ U, f i j := by
      calc ∑ j ∈ U, π j = ∑ j ∈ U, ∑ i : V, f i j :=
            Finset.sum_congr rfl fun j _ => (hf_col j).symm
        _ = ∑ i : V, ∑ j ∈ U, f i j := Finset.sum_comm
        _ = (∑ i ∈ U, ∑ j ∈ U, f i j) + ∑ i ∈ Uc, ∑ j ∈ U, f i j := by
            rw [← huniv, Finset.sum_union hdisj]
    have hB : ∑ i ∈ U, π i = (∑ i ∈ U, ∑ j ∈ U, f i j) + ∑ i ∈ U, ∑ j ∈ Uc, f i j := by
      calc ∑ i ∈ U, π i = ∑ i ∈ U, ∑ j : V, f i j :=
            Finset.sum_congr rfl fun i _ => (hf_row i).symm
        _ = ∑ i ∈ U, ((∑ j ∈ U, f i j) + ∑ j ∈ Uc, f i j) :=
            Finset.sum_congr rfl fun i _ => by rw [← huniv, Finset.sum_union hdisj]
        _ = (∑ i ∈ U, ∑ j ∈ U, f i j) + ∑ i ∈ U, ∑ j ∈ Uc, f i j := Finset.sum_add_distrib
    linarith
  -- Express `∑ i ∈ U, x i * (t i - s i)` as crossing difference of `f i j / z i`
  have hf_div : ∀ i j : V, f i j / z i = if D.adj i j then x i * x j else 0 := fun i j => by
    dsimp only [f, z, dualPotential, dualMeasure]
    split_ifs with h
    · have h1 : π i ≠ 0 := ne_of_gt (hπ_pos i)
      have h2 : s i ≠ 0 := ne_of_gt (hs_pos i)
      have h3 : x i ≠ 0 := ne_of_gt (hx i)
      field_simp [h1, h2, h3]
    · simp
  have hsum_cut : ∑ i ∈ U, x i * (t i - s i) =
      (∑ i ∈ Uc, ∑ j ∈ U, f i j / z i) - (∑ i ∈ U, ∑ j ∈ Uc, f i j / z i) := by
    have hdisj : Disjoint U Uc := disjoint_sdiff_self_right
    have huniv : U ∪ Uc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    have h1 : ∑ j ∈ U, x j * t j =
        (∑ i ∈ U, ∑ j ∈ U, f i j / z i) + ∑ i ∈ Uc, ∑ j ∈ U, f i j / z i := by
      have hin_eq : ∀ j : V, x j * t j = ∑ i : V, f i j / z i := fun j => by
        have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
          ext i; simp [mem_inNbhd]
        simp_rw [hf_div]
        rw [← Finset.sum_filter, ← hin]
        unfold t inMass mass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      calc ∑ j ∈ U, x j * t j = ∑ j ∈ U, ∑ i : V, f i j / z i :=
            Finset.sum_congr rfl fun j _ => hin_eq j
        _ = ∑ i : V, ∑ j ∈ U, f i j / z i := Finset.sum_comm
        _ = (∑ i ∈ U, ∑ j ∈ U, f i j / z i) + ∑ i ∈ Uc, ∑ j ∈ U, f i j / z i := by
            rw [← huniv, Finset.sum_union hdisj]
    have h2 : ∑ i ∈ U, x i * s i =
        (∑ i ∈ U, ∑ j ∈ U, f i j / z i) + ∑ i ∈ U, ∑ j ∈ Uc, f i j / z i := by
      have hout_eq : ∀ i : V, x i * s i = ∑ j : V, f i j / z i := fun i => by
        have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
          ext j; simp [mem_outNbhd]
        simp_rw [hf_div]
        rw [← Finset.sum_filter, ← hout]
        unfold s outMass mass
        rw [Finset.mul_sum]
      calc ∑ i ∈ U, x i * s i = ∑ i ∈ U, ∑ j : V, f i j / z i :=
            Finset.sum_congr rfl fun i _ => hout_eq i
        _ = ∑ i ∈ U, ((∑ j ∈ U, f i j / z i) + ∑ j ∈ Uc, f i j / z i) :=
            Finset.sum_congr rfl fun i _ => by rw [← huniv, Finset.sum_union hdisj]
        _ = (∑ i ∈ U, ∑ j ∈ U, f i j / z i) + ∑ i ∈ U, ∑ j ∈ Uc, f i j / z i :=
            Finset.sum_add_distrib
    have hsplit : ∑ i ∈ U, x i * (t i - s i) = (∑ i ∈ U, x i * t i) - ∑ i ∈ U, x i * s i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Handle trivial cases `U = ∅` or `U = univ`, else `c > 0`
  change 0 ≤ ∑ i ∈ U, x i * (t i - s i) ∧ (U.Nonempty → U ≠ Finset.univ → 0 < ∑ i ∈ U, x i * (t i - s i))
  by_cases hUemp : U = ∅
  · refine ⟨by simp [hUemp], fun hne => (hne.ne_empty hUemp).elim⟩
  by_cases hUuniv : U = Finset.univ
  · refine ⟨by rw [hUuniv, sum_mul_inMass_sub_outMass_eq_zero], fun _ hne => (hne hUuniv).elim⟩
  have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUemp
  have hUcne : Uc.Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hUuniv (Finset.Subset.antisymm (Finset.subset_univ U) hsub)
  -- For `i ∈ Uc`, `0 < z i < c`, so `c > 0`!
  obtain ⟨u₀, hu₀⟩ := hUcne
  have hc_pos : 0 < c := by
    have hnot : ¬ (c ≤ z u₀) := by
      have := (Finset.mem_sdiff.1 hu₀).2
      simpa [U] using this
    linarith [hz_pos u₀]
  have hle_in : ∀ i ∈ Uc, ∀ j ∈ U, f i j / c ≤ f i j / z i := fun i hi j _ => by
    have hlt : z i < c := by
      have := (Finset.mem_sdiff.1 hi).2
      have hnot : ¬ (c ≤ z i) := by simpa [U] using this
      linarith
    exact div_le_div_of_nonneg_left (hf_nn i j) (hz_pos i) (le_of_lt hlt)
  have hle_out : ∀ i ∈ U, ∀ j ∈ Uc, f i j / z i ≤ f i j / c := fun i hi j _ => by
    have hge : c ≤ z i := (Finset.mem_filter.1 hi).2
    exact div_le_div_of_nonneg_left (hf_nn i j) hc_pos hge
  -- Strong connectivity gives an arc from `Uc` to `U`
  have hex_arc : ∃ i ∈ Uc, ∃ j ∈ U, D.adj i j := by
    obtain ⟨v₀, hv₀⟩ := hUne
    have hreach := hSC u₀ v₀
    have hex_step : ∀ a b : V, Relation.ReflTransGen D.adj a b → a ∈ Uc → b ∈ U →
        ∃ i ∈ Uc, ∃ j ∈ U, D.adj i j := by
      intro a b h
      induction h with
      | refl =>
        intro haUc haU
        exact ((Finset.mem_sdiff.1 haUc).2 haU).elim
      | @tail x₀ y₀ _ hxy ih =>
        intro haUc hyU
        by_cases hxU : x₀ ∈ U
        · exact ih haUc hxU
        · exact ⟨x₀, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxU⟩, y₀, hyU, hxy⟩
    exact hex_step u₀ v₀ hreach hu₀ hv₀
  obtain ⟨i₀, hi₀, j₀, hj₀, hadj₀⟩ := hex_arc
  have hf_pos₀ : 0 < f i₀ j₀ := by
    dsimp only [f]
    simp only [hadj₀, ↓reduceIte]
    exact mul_pos (div_pos (hπ_pos i₀) (hs_pos i₀)) (hx j₀)
  have hlt₀ : f i₀ j₀ / c < f i₀ j₀ / z i₀ := by
    have hlt_z : z i₀ < c := by
      have := (Finset.mem_sdiff.1 hi₀).2
      have hnot : ¬ (c ≤ z i₀) := by simpa [U] using this
      linarith
    exact div_lt_div_of_pos_left hf_pos₀ (hz_pos i₀) hlt_z
  have hstrict_in : (∑ i ∈ Uc, ∑ j ∈ U, f i j) / c < ∑ i ∈ Uc, ∑ j ∈ U, f i j / z i := by
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div]
    refine Finset.sum_lt_sum (fun i hi => Finset.sum_le_sum fun j hj => hle_in i hi j hj)
      ⟨i₀, hi₀, Finset.sum_lt_sum (fun j hj => hle_in i₀ hi₀ j hj) ⟨j₀, hj₀, hlt₀⟩⟩
  have hge_out : ∑ i ∈ U, ∑ j ∈ Uc, f i j / z i ≤ (∑ i ∈ U, ∑ j ∈ Uc, f i j) / c := by
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hle_out i hi j hj
  rw [hcut_bal] at hstrict_in
  have hpos_final : 0 < ∑ i ∈ U, x i * (t i - s i) := by linarith
  exact ⟨le_of_lt hpos_final, fun _ _ => hpos_final⟩

/-- **Monotone-`φ` Tilted Gap Inequality (Zero Girth Assumption):**
For EVERY nondecreasing `φ : ℝ → ℝ` (including signed functions before normalization!), on any
strongly connected finite digraph (`|V| ≥ 2`) with positive weights `x > 0` and stationary law `π`:
1. `0 ≤ ∑ i, x i * φ (z i) * (t i - s i)`.
2. If `φ` is strictly positive on `{z i}`, then `0 ≤ tiltedGap D x z φ`. -/
theorem monotone_tilt_gap_nonneg [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    {φ : ℝ → ℝ} (hφ : Monotone φ) :
    let z := dualPotential π x (outMass D x)
    (0 ≤ ∑ i : V, x i * φ (z i) * (inMass D x i - outMass D x i)) ∧
    ((∀ i : V, 0 < φ (z i)) → 0 ≤ tiltedGap D x z φ) := by
  dsimp only
  let z := dualPotential π x (outMass D x)
  let g : V → ℝ := fun i => inMass D x i - outMass D x i
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let S : Finset ℝ := Finset.univ.image z
  have hSne : S.Nonempty := Finset.univ_nonempty.image z
  set k : ℕ := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hSne
  let e : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  -- Telescoping decomposition of `φ (z i)` along the sorted distinct values `e 0 < e 1 < ... < e (k-1)`
  have htelescope : ∀ i : V, φ (z i) =
      φ (e ⟨0, hk_pos⟩) +
        ∑ r : Fin (k - 1),
          (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) *
            (if e ⟨r.val + 1, by omega⟩ ≤ z i then 1 else 0) := by
    intro i
    have hmem : z i ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    have hrange : z i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨m, hm⟩ := hrange
    rw [← hm]
    -- Prove by induction on `m.val` that the prefix sum telescopes
    have hsum_eq : ∀ n : ℕ, (hn : n < k) →
        ∑ r : Fin (k - 1),
          (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) *
            (if e ⟨r.val + 1, by omega⟩ ≤ e ⟨n, hn⟩ then (1 : ℝ) else 0) =
        φ (e ⟨n, hn⟩) - φ (e ⟨0, hk_pos⟩) := by
      intro n hn
      have hterm : ∀ r : Fin (k - 1),
          (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) *
            (if e ⟨r.val + 1, by omega⟩ ≤ e ⟨n, hn⟩ then (1 : ℝ) else 0) =
          if r.val < n then φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩) else 0 := by
        intro r
        have hiff : e ⟨r.val + 1, by omega⟩ ≤ e ⟨n, hn⟩ ↔ r.val < n := by
          rw [e.le_iff_le]
          change r.val + 1 ≤ n ↔ r.val < n
          omega
        by_cases hlt : r.val < n
        · simp only [hiff.mpr hlt, hlt, ↓reduceIte, mul_one]
        · simp only [mt hiff.mp hlt, hlt, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hsum_fin : ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) => r.val < n),
          (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) =
          ∑ r : Fin n, (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) := by
        refine Finset.sum_bij
          (fun r hr => ⟨r.val, by have := (Finset.mem_filter.1 hr).2; omega⟩) ?_ ?_ ?_
          (fun _ _ => rfl)
        · intro r _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
        · intro r _
          exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      rw [hsum_fin]
      clear hterm hsum_fin
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    have := hsum_eq m.val m.isLt
    have hfin : (⟨m.val, m.isLt⟩ : Fin k) = m := Fin.eta m m.isLt
    rw [hfin] at this
    linarith
  have hmain : 0 ≤ ∑ i : V, x i * φ (z i) * g i := by
    have hrew : ∀ i : V, x i * φ (z i) * g i =
        φ (e ⟨0, hk_pos⟩) * (x i * g i) +
        ∑ r : Fin (k - 1),
          (φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩)) *
            (if e ⟨r.val + 1, by omega⟩ ≤ z i then x i * g i else 0) := fun i => by
      rw [htelescope i]
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mul_inMass_sub_outMass_eq_zero, mul_zero, zero_add, Finset.sum_comm]
    refine Finset.sum_nonneg fun r _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have hdiff_nn : 0 ≤ φ (e ⟨r.val + 1, by omega⟩) - φ (e ⟨r.val, by omega⟩) := by
      have hle : e ⟨r.val, by omega⟩ ≤ e ⟨r.val + 1, by omega⟩ := by
        rw [e.le_iff_le]; change r.val ≤ r.val + 1; omega
      linarith [hφ hle]
    have hcut_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => e ⟨r.val + 1, by omega⟩ ≤ z i),
        x i * g i :=
      (upperLevelSet_flow_imbalance_nonneg hcard hSC hx hπ_pos hPπ (e ⟨r.val + 1, by omega⟩)).1
    exact mul_nonneg hdiff_nn hcut_nn
  refine ⟨hmain, fun hφ_pos => ?_⟩
  unfold tiltedGap
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hden_pos : 0 < ∑ i : V, x i * outMass D x i * φ (z i) :=
    Finset.sum_pos (fun i _ =>
      mul_pos (mul_pos (hx i) (Finset.sum_pos (fun u _ => hx u) (hO i))) (hφ_pos i))
      Finset.univ_nonempty
  exact div_nonneg hmain (le_of_lt hden_pos)

/-- **Row-Stochasticity of the Second Markov Chain `L = (I + q • A) diag(x)`:**
holds for arbitrary `q > 0` and any positive solution `(I + q • A) *ᵥ x = 1` (zero girth needed). -/
theorem secondMarkov_stochastic [Fintype V] [DecidableEq V] {D : Digraph V}
    {q : ℝ} (hq : 0 < q) {x : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1) :
    IsNonneg (secondMarkov D q x) ∧ secondMarkov D q x *ᵥ (fun _ => 1) = fun _ => 1 := by
  constructor
  · intro i j
    simp only [secondMarkov, Matrix.mul_diagonal, loadMatrix_apply]
    have hM : 0 ≤ (if i = j then (1 : ℝ) else 0) + q * (if D.adj i j then 1 else 0) := by
      split_ifs <;> linarith
    exact mul_nonneg hM (le_of_lt (hx j))
  · ext i
    calc (secondMarkov D q x *ᵥ (fun _ => 1)) i
        = (loadMatrix D q *ᵥ (Matrix.diagonal x *ᵥ (fun _ => 1))) i := by
            rw [secondMarkov, ← Matrix.mulVec_mulVec]
      _ = (loadMatrix D q *ᵥ x) i := by
            congr 1; ext j; simp [Matrix.mulVec_diagonal]
      _ = 1 := congrFun hload i

/-- **Exact Dual Load Identity:** `(I + q • A)ᵀ *ᵥ m = h`, where `m = dualProb π s` and
`h i = m i / x i`. Holds for arbitrary `q : ℝ` whenever `(I + q • A) *ᵥ x = 1`! -/
theorem loadMatrix_transpose_mulVec_dualProb [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    (loadMatrix D q)ᵀ *ᵥ m = h := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  ext i
  rw [loadMatrix_transpose_mulVec]
  have hbal := dualProb_balance hπ_pos hs_pos hPπ i
  have hm_eq : m i = h i * x i := (div_mul_cancel₀ (m i) (ne_of_gt (hx i))).symm
  have hin_eq : inMass D m i = h i * s i := by
    have h1 : x i * inMass D m i = h i * x i * s i := by
      rw [← hm_eq]; exact hbal.symm
    exact mul_left_cancel₀ (ne_of_gt (hx i)) (by linarith)
  have hrow : x i + q * s i = 1 := by
    have := congrFun hload i
    rwa [loadMatrix_mulVec] at this
  calc m i + q * inMass D m i = h i * x i + q * (h i * s i) := by rw [hm_eq, hin_eq]
    _ = h i * (x i + q * s i) := by ring
    _ = h i * 1 := by rw [hrow]
    _ = h i := mul_one _

/-- **Stationarity of the Dual Probability under the Second Chain:** `Lᵀ *ᵥ m = m`. -/
theorem secondMarkov_stationary [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    (secondMarkov D q x)ᵀ *ᵥ m = m := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hMt : (loadMatrix D q)ᵀ *ᵥ m = h :=
    loadMatrix_transpose_mulVec_dualProb hx hO hload hπ_pos hPπ
  ext i
  calc ((secondMarkov D q x)ᵀ *ᵥ m) i
      = ((Matrix.diagonal x * (loadMatrix D q)ᵀ) *ᵥ m) i := by
          rw [secondMarkov, Matrix.transpose_mul, Matrix.diagonal_transpose]
    _ = (Matrix.diagonal x *ᵥ ((loadMatrix D q)ᵀ *ᵥ m)) i := by rw [Matrix.mulVec_mulVec]
    _ = (Matrix.diagonal x *ᵥ h) i := by rw [hMt]
    _ = x i * h i := by simp [Matrix.mulVec_diagonal]
    _ = m i := mul_div_cancel₀ (m i) (ne_of_gt (hx i))

/-- **Stationary Quadratic Form Identity:** `C = mᵀ (I + q • A) m = ∑ i, x i * h i ^ 2`. -/
theorem stationaryQuad_eq_sum_mul_sq [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    stationaryQuad D q m = ∑ i : V, x i * (h i) ^ 2 := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hMt : (loadMatrix D q)ᵀ *ᵥ m = h :=
    loadMatrix_transpose_mulVec_dualProb hx hO hload hπ_pos hPπ
  calc stationaryQuad D q m
      = ∑ j : V, ((loadMatrix D q)ᵀ *ᵥ m) j * m j := by
          unfold stationaryQuad
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : V, h j * m j := Finset.sum_congr rfl fun j _ => by rw [congrFun hMt j]
    _ = ∑ j : V, x j * (h j) ^ 2 := Finset.sum_congr rfl fun j _ => by
          have hm : m j = h j * x j := (div_mul_cancel₀ (m j) (ne_of_gt (hx j))).symm
          rw [hm]; ring

/-- **Universal Normalized-Potential Bounds:** `0 < h i ≤ max 1 q` for arbitrary `q : ℝ`. -/
theorem normPotential_bounds [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) (i : V) :
    let s := outMass D x
    let h := normPotential π x s
    0 < h i ∧ h i ≤ max 1 q := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ k, 0 < s k := fun k => Finset.sum_pos (fun u _ => hx u) (hO k)
  have hm_pos : ∀ k, 0 < m k := fun k => dualProb_pos hπ_pos hs_pos k
  have hm_sum : ∑ k : V, m k = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hMt : (loadMatrix D q)ᵀ *ᵥ m = h :=
    loadMatrix_transpose_mulVec_dualProb hx hO hload hπ_pos hPπ
  refine ⟨div_pos (hm_pos i) (hx i), ?_⟩
  change h i ≤ max 1 q
  rw [← congrFun hMt i]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hle : ∀ j : V, loadMatrix D q j i * m j ≤ max 1 q * m j := fun j => by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (hm_pos j))
    rw [loadMatrix_apply]
    by_cases hji : j = i
    · subst hji
      simp [D.loopless j]
    · by_cases hadj : D.adj j i
      · simp [hji, hadj]
      · simp [hji, hadj, le_trans zero_le_one (le_max_left 1 q)]
  calc ∑ j : V, loadMatrix D q j i * m j
      ≤ ∑ j : V, max 1 q * m j := Finset.sum_le_sum fun j _ => hle j
    _ = max 1 q * ∑ j : V, m j := (Finset.mul_sum _ _ _).symm
    _ = max 1 q := by rw [hm_sum, mul_one]

/-- **Cauchy–Schwarz Total-Load Floor:** `1 ≤ (∑ i, x i) * C` for arbitrary `q > 0`. -/
theorem one_le_sigma_mul_stationaryQuad [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℝ} {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    1 ≤ (∑ i : V, x i) * stationaryQuad D q m := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ k, 0 < s k := fun k => Finset.sum_pos (fun u _ => hx u) (hO k)
  have hm_sum : ∑ k : V, m k = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hC : stationaryQuad D q m = ∑ i : V, x i * (h i) ^ 2 :=
    stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ
  rw [hC]
  have hnn : (0 : ℝ) ≤ ∑ i : V, ∑ j : V, x i * x j * (h i - h j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_of_lt (hx i)) (le_of_lt (hx j))) (sq_nonneg _)
  have hexp : ∑ i : V, ∑ j : V, x i * x j * (h i - h j) ^ 2 =
      2 * (∑ i : V, x i) * (∑ i : V, x i * (h i) ^ 2) - 2 := by
    have hterm : ∀ i j : V, x i * x j * (h i - h j) ^ 2 =
        (x i * (h i) ^ 2) * x j - 2 * (m i * m j) + x i * (x j * (h j) ^ 2) := fun i j => by
      have hmi : m i = x i * h i := by
        dsimp only [h, normPotential]; exact (mul_div_cancel₀ _ (ne_of_gt (hx i))).symm
      have hmj : m j = x j * h j := by
        dsimp only [h, normPotential]; exact (mul_div_cancel₀ _ (ne_of_gt (hx j))).symm
      rw [hmi, hmj]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hm_sum]
    ring
  linarith

/-- **Oriented `q = 3` Exact-Load Structural Identities:**
On any nontrivial strongly connected oriented digraph with `(I + 3 • A) *ᵥ x = 1`, `x > 0`, and
stationary probability `π`:
1. `r i - s i = (σ - 1) - (t i - s i)`;
2. `∑ i, x i * (r i - s i) = σ * (σ - 1)`;
3. `stationaryScore D x π = Λ * ((σ - 1) - ∑ i, m i * (t i - s i))`;
4. `incomingGap D x π = Λ * (∑ i, m i * (t i - s i))`;
5. `0 < x i < 1 / 3`, `2 / 9 < s i < 1 / 3`, and `0 < h i ≤ 3`. -/
theorem oriented_q3_exact_load_identities [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hOr : IsOriented D)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let t := inMass D x
    let r := nonMass D x
    let σ := ∑ i : V, x i
    let Λ := dualLambda π s
    let m := dualProb π s
    let h := normPotential π x s
    (∀ i : V, r i - s i = (σ - 1) - (t i - s i)) ∧
    (∑ i : V, x i * (r i - s i) = σ * (σ - 1)) ∧
    (stationaryScore D x π = Λ * ((σ - 1) - ∑ i : V, m i * (t i - s i))) ∧
    (incomingGap D x π = Λ * ∑ i : V, m i * (t i - s i)) ∧
    (∀ i : V, x i < 1 / 3 ∧ 2 / 9 < s i ∧ s i < 1 / 3 ∧ 0 < h i ∧ h i ≤ 3) := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let r := nonMass D x
  let σ := ∑ i : V, x i
  let Λ := dualLambda π s
  let m := dualProb π s
  let h := normPotential π x s
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hO, hI⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hΛ_pos : 0 < Λ := dualLambda_pos hπ_pos hs_pos
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hrow : ∀ i : V, x i + 3 * s i = 1 := fun i => by
    have := congrFun hload i
    rwa [loadMatrix_mulVec] at this
  have hr_eq : ∀ i : V, r i - s i = (σ - 1) - (t i - s i) := fun i => by
    have hpart := oriented_vertex_partition_sum hOr x i
    have hri := hrow i
    change σ = x i + s i + t i + r i at hpart
    linarith
  have hsum_r : ∑ i : V, x i * (r i - s i) = σ * (σ - 1) := by
    have hrew : ∀ i : V, x i * (r i - s i) = x i * (σ - 1) - x i * (t i - s i) := fun i => by
      rw [hr_eq i]; ring
    rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h0 : ∑ i : V, x i * (t i - s i) = 0 := sum_mul_inMass_sub_outMass_eq_zero D x
    rw [h0, sub_zero]
  have hJ : incomingGap D x π = Λ * ∑ i : V, m i * (t i - s i) := by
    unfold incomingGap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hΛ0 : dualLambda π (outMass D x) ≠ 0 := ne_of_gt hΛ_pos
    have hs0 : outMass D x i ≠ 0 := ne_of_gt (hs_pos i)
    dsimp only [Λ, m, dualProb, dualMeasure, s, t]
    field_simp [hΛ0, hs0]
  have hS : stationaryScore D x π = Λ * ((σ - 1) - ∑ i : V, m i * (t i - s i)) := by
    unfold stationaryScore
    have h1 : ∑ i : V, π i * ((r i - s i) / s i) =
        Λ * ∑ i : V, m i * (r i - s i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hΛ0 : dualLambda π (outMass D x) ≠ 0 := ne_of_gt hΛ_pos
      have hs0 : outMass D x i ≠ 0 := ne_of_gt (hs_pos i)
      dsimp only [Λ, m, dualProb, dualMeasure, s, r]
      field_simp [hΛ0, hs0]
    rw [h1]
    congr 1
    have hrew : ∀ i : V, m i * (r i - s i) = m i * (σ - 1) - m i * (t i - s i) := fun i => by
      rw [hr_eq i]; ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum, one_mul]
  have hbnds : ∀ i : V, x i < 1 / 3 ∧ 2 / 9 < s i ∧ s i < 1 / 3 ∧ 0 < h i ∧ h i ≤ 3 := by
    intro i
    obtain ⟨k, hk⟩ := hI i
    have hxi_le_sk : x i ≤ s k :=
      Finset.single_le_sum (fun u _ => le_of_lt (hx u)) (mem_outNbhd.2 (mem_inNbhd.1 hk))
    have hxk : x k + 3 * s k = 1 := hrow k
    have hxi_lt : x i < 1 / 3 := by linarith [hx k]
    have hxi_row : x i + 3 * s i = 1 := hrow i
    have hhb := normPotential_bounds hx hO hload hπ_pos hPπ i
    have hmax : max (1 : ℝ) 3 = 3 := by norm_num
    rw [hmax] at hhb
    exact ⟨hxi_lt, by linarith, by linarith [hx i], hhb.1, hhb.2⟩
  exact ⟨hr_eq, hsum_r, hS, hJ, hbnds⟩

end Pillar1MarkovAndTilts

/-! ## Section 2: Exact Exponent-2 Non-Edge SOS Identity, Finite Rearrangement, & Full `[0, 2]` Power-Window Criterion -/

section Pillar2QuadraticAndPowerWindow

variable {V : Type*}

/-- Power-`β` unnormalized score `U_β = ∑ i, x i * h i ^ β * (r i - s i)`. -/
noncomputable def powerScore [Fintype V] [DecidableEq V] (D : Digraph V)
    (x h : V → ℝ) (β : ℝ) : ℝ :=
  ∑ i : V, x i * (h i) ^ β * (nonMass D x i - outMass D x i)

/-- Unordered non-edge power-`β` energy
`E_{R, β} = (1 / 2) ∑_{i, j nonedge} x i * x j * (h i - h j) * (h i ^ (β - 1) - h j ^ (β - 1))`. -/
noncomputable def nonEdgeEnergy [Fintype V] (D : Digraph V)
    (x h : V → ℝ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if NonEdge D i j then
      x i * x j * (h i - h j) * ((h i) ^ (β - 1) - (h j) ^ (β - 1))
    else 0

/-- Exact stationary-step `β = 1` correction functional
`E = (1 / 3) * ∑ i, ∑ j, m i * L i j * ((h i)⁻¹ - 1) * (3 - 2 * h i - h j)`. -/
noncomputable def stationaryStepCorrection [Fintype V] [DecidableEq V] (D : Digraph V)
    (x m h : V → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ i : V, ∑ j : V,
    m i * secondMarkov D 3 x i j * ((h i)⁻¹ - 1) * (3 - 2 * h i - h j)

/-- **Directed-Edge Exponent-2 Identity (Zero Girth & Zero Load-Equation Assumption):**
For any finite digraph `D` on nonempty `V`, positive `x > 0`, and stationary law `π` of
`weightBiasedMarkov D x`, `∑ i, x i * h i ^ 2 * (t i - s i) = ∑_{i → j} x i * x j * (h i - h j) ^ 2`. -/
theorem exponent_two_directed_edge_identity [Fintype V] [Nonempty V] {D : Digraph V}
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let t := inMass D x
    let h := normPotential π x s
    ∑ i : V, x i * (h i) ^ 2 * (t i - s i) =
      ∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (h i - h j) ^ 2 else 0 := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_eq : ∀ i, m i = x i * h i := fun i =>
    (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
  -- Key arc-product identity: `∑_{i → j} m i * m j = ∑ j, x j * h j ^ 2 * s j`
  have harc_m : ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) =
      ∑ j : V, x j * (h j) ^ 2 * s j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    calc ∑ i : V, (if D.adj i j then m i * m j else 0)
        = ∑ i ∈ inNbhd D j, m i * m j := by rw [hin, Finset.sum_filter]
      _ = inMass D m j * m j := by unfold inMass mass; rw [← Finset.sum_mul]
      _ = (h j * s j) * m j := by
            have hbal : m j * s j = x j * inMass D m j := dualProb_balance hπ_pos hs_pos hPπ j
            have hin_eq : inMass D m j = h j * s j := by
              have h1 : x j * inMass D m j = x j * (h j * s j) := by
                rw [← hbal, hm_eq j]; ring
              exact mul_left_cancel₀ (ne_of_gt (hx j)) h1
            rw [hin_eq]
      _ = x j * (h j) ^ 2 * s j := by rw [hm_eq j]; ring
  have hterm : ∀ i j : V, (if D.adj i j then x i * x j * (h i - h j) ^ 2 else 0) =
      (if D.adj i j then x i * (h i) ^ 2 * x j else 0) -
      2 * (if D.adj i j then m i * m j else 0) +
      (if D.adj i j then x i * (x j * (h j) ^ 2) else 0) := fun i j => by
    split_ifs
    · rw [hm_eq i, hm_eq j]; ring
    · ring
  change ∑ i : V, x i * (h i) ^ 2 * (t i - s i) =
      ∑ i : V, ∑ j : V, if D.adj i j then x i * x j * (h i - h j) ^ 2 else 0
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : V, ∑ j : V, (if D.adj i j then x i * (h i) ^ 2 * x j else 0) =
      ∑ i : V, x i * (h i) ^ 2 * s i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    rw [← Finset.sum_filter, ← hout, ← Finset.mul_sum]; rfl
  have h3 : ∑ i : V, ∑ j : V, (if D.adj i j then x i * (x j * (h j) ^ 2) else 0) =
      ∑ j : V, x j * (h j) ^ 2 * t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    rw [← Finset.sum_filter, ← hin, ← Finset.sum_mul]
    unfold t inMass mass; ring
  rw [h1, harc_m, h3]
  have hlhs : ∑ i : V, x i * (h i) ^ 2 * (t i - s i) =
      (∑ i : V, x i * (h i) ^ 2 * t i) - ∑ i : V, x i * (h i) ^ 2 * s i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Oriented Probability Square Decomposition:**
For any oriented digraph `D` and `m : V → ℝ` with `∑ i, m i = 1`,
`1 = ∑ i, m i ^ 2 + 2 * ∑_{i → j} m i * m j + ∑_{i, j nonedge} m i * m j`. -/
theorem oriented_prob_sq_decomp [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) {m : V → ℝ} (hm_sum : ∑ i : V, m i = 1) :
    (1 : ℝ) =
      (∑ i : V, (m i) ^ 2) +
      2 * (∑ i : V, ∑ j : V, if D.adj i j then m i * m j else 0) +
      (∑ i : V, ∑ j : V, if NonEdge D i j then m i * m j else 0) := by
  have h1 : (1 : ℝ) = ∑ i : V, ∑ j : V, m i * m j := by
    have : (∑ i : V, m i) * (∑ j : V, m j) = 1 := by rw [hm_sum, mul_one]
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hpart : ∀ i j : V, m i * m j =
      (if i = j then (m i) ^ 2 else 0) +
      (if D.adj i j then m i * m j else 0) +
      (if D.adj j i then m i * m j else 0) +
      (if NonEdge D i j then m i * m j else 0) := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [D.loopless i, NonEdge, sq]
    · by_cases h1 : D.adj i j
      · have h2 : ¬ D.adj j i := hOr i j h1
        have h3 : ¬ NonEdge D i j := fun h => h.2.1 h1
        simp [hij, h1, h2, h3]
      · by_cases h2 : D.adj j i
        · have h3 : ¬ NonEdge D i j := fun h => h.2.2 h2
          simp [hij, h1, h2, h3]
        · have h3 : NonEdge D i j := ⟨hij, h1, h2⟩
          simp [hij, h1, h2, h3]
  have hrev : ∑ i : V, ∑ j : V, (if D.adj j i then m i * m j else 0) =
      ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs <;> ring
  have hdiag : ∑ i : V, ∑ j : V, (if i = j then (m i) ^ 2 else 0) = ∑ i : V, (m i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq Finset.univ i]; simp
  rw [h1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpart i j]
  simp_rw [Finset.sum_add_distrib]
  rw [hdiag, hrev]
  ring

/-- Expansion of `stationaryQuad D q m = ∑ i, m i ^ 2 + q * ∑_{i → j} m i * m j` for arbitrary `q : ℝ`. -/
theorem stationaryQuad_eq_sq_add_q_mul_arc [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℝ)
    (m : V → ℝ) :
    stationaryQuad D q m =
      (∑ i : V, (m i) ^ 2) + q * ∑ i : V, ∑ j : V, if D.adj i j then m i * m j else 0 := by
  unfold stationaryQuad
  have hsplit : ∀ i j : V, m i * loadMatrix D q i j * m j =
      (if i = j then (m i) ^ 2 else 0) + q * (if D.adj i j then m i * m j else 0) := fun i j => by
    rw [loadMatrix_apply]
    split_ifs with h1 h2
    · subst h1; exact (D.loopless i h2).elim
    · subst h1; ring
    · ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq Finset.univ i]
  simp

/-- **General-`q` Quadratic Identity for Oriented Digraphs:**
For EVERY real parameter `q : ℝ`, oriented digraph `D`, and vector `m : V → ℝ` with `∑ i, m i = 1`,
`mᵀ (I + q • A) m = q / 2 + (1 - q / 2) * ∑ i, (m i) ^ 2 - (q / 2) * ∑_{nonedge} m i * m j`. -/
theorem stationaryQuad_oriented_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (q : ℝ) {m : V → ℝ} (hm_sum : ∑ i : V, m i = 1) :
    stationaryQuad D q m =
      q / 2 + (1 - q / 2) * (∑ i : V, (m i) ^ 2) -
      (q / 2) * (∑ i : V, ∑ j : V, if NonEdge D i j then m i * m j else 0) := by
  have hC := stationaryQuad_eq_sq_add_q_mul_arc D q m
  have hone := oriented_prob_sq_decomp hOr hm_sum
  linear_combination hC - (q / 2) * hone

/-- **Quadratic Decomposition for Oriented Digraphs (`q = 3` Specialization):**
`C - 1 = (∑_{i → j} m i * m j) - (∑_{i, j nonedge} m i * m j)` whenever `D` is oriented and
`∑ i, m i = 1`. -/
theorem stationaryQuad_sub_one_eq_arc_sub_nonEdge [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) {m : V → ℝ} (hm_sum : ∑ i : V, m i = 1) :
    stationaryQuad D 3 m - 1 =
      (∑ i : V, ∑ j : V, if D.adj i j then m i * m j else 0) -
      (∑ i : V, ∑ j : V, if NonEdge D i j then m i * m j else 0) := by
  linarith [stationaryQuad_oriented_eq hOr 3 hm_sum, oriented_prob_sq_decomp hOr hm_sum]

/-- **Exact Exponent-2 Non-Edge SOS Identity:**
On any oriented digraph with positive `x`, stationary law `π`, and `m = dualProb π s`,
`U_2 = 1 - C + (1 / 2) * ∑_{i, j nonedge} x i * x j * (h i - h j) ^ 2`. -/
theorem exponent_two_nonedge_sos [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    powerScore D x h 2 =
      1 - stationaryQuad D 3 m +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0 := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hm_eq : ∀ i, m i = x i * h i := fun i =>
    (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
  have hq := stationaryQuad_sub_one_eq_arc_sub_nonEdge hOr hm_sum
  -- Expand the non-edge sum of squares
  have hne_expand : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      (if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0) =
      (∑ i : V, x i * (h i) ^ 2 * nonMass D x i) -
      ∑ i : V, ∑ j : V, if NonEdge D i j then m i * m j else 0 := by
    have hterm : ∀ i j : V, (if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0) =
        (if NonEdge D i j then x i * (h i) ^ 2 * x j else 0) -
        2 * (if NonEdge D i j then m i * m j else 0) +
        (if NonEdge D i j then x j * (h j) ^ 2 * x i else 0) := fun i j => by
      split_ifs
      · rw [hm_eq i, hm_eq j]; ring
      · ring
    have hsym : ∑ i : V, ∑ j : V, (if NonEdge D i j then x j * (h j) ^ 2 * x i else 0) =
        ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ 2 * x j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hne : NonEdge D i j
        · simp only [nonEdge_symm.1 hne, hne, ↓reduceIte]
        · simp only [mt nonEdge_symm.2 hne, hne, ↓reduceIte]
    have hr_sum : ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ 2 * x j else 0) =
        ∑ i : V, x i * (h i) ^ 2 * nonMass D x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : nonNbhd D i = Finset.univ.filter fun j => NonEdge D i j := by
        ext j; simp [mem_nonNbhd]
      rw [← Finset.sum_filter, ← hfilt, ← Finset.mul_sum]; rfl
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsym, hr_sum]
    ring
  -- Arc product `∑_{i → j} m i * m j = ∑ j, x j * h j ^ 2 * s j`
  have harc_m : ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) =
      ∑ j : V, x j * (h j) ^ 2 * s j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    calc ∑ i : V, (if D.adj i j then m i * m j else 0)
        = ∑ i ∈ inNbhd D j, m i * m j := by rw [hin, Finset.sum_filter]
      _ = inMass D m j * m j := by unfold inMass mass; rw [← Finset.sum_mul]
      _ = (h j * s j) * m j := by
            have hbal : m j * s j = x j * inMass D m j := dualProb_balance hπ_pos hs_pos hPπ j
            have hin_eq : inMass D m j = h j * s j := by
              have h1 : x j * inMass D m j = x j * (h j * s j) := by
                rw [← hbal, hm_eq j]; ring
              exact mul_left_cancel₀ (ne_of_gt (hx j)) h1
            rw [hin_eq]
      _ = x j * (h j) ^ 2 * s j := by rw [hm_eq j]; ring
  have hpow2 : powerScore D x h 2 =
      (∑ i : V, x i * (h i) ^ 2 * nonMass D x i) - ∑ i : V, x i * (h i) ^ 2 * s i := by
    unfold powerScore
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [show (h i) ^ (2 : ℝ) = (h i) ^ (2 : ℕ) from Real.rpow_two (h i)]
      ring
  linarith

/-- **Exact Stationary-Step `β`-Identity:**
For EVERY real `β : ℝ`, on any oriented digraph with `(I + 3 • A) *ᵥ x = 1`, `x > 0`, and
stationary probability `π`:
`U_β = E_{R, β} + (1 / 3) * ∑ i, ∑ j, m i * L i j * h i ^ (-(2 - β)) * (3 - 2 * h i - h j)`. -/
theorem stationary_step_beta_identity [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) (β : ℝ) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    let L := secondMarkov D 3 x
    powerScore D x h β =
      nonEdgeEnergy D x h β +
        (1 / 3 : ℝ) * ∑ i : V, ∑ j : V,
          m i * L i j * (h i) ^ (-(2 - β)) * (3 - 2 * h i - h j) := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let L := secondMarkov D 3 x
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hh_pos : ∀ i, 0 < h i := fun i => div_pos (hm_pos i) (hx i)
  have hm_eq : ∀ i, m i = x i * h i := fun i =>
    (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
  have hrow : ∀ i, x i + 3 * s i = 1 := fun i => by
    have := congrFun hload i; rwa [loadMatrix_mulVec] at this
  have hL_row : ∀ i, ∑ j : V, L i j = 1 := fun i => by
    have h1 := (secondMarkov_stochastic (by norm_num : (0 : ℝ) < 3) hx hload).2
    have hi := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct, mul_one] using hi
  -- Expand `nonEdgeEnergy D x h β`
  have hE : nonEdgeEnergy D x h β =
      (∑ i : V, x i * (h i) ^ β * nonMass D x i) -
      ∑ i : V, x i * (h i) ^ (β - 1) * nonMass D m i := by
    unfold nonEdgeEnergy
    have hterm : ∀ i j : V,
        (if NonEdge D i j then x i * x j * (h i - h j) * ((h i) ^ (β - 1) - (h j) ^ (β - 1)) else 0) =
        (if NonEdge D i j then x i * (h i) ^ β * x j else 0) -
        (if NonEdge D i j then x i * (h i) ^ (β - 1) * m j else 0) -
        (if NonEdge D i j then x j * (h j) ^ (β - 1) * m i else 0) +
        (if NonEdge D i j then x j * (h j) ^ β * x i else 0) := fun i j => by
      split_ifs
      · have hpi : h i * (h i) ^ (β - 1) = (h i) ^ β := by
          calc h i * (h i) ^ (β - 1) = (h i) ^ (1 : ℝ) * (h i) ^ (β - 1) := by rw [Real.rpow_one]
            _ = (h i) ^ (1 + (β - 1)) := (Real.rpow_add (hh_pos i) 1 (β - 1)).symm
            _ = (h i) ^ β := by congr 1; ring
        have hpj : h j * (h j) ^ (β - 1) = (h j) ^ β := by
          calc h j * (h j) ^ (β - 1) = (h j) ^ (1 : ℝ) * (h j) ^ (β - 1) := by rw [Real.rpow_one]
            _ = (h j) ^ (1 + (β - 1)) := (Real.rpow_add (hh_pos j) 1 (β - 1)).symm
            _ = (h j) ^ β := by congr 1; ring
        rw [hm_eq i, hm_eq j]
        calc x i * x j * (h i - h j) * ((h i) ^ (β - 1) - (h j) ^ (β - 1))
            = x i * (h i * (h i) ^ (β - 1)) * x j - x i * (h i) ^ (β - 1) * (x j * h j) -
              x j * (h j) ^ (β - 1) * (x i * h i) + x j * (h j * (h j) ^ (β - 1)) * x i := by ring
          _ = x i * (h i) ^ β * x j - x i * (h i) ^ (β - 1) * (x j * h j) -
              x j * (h j) ^ (β - 1) * (x i * h i) + x j * (h j) ^ β * x i := by rw [hpi, hpj]
      · ring
    have hsym1 : ∑ i : V, ∑ j : V, (if NonEdge D i j then x j * (h j) ^ β * x i else 0) =
        ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ β * x j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hne : NonEdge D i j
        · simp only [nonEdge_symm.1 hne, hne, ↓reduceIte]
        · simp only [mt nonEdge_symm.2 hne, hne, ↓reduceIte]
    have hsym2 : ∑ i : V, ∑ j : V, (if NonEdge D i j then x j * (h j) ^ (β - 1) * m i else 0) =
        ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ (β - 1) * m j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hne : NonEdge D i j
        · simp only [nonEdge_symm.1 hne, hne, ↓reduceIte]
        · simp only [mt nonEdge_symm.2 hne, hne, ↓reduceIte]
    have hr1 : ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ β * x j else 0) =
        ∑ i : V, x i * (h i) ^ β * nonMass D x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : nonNbhd D i = Finset.univ.filter fun j => NonEdge D i j := by
        ext j; simp [mem_nonNbhd]
      rw [← Finset.sum_filter, ← hfilt, ← Finset.mul_sum]; rfl
    have hr2 : ∑ i : V, ∑ j : V, (if NonEdge D i j then x i * (h i) ^ (β - 1) * m j else 0) =
        ∑ i : V, x i * (h i) ^ (β - 1) * nonMass D m i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : nonNbhd D i = Finset.univ.filter fun j => NonEdge D i j := by
        ext j; simp [mem_nonNbhd]
      rw [← Finset.sum_filter, ← hfilt, ← Finset.mul_sum]; rfl
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsym1, hsym2, hr1, hr2]
    ring
  -- Rowwise identity for the `L`-step sum
  have hstep : ∀ i : V,
      (1 / 3 : ℝ) * ∑ j : V, m i * L i j * (h i) ^ (-(2 - β)) * (3 - 2 * h i - h j) =
      x i * (h i) ^ (β - 1) * (nonMass D m i - h i * s i) := by
    intro i
    have hcoeff : m i * (h i) ^ (-(2 - β)) = x i * (h i) ^ (β - 1) := by
      rw [hm_eq i, mul_assoc]
      congr 1
      calc h i * (h i) ^ (-(2 - β))
          = (h i) ^ (1 : ℝ) * (h i) ^ (-(2 - β)) := by rw [Real.rpow_one]
        _ = (h i) ^ (1 + -(2 - β)) := (Real.rpow_add (hh_pos i) 1 (-(2 - β))).symm
        _ = (h i) ^ (β - 1) := by congr 1; ring
    have hLh : ∑ j : V, L i j * h j = m i + 3 * outMass D m i := by
      have hterm : ∀ j : V, L i j * h j = loadMatrix D 3 i j * m j := fun j => by
        dsimp only [L, secondMarkov]
        rw [Matrix.mul_diagonal, mul_assoc, ← hm_eq j]
      simp_rw [hterm]
      have hmv := loadMatrix_mulVec D 3 m i
      simpa [Matrix.mulVec, dotProduct] using hmv
    have hsum_j : ∑ j : V, L i j * (3 - 2 * h i - h j) =
        3 - 2 * h i - (m i + 3 * outMass D m i) := by
      have hsplit : ∀ j : V, L i j * (3 - 2 * h i - h j) =
          (3 - 2 * h i) * L i j - L i j * h j := fun j => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hL_row i, hLh]
      ring
    have hpart_m := oriented_vertex_partition_sum hOr m i
    have hbal : m i * s i = x i * inMass D m i := dualProb_balance hπ_pos hs_pos hPπ i
    have hin_m : inMass D m i = h i * s i := by
      have h1 : x i * inMass D m i = x i * (h i * s i) := by rw [← hbal, hm_eq i]; ring
      exact mul_left_cancel₀ (ne_of_gt (hx i)) h1
    have h2h : h i = m i + 3 * (h i * s i) := by
      calc h i = h i * (x i + 3 * s i) := by rw [hrow i, mul_one]
        _ = m i + 3 * (h i * s i) := by rw [hm_eq i]; ring
    have hnon_m : nonMass D m i - h i * s i = (1 / 3 : ℝ) * (3 - 2 * h i - (m i + 3 * outMass D m i)) := by
      change ∑ k : V, m k = m i + outMass D m i + inMass D m i + nonMass D m i at hpart_m
      rw [hm_sum, hin_m] at hpart_m
      linarith
    calc (1 / 3 : ℝ) * ∑ j : V, m i * L i j * (h i) ^ (-(2 - β)) * (3 - 2 * h i - h j)
        = (1 / 3 : ℝ) * ∑ j : V, (m i * (h i) ^ (-(2 - β))) * (L i j * (3 - 2 * h i - h j)) := by
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (m i * (h i) ^ (-(2 - β))) * ((1 / 3 : ℝ) * ∑ j : V, L i j * (3 - 2 * h i - h j)) := by
            rw [← Finset.mul_sum]; ring
      _ = x i * (h i) ^ (β - 1) * (nonMass D m i - h i * s i) := by
            rw [hcoeff, hsum_j, hnon_m]
  change powerScore D x h β = nonEdgeEnergy D x h β +
      (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, m i * L i j * (h i) ^ (-(2 - β)) * (3 - 2 * h i - h j)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hstep i, hE]
  unfold powerScore
  have hsub : ∀ i : V, x i * (h i) ^ β * (nonMass D x i - s i) =
      x i * (h i) ^ β * nonMass D x i - x i * (h i) ^ (β - 1) * (h i * s i) := fun i => by
    have hp : (h i) ^ (β - 1) * h i = (h i) ^ β := by
      calc (h i) ^ (β - 1) * h i = (h i) ^ (β - 1) * (h i) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (h i) ^ ((β - 1) + 1) := (Real.rpow_add (hh_pos i) (β - 1) 1).symm
        _ = (h i) ^ β := by congr 1; ring
    calc x i * (h i) ^ β * (nonMass D x i - s i)
        = x i * (h i) ^ β * nonMass D x i - x i * (h i) ^ β * s i := by ring
      _ = x i * (h i) ^ β * nonMass D x i - x i * ((h i) ^ (β - 1) * h i) * s i := by rw [hp]
      _ = x i * (h i) ^ β * nonMass D x i - x i * (h i) ^ (β - 1) * (h i * s i) := by ring
  have hsum_rhs : ∑ i : V, x i * (h i) ^ (β - 1) * (nonMass D m i - h i * s i) =
      (∑ i : V, x i * (h i) ^ (β - 1) * nonMass D m i) -
      ∑ i : V, x i * (h i) ^ (β - 1) * (h i * s i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hsub i, Finset.sum_sub_distrib, hsum_rhs]
  ring

/-- **Exact `β = 1` Decomposition:**
`stationaryScore D x π / dualLambda π s = 1 - stationaryQuad D 3 m + stationaryStepCorrection D x m h`. -/
theorem stationary_score_eq_one_sub_quad_add_correction [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    stationaryScore D x π / dualLambda π s =
      1 - stationaryQuad D 3 m + stationaryStepCorrection D x m h := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let L := secondMarkov D 3 x
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hΛ_pos : 0 < dualLambda π s := dualLambda_pos hπ_pos hs_pos
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hm_eq : ∀ i, m i = x i * h i := fun i =>
    (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
  have hid := stationary_step_beta_identity hOr hx hO hload hπ_pos hPπ 1
  -- `powerScore D x h 1 = stationaryScore D x π / dualLambda π s`
  have hU1 : powerScore D x h 1 = stationaryScore D x π / dualLambda π s := by
    unfold powerScore stationaryScore
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_one]
    have hΛ0 : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
    have hs0 : s i ≠ 0 := ne_of_gt (hs_pos i)
    have hmi : x i * h i = m i := (hm_eq i).symm
    rw [hmi]
    dsimp only [m, dualProb, dualMeasure, s]
    field_simp [hΛ0, hs0]
  -- `nonEdgeEnergy D x h 1 = 0`
  have hE1 : nonEdgeEnergy D x h 1 = 0 := by
    unfold nonEdgeEnergy
    simp [sub_self]
  -- Constant term `(1/3) * ∑ i, ∑ j, m i * L i j * (3 - 2 h i - h j) = 1 - C`
  have hL_row : ∀ i, ∑ j : V, L i j = 1 := fun i => by
    have h1 := (secondMarkov_stochastic (by norm_num : (0 : ℝ) < 3) hx hload).2
    have hi := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct, mul_one] using hi
  have hL_stat : Lᵀ *ᵥ m = m := secondMarkov_stationary hx hO hload hπ_pos hPπ
  have hC : stationaryQuad D 3 m = ∑ i : V, m i * h i := by
    rw [stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ]
    refine Finset.sum_congr rfl fun i _ => by rw [hm_eq i]; ring
  have hconst : (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, m i * L i j * (3 - 2 * h i - h j) =
      1 - stationaryQuad D 3 m := by
    have hsplit : ∀ i j : V, m i * L i j * (3 - 2 * h i - h j) =
        (3 * m i - 2 * (m i * h i)) * L i j - (m i * L i j) * h j := fun i j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, (3 * m i - 2 * (m i * h i)) * L i j =
        3 - 2 * stationaryQuad D 3 m := by
      have hr : ∀ i : V, ∑ j : V, (3 * m i - 2 * (m i * h i)) * L i j =
          3 * m i - 2 * (m i * h i) := fun i => by
        rw [← Finset.mul_sum, hL_row i, mul_one]
      simp_rw [hr, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, hC]
      ring
    have h2 : ∑ i : V, ∑ j : V, (m i * L i j) * h j = stationaryQuad D 3 m := by
      rw [Finset.sum_comm, hC]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hj := congrFun hL_stat j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      have hcomm : ∑ i : V, m i * L i j = ∑ i : V, L i j * m i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, hj]
    rw [h1, h2]
    ring
  rw [← hU1, hid, hE1, zero_add, ← hconst]
  unfold stationaryStepCorrection
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrpow : (h i) ^ (-(2 - (1 : ℝ))) = (h i)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  rw [hrpow]
  ring

/-- **Symmetric Pairing Inequality:** for all `0 < a, b ≤ 3` and `0 ≤ γ ≤ 1`,
`(a ^ (-γ) - 1) * (3 - 2 * a - b) + (b ^ (-γ) - 1) * (3 - 2 * b - a) ≥ 0`. -/
theorem symmetric_pairing_inequality {a b γ : ℝ}
    (ha0 : 0 < a) (ha3 : a ≤ 3) (hb0 : 0 < b) (hb3 : b ≤ 3)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ (a ^ (-γ) - 1) * (3 - 2 * a - b) + (b ^ (-γ) - 1) * (3 - 2 * b - a) := by
  -- Bernoulli / weighted AM-GM: `z ^ γ ≤ 1 + γ * (z - 1)` for `z > 0, γ ∈ [0, 1]`
  have hbern : ∀ z : ℝ, 0 < z → z ^ γ ≤ 1 + γ * (z - 1) := fun z hz => by
    have h := Real.geom_mean_le_arith_mean2_weighted hγ0 (by linarith : 0 ≤ 1 - γ)
      (le_of_lt hz) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at h
    linarith
  have hcase : ∀ x y : ℝ, 0 < x → x ≤ 1 → 1 ≤ y → y ≤ 3 →
      0 ≤ (x ^ (-γ) - 1) * (3 - 2 * x - y) + (y ^ (-γ) - 1) * (3 - 2 * y - x) := by
    intro x y hx0 hx1 hy1 hy3
    rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
    · simp
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · simp only [Real.one_rpow, sub_self, zero_mul, zero_add]
      have hy_rpow : y ^ (-γ) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hy1 hγ0)
      nlinarith
    rcases eq_or_lt_of_le hy1 with rfl | hy_gt1
    · simp only [Real.one_rpow, sub_self, zero_mul, add_zero]
      have hx_rpow : 1 ≤ x ^ (-γ) := by
        rw [Real.rpow_neg (le_of_lt hx0)]
        have hle1 : x ^ γ ≤ 1 := Real.rpow_le_one (le_of_lt hx0) (le_of_lt hx_lt1) hγ0
        exact one_le_inv₀ (Real.rpow_pos_of_pos hx0 γ) |>.mpr hle1
      nlinarith
    -- Now `0 < x < 1 < y ≤ 3`, `0 < γ ≤ 1`. Put `r = 1 - x`, `t = y - 1`.
    set r : ℝ := 1 - x
    set t : ℝ := y - 1
    set A : ℝ := x ^ (-γ) - 1
    set B : ℝ := 1 - y ^ (-γ)
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by linarith
    have ht0 : 0 < t := by linarith
    have ht2 : t ≤ 2 := by linarith
    have hA_pos : 0 < A := by
      have hlt : x ^ γ < 1 := Real.rpow_lt_one (le_of_lt hx0) hx_lt1 hγ_pos
      have hgt : 1 < (x ^ γ)⁻¹ := one_lt_inv₀ (Real.rpow_pos_of_pos hx0 γ) |>.mpr hlt
      dsimp only [A]
      rw [Real.rpow_neg (le_of_lt hx0)]
      linarith
    have hB_pos : 0 < B := by
      have hgt : 1 < y ^ γ := Real.one_lt_rpow hy_gt1 hγ_pos
      have hlt : (y ^ γ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      dsimp only [B]
      rw [Real.rpow_neg (by linarith)]
      linarith
    have hrew : (x ^ (-γ) - 1) * (3 - 2 * x - y) + (y ^ (-γ) - 1) * (3 - 2 * y - x) =
        A * (2 * r - t) + B * (2 * t - r) := by
      dsimp only [A, B, r, t]; ring
    rw [hrew]
    by_cases h1 : 0 ≤ 2 * r - t ∧ 0 ≤ 2 * t - r
    · exact add_nonneg (mul_nonneg (le_of_lt hA_pos) h1.1) (mul_nonneg (le_of_lt hB_pos) h1.2)
    by_cases h2 : 2 * t < r
    · -- `r > 2t`: then `x * y = (1 - r)(1 + t) < 1`, so `x^(-γ) * y^(-γ) > 1`, hence `A > B`!
      have hxy_lt1 : x * y < 1 := by
        have : x * y = 1 - (r - t) - r * t := by dsimp only [r, t]; ring
        nlinarith
      have hprod_gt1 : 1 < x ^ (-γ) * y ^ (-γ) := by
        rw [← Real.mul_rpow (le_of_lt hx0) (by linarith), Real.rpow_neg (mul_nonneg (le_of_lt hx0) (by linarith))]
        exact one_lt_inv₀ (Real.rpow_pos_of_pos (mul_pos hx0 (by linarith)) γ) |>.mpr
          (Real.rpow_lt_one (mul_nonneg (le_of_lt hx0) (by linarith)) hxy_lt1 hγ_pos)
      have hAB : B ≤ A := by
        set u : ℝ := x ^ (-γ)
        set v : ℝ := y ^ (-γ)
        have hu : 0 < u := Real.rpow_pos_of_pos hx0 (-γ)
        have hv : 0 < v := Real.rpow_pos_of_pos (by linarith) (-γ)
        have hsq : (u + v) ^ 2 > 4 := by nlinarith [sq_nonneg (u - v)]
        have huv2 : 2 < u + v := by nlinarith
        dsimp only [A, B]; linarith
      nlinarith
    · -- Remaining case: `2 * r < t` (since `¬ (0 ≤ 2r - t ∧ 0 ≤ 2t - r)` and `¬ (2t < r)`).
      have h3 : 2 * r < t := by
        by_contra hle
        exact h1 ⟨by linarith, by linarith⟩
      -- Secant comparison via Bernoulli: `A * (1 - y⁻¹) ≤ (x⁻¹ - 1) * B`
      have hA_le : A ≤ γ * (x⁻¹ - 1) := by
        have hb := hbern x⁻¹ (inv_pos.mpr hx0)
        rw [Real.inv_rpow (le_of_lt hx0), ← Real.rpow_neg (le_of_lt hx0)] at hb
        dsimp only [A]; linarith
      have hB_ge : γ * (1 - y⁻¹) ≤ B := by
        have hb := hbern y⁻¹ (inv_pos.mpr (by linarith))
        rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)] at hb
        dsimp only [B]; linarith
      have hratio : A * (1 - y⁻¹) ≤ (x⁻¹ - 1) * B := by
        have h1y : 0 < 1 - y⁻¹ := by
          have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy_gt1
          linarith
        have hx1' : 0 < x⁻¹ - 1 := by
          have : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx_lt1
          linarith
        calc A * (1 - y⁻¹) ≤ (γ * (x⁻¹ - 1)) * (1 - y⁻¹) :=
              mul_le_mul_of_nonneg_right hA_le (le_of_lt h1y)
          _ = (x⁻¹ - 1) * (γ * (1 - y⁻¹)) := by ring
          _ ≤ (x⁻¹ - 1) * B := mul_le_mul_of_nonneg_left hB_ge (le_of_lt hx1')
      -- Verify `γ = 1` polynomial: `2r^2 + (3r^2 - 2r)t + (2 - 3r)t^2 ≥ 0`
      have hpoly : 0 ≤ 2 * r ^ 2 + (3 * r ^ 2 - 2 * r) * t + (2 - 3 * r) * t ^ 2 := by
        by_cases hr23 : r ≤ 2 / 3
        · have h23 : 0 ≤ 2 - 3 * r := by linarith
          rcases eq_or_lt_of_le h23 with h0 | hpos
          · have hr_eq : r = 2 / 3 := by linarith
            have hval : 2 * r ^ 2 + (3 * r ^ 2 - 2 * r) * t + (2 - 3 * r) * t ^ 2 = 8 / 9 := by
              rw [hr_eq]; ring
            linarith
          · have hid : 4 * (2 - 3 * r) * (2 * r ^ 2 + (3 * r ^ 2 - 2 * r) * t + (2 - 3 * r) * t ^ 2) =
                (2 * (2 - 3 * r) * t + (3 * r ^ 2 - 2 * r)) ^ 2 + 3 * r ^ 2 * (2 - 3 * r) * (r + 2) := by ring
            have hrhs : 0 ≤ (2 * (2 - 3 * r) * t + (3 * r ^ 2 - 2 * r)) ^ 2 +
                3 * r ^ 2 * (2 - 3 * r) * (r + 2) := by positivity
            nlinarith
        · have hid : 2 * (2 * r ^ 2 + (3 * r ^ 2 - 2 * r) * t + (2 - 3 * r) * t ^ 2) =
              (2 - t) * (2 * r ^ 2) + t * (8 * (1 - r) ^ 2) + 2 * (3 * r - 2) * t * (2 - t) := by ring
          have hrhs : 0 ≤ (2 - t) * (2 * r ^ 2) + t * (8 * (1 - r) ^ 2) +
              2 * (3 * r - 2) * t * (2 - t) := by
            have h1' : 0 ≤ 2 - t := by linarith
            have h2' : 0 ≤ 3 * r - 2 := by linarith
            positivity
          linarith
      -- Rewrite `hpoly` in terms of `x⁻¹ - 1` and `1 - y⁻¹`
      have hxy_pos : 0 < x * y := mul_pos hx0 (by linarith)
      have hgamma1 : 0 ≤ (x⁻¹ - 1) * (2 * r - t) + (1 - y⁻¹) * (2 * t - r) := by
        have hmul_eq : (x * y) * ((x⁻¹ - 1) * (2 * r - t) + (1 - y⁻¹) * (2 * t - r)) =
            2 * r ^ 2 + (3 * r ^ 2 - 2 * r) * t + (2 - 3 * r) * t ^ 2 := by
          have hxne : x ≠ 0 := ne_of_gt hx0
          have hyne : y ≠ 0 := ne_of_gt (by linarith)
          dsimp only [r, t]
          field_simp [hxne, hyne]
          ring
        nlinarith
      have h1y_pos : 0 < 1 - y⁻¹ := by
        have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy_gt1
        linarith
      have hstep1 : A * (t - 2 * r) * (1 - y⁻¹) ≤ (x⁻¹ - 1) * (t - 2 * r) * B := by
        calc A * (t - 2 * r) * (1 - y⁻¹)
            = (A * (1 - y⁻¹)) * (t - 2 * r) := by ring
          _ ≤ ((x⁻¹ - 1) * B) * (t - 2 * r) := mul_le_mul_of_nonneg_right hratio (by linarith)
          _ = (x⁻¹ - 1) * (t - 2 * r) * B := by ring
      have hstep2 : (x⁻¹ - 1) * (t - 2 * r) * B ≤ (1 - y⁻¹) * (2 * t - r) * B := by
        nlinarith [hB_pos]
      nlinarith
  -- Split all cases of `(a, b)` relative to `1`
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · have ha_ge : 1 ≤ a ^ (-γ) := by
        rw [Real.rpow_neg (le_of_lt ha0)]
        exact one_le_inv₀ (Real.rpow_pos_of_pos ha0 γ) |>.mpr (Real.rpow_le_one (le_of_lt ha0) ha1 hγ0)
      have hb_ge : 1 ≤ b ^ (-γ) := by
        rw [Real.rpow_neg (le_of_lt hb0)]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hb0 γ) |>.mpr (Real.rpow_le_one (le_of_lt hb0) hb1 hγ0)
      nlinarith
    · exact hcase a b ha0 ha1 (le_of_not_ge hb1) hb3
  · by_cases hb1 : b ≤ 1
    · have h := hcase b a hb0 hb1 (le_of_not_ge ha1) ha3
      linarith
    · have ha_le : a ^ (-γ) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt ha0)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_not_ge ha1) hγ0)
      have hb_le : b ^ (-γ) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hb0)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_not_ge hb1) hγ0)
      nlinarith

/-- Clamping helper for the explicit counter-monotone quantile coupling. -/
private def clamp (a b x : ℝ) : ℝ := min b (max a x)

private lemma clamp_sub_eq_overlap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    clamp a b d - clamp a b c = max 0 (min b d - max a c) := by
  unfold clamp
  rcases le_total a c with hac | hca <;>
  rcases le_total a d with had | hda <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total b d with hbd | hdb <;>
  simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, *] <;>
  (try rw [max_eq_left (by linarith)]) <;>
  (try rw [max_eq_right (by linarith)]) <;>
  linarith

private lemma overlap_symm (a b c d : ℝ) :
    max 0 (min b d - max a c) = max 0 (min d b - max c a) := by
  rw [min_comm b d, max_comm a c]

private lemma overlap_reflect (P a b c d : ℝ) :
    min b (P - c) - max a (P - d) = min d (P - a) - max c (P - b) := by
  rcases le_total b (P - c) with h1 | h1 <;>
  rcases le_total a (P - d) with h2 | h2
  · have h3 : d ≤ P - a := by linarith
    have h4 : c ≤ P - b := by linarith
    rw [min_eq_left h1, max_eq_right h2, min_eq_left h3, max_eq_right h4]; ring
  · have h3 : P - a ≤ d := by linarith
    have h4 : c ≤ P - b := by linarith
    rw [min_eq_left h1, max_eq_left h2, min_eq_right h3, max_eq_right h4]; ring
  · have h3 : d ≤ P - a := by linarith
    have h4 : P - b ≤ c := by linarith
    rw [min_eq_right h1, max_eq_right h2, min_eq_left h3, max_eq_left h4]; ring
  · have h3 : P - a ≤ d := by linarith
    have h4 : P - b ≤ c := by linarith
    rw [min_eq_right h1, max_eq_left h2, min_eq_right h3, max_eq_left h4]; ring

/-- **Finite Symmetric Antitonic Rearrangement Theorem:**
For ANY finite type `V`, ANY nonnegative equal-marginal coupling `μ : V → V → ℝ` with row and
column marginals equal to `p : V → ℝ` (`∑ j, μ i j = p i`, `∑ i, μ i j = p j`), and ANY
observables `g, h : V → ℝ` where `g` is antitone with respect to `h` (`h i ≤ h j → g j ≤ g i`),
there exists a SYMMETRIC nonnegative coupling `ν : V → V → ℝ` (`ν i j = ν j i`) with the EXACT
same marginals `p` satisfying `∑ i, ∑ j, μ i j * g i * h j ≤ ∑ i, ∑ j, ν i j * g i * h j`. -/
theorem finite_rearrangement_antitone [Fintype V]
    {μ : V → V → ℝ} {p g h : V → ℝ}
    (hμ_nn : ∀ i j, 0 ≤ μ i j)
    (hμ_row : ∀ i, ∑ j : V, μ i j = p i)
    (hμ_col : ∀ j, ∑ i : V, μ i j = p j)
    (hanti : ∀ i j, h i ≤ h j → g j ≤ g i) :
    ∃ ν : V → V → ℝ,
      (∀ i j, 0 ≤ ν i j) ∧
      (∀ i j, ν i j = ν j i) ∧
      (∀ i, ∑ j : V, ν i j = p i) ∧
      (∑ i : V, ∑ j : V, μ i j * g i * h j ≤ ∑ i : V, ∑ j : V, ν i j * g i * h j) := by
  by_cases hne : IsEmpty V
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => rfl, fun i => hne.elim i, ?_⟩
    simp
  have : Nonempty V := not_isEmpty_iff.mp hne
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  -- Sort `V` in nondecreasing order of `h` with deterministic tie-breaking via `Fintype.equivFin V`
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let rel : V → V → Prop := fun u v => h u < h v ∨ (h u = h v ∧ e₀ u ≤ e₀ v)
  have : Std.Total rel := ⟨fun u v => by
    rcases lt_trichotomy (h u) (h v) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (e₀ u) (e₀ v) with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · exact Or.inr (Or.inl hgt)⟩
  have : Std.Antisymm rel := ⟨fun u v huv hvu => by
    rcases huv with hlt | ⟨heq, hle⟩
    · rcases hvu with hgt | ⟨heq', _⟩ <;> linarith
    · rcases hvu with hgt | ⟨_, hge⟩
      · linarith
      · exact e₀.injective (le_antisymm hle hge)⟩
  have : IsTrans V rel := ⟨fun u v w huv hvw => by
    rcases huv with h1 | ⟨e1, l1⟩ <;> rcases hvw with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩
  let l : List V := Finset.univ.sort rel
  have hl_perm : l.Perm Finset.univ.toList := Finset.sort_perm_toList Finset.univ rel
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hl_len : l.length = n := by
    rw [hl_perm.length_eq, Finset.length_toList, Finset.card_univ]
  have hl_sorted : l.Pairwise rel := Finset.pairwise_sort Finset.univ rel
  let fV : Fin n → V := fun k => l[k.val]'(by omega)
  have hfV_inj : Function.Injective fV := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).1 hab)
  have hfV_bij : Function.Bijective fV :=
    (Fintype.bijective_iff_injective_and_card fV).2 ⟨hfV_inj, by simp [n]⟩
  let e : Fin n ≃ V := Equiv.ofBijective fV hfV_bij
  -- Pull everything back to `Fin n`
  let p' : Fin n → ℝ := fun i => p (e i)
  let g' : Fin n → ℝ := fun i => g (e i)
  let h' : Fin n → ℝ := fun i => h (e i)
  let μ' : Fin n → Fin n → ℝ := fun i j => μ (e i) (e j)
  have hp'_nn : ∀ i : Fin n, 0 ≤ p' i := fun i => by
    dsimp only [p']; rw [← hμ_row (e i)]; exact Finset.sum_nonneg fun j _ => hμ_nn _ _
  have hh'_mono : Monotone h' := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hr := List.pairwise_iff_getElem.1 hl_sorted a.val b.val (by omega) (by omega) hlt
      rcases hr with hlt' | ⟨heq', _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq'
  have hg'_anti : Antitone g' := fun a b hab => hanti (e a) (e b) (hh'_mono hab)
  have hμ'_row : ∀ i : Fin n, ∑ j : Fin n, μ' i j = p' i := fun i => by
    dsimp only [μ', p']; rw [Equiv.sum_comp e]; exact hμ_row (e i)
  have hμ'_col : ∀ j : Fin n, ∑ i : Fin n, μ' i j = p' j := fun j => by
    dsimp only [μ', p']; rw [Equiv.sum_comp e (fun x => μ x (e j))]; exact hμ_col (e j)
  -- Cumulative distribution `F : ℕ → ℝ`
  let F : ℕ → ℝ := fun k => ∑ i : Fin n, if i.val < k then p' i else 0
  set P : ℝ := ∑ i : Fin n, p' i
  have hF0 : F 0 = 0 := by simp [F]
  have hFn : F n = P := by
    dsimp only [F, P]
    exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, ↓reduceIte]
  have hF_succ : ∀ k : Fin n, F (k.val + 1) = F k.val + p' k := fun k => by
    dsimp only [F]
    have hrew : ∀ i : Fin n, (if i.val < k.val + 1 then p' i else 0) =
        (if i.val < k.val then p' i else 0) + (if i = k then p' i else 0) := fun i => by
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
        by_cases hlt : i.val < k.val
        · simp only [hiff.mpr hlt, hlt, hik, ↓reduceIte, add_zero]
        · simp only [mt hiff.mp hlt, hlt, hik, ↓reduceIte, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' Finset.univ k]; simp
  have hF_mono : Monotone F := by
    intro a b hab
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ha : i.val < a
    · simp only [ha, lt_of_lt_of_le ha hab, ↓reduceIte, le_refl]
    · simp only [ha, ↓reduceIte]
      split_ifs
      · exact hp'_nn i
      · exact le_rfl
  have hF_nonneg : ∀ k, 0 ≤ F k := fun k => by
    rw [← hF0]; exact hF_mono (Nat.zero_le k)
  have hF_le_P : ∀ k ≤ n, F k ≤ P := fun k hk => by
    rw [← hFn]; exact hF_mono hk
  -- Explicit symmetric counter-monotone quantile coupling on `Fin n`
  let ν' : Fin n → Fin n → ℝ := fun i j =>
    max 0 (min (F (i.val + 1)) (P - F j.val) - max (F i.val) (P - F (j.val + 1)))
  have hν'_nn : ∀ i j, 0 ≤ ν' i j := fun _ _ => le_max_left _ _
  have hν'_symm : ∀ i j, ν' i j = ν' j i := fun i j => by
    dsimp only [ν']
    rw [overlap_reflect P (F i.val) (F (i.val + 1)) (F j.val) (F (j.val + 1))]
  have hν'_clamp_j : ∀ i j : Fin n,
      ν' i j = clamp (F i.val) (F (i.val + 1)) (P - F j.val) -
        clamp (F i.val) (F (i.val + 1)) (P - F (j.val + 1)) := fun i j => by
    dsimp only [ν']
    exact (clamp_sub_eq_overlap (hF_mono (Nat.le_succ i.val))
      (by linarith [hF_mono (Nat.le_succ j.val)])).symm
  -- Telescoping sum lemma on `Fin n`
  have htele_sum : ∀ (φ : ℕ → ℝ) (a b : ℕ), a ≤ b → b ≤ n →
      ∑ j : Fin n, (if a ≤ j.val ∧ j.val < b then φ j.val - φ (j.val + 1) else 0) =
        φ a - φ b := by
    intro φ a b hab hbn
    have hrew : ∑ j : Fin n, (if a ≤ j.val ∧ j.val < b then φ j.val - φ (j.val + 1) else 0) =
        ∑ r ∈ Finset.Ico a b, (φ r - φ (r + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.2 hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro r hr
        rcases Finset.mem_Ico.1 hr with ⟨hra, hrb⟩
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hra, hrb⟩, rfl⟩
    rw [hrew]
    clear hrew hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := by omega
        rw [Finset.sum_Ico_succ_top hab', ih hab']
        ring
  -- Row marginals of `ν'`
  have hν'_row : ∀ i : Fin n, ∑ j : Fin n, ν' i j = p' i := fun i => by
    have h1 := htele_sum (fun k => clamp (F i.val) (F (i.val + 1)) (P - F k)) 0 n (Nat.zero_le n) le_rfl
    have h2 : ∑ j : Fin n, ν' i j =
        ∑ j : Fin n, (if 0 ≤ j.val ∧ j.val < n then
          clamp (F i.val) (F (i.val + 1)) (P - F j.val) -
          clamp (F i.val) (F (i.val + 1)) (P - F (j.val + 1)) else 0) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [Nat.zero_le, j.isLt, and_self, ↓reduceIte, hν'_clamp_j i j]
    rw [h2, h1, hF0, hFn, sub_zero, sub_self]
    have htop : clamp (F i.val) (F (i.val + 1)) P = F (i.val + 1) := by
      unfold clamp
      rw [max_eq_right (hF_le_P i.val (le_of_lt i.isLt)),
        min_eq_left (hF_le_P (i.val + 1) (Nat.succ_le_of_lt i.isLt))]
    have hbot : clamp (F i.val) (F (i.val + 1)) 0 = F i.val := by
      unfold clamp
      rw [max_eq_left (hF_nonneg i.val), min_eq_right (hF_mono (Nat.le_succ i.val))]
    rw [htop, hbot, hF_succ i]
    ring
  -- Prefix-suffix cumulative mass of `ν'`: exact attainment of the Fréchet–Hoeffding upper bound!
  have hν'_block : ∀ (a b : ℕ), a < n → b < n →
      ∑ i : Fin n, ∑ j : Fin n, (if i.val ≤ a ∧ b < j.val then ν' i j else 0) =
        min (F (a + 1)) (P - F (b + 1)) := by
    intro a b ha hb
    -- First sum over `i ≤ a` for each fixed `j`
    have hinner : ∀ j : Fin n,
        ∑ i : Fin n, (if i.val ≤ a then ν' i j else 0) =
          clamp 0 (F (a + 1)) (P - F j.val) - clamp 0 (F (a + 1)) (P - F (j.val + 1)) := by
      intro j
      have hν_i : ∀ i : Fin n, ν' i j =
          clamp (P - F (j.val + 1)) (P - F j.val) (F (i.val + 1)) -
          clamp (P - F (j.val + 1)) (P - F j.val) (F i.val) := fun i => by
        dsimp only [ν']
        rw [overlap_symm, ← clamp_sub_eq_overlap (by linarith [hF_mono (Nat.le_succ j.val)])
          (hF_mono (Nat.le_succ i.val))]
      have ht := htele_sum (fun k => -clamp (P - F (j.val + 1)) (P - F j.val) (F k))
        0 (a + 1) (Nat.zero_le _) (by omega)
      have hrew : ∑ i : Fin n, (if i.val ≤ a then ν' i j else 0) =
          ∑ i : Fin n, (if 0 ≤ i.val ∧ i.val < a + 1 then
            (-clamp (P - F (j.val + 1)) (P - F j.val) (F i.val)) -
            (-clamp (P - F (j.val + 1)) (P - F j.val) (F (i.val + 1))) else 0) :=
        Finset.sum_congr rfl fun i _ => by
          have hiff : i.val ≤ a ↔ 0 ≤ i.val ∧ i.val < a + 1 := by omega
          by_cases hi : i.val ≤ a
          · simp only [hi, hiff.mp hi, and_self, ↓reduceIte, hν_i i]; ring
          · simp only [hi, mt hiff.mpr hi, ↓reduceIte]
      rw [hrew, ht, hF0]
      have h0 : clamp (P - F (j.val + 1)) (P - F j.val) 0 = P - F (j.val + 1) := by
        unfold clamp
        have hnn : 0 ≤ P - F (j.val + 1) := by linarith [hF_le_P (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
        have hle : P - F (j.val + 1) ≤ P - F j.val := by linarith [hF_mono (Nat.le_succ j.val)]
        rw [max_eq_left hnn, min_eq_right hle]
      have hsub : -clamp (P - F (j.val + 1)) (P - F j.val) 0 -
          -clamp (P - F (j.val + 1)) (P - F j.val) (F (a + 1)) =
          clamp (P - F (j.val + 1)) (P - F j.val) (F (a + 1)) -
          clamp (P - F (j.val + 1)) (P - F j.val) 0 := by ring
      rw [hsub, clamp_sub_eq_overlap (by linarith [hF_mono (Nat.le_succ j.val)]) (hF_nonneg (a + 1)),
        overlap_symm, ← clamp_sub_eq_overlap (hF_nonneg (a + 1))
          (by linarith [hF_mono (Nat.le_succ j.val)])]
    rw [Finset.sum_comm]
    have hsplit : ∀ j : Fin n,
        (∑ i : Fin n, if i.val ≤ a ∧ b < j.val then ν' i j else 0) =
        if b + 1 ≤ j.val ∧ j.val < n then
          clamp 0 (F (a + 1)) (P - F j.val) - clamp 0 (F (a + 1)) (P - F (j.val + 1))
        else 0 := fun j => by
      by_cases hj : b < j.val
      · have hj' : b + 1 ≤ j.val ∧ j.val < n := ⟨by omega, j.isLt⟩
        simp only [hj', ← hinner j]
        refine Finset.sum_congr rfl fun i _ => by simp [hj]
      · have hj' : ¬ (b + 1 ≤ j.val ∧ j.val < n) := by omega
        simp only [hj', ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by simp [hj]
    rw [Finset.sum_congr rfl fun j _ => hsplit j,
      htele_sum (fun k => clamp 0 (F (a + 1)) (P - F k)) (b + 1) n (by omega) le_rfl,
      hFn, sub_self]
    have hbot : clamp 0 (F (a + 1)) 0 = 0 := by
      unfold clamp; rw [max_self, min_eq_right (hF_nonneg (a + 1))]
    have htop : clamp 0 (F (a + 1)) (P - F (b + 1)) = min (F (a + 1)) (P - F (b + 1)) := by
      unfold clamp
      rw [max_eq_right (by linarith [hF_le_P (b + 1) (by omega)])]
    rw [htop, hbot, sub_zero]
  -- Fréchet–Hoeffding upper bound for ANY nonnegative coupling `μ'` with marginals `p'`
  have hμ'_block : ∀ (a b : ℕ), a < n → b < n →
      ∑ i : Fin n, ∑ j : Fin n, (if i.val ≤ a ∧ b < j.val then μ' i j else 0) ≤
        min (F (a + 1)) (P - F (b + 1)) := by
    intro a b ha hb
    apply le_min
    · calc ∑ i : Fin n, ∑ j : Fin n, (if i.val ≤ a ∧ b < j.val then μ' i j else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n, (if i.val ≤ a then μ' i j else 0) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              by_cases h1 : i.val ≤ a <;> by_cases h2 : b < j.val <;>
                simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, le_refl]
              exact hμ_nn (e i) (e j)
        _ = ∑ i : Fin n, (if i.val < a + 1 then p' i else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hiff : i.val ≤ a ↔ i.val < a + 1 := by omega
            by_cases h1 : i.val ≤ a
            · simp only [h1, ↓reduceIte, hiff.mp h1]; exact hμ'_row i
            · simp [h1, mt hiff.mpr h1]
        _ = F (a + 1) := rfl
    · calc ∑ i : Fin n, ∑ j : Fin n, (if i.val ≤ a ∧ b < j.val then μ' i j else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n, (if b < j.val then μ' i j else 0) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              by_cases h1 : i.val ≤ a <;> by_cases h2 : b < j.val <;>
                simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, le_refl]
              exact hμ_nn (e i) (e j)
        _ = ∑ j : Fin n, (if b < j.val then p' j else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h2 : b < j.val
            · simp only [h2, ↓reduceIte]; exact hμ'_col j
            · simp [h2]
        _ = P - F (b + 1) := by
            dsimp only [P, F]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h2 : b < j.val
            · have h2' : ¬ (j.val < b + 1) := by omega
              simp only [h2, h2', ↓reduceIte, sub_zero]
            · have h2' : j.val < b + 1 := by omega
              simp only [h2, h2', ↓reduceIte, sub_self]
  -- Abel summation decomposition of `g' i * h' j`
  let last : Fin n := ⟨n - 1, by omega⟩
  let first : Fin n := ⟨0, hn_pos⟩
  have hg_abel : ∀ i : Fin n, g' i = g' last +
      ∑ a : Fin (n - 1),
        if i.val ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0 := by
    intro i
    have hsub : ∀ r : ℕ, (hr : r < n) →
        ∑ a : Fin (n - 1),
          (if r ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0) =
        g' ⟨r, hr⟩ - g' last := by
      intro r hr
      have ht : ∀ m : ℕ, r ≤ m → (hm : m < n) →
          ∑ a : Fin m, (if r ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0) =
          g' ⟨r, hr⟩ - g' ⟨m, hm⟩ := by
        intro m hrm hm
        induction m with
        | zero =>
          have hr0 : r = 0 := by omega
          subst hr0; simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          rcases eq_or_lt_of_le hrm with rfl | hlt
          · have hzero : ∑ a : Fin m, (if m + 1 ≤ a.val then
                g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                have hnot : ¬ (m + 1 ≤ a.val) := by omega
                simp only [hnot, ↓reduceIte]
            have hnotlast : ¬ (m + 1 ≤ m) := by omega
            simp only [Fin.val_castSucc, Fin.val_last, hnotlast, ↓reduceIte]
            rw [hzero, zero_add, sub_self]
          · have hrm' : r ≤ m := by omega
            simp only [Fin.val_castSucc, Fin.val_last, hrm', ↓reduceIte]
            rw [ih hrm' (by omega)]
            ring
      exact ht (n - 1) (by omega) (by omega)
    have := hsub i.val i.isLt
    rw [Fin.eta i i.isLt] at this
    linarith
  have hh_abel : ∀ j : Fin n, h' j = h' first +
      ∑ b : Fin (n - 1),
        if b.val < j.val then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0 := by
    intro j
    have hsub : ∀ r : ℕ, (hr : r < n) →
        ∑ b : Fin (n - 1),
          (if b.val < r then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0) =
        h' ⟨r, hr⟩ - h' first := by
      intro r hr
      rw [← Finset.sum_filter]
      have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin (n - 1) => b.val < r),
          (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) =
          ∑ b : Fin r, (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) := by
        refine Finset.sum_bij
          (fun b hb => ⟨b.val, by have := (Finset.mem_filter.1 hb).2; omega⟩) ?_ ?_ ?_
          (fun _ _ => rfl)
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ _ b₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
        · intro b _
          exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
      rw [hbij]
      clear hbij
      induction r with
      | zero => simp [first]
      | succ r ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    have := hsub j.val j.isLt
    rw [Fin.eta j j.isLt] at this
    linarith
  -- Compute `∑ i, ∑ j, κ i j * g' i * h' j` for ANY coupling `κ` with marginals `p'`
  have hκ_expand : ∀ κ : Fin n → Fin n → ℝ,
      (∀ i, ∑ j : Fin n, κ i j = p' i) → (∀ j, ∑ i : Fin n, κ i j = p' j) →
      ∑ i : Fin n, ∑ j : Fin n, κ i j * g' i * h' j =
        (g' last * ∑ j : Fin n, p' j * h' j) +
        (h' first * ∑ i : Fin n, p' i * (g' i - g' last)) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
          (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
          (∑ i : Fin n, ∑ j : Fin n, if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := by
    intro κ hkr hkc
    have hprod : ∀ i j : Fin n, κ i j * g' i * h' j =
        g' last * (κ i j * h' j) +
        h' first * (κ i j * (g' i - g' last)) +
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
          (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
          (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := fun i j => by
      have hgi : g' i - g' last = ∑ a : Fin (n - 1),
          if i.val ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0 := by
        linarith [hg_abel i]
      have hhj : h' j - h' first = ∑ b : Fin (n - 1),
          if b.val < j.val then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0 := by
        linarith [hh_abel j]
      have hbilin : κ i j * (g' i - g' last) * (h' j - h' first) =
          ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := by
        rw [hgi, hhj]
        calc κ i j *
              (∑ a : Fin (n - 1), if i.val ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0) *
              (∑ b : Fin (n - 1), if b.val < j.val then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0)
            = (∑ a : Fin (n - 1), κ i j *
                (if i.val ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0)) *
              (∑ b : Fin (n - 1), if b.val < j.val then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0) := by
                congr 1; exact Finset.mul_sum _ _ _
          _ = ∑ a : Fin (n - 1),
              (κ i j * (if i.val ≤ a.val then g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ else 0)) *
              (∑ b : Fin (n - 1), if b.val < j.val then h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ else 0) :=
                Finset.sum_mul _ _ _
          _ = ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
              (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
              (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
              (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases h1 : i.val ≤ a.val
                · by_cases h2 : b.val < j.val
                  · simp only [h1, h2, and_self, ↓reduceIte]; ring
                  · simp [h1, h2]
                · simp [h1]
      rw [← hbilin]
      ring
    simp_rw [hprod, Finset.sum_add_distrib]
    have hT1 : ∑ i : Fin n, ∑ j : Fin n, g' last * (κ i j * h' j) =
        g' last * ∑ j : Fin n, p' j * h' j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hkc j]
    have hT2 : ∑ i : Fin n, ∑ j : Fin n, h' first * (κ i j * (g' i - g' last)) =
        h' first * ∑ i : Fin n, p' i * (g' i - g' last) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hkr i]
    have hT3 : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
        (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
        (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) =
        ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
          (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
          (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
          (∑ i : Fin n, ∑ j : Fin n, if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0)
          = ∑ i : Fin n, ∑ a : Fin (n - 1), ∑ j : Fin n, ∑ b : Fin (n - 1),
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin (n - 1), ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin (n - 1),
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) :=
            Finset.sum_comm
        _ = ∑ a : Fin (n - 1), ∑ i : Fin n, ∑ b : Fin (n - 1), ∑ j : Fin n,
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), ∑ i : Fin n, ∑ j : Fin n,
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
            (g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩) *
            (h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩) *
            (∑ i : Fin n, ∑ j : Fin n, if i.val ≤ a.val ∧ b.val < j.val then κ i j else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hT1, hT2, hT3]
  have hν'_col : ∀ j : Fin n, ∑ i : Fin n, ν' i j = p' j := fun j => by
    simp_rw [hν'_symm _ j]; exact hν'_row j
  have hineq' : ∑ i : Fin n, ∑ j : Fin n, μ' i j * g' i * h' j ≤
      ∑ i : Fin n, ∑ j : Fin n, ν' i j * g' i * h' j := by
    rw [hκ_expand μ' hμ'_row hμ'_col, hκ_expand ν' hν'_row hν'_col]
    refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
    have hga : 0 ≤ g' ⟨a.val, by omega⟩ - g' ⟨a.val + 1, by omega⟩ := by
      have : g' ⟨a.val + 1, by omega⟩ ≤ g' ⟨a.val, by omega⟩ :=
        hg'_anti (show (⟨a.val, by omega⟩ : Fin n) ≤ ⟨a.val + 1, by omega⟩ from Nat.le_succ a.val)
      linarith
    have hhb : 0 ≤ h' ⟨b.val + 1, by omega⟩ - h' ⟨b.val, by omega⟩ := by
      have : h' ⟨b.val, by omega⟩ ≤ h' ⟨b.val + 1, by omega⟩ :=
        hh'_mono (show (⟨b.val, by omega⟩ : Fin n) ≤ ⟨b.val + 1, by omega⟩ from Nat.le_succ b.val)
      linarith
    rw [hν'_block a.val b.val (by omega) (by omega)]
    exact mul_le_mul_of_nonneg_left (hμ'_block a.val b.val (by omega) (by omega)) (mul_nonneg hga hhb)
  -- Transport `ν'` back to `V` via `e.symm`
  let ν : V → V → ℝ := fun u v => ν' (e.symm u) (e.symm v)
  refine ⟨ν, fun u v => hν'_nn _ _, fun u v => hν'_symm _ _, fun u => ?_, ?_⟩
  · dsimp only [ν]
    rw [← Equiv.sum_comp e, Finset.sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply]]
    simpa [p'] using hν'_row (e.symm u)
  · calc ∑ u : V, ∑ v : V, μ u v * g u * h v
        = ∑ i : Fin n, ∑ j : Fin n, μ' i j * g' i * h' j := by
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp e _).symm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ν' i j * g' i * h' j := hineq'
      _ = ∑ u : V, ∑ v : V, ν u v * g u * h v := by
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Equiv.sum_comp e]
              refine Finset.sum_congr rfl fun j _ => by
                simp [ν, g', h']

/-- **Power-Window Lower Bound (`1 ≤ β ≤ 2`):**
On any oriented digraph with `(I + 3 • A) *ᵥ x = 1`, `x > 0`, and stationary law `π`:
1. `0 ≤ E_{R, β}` and `1 - C + E_{R, β} ≤ U_β` for EVERY `1 ≤ β ≤ 2`;
2. At `β = 1`, `0 ≤ stationaryStepCorrection D x m h` and `1 - C ≤ S / Λ`. -/
theorem power_ge_one_lower_bound [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    {β : ℝ} (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    0 ≤ nonEdgeEnergy D x h β ∧
    1 - stationaryQuad D 3 m + nonEdgeEnergy D x h β ≤ powerScore D x h β := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  let L := secondMarkov D 3 x
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hh_bnds : ∀ i, 0 < h i ∧ h i ≤ 3 := fun i => by
    have hb := normPotential_bounds hx hO hload hπ_pos hPπ i
    have hmax : max (1 : ℝ) 3 = 3 := by norm_num
    rwa [hmax] at hb
  have hE_nn : 0 ≤ nonEdgeEnergy D x h β := by
    unfold nonEdgeEnergy
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    · have hprod : 0 ≤ (h i - h j) * ((h i) ^ (β - 1) - (h j) ^ (β - 1)) := by
        rcases le_total (h i) (h j) with hle | hle
        · have hp : (h i) ^ (β - 1) ≤ (h j) ^ (β - 1) :=
            Real.rpow_le_rpow (le_of_lt (hh_bnds i).1) hle (by linarith)
          nlinarith
        · have hp : (h j) ^ (β - 1) ≤ (h i) ^ (β - 1) :=
            Real.rpow_le_rpow (le_of_lt (hh_bnds j).1) hle (by linarith)
          nlinarith
      rw [mul_assoc (x i * x j)]
      exact mul_nonneg (mul_nonneg (le_of_lt (hx i)) (le_of_lt (hx j))) hprod
    · exact le_rfl
  refine ⟨hE_nn, ?_⟩
  rw [stationary_step_beta_identity hOr hx hO hload hπ_pos hPπ β]
  -- Apply `finite_rearrangement_antitone` to `μ i j = m i * L i j`
  set γ : ℝ := 2 - β
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  let μ : V → V → ℝ := fun i j => m i * L i j
  have hL_st := secondMarkov_stochastic (by norm_num : (0 : ℝ) < 3) hx hload
  have hL_stat := secondMarkov_stationary hx hO hload hπ_pos hPπ
  have hμ_nn : ∀ i j, 0 ≤ μ i j := fun i j => mul_nonneg (le_of_lt (hm_pos i)) (hL_st.1 i j)
  have hμ_row : ∀ i, ∑ j : V, μ i j = m i := fun i => by
    dsimp only [μ]
    rw [← Finset.mul_sum]
    have hi := congrFun hL_st.2 i
    simp only [Matrix.mulVec, dotProduct, mul_one] at hi
    rw [hi, mul_one]
  have hμ_col : ∀ j, ∑ i : V, μ i j = m j := fun j => by
    have hj := congrFun hL_stat j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
    simpa only [μ, mul_comm] using hj
  let f : V → ℝ := fun i => (h i) ^ (-γ) - 1
  have hf_anti : ∀ i j : V, h i ≤ h j → f j ≤ f i := fun i j hle => by
    dsimp only [f]
    have hi0 := (hh_bnds i).1
    have hj0 := (hh_bnds j).1
    have hp : (h i) ^ γ ≤ (h j) ^ γ := Real.rpow_le_rpow (le_of_lt hi0) hle hγ0
    have hinv : ((h j) ^ γ)⁻¹ ≤ ((h i) ^ γ)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hi0 γ) hp
    rw [Real.rpow_neg (le_of_lt hi0), Real.rpow_neg (le_of_lt hj0)]
    linarith
  obtain ⟨ν, hν_nn, hν_symm, hν_row, hrearr⟩ :=
    finite_rearrangement_antitone hμ_nn hμ_row hμ_col hf_anti
  -- Compare `∑ μ i j * f i * (3 - 2 h i - h j)` against symmetric `ν`
  have hcorr_nn : 0 ≤ ∑ i : V, ∑ j : V, μ i j * f i * (3 - 2 * h i - h j) := by
    have hsplit : ∀ κ : V → V → ℝ, (∀ i, ∑ j : V, κ i j = m i) →
        ∑ i : V, ∑ j : V, κ i j * f i * (3 - 2 * h i - h j) =
        (∑ i : V, m i * f i * (3 - 2 * h i)) - ∑ i : V, ∑ j : V, κ i j * f i * h j := by
      intro κ hkr
      have hr : ∀ i j : V, κ i j * f i * (3 - 2 * h i - h j) =
          (f i * (3 - 2 * h i)) * κ i j - κ i j * f i * h j := fun i j => by ring
      simp_rw [hr, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hkr i]; ring
    have hge_ν : ∑ i : V, ∑ j : V, ν i j * f i * (3 - 2 * h i - h j) ≤
        ∑ i : V, ∑ j : V, μ i j * f i * (3 - 2 * h i - h j) := by
      rw [hsplit μ hμ_row, hsplit ν hν_row]
      linarith
    have hν_nonneg : 0 ≤ ∑ i : V, ∑ j : V, ν i j * f i * (3 - 2 * h i - h j) := by
      have hsym_sum : 2 * ∑ i : V, ∑ j : V, ν i j * f i * (3 - 2 * h i - h j) =
          ∑ i : V, ∑ j : V, ν i j *
            (f i * (3 - 2 * h i - h j) + f j * (3 - 2 * h j - h i)) := by
        have hswap : ∑ i : V, ∑ j : V, ν i j * f j * (3 - 2 * h j - h i) =
            ∑ i : V, ∑ j : V, ν i j * f i * (3 - 2 * h i - h j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hν_symm j i]
        have hexp : ∀ i j : V, ν i j * (f i * (3 - 2 * h i - h j) + f j * (3 - 2 * h j - h i)) =
            ν i j * f i * (3 - 2 * h i - h j) + ν i j * f j * (3 - 2 * h j - h i) := fun _ _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, hswap]
        ring
      have hnn2 : 0 ≤ ∑ i : V, ∑ j : V, ν i j *
          (f i * (3 - 2 * h i - h j) + f j * (3 - 2 * h j - h i)) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hν_nn i j)
            (symmetric_pairing_inequality (hh_bnds i).1 (hh_bnds i).2
              (hh_bnds j).1 (hh_bnds j).2 hγ0 hγ1)
      linarith
    linarith
  -- Constant term `(1/3) * ∑ μ i j * (3 - 2 h i - h j) = 1 - C`
  have hC : stationaryQuad D 3 m = ∑ i : V, m i * h i := by
    rw [stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ]
    refine Finset.sum_congr rfl fun i _ => by
      have hm_eq : m i = x i * h i := (mul_div_cancel₀ (m i) (ne_of_gt (hx i))).symm
      rw [hm_eq]; ring
  have hconst : (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, μ i j * (3 - 2 * h i - h j) =
      1 - stationaryQuad D 3 m := by
    have hr : ∀ i j : V, μ i j * (3 - 2 * h i - h j) =
        (3 - 2 * h i) * μ i j - μ i j * h j := fun _ _ => by ring
    simp_rw [hr, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, (3 - 2 * h i) * μ i j = 3 - 2 * stationaryQuad D 3 m := by
      have h1' : ∀ i : V, ∑ j : V, (3 - 2 * h i) * μ i j = 3 * m i - 2 * (m i * h i) := fun i => by
        rw [← Finset.mul_sum, hμ_row i]; ring
      simp_rw [h1', Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, hC]
      ring
    have h2 : ∑ i : V, ∑ j : V, μ i j * h j = stationaryQuad D 3 m := by
      rw [Finset.sum_comm, hC]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hμ_col j]
    rw [h1, h2]; ring
  have hdecomp : (1 / 3 : ℝ) * ∑ i : V, ∑ j : V,
      m i * L i j * (h i) ^ (-γ) * (3 - 2 * h i - h j) =
      (1 - stationaryQuad D 3 m) +
      (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, μ i j * f i * (3 - 2 * h i - h j) := by
    rw [← hconst, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [μ, f]; ring
  have hstep_ge : 1 - stationaryQuad D 3 m ≤
      (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, m i * L i j * (h i) ^ (-γ) * (3 - 2 * h i - h j) := by
    rw [hdecomp]; linarith
  linarith

/-- Nonnegativity of the exact `β = 1` stationary-step correction term `E ≥ 0`. -/
theorem stationaryStepCorrection_nonneg [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hO : ∀ i, (outNbhd D i).Nonempty)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    0 ≤ stationaryStepCorrection D x m h := by
  dsimp only
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have h1 := (power_ge_one_lower_bound hOr hx hO hload hπ_pos hPπ (le_refl 1) (by norm_num)).2
  have h2 := stationary_score_eq_one_sub_quad_add_correction hOr hx hO hload hπ_pos hPπ
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hΛ_pos : 0 < dualLambda π s := dualLambda_pos hπ_pos hs_pos
  have hU1 : powerScore D x h 1 = stationaryScore D x π / dualLambda π s := by
    unfold powerScore stationaryScore
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_one]
    have hΛ0 : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
    have hs0 : s i ≠ 0 := ne_of_gt (hs_pos i)
    have hmi : x i * h i = m i := mul_div_cancel₀ _ (ne_of_gt (hx i))
    rw [hmi]
    dsimp only [m, dualProb, dualMeasure, s]
    field_simp [hΛ0, hs0]
  have hE1 : nonEdgeEnergy D x h 1 = 0 := by unfold nonEdgeEnergy; simp [sub_self]
  linarith

/-- **Full `[0, 2]` Power-Window & Monotone-Tilt Criterion from `C ≤ 1`:**
On any nontrivial strongly connected oriented digraph with `(I + 3 • A) *ᵥ x = 1`, `x > 0`, and
stationary law `π`, if `stationaryQuad D 3 m ≤ 1`, then:
(a) `1 ≤ ∑ i, x i` (exact total-load floor);
(b) `0 ≤ tiltedScore D x z φ` for EVERY `φ : ℝ → ℝ` that is positive and nondecreasing on `(0, ∞)`
    with `u ↦ φ u / u` nonincreasing on `(0, ∞)` (in particular all powers `0 ≤ β ≤ 1`);
(c) `0 ≤ powerScore D x h β` and `0 ≤ tiltedScore D x z (fun u => u ^ β)` for EVERY `0 ≤ β ≤ 2`;
(d) `0 ≤ stationaryScore D x π`. -/
theorem quadratic_le_one_implies_monotone_tilts_and_power_window [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    (hOr : IsOriented D) {x π : V → ℝ}
    (hx : ∀ i, 0 < x i) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    (hC : stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1) :
    let s := outMass D x
    let z := dualPotential π x s
    let h := normPotential π x s
    (1 ≤ ∑ i : V, x i) ∧
    (∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
      (∀ u v, 0 < u → u ≤ v → φ u ≤ φ v) →
      (∀ u v, 0 < u → u ≤ v → φ v / v ≤ φ u / u) →
      0 ≤ tiltedScore D x z φ) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x h β ∧ 0 ≤ tiltedScore D x z (fun u => u ^ β)) ∧
    (0 ≤ stationaryScore D x π) := by
  dsimp only
  let s := outMass D x
  let t := inMass D x
  let r := nonMass D x
  let z := dualPotential π x s
  let m := dualProb π s
  let h := normPotential π x s
  let σ := ∑ i : V, x i
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hz_pos : ∀ i, 0 < z i := fun i => div_pos (hπ_pos i) (mul_pos (hx i) (hs_pos i))
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hΛ_pos : 0 < dualLambda π s := dualLambda_pos hπ_pos hs_pos
  have hh_pos : ∀ i, 0 < h i := fun i => div_pos (hm_pos i) (hx i)
  have hσ_pos : 0 < σ := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hσC : 1 ≤ σ * stationaryQuad D 3 m :=
    one_le_sigma_mul_stationaryQuad hx hO hload hπ_pos hPπ
  have hσ_ge1 : 1 ≤ σ := by nlinarith
  have hid3 := oriented_q3_exact_load_identities hcard hSC hOr hx hload hπ_pos hPπ
  -- Part (b): monotone `φ` with `φ(u)/u` nonincreasing
  have hmonotone_tilt : ∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
      (∀ u v, 0 < u → u ≤ v → φ u ≤ φ v) →
      (∀ u v, 0 < u → u ≤ v → φ v / v ≤ φ u / u) →
      0 ≤ ∑ i : V, x i * φ (z i) * (r i - s i) := by
    intro φ hφ_pos hφ_inc hφ_sub
    let p : V → ℝ := fun i => x i / σ
    let Wφ : ℝ := ∑ i : V, x i * φ (z i)
    have hWφ_pos : 0 < Wφ :=
      Finset.sum_pos (fun i _ => mul_pos (hx i) (hφ_pos _ (hz_pos i))) Finset.univ_nonempty
    let w : V → ℝ := fun i => x i * φ (z i) / Wφ
    let d : V → ℝ := fun i => w i - p i
    let e : V → ℝ := fun i => m i - p i
    let g : V → ℝ := fun i => t i - s i
    have hp_pos : ∀ i, 0 < p i := fun i => div_pos (hx i) hσ_pos
    have hp_sum : ∑ i : V, p i = 1 := by
      dsimp only [p]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hσ_pos)
    have hw_pos : ∀ i, 0 < w i := fun i => div_pos (mul_pos (hx i) (hφ_pos _ (hz_pos i))) hWφ_pos
    have hw_sum : ∑ i : V, w i = 1 := by
      dsimp only [w]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hWφ_pos)
    have hd_sum : ∑ i : V, d i = 0 := by
      dsimp only [d]; rw [Finset.sum_sub_distrib, hw_sum, hp_sum, sub_self]
    have he_sum : ∑ i : V, e i = 0 := by
      dsimp only [e]; rw [Finset.sum_sub_distrib, hm_sum, hp_sum, sub_self]
    -- Norm identities: `‖e‖^2 = σ * C - 1 ≤ σ - 1`
    set ne2 : ℝ := ∑ i : V, (e i) ^ 2 / p i
    set nd2 : ℝ := ∑ i : V, (d i) ^ 2 / p i
    have hne2_eq : ne2 = σ * stationaryQuad D 3 m - 1 := by
      rw [stationaryQuad_eq_sum_mul_sq hx hO hload hπ_pos hPπ]
      have hterm : ∀ i : V, (e i) ^ 2 / p i = σ * (x i * (h i) ^ 2) - 2 * m i + p i := fun i => by
        dsimp only [e, p, h, normPotential]
        have hx0 : x i ≠ 0 := ne_of_gt (hx i)
        have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
        field_simp [hx0, hσ0]
        ring
      dsimp only [ne2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hm_sum, hp_sum]
      ring
    have hne2_le : ne2 ≤ σ - 1 := by rw [hne2_eq]; nlinarith
    have hnd2_nn : 0 ≤ nd2 :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_pos i))
    have hne2_nn : 0 ≤ ne2 :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_pos i))
    -- `‖d‖^2 ≤ ‖e‖^2` by single sign-change monotonicity of `m/w` and `(m+w)/p` in `z`
    have hnd2_le_ne2 : nd2 ≤ ne2 := by
      let F : V → ℝ := fun i => (m i + w i) / p i
      have hdiff : ne2 - nd2 = ∑ i : V, (m i - w i) * F i := by
        dsimp only [ne2, nd2]
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i : V, (e i) ^ 2 / p i - (d i) ^ 2 / p i =
            (m i - w i) * F i - 2 * (m i - w i) := fun i => by
          dsimp only [e, d, F]
          have hp0 : p i ≠ 0 := ne_of_gt (hp_pos i)
          field_simp [hp0]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hmw : ∑ i : V, (m i - w i) = 0 := by
          rw [Finset.sum_sub_distrib, hm_sum, hw_sum, sub_self]
        rw [hmw, mul_zero, sub_zero]
      have hF_mono : ∀ i j : V, z i ≤ z j → F i ≤ F j := fun i j hle => by
        have hm_p : ∀ k, m k / p k = (σ / dualLambda π s) * z k := fun k => by
          dsimp only [m, p, z, dualProb, dualMeasure, dualPotential]
          have h1 : x k ≠ 0 := ne_of_gt (hx k)
          have h2 : s k ≠ 0 := ne_of_gt (hs_pos k)
          have h3 : σ ≠ 0 := ne_of_gt hσ_pos
          have h4 : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
          field_simp [h1, h2, h3, h4]
        have hw_p : ∀ k, w k / p k = (σ / Wφ) * φ (z k) := fun k => by
          dsimp only [w, p]
          have h1 : x k ≠ 0 := ne_of_gt (hx k)
          have h2 : σ ≠ 0 := ne_of_gt hσ_pos
          have h3 : Wφ ≠ 0 := ne_of_gt hWφ_pos
          field_simp [h1, h2, h3]
        have hF_eq : ∀ k, F k = m k / p k + w k / p k := fun k => add_div (m k) (w k) (p k)
        rw [hF_eq i, hF_eq j, hm_p i, hm_p j, hw_p i, hw_p j]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hle (div_nonneg (le_of_lt hσ_pos) (le_of_lt hΛ_pos)))
          (mul_le_mul_of_nonneg_left (hφ_inc _ _ (hz_pos i) hle)
            (div_nonneg (le_of_lt hσ_pos) (le_of_lt hWφ_pos)))
      have hratio_mono : ∀ i j : V, z i ≤ z j → m i / w i ≤ m j / w j := fun i j hle => by
        have hr : ∀ k, m k / w k = (Wφ / dualLambda π s) * (z k / φ (z k)) := fun k => by
          dsimp only [m, w, z, dualProb, dualMeasure, dualPotential]
          have h1 : x k ≠ 0 := ne_of_gt (hx k)
          have h2 : s k ≠ 0 := ne_of_gt (hs_pos k)
          have h3 : Wφ ≠ 0 := ne_of_gt hWφ_pos
          have h4 : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
          have h5 : φ (z k) ≠ 0 := ne_of_gt (hφ_pos _ (hz_pos k))
          field_simp [h1, h2, h3, h4, h5]
        rw [hr i, hr j]
        have hsub := hφ_sub (z i) (z j) (hz_pos i) hle
        have hinv : z i / φ (z i) ≤ z j / φ (z j) := by
          have h1 : 0 < φ (z j) / z j := div_pos (hφ_pos _ (hz_pos j)) (hz_pos j)
          have h2 := inv_anti₀ h1 hsub
          rwa [inv_div, inv_div] at h2
        exact mul_le_mul_of_nonneg_left hinv (div_nonneg (le_of_lt hWφ_pos) (le_of_lt hΛ_pos))
      let Spos : Finset V := Finset.univ.filter fun i => w i ≤ m i
      by_cases hSemp : Spos = ∅
      · have hall : ∀ i : V, m i < w i := fun i => by
          have : i ∉ Spos := by rw [hSemp]; exact Finset.notMem_empty i
          have hnot : ¬ (w i ≤ m i) := by simpa [Spos] using this
          linarith
        have hlt : ∑ i : V, m i < ∑ i : V, w i :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
        linarith [hm_sum, hw_sum]
      · have hSne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSemp
        set c₀ : ℝ := Spos.inf' hSne F
        have hsum_nn : 0 ≤ ∑ i : V, (m i - w i) * F i := by
          have hshift : ∑ i : V, (m i - w i) * F i = ∑ i : V, (m i - w i) * (F i - c₀) := by
            have hmw : ∑ i : V, (m i - w i) = 0 := by
              rw [Finset.sum_sub_distrib, hm_sum, hw_sum, sub_self]
            have hrew : ∀ i : V, (m i - w i) * (F i - c₀) =
                (m i - w i) * F i - c₀ * (m i - w i) := fun _ => by ring
            simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hmw, mul_zero, sub_zero]
          rw [hshift]
          refine Finset.sum_nonneg fun i _ => ?_
          by_cases hi : w i ≤ m i
          · have hiS : i ∈ Spos := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
            have hFc : c₀ ≤ F i := Finset.inf'_le F hiS
            exact mul_nonneg (by linarith) (by linarith)
          · have hFc : F i ≤ c₀ := by
              refine Finset.le_inf' hSne _ fun j hj => ?_
              have hjw : w j ≤ m j := (Finset.mem_filter.1 hj).2
              have hzi_lt : z i ≤ z j := by
                by_contra hgt
                have hle_ji : z j ≤ z i := le_of_not_ge hgt
                have hr_le := hratio_mono j i hle_ji
                have h1 : 1 ≤ m j / w j := (one_le_div (hw_pos j)).mpr hjw
                have h2 : m i / w i < 1 := (div_lt_one (hw_pos i)).mpr (lt_of_not_ge hi)
                linarith
              exact hF_mono i j hzi_lt
            nlinarith
        linarith
    -- Prove `∑ i, w i * g i ≤ σ - 1` by the overlapping regimes `σ ≤ 4/3` and `7/6 ≤ σ`
    have hwg_le : ∑ i : V, w i * g i ≤ σ - 1 := by
      by_cases hσ_small : σ ≤ 4 / 3
      · -- Regime 1 (`σ ≤ 4/3`): `3 * wᵀ g = ∑ d_i e_i / p_i - σ * eᵀ M d`
        let M := loadMatrix D 3
        have hwg_id : 3 * ∑ i : V, w i * g i =
            (∑ i : V, d i * e i / p i) - σ * ∑ i : V, ∑ j : V, e i * M i j * d j := by
          have h3g : ∀ i : V, 3 * g i = (Mᵀ *ᵥ x) i - (M *ᵥ x) i := fun i => by
            rw [loadMatrix_transpose_mulVec, loadMatrix_mulVec]
            dsimp only [g, t, s]; ring
          have hwMx : ∑ i : V, w i * (M *ᵥ x) i = 1 := by
            have : ∀ i, (M *ᵥ x) i = 1 := fun i => congrFun hload i
            simp_rw [this, mul_one]; exact hw_sum
          have hxMp : ∑ i : V, x i * (M *ᵥ p) i = 1 := by
            have hMp : ∀ i, (M *ᵥ p) i = 1 / σ := fun i => by
              have h1 : p = (1 / σ) • x := by
                ext j; simp only [p, Pi.smul_apply, smul_eq_mul]; ring
              rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, congrFun hload i, mul_one]
            simp_rw [hMp, ← Finset.sum_mul]
            exact mul_one_div_cancel (ne_of_gt hσ_pos)
          have h1 : 3 * ∑ i : V, w i * g i = ∑ i : V, x i * (M *ᵥ d) i := by
            have hlhs : 3 * ∑ i : V, w i * g i =
                (∑ i : V, w i * (Mᵀ *ᵥ x) i) - ∑ i : V, w i * (M *ᵥ x) i := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by
                calc 3 * (w i * g i) = w i * (3 * g i) := by ring
                  _ = w i * ((Mᵀ *ᵥ x) i - (M *ᵥ x) i) := by rw [h3g i]
                  _ = w i * (Mᵀ *ᵥ x) i - w i * (M *ᵥ x) i := by ring
            have hswap : ∑ i : V, w i * (Mᵀ *ᵥ x) i = ∑ i : V, x i * (M *ᵥ w) i := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have hd_split : ∑ i : V, x i * (M *ᵥ d) i =
                (∑ i : V, x i * (M *ᵥ w) i) - ∑ i : V, x i * (M *ᵥ p) i := by
              have hMd : M *ᵥ d = M *ᵥ w - M *ᵥ p := Matrix.mulVec_sub M w p
              rw [hMd, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
            rw [hlhs, hswap, hwMx, hd_split, hxMp]
          have h2 : ∑ i : V, m i * (M *ᵥ d) i = ∑ i : V, d i * e i / p i / σ := by
            have hMt : Mᵀ *ᵥ m = h :=
              loadMatrix_transpose_mulVec_dualProb hx hO hload hπ_pos hPπ
            have hswap : ∑ i : V, m i * (M *ᵥ d) i = ∑ j : V, h j * d j := by
              calc ∑ i : V, m i * (M *ᵥ d) i
                  = ∑ j : V, (Mᵀ *ᵥ m) j * d j := by
                      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                        Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ j : V, h j * d j := Finset.sum_congr rfl fun j _ => by rw [congrFun hMt j]
            rw [hswap]
            have h0 : ∑ j : V, (1 / σ) * d j = 0 := by rw [← Finset.mul_sum, hd_sum, mul_zero]
            have hrew : ∀ j : V, h j * d j - (1 / σ) * d j = d j * e j / p j / σ := fun j => by
              dsimp only [h, normPotential, e, p]
              have hx0 : x j ≠ 0 := ne_of_gt (hx j)
              have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
              field_simp [hx0, hσ0]; ring
            calc ∑ j : V, h j * d j
                = (∑ j : V, h j * d j) - ∑ j : V, (1 / σ) * d j := by rw [h0, sub_zero]
              _ = ∑ j : V, (h j * d j - (1 / σ) * d j) := (Finset.sum_sub_distrib _ _).symm
              _ = ∑ j : V, d j * e j / p j / σ := Finset.sum_congr rfl fun j _ => hrew j
          rw [h1]
          have hx_eq : ∀ i, x i = σ * (m i - e i) := fun i => by
            dsimp only [e, p]
            have hσ0 : σ ≠ 0 := ne_of_gt hσ_pos
            field_simp [hσ0]; ring
          have h3 : ∑ i : V, x i * (M *ᵥ d) i =
              σ * (∑ i : V, m i * (M *ᵥ d) i) - σ * ∑ i : V, e i * (M *ᵥ d) i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [hx_eq i]; ring
          rw [h3, h2, ← Finset.sum_div, mul_div_cancel₀ _ (ne_of_gt hσ_pos)]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        -- Bound `∑ d i * e i / p i ≤ ne2`
        have hde_le : ∑ i : V, d i * e i / p i ≤ ne2 := by
          have hnn : 0 ≤ ∑ i : V, (d i - e i) ^ 2 / p i :=
            Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hp_pos i))
          have hexp : ∑ i : V, (d i - e i) ^ 2 / p i =
              nd2 - 2 * (∑ i : V, d i * e i / p i) + ne2 := by
            dsimp only [nd2, ne2]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by
              have hp0 : p i ≠ 0 := ne_of_gt (hp_pos i)
              field_simp [hp0]; ring
          linarith
        -- Bound `- ∑ e_i M_{ij} d_j ≤ (3/2) * ne2`
        have hbilin_le : -∑ i : V, ∑ j : V, e i * M i j * d j ≤ (3 / 2 : ℝ) * ne2 := by
          have hshift : -∑ i : V, ∑ j : V, e i * M i j * d j =
              ∑ i : V, ∑ j : V, e i * ((3 / 2 : ℝ) - M i j) * d j := by
            have hzero : ∑ i : V, ∑ j : V, e i * (3 / 2 : ℝ) * d j = 0 := by
              have h1 : ∀ i : V, ∑ j : V, e i * (3 / 2 : ℝ) * d j = (e i * (3 / 2)) * ∑ j : V, d j :=
                fun i => (Finset.mul_sum _ _ _).symm
              simp_rw [h1, hd_sum, mul_zero, Finset.sum_const_zero]
            have hrew : ∀ i j : V, e i * ((3 / 2 : ℝ) - M i j) * d j =
                e i * (3 / 2 : ℝ) * d j - e i * M i j * d j := fun _ _ => by ring
            simp_rw [hrew, Finset.sum_sub_distrib, hzero, zero_sub]
          rw [hshift]
          have hM_bnd : ∀ i j : V, |((3 / 2 : ℝ) - M i j)| ≤ 3 / 2 := fun i j => by
            dsimp only [M]; rw [loadMatrix_apply]
            by_cases hij : i = j
            · subst hij; simp [D.loopless i]; norm_num
            · by_cases hadj : D.adj i j <;> simp [hij, hadj] <;> norm_num
          have habs : ∑ i : V, ∑ j : V, e i * ((3 / 2 : ℝ) - M i j) * d j ≤
              (3 / 2 : ℝ) * (∑ i : V, |e i|) * (∑ j : V, |d j|) := by
            calc ∑ i : V, ∑ j : V, e i * ((3 / 2 : ℝ) - M i j) * d j
                ≤ ∑ i : V, ∑ j : V, |e i * ((3 / 2 : ℝ) - M i j) * d j| :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
              _ ≤ ∑ i : V, ∑ j : V, (3 / 2 : ℝ) * |e i| * |d j| :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                    rw [abs_mul, abs_mul]
                    have h1 := mul_le_mul_of_nonneg_left (hM_bnd i j) (abs_nonneg (e i))
                    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (d j))
                    linarith
              _ = (3 / 2 : ℝ) * (∑ i : V, |e i|) * (∑ j : V, |d j|) := by
                  calc ∑ i : V, ∑ j : V, (3 / 2 : ℝ) * |e i| * |d j|
                      = ∑ i : V, ((3 / 2 : ℝ) * |e i|) * ∑ j : V, |d j| :=
                        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                    _ = (∑ i : V, (3 / 2 : ℝ) * |e i|) * (∑ j : V, |d j|) :=
                        (Finset.sum_mul _ _ _).symm
                    _ = (3 / 2 : ℝ) * (∑ i : V, |e i|) * (∑ j : V, |d j|) := by
                        rw [← Finset.mul_sum]
          -- Cauchy–Schwarz: `(∑ |e_i|)^2 ≤ ne2` and `(∑ |d_j|)^2 ≤ nd2 ≤ ne2`
          have hl1_cs : ∀ u : V → ℝ, (∑ i : V, |u i|) ^ 2 ≤ ∑ i : V, (u i) ^ 2 / p i := by
            intro u
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun i => Real.sqrt (p i)) (fun i => |u i| / Real.sqrt (p i))
            have h1 : ∀ i : V, Real.sqrt (p i) * (|u i| / Real.sqrt (p i)) = |u i| := fun i =>
              mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hp_pos i)))
            have h2 : ∑ i : V, (Real.sqrt (p i)) ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (le_of_lt (hp_pos _))]; exact hp_sum
            have h3 : ∀ i : V, (|u i| / Real.sqrt (p i)) ^ 2 = (u i) ^ 2 / p i := fun i => by
              rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt (hp_pos i))]
            simp_rw [h1, h3] at hcs
            rw [h2, one_mul] at hcs
            exact hcs
          have he1 : (∑ i : V, |e i|) ^ 2 ≤ ne2 := hl1_cs e
          have hd1 : (∑ j : V, |d j|) ^ 2 ≤ ne2 := le_trans (hl1_cs d) hnd2_le_ne2
          have hprod : (∑ i : V, |e i|) * (∑ j : V, |d j|) ≤ ne2 := by
            nlinarith [sq_nonneg ((∑ i : V, |e i|) - (∑ j : V, |d j|))]
          nlinarith
        nlinarith
      · -- Regime 2 (`σ > 4/3 > 7/6`): Cauchy–Schwarz with bounded range `-1/3 ≤ g i ≤ σ - 2/3`
        have hσ_big : 7 / 6 ≤ σ := by linarith
        have hwg_eq_dg : ∑ i : V, w i * g i = ∑ i : V, d i * g i := by
          have hpg : ∑ i : V, p i * g i = 0 := by
            have : ∑ i : V, p i * g i = (∑ i : V, x i * g i) / σ := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [p]; ring
            rw [this, sum_mul_inMass_sub_outMass_eq_zero, zero_div]
          have hrew : ∀ i : V, d i * g i = w i * g i - p i * g i := fun i => by dsimp only [d]; ring
          simp_rw [hrew, Finset.sum_sub_distrib, hpg, sub_zero]
        have hcs : (∑ i : V, d i * g i) ^ 2 ≤ nd2 * ∑ i : V, p i * (g i) ^ 2 := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i => d i / Real.sqrt (p i)) (fun i => Real.sqrt (p i) * g i)
          have hl : ∀ i : V, (d i / Real.sqrt (p i)) * (Real.sqrt (p i) * g i) = d i * g i := fun i => by
            have hsq0 : Real.sqrt (p i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hp_pos i))
            field_simp [hsq0]
          have hr1 : ∀ i : V, (d i / Real.sqrt (p i)) ^ 2 = (d i) ^ 2 / p i := fun i => by
            rw [div_pow, Real.sq_sqrt (le_of_lt (hp_pos i))]
          have hr2 : ∀ i : V, (Real.sqrt (p i) * g i) ^ 2 = p i * (g i) ^ 2 := fun i => by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (hp_pos i))]
          simp_rw [hl, hr1, hr2] at h1
          exact h1
        have hvar_g : ∑ i : V, p i * (g i) ^ 2 ≤ (σ - 2 / 3) / 3 := by
          have hpoint : ∀ i : V, (g i) ^ 2 ≤ (σ - 1) * g i + (σ - 2 / 3) / 3 := fun i => by
            have hsi_lt : s i < 1 / 3 := (hid3.2.2.2.2 i).2.2.1
            have hti_nn : 0 ≤ t i := mass_nonneg (fun u => le_of_lt (hx u)) _
            have hri_nn : 0 ≤ r i := mass_nonneg (fun u => le_of_lt (hx u)) _
            have hlow : -(1 / 3 : ℝ) ≤ g i := by dsimp only [g]; linarith
            have hhi : g i ≤ σ - 2 / 3 := by
              have hr_eq := hid3.1 i
              dsimp only [g]; linarith
            nlinarith
          have hpg : ∑ i : V, p i * g i = 0 := by
            have : ∑ i : V, p i * g i = (∑ i : V, x i * g i) / σ := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [p]; ring
            rw [this, sum_mul_inMass_sub_outMass_eq_zero, zero_div]
          calc ∑ i : V, p i * (g i) ^ 2
              ≤ ∑ i : V, p i * ((σ - 1) * g i + (σ - 2 / 3) / 3) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hpoint i) (le_of_lt (hp_pos i))
            _ = (σ - 1) * (∑ i : V, p i * g i) + ((σ - 2 / 3) / 3) * (∑ i : V, p i) := by
                have hrew : ∀ i : V, p i * ((σ - 1) * g i + (σ - 2 / 3) / 3) =
                    (σ - 1) * (p i * g i) + ((σ - 2 / 3) / 3) * p i := fun _ => by ring
                simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = (σ - 2 / 3) / 3 := by rw [hpg, hp_sum]; ring
        have hsq_le : (∑ i : V, w i * g i) ^ 2 ≤ (σ - 1) ^ 2 := by
          rw [hwg_eq_dg]
          calc (∑ i : V, d i * g i) ^ 2
              ≤ nd2 * ∑ i : V, p i * (g i) ^ 2 := hcs
            _ ≤ ne2 * ((σ - 2 / 3) / 3) :=
                mul_le_mul hnd2_le_ne2 hvar_g
                  (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hp_pos i)) (sq_nonneg _))
                  hne2_nn
            _ ≤ (σ - 1) * ((σ - 2 / 3) / 3) := by nlinarith
            _ ≤ (σ - 1) ^ 2 := by nlinarith
        nlinarith
    -- Convert `wᵀ g ≤ σ - 1` into `0 ≤ ∑ x i * φ (z i) * (r i - s i)`
    have hsum_eq : ∑ i : V, x i * φ (z i) * (r i - s i) = Wφ * ((σ - 1) - ∑ i : V, w i * g i) := by
      have hrew : ∀ i : V, x i * φ (z i) * (r i - s i) =
          (x i * φ (z i)) * (σ - 1) - Wφ * (w i * g i) := fun i => by
        rw [hid3.1 i]
        dsimp only [w, g]
        have hW0 : Wφ ≠ 0 := ne_of_gt hWφ_pos
        field_simp [hW0]; ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hsum_eq]
    exact mul_nonneg (le_of_lt hWφ_pos) (by linarith)
  have hden_pos : ∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
      0 < ∑ i : V, x i * s i * φ (z i) := fun φ hφ_pos =>
    Finset.sum_pos (fun i _ => mul_pos (mul_pos (hx i) (hs_pos i)) (hφ_pos _ (hz_pos i)))
      Finset.univ_nonempty
  -- Part (b) full statement
  have hpartB : ∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
      (∀ u v, 0 < u → u ≤ v → φ u ≤ φ v) →
      (∀ u v, 0 < u → u ≤ v → φ v / v ≤ φ u / u) →
      0 ≤ tiltedScore D x z φ := fun φ h1 h2 h3 =>
    div_nonneg (hmonotone_tilt φ h1 h2 h3) (le_of_lt (hden_pos φ h1))
  -- Part (c): full `[0, 2]` power window
  have hpartC : ∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x h β ∧ 0 ≤ tiltedScore D x z (fun u => u ^ β) := by
    intro β hβ0 hβ2
    have hz_eq : ∀ i, z i = dualLambda π s * h i := fun i => by
      dsimp only [z, h, normPotential, dualProb, dualMeasure, dualPotential]
      have h1 : x i ≠ 0 := ne_of_gt (hx i)
      have h2 : s i ≠ 0 := ne_of_gt (hs_pos i)
      have h3 : dualLambda π s ≠ 0 := ne_of_gt hΛ_pos
      field_simp [h1, h2, h3]
    have hU_rel : ∑ i : V, x i * (z i) ^ β * (r i - s i) =
        (dualLambda π s) ^ β * powerScore D x h β := by
      unfold powerScore
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz_eq i, Real.mul_rpow (le_of_lt hΛ_pos) (le_of_lt (hh_pos i))]
      ring
    have hΛβ_pos : 0 < (dualLambda π s) ^ β := Real.rpow_pos_of_pos hΛ_pos β
    by_cases hβ1 : β ≤ 1
    · have hnum : 0 ≤ ∑ i : V, x i * (z i) ^ β * (r i - s i) :=
        hmonotone_tilt (fun u => u ^ β)
          (fun u hu => Real.rpow_pos_of_pos hu β)
          (fun u v hu huv => Real.rpow_le_rpow (le_of_lt hu) huv hβ0)
          (fun u v hu huv => by
            have hv : 0 < v := lt_of_lt_of_le hu huv
            have hrw : ∀ w : ℝ, 0 < w → w ^ β / w = w ^ (β - 1) := fun w hw => by
              calc w ^ β / w = w ^ β / w ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = w ^ (β - 1) := (Real.rpow_sub hw β 1).symm
            rw [hrw u hu, hrw v hv]
            have hp : u ^ (1 - β) ≤ v ^ (1 - β) :=
              Real.rpow_le_rpow (le_of_lt hu) huv (by linarith)
            have hinv := inv_anti₀ (Real.rpow_pos_of_pos hu (1 - β)) hp
            rw [← Real.rpow_neg (le_of_lt hu), ← Real.rpow_neg (le_of_lt hv)] at hinv
            simpa [neg_sub] using hinv)
      have hU_nn : 0 ≤ powerScore D x h β := by
        rw [hU_rel] at hnum
        exact nonneg_of_mul_nonneg_right hnum hΛβ_pos
      exact ⟨hU_nn, div_nonneg hnum (le_of_lt (hden_pos (fun u => u ^ β)
        (fun u hu => Real.rpow_pos_of_pos hu β)))⟩
    · have h1β : 1 ≤ β := le_of_not_ge hβ1
      have ⟨hE_nn, hU_ge⟩ := power_ge_one_lower_bound hOr hx hO hload hπ_pos hPπ h1β hβ2
      have hU_nn : 0 ≤ powerScore D x h β := by linarith
      have hnum : 0 ≤ ∑ i : V, x i * (z i) ^ β * (r i - s i) := by
        rw [hU_rel]; exact mul_nonneg (le_of_lt hΛβ_pos) hU_nn
      exact ⟨hU_nn, div_nonneg hnum (le_of_lt (hden_pos (fun u => u ^ β)
        (fun u hu => Real.rpow_pos_of_pos hu β)))⟩
  have hS_nn : 0 ≤ stationaryScore D x π := by
    have h1 := (hpartC 1 zero_le_one (by norm_num)).1
    have h2 := stationary_score_eq_one_sub_quad_add_correction hOr hx hO hload hπ_pos hPπ
    have h3 := stationaryStepCorrection_nonneg hOr hx hO hload hπ_pos hPπ
    have hdiv : 0 ≤ stationaryScore D x π / dualLambda π s := by linarith
    exact (div_nonneg_iff.mp hdiv).elim (fun ⟨ha, _⟩ => ha) (fun ⟨_, hb⟩ => by linarith)
  exact ⟨hσ_ge1, hpartB, hpartC, hS_nn⟩

end Pillar2QuadraticAndPowerWindow

/-! ## Section 3: Universal Four-Step Stationary Concentration & Regular-Fiber Composition Closure -/

section Pillar3ConcentrationAndComposition

variable {V : Type*}

/-- Stationary `m`-step Markov walk probability `p (w 0) * ∏_{t : Fin m} P (w t) (w (t+1))`. -/
private noncomputable def walkProb [Fintype V] (P : Matrix V V ℝ) (p : V → ℝ)
    (m : ℕ) (w : Fin (m + 1) → V) : ℝ :=
  p (w 0) * ∏ t : Fin m, P (w t.castSucc) (w t.succ)

private lemma walkProb_nonneg [Fintype V] {P : Matrix V V ℝ} {p : V → ℝ}
    (hP : IsNonneg P) (hp : ∀ i, 0 < p i) (m : ℕ) (w : Fin (m + 1) → V) :
    0 ≤ walkProb P p m w :=
  mul_nonneg (le_of_lt (hp (w 0))) (Finset.prod_nonneg fun _ _ => hP _ _)

private lemma walkProb_pos_iff [Fintype V] {D : Digraph V} {X p : V → ℝ}
    (hX : ∀ v, 0 < X v) (hO : ∀ v, (outNbhd D v).Nonempty) (hp : ∀ i, 0 < p i)
    (m : ℕ) (w : Fin (m + 1) → V) :
    0 < walkProb (weightBiasedMarkov D X) p m w ↔
      ∀ t : Fin m, D.adj (w t.castSucc) (w t.succ) := by
  unfold walkProb
  have hPnn := weightBiasedMarkov_isNonneg (D := D) hX
  constructor
  · intro hpos t
    have hprod_pos : 0 < ∏ s : Fin m, weightBiasedMarkov D X (w s.castSucc) (w s.succ) :=
      pos_of_mul_pos_right hpos (le_of_lt (hp (w 0)))
    have ht_pos : 0 < weightBiasedMarkov D X (w t.castSucc) (w t.succ) := by
      by_contra hle
      have h0 : weightBiasedMarkov D X (w t.castSucc) (w t.succ) = 0 :=
        le_antisymm (le_of_not_gt hle) (hPnn _ _)
      have hp0 : ∏ s : Fin m, weightBiasedMarkov D X (w s.castSucc) (w s.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    exact (weightBiasedMarkov_pos_iff hX hO _ _).1 ht_pos
  · intro hadj
    exact mul_pos (hp (w 0))
      (Finset.prod_pos fun t _ => (weightBiasedMarkov_pos_iff hX hO _ _).2 (hadj t))

/-- Exact 1-point marginal law of `w k` under the stationary `m`-step Markov walk measure. -/
private lemma walkProb_marginal_at [Fintype V] {P : Matrix V V ℝ} {p : V → ℝ}
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hPp : Pᵀ *ᵥ p = p) :
    ∀ (m : ℕ) (k : Fin (m + 1)) (f : V → ℝ),
      ∑ w : Fin (m + 1) → V, walkProb P p m w * f (w k) = ∑ i : V, p i * f i := by
  intro m
  induction m with
  | zero =>
    intro k f
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    let e : (Fin 1 → V) ≃ V :=
      { toFun := fun w => w 0
        invFun := fun v _ => v
        left_inv := fun w => funext fun i => by
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi]
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => by simp [e, walkProb]
  | succ m ih =>
    intro k f
    let e : ((Fin (m + 1) → V) × V) ≃ (Fin (m + 2) → V) :=
      { toFun := fun q => Fin.snoc (α := fun _ => V) q.1 q.2
        invFun := fun w => (fun i => w i.castSucc, w (Fin.last (m + 1)))
        left_inv := fun ⟨w0, y⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp
        right_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [Fin.snoc_castSucc] }
    have hwp : ∀ (w0 : Fin (m + 1) → V) (y : V),
        walkProb P p (m + 1) (Fin.snoc (α := fun _ => V) w0 y) =
          walkProb P p m w0 * P (w0 (Fin.last m)) y := fun w0 y => by
      unfold walkProb
      rw [Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ => V) w0 y 0 = w0 0 := by simp
      have hlast : Fin.snoc (α := fun _ => V) w0 y (Fin.last m).castSucc = w0 (Fin.last m) :=
        Fin.snoc_castSucc (α := fun _ => V) y w0 (Fin.last m)
      have hlast2 : Fin.snoc (α := fun _ => V) w0 y (Fin.last m).succ = y := by
        simp [Fin.succ_last]
      have hmid : ∀ t : Fin m,
          P (Fin.snoc (α := fun _ => V) w0 y t.castSucc.castSucc)
            (Fin.snoc (α := fun _ => V) w0 y t.castSucc.succ) =
            P (w0 t.castSucc) (w0 t.succ) := fun t => by
        have h1 : Fin.snoc (α := fun _ => V) w0 y t.castSucc.castSucc = w0 t.castSucc :=
          Fin.snoc_castSucc (α := fun _ => V) y w0 t.castSucc
        have h2 : t.castSucc.succ = t.succ.castSucc := by ext; simp
        rw [h1, h2, Fin.snoc_castSucc]
      rw [h0, hlast, hlast2, Finset.prod_congr rfl fun t _ => hmid t]
      ring
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hrew : ∀ w0 : Fin (m + 1) → V,
          ∑ y : V, walkProb P p (m + 1) (e (w0, y)) * f (e (w0, y) (Fin.last (m + 1))) =
            walkProb P p m w0 * (∑ y : V, P (w0 (Fin.last m)) y * f y) := fun w0 => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have he : e (w0, y) = Fin.snoc (α := fun _ => V) w0 y := rfl
        rw [he, hwp w0 y, Fin.snoc_last]; ring
      rw [Finset.sum_congr rfl fun w0 _ => hrew w0, ih (Fin.last m) (fun u => ∑ y : V, P u y * f y)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy := congrFun hPp y
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hy
      calc ∑ i : V, p i * (P i y * f y)
          = (∑ i : V, P i y * p i) * f y := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = p y * f y := by rw [hy]
    · have hrew : ∀ w0 : Fin (m + 1) → V,
          ∑ y : V, walkProb P p (m + 1) (e (w0, y)) * f (e (w0, y) k'.castSucc) =
            walkProb P p m w0 * f (w0 k') := fun w0 => by
        have hstep1 : ∀ y : V,
            walkProb P p (m + 1) (e (w0, y)) * f (e (w0, y) k'.castSucc) =
              (walkProb P p m w0 * f (w0 k')) * P (w0 (Fin.last m)) y := fun y => by
          have he : e (w0, y) = Fin.snoc (α := fun _ => V) w0 y := rfl
          rw [he, hwp w0 y, Fin.snoc_castSucc]; ring
        rw [Finset.sum_congr rfl fun y _ => hstep1 y, ← Finset.mul_sum]
        have hsum1 := congrFun hP1 (w0 (Fin.last m))
        simp only [Matrix.mulVec, dotProduct, mul_one] at hsum1
        rw [hsum1, mul_one]
      rw [Finset.sum_congr rfl fun w0 _ => hrew w0]
      exact ih k' f

private lemma walkProb_sum_eq_one [Fintype V] {P : Matrix V V ℝ} {p : V → ℝ}
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hPp : Pᵀ *ᵥ p = p)
    (hp_sum : ∑ i : V, p i = 1) (m : ℕ) :
    ∑ w : Fin (m + 1) → V, walkProb P p m w = 1 := by
  have h := walkProb_marginal_at hP1 hPp m 0 (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, hp_sum]

/-- Extract a directed walk `ReachIn D (b - a) (w a) (w b)` along a valid walk `w`. -/
private lemma walk_reachIn_sub {D : Digraph V} {m : ℕ} {w : Fin (m + 1) → V}
    (hw : ∀ t : Fin m, D.adj (w t.castSucc) (w t.succ))
    {a b : Fin (m + 1)} (hab : a.val ≤ b.val) :
    ReachIn D (b.val - a.val) (w a) (w b) := by
  suffices ∀ d : ℕ, ∀ (a : Fin (m + 1)) (h : a.val + d ≤ m),
      ReachIn D d (w a) (w ⟨a.val + d, by omega⟩) by
    have h1 := this (b.val - a.val) a (by omega)
    have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
      ext; dsimp; omega
    rwa [hfin] at h1
  intro d
  induction d with
  | zero => intro a _; change w a = w ⟨a.val + 0, _⟩; rfl
  | succ d ih =>
    intro a h
    have h1 : (⟨a.val, by omega⟩ : Fin m).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.val, by omega⟩ : Fin m).succ = ⟨a.val + 1, by omega⟩ := Fin.ext rfl
    have hadj : D.adj (w a) (w ⟨a.val + 1, by omega⟩) := by
      simpa only [h1, h2] using hw ⟨a.val, by omega⟩
    have hrest := ih ⟨a.val + 1, by omega⟩ (by dsimp; omega)
    have hfin : (⟨a.val + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨a.val + (d + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hfin] at hrest
    exact ⟨w ⟨a.val + 1, by omega⟩, hadj, hrest⟩

/-- **Universal All-`q` Markov Stationary Probability Ceiling (`p v ≤ 1 / (q + 1)`):**
For ALL `q : ℕ`, ANY finite `QFree D q` digraph (no strong connectivity assumption!), and ANY
Markov transition matrix `P` supported on `D` (`0 < P i j → D.adj i j`) with stationary probability
distribution `p` (`p ≥ 0`, `∑ p = 1`, `Pᵀ *ᵥ p = p`), every vertex satisfies
`p v ≤ 1 / ((q : ℝ) + 1)` and hence `q + 1 ≤ Fintype.card V`. -/
theorem qStep_stationary_prob_le_inv_succ [Fintype V] {D : Digraph V} {q : ℕ}
    (hQ : QFree D q) {P : Matrix V V ℝ} {p : V → ℝ}
    (hP_nn : IsNonneg P) (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (hP_supp : ∀ i j : V, 0 < P i j → D.adj i j)
    (hp_nn : ∀ i : V, 0 ≤ p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : Pᵀ *ᵥ p = p) :
    (∀ v : V, p v ≤ 1 / ((q : ℝ) + 1)) ∧ q + 1 ≤ Fintype.card V := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hle_inv : ∀ v : V, p v ≤ 1 / ((q : ℝ) + 1) := by
    intro v
    have hqp : ((q : ℝ) + 1) * p v =
        ∑ w : Fin (q + 1) → V, walkProb P p q w *
          ∑ k : Fin (q + 1), if w k = v then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin (q + 1),
          ∑ w : Fin (q + 1) → V, walkProb P p q w * (if w k = v then (1 : ℝ) else 0) = p v := fun k => by
        rw [walkProb_marginal_at hP1 hPp q k (fun u => if u = v then (1 : ℝ) else 0)]
        rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hiv; simp [hiv]
        · intro h; exact (h (Finset.mem_univ v)).elim
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hle1 : ∑ w : Fin (q + 1) → V, walkProb P p q w *
          ∑ k : Fin (q + 1), (if w k = v then (1 : ℝ) else 0) ≤
        ∑ w : Fin (q + 1) → V, walkProb P p q w := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hw_nn : 0 ≤ walkProb P p q w :=
        mul_nonneg (hp_nn (w 0)) (Finset.prod_nonneg fun _ _ => hP_nn _ _)
      rcases eq_or_lt_of_le hw_nn with h0 | hpos
      · rw [← h0, zero_mul]
      · have hw_adj : ∀ t : Fin q, D.adj (w t.castSucc) (w t.succ) := fun t => by
          apply hP_supp
          by_contra hle
          have hzero : P (w t.castSucc) (w t.succ) = 0 :=
            le_antisymm (le_of_not_gt hle) (hP_nn _ _)
          have hprod0 : ∏ s : Fin q, P (w s.castSucc) (w s.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) hzero
          have hwp0 : walkProb P p q w = 0 := by unfold walkProb; rw [hprod0, mul_zero]
          linarith
        have hw_inj : Function.Injective w := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hr := walk_reachIn_sub hw_adj (le_of_lt hlt)
            rw [hab] at hr
            exact hQ (b.val - a.val) (by omega) (by omega) ⟨w b, hr⟩
          · have hr := walk_reachIn_sub hw_adj (le_of_lt hgt)
            rw [hab] at hr
            exact hQ (a.val - b.val) (by omega) (by omega) ⟨w b, hr⟩
        have hsum_le1 : ∑ k : Fin (q + 1), (if w k = v then (1 : ℝ) else 0) ≤ 1 := by
          by_cases hex : ∃ k₀ : Fin (q + 1), w k₀ = v
          · obtain ⟨k₀, hk₀⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro k _ hkne
              have : w k ≠ v := fun h => hkne (hw_inj (h.trans hk₀.symm))
              simp [this]
            · intro h; exact (h (Finset.mem_univ k₀)).elim
          · push Not at hex
            have h0 : ∑ k : Fin (q + 1), (if w k = v then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [hex k]
            linarith
        nlinarith
    rw [walkProb_sum_eq_one hP1 hPp hp_sum q] at hle1
    rw [le_div_iff₀ hq1_pos]
    linarith
  have hcard : q + 1 ≤ Fintype.card V := by
    have hsum_le : (1 : ℝ) ≤ (Fintype.card V : ℝ) * (1 / ((q : ℝ) + 1)) := by
      calc (1 : ℝ) = ∑ v : V, p v := hp_sum.symm
        _ ≤ ∑ _v : V, (1 / ((q : ℝ) + 1)) := Finset.sum_le_sum fun v _ => hle_inv v
        _ = (Fintype.card V : ℝ) * (1 / ((q : ℝ) + 1)) := by simp
    have hq_le : ((q + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h1 : (1 : ℝ) * ((q : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by
        have := (mul_le_mul_of_nonneg_right hsum_le (le_of_lt hq1_pos))
        rw [mul_assoc, one_div_mul_cancel (ne_of_gt hq1_pos), mul_one] at this
        exact this
      push_cast; linarith
    exact_mod_cast hq_le
  exact ⟨hle_inv, hcard⟩

/-- **Four-Step Stationary Probability Ceiling (`p v ≤ 1 / 4`, `q = 3` Specialization):**
On any `QFree(3)` strongly connected digraph (`|V| ≥ 2`) with `X > 0`, every stationary probability
of `weightBiasedMarkov D X` satisfies `p v ≤ 1 / 4` (hence `4 ≤ |V|`). -/
theorem fourStep_stationary_prob_le_quarter [Fintype V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {X p : V → ℝ} (hX : ∀ i, 0 < X i) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p) :
    (∀ v : V, p v ≤ 1 / 4) ∧ 4 ≤ Fintype.card V := by
  have h := qStep_stationary_prob_le_inv_succ hQ (weightBiasedMarkov_isNonneg hX)
    (weightBiasedMarkov_mulVec_ones hX (strong_card_ge_two_nbhd_nonempty hcard hSC).1)
    (fun i j hij => (weightBiasedMarkov_pos_iff hX (strong_card_ge_two_nbhd_nonempty hcard hSC).1 i j).1 hij)
    (fun i => le_of_lt (hp_pos i)) hp_sum hPp
  norm_num at h
  exact h

/-- In a `QFree(q)` digraph (`1 ≤ q`), any directed `(q + 1)`-cycle is chordless and induced. -/
private lemma qFree_succCycle_adj_iff {D : Digraph V} {q : ℕ} (hq : 1 ≤ q) (hQ : QFree D q)
    {u : Fin (q + 1) → V}
    (hu_cyc : ∀ k : Fin (q + 1), D.adj (u k) (u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩))
    (k l : Fin (q + 1)) : D.adj (u k) (u l) ↔ l.val = (k.val + 1) % (q + 1) := by
  have hcyc_reach : ∀ (t : ℕ) (a : Fin (q + 1)),
      ReachIn D t (u a) (u ⟨(a.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    induction t with
    | zero =>
      intro a
      have hfin : (⟨(a.val + 0) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rw [hfin]; rfl
    | succ t ih =>
      intro a
      let b : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(b.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) =
          ⟨(a.val + (t + 1)) % (q + 1), Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp only [b]
        rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]
      exact ⟨u b, hu_cyc a, hfin ▸ ih b⟩
  constructor
  · intro hadj
    by_contra hne
    by_cases hlk : l = k
    · subst hlk; exact D.loopless _ hadj
    · let t : ℕ := (k.val + (q + 1) - l.val) % (q + 1)
      have ht_lt : t < q + 1 := Nat.mod_lt _ (by omega)
      have ht_ne0 : t ≠ 0 := by
        intro h0
        have heq_val : l.val = k.val := by
          by_cases hle : l.val ≤ k.val
          · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
            have h2 : t = k.val - l.val := by
              dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2 : t = k.val + (q + 1) - l.val := by
              dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
            omega
        exact hlk (Fin.ext heq_val)
      have ht_neq : t ≠ q := by
        intro hqeq
        have heq_next : l.val = (k.val + 1) % (q + 1) := by
          by_cases hle : l.val ≤ k.val
          · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
            have h2 : t = k.val - l.val := by
              dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hk_eq : k.val = q := by omega
            have hl_eq : l.val = 0 := by omega
            rw [hl_eq, hk_eq, Nat.mod_self]
          · have h2 : t = k.val + (q + 1) - l.val := by
              dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
            have hl_eq : l.val = k.val + 1 := by omega
            rw [hl_eq, Nat.mod_eq_of_lt (by omega)]
        exact hne heq_next
      have hlt_eq : (l.val + t) % (q + 1) = k.val := by
        by_cases hle : l.val ≤ k.val
        · have h1 : k.val + (q + 1) - l.val = (k.val - l.val) + (q + 1) := by omega
          have h2 : t = k.val - l.val := by
            dsimp only [t]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2, show l.val + (k.val - l.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        · have h2 : t = k.val + (q + 1) - l.val := by
            dsimp only [t]; exact Nat.mod_eq_of_lt (by omega)
          rw [h2, show l.val + (k.val + (q + 1) - l.val) = k.val + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hreach : ReachIn D t (u l) (u k) := by
        have hr := hcyc_reach t l
        have hfin : (⟨(l.val + t) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = k :=
          Fin.ext hlt_eq
        rwa [hfin] at hr
      exact hQ (t + 1) (by omega) (by omega) ⟨u k, ⟨u l, hadj, hreach⟩⟩
  · intro heq
    have hfin : l = ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
    rw [hfin]; exact hu_cyc k

/-- Helper for `(q + 1)`-step concentration: when the tail mass outside a `(q + 1)`-vertex set `Top`
satisfies `δ < 1 / (q + 2)`, `Top` spans an induced chordless directed `(q + 1)`-cycle and the
expected edge-escape weight `∑ i, ∑ j, p i * P i j * (1 - P i j)` is at most `3 * δ`. -/
private lemma qStep_escape_bound [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree D q) {X p : V → ℝ} (hX : ∀ i, 0 < X i)
    (hO : ∀ v, (outNbhd D v).Nonempty)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p)
    {Top : Finset V} (hTop_card : Top.card = q + 1)
    (hδ_lt : (∑ i ∈ Finset.univ \ Top, p i) < 1 / ((q : ℝ) + 2)) :
    ∃ u : Fin (q + 1) → V, Function.Injective u ∧ Top = Finset.univ.image u ∧
      (∀ k l : Fin (q + 1), D.adj (u k) (u l) ↔ l.val = (k.val + 1) % (q + 1)) ∧
      ∑ i : V, ∑ j : V, p i * weightBiasedMarkov D X i j * (1 - weightBiasedMarkov D X i j) ≤
        3 * ∑ i ∈ Finset.univ \ Top, p i := by
  let P := weightBiasedMarkov D X
  let Rest : Finset V := Finset.univ \ Top
  set δ : ℝ := ∑ i ∈ Rest, p i
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hO
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have hex_walk : ∃ w : Fin (q + 2) → V,
      (∀ t : Fin (q + 1), D.adj (w t.castSucc) (w t.succ)) ∧ ∀ t : Fin (q + 2), w t ∈ Top := by
    by_contra hno
    push Not at hno
    have h1 : (1 : ℝ) ≤ ∑ w : Fin (q + 2) → V, walkProb P p (q + 1) w *
        ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 := by
      conv_lhs => rw [← walkProb_sum_eq_one hP1 hPp hp_sum (q + 1)]
      refine Finset.sum_le_sum fun w _ => ?_
      rcases eq_or_lt_of_le (walkProb_nonneg hPnn hp_pos (q + 1) w) with h0 | hpos
      · rw [← h0, zero_mul]
      · obtain ⟨t₀, ht₀⟩ := hno w ((walkProb_pos_iff hX hO hp_pos (q + 1) w).1 hpos)
        have ht₀R : w t₀ ∈ Rest := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ht₀⟩
        have hge1 : (1 : ℝ) ≤ ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun t : Fin (q + 2) => if w t ∈ Rest then (1 : ℝ) else 0)
            (fun t _ => by split_ifs <;> norm_num) (Finset.mem_univ t₀)
          simpa [ht₀R] using this
        calc walkProb P p (q + 1) w = walkProb P p (q + 1) w * 1 := (mul_one _).symm
          _ ≤ walkProb P p (q + 1) w * ∑ t : Fin (q + 2), if w t ∈ Rest then (1 : ℝ) else 0 :=
              mul_le_mul_of_nonneg_left hge1 (le_of_lt hpos)
    have h2 : ∑ w : Fin (q + 2) → V, walkProb P p (q + 1) w *
        ∑ t : Fin (q + 2), (if w t ∈ Rest then (1 : ℝ) else 0) = ((q : ℝ) + 2) * δ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin (q + 2),
          ∑ w : Fin (q + 2) → V, walkProb P p (q + 1) w *
            (if w t ∈ Rest then (1 : ℝ) else 0) = δ := fun t => by
        rw [walkProb_marginal_at hP1 hPp (q + 1) t (fun u => if u ∈ Rest then (1 : ℝ) else 0)]
        dsimp only [δ]
        have hfilt : Finset.univ.filter (fun i : V => i ∈ Rest) = Rest := by ext i; simp
        have hrew : ∀ i : V, p i * (if i ∈ Rest then (1 : ℝ) else 0) =
            if i ∈ Rest then p i else 0 := fun i => by split_ifs <;> ring
        simp_rw [hrew, ← Finset.sum_filter, hfilt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hmul_lt : ((q : ℝ) + 2) * δ < 1 := by
      have := (lt_div_iff₀ hq2_pos).1 hδ_lt
      linarith
    linarith
  obtain ⟨w, hw_adj, hw_top⟩ := hex_walk
  have hcard_lt : Fintype.card {x : V // x ∈ Top} < Fintype.card (Fin (q + 2)) := by
    rw [Fintype.card_coe, hTop_card, Fintype.card_fin]; omega
  obtain ⟨a, b, hab_ne, hwab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (q + 2) => (⟨w t, hw_top t⟩ : {x : V // x ∈ Top})) hcard_lt
  have hw_eq : w a = w b := congrArg Subtype.val hwab
  have hw0last : w 0 = w (Fin.last (q + 1)) := by
    have hgap : ∀ x y : Fin (q + 2), x.val < y.val → w x = w y →
        x = 0 ∧ y = Fin.last (q + 1) := fun x y hlt hxy => by
      have hge : q + 1 ≤ y.val - x.val := by
        by_contra hle
        have hr := walk_reachIn_sub hw_adj (le_of_lt hlt)
        rw [hxy] at hr
        exact hQ (y.val - x.val) (by omega) (by omega) ⟨w y, hr⟩
      have hy_lt : y.val < q + 2 := y.isLt
      exact ⟨Fin.ext (by change x.val = 0; omega), Fin.ext (by change y.val = q + 1; omega)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · obtain ⟨ha0, hblast⟩ := hgap a b hlt hw_eq
      rw [← ha0, ← hblast]; exact hw_eq
    · obtain ⟨hb0, halast⟩ := hgap b a hgt hw_eq.symm
      rw [← hb0, ← halast]; exact hw_eq.symm
  let u : Fin (q + 1) → V := fun k => w k.castSucc
  have hu_inj : Function.Injective u := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hr := walk_reachIn_sub hw_adj (a := x.castSucc) (b := y.castSucc) (le_of_lt hlt)
      change ReachIn D (y.val - x.val) (u x) (u y) at hr
      rw [hxy] at hr
      exact hQ (y.val - x.val) (by omega) (by omega) ⟨u y, hr⟩
    · have hr := walk_reachIn_sub hw_adj (a := y.castSucc) (b := x.castSucc) (le_of_lt hgt)
      change ReachIn D (x.val - y.val) (u y) (u x) at hr
      rw [hxy] at hr
      exact hQ (x.val - y.val) (by omega) (by omega) ⟨u y, hr⟩
  have hTop_eq_u : Top = Finset.univ.image u := by
    have hsub : Finset.univ.image u ⊆ Top := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact hw_top k.castSucc
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hTop_card])).symm
  have hu_cyc : ∀ k : Fin (q + 1),
      D.adj (u k) (u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk : k.val < q
    · have hmod : (k.val + 1) % (q + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)).castSucc = k.succ := by
        ext; simp [hmod]
      dsimp only [u]; rw [hfin]; exact hw_adj k
    · have hkq : k.val = q := by omega
      have hmod : (k.val + 1) % (q + 1) = 0 := by rw [hkq, Nat.mod_self]
      have hfin0 : (⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)).castSucc = 0 := by
        ext; simp [hmod]
      have hfinL : k.succ = Fin.last (q + 1) := by ext; simp [Fin.last, hkq]
      dsimp only [u]; rw [hfin0, hw0last, ← hfinL]; exact hw_adj k
  have hu_adj_iff : ∀ k l : Fin (q + 1), D.adj (u k) (u l) ↔ l.val = (k.val + 1) % (q + 1) :=
    qFree_succCycle_adj_iff hq hQ hu_cyc
  have hE_oneSubP : ∑ i : V, ∑ j : V, p i * P i j * (1 - P i j) ≤ 3 * δ := by
    have hlhs : ∑ i : V, ∑ j : V, p i * P i j * (1 - P i j) =
        ∑ i : V, p i * (1 - ∑ j : V, (P i j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrew : ∀ j : V, p i * P i j * (1 - P i j) = p i * P i j - p i * (P i j) ^ 2 :=
        fun _ => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hi := congrFun hP1 i
      simp only [Matrix.mulVec, dotProduct, mul_one] at hi
      rw [hi]; ring
    rw [hlhs]
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have hsplit : ∑ i : V, p i * (1 - ∑ j : V, (P i j) ^ 2) =
        (∑ i ∈ Top, p i * (1 - ∑ j : V, (P i j) ^ 2)) +
        ∑ i ∈ Rest, p i * (1 - ∑ j : V, (P i j) ^ 2) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, huniv]
    rw [hsplit]
    have hRest_le' : ∑ i ∈ Rest, p i * (1 - ∑ j : V, (P i j) ^ 2) ≤ δ := by
      calc ∑ i ∈ Rest, p i * (1 - ∑ j : V, (P i j) ^ 2)
          ≤ ∑ i ∈ Rest, p i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (P i j)])
              (le_of_lt (hp_pos i))
        _ = δ := by simp [δ]
    have hTop_le' : ∑ i ∈ Top, p i * (1 - ∑ j : V, (P i j) ^ 2) ≤ 2 * δ := by
      have hpt : ∀ i ∈ Top, 1 - ∑ j : V, (P i j) ^ 2 ≤ 2 * ∑ j ∈ Rest, P i j := by
        intro i hi
        rw [hTop_eq_u] at hi
        rcases Finset.mem_image.1 hi with ⟨k, _, rfl⟩
        let nxt : V := u ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
        have hnxt_top : nxt ∈ Top := by
          rw [hTop_eq_u]; exact Finset.mem_image.2 ⟨⟨(k.val + 1) % (q + 1), _⟩, Finset.mem_univ _, rfl⟩
        have htop_sum_P : ∑ j ∈ Top, P (u k) j = P (u k) nxt := by
          rw [Finset.sum_eq_single nxt]
          · intro j hjTop hjne
            rw [hTop_eq_u] at hjTop
            rcases Finset.mem_image.1 hjTop with ⟨l, _, rfl⟩
            have hnotadj : ¬ D.adj (u k) (u l) := by
              intro hadj
              have hl := (hu_adj_iff k l).1 hadj
              exact hjne (congrArg u (Fin.ext hl))
            dsimp only [P, weightBiasedMarkov, Matrix.of_apply]
            simp only [hnotadj, ↓reduceIte]
          · intro h; exact (h hnxt_top).elim
        have h1_eq : 1 - P (u k) nxt = ∑ j ∈ Rest, P (u k) j := by
          have hi1 := congrFun hP1 (u k)
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
          have hsp : ∑ j : V, P (u k) j = (∑ j ∈ Top, P (u k) j) + ∑ j ∈ Rest, P (u k) j := by
            rw [← huniv, Finset.sum_union disjoint_sdiff_self_right]
          linarith
        have hP_le1 : P (u k) nxt ≤ 1 := by
          have := Finset.single_le_sum (fun j _ => hPnn (u k) j) (Finset.mem_univ nxt)
          have hi1 := congrFun hP1 (u k)
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
          linarith
        have hsq_ge : (P (u k) nxt) ^ 2 ≤ ∑ j : V, (P (u k) j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (P (u k) j)) (Finset.mem_univ nxt)
        have hP_nn : 0 ≤ P (u k) nxt := hPnn (u k) nxt
        nlinarith
      calc ∑ i ∈ Top, p i * (1 - ∑ j : V, (P i j) ^ 2)
          ≤ ∑ i ∈ Top, p i * (2 * ∑ j ∈ Rest, P i j) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (le_of_lt (hp_pos i))
        _ = 2 * ∑ i ∈ Top, ∑ j ∈ Rest, p i * P i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by
              calc p i * (2 * ∑ j ∈ Rest, P i j) = (2 * p i) * ∑ j ∈ Rest, P i j := by ring
                _ = ∑ j ∈ Rest, (2 * p i) * P i j := Finset.mul_sum _ _ _
                _ = ∑ j ∈ Rest, 2 * (p i * P i j) := Finset.sum_congr rfl fun j _ => by ring
                _ = 2 * ∑ j ∈ Rest, p i * P i j := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ i : V, ∑ j ∈ Rest, p i * P i j := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_univ_sum_of_nonneg fun i =>
              Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hp_pos i)) (hPnn i j)
        _ = 2 * δ := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := congrFun hPp j
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
            have hcomm : ∑ i : V, p i * P i j = ∑ i : V, P i j * p i :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [hcomm, hj]
    linarith
  exact ⟨u, hu_inj, hTop_eq_u, hu_adj_iff, hE_oneSubP⟩

/-- Helper for all-`q` `(q + 1)`-step concentration (`3 ≤ q`): stationary contraction bound on
`Ec = ∑ p_i |c_i - 1/(q+1)|` and the resulting `(q+1)/q`-centered squared-deviation bound for
`b_i = (1 - c_i)⁻¹`. -/
private lemma qStep_contraction_bound [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hq : 3 ≤ q) {X lam p : V → ℝ} (hX : ∀ i, 0 < X i) (hO : ∀ v, (outNbhd D v).Nonempty)
    (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + (q : ℝ) * outMass D X i = 1)
    (hc_bnds : ∀ i, 0 ≤ lam i * X i ∧ lam i * X i ≤ 1 / (q : ℝ))
    (hp_pos : ∀ i, 0 < p i) (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p)
    {δ : ℝ}
    (hE_oneSubP : ∑ i : V, ∑ j : V, p i * weightBiasedMarkov D X i j *
      (1 - weightBiasedMarkov D X i j) ≤ 3 * δ) :
    let Q : ℝ := (q : ℝ)
    (∑ i : V, p i * |lam i * X i - 1 / (Q + 1)| ≤
      (3 / (Q - 1)) * δ + (1 / (Q - 1)) * ∑ i : V, p i * (1 - lam i)) ∧
    (∑ i : V, p i * ((1 - lam i * X i)⁻¹ - (Q + 1) / Q) ^ 2 ≤
      (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * δ +
      ((Q + 1) / (Q ^ 2 * (Q - 1))) * ∑ i : V, p i * (1 - lam i)) := by
  intro Q
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ_pos : 0 < Q := by linarith
  have hQm1_pos : 0 < Q - 1 := by linarith
  have hQ1_pos : 0 < Q + 1 := by linarith
  let P := weightBiasedMarkov D X
  let c : V → ℝ := fun i => lam i * X i
  let b : V → ℝ := fun i => (1 - c i)⁻¹
  set Elam : ℝ := ∑ i : V, p i * (1 - lam i)
  set Ec : ℝ := ∑ i : V, p i * |c i - 1 / (Q + 1)|
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hO
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  have hs_pos : ∀ i, 0 < outMass D X i := fun i => Finset.sum_pos (fun u _ => hX u) (hO i)
  have hstep_c : ∀ i j : V, P i j * |c j - 1 / (Q + 1)| ≤
      P i j * (|c i - 1 / (Q + 1)| / Q + (1 - P i j + (1 - lam j)) / Q) := by
    intro i j
    by_cases hadj : D.adj i j
    · have hPij_eq : P i j = X j / outMass D X i := by
        dsimp only [P, weightBiasedMarkov, Matrix.of_apply]
        simp only [hadj, ↓reduceIte]
      have hPij_nn : 0 ≤ P i j := hPnn i j
      have hPij_le1 : P i j ≤ 1 := by
        have := Finset.single_le_sum (fun k _ => hPnn i k) (Finset.mem_univ j)
        have hi1 := congrFun hP1 i
        simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
        linarith
      have hcj_eq : c j = lam j * P i j * (1 - c i) / Q := by
        have hs0 : outMass D X i ≠ 0 := ne_of_gt (hs_pos i)
        have h1 : Q * outMass D X i = 1 - c i := by linarith [hload i]
        dsimp only [c] at h1 ⊢
        calc lam j * X j = lam j * (X j / outMass D X i) * (Q * outMass D X i) / Q := by
              field_simp [hs0, hQ_pos.ne']
          _ = lam j * P i j * (1 - lam i * X i) / Q := by rw [← hPij_eq, h1]
      have hid : c j - 1 / (Q + 1) =
          -(c i - 1 / (Q + 1)) / Q - (1 - lam j * P i j) * (1 - c i) / Q := by
        rw [hcj_eq]
        field_simp [hQ_pos.ne', hQ1_pos.ne']
        ring
      have h1 : |c j - 1 / (Q + 1)| ≤
          |-(c i - 1 / (Q + 1)) / Q| + |(1 - lam j * P i j) * (1 - c i) / Q| := by
        rw [hid, sub_eq_add_neg]
        simpa only [abs_neg] using
          abs_add_le (-(c i - 1 / (Q + 1)) / Q) (-((1 - lam j * P i j) * (1 - c i) / Q))
      have h2 : |-(c i - 1 / (Q + 1)) / Q| = |c i - 1 / (Q + 1)| / Q := by
        rw [abs_div, abs_neg, abs_of_pos hQ_pos]
      have h1mlP : 0 ≤ 1 - lam j * P i j := by nlinarith [hlam1 j, hPij_nn, hPij_le1]
      have h1ci_nn : 0 ≤ 1 - c i := by
        have hQc : c i ≤ 1 / Q := (hc_bnds i).2
        have h1Q : 1 / Q ≤ 1 := (div_le_one hQ_pos).2 (by linarith)
        linarith
      have h1ci_le1 : 1 - c i ≤ 1 := by linarith [(hc_bnds i).1]
      have h3 : |(1 - lam j * P i j) * (1 - c i) / Q| ≤ (1 - P i j + (1 - lam j)) / Q := by
        rw [abs_of_nonneg (by positivity)]
        have hle1 : (1 - lam j * P i j) * (1 - c i) ≤ 1 - lam j * P i j :=
          mul_le_of_le_one_right h1mlP h1ci_le1
        have hle2 : 1 - lam j * P i j ≤ 1 - P i j + (1 - lam j) := by
          nlinarith [hlam1 j, hPij_le1]
        exact div_le_div_of_nonneg_right (le_trans hle1 hle2) (le_of_lt hQ_pos)
      exact mul_le_mul_of_nonneg_left (by linarith) hPij_nn
    · have hP0 : P i j = 0 := by
        dsimp only [P, weightBiasedMarkov, Matrix.of_apply]
        simp only [hadj, ↓reduceIte]
      rw [hP0, zero_mul, zero_mul]
  have hEc_le : Ec ≤ (3 / (Q - 1)) * δ + (1 / (Q - 1)) * Elam := by
    have hsum : ∑ i : V, ∑ j : V, p i * (P i j * |c j - 1 / (Q + 1)|) ≤
        ∑ i : V, ∑ j : V, p i * (P i j * (|c i - 1 / (Q + 1)| / Q + (1 - P i j + (1 - lam j)) / Q)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hstep_c i j) (le_of_lt (hp_pos i))
    have hlhs : ∑ i : V, ∑ j : V, p i * (P i j * |c j - 1 / (Q + 1)|) = Ec := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrFun hPp j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      calc ∑ i : V, p i * (P i j * |c j - 1 / (Q + 1)|)
          = (∑ i : V, P i j * p i) * |c j - 1 / (Q + 1)| := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = p j * |c j - 1 / (Q + 1)| := by rw [hj]
    have hrhs : ∑ i : V, ∑ j : V,
        p i * (P i j * (|c i - 1 / (Q + 1)| / Q + (1 - P i j + (1 - lam j)) / Q)) =
        Ec / Q + (∑ i : V, ∑ j : V, p i * P i j * (1 - P i j)) / Q + Elam / Q := by
      have hrew : ∀ i j : V,
          p i * (P i j * (|c i - 1 / (Q + 1)| / Q + (1 - P i j + (1 - lam j)) / Q)) =
          (p i * |c i - 1 / (Q + 1)| / Q) * P i j +
          (p i * P i j * (1 - P i j)) / Q +
          (p i * P i j) * ((1 - lam j) / Q) := fun _ _ => by ring
      simp_rw [hrew, Finset.sum_add_distrib]
      have hA : ∑ i : V, ∑ j : V, (p i * |c i - 1 / (Q + 1)| / Q) * P i j = Ec / Q := by
        have hr : ∀ i : V, ∑ j : V, (p i * |c i - 1 / (Q + 1)| / Q) * P i j =
            p i * |c i - 1 / (Q + 1)| / Q := fun i => by
          rw [← Finset.mul_sum]
          have hi1 := congrFun hP1 i
          simp only [Matrix.mulVec, dotProduct, mul_one] at hi1
          rw [hi1, mul_one]
        simp_rw [hr, ← Finset.sum_div]; rfl
      have hB : ∑ i : V, ∑ j : V, (p i * P i j * (1 - P i j)) / Q =
          (∑ i : V, ∑ j : V, p i * P i j * (1 - P i j)) / Q := by
        simp_rw [← Finset.sum_div]
      have hC : ∑ i : V, ∑ j : V, (p i * P i j) * ((1 - lam j) / Q) = Elam / Q := by
        rw [Finset.sum_comm]
        have hr : ∀ j : V, ∑ i : V, (p i * P i j) * ((1 - lam j) / Q) = p j * (1 - lam j) / Q := fun j => by
          have hj := congrFun hPp j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
          calc ∑ i : V, (p i * P i j) * ((1 - lam j) / Q)
              = (∑ i : V, P i j * p i) * ((1 - lam j) / Q) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = p j * (1 - lam j) / Q := by rw [hj]; ring
        simp_rw [hr, ← Finset.sum_div]; rfl
      rw [hA, hB, hC]
    rw [hlhs, hrhs] at hsum
    have hmulQ : Q * Ec ≤ Ec + (∑ i : V, ∑ j : V, p i * P i j * (1 - P i j)) + Elam := by
      have h1 := mul_le_mul_of_nonneg_left hsum (le_of_lt hQ_pos)
      have h2 : Q * (Ec / Q + (∑ i : V, ∑ j : V, p i * P i j * (1 - P i j)) / Q + Elam / Q) =
          Ec + (∑ i : V, ∑ j : V, p i * P i j * (1 - P i j)) + Elam := by
        field_simp [hQ_pos.ne']
      linarith
    have hQm1_Ec : (Q - 1) * Ec ≤ 3 * δ + Elam := by linarith
    have hdiv : Ec ≤ (3 * δ + Elam) / (Q - 1) := (le_div_iff₀' hQm1_pos).2 hQm1_Ec
    have hrhs_eq : (3 * δ + Elam) / (Q - 1) = (3 / (Q - 1)) * δ + (1 / (Q - 1)) * Elam := by ring
    linarith
  have hb_sq_le : ∀ i : V,
      (b i - (Q + 1) / Q) ^ 2 ≤ ((Q + 1) / Q ^ 2) * |c i - 1 / (Q + 1)| := fun i => by
    have hci0 : 0 ≤ c i := (hc_bnds i).1
    have hci1 : c i ≤ 1 / Q := (hc_bnds i).2
    have hQci_le1 : Q * c i ≤ 1 := by
      have := (le_div_iff₀ hQ_pos).1 hci1; linarith
    have h1ci : 0 < 1 - c i := by
      have : 1 / Q ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
    have habs : |(Q + 1) * c i - 1| ≤ (1 - c i) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hsq_eq : (b i - (Q + 1) / Q) ^ 2 = ((Q + 1) * c i - 1) ^ 2 / (Q ^ 2 * (1 - c i) ^ 2) := by
      dsimp only [b]
      have hne : 1 - c i ≠ 0 := ne_of_gt h1ci
      field_simp [hne, hQ_pos.ne']; ring
    have hQc : |(Q + 1) * c i - 1| = (Q + 1) * |c i - 1 / (Q + 1)| := by
      have h1 : (Q + 1) * c i - 1 = (Q + 1) * (c i - 1 / (Q + 1)) := by
        field_simp [hQ1_pos.ne']
      rw [h1, abs_mul, abs_of_pos hQ1_pos]
    rw [hsq_eq, div_le_iff₀ (by positivity)]
    calc ((Q + 1) * c i - 1) ^ 2
        = |(Q + 1) * c i - 1| * |(Q + 1) * c i - 1| := by rw [← sq, sq_abs]
      _ ≤ (1 - c i) ^ 2 * |(Q + 1) * c i - 1| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = ((Q + 1) / Q ^ 2) * |c i - 1 / (Q + 1)| * (Q ^ 2 * (1 - c i) ^ 2) := by
            rw [hQc]; field_simp [hQ_pos.ne']
  refine ⟨hEc_le, ?_⟩
  calc ∑ i : V, p i * (b i - (Q + 1) / Q) ^ 2
      ≤ ∑ i : V, p i * (((Q + 1) / Q ^ 2) * |c i - 1 / (Q + 1)|) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb_sq_le i) (le_of_lt (hp_pos i))
    _ = ((Q + 1) / Q ^ 2) * Ec := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ((Q + 1) / Q ^ 2) * ((3 / (Q - 1)) * δ + (1 / (Q - 1)) * Elam) :=
        mul_le_mul_of_nonneg_left hEc_le (by positivity)
    _ = (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * δ + ((Q + 1) / (Q ^ 2 * (Q - 1))) * Elam := by
        field_simp [hQ_pos.ne', hQm1_pos.ne']

/-- **Universal All-`q` `(q + 1)`-Step Stationary Concentration Theorem (with Exact `C_{q+1}` Rigidity):**
For EVERY integer `q ≥ 3`, EVERY nontrivial strongly connected `QFree(q)` digraph `D`, positive
`X > 0`, `0 ≤ λ i ≤ 1`, `c i = λ i * X i` satisfying `c i + q * outMass D X i = 1`, stationary law
`p` of `weightBiasedMarkov D X`, `b i = (1 - c i)⁻¹`, and `m i = p i * b i / ∑ j, p j * b j`:
1. `((q : ℝ) + 1) * ∑ i, λ i * m i ^ 2 ≤ 1`;
2. Equality holds iff `|V| = q + 1`, `∀ i, λ i = 1`, `∀ i, X i = 1 / ((q : ℝ) + 1)`, and `D` is
   isomorphic to the directed `(q + 1)`-cycle `C_{q+1}`. -/
theorem qStep_stationary_concentration [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hq : 3 ≤ q) (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D q)
    {X lam p : V → ℝ} (hX : ∀ i, 0 < X i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + (q : ℝ) * outMass D X i = 1)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p) :
    let c : V → ℝ := fun i => lam i * X i
    let b : V → ℝ := fun i => (1 - c i)⁻¹
    let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
    (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
    (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 = 1 →
      Fintype.card V = q + 1 ∧ (∀ i : V, lam i = 1) ∧ (∀ i : V, X i = 1 / ((q : ℝ) + 1)) ∧
      ∃ e : Fin (q + 1) ≃ V, ∀ a b : Fin (q + 1), D.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1)) := by
  dsimp only
  set Q : ℝ := (q : ℝ)
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ_pos : 0 < Q := by linarith
  have hQm1_pos : 0 < Q - 1 := by linarith
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hQ2_pos : 0 < Q + 2 := by linarith
  let P := weightBiasedMarkov D X
  let c : V → ℝ := fun i => lam i * X i
  let b : V → ℝ := fun i => (1 - c i)⁻¹
  let μ : ℝ := ∑ j : V, p j * b j
  let m : V → ℝ := fun i => p i * b i / μ
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hO, hI⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hX hO
  have hPnn : IsNonneg P := weightBiasedMarkov_isNonneg hX
  -- Range bounds: `X i ≤ 1 / Q`, `0 ≤ c i ≤ 1 / Q`, `1 ≤ b i ≤ Q / (Q - 1)`, `1 ≤ μ`
  have hX_le : ∀ i, X i ≤ 1 / Q := fun i => by
    obtain ⟨k, hk⟩ := hI i
    have hle : X i ≤ outMass D X k :=
      Finset.single_le_sum (fun u _ => le_of_lt (hX u)) (mem_outNbhd.2 (mem_inNbhd.1 hk))
    have hck : 0 ≤ c k := mul_nonneg (hlam0 k) (le_of_lt (hX k))
    have hQX : Q * X i ≤ 1 := by nlinarith [hload k]
    exact (le_div_iff₀' hQ_pos).2 hQX
  have hc_bnds : ∀ i, 0 ≤ c i ∧ c i ≤ 1 / Q := fun i =>
    ⟨mul_nonneg (hlam0 i) (le_of_lt (hX i)),
     le_trans (mul_le_of_le_one_left (le_of_lt (hX i)) (hlam1 i)) (hX_le i)⟩
  have hb_bnds : ∀ i, 1 ≤ b i ∧ b i ≤ Q / (Q - 1) := fun i => by
    have h1 : (Q - 1) / Q ≤ 1 - c i := by
      have hsub : (Q - 1) / Q = 1 - 1 / Q := by field_simp [hQ_pos.ne']
      linarith [(hc_bnds i).2]
    have h2 : 1 - c i ≤ 1 := by linarith [(hc_bnds i).1]
    have hpos : 0 < 1 - c i := lt_of_lt_of_le (div_pos hQm1_pos hQ_pos) h1
    refine ⟨(one_le_inv₀ hpos).mpr h2, ?_⟩
    rw [inv_le_comm₀ hpos (div_pos hQ_pos hQm1_pos), inv_div]
    exact h1
  have hμ_ge1 : 1 ≤ μ := by
    calc (1 : ℝ) = ∑ i : V, p i * 1 := by simp [hp_sum]
      _ ≤ ∑ i : V, p i * b i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb_bnds i).1 (le_of_lt (hp_pos i))
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  obtain ⟨hp_le_inv, hcard_ge⟩ := qStep_stationary_prob_le_inv_succ hQ hPnn hP1
    (fun i j hij => (weightBiasedMarkov_pos_iff hX hO i j).1 hij)
    (fun i => le_of_lt (hp_pos i)) hp_sum hPp
  have hQ1p_le1 : ∀ v : V, (Q + 1) * p v ≤ 1 := fun v => by
    have h1 := hp_le_inv v
    exact (le_div_iff₀' hQ1_pos).1 h1
  -- Variance reformulation: `μ^2 * (1 - (Q + 1) * ∑ lam_i m_i^2) = L₀ - Var_p`
  let L₀ : ℝ := ∑ i : V, p i * (1 - (Q + 1) * lam i * p i) * (b i) ^ 2
  let Var_p : ℝ := ∑ i : V, p i * (b i - μ) ^ 2
  have hVar_eq : Var_p = (∑ i : V, p i * (b i) ^ 2) - μ ^ 2 := by
    have hrew : ∀ i : V, p i * (b i - μ) ^ 2 = p i * (b i) ^ 2 - 2 * μ * (p i * b i) + μ ^ 2 * p i :=
      fun _ => by ring
    dsimp only [Var_p]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    change (∑ i, p i * (b i) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  have hkey_id : μ ^ 2 * (1 - (Q + 1) * ∑ i : V, lam i * (m i) ^ 2) = L₀ - Var_p := by
    have hsum_m : μ ^ 2 * ∑ i : V, lam i * (m i) ^ 2 = ∑ i : V, lam i * (p i) ^ 2 * (b i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [m]
      have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
      field_simp [hμ0]
    have hL₀_eq : L₀ = (∑ i : V, p i * (b i) ^ 2) -
        (Q + 1) * ∑ i : V, lam i * (p i) ^ 2 * (b i) ^ 2 := by
      dsimp only [L₀]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (μ ^ 2) (Q + 1), mul_assoc, hsum_m, hL₀_eq, hVar_eq]
    ring
  -- Sort `V` in descending order of `p` to extract the top `q + 1` vertices
  set n : ℕ := Fintype.card V
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let rel : V → V → Prop := fun u v => p v < p u ∨ (p v = p u ∧ e₀ u ≤ e₀ v)
  have : Std.Total rel := ⟨fun u v => by
    rcases lt_trichotomy (p v) (p u) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (e₀ u) (e₀ v) with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · exact Or.inr (Or.inl hgt)⟩
  have : Std.Antisymm rel := ⟨fun u v huv hvu => by
    rcases huv with hlt | ⟨heq, hle⟩
    · rcases hvu with hgt | ⟨heq', _⟩ <;> linarith
    · rcases hvu with hgt | ⟨_, hge⟩
      · linarith
      · exact e₀.injective (le_antisymm hle hge)⟩
  have : IsTrans V rel := ⟨fun u v w huv hvw => by
    rcases huv with h1 | ⟨e1, l1⟩ <;> rcases hvw with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2.symm ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩⟩
  let l : List V := Finset.univ.sort rel
  have hl_perm : l.Perm Finset.univ.toList := Finset.sort_perm_toList Finset.univ rel
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hl_len : l.length = n := by
    rw [hl_perm.length_eq, Finset.length_toList, Finset.card_univ]
  have hl_sorted : l.Pairwise rel := Finset.pairwise_sort Finset.univ rel
  let fV : Fin n → V := fun k => l[k.val]'(by omega)
  have hfV_inj : Function.Injective fV := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).1 hab)
  have hfV_bij : Function.Bijective fV :=
    (Fintype.bijective_iff_injective_and_card fV).2 ⟨hfV_inj, by simp [n]⟩
  let eOrd : Fin n ≃ V := Equiv.ofBijective fV hfV_bij
  have hp_desc : ∀ a b : Fin n, a ≤ b → p (eOrd b) ≤ p (eOrd a) := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hr := List.pairwise_iff_getElem.1 hl_sorted a.val b.val (by omega) (by omega) hlt
      rcases hr with hlt' | ⟨heq', _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq'
  let Top : Finset V :=
    (Finset.univ : Finset (Fin (q + 1))).image (fun k => eOrd ⟨k.val, by omega⟩)
  let Rest : Finset V := Finset.univ \ Top
  have hTop_card : Top.card = q + 1 := by
    dsimp only [Top]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := eOrd.injective hab
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) this)
  set p_last : ℝ := p (eOrd ⟨q, by omega⟩)
  set δ : ℝ := ∑ i ∈ Rest, p i
  set Elam : ℝ := ∑ i : V, p i * (1 - lam i)
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun i _ => le_of_lt (hp_pos i)
  have hElam_nn : 0 ≤ Elam :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hp_pos i)) (by linarith [hlam1 i])
  have hTop_ge : ∀ i ∈ Top, p_last ≤ p i := fun i hi => by
    rcases Finset.mem_image.1 hi with ⟨k, _, rfl⟩
    exact hp_desc ⟨k.val, by omega⟩ ⟨q, by omega⟩ (show k.val ≤ q by omega)
  have hRest_le : ∀ i ∈ Rest, p i ≤ p_last := fun i hi => by
    have hi_not : i ∉ Top := (Finset.mem_sdiff.1 hi).2
    let idx := eOrd.symm i
    have hge_q1 : q + 1 ≤ idx.val := by
      by_contra hlt
      have hmem : i ∈ Top := Finset.mem_image.2
        ⟨⟨idx.val, by omega⟩, Finset.mem_univ _, by
          have : (⟨idx.val, by omega⟩ : Fin n) = idx := Fin.eta idx idx.isLt
          rw [this]; exact eOrd.apply_symm_apply i⟩
      exact hi_not hmem
    have hle := hp_desc ⟨q, by omega⟩ idx (show q ≤ idx.val by omega)
    simpa [idx] using hle
  have hTop_sum : ∑ i ∈ Top, p i = 1 - δ := by
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have h := Finset.sum_union (f := p) (disjoint_sdiff_self_right : Disjoint Top (Finset.univ \ Top))
    change ∑ i ∈ Top ∪ Rest, p i = (∑ i ∈ Top, p i) + δ at h
    rw [huniv, hp_sum] at h
    linarith
  -- Universal lower bounds on `L₀`: `δ ≤ L₀` and `Elam ≤ L₀`
  have hL₀_ge_Elam : Elam ≤ L₀ := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 1 - lam i ≤ 1 - (Q + 1) * lam i * p i := by
      have : (Q + 1) * lam i * p i = lam i * ((Q + 1) * p i) := by ring
      nlinarith [hlam0 i, hQ1p_le1 i]
    have h2 : 1 ≤ (b i) ^ 2 := by nlinarith [(hb_bnds i).1]
    have h3 : 0 ≤ 1 - (Q + 1) * lam i * p i := by linarith [hlam1 i]
    calc p i * (1 - lam i)
        ≤ p i * (1 - (Q + 1) * lam i * p i) := mul_le_mul_of_nonneg_left h1 (le_of_lt (hp_pos i))
      _ = p i * (1 - (Q + 1) * lam i * p i) * 1 := (mul_one _).symm
      _ ≤ p i * (1 - (Q + 1) * lam i * p i) * (b i) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt (hp_pos i)) h3)
  have hL₀_ge_δ : δ ≤ L₀ := by
    have hstep1 : ∑ i : V, p i * (1 - (Q + 1) * p i) ≤ L₀ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : 1 - (Q + 1) * p i ≤ 1 - (Q + 1) * lam i * p i := by
        have hnn : 0 ≤ (Q + 1) * p i * (1 - lam i) :=
          mul_nonneg (mul_nonneg (le_of_lt hQ1_pos) (le_of_lt (hp_pos i))) (by linarith [hlam1 i])
        linarith
      have h2 : 0 ≤ 1 - (Q + 1) * p i := by linarith [hQ1p_le1 i]
      have h3 : 1 ≤ (b i) ^ 2 := by nlinarith [(hb_bnds i).1]
      calc p i * (1 - (Q + 1) * p i)
          ≤ p i * (1 - (Q + 1) * lam i * p i) := mul_le_mul_of_nonneg_left h1 (le_of_lt (hp_pos i))
        _ = p i * (1 - (Q + 1) * lam i * p i) * 1 := (mul_one _).symm
        _ ≤ p i * (1 - (Q + 1) * lam i * p i) * (b i) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt (hp_pos i)) (le_trans h2 h1))
    have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
    have hsplit : ∑ i : V, p i * (1 - (Q + 1) * p i) =
        (∑ i ∈ Top, p i * (1 - (Q + 1) * p i)) + ∑ i ∈ Rest, p i * (1 - (Q + 1) * p i) := by
      rw [← huniv, Finset.sum_union disjoint_sdiff_self_right]
    have hTop_lb : (Q + 1) * p_last * δ ≤ ∑ i ∈ Top, p i * (1 - (Q + 1) * p i) := by
      calc (Q + 1) * p_last * δ
          = p_last * ((Top.card : ℝ) - (Q + 1) * (1 - δ)) := by
              rw [hTop_card]; push_cast; ring
        _ = p_last * ∑ i ∈ Top, (1 - (Q + 1) * p i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
              hTop_sum]
        _ = ∑ i ∈ Top, p_last * (1 - (Q + 1) * p i) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Top, p i * (1 - (Q + 1) * p i) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (hTop_ge i hi) (by linarith [hQ1p_le1 i])
    have hRest_lb : (1 - (Q + 1) * p_last) * δ ≤ ∑ i ∈ Rest, p i * (1 - (Q + 1) * p i) := by
      calc (1 - (Q + 1) * p_last) * δ = ∑ i ∈ Rest, p i * (1 - (Q + 1) * p_last) := by
            dsimp only [δ]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Rest, p i * (1 - (Q + 1) * p i) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (by nlinarith [hRest_le i hi]) (le_of_lt (hp_pos i))
    linarith
  -- Helper: Popoviciu / squared-deviation bound `Var_p ≤ ∑ i, p i * (b i - a) ^ 2`
  have hVar_le_sq : ∀ a : ℝ, Var_p ≤ ∑ i : V, p i * (b i - a) ^ 2 := fun a => by
    have hrew : ∑ i : V, p i * (b i - a) ^ 2 = Var_p + (μ - a) ^ 2 := by
      have hpt : ∀ i : V, p i * (b i - a) ^ 2 =
          p i * (b i - μ) ^ 2 + 2 * (μ - a) * (p i * (b i - μ)) + (μ - a) ^ 2 * p i := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
      have h0 : ∑ i : V, p i * (b i - μ) = 0 := by
        have h1 : ∀ i : V, p i * (b i - μ) = p i * b i - μ * p i := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
        change μ - μ * 1 = 0; ring
      rw [h0]; ring
    nlinarith [sq_nonneg (μ - a)]
  -- Case split on `1 / (Q + 2) ≤ δ` vs `δ < 1 / (Q + 2)`
  by_cases hδ_big : 1 / (Q + 2) ≤ δ
  · -- Case 1: Popoviciu `Var_p ≤ 1 / (4 * (Q - 1)^2) < 1 / (Q + 2) ≤ δ ≤ L₀` (strict for ALL `q ≥ 3`!)
    have hVar_lt : Var_p < L₀ := by
      let mid : ℝ := (2 * Q - 1) / (2 * (Q - 1))
      have hpop : Var_p ≤ 1 / (4 * (Q - 1) ^ 2) := by
        calc Var_p ≤ ∑ i : V, p i * (b i - mid) ^ 2 := hVar_le_sq mid
          _ ≤ ∑ i : V, p i * (1 / (4 * (Q - 1) ^ 2)) := Finset.sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hp_pos i))
              have hlo : 1 ≤ b i := (hb_bnds i).1
              have hhi : b i ≤ Q / (Q - 1) := (hb_bnds i).2
              have hdiff : (b i - 1) * (Q / (Q - 1) - b i) ≥ 0 :=
                mul_nonneg (by linarith) (by linarith)
              have hid : 1 / (4 * (Q - 1) ^ 2) - (b i - mid) ^ 2 =
                  (b i - 1) * (Q / (Q - 1) - b i) := by
                dsimp only [mid]; field_simp [hQm1_pos.ne']; ring
              linarith
          _ = 1 / (4 * (Q - 1) ^ 2) := by rw [← Finset.sum_mul, hp_sum, one_mul]
      have hgap : 1 / (4 * (Q - 1) ^ 2) < 1 / (Q + 2) := by
        rw [div_lt_div_iff₀ (by positivity) hQ2_pos]
        have : 4 * (Q - 1) ^ 2 - (Q + 2) = (Q - 3) * (4 * Q + 3) + 11 := by ring
        nlinarith
      linarith
    have hlt : (Q + 1) * ∑ i : V, lam i * (m i) ^ 2 < 1 := by
      have hpos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
      nlinarith
    exact ⟨le_of_lt hlt, fun heq => by linarith⟩
  · -- Case 2: `δ < 1 / (Q + 2)`
    have hδ_lt : δ < 1 / (Q + 2) := lt_of_not_ge hδ_big
    obtain ⟨u, hu_inj, hTop_eq_u, hu_adj_iff, hE_oneSubP⟩ :=
      qStep_escape_bound (by omega) hQ hX hO hp_pos hp_sum hPp hTop_card hδ_lt
    obtain ⟨hEc_le, hsq_ub⟩ :=
      qStep_contraction_bound hq hX hO hlam1 hload hc_bnds hp_pos hPp hE_oneSubP
    set Ec : ℝ := ∑ i : V, p i * |c i - 1 / (Q + 1)|
    have hVar_ub : Var_p ≤ (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * δ +
        ((Q + 1) / (Q ^ 2 * (Q - 1))) * Elam :=
      le_trans (hVar_le_sq ((Q + 1) / Q)) hsq_ub
    set α : ℝ := 4 * (Q + 1) / (Q ^ 2 * (Q - 1))
    have hα_lt1 : α < 1 := by
      dsimp only [α]
      rw [div_lt_one (by positivity)]
      have hid : Q ^ 2 * (Q - 1) - 4 * (Q + 1) = (Q - 3) * (Q ^ 2 + 2 * Q + 2) + 2 := by ring
      nlinarith
    have hVar_le_α : Var_p ≤ α * max δ Elam := by
      have hc1 : 0 ≤ 3 * (Q + 1) / (Q ^ 2 * (Q - 1)) := by positivity
      have hc2 : 0 ≤ (Q + 1) / (Q ^ 2 * (Q - 1)) := by positivity
      have h1 : (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * δ ≤
          (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * max δ Elam :=
        mul_le_mul_of_nonneg_left (le_max_left δ Elam) hc1
      have h2 : ((Q + 1) / (Q ^ 2 * (Q - 1))) * Elam ≤
          ((Q + 1) / (Q ^ 2 * (Q - 1))) * max δ Elam :=
        mul_le_mul_of_nonneg_left (le_max_right δ Elam) hc2
      have hsum_c : (3 * (Q + 1) / (Q ^ 2 * (Q - 1))) * max δ Elam +
          ((Q + 1) / (Q ^ 2 * (Q - 1))) * max δ Elam = α * max δ Elam := by
        dsimp only [α]; ring
      linarith
    have hmax_nn : 0 ≤ max δ Elam := le_trans hδ_nn (le_max_left _ _)
    have hmax_le_L₀ : max δ Elam ≤ L₀ := max_le hL₀_ge_δ hL₀_ge_Elam
    have hVar_le_L₀ : Var_p ≤ L₀ := by
      calc Var_p ≤ α * max δ Elam := hVar_le_α
        _ ≤ 1 * max δ Elam := mul_le_mul_of_nonneg_right (le_of_lt hα_lt1) hmax_nn
        _ = max δ Elam := one_mul _
        _ ≤ L₀ := hmax_le_L₀
    have hmain : (Q + 1) * ∑ i : V, lam i * (m i) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ μ ^ 2 * (1 - (Q + 1) * ∑ i : V, lam i * (m i) ^ 2) := by
        linarith [hkey_id, hVar_le_L₀]
      have h1 : 0 ≤ 1 - (Q + 1) * ∑ i : V, lam i * (m i) ^ 2 :=
        nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos hμ_pos)
      linarith
    refine ⟨hmain, fun heq => ?_⟩
    -- Equality forces `Var_p = L₀`, hence `max δ Elam = 0` (since `α < 1`), so `δ = Elam = Ec = 0`!
    have hVL : Var_p = L₀ := by
      have h0 : L₀ - Var_p = 0 := by rw [← hkey_id, heq, sub_self, mul_zero]
      linarith
    have hmax0 : max δ Elam = 0 := by
      by_contra hne
      have hpos : 0 < max δ Elam := lt_of_le_of_ne hmax_nn (Ne.symm hne)
      have hlt : α * max δ Elam < 1 * max δ Elam := mul_lt_mul_of_pos_right hα_lt1 hpos
      linarith
    have hδ0 : δ = 0 := le_antisymm (le_trans (le_max_left _ _) (le_of_eq hmax0)) hδ_nn
    have hElam0 : Elam = 0 := le_antisymm (le_trans (le_max_right _ _) (le_of_eq hmax0)) hElam_nn
    have hRest_emp : Rest = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos : 0 < δ := Finset.sum_pos (fun i _ => hp_pos i) ⟨v, hv⟩
      linarith
    have hTop_univ : Top = Finset.univ := by
      have huniv : Top ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Top)
      simpa [hRest_emp] using huniv
    have hcard_eq : Fintype.card V = q + 1 := by
      rw [← Finset.card_univ, ← hTop_univ, hTop_card]
    have hlam_all1 : ∀ i : V, lam i = 1 := fun i => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hp_pos j)) (by linarith [hlam1 j]))).1 hElam0 i (Finset.mem_univ i)
      have h1 : 1 - lam i = 0 := (mul_eq_zero.1 hterm0).resolve_left (ne_of_gt (hp_pos i))
      linarith
    have hEc0 : Ec = 0 := by
      have hEc_nn : 0 ≤ Ec :=
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hp_pos i)) (abs_nonneg _)
      have hEc_le' : Ec ≤ (3 / (Q - 1)) * δ + (1 / (Q - 1)) * Elam := hEc_le
      rw [hδ0, hElam0, mul_zero, mul_zero, add_zero] at hEc_le'
      linarith
    have hX_all : ∀ i : V, X i = 1 / (Q + 1) := fun i => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hp_pos j)) (abs_nonneg (c j - 1 / (Q + 1))))).1 hEc0 i (Finset.mem_univ i)
      have h1 : |c i - 1 / (Q + 1)| = 0 := (mul_eq_zero.1 hterm0).resolve_left (ne_of_gt (hp_pos i))
      have h2 : c i = 1 / (Q + 1) := sub_eq_zero.1 (abs_eq_zero.1 h1)
      have h3 : lam i * X i = 1 / (Q + 1) := h2
      rw [hlam_all1 i, one_mul] at h3
      exact h3
    have hu_bij : Function.Bijective u :=
      (Fintype.bijective_iff_injective_and_card u).2 ⟨hu_inj, by rw [Fintype.card_fin, hcard_eq]⟩
    exact ⟨hcard_eq, hlam_all1, hX_all, Equiv.ofBijective u hu_bij, hu_adj_iff⟩

/-- **Exact Iff Characterization for All-`q` `(q + 1)`-Step Stationary Concentration:**
Strengthens `qStep_stationary_concentration` with the converse direction: equality
`((q : ℝ) + 1) * ∑ i, λ i * m i ^ 2 = 1` holds **if and only if** `|V| = q + 1`, `∀ i, λ i = 1`,
`∀ i, X i = 1 / ((q : ℝ) + 1)`, and `D` is isomorphic to the directed `(q + 1)`-cycle `C_{q+1}`. -/
theorem qStep_stationary_concentration_iff [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hq : 3 ≤ q) (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D q)
    {X lam p : V → ℝ} (hX : ∀ i, 0 < X i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + (q : ℝ) * outMass D X i = 1)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p) :
    let c : V → ℝ := fun i => lam i * X i
    let b : V → ℝ := fun i => (1 - c i)⁻¹
    let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
    (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
    (((q : ℝ) + 1) * ∑ i : V, lam i * (m i) ^ 2 = 1 ↔
      Fintype.card V = q + 1 ∧ (∀ i : V, lam i = 1) ∧ (∀ i : V, X i = 1 / ((q : ℝ) + 1)) ∧
      ∃ e : Fin (q + 1) ≃ V, ∀ a b : Fin (q + 1), D.adj (e a) (e b) ↔ b.val = (a.val + 1) % (q + 1)) := by
  dsimp only
  obtain ⟨hle, hfwd⟩ :=
    qStep_stationary_concentration hq hcard hSC hQ hX hlam0 hlam1 hload hp_pos hp_sum hPp
  refine ⟨hle, ⟨hfwd, ?_⟩⟩
  rintro ⟨hcard_eq, hlam_all1, hX_all, e, he_adj⟩
  let next : Fin (q + 1) → Fin (q + 1) := fun a => ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
  have hnext_inj : Function.Injective next := by
    intro a b hab
    have hv : (a.val + 1) % (q + 1) = (b.val + 1) % (q + 1) := congrArg Fin.val hab
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha' : a.val + 1 < q + 1
    · by_cases hb' : b.val + 1 < q + 1
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
        exact Fin.ext (by omega)
      · have hbq : b.val + 1 = q + 1 := by omega
        rw [Nat.mod_eq_of_lt ha', hbq, Nat.mod_self] at hv
        omega
    · have haq : a.val + 1 = q + 1 := by omega
      by_cases hb' : b.val + 1 < q + 1
      · rw [haq, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hv
        omega
      · exact Fin.ext (by omega)
  have hout_eq : ∀ a : Fin (q + 1), outNbhd D (e a) = {e (next a)} := fun a => by
    ext v
    rw [mem_outNbhd, Finset.mem_singleton]
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    conv_lhs => rw [hv]
    rw [he_adj a (e.symm v)]
    constructor
    · intro hval
      have hfin : e.symm v = next a := Fin.ext hval
      rw [← hfin, e.apply_symm_apply]
    · intro heq
      have : e.symm v = next a := by rw [heq, e.symm_apply_apply]
      rw [this]
  have hP_entry : ∀ a b : Fin (q + 1),
      weightBiasedMarkov D X (e a) (e b) = if b = next a then 1 else 0 := fun a b => by
    simp only [weightBiasedMarkov, Matrix.of_apply, outMass, mass, hout_eq a, Finset.sum_singleton]
    by_cases hb : b = next a
    · subst hb
      have hadj : D.adj (e a) (e (next a)) := (he_adj a (next a)).mpr rfl
      simp [hadj, div_self (ne_of_gt (hX (e (next a))))]
    · have hnadj : ¬ D.adj (e a) (e b) := by
        intro h
        exact hb (Fin.ext ((he_adj a b).mp h))
      simp [hb, hnadj]
  have hp_step : ∀ a : Fin (q + 1), p (e (next a)) = p (e a) := fun a => by
    have hrow := congrFun hPp (e (next a))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hrow
    rw [← Equiv.sum_comp e (fun v => weightBiasedMarkov D X v (e (next a)) * p v)] at hrow
    have hsum : ∑ c : Fin (q + 1), weightBiasedMarkov D X (e c) (e (next a)) * p (e c) = p (e a) := by
      rw [Finset.sum_eq_single a]
      · rw [hP_entry a (next a)]; simp
      · intro c _ hca
        rw [hP_entry c (next a)]
        have hne : next a ≠ next c := fun h => hca (hnext_inj h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ a)).elim
    linarith
  have hp_const_nat : ∀ k : ℕ, ∀ hk : k < q + 1, p (e ⟨k, hk⟩) = p (e ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hnext_eq : next ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext; dsimp [next]; exact Nat.mod_eq_of_lt hk
      rw [← hnext_eq, hp_step ⟨k, by omega⟩, ih (by omega)]
  have hp_const : ∀ v : V, p v = p (e ⟨0, by omega⟩) := fun v => by
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    rw [hv]
    exact hp_const_nat (e.symm v).val (e.symm v).isLt
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hp_val : ∀ v : V, p v = 1 / ((q : ℝ) + 1) := by
    have hsum_c : ∑ v : V, p v = ((q : ℝ) + 1) * p (e ⟨0, by omega⟩) := by
      calc ∑ v : V, p v = ∑ _v : V, p (e ⟨0, by omega⟩) := Finset.sum_congr rfl fun v _ => hp_const v
        _ = (Fintype.card V : ℝ) * p (e ⟨0, by omega⟩) := by simp
        _ = ((q : ℝ) + 1) * p (e ⟨0, by omega⟩) := by rw [hcard_eq]; push_cast; rfl
    have h0 : p (e ⟨0, by omega⟩) = 1 / ((q : ℝ) + 1) := by
      rw [hp_sum] at hsum_c
      field_simp [hq1_pos.ne']
      linarith
    intro v
    rw [hp_const v, h0]
  have hb_const : ∀ i : V, (1 - lam i * X i)⁻¹ = ((q : ℝ) + 1) / (q : ℝ) := fun i => by
    rw [hlam_all1 i, one_mul, hX_all i]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    field_simp [hq1_pos.ne', hq_pos.ne']
    ring
  have hm_val : ∀ i : V,
      p i * (1 - lam i * X i)⁻¹ / (∑ j : V, p j * (1 - lam j * X j)⁻¹) = 1 / ((q : ℝ) + 1) := fun i => by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hden : ∑ j : V, p j * (1 - lam j * X j)⁻¹ = ((q : ℝ) + 1) / (q : ℝ) := by
      calc ∑ j : V, p j * (1 - lam j * X j)⁻¹
          = ∑ j : V, p j * (((q : ℝ) + 1) / (q : ℝ)) :=
              Finset.sum_congr rfl fun j _ => by rw [hb_const j]
        _ = (∑ j : V, p j) * (((q : ℝ) + 1) / (q : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = ((q : ℝ) + 1) / (q : ℝ) := by rw [hp_sum, one_mul]
    rw [hb_const i, hden, hp_val i]
    field_simp [hq1_pos.ne', hq_pos.ne']
  have hsum_sq : ∑ i : V, lam i * (p i * (1 - lam i * X i)⁻¹ /
      ∑ j : V, p j * (1 - lam j * X j)⁻¹) ^ 2 = 1 / ((q : ℝ) + 1) := by
    calc ∑ i : V, lam i * (p i * (1 - lam i * X i)⁻¹ /
            ∑ j : V, p j * (1 - lam j * X j)⁻¹) ^ 2
        = ∑ _i : V, (1 / ((q : ℝ) + 1)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hm_val i, hlam_all1 i, one_mul]
      _ = (Fintype.card V : ℝ) * (1 / ((q : ℝ) + 1)) ^ 2 := by simp
      _ = ((q : ℝ) + 1) * (1 / ((q : ℝ) + 1)) ^ 2 := by rw [hcard_eq]; push_cast; rfl
      _ = 1 / ((q : ℝ) + 1) := by field_simp [hq1_pos.ne']
  rw [hsum_sq]
  field_simp [hq1_pos.ne']

/-- **Universal Four-Step Stationary Concentration Theorem (`q = 3` Specialization):**
For EVERY nontrivial strongly connected `QFree(3)` digraph `D`, positive `X > 0`, `0 ≤ λ i ≤ 1`,
`c i = λ i * X i` satisfying `c i + 3 * outMass D X i = 1`, stationary law `p` of
`weightBiasedMarkov D X`, `b i = (1 - c i)⁻¹`, and `m i = p i * b i / ∑ j, p j * b j`:
1. `4 * ∑ i, λ i * m i ^ 2 ≤ 1`;
2. Equality implies `|V| = 4`, `∀ i, λ i = 1`, `∀ i, X i = 1 / 4`, and `D` is isomorphic to
   the directed 4-cycle `C_4` (see `fourStep_stationary_concentration_iff` for the full `↔`). -/
theorem fourStep_stationary_concentration [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {X lam p : V → ℝ} (hX : ∀ i, 0 < X i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + 3 * outMass D X i = 1)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p) :
    let c : V → ℝ := fun i => lam i * X i
    let b : V → ℝ := fun i => (1 - c i)⁻¹
    let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
    (4 * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
    (4 * ∑ i : V, lam i * (m i) ^ 2 = 1 →
      Fintype.card V = 4 ∧ (∀ i : V, lam i = 1) ∧ (∀ i : V, X i = 1 / 4) ∧
      ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4, D.adj (e a) (e b) ↔ b.val = (a.val + 1) % 4) := by
  have h := qStep_stationary_concentration (q := 3) (by omega) hcard hSC hQ hX hlam0 hlam1
    (by simpa using hload) hp_pos hp_sum hPp
  norm_num at h
  exact h

/-- **Exact Iff Characterization for Four-Step Stationary Concentration (`q = 3`):** -/
theorem fourStep_stationary_concentration_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {X lam p : V → ℝ} (hX : ∀ i, 0 < X i)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hload : ∀ i, lam i * X i + 3 * outMass D X i = 1)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : V, p i = 1)
    (hPp : (weightBiasedMarkov D X)ᵀ *ᵥ p = p) :
    let c : V → ℝ := fun i => lam i * X i
    let b : V → ℝ := fun i => (1 - c i)⁻¹
    let m : V → ℝ := fun i => p i * b i / ∑ j : V, p j * b j
    (4 * ∑ i : V, lam i * (m i) ^ 2 ≤ 1) ∧
    (4 * ∑ i : V, lam i * (m i) ^ 2 = 1 ↔
      Fintype.card V = 4 ∧ (∀ i : V, lam i = 1) ∧ (∀ i : V, X i = 1 / 4) ∧
      ∃ e : Fin 4 ≃ V, ∀ a b : Fin 4, D.adj (e a) (e b) ↔ b.val = (a.val + 1) % 4) := by
  have h := qStep_stationary_concentration_iff (q := 3) (by omega) hcard hSC hQ hX hlam0 hlam1
    (by simpa using hload) hp_pos hp_sum hPp
  norm_num at h
  exact h

/-- Specialization of `qStep_stationary_concentration` at `λ ≡ 1` for ALL `q ≥ 3`:
for every nontrivial strongly connected `QFree(q)` digraph with `(I + q • A) *ᵥ x = 1`, `x > 0`,
and dual stationary probability `m = dualProb π s`, `((q : ℝ) + 1) * ∑ i, (m i) ^ 2 ≤ 1`. -/
theorem qStep_dualProb_sq_sum_le_inv_succ [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hq : 3 ≤ q) (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D q)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hload : loadMatrix D (q : ℝ) *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    ((q : ℝ) + 1) * ∑ i : V, (dualProb π (outMass D x) i) ^ 2 ≤ 1 := by
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < outMass D x i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrow : ∀ i, (1 : ℝ) * x i + (q : ℝ) * outMass D x i = 1 := fun i => by
    have := congrFun hload i; rw [loadMatrix_mulVec] at this; linarith
  have hconc := (qStep_stationary_concentration hq hcard hSC hQ hx
    (fun _ => zero_le_one) (fun _ => le_rfl) hrow hπ_pos hπ_sum hPπ).1
  have hm_eq : ∀ i : V,
      π i * (1 - (1 : ℝ) * x i)⁻¹ / (∑ j : V, π j * (1 - (1 : ℝ) * x j)⁻¹) =
        dualProb π (outMass D x) i := fun i => by
    have h1 : ∀ j : V, π j * (1 - (1 : ℝ) * x j)⁻¹ = dualMeasure π (outMass D x) j / (q : ℝ) := fun j => by
      have hr : 1 - (1 : ℝ) * x j = (q : ℝ) * outMass D x j := by linarith [hrow j]
      rw [hr]
      unfold dualMeasure
      have hs0 : outMass D x j ≠ 0 := ne_of_gt (hs_pos j)
      field_simp [hs0, hq_pos.ne']
    simp_rw [h1, ← Finset.sum_div]
    unfold dualProb dualLambda
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hΛ0 : ∑ j : V, dualMeasure π (outMass D x) j ≠ 0 := ne_of_gt (dualLambda_pos hπ_pos hs_pos)
    field_simp [hΛ0, hq_pos.ne']
  have heq : ∑ i : V, (1 : ℝ) * (π i * (1 - (1 : ℝ) * x i)⁻¹ /
      (∑ j : V, π j * (1 - (1 : ℝ) * x j)⁻¹)) ^ 2 =
      ∑ i : V, (dualProb π (outMass D x) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [one_mul, hm_eq i]
  dsimp only at hconc
  rwa [heq] at hconc

/-- Specialization of `fourStep_stationary_concentration` at `λ ≡ 1`:
for every nontrivial strongly connected `QFree(3)` digraph with `(I + 3 • A) *ᵥ x = 1`, `x > 0`,
and dual stationary probability `m = dualProb π s`, `4 * ∑ i, (m i) ^ 2 ≤ 1`. -/
theorem fourStep_dualProb_sq_sum_le_quarter [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    4 * ∑ i : V, (dualProb π (outMass D x) i) ^ 2 ≤ 1 := by
  have h := qStep_dualProb_sq_sum_le_inv_succ (q := 3) (by omega) hcard hSC hQ hx
    (by simpa using hload) hπ_pos hπ_sum hPπ
  norm_num at h
  exact h

/-- **Full Motzkin–Straus Theorem (1965):**
For ANY finite simple graph `G` with no clique of size `ω + 1` (`G.CliqueFree (ω + 1)`, `ω ≥ 1`)
and ANY probability vector `m ≥ 0` (`∑ m = 1`),
`∑ i, ∑ j, (if G.Adj i j then m i * m j else 0) ≤ 1 - 1 / (ω : ℝ)`. -/
theorem motzkin_straus_cliqueFree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : ℕ} (hω : 1 ≤ ω) (hcf : G.CliqueFree (ω + 1))
    {m : V → ℝ} (hm_nn : ∀ i, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1) :
    ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) ≤ 1 - 1 / (ω : ℝ) := by
  suffices ∀ k : ℕ, ∀ m : V → ℝ, (∀ i, 0 ≤ m i) → (∑ i : V, m i = 1) →
      (Finset.univ.filter fun i : V => 0 < m i).card ≤ k →
      ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) ≤ 1 - 1 / (ω : ℝ) by
    exact this (Fintype.card V) m hm_nn hm_sum (Finset.card_le_univ _)
  intro k
  induction k with
  | zero =>
    intro m hm_nn hm_sum hcard
    have hemp : Finset.univ.filter (fun i : V => 0 < m i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hall0 : ∀ i : V, m i = 0 := fun i => by
      have hnot : ¬ (0 < m i) := by
        intro hp
        have : i ∈ Finset.univ.filter (fun j : V => 0 < m j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      exact le_antisymm (le_of_not_gt hnot) (hm_nn i)
    simp [hall0] at hm_sum
  | succ k ih =>
    intro m hm_nn hm_sum hcard
    let supp : Finset V := Finset.univ.filter fun i : V => 0 < m i
    by_cases hcliq : ∀ u ∈ supp, ∀ v ∈ supp, u ≠ v → G.Adj u v
    · -- Base case: `supp` is a clique in `G`, so `1 ≤ |supp| ≤ ω` and Cauchy–Schwarz closes!
      have hsupp_le_ω : supp.card ≤ ω := by
        by_contra hgt
        push Not at hgt
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
        have ht_cliq : G.IsClique (t : Set V) := fun u hu v hv huv =>
          hcliq u (ht_sub hu) v (ht_sub hv) huv
        exact hcf t ⟨ht_cliq, ht_card⟩
      have hsupp_pos : 0 < supp.card := by
        by_contra h0
        have hemp : supp = ∅ := Finset.card_eq_zero.mp (by omega)
        have hall0 : ∀ i : V, m i = 0 := fun i => by
          have hnot : ¬ (0 < m i) := by
            intro hp
            have : i ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩
            rw [hemp] at this; exact Finset.notMem_empty i this
          exact le_antisymm (le_of_not_gt hnot) (hm_nn i)
        simp [hall0] at hm_sum
      have hsum_supp : ∑ i ∈ supp, m i = 1 := by
        rw [← hm_sum]
        refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi => ?_
        have hnot : ¬ (0 < m i) := by simpa [supp] using hi
        exact le_antisymm (le_of_not_gt hnot) (hm_nn i)
      have hquad_eq : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) =
          1 - ∑ i ∈ supp, (m i) ^ 2 := by
        have hrestrict : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) =
            ∑ i ∈ supp, ∑ j ∈ supp, (if G.Adj i j then m i * m j else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ supp)]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ supp)]
            intro j _ hj
            have hm0 : m j = 0 := le_antisymm (le_of_not_gt (by simpa [supp] using hj)) (hm_nn j)
            simp [hm0]
          · intro i _ hi
            have hm0 : m i = 0 := le_antisymm (le_of_not_gt (by simpa [supp] using hi)) (hm_nn i)
            exact Finset.sum_eq_zero fun j _ => by simp [hm0]
        rw [hrestrict]
        have hpair : ∑ i ∈ supp, ∑ j ∈ supp, (if G.Adj i j then m i * m j else 0) =
            ∑ i ∈ supp, ∑ j ∈ supp, (if i = j then (0 : ℝ) else m i * m j) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, hcliq i hi j hj hij]
        rw [hpair]
        have htot : (∑ i ∈ supp, m i) ^ 2 =
            (∑ i ∈ supp, (m i) ^ 2) +
            ∑ i ∈ supp, ∑ j ∈ supp, (if i = j then (0 : ℝ) else m i * m j) := by
          have h1 : (∑ i ∈ supp, m i) ^ 2 = ∑ i ∈ supp, ∑ j ∈ supp, m i * m j := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          have hsplit : ∀ i j : V, m i * m j =
              (if i = j then (m i) ^ 2 else 0) + (if i = j then (0 : ℝ) else m i * m j) := fun i j => by
            split_ifs with h
            · subst h; ring
            · ring
          rw [h1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
          simp_rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_ite_eq supp i]
          simp [hi]
        rw [hsum_supp, one_pow] at htot
        linarith
      have hcs : 1 / (supp.card : ℝ) ≤ ∑ i ∈ supp, (m i) ^ 2 := by
        set c : ℝ := (supp.card : ℝ)
        have hc_pos : 0 < c := by dsimp only [c]; exact_mod_cast hsupp_pos
        have hsq_nn : 0 ≤ ∑ i ∈ supp, (m i - 1 / c) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        have hexp : ∑ i ∈ supp, (m i - 1 / c) ^ 2 = (∑ i ∈ supp, (m i) ^ 2) - 1 / c := by
          have hrew : ∀ i : V, (m i - 1 / c) ^ 2 = (m i) ^ 2 - (2 / c) * m i + (1 / c) ^ 2 :=
            fun _ => by ring
          simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum_supp, Finset.sum_const, nsmul_eq_mul]
          change (∑ i ∈ supp, (m i) ^ 2) - 2 / c * 1 + c * (1 / c) ^ 2 = _
          field_simp [hc_pos.ne']
          ring
        linarith
      have hinv_le : 1 / (ω : ℝ) ≤ 1 / (supp.card : ℝ) := by
        have hs_pos : (0 : ℝ) < (supp.card : ℝ) := by exact_mod_cast hsupp_pos
        have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
        rw [div_le_div_iff₀ hω_pos hs_pos]
        have hle : (supp.card : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hsupp_le_ω
        linarith
      linarith
    · -- Inductive step: `supp` is not a clique, so there exists a nonadjacent pair `u₀, v₀ ∈ supp`
      push Not at hcliq
      obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hnot₀⟩ := hcliq
      let N : V → ℝ := fun w => ∑ x : V, if G.Adj w x then m x else 0
      -- Pick `(u, v)` with `N v ≤ N u`
      obtain ⟨u, v, huS, hvS, huv, hnot, hNu_ge⟩ :
          ∃ u v : V, u ∈ supp ∧ v ∈ supp ∧ u ≠ v ∧ ¬ G.Adj u v ∧ N v ≤ N u := by
        rcases le_total (N v₀) (N u₀) with hle | hle
        · exact ⟨u₀, v₀, hu₀, hv₀, huv₀, hnot₀, hle⟩
        · exact ⟨v₀, u₀, hv₀, hu₀, huv₀.symm, fun h => hnot₀ (G.symm.symm _ _ h), hle⟩
      -- Shift all mass of `v` onto `u`
      let m' : V → ℝ := fun x => if x = u then m u + m v else if x = v then 0 else m x
      have hm'_nn : ∀ x, 0 ≤ m' x := fun x => by
        dsimp only [m']; split_ifs
        · exact add_nonneg (hm_nn u) (hm_nn v)
        · exact le_rfl
        · exact hm_nn x
      have hm'_sum : ∑ x : V, m' x = 1 := by
        have hdiff : ∑ x : V, (m' x - m x) = 0 := by
          have hrew : ∀ x : V, m' x - m x =
              (if x = u then m v else 0) - (if x = v then m v else 0) := fun x => by
            dsimp only [m']
            by_cases hxu : x = u
            · subst hxu; simp [huv]
            · by_cases hxv : x = v
              · subst hxv; simp [huv.symm]
              · simp [hxu, hxv]
          simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ]
          simp
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hsupp'_sub : Finset.univ.filter (fun x : V => 0 < m' x) ⊆ supp.erase v := by
        intro x hx
        have hpos : 0 < m' x := (Finset.mem_filter.1 hx).2
        have hxv : x ≠ v := by
          intro h; rw [h] at hpos
          have : m' v = 0 := by dsimp only [m']; simp [huv.symm]
          linarith
        refine Finset.mem_erase.2 ⟨hxv, Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩⟩
        by_cases hxu : x = u
        · rw [hxu]; exact (Finset.mem_filter.1 huS).2
        · dsimp only [m'] at hpos; simpa [hxu, hxv] using hpos
      have hcard' : (Finset.univ.filter fun x : V => 0 < m' x).card ≤ k := by
        have h1 := Finset.card_le_card hsupp'_sub
        rw [Finset.card_erase_of_mem hvS] at h1
        change supp.card ≤ k + 1 at hcard
        omega
      -- Quadratic objective increases by `2 * m v * (N u - N v) ≥ 0`
      have hQ_inc : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) ≤
          ∑ i : V, ∑ j : V, (if G.Adj i j then m' i * m' j else 0) := by
        let Δ : V → ℝ := fun x => m' x - m x
        have hΔ : ∀ x : V, Δ x = (if x = u then m v else 0) - (if x = v then m v else 0) := fun x => by
          dsimp only [Δ, m']
          by_cases hxu : x = u
          · subst hxu; simp [huv]
          · by_cases hxv : x = v
            · subst hxv; simp [huv.symm]
            · simp [hxu, hxv]
        have hsplit : ∀ i j : V,
            (if G.Adj i j then m' i * m' j else 0) - (if G.Adj i j then m i * m j else 0) =
            (if G.Adj i j then Δ i * m j else 0) + (if G.Adj i j then m i * Δ j else 0) +
            (if G.Adj i j then Δ i * Δ j else 0) := fun i j => by
          have hi : m' i = m i + Δ i := by dsimp only [Δ]; ring
          have hj : m' j = m j + Δ j := by dsimp only [Δ]; ring
          split_ifs
          · rw [hi, hj]; ring
          · ring
        have hquad0 : ∑ i : V, ∑ j : V, (if G.Adj i j then Δ i * Δ j else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hadj
          · by_cases hiu : i = u
            · by_cases hjv : j = v
              · rw [hiu, hjv] at hadj; exact (hnot hadj).elim
              · by_cases hju : j = u
                · rw [hiu, hju] at hadj; exact (G.loopless.irrefl u hadj).elim
                · rw [hΔ j]; simp [hju, hjv]
            · by_cases hiv : i = v
              · by_cases hju : j = u
                · rw [hiv, hju] at hadj; exact (hnot (G.symm.symm _ _ hadj)).elim
                · by_cases hjv : j = v
                  · rw [hiv, hjv] at hadj; exact (G.loopless.irrefl v hadj).elim
                  · rw [hΔ j]; simp [hju, hjv]
              · rw [hΔ i]; simp [hiu, hiv]
          · rfl
        have hlin1 : ∑ i : V, ∑ j : V, (if G.Adj i j then Δ i * m j else 0) = m v * (N u - N v) := by
          have h1 : ∀ i : V, ∑ j : V, (if G.Adj i j then Δ i * m j else 0) = Δ i * N i := fun i => by
            dsimp only [N]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          simp_rw [h1, hΔ]
          have h2 : ∀ i : V, ((if i = u then m v else 0) - (if i = v then m v else 0)) * N i =
              (if i = u then m v * N u else 0) - (if i = v then m v * N v else 0) := fun i => by
            by_cases h1' : i = u
            · simp only [h1', huv, ↓reduceIte]; ring
            · by_cases h2' : i = v
              · simp only [h2', huv.symm, ↓reduceIte]; ring
              · simp only [h1', h2', ↓reduceIte]; ring
          simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ]
          simp; ring
        have hlin2 : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * Δ j else 0) = m v * (N u - N v) := by
          rw [Finset.sum_comm]
          have hsym : ∀ j i : V, (if G.Adj i j then m i * Δ j else 0) =
              (if G.Adj j i then Δ j * m i else 0) := fun j i => by
            by_cases hij : G.Adj i j
            · simp only [hij, G.symm.symm _ _ hij, ↓reduceIte, mul_comm]
            · have hji : ¬ G.Adj j i := fun h => hij (G.symm.symm _ _ h)
              simp only [hij, hji, ↓reduceIte]
          simp_rw [hsym]
          exact hlin1
        have hdiff_eq : (∑ i : V, ∑ j : V, if G.Adj i j then m' i * m' j else 0) -
            (∑ i : V, ∑ j : V, if G.Adj i j then m i * m j else 0) = 2 * m v * (N u - N v) := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib, hlin1, hlin2, hquad0]
          ring
        have hmv_nn : 0 ≤ m v := hm_nn v
        nlinarith
      exact le_trans hQ_inc (ih m' hm'_nn hm'_sum hcard')

/-- **Turán's Edge-Count Theorem (Corollary of Motzkin–Straus):**
For ANY finite simple graph `G` with no clique of size `ω + 1` (`G.CliqueFree (ω + 1)`, `ω ≥ 1`),
the ordered-adjacency count and undirected edge count satisfy:
1. `((Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card : ℝ) ≤ (1 - 1 / ω) * |V|²`;
2. `(G.edgeFinset.card : ℝ) ≤ (1 - 1 / ω) * |V|² / 2`. -/
theorem turan_edge_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : ℕ} (hω : 1 ≤ ω) (hcf : G.CliqueFree (ω + 1)) :
    (((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card : ℝ) ≤
      (1 - 1 / (ω : ℝ)) * (Fintype.card V : ℝ) ^ 2 ∧
    (G.edgeFinset.card : ℝ) ≤ (1 - 1 / (ω : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have h1m_nn : 0 ≤ 1 - 1 / (ω : ℝ) := by
    have : 1 / (ω : ℝ) ≤ 1 := (div_le_one hω_pos).2 (by exact_mod_cast hω)
    linarith
  -- Double counting: `|{(u, v) | G.Adj u v}| = 2 * |G.edgeFinset|`
  have hdouble : ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card =
      2 * G.edgeFinset.card := by
    let Eord : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
    let φ : V × V → Sym2 V := fun p => s(p.1, p.2)
    have hmaps : ∀ p ∈ Eord, φ p ∈ G.edgeFinset := fun p hp => by
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.1 hp).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib2 : ∀ e ∈ G.edgeFinset, (Eord.filter fun p => φ p = e).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.1 he
        have hba : G.Adj b a := G.symm.symm _ _ hab
        have hne : a ≠ b := G.ne_of_adj hab
        have hpair : Eord.filter (fun p => φ p = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Eord, φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, hxy⟩; exact hxy
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
        rw [hpair, Finset.card_pair]
        intro h; exact hne (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hord : (((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card : ℝ) ≤
      (1 - 1 / (ω : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
    by_cases hn0 : Fintype.card V = 0
    · have hemp : ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p _
        have := Fintype.card_pos_iff.mpr ⟨p.1⟩
        omega
      rw [hemp, Finset.card_empty, hn0]; simp
    · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      let m : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
      have hm_nn : ∀ i : V, 0 ≤ m i := fun _ => by positivity
      have hm_sum : ∑ i : V, m i = 1 := by
        simp only [m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      have hms := motzkin_straus_cliqueFree hω hcf hm_nn hm_sum
      have hsum_eq : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) =
          (((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card : ℝ) /
            (Fintype.card V : ℝ) ^ 2 := by
        rw [← Fintype.sum_prod_type']
        have hrew : ∀ p : V × V, (if G.Adj p.1 p.2 then m p.1 * m p.2 else 0) =
            (if G.Adj p.1 p.2 then (1 : ℝ) else 0) / (Fintype.card V : ℝ) ^ 2 := fun p => by
          dsimp only [m]; split_ifs <;> ring
        simp_rw [hrew, ← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hsum_eq, div_le_iff₀ (sq_pos_of_pos hn_pos)] at hms
      exact hms
  have hdoubleR : (((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card : ℝ) =
      2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hdouble
  exact ⟨hord, by linarith⟩

/-- **Motzkin–Straus Weighted Triangle-Free Simple-Graph Edge Bound (`ω = 2` Specialization):**
For ANY finite triangle-free simple graph `G` and ANY probability vector `m ≥ 0` (`∑ m = 1`),
`∑ i, ∑ j, (if G.Adj i j then m i * m j else 0) ≤ 1 / 2`. -/
theorem weighted_triangleFree_simpleGraph_sum_le_half [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {m : V → ℝ} (hm_nn : ∀ i, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1) :
    ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) ≤ 1 / 2 := by
  have hcf : G.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2
    have h1 : G.Adj a b := ht.1 (by simp) (by simp) hab
    have h2 : G.Adj b c := ht.1 (by simp) (by simp) hbc
    have h3 : G.Adj a c := ht.1 (by simp) (by simp) hac
    exact htf a b c h1 h2 h3
  have h := motzkin_straus_cliqueFree (ω := 2) (by omega) hcf hm_nn hm_sum
  norm_num at h
  exact h

/-- Predicate: `D` has no transitive triangle (`a → b → c` excludes `a → c`). -/
def NoTransitiveTriangle (D : Digraph V) : Prop :=
  ∀ a b c : V, D.adj a b → D.adj b c → ¬ D.adj a c

/-- Regularity predicate: every vertex has out-degree `d` and in-degree `d`. -/
def IsRegularDigraph [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, (outNbhd D v).card = d ∧ (inNbhd D v).card = d

/-- **Weighted Triangle-Free Digraph Edge Bound:**
For any `QFree(3)` digraph `D` with no transitive triangles and any probability `m ≥ 0` (`∑ m = 1`),
`∑ i, ∑ j, (if D.adj i j then m i * m j else 0) ≤ 1 / 4`. -/
theorem weighted_triangleFree_edge_sum_le_quarter [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : QFree D 3) (hNT : NoTransitiveTriangle D)
    {m : V → ℝ} (hm_nn : ∀ i, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1) :
    ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) ≤ 1 / 4 := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  let G : SimpleGraph V :=
    { Adj := fun u v => D.adj u v ∨ D.adj v u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩ }
  have htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    intro a b c hab hbc hac
    rcases hab with hab | hba <;> rcases hbc with hbc | hcb <;> rcases hac with hac | hca
    · exact hNT a b c hab hbc hac
    · exact hQ 3 (by omega) (le_refl 3) ⟨a, ⟨b, hab, ⟨c, hbc, ⟨a, hca, rfl⟩⟩⟩⟩
    · exact hNT a c b hac hcb hab
    · exact hNT c a b hca hab hcb
    · exact hNT b a c hba hac hbc
    · exact hNT b c a hbc hca hba
    · exact hQ 3 (by omega) (le_refl 3) ⟨a, ⟨c, hac, ⟨b, hcb, ⟨a, hba, rfl⟩⟩⟩⟩
    · exact hNT c b a hcb hba hca
  have hhalf := weighted_triangleFree_simpleGraph_sum_le_half htf hm_nn hm_sum
  have hdouble : ∑ i : V, ∑ j : V, (if G.Adj i j then m i * m j else 0) =
      2 * ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) := by
    have hsplit : ∀ i j : V, (if G.Adj i j then m i * m j else 0) =
        (if D.adj i j then m i * m j else 0) + (if D.adj j i then m i * m j else 0) := fun i j => by
      change (if D.adj i j ∨ D.adj j i then m i * m j else 0) = _
      by_cases h1 : D.adj i j
      · have h2 : ¬ D.adj j i := hOr i j h1
        simp [h1, h2]
      · by_cases h2 : D.adj j i <;> simp [h1, h2]
    have hrev : ∑ i : V, ∑ j : V, (if D.adj j i then m i * m j else 0) =
        ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, hrev]
    ring
  have hhalf' : 2 * ∑ i : V, ∑ j : V, (if D.adj i j then m i * m j else 0) ≤ 1 / 2 := by
    rw [← hdouble]
    convert hhalf
  linarith

/-- Strong connectivity of a lexicographic substitution `B.lex H` whenever `B` is strongly
connected on `|ι| ≥ 2` and every fiber `α i` is nonempty. -/
lemma lex_isStronglyConnected {ι : Type*} [Fintype ι] {B : Digraph ι}
    (hcard : 2 ≤ Fintype.card ι) (hSC : B.IsStronglyConnected)
    {α : ι → Type*} [∀ i, Nonempty (α i)] (H : ∀ i, Digraph (α i)) :
    (B.lex H).IsStronglyConnected := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hreach_ne : ∀ (x y : Σ i, α i), x.1 ≠ y.1 → (B.lex H).Reaches x y := by
    intro x y hne
    have htg : Relation.TransGen B.adj x.1 y.1 :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC x.1 y.1)).resolve_left hne.symm
    have hlift : ∀ a b : ι, Relation.TransGen B.adj a b →
        ∀ (u : α a) (v : α b), (B.lex H).Reaches ⟨a, u⟩ ⟨b, v⟩ := by
      intro a b h
      induction h with
      | single hab =>
        intro u v
        exact Relation.ReflTransGen.single (Or.inl hab)
      | @tail b c _ hbc ih =>
        intro u v
        exact Relation.ReflTransGen.tail (ih u (Classical.arbitrary (α b))) (Or.inl hbc)
    exact hlift x.1 y.1 htg x.2 y.2
  intro x y
  by_cases hxy : x.1 = y.1
  · obtain ⟨j, hj⟩ := exists_ne x.1
    let z : Σ i, α i := ⟨j, Classical.arbitrary (α j)⟩
    exact (hreach_ne x z hj.symm).trans (hreach_ne z y (hxy ▸ hj))
  · exact hreach_ne x y hxy

/-- Preservation of `QFree(3)` under lexicographic substitution `B.lex H`. -/
lemma lex_qFree_three {ι : Type*} {B : Digraph ι} (hQB : QFree B 3)
    {α : ι → Type*} {H : ∀ i, Digraph (α i)} (hQH : ∀ i, QFree (H i) 3) :
    QFree (B.lex H) 3 := by
  have hOrB : IsOriented B := isOriented_of_qFree (by omega) hQB
  have hstep_proj : ∀ {x y : Σ i, α i}, (B.lex H).adj x y →
      B.adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (H y.1).adj (h ▸ x.2) y.2 := fun h => h
  intro m hm1 hm3 ⟨v₀, hcyc⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl
  · rcases hcyc with ⟨w, hvw, hwv⟩
    exact (B.lex H).loopless v₀ (hwv ▸ hvw)
  · rcases hcyc with ⟨v₁, h01, ⟨v₂, h12, h20⟩⟩
    subst v₂
    rcases hstep_proj h01 with hB01 | ⟨heq1, hH01⟩
    · rcases hstep_proj h12 with hB10 | ⟨heq2, _⟩
      · exact hOrB v₀.1 v₁.1 hB01 hB10
      · exact B.loopless v₀.1 (heq2 ▸ hB01)
    · rcases hstep_proj h12 with hB10 | ⟨heq2, hH10⟩
      · exact B.loopless v₀.1 (heq1 ▸ hB10)
      · rcases v₀ with ⟨i, a⟩
        rcases v₁ with ⟨j, b⟩
        dsimp only at heq1 heq2
        subst heq1
        exact hQH i 2 (by omega) (by omega) ⟨a, ⟨b, hH01, ⟨a, hH10, rfl⟩⟩⟩
  · rcases hcyc with ⟨v₁, h01, ⟨v₂, h12, ⟨v₃, h23, h30⟩⟩⟩
    subst v₃
    rcases hstep_proj h01 with hB01 | ⟨e01, hH01⟩
    · rcases hstep_proj h12 with hB12 | ⟨e12, _⟩
      · rcases hstep_proj h23 with hB20 | ⟨e20, _⟩
        · exact hQB 3 (by omega) (le_refl 3) ⟨v₀.1, ⟨v₁.1, hB01, ⟨v₂.1, hB12, ⟨v₀.1, hB20, rfl⟩⟩⟩⟩
        · exact hOrB v₀.1 v₁.1 hB01 (e20 ▸ hB12)
      · rcases hstep_proj h23 with hB20 | ⟨e20, _⟩
        · exact hOrB v₀.1 v₁.1 hB01 (e12 ▸ hB20)
        · exact B.loopless v₀.1 ((e12.trans e20) ▸ hB01)
    · rcases hstep_proj h12 with hB12 | ⟨e12, hH12⟩
      · rcases hstep_proj h23 with hB20 | ⟨e20, _⟩
        · exact hOrB v₁.1 v₂.1 hB12 (e01 ▸ hB20)
        · exact B.loopless v₁.1 ((e20.trans e01) ▸ hB12)
      · rcases hstep_proj h23 with hB20 | ⟨e20, hH20⟩
        · exact B.loopless v₂.1 ((e01.trans e12).symm ▸ hB20)
        · rcases v₀ with ⟨i, a⟩
          rcases v₁ with ⟨j, b⟩
          rcases v₂ with ⟨k, c⟩
          dsimp only at e01 e12 e20
          subst e01; subst e12
          exact hQH i 3 (by omega) (le_refl 3) ⟨a, ⟨b, hH01, ⟨c, hH12, ⟨a, hH20, rfl⟩⟩⟩⟩

/-- **Arbitrary Regular-Fiber Lexicographic Composition Closure:**
Substituting arbitrary regular `QFree(3)` fibers `H i` (arbitrary finite nonempty sizes `n_i ≥ 1`
and regular degrees `d_i`, which may contain internal shortcuts!) into ANY strongly connected
shortcut-free `QFree(3)` base `B` on `|ι| ≥ 2` vertices produces a strongly connected `QFree(3)`
digraph `D = B.lex H` on which EVERY positive exact load solution `(I + 3 • A) *ᵥ x = 1` and
stationary law `π` satisfy:
1. `stationaryQuad D 3 m ≤ 1`;
2. `1 ≤ ∑ v, x v`;
3. `0 ≤ powerScore D x h β` and `0 ≤ tiltedScore D x z (fun u => u ^ β)` for ALL `0 ≤ β ≤ 2`;
4. `0 ≤ tiltedScore D x z φ` for ALL positive nondecreasing `φ` with `φ(u)/u` nonincreasing;
5. `0 ≤ stationaryScore D x π`. -/
theorem regularFiber_shortcutFree_base_quadratic_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} (hcardB : 2 ≤ Fintype.card ι) (hSCB : B.IsStronglyConnected)
    (hQB : QFree B 3) (hNTB : NoTransitiveTriangle B)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {H : ∀ i, Digraph (α i)} {d : ι → ℕ}
    (hQH : ∀ i, QFree (H i) 3) (hreg : ∀ i, IsRegularDigraph (H i) (d i))
    {x π : (Σ i, α i) → ℝ} (hx : ∀ v, 0 < x v)
    (hload : loadMatrix (B.lex H) 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v, π v = 1)
    (hPπ : (weightBiasedMarkov (B.lex H) x)ᵀ *ᵥ π = π) :
    let D := B.lex H
    let s := outMass D x
    let m := dualProb π s
    let z := dualPotential π x s
    let h := normPotential π x s
    (stationaryQuad D 3 m ≤ 1) ∧
    (1 ≤ ∑ v, x v) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x h β ∧ 0 ≤ tiltedScore D x z (fun u => u ^ β)) ∧
    (∀ φ : ℝ → ℝ, (∀ u, 0 < u → 0 < φ u) →
      (∀ u v, 0 < u → u ≤ v → φ u ≤ φ v) →
      (∀ u v, 0 < u → u ≤ v → φ v / v ≤ φ u / u) →
      0 ≤ tiltedScore D x z φ) ∧
    (0 ≤ stationaryScore D x π) := by
  dsimp only
  let D := B.lex H
  have hcardD : 2 ≤ Fintype.card (Σ i, α i) := by
    rw [Fintype.card_sigma]
    calc 2 ≤ Fintype.card ι := hcardB
      _ = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i : ι, Fintype.card (α i) := Finset.sum_le_sum fun i _ => Fintype.card_pos
  have hSCD : D.IsStronglyConnected := lex_isStronglyConnected hcardB hSCB H
  have hQD : QFree D 3 := lex_qFree_three hQB hQH
  have hOrD : IsOriented D := isOriented_of_qFree (by omega) hQD
  have hOD := (strong_card_ge_two_nbhd_nonempty hcardD hSCD).1
  have hOB := (strong_card_ge_two_nbhd_nonempty hcardB hSCB).1
  -- Fiber totals `X i`, fiber sizes `n i`, and admissible internal loads `λ i = (1 + 3 d i) / n i ≤ 1`
  let X : ι → ℝ := fun i => ∑ u : α i, x ⟨i, u⟩
  let n : ι → ℝ := fun i => (Fintype.card (α i) : ℝ)
  let lam : ι → ℝ := fun i => (1 + 3 * (d i : ℝ)) / n i
  have hX_pos : ∀ i : ι, 0 < X i := fun i =>
    Finset.sum_pos (fun u _ => hx ⟨i, u⟩) Finset.univ_nonempty
  have hn_pos : ∀ i : ι, 0 < n i := fun i => by
    dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := α i))
  have hlam_bnds : ∀ i : ι, 0 ≤ lam i ∧ lam i ≤ 1 := fun i => by
    have hcard_ge := regular_qFree3_card_ge (hQH i) (hreg i)
    have hreal : (1 + 3 * (d i : ℝ)) ≤ n i := by dsimp only [n]; exact_mod_cast hcard_ge
    refine ⟨div_nonneg (by positivity) (le_of_lt (hn_pos i)),
      (div_le_one (hn_pos i)).2 hreal⟩
  -- Out-mass in `D` splits into internal fiber out-mass + base out-mass `outMass B X i`
  have houtD_eq : ∀ (i : ι) (u : α i),
      outMass D x ⟨i, u⟩ = outMass (H i) (fun v => x ⟨i, v⟩) u + outMass B X i := by
    intro i u
    unfold outMass mass
    have hfilt : outNbhd D ⟨i, u⟩ = Finset.univ.filter fun w => D.adj ⟨i, u⟩ w := by
      ext w; simp [mem_outNbhd]
    rw [hfilt, Finset.sum_filter, Fintype.sum_sigma]
    have hsplit : ∀ j : ι,
        ∑ v : α j, (if D.adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨j, v⟩ else 0) =
        (if j = i then outMass (H i) (fun w => x ⟨i, w⟩) u else 0) +
        (if B.adj i j then X j else 0) := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, B.loopless j, add_zero]
        have hf : outNbhd (H j) u = Finset.univ.filter fun v => (H j).adj u v := by
          ext v; simp [mem_outNbhd]
        unfold outMass mass
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hadj_iff : D.adj ⟨j, u⟩ ⟨j, v⟩ ↔ (H j).adj u v := by
          change (B.adj j j ∨ ∃ h : j = j, (H j).adj (h ▸ u) v) ↔ (H j).adj u v
          simp [B.loopless j]
        by_cases hh : (H j).adj u v
        · simp only [hadj_iff.mpr hh, hh, ↓reduceIte]
        · simp only [mt hadj_iff.mp hh, hh, ↓reduceIte]
      · simp only [hji, ↓reduceIte, zero_add]
        have hadj_iff : ∀ v : α j, D.adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := fun v => by
          change (B.adj i j ∨ ∃ h : i = j, (H j).adj (h ▸ u) v) ↔ B.adj i j
          simp [Ne.symm hji]
        by_cases hB : B.adj i j
        · simp only [hB, ↓reduceIte]
          exact Finset.sum_congr rfl fun v _ => by simp only [(hadj_iff v).mpr hB, ↓reduceIte]
        · simp only [hB, ↓reduceIte]
          exact Finset.sum_eq_zero fun v _ => by simp only [mt (hadj_iff v).mp hB, ↓reduceIte]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    have hfB : outNbhd B i = Finset.univ.filter fun j => B.adj i j := by
      ext j; simp [mem_outNbhd]
    rw [hfB, Finset.sum_filter]
  -- Fiber-constancy of `x` via modular invertibility of `loadMatrix (H i) 3`
  have hx_const : ∀ (i : ι) (u : α i), x ⟨i, u⟩ = X i / n i := by
    intro i
    let y : α i → ℝ := fun u => x ⟨i, u⟩
    let c₀ : ℝ := 1 - 3 * outMass B X i
    let z_const : α i → ℝ := fun _ => c₀ / (1 + 3 * (d i : ℝ))
    have hden_pos : (0 : ℝ) < 1 + 3 * (d i : ℝ) := by positivity
    have hMy : loadMatrix (H i) 3 *ᵥ y = fun _ => c₀ := by
      ext u
      rw [loadMatrix_mulVec]
      have hrow := congrFun hload ⟨i, u⟩
      rw [loadMatrix_mulVec, houtD_eq i u] at hrow
      dsimp only [y, c₀]; linarith
    have hMz : loadMatrix (H i) 3 *ᵥ z_const = fun _ => c₀ := by
      ext u
      rw [loadMatrix_mulVec]
      have hout : outMass (H i) z_const u = (d i : ℝ) * (c₀ / (1 + 3 * (d i : ℝ))) := by
        unfold outMass mass
        simp only [z_const, Finset.sum_const, nsmul_eq_mul, (hreg i u).1]
      rw [hout]
      dsimp only [z_const]
      have hne : (1 + 3 * (d i : ℝ)) ≠ 0 := ne_of_gt hden_pos
      field_simp [hne]
    have hy_eq_z : y = z_const :=
      loadMatrix_nat_mulVec_injective (H i) (q := 3) (by omega) (by
        have h3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
        rw [h3]; exact hMy.trans hMz.symm)
    have hX_eq : X i = n i * (c₀ / (1 + 3 * (d i : ℝ))) := by
      dsimp only [X, n]
      have : ∀ u : α i, x ⟨i, u⟩ = c₀ / (1 + 3 * (d i : ℝ)) := fun u => congrFun hy_eq_z u
      simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro u
    have hu := congrFun hy_eq_z u
    change x ⟨i, u⟩ = c₀ / (1 + 3 * (d i : ℝ)) at hu
    rw [hu, hX_eq, mul_div_cancel_left₀ _ (ne_of_gt (hn_pos i))]
  -- Base load equation `lam i * X i + 3 * outMass B X i = 1`
  have hbase_load : ∀ i : ι, lam i * X i + 3 * outMass B X i = 1 := fun i => by
    let u₀ : α i := Classical.arbitrary (α i)
    have hrow := congrFun hload ⟨i, u₀⟩
    rw [loadMatrix_mulVec, houtD_eq i u₀] at hrow
    have houtH : outMass (H i) (fun v => x ⟨i, v⟩) u₀ = (d i : ℝ) * (X i / n i) := by
      unfold outMass mass
      simp_rw [hx_const i]
      rw [Finset.sum_const, nsmul_eq_mul, (hreg i u₀).1]
    rw [hx_const i u₀, houtH] at hrow
    dsimp only [lam]
    have hn0 : n i ≠ 0 := ne_of_gt (hn_pos i)
    field_simp [hn0] at hrow ⊢
    linarith
  -- Stationary law `pB` on base `B` and base dual probability `mB`
  obtain ⟨pB, hpB_pos, hpB_sum, hPpB, _⟩ := exists_weightBiased_stationary hcardB hSCB hX_pos
  let bB : ι → ℝ := fun i => (1 - lam i * X i)⁻¹
  let μB : ℝ := ∑ j : ι, pB j * bB j
  let mB : ι → ℝ := fun i => pB i * bB i / μB
  have h1mlX : ∀ i : ι, 1 - lam i * X i = 3 * outMass B X i := fun i => by linarith [hbase_load i]
  have hsB_pos : ∀ i : ι, 0 < outMass B X i := fun i => Finset.sum_pos (fun u _ => hX_pos u) (hOB i)
  have hbB_pos : ∀ i : ι, 0 < bB i := fun i => by
    dsimp only [bB]; rw [h1mlX i]; exact inv_pos.mpr (mul_pos (by norm_num) (hsB_pos i))
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hμB_pos : 0 < μB :=
    Finset.sum_pos (fun i _ => mul_pos (hpB_pos i) (hbB_pos i)) Finset.univ_nonempty
  have hmB_pos : ∀ i : ι, 0 < mB i := fun i => div_pos (mul_pos (hpB_pos i) (hbB_pos i)) hμB_pos
  have hmB_sum : ∑ i : ι, mB i = 1 := by
    dsimp only [mB]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hμB_pos)
  have hmB_bal : ∀ i : ι, mB i * outMass B X i = X i * inMass B mB i := fun i => by
    have hbal := dualMeasure_balance hPpB i
    have hm_rel : ∀ j : ι, mB j = dualMeasure pB (outMass B X) j / (3 * μB) := fun j => by
      dsimp only [mB, bB, dualMeasure]
      rw [h1mlX j]
      have h1 : outMass B X j ≠ 0 := ne_of_gt (hsB_pos j)
      have h2 : μB ≠ 0 := ne_of_gt hμB_pos
      field_simp [h1, h2]
    have hin : inMass B mB i = inMass B (dualMeasure pB (outMass B X)) i / (3 * μB) := by
      unfold inMass mass
      simp_rw [hm_rel, ← Finset.sum_div]
    rw [hm_rel i, hin]
    have h1 : dualMeasure pB (outMass B X) i * outMass B X i = pB i :=
      div_mul_cancel₀ _ (ne_of_gt (hsB_pos i))
    calc dualMeasure pB (outMass B X) i / (3 * μB) * outMass B X i
        = (dualMeasure pB (outMass B X) i * outMass B X i) / (3 * μB) := by ring
      _ = pB i / (3 * μB) := by rw [h1]
      _ = X i * (inMass B (dualMeasure pB (outMass B X)) i / (3 * μB)) := by rw [hbal]; ring
  -- Lifted dual probability `m_lift ⟨i, u⟩ = mB i / n i` equals `dualProb π (outMass D x)`
  let m_lift : (Σ i, α i) → ℝ := fun v => mB v.1 / n v.1
  have hm_lift_pos : ∀ v, 0 < m_lift v := fun v => div_pos (hmB_pos v.1) (hn_pos v.1)
  have hm_lift_sum : ∑ v : Σ i, α i, m_lift v = 1 := by
    rw [Fintype.sum_sigma]
    have hfib : ∀ i : ι, ∑ _u : α i, mB i / n i = mB i := fun i => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ (mB i) (ne_of_gt (hn_pos i))
    simp_rw [m_lift, hfib]
    exact hmB_sum
  have hsD_pos : ∀ v, 0 < outMass D x v := fun v => Finset.sum_pos (fun u _ => hx u) (hOD v)
  -- Verify fiber-uniform balance `m_lift v * s_D v = x v * inMass D m_lift v`
  have hm_lift_bal : ∀ v : Σ i, α i, m_lift v * outMass D x v = x v * inMass D m_lift v := by
    rintro ⟨i, u⟩
    have hsD : outMass D x ⟨i, u⟩ = (d i : ℝ) * (X i / n i) + outMass B X i := by
      rw [houtD_eq i u]
      congr 1
      unfold outMass mass
      simp_rw [hx_const i]
      rw [Finset.sum_const, nsmul_eq_mul, (hreg i u).1]
    have hinD : inMass D m_lift ⟨i, u⟩ = (d i : ℝ) * (mB i / n i) + inMass B mB i := by
      unfold inMass mass
      have hfilt : inNbhd D ⟨i, u⟩ = Finset.univ.filter fun w => D.adj w ⟨i, u⟩ := by
        ext w; simp [mem_inNbhd]
      rw [hfilt, Finset.sum_filter, Fintype.sum_sigma]
      have hsplit : ∀ j : ι,
          ∑ v : α j, (if D.adj ⟨j, v⟩ ⟨i, u⟩ then m_lift ⟨j, v⟩ else 0) =
          (if j = i then (d i : ℝ) * (mB i / n i) else 0) +
          (if B.adj j i then mB j else 0) := fun j => by
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, B.loopless j, add_zero]
          have hf : inNbhd (H j) u = Finset.univ.filter fun v => (H j).adj v u := by
            ext v; simp [mem_inNbhd]
          have hadj_iff : ∀ v : α j, D.adj ⟨j, v⟩ ⟨j, u⟩ ↔ (H j).adj v u := fun v => by
            change (B.adj j j ∨ ∃ h : j = j, (H j).adj (h ▸ v) u) ↔ (H j).adj v u
            simp [B.loopless j]
          calc ∑ v : α j, (if D.adj ⟨j, v⟩ ⟨j, u⟩ then m_lift ⟨j, v⟩ else 0)
              = ∑ v : α j, (if (H j).adj v u then mB j / n j else 0) :=
                Finset.sum_congr rfl fun v _ => by
                  by_cases hh : (H j).adj v u
                  · simp only [(hadj_iff v).mpr hh, hh, ↓reduceIte, m_lift]
                  · simp only [mt (hadj_iff v).mp hh, hh, ↓reduceIte]
            _ = ∑ _v ∈ inNbhd (H j) u, mB j / n j := by rw [hf, Finset.sum_filter]
            _ = (d j : ℝ) * (mB j / n j) := by rw [Finset.sum_const, nsmul_eq_mul, (hreg j u).2]
        · simp only [hji, ↓reduceIte, zero_add]
          have hadj_iff : ∀ v : α j, D.adj ⟨j, v⟩ ⟨i, u⟩ ↔ B.adj j i := fun v => by
            change (B.adj j i ∨ ∃ h : j = i, (H i).adj (h ▸ v) u) ↔ B.adj j i
            simp [hji]
          by_cases hB : B.adj j i
          · simp only [hB, ↓reduceIte]
            calc ∑ v : α j, (if D.adj ⟨j, v⟩ ⟨i, u⟩ then m_lift ⟨j, v⟩ else 0)
                = ∑ _v : α j, mB j / n j :=
                  Finset.sum_congr rfl fun v _ => by simp only [(hadj_iff v).mpr hB, ↓reduceIte, m_lift]
              _ = mB j := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  exact mul_div_cancel₀ (mB j) (ne_of_gt (hn_pos j))
          · simp only [hB, ↓reduceIte]
            exact Finset.sum_eq_zero fun v _ => by simp only [mt (hadj_iff v).mp hB, ↓reduceIte]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      have hfB : inNbhd B i = Finset.univ.filter fun j => B.adj j i := by
        ext j; simp [mem_inNbhd]
      rw [hfB, Finset.sum_filter]
    rw [hsD, hinD, hx_const i u]
    dsimp only [m_lift]
    have hbal := hmB_bal i
    calc (mB i / n i) * ((d i : ℝ) * (X i / n i) + outMass B X i)
        = (d i : ℝ) * (mB i * X i) / (n i) ^ 2 + (mB i * outMass B X i) / n i := by ring
      _ = (d i : ℝ) * (mB i * X i) / (n i) ^ 2 + (X i * inMass B mB i) / n i := by rw [hbal]
      _ = (X i / n i) * ((d i : ℝ) * (mB i / n i) + inMass B mB i) := by ring
  -- Show `π_lift v = m_lift v * outMass D x v / Z` is stationary for `weightBiasedMarkov D x`
  set Z_norm : ℝ := ∑ v : Σ i, α i, m_lift v * outMass D x v
  have : Nonempty (Σ i, α i) := Fintype.card_pos_iff.mp (by omega)
  have hZ_pos : 0 < Z_norm :=
    Finset.sum_pos (fun v _ => mul_pos (hm_lift_pos v) (hsD_pos v)) Finset.univ_nonempty
  let π_lift : (Σ i, α i) → ℝ := fun v => m_lift v * outMass D x v / Z_norm
  have hπ_lift_nn : ∀ v, 0 ≤ π_lift v := fun v =>
    div_nonneg (mul_nonneg (le_of_lt (hm_lift_pos v)) (le_of_lt (hsD_pos v))) (le_of_lt hZ_pos)
  have hπ_lift_sum : ∑ v, π_lift v = 1 := by
    dsimp only [π_lift]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos)
  have hPπ_lift : (weightBiasedMarkov D x)ᵀ *ᵥ π_lift = π_lift := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov, Matrix.of_apply]
    have hterm : ∀ w : Σ i, α i, (if D.adj w v then x v / outMass D x w else 0) * π_lift w =
        if D.adj w v then (x v / Z_norm) * m_lift w else 0 := fun w => by
      dsimp only [π_lift]
      split_ifs
      · have hs0 : outMass D x w ≠ 0 := ne_of_gt (hsD_pos w)
        have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
        field_simp [hs0, hZ0]
      · simp
    simp_rw [hterm]
    have hfilt : inNbhd D v = Finset.univ.filter fun w => D.adj w v := by
      ext w; simp [mem_inNbhd]
    rw [← Finset.sum_filter, ← hfilt, ← Finset.mul_sum]
    change (x v / Z_norm) * inMass D m_lift v = m_lift v * outMass D x v / Z_norm
    rw [div_mul_eq_mul_div, ← hm_lift_bal v]
  have hπ_eq : π_lift = π :=
    weightBiased_stationary_unique hcardD hSCD hx hπ_pos hπ_sum hPπ hπ_lift_nn hπ_lift_sum hPπ_lift
  -- Hence `dualProb π (outMass D x) = m_lift`!
  have hm_eq_lift : dualProb π (outMass D x) = m_lift := by
    have hν : ∀ v, dualMeasure π (outMass D x) v = m_lift v / Z_norm := fun v => by
      rw [← hπ_eq]
      dsimp only [dualMeasure, π_lift]
      have hs0 : outMass D x v ≠ 0 := ne_of_gt (hsD_pos v)
      have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
      field_simp [hs0, hZ0]
    have hΛ : dualLambda π (outMass D x) = 1 / Z_norm := by
      unfold dualLambda
      simp_rw [hν, ← Finset.sum_div, hm_lift_sum]
    ext v
    unfold dualProb
    rw [hν v, hΛ]
    have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
    field_simp [hZ0]
  -- Compute `stationaryQuad D 3 m = ∑ i, lam i * mB i ^ 2 + 3 * ∑_{i → j in B} mB i * mB j`
  have hC_eq : stationaryQuad D 3 (dualProb π (outMass D x)) =
      (∑ i : ι, lam i * (mB i) ^ 2) +
      3 * ∑ i : ι, ∑ j : ι, (if B.adj i j then mB i * mB j else 0) := by
    rw [hm_eq_lift]
    unfold stationaryQuad
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    have hblock : ∀ i : ι,
        ∑ u : α i, ∑ j : ι, ∑ v : α j,
          m_lift ⟨i, u⟩ * loadMatrix D 3 ⟨i, u⟩ ⟨j, v⟩ * m_lift ⟨j, v⟩ =
        lam i * (mB i) ^ 2 + 3 * ∑ j : ι, (if B.adj i j then mB i * mB j else 0) := by
      intro i
      rw [Finset.sum_comm]
      have hpair : ∀ j : ι,
          ∑ u : α i, ∑ v : α j,
            m_lift ⟨i, u⟩ * loadMatrix D 3 ⟨i, u⟩ ⟨j, v⟩ * m_lift ⟨j, v⟩ =
          (if j = i then lam i * (mB i) ^ 2 else 0) +
          3 * (if B.adj i j then mB i * mB j else 0) := fun j => by
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, B.loopless j, mul_zero, add_zero]
          have hterm : ∀ u v : α j,
              m_lift ⟨j, u⟩ * loadMatrix D 3 ⟨j, u⟩ ⟨j, v⟩ * m_lift ⟨j, v⟩ =
              ((if u = v then (1 : ℝ) else 0) + 3 * (if (H j).adj u v then 1 else 0)) *
                (mB j / n j) ^ 2 := fun u v => by
            rw [loadMatrix_apply]
            have heq_iff : (⟨j, u⟩ : Σ k, α k) = ⟨j, v⟩ ↔ u = v := by simp
            have hadj_iff : D.adj ⟨j, u⟩ ⟨j, v⟩ ↔ (H j).adj u v := by
              change (B.adj j j ∨ ∃ h : j = j, (H j).adj (h ▸ u) v) ↔ (H j).adj u v
              simp [B.loopless j]
            dsimp only [m_lift]
            simp only [heq_iff, hadj_iff]
            ring
          simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hdiag : ∀ u : α j, ∑ v : α j, (if u = v then (1 : ℝ) else 0) = 1 := fun u => by
            rw [Finset.sum_ite_eq Finset.univ u]; simp
          have hdeg : ∀ u : α j, ∑ v : α j, (if (H j).adj u v then (1 : ℝ) else 0) = (d j : ℝ) := fun u => by
            have hf : outNbhd (H j) u = Finset.univ.filter fun v => (H j).adj u v := by
              ext v; simp [mem_outNbhd]
            rw [← Finset.sum_filter, ← hf, Finset.sum_const, nsmul_eq_mul, mul_one, (hreg j u).1]
          simp_rw [hdiag, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [lam, n]
          have hn0 : (Fintype.card (α j) : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
          field_simp [hn0]
        · simp only [hji, ↓reduceIte, zero_add]
          have hne_sig : ∀ (u : α i) (v : α j), (⟨i, u⟩ : Σ k, α k) ≠ ⟨j, v⟩ := fun u v h =>
            hji (congrArg Sigma.fst h).symm
          have hadj_iff : ∀ (u : α i) (v : α j), D.adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := fun u v => by
            change (B.adj i j ∨ ∃ h : i = j, (H j).adj (h ▸ u) v) ↔ B.adj i j
            simp [Ne.symm hji]
          by_cases hB : B.adj i j
          · simp only [hB, ↓reduceIte]
            have hterm : ∀ (u : α i) (v : α j),
                m_lift ⟨i, u⟩ * loadMatrix D 3 ⟨i, u⟩ ⟨j, v⟩ * m_lift ⟨j, v⟩ =
                3 * (mB i / n i) * (mB j / n j) := fun u v => by
              rw [loadMatrix_apply]
              simp only [hne_sig u v, (hadj_iff u v).mpr hB, ↓reduceIte, m_lift]
              ring
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp only [n]
            have h1 : (Fintype.card (α i) : ℝ) ≠ 0 := ne_of_gt (hn_pos i)
            have h2 : (Fintype.card (α j) : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
            field_simp [h1, h2]
          · simp only [hB, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
            rw [loadMatrix_apply]
            simp only [hne_sig u v, mt (hadj_iff u v).mp hB, ↓reduceIte]
            ring
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.mul_sum]
      simp
    simp_rw [hblock, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Combine four-step concentration (`≤ 1/4`) and triangle-free edge sum (`≤ 1/4`)!
  have hconc := (fourStep_stationary_concentration hcardB hSCB hQB hX_pos
    (fun i => (hlam_bnds i).1) (fun i => (hlam_bnds i).2) hbase_load hpB_pos hpB_sum hPpB).1
  have hedge := weighted_triangleFree_edge_sum_le_quarter hQB hNTB
    (fun i => le_of_lt (hmB_pos i)) hmB_sum
  have hC_le1 : stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1 := by
    rw [hC_eq]; linarith
  obtain ⟨hσ, hφ, hβ, hS⟩ :=
    quadratic_le_one_implies_monotone_tilts_and_power_window hcardD hSCD hOrD hx hload hπ_pos hPπ hC_le1
  exact ⟨hC_le1, hσ, hβ, hφ, hS⟩

end Pillar3ConcentrationAndComposition

/-! ## Section 4: Non-Cayley Two-Block Biregular Global Density Law & Complete Closure -/

section Pillar4BiregularTwoBlock

variable {V : Type*}

/-- **Real-Weighted Non-Neighbor Expansion for `QFree(3)` Digraphs:**
For any finite nonempty `QFree(3)` digraph `D` and nonnegative real vertex weight `w ≥ 0`,
there exists a vertex `v` whose non-neighbor mass is at least its out-neighbor mass:
`outMass D w v ≤ nonMass D w v`. -/
theorem exists_nonMass_ge_outMass_of_qFree3 [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, outMass D w v ≤ nonMass D w v := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  obtain ⟨v, hv⟩ := exists_real_weighted_secondOutN_ge_outN hOr hw
  refine ⟨v, le_trans hv ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (secondOutN_subset_nonNbhd hQ v) (fun u _ _ => hw u)

/-- Induced subdigraphs preserve `QFree D q`. -/
lemma qFree_induce {D : Digraph V} {q : ℕ} (hQ : QFree D q) (S : Finset V) :
    QFree (D.induce S) q := by
  have hlift : ∀ k : ℕ, ∀ u v : {x : V // x ∈ S},
      ReachIn (D.induce S) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih w v hwv⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨v.1, hlift m v v hcyc⟩

/-- **Biregular Two-Block Partition:**
A partition `V = V₀ ⊔ V₁` into two nonempty finite blocks such that each of the four ordered
blocks `(Vᵢ, Vⱼ)` has constant row sums (`d₀₀, d₁₁, d₀₁, d₁₀`) and constant column sums
(expressed in exact integer cross-multiplied form for arbitrary block sizes `|V₀|, |V₁|`). -/
structure IsBiregularTwoBlock [Fintype V] [DecidableEq V]
    (D : Digraph V) (V₀ V₁ : Finset V) (d₀₀ d₁₁ d₀₁ d₁₀ : ℕ) : Prop where
  disj : Disjoint V₀ V₁
  cover : V₀ ∪ V₁ = Finset.univ
  nonempty₀ : V₀.Nonempty
  nonempty₁ : V₁.Nonempty
  out₀₀ : ∀ v ∈ V₀, (outNbhd D v ∩ V₀).card = d₀₀
  in₀₀ : ∀ v ∈ V₀, (inNbhd D v ∩ V₀).card = d₀₀
  out₁₁ : ∀ v ∈ V₁, (outNbhd D v ∩ V₁).card = d₁₁
  in₁₁ : ∀ v ∈ V₁, (inNbhd D v ∩ V₁).card = d₁₁
  out₀₁ : ∀ v ∈ V₀, (outNbhd D v ∩ V₁).card = d₀₁
  out₁₀ : ∀ v ∈ V₁, (outNbhd D v ∩ V₀).card = d₁₀
  in₀₁ : ∀ v ∈ V₁, (inNbhd D v ∩ V₀).card * V₁.card = d₀₁ * V₀.card
  in₁₀ : ∀ v ∈ V₀, (inNbhd D v ∩ V₁).card * V₀.card = d₁₀ * V₁.card

/-- Swapping the two blocks preserves `IsBiregularTwoBlock`. -/
lemma IsBiregularTwoBlock.symm [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) :
    IsBiregularTwoBlock D V₁ V₀ d₁₁ d₀₀ d₁₀ d₀₁ where
  disj := hB.disj.symm
  cover := by rw [Finset.union_comm, hB.cover]
  nonempty₀ := hB.nonempty₁
  nonempty₁ := hB.nonempty₀
  out₀₀ := hB.out₁₁
  in₀₀ := hB.in₁₁
  out₁₁ := hB.out₀₀
  in₁₁ := hB.in₀₀
  out₀₁ := hB.out₁₀
  out₁₀ := hB.out₀₁
  in₀₁ := hB.in₁₀
  in₁₀ := hB.in₀₁

lemma IsBiregularTwoBlock.card_ge_two [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) :
    2 ≤ Fintype.card V := by
  have h1 : 1 ≤ V₀.card := Finset.card_pos.2 hB.nonempty₀
  have h2 : 1 ≤ V₁.card := Finset.card_pos.2 hB.nonempty₁
  have hcard : Fintype.card V = V₀.card + V₁.card := by
    rw [← Finset.card_univ, ← hB.cover, Finset.card_union_of_disjoint hB.disj]
  omega

lemma IsBiregularTwoBlock.mem_or_mem [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) (v : V) :
    v ∈ V₀ ∨ v ∈ V₁ := by
  have hv : v ∈ V₀ ∪ V₁ := by rw [hB.cover]; exact Finset.mem_univ v
  exact Finset.mem_union.1 hv

lemma IsBiregularTwoBlock.pos_cross_degrees_of_strong [Fintype V] [DecidableEq V] {D : Digraph V}
    (hSC : D.IsStronglyConnected) {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) :
    0 < d₀₁ ∧ 0 < d₁₀ := by
  have hcross : ∀ (A B : Finset V), Disjoint A B → A ∪ B = Finset.univ →
      A.Nonempty → B.Nonempty → ∃ u ∈ A, ∃ w ∈ B, D.adj u w := by
    intro A B hdisj hcov ⟨a, ha⟩ ⟨b, hb⟩
    have hreach : Relation.ReflTransGen D.adj a b := hSC a b
    have aux : ∀ x y : V, Relation.ReflTransGen D.adj x y → x ∈ A → y ∈ B →
        ∃ u ∈ A, ∃ w ∈ B, D.adj u w := by
      intro x y h
      induction h with
      | refl =>
        intro hxA hxB
        exact (Finset.disjoint_left.1 hdisj hxA hxB).elim
      | @tail y z _ hyz ih =>
        intro hxA hzB
        by_cases hyA : y ∈ A
        · exact ⟨y, hyA, z, hzB, hyz⟩
        · have hyB : y ∈ B := by
            have hyu : y ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ y
            exact (Finset.mem_union.1 hyu).resolve_left hyA
          exact ih hxA hyB
    exact aux a b hreach ha hb
  constructor
  · obtain ⟨u, hu, w, hw, huw⟩ := hcross V₀ V₁ hB.disj hB.cover hB.nonempty₀ hB.nonempty₁
    have hpos : 0 < (outNbhd D u ∩ V₁).card :=
      Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨mem_outNbhd.2 huw, hw⟩⟩
    rwa [hB.out₀₁ u hu] at hpos
  · obtain ⟨u, hu, w, hw, huw⟩ := hcross V₁ V₀ hB.disj.symm (by rw [Finset.union_comm, hB.cover])
      hB.nonempty₁ hB.nonempty₀
    have hpos : 0 < (outNbhd D u ∩ V₀).card :=
      Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨mem_outNbhd.2 huw, hw⟩⟩
    rwa [hB.out₁₀ u hu] at hpos

/-- Normalized internal slack in block 0: `a = 1 - (1 + 3 * d₀₀) / |V₀|`. -/
noncomputable def twoBlockA (V₀ : Finset V) (d₀₀ : ℕ) : ℝ :=
  1 - (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ)

/-- Normalized internal slack in block 1: `b = 1 - (1 + 3 * d₁₁) / |V₁|`. -/
noncomputable def twoBlockB (V₁ : Finset V) (d₁₁ : ℕ) : ℝ :=
  1 - (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ)

/-- Normalized forward cross density `p = d₀₁ / |V₁|`. -/
noncomputable def twoBlockP (V₁ : Finset V) (d₀₁ : ℕ) : ℝ :=
  (d₀₁ : ℝ) / (V₁.card : ℝ)

/-- Normalized backward cross density `q = d₁₀ / |V₀|`. -/
noncomputable def twoBlockQ (V₀ : Finset V) (d₁₀ : ℕ) : ℝ :=
  (d₁₀ : ℝ) / (V₀.card : ℝ)

/-- Normalized cross non-edge density `e = 1 - p - q`. -/
noncomputable def twoBlockE (V₀ V₁ : Finset V) (d₀₁ d₁₀ : ℕ) : ℝ :=
  1 - twoBlockP V₁ d₀₁ - twoBlockQ V₀ d₁₀

/-- Helper: split a sum over `Finset.univ` across a disjoint cover `V₀ ∪ V₁ = univ`. -/
private lemma sum_twoBlock_split [Fintype V] [DecidableEq V] {V₀ V₁ : Finset V}
    (hdisj : Disjoint V₀ V₁) (hcov : V₀ ∪ V₁ = Finset.univ) (f : V → ℝ) :
    ∑ v : V, f v = (∑ v ∈ V₀, f v) + ∑ v ∈ V₁, f v := by
  rw [← Finset.sum_union hdisj, hcov]

/-- Out-mass and in-mass of a block-constant vector `w(v) = U/|V₀|` on `V₀`, `W/|V₁|` on `V₁`. -/
lemma twoBlock_const_masses [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) (U W : ℝ) :
    let w : V → ℝ := fun v => if v ∈ V₀ then U / (V₀.card : ℝ) else W / (V₁.card : ℝ)
    (∀ v ∈ V₀, outMass D w v = (d₀₀ : ℝ) / (V₀.card : ℝ) * U + twoBlockP V₁ d₀₁ * W ∧
               inMass D w v = (d₀₀ : ℝ) / (V₀.card : ℝ) * U + twoBlockQ V₀ d₁₀ * W) ∧
    (∀ v ∈ V₁, outMass D w v = twoBlockQ V₀ d₁₀ * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W ∧
               inMass D w v = twoBlockP V₁ d₀₁ * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W) ∧
    mass w Finset.univ = U + W := by
  dsimp only
  let w : V → ℝ := fun v => if v ∈ V₀ then U / (V₀.card : ℝ) else W / (V₁.card : ℝ)
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
  have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
  have hmass_set : ∀ S : Finset V, mass w S =
      ((S ∩ V₀).card : ℝ) * (U / (V₀.card : ℝ)) + ((S ∩ V₁).card : ℝ) * (W / (V₁.card : ℝ)) := by
    intro S
    have hcovS : (S ∩ V₀) ∪ (S ∩ V₁) = S := by
      rw [← Finset.inter_union_distrib_left, hB.cover, Finset.inter_univ]
    have hdisjS : Disjoint (S ∩ V₀) (S ∩ V₁) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hB.disj
    unfold mass
    have hsplit : ∑ x ∈ S, w x = (∑ x ∈ S ∩ V₀, w x) + ∑ x ∈ S ∩ V₁, w x := by
      rw [← Finset.sum_union hdisjS, hcovS]
    have h0 : ∑ x ∈ S ∩ V₀, w x = ((S ∩ V₀).card : ℝ) * (U / (V₀.card : ℝ)) := by
      calc ∑ x ∈ S ∩ V₀, w x = ∑ _x ∈ S ∩ V₀, (U / (V₀.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by
              dsimp only [w]; simp only [(Finset.mem_inter.1 hx).2, ↓reduceIte]
        _ = ((S ∩ V₀).card : ℝ) * (U / (V₀.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ x ∈ S ∩ V₁, w x = ((S ∩ V₁).card : ℝ) * (W / (V₁.card : ℝ)) := by
      calc ∑ x ∈ S ∩ V₁, w x = ∑ _x ∈ S ∩ V₁, (W / (V₁.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by
              have hnot : x ∉ V₀ := Finset.disjoint_right.1 hB.disj (Finset.mem_inter.1 hx).2
              dsimp only [w]; simp only [hnot, ↓reduceIte]
        _ = ((S ∩ V₁).card : ℝ) * (W / (V₁.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    constructor
    · unfold outMass twoBlockP
      rw [hmass_set (outNbhd D v), hB.out₀₀ v hv, hB.out₀₁ v hv]; ring
    · unfold inMass twoBlockQ
      rw [hmass_set (inNbhd D v), hB.in₀₀ v hv]
      have hc : ((inNbhd D v ∩ V₁).card : ℝ) * (V₀.card : ℝ) = (d₁₀ : ℝ) * (V₁.card : ℝ) := by
        exact_mod_cast hB.in₁₀ v hv
      have hratio : ((inNbhd D v ∩ V₁).card : ℝ) / (V₁.card : ℝ) = (d₁₀ : ℝ) / (V₀.card : ℝ) := by
        rw [div_eq_div_iff hn₁_ne hn₀_ne]; exact hc
      calc ((d₀₀ : ℝ) * (U / (V₀.card : ℝ)) + ((inNbhd D v ∩ V₁).card : ℝ) * (W / (V₁.card : ℝ)))
          = (d₀₀ : ℝ) / (V₀.card : ℝ) * U + (((inNbhd D v ∩ V₁).card : ℝ) / (V₁.card : ℝ)) * W := by ring
        _ = (d₀₀ : ℝ) / (V₀.card : ℝ) * U + (d₁₀ : ℝ) / (V₀.card : ℝ) * W := by rw [hratio]
  · intro v hv
    constructor
    · unfold outMass twoBlockQ
      rw [hmass_set (outNbhd D v), hB.out₁₀ v hv, hB.out₁₁ v hv]; ring
    · unfold inMass twoBlockP
      rw [hmass_set (inNbhd D v), hB.in₁₁ v hv]
      have hc : ((inNbhd D v ∩ V₀).card : ℝ) * (V₁.card : ℝ) = (d₀₁ : ℝ) * (V₀.card : ℝ) := by
        exact_mod_cast hB.in₀₁ v hv
      have hratio : ((inNbhd D v ∩ V₀).card : ℝ) / (V₀.card : ℝ) = (d₀₁ : ℝ) / (V₁.card : ℝ) := by
        rw [div_eq_div_iff hn₀_ne hn₁_ne]; exact hc
      calc (((inNbhd D v ∩ V₀).card : ℝ) * (U / (V₀.card : ℝ)) + (d₁₁ : ℝ) * (W / (V₁.card : ℝ)))
          = (((inNbhd D v ∩ V₀).card : ℝ) / (V₀.card : ℝ)) * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W := by ring
        _ = (d₀₁ : ℝ) / (V₁.card : ℝ) * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W := by rw [hratio]
  · rw [hmass_set Finset.univ, Finset.univ_inter, Finset.univ_inter]
    field_simp [hn₀_ne, hn₁_ne]

/-- **Non-Cayley Two-Block Weighted Second-Neighborhood Product Constraint:**
On EVERY finite `QFree(3)` digraph admitting a biregular two-block partition (with NO group or
symmetry assumption), the normalized internal slacks `a, b` and cross densities `p, q, e` satisfy:
`0 ≤ a`, `0 ≤ b`, `0 ≤ e`, and `max 0 (2*p + q - 1) * max 0 (p + 2*q - 1) ≤ a * b`. -/
theorem biregular_twoBlock_secondNbhd_product_bound [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : QFree D 3) {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) :
    let a := twoBlockA V₀ d₀₀
    let b := twoBlockB V₁ d₁₁
    let p := twoBlockP V₁ d₀₁
    let q := twoBlockQ V₀ d₁₀
    let e := twoBlockE V₀ V₁ d₀₁ d₁₀
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ e ∧
      max 0 (2 * p + q - 1) * max 0 (p + 2 * q - 1) ≤ a * b := by
  dsimp only
  set a : ℝ := twoBlockA V₀ d₀₀
  set b : ℝ := twoBlockB V₁ d₁₁
  set p : ℝ := twoBlockP V₁ d₀₁
  set q : ℝ := twoBlockQ V₀ d₁₀
  set e : ℝ := twoBlockE V₀ V₁ d₀₁ d₁₀
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  -- Internal nonnegativity `0 ≤ a` and `0 ≤ b` via `regular_qFree3_card_ge` on induced blocks
  have hblock_nn : ∀ (S : Finset V) (d : ℕ), S.Nonempty →
      (∀ v ∈ S, (outNbhd D v ∩ S).card = d) → (∀ v ∈ S, (inNbhd D v ∩ S).card = d) →
      0 ≤ 1 - (1 + 3 * (d : ℝ)) / (S.card : ℝ) := by
    intro S d hSne hout hin
    obtain ⟨v₀, hv₀⟩ := hSne
    have : Nonempty {x : V // x ∈ S} := ⟨⟨v₀, hv₀⟩⟩
    have hregS : ∀ v : {x : V // x ∈ S},
        (outNbhd (D.induce S) v).card = d ∧ (inNbhd (D.induce S) v).card = d := by
      intro v
      constructor
      · have hbij : (outNbhd (D.induce S) v).card = (outNbhd D v.1 ∩ S).card := by
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            have hadj : (D.induce S).adj v w := mem_outNbhd.1 hw
            exact Finset.mem_inter.2 ⟨mem_outNbhd.2 hadj, w.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_inter.1 hy with ⟨hyo, hyS⟩
            have hadj : D.adj v.1 y := mem_outNbhd.1 hyo
            exact ⟨⟨y, hyS⟩, mem_outNbhd.2 hadj, rfl⟩
        rw [hbij, hout v.1 v.2]
      · have hbij : (inNbhd (D.induce S) v).card = (inNbhd D v.1 ∩ S).card := by
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            have hadj : (D.induce S).adj w v := mem_inNbhd.1 hw
            exact Finset.mem_inter.2 ⟨mem_inNbhd.2 hadj, w.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_inter.1 hy with ⟨hyi, hyS⟩
            have hadj : D.adj y v.1 := mem_inNbhd.1 hyi
            exact ⟨⟨y, hyS⟩, mem_inNbhd.2 hadj, rfl⟩
        rw [hbij, hin v.1 v.2]
    have hge := regular_qFree3_card_ge (qFree_induce hQ S) hregS
    rw [Fintype.card_coe] at hge
    have hgeR : (1 + 3 * (d : ℝ)) ≤ (S.card : ℝ) := by exact_mod_cast hge
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩)
    rw [sub_nonneg, div_le_one hSpos]
    exact hgeR
  have ha_nn : 0 ≤ a := hblock_nn V₀ d₀₀ hB.nonempty₀ hB.out₀₀ hB.in₀₀
  have hb_nn : 0 ≤ b := hblock_nn V₁ d₁₁ hB.nonempty₁ hB.out₁₁ hB.in₁₁
  -- Cross non-edge nonnegativity `0 ≤ e` (`p + q ≤ 1`) from orientation
  have he_nn : 0 ≤ e := by
    obtain ⟨v₀, hv₀⟩ := hB.nonempty₀
    have hdisj_oi : Disjoint (outNbhd D v₀ ∩ V₁) (inNbhd D v₀ ∩ V₁) := by
      rw [Finset.disjoint_left]
      intro w hwo hwi
      exact hOr v₀ w (mem_outNbhd.1 (Finset.mem_inter.1 hwo).1)
        (mem_inNbhd.1 (Finset.mem_inter.1 hwi).1)
    have hsub : (outNbhd D v₀ ∩ V₁) ∪ (inNbhd D v₀ ∩ V₁) ⊆ V₁ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard_le : d₀₁ + (inNbhd D v₀ ∩ V₁).card ≤ V₁.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_oi, hB.out₀₁ v₀ hv₀] at this
      exact this
    have hmul : (d₀₁ + (inNbhd D v₀ ∩ V₁).card) * V₀.card ≤ V₁.card * V₀.card :=
      Nat.mul_le_mul_right V₀.card hcard_le
    rw [Nat.add_mul, hB.in₁₀ v₀ hv₀] at hmul
    have hmulR : (d₀₁ : ℝ) * (V₀.card : ℝ) + (d₁₀ : ℝ) * (V₁.card : ℝ) ≤
        (V₁.card : ℝ) * (V₀.card : ℝ) := by exact_mod_cast hmul
    have hpq : p + q ≤ 1 := by
      dsimp only [p, q, twoBlockP, twoBlockQ]
      have hpos : 0 < (V₁.card : ℝ) * (V₀.card : ℝ) := mul_pos hn₁_pos hn₀_pos
      have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
      have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
      rw [div_add_div _ _ hn₁_ne hn₀_ne, div_le_one hpos]
      linarith
    dsimp only [e, twoBlockE]
    linarith
  -- Product inequality `max 0 u * max 0 v ≤ a * b` via `exists_nonMass_ge_outMass_of_qFree3`
  refine ⟨ha_nn, hb_nn, he_nn, ?_⟩
  set u : ℝ := 2 * p + q - 1
  set v : ℝ := p + 2 * q - 1
  by_contra hlt
  push Not at hlt
  have huv_pos : 0 < u ∧ 0 < v := by
    constructor
    · by_contra hu
      have h0 : max 0 u = 0 := max_eq_left (le_of_not_gt hu)
      rw [h0, zero_mul] at hlt
      nlinarith
    · by_contra hv
      have h0 : max 0 v = 0 := max_eq_left (le_of_not_gt hv)
      rw [h0, mul_zero] at hlt
      nlinarith
  have hab_lt : a * b < u * v := by
    rw [max_eq_right (le_of_lt huv_pos.1), max_eq_right (le_of_lt huv_pos.2)] at hlt
    exact hlt
  -- Choose nonnegative block masses `(U, W)` making BOTH row values strictly negative!
  obtain ⟨U, W, hU_nn, hW_nn, hrow0_neg, hrow1_neg⟩ :
      ∃ U W : ℝ, 0 ≤ U ∧ 0 ≤ W ∧ a * U - u * W < 0 ∧ b * W - v * U < 0 := by
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · refine ⟨b + 1, v, by linarith, le_of_lt huv_pos.2, ?_, ?_⟩
      · rw [← ha0, zero_mul, zero_sub]
        exact neg_lt_zero.2 (mul_pos huv_pos.1 huv_pos.2)
      · nlinarith [huv_pos.2]
    · refine ⟨(b + u * v / a) / 2, v, ?_, le_of_lt huv_pos.2, ?_, ?_⟩
      · have : 0 < u * v / a := div_pos (mul_pos huv_pos.1 huv_pos.2) ha_pos
        linarith
      · have ha0 : a ≠ 0 := ne_of_gt ha_pos
        have hid : a * ((b + u * v / a) / 2) - u * v = (a * b - u * v) / 2 := by
          field_simp [ha0]; ring
        rw [hid]; linarith
      · have ha0 : a ≠ 0 := ne_of_gt ha_pos
        have hid : b * v - v * ((b + u * v / a) / 2) = v * (a * b - u * v) / (2 * a) := by
          field_simp [ha0]; ring
        rw [hid]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg huv_pos.2 (by linarith)) (by linarith)
  let w : V → ℝ := fun x => if x ∈ V₀ then U / (V₀.card : ℝ) else W / (V₁.card : ℝ)
  have hw_nn : ∀ x : V, 0 ≤ w x := fun x => by
    dsimp only [w]; split_ifs
    · exact div_nonneg hU_nn (le_of_lt hn₀_pos)
    · exact div_nonneg hW_nn (le_of_lt hn₁_pos)
  obtain ⟨v₀, _⟩ := hB.nonempty₀
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨x, hx⟩ := exists_nonMass_ge_outMass_of_qFree3 hQ hw_nn
  obtain ⟨hm0, hm1, hmtot⟩ := twoBlock_const_masses hB U W
  have hpart := oriented_vertex_partition_sum hOr w x
  rcases hB.mem_or_mem x with hx0 | hx1
  · have hwx : w x = U / (V₀.card : ℝ) := by dsimp only [w]; simp only [hx0, ↓reduceIte]
    obtain ⟨ho, hi⟩ := hm0 x hx0
    have hdiff : nonMass D w x - outMass D w x = a * U - u * W := by
      dsimp only [a, u, p, q, twoBlockA]
      rw [hmtot, hwx, ho, hi] at hpart
      have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
      have : nonMass D w x - outMass D w x =
          (U + W) - U / (V₀.card : ℝ) -
          2 * ((d₀₀ : ℝ) / (V₀.card : ℝ) * U + twoBlockP V₁ d₀₁ * W) -
          ((d₀₀ : ℝ) / (V₀.card : ℝ) * U + twoBlockQ V₀ d₁₀ * W) := by linarith
      rw [this]; field_simp [hn₀_ne]; ring
    linarith
  · have hnot0 : x ∉ V₀ := Finset.disjoint_right.1 hB.disj hx1
    have hwx : w x = W / (V₁.card : ℝ) := by dsimp only [w]; simp only [hnot0, ↓reduceIte]
    obtain ⟨ho, hi⟩ := hm1 x hx1
    have hdiff : nonMass D w x - outMass D w x = b * W - v * U := by
      dsimp only [b, v, p, q, twoBlockB]
      rw [hmtot, hwx, ho, hi] at hpart
      have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
      have : nonMass D w x - outMass D w x =
          (U + W) - W / (V₁.card : ℝ) -
          2 * (twoBlockQ V₀ d₁₀ * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W) -
          (twoBlockP V₁ d₀₁ * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W) := by linarith
      rw [this]; field_simp [hn₁_ne]; ring
    linarith

/-- **Exact Two-Block Load, Stationary Law, and Polynomial Identities:**
On any strongly connected `QFree(3)` biregular two-block digraph with positive exact load
`(I + 3 • A) *ᵥ x = 1` and stationary probability `π`, BOTH `x` and the dual probability
`m = dualProb π s` are block-uniform, and all exact identities of the two-block load law hold. -/
theorem biregular_twoBlock_exact_load_and_stationary [Fintype V] [DecidableEq V]
    {D : Digraph V} (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v : V, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let a := twoBlockA V₀ d₀₀
    let b := twoBlockB V₁ d₁₁
    let p := twoBlockP V₁ d₀₁
    let q := twoBlockQ V₀ d₁₀
    let X := ∑ v ∈ V₀, x v
    let Y := ∑ v ∈ V₁, x v
    let τ := Y / X
    let D_val := (X + Y - 1) / X
    let H := q + p * τ
    let K := q ^ 2 + p ^ 2 * τ
    let Z := (p - q) ^ 2 * τ
    let s := outMass D x
    let Λ := dualLambda π s
    let m := dualProb π s
    (0 < X ∧ 0 < Y ∧ 0 < p ∧ 0 < q ∧ 0 < τ ∧ 0 < H ∧ 0 < K ∧ 0 < Λ) ∧
    (∑ v : V, x v = X + Y) ∧
    ((1 - a) * X + 3 * p * Y = 1 ∧ 3 * q * X + (1 - b) * Y = 1) ∧
    (a = D_val + (3 * p - 1) * τ ∧ b * τ = D_val + 3 * q - 1 ∧ (1 + τ) * K = H ^ 2 + Z) ∧
    (incomingGap D x π / Λ = X * Z / H) ∧
    (stationaryScore D x π / Λ = X * (H * D_val - Z) / H) ∧
    (1 - stationaryQuad D 3 m = (K * D_val - Z) / H ^ 2) ∧
    (1 - stationaryQuad D 3 m =
      a * (q / H) ^ 2 + b * (p * τ / H) ^ 2 + (2 - 3 * p - 3 * q) * (q / H) * (p * τ / H)) ∧
    (D_val ^ 2 + (3 * H - 1 - τ) * D_val - 2 * Z =
      τ * (a * b - (2 * p + q - 1) * (p + 2 * q - 1))) := by
  dsimp only
  set a : ℝ := twoBlockA V₀ d₀₀
  set b : ℝ := twoBlockB V₁ d₁₁
  set p : ℝ := twoBlockP V₁ d₀₁
  set q : ℝ := twoBlockQ V₀ d₁₀
  set X : ℝ := ∑ v ∈ V₀, x v
  set Y : ℝ := ∑ v ∈ V₁, x v
  set τ : ℝ := Y / X
  set D_val : ℝ := (X + Y - 1) / X
  set H : ℝ := q + p * τ
  set K : ℝ := q ^ 2 + p ^ 2 * τ
  set Z : ℝ := (p - q) ^ 2 * τ
  set s : V → ℝ := outMass D x
  set Λ : ℝ := dualLambda π s
  set m : V → ℝ := dualProb π s
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hcard : 2 ≤ Fintype.card V := hB.card_ge_two
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ v, 0 < s v := fun v => Finset.sum_pos (fun u _ => hx u) (hO v)
  have hΛ_pos : 0 < Λ := dualLambda_pos hπ_pos hs_pos
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
  have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
  have hX_pos : 0 < X := Finset.sum_pos (fun v _ => hx v) hB.nonempty₀
  have hY_pos : 0 < Y := Finset.sum_pos (fun v _ => hx v) hB.nonempty₁
  obtain ⟨hd₀₁_pos, hd₁₀_pos⟩ := hB.pos_cross_degrees_of_strong hSC
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.2 hd₀₁_pos) hn₁_pos
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.2 hd₁₀_pos) hn₀_pos
  have hτ_pos : 0 < τ := div_pos hY_pos hX_pos
  have hH_pos : 0 < H := by positivity
  have hK_pos : 0 < K := by positivity
  have hsum_x : ∑ v : V, x v = X + Y := sum_twoBlock_split hB.disj hB.cover x
  -- Block load equations `(1 - a) * X + 3 * p * Y = 1` and `3 * q * X + (1 - b) * Y = 1`
  have hload0 : (1 - a) * X + 3 * p * Y = 1 := by
    have hsum0 : ∑ v ∈ V₀, (x v + 3 * outMass D x v) = (V₀.card : ℝ) := by
      calc ∑ v ∈ V₀, (x v + 3 * outMass D x v)
          = ∑ _v ∈ V₀, (1 : ℝ) := Finset.sum_congr rfl fun v _ => by
              have hv := congrFun hload v; rw [loadMatrix_mulVec] at hv; exact hv
        _ = (V₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hout_sum : ∑ v ∈ V₀, outMass D x v =
        (d₀₀ : ℝ) * X + ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * Y := by
      have hrew : ∀ v : V, outMass D x v = ∑ u : V, if D.adj v u then x u else 0 := fun v => by
        unfold outMass mass
        have hf : outNbhd D v = Finset.univ.filter fun u => D.adj v u := by ext u; simp [mem_outNbhd]
        rw [hf, Finset.sum_filter]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hinner : ∀ u : V, ∑ v ∈ V₀, (if D.adj v u then x u else 0) =
          ((inNbhd D u ∩ V₀).card : ℝ) * x u := fun u => by
        have hf : inNbhd D u ∩ V₀ = V₀.filter fun v => D.adj v u := by
          ext v; simp [mem_inNbhd, and_comm]
        rw [← Finset.sum_filter, ← hf, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hinner]
      rw [sum_twoBlock_split hB.disj hB.cover]
      have h0 : ∑ u ∈ V₀, ((inNbhd D u ∩ V₀).card : ℝ) * x u = (d₀₀ : ℝ) * X := by
        calc ∑ u ∈ V₀, ((inNbhd D u ∩ V₀).card : ℝ) * x u
            = ∑ u ∈ V₀, (d₀₀ : ℝ) * x u := Finset.sum_congr rfl fun u hu => by rw [hB.in₀₀ u hu]
          _ = (d₀₀ : ℝ) * X := (Finset.mul_sum _ _ _).symm
      have h1 : ∑ u ∈ V₁, ((inNbhd D u ∩ V₀).card : ℝ) * x u =
          ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * Y := by
        have hcol : ∀ u ∈ V₁, ((inNbhd D u ∩ V₀).card : ℝ) =
            (d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ) := fun u hu => by
          have hc : ((inNbhd D u ∩ V₀).card : ℝ) * (V₁.card : ℝ) = (d₀₁ : ℝ) * (V₀.card : ℝ) := by
            exact_mod_cast hB.in₀₁ u hu
          exact eq_div_of_mul_eq hn₁_ne hc
        calc ∑ u ∈ V₁, ((inNbhd D u ∩ V₀).card : ℝ) * x u
            = ∑ u ∈ V₁, ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * x u :=
              Finset.sum_congr rfl fun u hu => by rw [hcol u hu]
          _ = ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * Y := (Finset.mul_sum _ _ _).symm
      rw [h0, h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hout_sum] at hsum0
    dsimp only [a, p, twoBlockA, twoBlockP]
    have hXeq : ∑ v ∈ V₀, x v = X := rfl
    rw [hXeq] at hsum0
    field_simp [hn₀_ne, hn₁_ne] at hsum0 ⊢
    linarith
  have hload1 : 3 * q * X + (1 - b) * Y = 1 := by
    have hsum1 : ∑ v ∈ V₁, (x v + 3 * outMass D x v) = (V₁.card : ℝ) := by
      calc ∑ v ∈ V₁, (x v + 3 * outMass D x v)
          = ∑ _v ∈ V₁, (1 : ℝ) := Finset.sum_congr rfl fun v _ => by
              have hv := congrFun hload v; rw [loadMatrix_mulVec] at hv; exact hv
        _ = (V₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hout_sum : ∑ v ∈ V₁, outMass D x v =
        ((d₁₀ : ℝ) * (V₁.card : ℝ) / (V₀.card : ℝ)) * X + (d₁₁ : ℝ) * Y := by
      have hrew : ∀ v : V, outMass D x v = ∑ u : V, if D.adj v u then x u else 0 := fun v => by
        unfold outMass mass
        have hf : outNbhd D v = Finset.univ.filter fun u => D.adj v u := by ext u; simp [mem_outNbhd]
        rw [hf, Finset.sum_filter]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hinner : ∀ u : V, ∑ v ∈ V₁, (if D.adj v u then x u else 0) =
          ((inNbhd D u ∩ V₁).card : ℝ) * x u := fun u => by
        have hf : inNbhd D u ∩ V₁ = V₁.filter fun v => D.adj v u := by
          ext v; simp [mem_inNbhd, and_comm]
        rw [← Finset.sum_filter, ← hf, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hinner]
      rw [sum_twoBlock_split hB.disj hB.cover]
      have h0 : ∑ u ∈ V₀, ((inNbhd D u ∩ V₁).card : ℝ) * x u =
          ((d₁₀ : ℝ) * (V₁.card : ℝ) / (V₀.card : ℝ)) * X := by
        have hcol : ∀ u ∈ V₀, ((inNbhd D u ∩ V₁).card : ℝ) =
            (d₁₀ : ℝ) * (V₁.card : ℝ) / (V₀.card : ℝ) := fun u hu => by
          have hc : ((inNbhd D u ∩ V₁).card : ℝ) * (V₀.card : ℝ) = (d₁₀ : ℝ) * (V₁.card : ℝ) := by
            exact_mod_cast hB.in₁₀ u hu
          exact eq_div_of_mul_eq hn₀_ne hc
        calc ∑ u ∈ V₀, ((inNbhd D u ∩ V₁).card : ℝ) * x u
            = ∑ u ∈ V₀, ((d₁₀ : ℝ) * (V₁.card : ℝ) / (V₀.card : ℝ)) * x u :=
              Finset.sum_congr rfl fun u hu => by rw [hcol u hu]
          _ = ((d₁₀ : ℝ) * (V₁.card : ℝ) / (V₀.card : ℝ)) * X := (Finset.mul_sum _ _ _).symm
      have h1 : ∑ u ∈ V₁, ((inNbhd D u ∩ V₁).card : ℝ) * x u = (d₁₁ : ℝ) * Y := by
        calc ∑ u ∈ V₁, ((inNbhd D u ∩ V₁).card : ℝ) * x u
            = ∑ u ∈ V₁, (d₁₁ : ℝ) * x u := Finset.sum_congr rfl fun u hu => by rw [hB.in₁₁ u hu]
          _ = (d₁₁ : ℝ) * Y := (Finset.mul_sum _ _ _).symm
      rw [h0, h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hout_sum] at hsum1
    dsimp only [b, q, twoBlockB, twoBlockQ]
    have hYeq : ∑ v ∈ V₁, x v = Y := rfl
    rw [hYeq] at hsum1
    field_simp [hn₀_ne, hn₁_ne] at hsum1 ⊢
    linarith
  -- Block-uniformity of `x`: `x = x_avg` via `loadMatrix_nat_mulVec_injective`
  let x_avg : V → ℝ := fun v => if v ∈ V₀ then X / (V₀.card : ℝ) else Y / (V₁.card : ℝ)
  have hx_eq : x = x_avg := by
    apply loadMatrix_nat_mulVec_injective D (q := 3) (by omega)
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hload]
    ext v
    rw [loadMatrix_mulVec]
    obtain ⟨hm0, hm1, _⟩ := twoBlock_const_masses hB X Y
    rcases hB.mem_or_mem v with hv0 | hv1
    · have hvx : x_avg v = X / (V₀.card : ℝ) := by dsimp only [x_avg]; simp only [hv0, ↓reduceIte]
      rw [hvx, (hm0 v hv0).1]
      dsimp only [a, p, twoBlockA] at hload0
      field_simp [hn₀_ne] at hload0 ⊢
      linarith
    · have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj hv1
      have hvx : x_avg v = Y / (V₁.card : ℝ) := by dsimp only [x_avg]; simp only [hnot0, ↓reduceIte]
      rw [hvx, (hm1 v hv1).1]
      dsimp only [b, q, twoBlockB] at hload1
      field_simp [hn₁_ne] at hload1 ⊢
      linarith
  -- Block-uniformity of dual probability `m = m_avg` (`m₀ = q/H`, `m₁ = p*τ/H`)
  let m₀ : ℝ := q / H
  let m₁ : ℝ := p * τ / H
  let m_avg : V → ℝ := fun v => if v ∈ V₀ then m₀ / (V₀.card : ℝ) else m₁ / (V₁.card : ℝ)
  have hm₀_pos : 0 < m₀ := div_pos hq_pos hH_pos
  have hm₁_pos : 0 < m₁ := div_pos (mul_pos hp_pos hτ_pos) hH_pos
  have hm_avg_pos : ∀ v, 0 < m_avg v := fun v => by
    dsimp only [m_avg]; split_ifs
    · exact div_pos hm₀_pos hn₀_pos
    · exact div_pos hm₁_pos hn₁_pos
  have hm_avg_sum : ∑ v : V, m_avg v = 1 := by
    have htot := (twoBlock_const_masses hB m₀ m₁).2.2
    change ∑ v : V, m_avg v = m₀ + m₁ at htot
    rw [htot]
    dsimp only [m₀, m₁, H]
    have hH0 : q + p * τ ≠ 0 := ne_of_gt hH_pos
    field_simp [hH0]
  have hm_avg_bal : ∀ v : V, m_avg v * s v = x v * inMass D m_avg v := by
    intro v
    obtain ⟨hxm0, hxm1, _⟩ := twoBlock_const_masses hB X Y
    obtain ⟨hmm0, hmm1, _⟩ := twoBlock_const_masses hB m₀ m₁
    have hX0 : X ≠ 0 := ne_of_gt hX_pos
    have hH0 : H ≠ 0 := ne_of_gt hH_pos
    rcases hB.mem_or_mem v with hv0 | hv1
    · have hs_v : s v = (d₀₀ : ℝ) / (V₀.card : ℝ) * X + p * Y := by
        dsimp only [s]; rw [hx_eq]; exact (hxm0 v hv0).1
      have hin_v : inMass D m_avg v = (d₀₀ : ℝ) / (V₀.card : ℝ) * m₀ + q * m₁ := (hmm0 v hv0).2
      have hxv : x v = X / (V₀.card : ℝ) := by rw [hx_eq]; dsimp only [x_avg]; simp only [hv0, ↓reduceIte]
      have hmv : m_avg v = m₀ / (V₀.card : ℝ) := by dsimp only [m_avg]; simp only [hv0, ↓reduceIte]
      rw [hs_v, hin_v, hxv, hmv]
      dsimp only [m₀, m₁, τ]
      field_simp [hn₀_ne, hX0, hH0]
    · have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj hv1
      have hs_v : s v = q * X + (d₁₁ : ℝ) / (V₁.card : ℝ) * Y := by
        dsimp only [s]; rw [hx_eq]; exact (hxm1 v hv1).1
      have hin_v : inMass D m_avg v = p * m₀ + (d₁₁ : ℝ) / (V₁.card : ℝ) * m₁ := (hmm1 v hv1).2
      have hxv : x v = Y / (V₁.card : ℝ) := by rw [hx_eq]; dsimp only [x_avg]; simp only [hnot0, ↓reduceIte]
      have hmv : m_avg v = m₁ / (V₁.card : ℝ) := by dsimp only [m_avg]; simp only [hnot0, ↓reduceIte]
      rw [hs_v, hin_v, hxv, hmv]
      dsimp only [m₀, m₁, τ]
      field_simp [hn₁_ne, hX0, hH0]
  set Z_norm : ℝ := ∑ v : V, m_avg v * s v
  have hZ_pos : 0 < Z_norm :=
    Finset.sum_pos (fun v _ => mul_pos (hm_avg_pos v) (hs_pos v)) Finset.univ_nonempty
  let π_avg : V → ℝ := fun v => m_avg v * s v / Z_norm
  have hπ_avg_nn : ∀ v, 0 ≤ π_avg v := fun v =>
    div_nonneg (mul_nonneg (le_of_lt (hm_avg_pos v)) (le_of_lt (hs_pos v))) (le_of_lt hZ_pos)
  have hπ_avg_sum : ∑ v : V, π_avg v = 1 := by
    dsimp only [π_avg]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos)
  have hPπ_avg : (weightBiasedMarkov D x)ᵀ *ᵥ π_avg = π_avg := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov, Matrix.of_apply]
    have hterm : ∀ w : V, (if D.adj w v then x v / outMass D x w else 0) * π_avg w =
        if D.adj w v then (x v / Z_norm) * m_avg w else 0 := fun w => by
      dsimp only [π_avg]
      split_ifs
      · have hs0 : s w ≠ 0 := ne_of_gt (hs_pos w)
        have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
        change (x v / s w) * (m_avg w * s w / Z_norm) = (x v / Z_norm) * m_avg w
        field_simp [hs0, hZ0]
      · simp
    simp_rw [hterm]
    have hfilt : inNbhd D v = Finset.univ.filter fun w => D.adj w v := by ext w; simp [mem_inNbhd]
    rw [← Finset.sum_filter, ← hfilt, ← Finset.mul_sum]
    change (x v / Z_norm) * inMass D m_avg v = m_avg v * s v / Z_norm
    rw [div_mul_eq_mul_div, ← hm_avg_bal v]
  have hπ_eq : π_avg = π :=
    weightBiased_stationary_unique hcard hSC hx hπ_pos hπ_sum hPπ hπ_avg_nn hπ_avg_sum hPπ_avg
  have hm_eq : m = m_avg := by
    have hν : ∀ v, dualMeasure π s v = m_avg v / Z_norm := fun v => by
      rw [← hπ_eq]
      dsimp only [dualMeasure, π_avg]
      have hs0 : s v ≠ 0 := ne_of_gt (hs_pos v)
      have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
      field_simp [hs0, hZ0]
    have hΛ_eq : Λ = 1 / Z_norm := by
      dsimp only [Λ, dualLambda]
      simp_rw [hν, ← Finset.sum_div, hm_avg_sum]
    ext v
    dsimp only [m, dualProb]
    rw [hν v]
    change m_avg v / Z_norm / Λ = m_avg v
    rw [hΛ_eq]
    have hZ0 : Z_norm ≠ 0 := ne_of_gt hZ_pos
    field_simp [hZ0]
  -- Algebraic identities Eq. (4) & Eq. (6)
  have hX0 : X ≠ 0 := ne_of_gt hX_pos
  have hH0 : H ≠ 0 := ne_of_gt hH_pos
  have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ_pos
  have heq4_a : a = D_val + (3 * p - 1) * τ := by
    dsimp only [D_val, τ]
    field_simp [hX0]
    linarith
  have heq4_b : b * τ = D_val + 3 * q - 1 := by
    dsimp only [D_val, τ]
    field_simp [hX0]
    linarith
  have heq4_K : (1 + τ) * K = H ^ 2 + Z := by
    dsimp only [H, K, Z]; ring
  have heq6 : D_val ^ 2 + (3 * H - 1 - τ) * D_val - 2 * Z =
      τ * (a * b - (2 * p + q - 1) * (p + 2 * q - 1)) := by
    have h1 : a * (b * τ) = (D_val + (3 * p - 1) * τ) * (D_val + 3 * q - 1) := by
      rw [heq4_a, heq4_b]
    dsimp only [H, Z]
    nlinarith [h1]
  -- Incoming gap `J_t / Λ = X * Z / H`
  have hJt_eq : incomingGap D x π / Λ = X * Z / H := by
    have hmt : incomingGap D x π / Λ = ∑ v : V, m v * (inMass D x v - s v) := by
      dsimp only [incomingGap, m, dualProb, dualMeasure, s]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hmt, hm_eq, sum_twoBlock_split hB.disj hB.cover]
    obtain ⟨hxm0, hxm1, _⟩ := twoBlock_const_masses hB X Y
    have hsum0 : ∑ v ∈ V₀, m_avg v * (inMass D x v - s v) = m₀ * (q - p) * Y := by
      have hpt : ∀ v ∈ V₀, m_avg v * (inMass D x v - s v) = (m₀ * (q - p) * Y) / (V₀.card : ℝ) := fun v hv => by
        have hmv : m_avg v = m₀ / (V₀.card : ℝ) := by dsimp only [m_avg]; simp only [hv, ↓reduceIte]
        have hs_v : s v = (d₀₀ : ℝ) / (V₀.card : ℝ) * X + p * Y := by dsimp only [s]; rw [hx_eq]; exact (hxm0 v hv).1
        have ht_v : inMass D x v = (d₀₀ : ℝ) / (V₀.card : ℝ) * X + q * Y := by rw [hx_eq]; exact (hxm0 v hv).2
        rw [hmv, hs_v, ht_v]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn₀_ne
    have hsum1 : ∑ v ∈ V₁, m_avg v * (inMass D x v - s v) = m₁ * (p - q) * X := by
      have hpt : ∀ v ∈ V₁, m_avg v * (inMass D x v - s v) = (m₁ * (p - q) * X) / (V₁.card : ℝ) := fun v hv => by
        have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj hv
        have hmv : m_avg v = m₁ / (V₁.card : ℝ) := by dsimp only [m_avg]; simp only [hnot0, ↓reduceIte]
        have hs_v : s v = q * X + (d₁₁ : ℝ) / (V₁.card : ℝ) * Y := by dsimp only [s]; rw [hx_eq]; exact (hxm1 v hv).1
        have ht_v : inMass D x v = p * X + (d₁₁ : ℝ) / (V₁.card : ℝ) * Y := by rw [hx_eq]; exact (hxm1 v hv).2
        rw [hmv, hs_v, ht_v]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn₁_ne
    rw [hsum0, hsum1]
    dsimp only [m₀, m₁, Z, τ]
    field_simp [hX0, hH0]; ring
  -- Stationary score `S / Λ = X * (H * D_val - Z) / H`
  have hS_eq : stationaryScore D x π / Λ = X * (H * D_val - Z) / H := by
    have hoid := (oriented_q3_exact_load_identities hcard hSC hOr hx hload hπ_pos hPπ).2.2.1
    have hSΛ : stationaryScore D x π / Λ = (∑ v : V, x v) - 1 - incomingGap D x π / Λ := by
      have h1 : incomingGap D x π / Λ = ∑ v : V, m v * (inMass D x v - s v) := by
        dsimp only [incomingGap, m, dualProb, dualMeasure, s]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hoid, mul_div_cancel_left₀ _ hΛ0, h1]
    rw [hSΛ, hsum_x, hJt_eq]
    dsimp only [D_val]
    field_simp [hX0, hH0]
  -- Quadratic form `1 - C = (K * D_val - Z) / H ^ 2` and Eq. (5)
  have hC_eq : stationaryQuad D 3 m = K / (X * H ^ 2) := by
    rw [stationaryQuad_eq_sum_mul_sq (q := 3) hx hO hload hπ_pos hPπ]
    change ∑ v : V, x v * normPotential π x s v ^ 2 = K / (X * H ^ 2)
    have hrew : ∀ v : V, x v * normPotential π x s v ^ 2 = (m v) ^ 2 / x v := fun v => by
      have hxv0 : x v ≠ 0 := ne_of_gt (hx v)
      have hnorm : normPotential π x s v = m v / x v := rfl
      rw [hnorm]; field_simp [hxv0]
    simp_rw [hrew]
    rw [hm_eq, hx_eq, sum_twoBlock_split hB.disj hB.cover]
    have h0 : ∑ v ∈ V₀, (m_avg v) ^ 2 / x_avg v = m₀ ^ 2 / X := by
      have hpt : ∀ v ∈ V₀, (m_avg v) ^ 2 / x_avg v = (m₀ ^ 2 / X) / (V₀.card : ℝ) := fun v hv => by
        dsimp only [m_avg, x_avg]; simp only [hv, ↓reduceIte]
        field_simp [hn₀_ne, hX0]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn₀_ne
    have h1 : ∑ v ∈ V₁, (m_avg v) ^ 2 / x_avg v = m₁ ^ 2 / Y := by
      have hY0 : Y ≠ 0 := ne_of_gt hY_pos
      have hpt : ∀ v ∈ V₁, (m_avg v) ^ 2 / x_avg v = (m₁ ^ 2 / Y) / (V₁.card : ℝ) := fun v hv => by
        have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj hv
        dsimp only [m_avg, x_avg]; simp only [hnot0, ↓reduceIte]
        field_simp [hn₁_ne, hY0]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn₁_ne
    rw [h0, h1]
    dsimp only [m₀, m₁, K, τ]
    have hY0 : Y ≠ 0 := ne_of_gt hY_pos
    field_simp [hX0, hY0, hH0]
  have h1subC : 1 - stationaryQuad D 3 m = (K * D_val - Z) / H ^ 2 := by
    rw [hC_eq]
    have h1X : 1 / X = 1 + τ - D_val := by dsimp only [D_val, τ]; field_simp [hX0]; ring
    calc 1 - K / (X * H ^ 2) = 1 - K * (1 / X) / H ^ 2 := by rw [mul_one_div, div_div]
      _ = 1 - K * (1 + τ - D_val) / H ^ 2 := by rw [h1X]
      _ = (H ^ 2 - (1 + τ) * K + K * D_val) / H ^ 2 := by field_simp [hH0]; ring
      _ = (K * D_val - Z) / H ^ 2 := by rw [heq4_K]; ring
  have h1subC_eq5 : 1 - stationaryQuad D 3 m =
      a * (q / H) ^ 2 + b * (p * τ / H) ^ 2 + (2 - 3 * p - 3 * q) * (q / H) * (p * τ / H) := by
    rw [h1subC]
    have hnum : K * D_val - Z =
        a * q ^ 2 + b * (p * τ) ^ 2 + (2 - 3 * p - 3 * q) * q * (p * τ) := by
      have ha_eq : a * q ^ 2 = (D_val + (3 * p - 1) * τ) * q ^ 2 := by rw [heq4_a]
      have hb_eq : b * (p * τ) ^ 2 = (D_val + 3 * q - 1) * p ^ 2 * τ := by
        calc b * (p * τ) ^ 2 = (b * τ) * p ^ 2 * τ := by ring
          _ = (D_val + 3 * q - 1) * p ^ 2 * τ := by rw [heq4_b]
      rw [ha_eq, hb_eq]
      dsimp only [K, Z]; ring
    rw [hnum]; field_simp [hH0]
  exact ⟨⟨hX_pos, hY_pos, hp_pos, hq_pos, hτ_pos, hH_pos, hK_pos, hΛ_pos⟩,
    hsum_x, ⟨hload0, hload1⟩, ⟨heq4_a, heq4_b, heq4_K⟩, hJt_eq, hS_eq, h1subC, h1subC_eq5, heq6⟩

/-- Elementary convexity lemma for monic quadratics: if `0 ≤ t`, `0 < r`, `C < 0`,
`F(r) ≤ 0`, and `0 ≤ F(t)`, then `r ≤ t`. -/
private lemma monic_quad_ge_of_nonpos {B C t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hF0 : C < 0) (hFr : r ^ 2 + B * r + C ≤ 0) (hFt : 0 ≤ t ^ 2 + B * t + C) :
    r ≤ t := by
  by_contra hlt
  push Not at hlt
  have hid : r * (t ^ 2 + B * t + C) =
      t * (r ^ 2 + B * r + C) + (r - t) * C - r * t * (r - t) := by ring
  have h1 : t * (r ^ 2 + B * r + C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hFr
  have h2 : (r - t) * C < 0 := mul_neg_of_pos_of_neg (by linarith) hF0
  have h3 : 0 ≤ r * t * (r - t) := by positivity
  have h4 : 0 ≤ r * (t ^ 2 + B * t + C) := mul_nonneg (le_of_lt hr) hFt
  linarith

/-- Strict version of `monic_quad_ge_of_nonpos`: if `F(r) < 0` and `C ≤ 0`, then `r < t`. -/
private lemma monic_quad_gt_of_neg {B C t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hF0 : C < 0) (hFr : r ^ 2 + B * r + C < 0) (hFt : 0 ≤ t ^ 2 + B * t + C) :
    r < t := by
  have hle := monic_quad_ge_of_nonpos ht hr hF0 (le_of_lt hFr) hFt
  rcases eq_or_lt_of_le hle with rfl | hgt
  · linarith
  · exact hgt

/-- **Exact Two-Block Negative-Region Elimination:**
On EVERY strongly connected `QFree(3)` biregular two-block digraph (with NO group hypothesis),
every positive exact load solution `(I + 3 • A) *ᵥ x = 1` and stationary probability `π` satisfy:
1. `0 ≤ stationaryScore D x π`;
2. Strict positivity `0 < stationaryScore D x π` whenever `twoBlockP V₁ d₀₁ ≠ twoBlockQ V₀ d₁₀`;
3. `1 ≤ ∑ v, x v`. -/
theorem biregular_twoBlock_stationary_score_nonneg [Fintype V] [DecidableEq V]
    {D : Digraph V} (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v : V, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    0 ≤ stationaryScore D x π ∧
    (twoBlockP V₁ d₀₁ ≠ twoBlockQ V₀ d₁₀ → 0 < stationaryScore D x π) ∧
    1 ≤ ∑ v : V, x v := by
  -- Prove the oriented case `twoBlockQ ≤ twoBlockP`, then finish by `hB.symm`
  have hmain : ∀ (U₀ U₁ : Finset V) (c₀₀ c₁₁ c₀₁ c₁₀ : ℕ),
      IsBiregularTwoBlock D U₀ U₁ c₀₀ c₁₁ c₀₁ c₁₀ →
      twoBlockQ U₀ c₁₀ ≤ twoBlockP U₁ c₀₁ →
      0 ≤ stationaryScore D x π ∧
      (twoBlockP U₁ c₀₁ ≠ twoBlockQ U₀ c₁₀ → 0 < stationaryScore D x π) ∧
      1 ≤ ∑ v : V, x v := by
    intro U₀ U₁ c₀₀ c₁₁ c₀₁ c₁₀ hB' hqp
    set a := twoBlockA U₀ c₀₀
    set b := twoBlockB U₁ c₁₁
    set p := twoBlockP U₁ c₀₁
    set q := twoBlockQ U₀ c₁₀
    set e := twoBlockE U₀ U₁ c₀₁ c₁₀
    obtain ⟨ha_nn, hb_nn, he_nn, hprod⟩ := biregular_twoBlock_secondNbhd_product_bound hQ hB'
    obtain ⟨⟨hX_pos, _, hp_pos, hq_pos, hτ_pos, hH_pos, _, hΛ_pos⟩,
      hsum_x, _, ⟨heq4_a, heq4_b, heq4_K⟩, _, hS_eq, _, _, heq6⟩ :=
      biregular_twoBlock_exact_load_and_stationary hSC hQ hB' hx hload hπ_pos hπ_sum hPπ
    set X := ∑ v ∈ U₀, x v
    set Y := ∑ v ∈ U₁, x v
    set τ := Y / X
    set D_val := (X + Y - 1) / X
    set H := q + p * τ
    set K := q ^ 2 + p ^ 2 * τ
    set Z := (p - q) ^ 2 * τ
    set u := 2 * p + q - 1
    set v := p + 2 * q - 1
    have hD_nn_and_HD : 0 ≤ D_val ∧ 0 ≤ H * D_val - Z ∧ (p ≠ q → 0 < H * D_val - Z) := by
      by_cases hu : u ≤ 0
      · have hD_ge : 1 - 3 * q ≤ D_val := by
          have hbt : 0 ≤ b * τ := mul_nonneg hb_nn (le_of_lt hτ_pos)
          linarith [heq4_b]
        have hD_ge2 : 2 * (p - q) ≤ D_val := by dsimp only [u] at hu; linarith
        have hD_nn : 0 ≤ D_val := by linarith
        have hHD : 2 * q * (1 + τ) * (p - q) ≤ H * D_val - 2 * Z := by
          have h1 : (q + p * τ) * (2 * (p - q)) ≤ H * D_val :=
            mul_le_mul_of_nonneg_left hD_ge2 (le_of_lt hH_pos)
          have hid : 2 * q * (1 + τ) * (p - q) = (q + p * τ) * (2 * (p - q)) - 2 * Z := by
            dsimp only [Z]; ring
          linarith
        have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
        have hq_term_nn : 0 ≤ 2 * q * (1 + τ) * (p - q) := by
          have hpq_nn : 0 ≤ p - q := by linarith
          positivity
        refine ⟨hD_nn, by linarith, fun hne => ?_⟩
        have hpq_gt : 0 < p - q := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hne).symm
        have hpos : 0 < 2 * q * (1 + τ) * (p - q) := by positivity
        linarith
      · push Not at hu
        -- Whenever `u > 0`, `u * v ≤ a * b` holds regardless of the sign of `v`!
        have huv_le : u * v ≤ a * b := by
          by_cases hv : 0 < v
          · rw [max_eq_right (le_of_lt hu), max_eq_right (le_of_lt hv)] at hprod
            exact hprod
          · have hv0 : v ≤ 0 := le_of_not_gt hv
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) hv0) (mul_nonneg ha_nn hb_nn)
        have hFD_nn : 0 ≤ D_val ^ 2 + (3 * H - 1 - τ) * D_val - 2 * Z := by
          rw [heq6]; exact mul_nonneg (le_of_lt hτ_pos) (by linarith)
        -- `0 ≤ D_val` because `D_val < 0` would force `a * b < (3*p - 1)*(3*q - 1) ≤ u * v`!
        have hD_nn : 0 ≤ D_val := by
          by_contra hD_neg
          push Not at hD_neg
          have h3p : 0 < 3 * p - 1 := by
            have hpos : 0 < (3 * p - 1) * τ := by linarith [heq4_a, ha_nn, hD_neg]
            exact pos_of_mul_pos_left hpos (le_of_lt hτ_pos)
          have h3q : 0 < 3 * q - 1 := by
            have hbt : 0 ≤ b * τ := mul_nonneg hb_nn (le_of_lt hτ_pos)
            linarith [heq4_b, hD_neg]
          have ha_lt : a < (3 * p - 1) * τ := by linarith [heq4_a]
          have hb_lt : b * τ < 3 * q - 1 := by linarith [heq4_b]
          have hab_lt : a * b * τ < (3 * p - 1) * (3 * q - 1) * τ := by
            calc a * b * τ = a * (b * τ) := by ring
              _ ≤ a * (3 * q - 1) := mul_le_mul_of_nonneg_left (le_of_lt hb_lt) ha_nn
              _ < ((3 * p - 1) * τ) * (3 * q - 1) := mul_lt_mul_of_pos_right ha_lt h3q
              _ = (3 * p - 1) * (3 * q - 1) * τ := by ring
          have hab_lt' : a * b < (3 * p - 1) * (3 * q - 1) := lt_of_mul_lt_mul_right hab_lt (le_of_lt hτ_pos)
          have hgap : u * v - (3 * p - 1) * (3 * q - 1) = 2 * (p - q) ^ 2 := by
            dsimp only [u, v]; ring
          have hsq : 0 ≤ (p - q) ^ 2 := sq_nonneg _
          linarith
        rcases eq_or_lt_of_le hqp with heq_pq | hlt_pq
        · have hZ0 : Z = 0 := by dsimp only [Z]; rw [heq_pq, sub_self]; ring
          refine ⟨hD_nn, ?_, fun hne => (hne heq_pq.symm).elim⟩
          rw [hZ0, sub_zero]; exact mul_nonneg (le_of_lt hH_pos) hD_nn
        · have hZ_pos : 0 < Z := mul_pos (sq_pos_of_pos (by linarith)) hτ_pos
          have hp_lt1 : p < 1 := by dsimp only [e, twoBlockE] at he_nn; linarith
          have hq_lt1 : q < 1 := by dsimp only [e, twoBlockE] at he_nn; linarith
          have hK_lt_H : K < H := by
            have h1 : q ^ 2 < q := by
              calc q ^ 2 = q * q := sq q
                _ < q * 1 := mul_lt_mul_of_pos_left hq_lt1 hq_pos
                _ = q := mul_one q
            have h2 : p ^ 2 * τ < p * τ := by
              have hp2 : p ^ 2 < p := by
                calc p ^ 2 = p * p := sq p
                  _ < p * 1 := mul_lt_mul_of_pos_left hp_lt1 hp_pos
                  _ = p := mul_one p
              exact mul_lt_mul_of_pos_right hp2 hτ_pos
            dsimp only [K, H]; linarith
          have hF_ZH : (Z / H) ^ 2 + (3 * H - 1 - τ) * (Z / H) - 2 * Z =
              Z * (1 + τ) * (K - H) / H ^ 2 := by
            have hnum : Z ^ 2 + (3 * H - 1 - τ) * Z * H - 2 * Z * H ^ 2 = Z * (1 + τ) * (K - H) := by
              calc Z ^ 2 + (3 * H - 1 - τ) * Z * H - 2 * Z * H ^ 2
                  = Z * (H ^ 2 + Z - (1 + τ) * H) := by ring
                _ = Z * ((1 + τ) * K - (1 + τ) * H) := by rw [← heq4_K]
                _ = Z * (1 + τ) * (K - H) := by ring
            have hH0 : H ≠ 0 := ne_of_gt hH_pos
            calc (Z / H) ^ 2 + (3 * H - 1 - τ) * (Z / H) - 2 * Z
                = (Z ^ 2 + (3 * H - 1 - τ) * Z * H - 2 * Z * H ^ 2) / H ^ 2 := by field_simp [hH0]
              _ = Z * (1 + τ) * (K - H) / H ^ 2 := by rw [hnum]
          have hF_neg : (Z / H) ^ 2 + (3 * H - 1 - τ) * (Z / H) + (-2 * Z) < 0 := by
            have : (Z / H) ^ 2 + (3 * H - 1 - τ) * (Z / H) + (-2 * Z) =
                Z * (1 + τ) * (K - H) / H ^ 2 := by linarith [hF_ZH]
            rw [this]
            exact div_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg (mul_pos hZ_pos (by linarith)) (by linarith))
              (sq_pos_of_pos hH_pos)
          have hD_gt : Z / H < D_val :=
            monic_quad_gt_of_neg hD_nn (div_pos hZ_pos hH_pos) (by linarith) hF_neg (by linarith)
          have hHD_pos : 0 < H * D_val - Z := by
            have := (div_lt_iff₀ hH_pos).1 hD_gt
            linarith
          exact ⟨hD_nn, le_of_lt hHD_pos, fun _ => hHD_pos⟩
    obtain ⟨hD_nn, hHD_nn, hHD_pos⟩ := hD_nn_and_HD
    have hσ_ge1 : 1 ≤ ∑ v : V, x v := by
      rw [hsum_x]
      have : 0 ≤ (X + Y - 1) / X := hD_nn
      have := (div_nonneg_iff.1 this).resolve_right (fun h => by linarith)
      linarith
    have hS_nn : 0 ≤ stationaryScore D x π := by
      have hdiv : 0 ≤ stationaryScore D x π / dualLambda π (outMass D x) := by
        rw [hS_eq]; exact div_nonneg (mul_nonneg (le_of_lt hX_pos) hHD_nn) (le_of_lt hH_pos)
      exact (div_nonneg_iff.1 hdiv).resolve_right (fun h => by linarith) |>.1
    have hS_pos : p ≠ q → 0 < stationaryScore D x π := fun hne => by
      have hdiv : 0 < stationaryScore D x π / dualLambda π (outMass D x) := by
        rw [hS_eq]; exact div_pos (mul_pos hX_pos (hHD_pos hne)) hH_pos
      exact (div_pos_iff.1 hdiv).resolve_right (fun h => by linarith) |>.1
    exact ⟨hS_nn, hS_pos, hσ_ge1⟩
  rcases le_total (twoBlockQ V₀ d₁₀) (twoBlockP V₁ d₀₁) with hle | hle
  · exact hmain V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ hB hle
  · obtain ⟨h1, h2, h3⟩ := hmain V₁ V₀ d₁₁ d₀₀ d₁₀ d₀₁ hB.symm hle
    exact ⟨h1, fun hne => h2 hne.symm, h3⟩

/-- **Two-Block Cut Lower Bound:**
On any finite `QFree(3)` biregular two-block digraph with `0 < d₁₀`,
`max 0 (3 * p + 3 * q / 2 - 2) ≤ b`. -/
theorem biregular_twoBlock_cut_lower_bound [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : QFree D 3) {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) (hd₁₀ : 0 < d₁₀) :
    max 0 (3 * twoBlockP V₁ d₀₁ + 3 * twoBlockQ V₀ d₁₀ / 2 - 2) ≤ twoBlockB V₁ d₁₁ := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hb_nn : 0 ≤ twoBlockB V₁ d₁₁ := (biregular_twoBlock_secondNbhd_product_bound hQ hB).2.1
  refine max_le hb_nn ?_
  obtain ⟨x₀, hx₀⟩ := hB.nonempty₀
  let P₀ : Finset V := outNbhd D x₀ ∩ V₁
  let Q₀ : Finset V := inNbhd D x₀ ∩ V₁
  let E₀ : Finset V := V₁ \ (P₀ ∪ Q₀)
  have hP₀_card : P₀.card = d₀₁ := hB.out₀₁ x₀ hx₀
  have hQ₀_mul : Q₀.card * V₀.card = d₁₀ * V₁.card := hB.in₁₀ x₀ hx₀
  have hQ₀_pos : 0 < Q₀.card := by
    have hprod : 0 < d₁₀ * V₁.card := Nat.mul_pos hd₁₀ (Finset.card_pos.2 hB.nonempty₁)
    by_contra h0
    have hq0 : Q₀.card = 0 := by omega
    rw [hq0, zero_mul] at hQ₀_mul
    omega
  have hdisj_PQ : Disjoint P₀ Q₀ := by
    rw [Finset.disjoint_left]
    intro w hwP hwQ
    exact hOr x₀ w (mem_outNbhd.1 (Finset.mem_inter.1 hwP).1)
      (mem_inNbhd.1 (Finset.mem_inter.1 hwQ).1)
  have hsub_PQ : P₀ ∪ Q₀ ⊆ V₁ :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hcard_V₁ : P₀.card + Q₀.card + E₀.card = V₁.card := by
    have h1 : (P₀ ∪ Q₀) ∪ E₀ = V₁ := Finset.union_sdiff_of_subset hsub_PQ
    have h2 : Disjoint (P₀ ∪ Q₀) E₀ := disjoint_sdiff_self_right
    have := congrArg Finset.card h1
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint hdisj_PQ] at this
    exact this
  -- No arc goes from `P₀` to `Q₀` (would form a 3-cycle with `x₀`)
  have hno_PQ : ∀ u ∈ P₀, ∀ w ∈ Q₀, ¬ D.adj u w := fun u hu w hw huw =>
    hQ 3 (by omega) (le_refl 3)
      ⟨x₀, ⟨u, mem_outNbhd.1 (Finset.mem_inter.1 hu).1,
        ⟨w, huw, ⟨x₀, mem_inNbhd.1 (Finset.mem_inter.1 hw).1, rfl⟩⟩⟩⟩
  -- Each `w ∈ Q₀` has `d₁₁ ≤ (inNbhd D w ∩ Q₀).card + E₀.card`
  have hdeg_in_Q : ∀ w ∈ Q₀, d₁₁ ≤ (inNbhd D w ∩ Q₀).card + E₀.card := fun w hw => by
    have hwV₁ : w ∈ V₁ := (Finset.mem_inter.1 hw).2
    have hsub : inNbhd D w ∩ V₁ ⊆ (inNbhd D w ∩ Q₀) ∪ E₀ := by
      intro u hu
      rcases Finset.mem_inter.1 hu with ⟨huin, huV₁⟩
      by_cases huQ : u ∈ Q₀
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨huin, huQ⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨huV₁, ?_⟩)
        intro hPQ
        rcases Finset.mem_union.1 hPQ with huP | huQ'
        · exact hno_PQ u huP w hw (mem_inNbhd.1 huin)
        · exact huQ huQ'
    calc d₁₁ = (inNbhd D w ∩ V₁).card := (hB.in₁₁ w hwV₁).symm
      _ ≤ ((inNbhd D w ∩ Q₀) ∪ E₀).card := Finset.card_le_card hsub
      _ ≤ (inNbhd D w ∩ Q₀).card + E₀.card := Finset.card_union_le _ _
  -- Handshake on the oriented induced subdigraph on `Q₀`
  have hhand : 2 * ∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card ≤ Q₀.card * (Q₀.card - 1) := by
    have hpt : ∀ w ∈ Q₀, (outNbhd D w ∩ Q₀).card + (inNbhd D w ∩ Q₀).card ≤ Q₀.card - 1 := fun w hw => by
      have hd : Disjoint (outNbhd D w ∩ Q₀) (inNbhd D w ∩ Q₀) := by
        rw [Finset.disjoint_left]
        intro u huo hui
        exact hOr w u (mem_outNbhd.1 (Finset.mem_inter.1 huo).1)
          (mem_inNbhd.1 (Finset.mem_inter.1 hui).1)
      have hsub : (outNbhd D w ∩ Q₀) ∪ (inNbhd D w ∩ Q₀) ⊆ Q₀.erase w := by
        intro u hu
        rcases Finset.mem_union.1 hu with huo | hui
        · rcases Finset.mem_inter.1 huo with ⟨hu1, hu2⟩
          refine Finset.mem_erase.2 ⟨fun heq => ?_, hu2⟩
          have hadj : D.adj w u := mem_outNbhd.1 hu1
          rw [heq] at hadj; exact D.loopless w hadj
        · rcases Finset.mem_inter.1 hui with ⟨hu1, hu2⟩
          refine Finset.mem_erase.2 ⟨fun heq => ?_, hu2⟩
          have hadj : D.adj u w := mem_inNbhd.1 hu1
          rw [heq] at hadj; exact D.loopless w hadj
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hw] at hc
      exact hc
    have heq_oi : ∑ w ∈ Q₀, (outNbhd D w ∩ Q₀).card = ∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card := by
      have ho : ∀ w : V, (outNbhd D w ∩ Q₀).card = ∑ u ∈ Q₀, if D.adj w u then 1 else 0 := fun w => by
        have hf : outNbhd D w ∩ Q₀ = Q₀.filter fun u => D.adj w u := by
          ext u; simp [mem_outNbhd, and_comm]
        rw [hf, Finset.card_filter]
      have hi : ∀ u : V, (inNbhd D u ∩ Q₀).card = ∑ w ∈ Q₀, if D.adj w u then 1 else 0 := fun u => by
        have hf : inNbhd D u ∩ Q₀ = Q₀.filter fun w => D.adj w u := by
          ext w; simp [mem_inNbhd, and_comm]
        rw [hf, Finset.card_filter]
      simp_rw [ho, hi]
      exact Finset.sum_comm
    calc 2 * ∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card
        = (∑ w ∈ Q₀, (outNbhd D w ∩ Q₀).card) + ∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card := by rw [heq_oi]; ring
      _ = ∑ w ∈ Q₀, ((outNbhd D w ∩ Q₀).card + (inNbhd D w ∩ Q₀).card) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _w ∈ Q₀, (Q₀.card - 1) := Finset.sum_le_sum hpt
      _ = Q₀.card * (Q₀.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  -- Combine into `2 * (d₁₁ - E₀.card) ≤ Q₀.card - 1` over `ℝ`
  have hsum_deg : Q₀.card * d₁₁ ≤ (∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card) + Q₀.card * E₀.card := by
    calc Q₀.card * d₁₁ = ∑ _w ∈ Q₀, d₁₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ Q₀, ((inNbhd D w ∩ Q₀).card + E₀.card) := Finset.sum_le_sum hdeg_in_Q
      _ = (∑ w ∈ Q₀, (inNbhd D w ∩ Q₀).card) + Q₀.card * E₀.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have h2_ineq_nat : 2 * (Q₀.card * d₁₁) ≤ Q₀.card * (Q₀.card - 1) + 2 * (Q₀.card * E₀.card) := by
    omega
  have h2_ineq : 2 * ((d₁₁ : ℝ) - (E₀.card : ℝ)) ≤ (Q₀.card : ℝ) - 1 := by
    have hR : 2 * ((Q₀.card : ℝ) * (d₁₁ : ℝ)) ≤
        (Q₀.card : ℝ) * ((Q₀.card : ℝ) - 1) + 2 * ((Q₀.card : ℝ) * (E₀.card : ℝ)) := by
      have hsub1 : ((Q₀.card - 1 : ℕ) : ℝ) = (Q₀.card : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hQ₀_pos), Nat.cast_one]
      have hcast : ((2 * (Q₀.card * d₁₁) : ℕ) : ℝ) ≤
          ((Q₀.card * (Q₀.card - 1) + 2 * (Q₀.card * E₀.card) : ℕ) : ℝ) :=
        Nat.cast_le.2 h2_ineq_nat
      push_cast [hsub1] at hcast
      exact hcast
    have hQposR : (0 : ℝ) < (Q₀.card : ℝ) := Nat.cast_pos.2 hQ₀_pos
    nlinarith
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  have hQ_ratio : (Q₀.card : ℝ) / (V₁.card : ℝ) = twoBlockQ V₀ d₁₀ := by
    dsimp only [twoBlockQ]
    rw [div_eq_div_iff (ne_of_gt hn₁_pos) (ne_of_gt hn₀_pos)]
    exact_mod_cast hQ₀_mul
  have hE_ratio : (E₀.card : ℝ) / (V₁.card : ℝ) = 1 - twoBlockP V₁ d₀₁ - twoBlockQ V₀ d₁₀ := by
    have hcardR : (P₀.card : ℝ) + (Q₀.card : ℝ) + (E₀.card : ℝ) = (V₁.card : ℝ) := by
      exact_mod_cast hcard_V₁
    rw [hP₀_card] at hcardR
    dsimp only [twoBlockP]
    rw [← hQ_ratio]
    have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
    field_simp [hn₁_ne]
    linarith
  have hdiv : 2 * ((d₁₁ : ℝ) / (V₁.card : ℝ) - (E₀.card : ℝ) / (V₁.card : ℝ)) ≤
      (Q₀.card : ℝ) / (V₁.card : ℝ) - 1 / (V₁.card : ℝ) := by
    have h1 : 2 * ((d₁₁ : ℝ) - (E₀.card : ℝ)) / (V₁.card : ℝ) ≤
        ((Q₀.card : ℝ) - 1) / (V₁.card : ℝ) :=
      div_le_div_of_nonneg_right h2_ineq (le_of_lt hn₁_pos)
    linarith [show 2 * ((d₁₁ : ℝ) - (E₀.card : ℝ)) / (V₁.card : ℝ) =
        2 * ((d₁₁ : ℝ) / (V₁.card : ℝ) - (E₀.card : ℝ) / (V₁.card : ℝ)) by ring,
      show ((Q₀.card : ℝ) - 1) / (V₁.card : ℝ) =
        (Q₀.card : ℝ) / (V₁.card : ℝ) - 1 / (V₁.card : ℝ) by ring]
  rw [hQ_ratio, hE_ratio] at hdiv
  dsimp only [twoBlockB]
  have h1n_pos : 0 < 1 / (V₁.card : ℝ) := div_pos zero_lt_one hn₁_pos
  have hrew : (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ) = 1 / (V₁.card : ℝ) + 3 * ((d₁₁ : ℝ) / (V₁.card : ℝ)) := by ring
  linarith

/-! ### Undirected Walk & Diameter-5 Refinement for Biregular Two-Block Digraphs -/

/-- Exact length-`k` undirected walk reachability in a simple graph `G`. -/
private def UReach {W : Type*} (G : SimpleGraph W) : ℕ → W → W → Prop
  | 0, u, w => u = w
  | k + 1, u, w => ∃ z, G.Adj u z ∧ UReach G k z w

private lemma uReach_trans {W : Type*} {G : SimpleGraph W} :
    ∀ {a b : ℕ} {u v w : W}, UReach G a u v → UReach G b v w → UReach G (a + b) u w
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | a + 1, b, _, _, _, ⟨z, huz, hzv⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨z, huz, uReach_trans hzv h2⟩

private lemma exists_uReach_of_reflTransGen {W : Type*} {G : SimpleGraph W} {u w : W}
    (h : Relation.ReflTransGen G.Adj u w) : ∃ k : ℕ, UReach G k u w := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, uReach_trans hk ⟨z, hyz, rfl⟩⟩

private lemma uReach_walk {W : Type*} {G : SimpleGraph W} :
    ∀ {k : ℕ} {u w : W}, UReach G k u w →
      ∃ γ : Fin (k + 1) → W, γ 0 = u ∧ γ ⟨k, Nat.lt_succ_self k⟩ = w ∧
        ∀ t : Fin k, G.Adj (γ t.castSucc) (γ t.succ)
  | 0, u, _, rfl => ⟨fun _ => u, rfl, rfl, fun t => Fin.elim0 t⟩
  | k + 1, u, w, ⟨z, huz, hzw⟩ => by
    obtain ⟨γ', h0, hk, hadj⟩ := uReach_walk hzw
    refine ⟨Fin.cons u γ', rfl, ?_, ?_⟩
    · have : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
          (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := Fin.ext rfl
      rw [this, Fin.cons_succ, hk]
    · intro t
      refine Fin.cases ?_ ?_ t
      · simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0] using huz
      · intro s
        simpa [Fin.castSucc_succ] using hadj s

private lemma walk_uReach_sub {W : Type*} {G : SimpleGraph W} {k : ℕ} {γ : Fin (k + 1) → W}
    (hγ : ∀ t : Fin k, G.Adj (γ t.castSucc) (γ t.succ)) :
    ∀ {a b : Fin (k + 1)}, a.val ≤ b.val → UReach G (b.val - a.val) (γ a) (γ b) := by
  suffices ∀ d : ℕ, ∀ a b : Fin (k + 1), b.val = a.val + d → UReach G d (γ a) (γ b) by
    intro a b hab
    exact this (b.val - a.val) a b (by omega)
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    rw [this]; rfl
  | succ d ih =>
    intro a b hab
    let a' : Fin (k + 1) := ⟨a.val + 1, by omega⟩
    let t : Fin k := ⟨a.val, by omega⟩
    have ha_eq : t.castSucc = a := Fin.ext rfl
    have ha'_eq : t.succ = a' := Fin.ext rfl
    have hadj : G.Adj (γ a) (γ a') := by rw [← ha_eq, ← ha'_eq]; exact hγ t
    exact ⟨γ a', hadj, ih a' b (by dsimp only [a']; omega)⟩

/-- If every vertex in a finite connected simple graph `G` has closed neighborhood cardinality `B`
with `|W| < 3 * B`, then every pair of vertices is joined by a walk of length at most `5`. -/
private lemma undir_diam_five_of_large_balls {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {B : ℕ}
    (hconn : ∀ u w : W, Relation.ReflTransGen G.Adj u w)
    (hball : ∀ x : W, (Finset.univ.filter fun y : W => y = x ∨ G.Adj x y).card = B)
    (h3B : Fintype.card W < 3 * B) (u w : W) :
    ∃ k ≤ 5, UReach G k u w := by
  have hex : ∃ k : ℕ, UReach G k u w := exists_uReach_of_reflTransGen (hconn u w)
  let d : ℕ := Nat.find hex
  have hd_spec : UReach G d u w := Nat.find_spec hex
  have hd_le5 : d ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ d := by omega
    obtain ⟨γ, hγ0, hγd, hγ_adj⟩ := uReach_walk hd_spec
    let ball : W → Finset W := fun x => Finset.univ.filter fun y : W => y = x ∨ G.Adj x y
    have hdisj : ∀ i j : Fin (d + 1), i.val + 3 ≤ j.val → Disjoint (ball (γ i)) (ball (γ j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have h1 : ∃ a ≤ 1, UReach G a (γ i) z := by
        rcases (Finset.mem_filter.1 hzi).2 with rfl | hadj
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, le_rfl, ⟨z, hadj, rfl⟩⟩
      have h2 : ∃ b ≤ 1, UReach G b z (γ j) := by
        rcases (Finset.mem_filter.1 hzj).2 with rfl | hadj
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, le_rfl, ⟨γ j, G.symm.symm _ _ hadj, rfl⟩⟩
      rcases h1 with ⟨a, ha1, hia⟩
      rcases h2 with ⟨b, hb1, hbj⟩
      have hpre : UReach G i.val u (γ i) := by
        have := walk_uReach_sub hγ_adj (a := (0 : Fin (d + 1))) (b := i) (Nat.zero_le _)
        simpa [hγ0] using this
      have hsuf : UReach G (d - j.val) (γ j) w := by
        have hle_jd : j.val ≤ (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val := Nat.le_of_lt_succ j.isLt
        have := walk_uReach_sub hγ_adj (a := j) (b := ⟨d, Nat.lt_succ_self d⟩) hle_jd
        simpa [hγd] using this
      have hshort : UReach G (i.val + a + b + (d - j.val)) u w :=
        uReach_trans (uReach_trans (uReach_trans hpre hia) hbj) hsuf
      have hlt : i.val + a + b + (d - j.val) < d := by omega
      exact Nat.find_min hex hlt hshort
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let i3 : Fin (d + 1) := ⟨3, by omega⟩
    let i6 : Fin (d + 1) := ⟨6, by omega⟩
    have hd03 : Disjoint (ball (γ i0)) (ball (γ i3)) := hdisj i0 i3 (by dsimp only [i0, i3]; omega)
    have hd06 : Disjoint (ball (γ i0)) (ball (γ i6)) := hdisj i0 i6 (by dsimp only [i0, i6]; omega)
    have hd36 : Disjoint (ball (γ i3)) (ball (γ i6)) := hdisj i3 i6 (by dsimp only [i3, i6]; omega)
    have hcard_le : (ball (γ i0) ∪ ball (γ i3) ∪ ball (γ i6)).card ≤ Fintype.card W :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd06, hd36⟩),
      Finset.card_union_of_disjoint hd03, hball, hball, hball] at hcard_le
    omega
  exact ⟨d, hd_le5, hd_spec⟩

/-- **Diameter-5 Averaging Bound:**
On any finite `QFree(3)` biregular two-block digraph with `0 < d₀₁`, `0 < d₁₀`,
`1 / 2 < p`, and `b < p + 2 * q - 1`, the underlying internal graph on `V₁` is connected with
diameter at most `5`, yielding `0 < e` and `q * (1 - q) < (11 / 3) * e`. -/
theorem biregular_twoBlock_diam_five_bound [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : QFree D 3) {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    (hd₀₁ : 0 < d₀₁) (hd₁₀ : 0 < d₁₀)
    (hp_half : 1 / 2 < twoBlockP V₁ d₀₁)
    (hb_lt : twoBlockB V₁ d₁₁ < twoBlockP V₁ d₀₁ + 2 * twoBlockQ V₀ d₁₀ - 1) :
    0 < twoBlockE V₀ V₁ d₀₁ d₁₀ ∧
      twoBlockQ V₀ d₁₀ * (1 - twoBlockQ V₀ d₁₀) < (11 / 3 : ℝ) * twoBlockE V₀ V₁ d₀₁ d₁₀ := by
  set p := twoBlockP V₁ d₀₁
  set q := twoBlockQ V₀ d₁₀
  set e := twoBlockE V₀ V₁ d₀₁ d₁₀
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have he_nn : 0 ≤ e := (biregular_twoBlock_secondNbhd_product_bound hQ hB).2.2.1
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  -- Show `n₁ < 2 * (1 + 3 * d₁₁)` and `n₁ < 3 * (1 + 2 * d₁₁)`
  have h3d_gt_half : (1 / 2 : ℝ) < (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ) := by
    have h1 : 1 - (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ) < p + 2 * q - 1 := hb_lt
    have h2 : p + 2 * e = 2 - p - 2 * q := by dsimp only [e, twoBlockE]; ring
    linarith
  have h2_gt_n1 : V₁.card < 2 * (1 + 3 * d₁₁) := by
    have hR : (V₁.card : ℝ) < 2 * (1 + 3 * (d₁₁ : ℝ)) := by
      have := (lt_div_iff₀ hn₁_pos).1 h3d_gt_half; linarith
    exact_mod_cast hR
  have h3_gt_n1 : V₁.card < 3 * (1 + 2 * d₁₁) := by omega
  -- Underlying undirected graph `G₁` on `W := {x : V // x ∈ V₁}`
  let W := {x : V // x ∈ V₁}
  have hcW_eq : Fintype.card W = V₁.card := Fintype.card_coe V₁
  let D₁ : Digraph W := D.induce V₁
  let G₁ : SimpleGraph W :=
    { Adj := fun u w => D.adj u.1 w.1 ∨ D.adj w.1 u.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun v h => h.elim (D.loopless v.1) (D.loopless v.1)⟩ }
  -- Every vertex in `G₁` has closed ball cardinality `1 + 2 * d₁₁`
  have hball_card : ∀ x : W,
      (Finset.univ.filter fun y : W => y = x ∨ G₁.Adj x y).card = 1 + 2 * d₁₁ := by
    intro x
    let S_out : Finset W := Finset.univ.filter fun y : W => D.adj x.1 y.1
    let S_in : Finset W := Finset.univ.filter fun y : W => D.adj y.1 x.1
    have hout_card : S_out.card = d₁₁ := by
      have hbij : S_out.card = (outNbhd D x.1 ∩ V₁).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_inter.2 ⟨mem_outNbhd.2 (Finset.mem_filter.1 hy).2, y.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.1 hy with ⟨hyo, hy1⟩
          exact ⟨⟨y, hy1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_outNbhd.1 hyo⟩, rfl⟩
      rw [hbij, hB.out₁₁ x.1 x.2]
    have hin_card : S_in.card = d₁₁ := by
      have hbij : S_in.card = (inNbhd D x.1 ∩ V₁).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_inter.2 ⟨mem_inNbhd.2 (Finset.mem_filter.1 hy).2, y.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.1 hy with ⟨hyi, hy1⟩
          exact ⟨⟨y, hy1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_inNbhd.1 hyi⟩, rfl⟩
      rw [hbij, hB.in₁₁ x.1 x.2]
    have heq : (Finset.univ.filter fun y : W => y = x ∨ G₁.Adj x y) = ({x} ∪ S_out) ∪ S_in := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, S_out, S_in, G₁]
      tauto
    have hd1 : Disjoint ({x} : Finset W) S_out := by
      rw [Finset.disjoint_singleton_left]
      intro h; exact D.loopless x.1 (Finset.mem_filter.1 h).2
    have hd2 : Disjoint ({x} ∪ S_out) S_in := by
      rw [Finset.disjoint_left]
      intro y hy hyi
      have hyin : D.adj y.1 x.1 := (Finset.mem_filter.1 hyi).2
      rcases Finset.mem_union.1 hy with hyeq | hyo
      · rw [Finset.mem_singleton.1 hyeq] at hyin; exact D.loopless x.1 hyin
      · exact hOr x.1 y.1 (Finset.mem_filter.1 hyo).2 hyin
    rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, hout_card, hin_card]
    omega
  -- Connectivity of `G₁`: every component has size `≥ 1 + 3 * d₁₁ > n₁ / 2`
  have hG₁_conn : ∀ u w : W, Relation.ReflTransGen G₁.Adj u w := by
    have hcomp_size : ∀ u : W,
        1 + 3 * d₁₁ ≤ (Finset.univ.filter fun y : W => Relation.ReflTransGen G₁.Adj u y).card := by
      intro u
      let C : Finset W := Finset.univ.filter fun y : W => Relation.ReflTransGen G₁.Adj u y
      have huC : u ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
      have : Nonempty {y : W // y ∈ C} := ⟨⟨u, huC⟩⟩
      have hregC : ∀ v : {y : W // y ∈ C},
          (outNbhd (D₁.induce C) v).card = d₁₁ ∧ (inNbhd (D₁.induce C) v).card = d₁₁ := by
        intro v
        have hvC : Relation.ReflTransGen G₁.Adj u v.1 := (Finset.mem_filter.1 v.2).2
        constructor
        · have hbij : (outNbhd (D₁.induce C) v).card = (outNbhd D v.1.1 ∩ V₁).card := by
            refine Finset.card_bij (fun y _ => y.1.1) ?_ ?_ ?_
            · intro y hy
              have hadj : (D₁.induce C).adj v y := mem_outNbhd.1 hy
              exact Finset.mem_inter.2 ⟨mem_outNbhd.2 hadj, y.1.2⟩
            · intro _ _ _ _ h; exact Subtype.ext (Subtype.ext h)
            · intro y hy
              rcases Finset.mem_inter.1 hy with ⟨hyo, hy1⟩
              have hadj : D.adj v.1.1 y := mem_outNbhd.1 hyo
              have hyC : (⟨y, hy1⟩ : W) ∈ C :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hvC (Or.inl hadj)⟩
              exact ⟨⟨⟨y, hy1⟩, hyC⟩, mem_outNbhd.2 hadj, rfl⟩
          rw [hbij, hB.out₁₁ v.1.1 v.1.2]
        · have hbij : (inNbhd (D₁.induce C) v).card = (inNbhd D v.1.1 ∩ V₁).card := by
            refine Finset.card_bij (fun y _ => y.1.1) ?_ ?_ ?_
            · intro y hy
              have hadj : (D₁.induce C).adj y v := mem_inNbhd.1 hy
              exact Finset.mem_inter.2 ⟨mem_inNbhd.2 hadj, y.1.2⟩
            · intro _ _ _ _ h; exact Subtype.ext (Subtype.ext h)
            · intro y hy
              rcases Finset.mem_inter.1 hy with ⟨hyi, hy1⟩
              have hadj : D.adj y v.1.1 := mem_inNbhd.1 hyi
              have hyC : (⟨y, hy1⟩ : W) ∈ C :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hvC (Or.inr hadj)⟩
              exact ⟨⟨⟨y, hy1⟩, hyC⟩, mem_inNbhd.2 hadj, rfl⟩
          rw [hbij, hB.in₁₁ v.1.1 v.1.2]
      have hge := regular_qFree3_card_ge (qFree_induce (qFree_induce hQ V₁) C) hregC
      simpa [Fintype.card_coe] using hge
    intro u w
    by_contra hnot
    let Cu : Finset W := Finset.univ.filter fun y : W => Relation.ReflTransGen G₁.Adj u y
    let Cw : Finset W := Finset.univ.filter fun y : W => Relation.ReflTransGen G₁.Adj w y
    have hsym : ∀ a b : W, Relation.ReflTransGen G₁.Adj a b → Relation.ReflTransGen G₁.Adj b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (G₁.symm.symm _ _ hyz)) ih
    have hdisj : Disjoint Cu Cw := by
      rw [Finset.disjoint_left]
      intro y hyu hyw
      exact hnot (Relation.ReflTransGen.trans (Finset.mem_filter.1 hyu).2
        (hsym w y (Finset.mem_filter.1 hyw).2))
    have hle : Cu.card + Cw.card ≤ Fintype.card W := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hcW : Fintype.card W = V₁.card := Fintype.card_coe V₁
    have h1 : 1 + 3 * d₁₁ ≤ Cu.card := hcomp_size u
    have h2 : 1 + 3 * d₁₁ ≤ Cw.card := hcomp_size w
    omega
  -- Diameter ≤ 5 in `G₁`
  have hdiam5 : ∀ u w : W, ∃ k ≤ 5, UReach G₁ k u w :=
    undir_diam_five_of_large_balls hG₁_conn (fun x => by convert hball_card x)
      (by rwa [hcW_eq])
  -- Set-difference bound along edges of `G₁`: `Q u := outNbhd D u ∩ V₀`
  let Qset : V → Finset V := fun u => outNbhd D u ∩ V₀
  have hQ_card : ∀ u ∈ V₁, (Qset u).card = d₁₀ := fun u hu => hB.out₁₀ u hu
  have hdiff_eq : ∀ u ∈ V₁, ∀ w ∈ V₁, (Qset u \ Qset w).card = (Qset w \ Qset u).card := fun u hu w hw => by
    have h1 := Finset.card_sdiff_add_card_inter (Qset u) (Qset w)
    have h2 := Finset.card_sdiff_add_card_inter (Qset w) (Qset u)
    rw [Finset.inter_comm] at h2
    rw [hQ_card u hu] at h1
    rw [hQ_card w hw] at h2
    omega
  have hedge_diff : ∀ u w : W, G₁.Adj u w →
      ((Qset u.1 \ Qset w.1).card : ℝ) ≤ e * (V₀.card : ℝ) := by
    have hdir : ∀ u w : W, D.adj u.1 w.1 → ((Qset w.1 \ Qset u.1).card : ℝ) ≤ e * (V₀.card : ℝ) := by
      intro u w huw
      let Pu : Finset V := inNbhd D u.1 ∩ V₀
      have hdisj_QP : Disjoint (Qset u.1) Pu := by
        rw [Finset.disjoint_left]
        intro x hxq hxp
        exact hOr u.1 x (mem_outNbhd.1 (Finset.mem_inter.1 hxq).1)
          (mem_inNbhd.1 (Finset.mem_inter.1 hxp).1)
      have hdisj_QwP : Disjoint (Qset w.1) Pu := by
        rw [Finset.disjoint_left]
        intro x hxq hxp
        exact hQ 3 (by omega) (le_refl 3)
          ⟨u.1, ⟨w.1, huw, ⟨x, mem_outNbhd.1 (Finset.mem_inter.1 hxq).1,
            ⟨u.1, mem_inNbhd.1 (Finset.mem_inter.1 hxp).1, rfl⟩⟩⟩⟩
      have hsub : Qset w.1 \ Qset u.1 ⊆ V₀ \ (Qset u.1 ∪ Pu) := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxQw, hxnotQu⟩
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hxQw).2, ?_⟩
        intro hun
        rcases Finset.mem_union.1 hun with h1 | h2
        · exact hxnotQu h1
        · exact Finset.disjoint_left.1 hdisj_QwP hxQw h2
      have hsub_QP : Qset u.1 ∪ Pu ⊆ V₀ :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle_nat : (Qset w.1 \ Qset u.1).card + (Qset u.1).card + Pu.card ≤ V₀.card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_sdiff_add_card_eq_card hsub_QP
        rw [Finset.card_union_of_disjoint hdisj_QP] at h2
        omega
      have hleR : ((Qset w.1 \ Qset u.1).card : ℝ) + (d₁₀ : ℝ) + (Pu.card : ℝ) ≤ (V₀.card : ℝ) := by
        rw [hQ_card u.1 u.2] at hle_nat
        exact_mod_cast hle_nat
      have hPu_eq : (Pu.card : ℝ) = p * (V₀.card : ℝ) := by
        have hc : (Pu.card : ℝ) * (V₁.card : ℝ) = (d₀₁ : ℝ) * (V₀.card : ℝ) := by
          exact_mod_cast hB.in₀₁ u.1 u.2
        dsimp only [p, twoBlockP]
        have hn₁_ne : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
        field_simp [hn₁_ne]; linarith
      have hd₁₀_eq : (d₁₀ : ℝ) = q * (V₀.card : ℝ) := by
        dsimp only [q, twoBlockQ]
        have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
        field_simp [hn₀_ne]
      dsimp only [e, twoBlockE]
      linarith
    intro u w hadj
    rcases hadj with huw | hwu
    · rw [hdiff_eq u.1 u.2 w.1 w.2]
      exact hdir u w huw
    · exact hdir w u hwu
  -- Triangle inequality along walks of length `k`
  have hwalk_diff : ∀ k : ℕ, ∀ u w : W, UReach G₁ k u w →
      ((Qset u.1 \ Qset w.1).card : ℝ) ≤ (k : ℝ) * (e * (V₀.card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro u w h0
      rw [show u = w from h0]
      simp
    | succ k ih =>
      rintro u w ⟨z, huz, hzw⟩
      have hsub : Qset u.1 \ Qset w.1 ⊆ (Qset u.1 \ Qset z.1) ∪ (Qset z.1 \ Qset w.1) := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxu, hxw⟩
        by_cases hxz : x ∈ Qset z.1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxz, hxw⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxu, hxz⟩)
      have htri : ((Qset u.1 \ Qset w.1).card : ℝ) ≤
          ((Qset u.1 \ Qset z.1).card : ℝ) + ((Qset z.1 \ Qset w.1).card : ℝ) := by
        have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        exact_mod_cast hnat
      have h1 := hedge_diff u z huz
      have h2 := ih z w hzw
      push_cast
      linarith
  -- Exact double sum LHS `= n₀ * n₁^2 * q * (1 - q)`
  have hlhs : ∑ u : W, ∑ w : W, ((Qset u.1 \ Qset w.1).card : ℝ) =
      (V₀.card : ℝ) * (V₁.card : ℝ) ^ 2 * q * (1 - q) := by
    have hcard_sum : ∀ u w : W, ((Qset u.1 \ Qset w.1).card : ℝ) =
        ∑ x ∈ V₀, (if D.adj u.1 x then (1 : ℝ) else 0) * (if D.adj w.1 x then 0 else 1) := by
      intro u w
      have hf : Qset u.1 \ Qset w.1 = V₀.filter fun x => D.adj u.1 x ∧ ¬ D.adj w.1 x := by
        ext x; simp [Qset, mem_outNbhd]; tauto
      rw [hf, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => by
        by_cases h1 : D.adj u.1 x <;> by_cases h2 : D.adj w.1 x <;> simp [h1, h2]
    simp_rw [hcard_sum]
    rw [Finset.sum_comm]
    -- Swap outer sums to put `x ∈ V₀` outermost
    calc ∑ w : W, ∑ u : W, ∑ x ∈ V₀,
            (if D.adj u.1 x then (1 : ℝ) else 0) * (if D.adj w.1 x then 0 else 1)
        = ∑ w : W, ∑ x ∈ V₀, ∑ u : W,
            (if D.adj u.1 x then (1 : ℝ) else 0) * (if D.adj w.1 x then 0 else 1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ V₀, ∑ w : W, ∑ u : W,
            (if D.adj u.1 x then (1 : ℝ) else 0) * (if D.adj w.1 x then 0 else 1) := Finset.sum_comm
      _ = ∑ x ∈ V₀, (∑ u : W, if D.adj u.1 x then (1 : ℝ) else 0) *
            (∑ w : W, if D.adj w.1 x then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ _x ∈ V₀, (q * (V₁.card : ℝ)) * ((1 - q) * (V₁.card : ℝ)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hcnt : ∑ u : W, (if D.adj u.1 x then (1 : ℝ) else 0) = q * (V₁.card : ℝ) := by
            have hbij : (Finset.univ.filter fun u : W => D.adj u.1 x).card = (inNbhd D x ∩ V₁).card := by
              refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
              · intro u hu; exact Finset.mem_inter.2 ⟨mem_inNbhd.2 (Finset.mem_filter.1 hu).2, u.2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro u hu
                rcases Finset.mem_inter.1 hu with ⟨hui, hu1⟩
                exact ⟨⟨u, hu1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_inNbhd.1 hui⟩, rfl⟩
            have hs : ∑ u : W, (if D.adj u.1 x then (1 : ℝ) else 0) =
                ((inNbhd D x ∩ V₁).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
            rw [hs]
            have hc : ((inNbhd D x ∩ V₁).card : ℝ) * (V₀.card : ℝ) = (d₁₀ : ℝ) * (V₁.card : ℝ) := by
              exact_mod_cast hB.in₁₀ x hx
            dsimp only [q, twoBlockQ]
            have hn₀_ne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
            field_simp [hn₀_ne]; linarith
          have hcomp : ∑ w : W, (if D.adj w.1 x then (0 : ℝ) else 1) = (1 - q) * (V₁.card : ℝ) := by
            have hpt : ∀ w : W, (if D.adj w.1 x then (0 : ℝ) else 1) =
                (1 : ℝ) - (if D.adj w.1 x then (1 : ℝ) else 0) := fun w => by split_ifs <;> norm_num
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              hcW_eq, nsmul_eq_mul, mul_one, hcnt]
            ring
          rw [hcnt, hcomp]
      _ = (V₀.card : ℝ) * (V₁.card : ℝ) ^ 2 * q * (1 - q) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Upper bound RHS `≤ n₁ * e * n₀ * (5 * n₁ - 4 * (1 + 2 * d₁₁))`
  have hrhs : ∑ u : W, ∑ w : W, ((Qset u.1 \ Qset w.1).card : ℝ) ≤
      (V₁.card : ℝ) * (e * (V₀.card : ℝ)) * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := by
    have hrow : ∀ u : W, ∑ w : W, ((Qset u.1 \ Qset w.1).card : ℝ) ≤
        (e * (V₀.card : ℝ)) * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := by
      intro u
      let B_u : Finset W := Finset.univ.filter fun w : W => w = u ∨ G₁.Adj u w
      have hBu_card : B_u.card = 1 + 2 * d₁₁ := hball_card u
      have hpt : ∀ w : W, ((Qset u.1 \ Qset w.1).card : ℝ) ≤
          if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ)) := by
        intro w
        by_cases hw : w ∈ B_u
        · simp only [hw, ↓reduceIte]
          rcases (Finset.mem_filter.1 hw).2 with rfl | hadj
          · simp; exact mul_nonneg he_nn (le_of_lt hn₀_pos)
          · exact hedge_diff u w hadj
        · simp only [hw, ↓reduceIte]
          obtain ⟨k, hk5, hreach⟩ := hdiam5 u w
          have h1 := hwalk_diff k u w hreach
          have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
          have he0 : 0 ≤ e * (V₀.card : ℝ) := mul_nonneg he_nn (le_of_lt hn₀_pos)
          exact le_trans h1 (mul_le_mul_of_nonneg_right hkR he0)
      calc ∑ w : W, ((Qset u.1 \ Qset w.1).card : ℝ)
          ≤ ∑ w : W, (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ))) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = (B_u.card : ℝ) * (e * (V₀.card : ℝ)) +
            ((Finset.univ \ B_u).card : ℝ) * (5 * (e * (V₀.card : ℝ))) := by
            have hun : B_u ∪ (Finset.univ \ B_u) = Finset.univ :=
              Finset.union_sdiff_of_subset (Finset.subset_univ B_u)
            have hsplit : ∑ w : W, (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ))) =
                (∑ w ∈ B_u, (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ)))) +
                ∑ w ∈ Finset.univ \ B_u,
                  (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ))) := by
              rw [← Finset.sum_union disjoint_sdiff_self_right, hun]
            have h1 : ∑ w ∈ B_u, (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ))) =
                (B_u.card : ℝ) * (e * (V₀.card : ℝ)) := by
              calc ∑ w ∈ B_u, _ = ∑ _w ∈ B_u, (e * (V₀.card : ℝ)) :=
                    Finset.sum_congr rfl fun w hw => by simp only [hw, ↓reduceIte]
                _ = (B_u.card : ℝ) * (e * (V₀.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            have h2 : ∑ w ∈ Finset.univ \ B_u,
                (if w ∈ B_u then e * (V₀.card : ℝ) else 5 * (e * (V₀.card : ℝ))) =
                ((Finset.univ \ B_u).card : ℝ) * (5 * (e * (V₀.card : ℝ))) := by
              calc ∑ w ∈ Finset.univ \ B_u, _ = ∑ _w ∈ Finset.univ \ B_u, (5 * (e * (V₀.card : ℝ))) :=
                    Finset.sum_congr rfl fun w hw => by
                      have hnot : w ∉ B_u := (Finset.mem_sdiff.1 hw).2
                      simp only [hnot, ↓reduceIte]
                _ = ((Finset.univ \ B_u).card : ℝ) * (5 * (e * (V₀.card : ℝ))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
            rw [hsplit, h1, h2]
        _ = (e * (V₀.card : ℝ)) * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := by
            have hcomp : ((Finset.univ \ B_u).card : ℝ) = (V₁.card : ℝ) - (B_u.card : ℝ) := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B_u)
              rw [Finset.card_univ, hcW_eq] at h1
              have hR : ((Finset.univ \ B_u).card : ℝ) + (B_u.card : ℝ) = (V₁.card : ℝ) := by
                exact_mod_cast h1
              linarith
            rw [hcomp, hBu_card]
            push_cast
            ring
    calc ∑ u : W, ∑ w : W, ((Qset u.1 \ Qset w.1).card : ℝ)
        ≤ ∑ _u : W, (e * (V₀.card : ℝ)) * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) :=
          Finset.sum_le_sum fun u _ => hrow u
      _ = (V₁.card : ℝ) * (e * (V₀.card : ℝ)) * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, hcW_eq, nsmul_eq_mul]; ring
  -- Conclude `0 < e` and `q * (1 - q) < (11 / 3) * e`
  have hcomb : (V₁.card : ℝ) * (q * (1 - q)) ≤ e * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := by
    have hprod_le : (V₀.card : ℝ) * (V₁.card : ℝ) * ((V₁.card : ℝ) * (q * (1 - q))) ≤
        (V₀.card : ℝ) * (V₁.card : ℝ) * (e * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ)))) := by
      linarith [hlhs, hrhs]
    exact le_of_mul_le_mul_left hprod_le (mul_pos hn₀_pos hn₁_pos)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.2 hd₁₀) hn₀_pos
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.2 hd₀₁) hn₁_pos
  have hq_lt1 : q < 1 := by dsimp only [e, twoBlockE] at he_nn; linarith
  have hq1q_pos : 0 < q * (1 - q) := mul_pos hq_pos (by linarith)
  have he_pos : 0 < e := by
    rcases eq_or_lt_of_le he_nn with he0 | hepos
    · rw [← he0, zero_mul] at hcomb
      have : 0 < (V₁.card : ℝ) * (q * (1 - q)) := mul_pos hn₁_pos hq1q_pos
      linarith
    · exact hepos
  have h3R : (V₁.card : ℝ) < 3 * (1 + 2 * (d₁₁ : ℝ)) := by exact_mod_cast h3_gt_n1
  have hlt_113 : 5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ)) < (11 / 3 : ℝ) * (V₁.card : ℝ) := by
    linarith
  have hfinal : (V₁.card : ℝ) * (q * (1 - q)) < (V₁.card : ℝ) * ((11 / 3 : ℝ) * e) := by
    calc (V₁.card : ℝ) * (q * (1 - q))
        ≤ e * (5 * (V₁.card : ℝ) - 4 * (1 + 2 * (d₁₁ : ℝ))) := hcomb
      _ < e * ((11 / 3 : ℝ) * (V₁.card : ℝ)) := mul_lt_mul_of_pos_left hlt_113 he_pos
      _ = (V₁.card : ℝ) * ((11 / 3 : ℝ) * e) := by ring
  exact ⟨he_pos, lt_of_mul_lt_mul_left hfinal (le_of_lt hn₁_pos)⟩

/-- **Exact 3-Triangle Bernstein Trilinear Polarization Certificate:**
For all real `p, q` in the exceptional region `5 / 9 ≤ p`, `0 ≤ q ≤ 1 / 3`, `p + q ≤ 1`,
with `L = max 0 (3 * p + 3 * q / 2 - 2)`:
`0 ≤ (1 - 3 * q) * (p + (L + 3 * p - 1) / 3) + 2 * L * q * (p - q) / (2 * p - 1) - 2 * (p - q) ^ 2`. -/
theorem bernstein_cubic_nonneg_on_region {p q : ℝ}
    (hp : 5 / 9 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 3) (hpq : p + q ≤ 1) :
    let L := max 0 (3 * p + 3 * q / 2 - 2)
    0 ≤ (1 - 3 * q) * (p + (L + 3 * p - 1) / 3) +
      2 * L * q * (p - q) / (2 * p - 1) - 2 * (p - q) ^ 2 := by
  dsimp only
  have h2p1 : 0 < 2 * p - 1 := by linarith
  by_cases hL : 3 * p + 3 * q / 2 - 2 ≤ 0
  · -- Region `L = 0`: exact nonnegative barycentric quadratic on `(5/9,0), (5/9,2/9), (2/3,0)`
    rw [max_eq_left hL]
    let u : ℝ := 9 * p - 5
    let v : ℝ := (9 / 2 : ℝ) * q
    let w : ℝ := 6 - 9 * p - (9 / 2 : ℝ) * q
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hw : 0 ≤ w := by dsimp only [w]; linarith
    have hid : 81 * ((1 - 3 * q) * (p + (0 + 3 * p - 1) / 3) +
        2 * 0 * q * (p - q) / (2 * p - 1) - 2 * (p - q) ^ 2) =
        13 * w ^ 2 + 3 * v ^ 2 + 9 * u ^ 2 + 24 * w * v + 24 * w * u + 18 * v * u := by
      dsimp only [u, v, w]; ring
    have hnn : 0 ≤ 13 * w ^ 2 + 3 * v ^ 2 + 9 * u ^ 2 + 24 * w * v + 24 * w * u + 18 * v * u := by
      positivity
    linarith
  · -- Region `L = 3*p + 3*q/2 - 2 > 0`: multiply by `2*p - 1 > 0` and apply 3-triangle Bernstein cubic!
    push Not at hL
    rw [max_eq_right (le_of_lt hL)]
    suffices hG : 0 ≤ (2 * p - 1) * ((1 - 3 * q) * (3 * p + q / 2 - 1) - 2 * (p - q) ^ 2) +
        2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) by
      have heq : (2 * p - 1) * ((1 - 3 * q) * (p + (3 * p + 3 * q / 2 - 2 + 3 * p - 1) / 3) +
          2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) / (2 * p - 1) - 2 * (p - q) ^ 2) =
          (2 * p - 1) * ((1 - 3 * q) * (3 * p + q / 2 - 1) - 2 * (p - q) ^ 2) +
          2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) := by
        have hne : 2 * p - 1 ≠ 0 := ne_of_gt h2p1
        field_simp [hne]; ring
      exact nonneg_of_mul_nonneg_right (heq ▸ hG) h2p1
    -- Partition into the three triangles `ABC₀`, `AC₀D₀`, `AD₀E`
    by_cases h1 : p - q ≤ 1 / 3
    · -- Triangle 1: `A = (5/9, 2/9)`, `B = (5/9, 1/3)`, `C₀ = (2/3, 1/3)`
      let t₁ : ℝ := 3 - 9 * q
      let t₂ : ℝ := 3 - 9 * (p - q)
      let t₃ : ℝ := 9 * p - 5
      have ht₁ : 0 ≤ t₁ := by dsimp only [t₁]; linarith
      have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
      have ht₃ : 0 ≤ t₃ := by dsimp only [t₃]; linarith
      have hid : (2 * p - 1) * ((1 - 3 * q) * (3 * p + q / 2 - 1) - 2 * (p - q) ^ 2) +
          2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) =
          (1 / 243 : ℝ) * t₁ ^ 3 + 3 * (13 / 1458 : ℝ) * t₁ ^ 2 * t₂ +
          3 * (13 / 486 : ℝ) * t₁ ^ 2 * t₃ + 3 * (59 / 4374 : ℝ) * t₁ * t₂ ^ 2 +
          6 * (43 / 1458 : ℝ) * t₁ * t₂ * t₃ + 3 * (23 / 486 : ℝ) * t₁ * t₃ ^ 2 +
          (10 / 729 : ℝ) * t₂ ^ 3 + 3 * (17 / 729 : ℝ) * t₂ ^ 2 * t₃ +
          3 * (8 / 243 : ℝ) * t₂ * t₃ ^ 2 + (1 / 27 : ℝ) * t₃ ^ 3 := by
        dsimp only [t₁, t₂, t₃]; ring
      rw [hid]; positivity
    · push Not at h1
      by_cases h2 : 1 ≤ p + 2 * q
      · -- Triangle 2: `A = (5/9, 2/9)`, `C₀ = (2/3, 1/3)`, `D₀ = (1, 0)`
        let t₁ : ℝ := (9 / 2 : ℝ) * (1 - p - q)
        let t₂ : ℝ := 3 * (p + 2 * q - 1)
        let t₃ : ℝ := (3 / 2 : ℝ) * (p - q - 1 / 3)
        have ht₁ : 0 ≤ t₁ := by dsimp only [t₁]; linarith
        have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
        have ht₃ : 0 ≤ t₃ := by dsimp only [t₃]; linarith
        have hid : (2 * p - 1) * ((1 - 3 * q) * (3 * p + q / 2 - 1) - 2 * (p - q) ^ 2) +
            2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) =
            (1 / 243 : ℝ) * t₁ ^ 3 + 3 * (13 / 486 : ℝ) * t₁ ^ 2 * t₂ +
            3 * (16 / 243 : ℝ) * t₁ ^ 2 * t₃ + 3 * (23 / 486 : ℝ) * t₁ * t₂ ^ 2 +
            6 * (5 / 54 : ℝ) * t₁ * t₂ * t₃ + 3 * (5 / 27 : ℝ) * t₁ * t₃ ^ 2 +
            (1 / 27 : ℝ) * t₂ ^ 3 + 3 * (5 / 54 : ℝ) * t₂ ^ 2 * t₃ +
            3 * (1 / 6 : ℝ) * t₂ * t₃ ^ 2 + 0 * t₃ ^ 3 := by
          dsimp only [t₁, t₂, t₃]; ring
        rw [hid]; positivity
      · -- Triangle 3: `A = (5/9, 2/9)`, `D₀ = (1, 0)`, `E = (2/3, 0)`
        push Not at h2
        let t₁ : ℝ := (9 / 2 : ℝ) * q
        let t₂ : ℝ := 3 * p + 3 * q / 2 - 2
        let t₃ : ℝ := 3 * (1 - p - 2 * q)
        have ht₁ : 0 ≤ t₁ := by dsimp only [t₁]; linarith
        have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
        have ht₃ : 0 ≤ t₃ := by dsimp only [t₃]; linarith
        have hid : (2 * p - 1) * ((1 - 3 * q) * (3 * p + q / 2 - 1) - 2 * (p - q) ^ 2) +
            2 * (3 * p + 3 * q / 2 - 2) * q * (p - q) =
            (1 / 243 : ℝ) * t₁ ^ 3 + 3 * (16 / 243 : ℝ) * t₁ ^ 2 * t₂ +
            3 * (1 / 81 : ℝ) * t₁ ^ 2 * t₃ + 3 * (5 / 27 : ℝ) * t₁ * t₂ ^ 2 +
            6 * (8 / 81 : ℝ) * t₁ * t₂ * t₃ + 3 * (7 / 243 : ℝ) * t₁ * t₃ ^ 2 +
            0 * t₂ ^ 3 + 3 * (1 / 9 : ℝ) * t₂ ^ 2 * t₃ +
            3 * (2 / 27 : ℝ) * t₂ * t₃ ^ 2 + (1 / 27 : ℝ) * t₃ ^ 3 := by
          dsimp only [t₁, t₂, t₃]; ring
        rw [hid]; positivity

/-- Pure real-algebra elimination of the exceptional `q ≥ 1/3` subcase using the cut lower bound
and diameter-5 bound. -/
private lemma twoBlock_exceptional_ge_third_false {p q b : ℝ}
    (hp_half : 1 / 2 < p) (hq13 : 1 / 3 ≤ q) (hq_half : q < 1 / 2) (hpq : p + q ≤ 1)
    (hcut : 3 * p + 3 * q / 2 - 2 ≤ b)
    (hb_lt_star : b < (2 * p - 1) * (p + 2 * q - 1) / (1 - 2 * q))
    (hdiam : q * (1 - q) < (11 / 3 : ℝ) * (1 - p - q)) : False := by
  set U : ℝ := 2 * p - 1
  set Vv : ℝ := 1 - 2 * q
  set e : ℝ := 1 - p - q
  have hU_pos : 0 < U := by dsimp only [U]; linarith
  have hUV : U ≤ Vv := by dsimp only [U, Vv]; linarith
  have hV_le13 : Vv ≤ 1 / 3 := by dsimp only [Vv]; linarith
  have hf_pos : 0 < 2 * U + 2 * U ^ 2 - 10 * U * Vv - Vv + 3 * Vv ^ 2 := by
    have h1 : 3 * p + 3 * q / 2 - 2 < (2 * p - 1) * (p + 2 * q - 1) / (1 - 2 * q) :=
      lt_of_le_of_lt hcut hb_lt_star
    have h2 : 0 < 4 * (1 - 2 * q) *
        ((2 * p - 1) * (p + 2 * q - 1) / (1 - 2 * q) - (3 * p + 3 * q / 2 - 2)) :=
      mul_pos (by linarith) (by linarith)
    have hid : 4 * (1 - 2 * q) *
        ((2 * p - 1) * (p + 2 * q - 1) / (1 - 2 * q) - (3 * p + 3 * q / 2 - 2)) =
        2 * U + 2 * U ^ 2 - 10 * U * Vv - Vv + 3 * Vv ^ 2 := by
      dsimp only [U, Vv]
      have h4 : 1 - 2 * q ≠ 0 := by linarith
      field_simp [h4]; ring
    linarith
  have he_lt : e < 1 / 18 := by
    have he_eq : e = (Vv - U) / 2 := by dsimp only [e, U, Vv]; ring
    by_contra hge
    push Not at hge
    have hV_ge : U + 1 / 9 ≤ Vv := by linarith
    have hfL : 2 * U + 2 * U ^ 2 - 10 * U * (U + 1 / 9) - (U + 1 / 9) + 3 * (U + 1 / 9) ^ 2 < 0 := by
      have hid : 2 * U + 2 * U ^ 2 - 10 * U * (U + 1 / 9) - (U + 1 / 9) + 3 * (U + 1 / 9) ^ 2 =
          -5 * (U - 1 / 18) ^ 2 - 19 / 324 := by ring
      have hsq : 0 ≤ (U - 1 / 18) ^ 2 := sq_nonneg _
      linarith
    have hfR : 2 * U + 2 * U ^ 2 - 10 * U * (1 / 3 : ℝ) - (1 / 3 : ℝ) + 3 * (1 / 3 : ℝ) ^ 2 < 0 := by
      have hid : 2 * U + 2 * U ^ 2 - 10 * U * (1 / 3 : ℝ) - (1 / 3 : ℝ) + 3 * (1 / 3 : ℝ) ^ 2 =
          2 * U * (U - 2 / 3) := by ring
      rw [hid]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rcases eq_or_lt_of_le (show U ≤ 2 / 9 by linarith) with hU29 | hU_lt
    · have hV13 : Vv = 1 / 3 := by linarith
      rw [hV13] at hf_pos; linarith
    · have hR_L : 0 < (1 / 3 : ℝ) - (U + 1 / 9) := by linarith
      have hconv : ((1 / 3 : ℝ) - (U + 1 / 9)) *
          (2 * U + 2 * U ^ 2 - 10 * U * Vv - Vv + 3 * Vv ^ 2) =
          ((1 / 3 : ℝ) - Vv) * (2 * U + 2 * U ^ 2 - 10 * U * (U + 1 / 9) - (U + 1 / 9) +
            3 * (U + 1 / 9) ^ 2) +
          (Vv - (U + 1 / 9)) * (2 * U + 2 * U ^ 2 - 10 * U * (1 / 3 : ℝ) - (1 / 3 : ℝ) +
            3 * (1 / 3 : ℝ) ^ 2) -
          3 * ((1 / 3 : ℝ) - (U + 1 / 9)) * (Vv - (U + 1 / 9)) * ((1 / 3 : ℝ) - Vv) := by ring
      have h1 : ((1 / 3 : ℝ) - Vv) * (2 * U + 2 * U ^ 2 - 10 * U * (U + 1 / 9) - (U + 1 / 9) +
          3 * (U + 1 / 9) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hfL)
      have h2 : (Vv - (U + 1 / 9)) * (2 * U + 2 * U ^ 2 - 10 * U * (1 / 3 : ℝ) - (1 / 3 : ℝ) +
          3 * (1 / 3 : ℝ) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hfR)
      have h3 : 0 ≤ 3 * ((1 / 3 : ℝ) - (U + 1 / 9)) * (Vv - (U + 1 / 9)) * ((1 / 3 : ℝ) - Vv) := by
        have ha1 : 0 ≤ Vv - (U + 1 / 9) := by linarith
        have ha2 : 0 ≤ (1 / 3 : ℝ) - Vv := by linarith
        positivity
      have h4 : 0 < ((1 / 3 : ℝ) - (U + 1 / 9)) *
          (2 * U + 2 * U ^ 2 - 10 * U * Vv - Vv + 3 * Vv ^ 2) := mul_pos hR_L hf_pos
      linarith
  have hq29 : 2 / 9 ≤ q * (1 - q) := by
    have hid : q * (1 - q) - 2 / 9 = (q - 1 / 3) * (2 / 3 - q) := by ring
    have hnn : 0 ≤ (q - 1 / 3) * (2 / 3 - q) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- Pure real-algebra proof of the exceptional `q < 1/3` subcase using the cut lower bound and
the 3-triangle Bernstein cubic certificate. -/
private lemma twoBlock_exceptional_lt_third {a b p q τ D_val : ℝ}
    (ha_le1 : a ≤ 1) (hb_nn : 0 ≤ b) (hp_half : 1 / 2 < p)
    (hq_pos : 0 < q) (hq13 : q < 1 / 3) (hpq : p + q ≤ 1) (hτ_pos : 0 < τ)
    (heq4_a : a = D_val + (3 * p - 1) * τ) (heq4_b : b * τ = D_val + 3 * q - 1)
    (hL_le_b : max 0 (3 * p + 3 * q / 2 - 2) ≤ b)
    (hT_lt_τ : q * (1 - 2 * q) / (p * (2 * p - 1)) < τ) :
    2 * ((p - q) ^ 2 * τ) / (q + p * τ) ≤ D_val := by
  set L : ℝ := max 0 (3 * p + 3 * q / 2 - 2)
  set T : ℝ := q * (1 - 2 * q) / (p * (2 * p - 1))
  set H : ℝ := q + p * τ
  set Z : ℝ := (p - q) ^ 2 * τ
  have hp_pos : 0 < p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  have htau_ub : (3 * p - 1 + b) * τ ≤ 3 * q := by
    have h1 : a = 1 - 3 * q + (3 * p - 1 + b) * τ := by linarith
    linarith
  have h3p1b_pos : 0 < 3 * p - 1 + b := by linarith
  have htau_le : τ ≤ 3 * q / (3 * p - 1 + b) :=
    (le_div_iff₀ h3p1b_pos).2 (by linarith [htau_ub])
  have hp59 : 5 / 9 < p := by
    have hlt1 : T < 3 * q / (3 * p - 1) := by
      calc T < τ := hT_lt_τ
        _ ≤ 3 * q / (3 * p - 1 + b) := htau_le
        _ ≤ 3 * q / (3 * p - 1) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    dsimp only [T] at hlt1
    have hcross : (1 - 2 * q) * (3 * p - 1) < 3 * p * (2 * p - 1) := by
      have h1 := (div_lt_div_iff₀ (mul_pos hp_pos (by linarith : (0 : ℝ) < 2 * p - 1))
        (by linarith : (0 : ℝ) < 3 * p - 1)).1 hlt1
      have h2 : q * ((1 - 2 * q) * (3 * p - 1)) < q * (3 * p * (2 * p - 1)) := by linarith
      exact lt_of_mul_lt_mul_left h2 (le_of_lt hq_pos)
    have hquad : 0 < 6 * p ^ 2 - 4 * p + 1 / 3 := by
      have h13 : (1 / 3 : ℝ) * (3 * p - 1) < (1 - 2 * q) * (3 * p - 1) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    by_contra hle
    push Not at hle
    have hid : 6 * p ^ 2 - 4 * p + 1 / 3 =
        6 * (p - 1 / 2) * (p - 5 / 9) + (7 / 3 : ℝ) * (p - 5 / 9) - 1 / 27 := by ring
    have hneg : 6 * (p - 1 / 2) * (p - 5 / 9) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hq_div_tau : (L + 3 * p - 1) / 3 ≤ q / τ := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hτ_pos]
    have h1 : (L + 3 * p - 1) * τ ≤ (3 * p - 1 + b) * τ :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hτ_pos)
    linarith
  have hHT_eq : q + p * T = 2 * q * (p - q) / (2 * p - 1) := by
    dsimp only [T]
    have h1 : p ≠ 0 := ne_of_gt hp_pos
    have h2 : 2 * p - 1 ≠ 0 := by linarith
    rw [mul_div_assoc', mul_div_mul_left _ _ h1, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
    ring
  have hH_gt : 2 * q * (p - q) / (2 * p - 1) ≤ H := by
    rw [← hHT_eq]; dsimp only [H]
    have := mul_lt_mul_of_pos_left hT_lt_τ hp_pos
    linarith
  have hW_nn := bernstein_cubic_nonneg_on_region (le_of_lt hp59) (le_of_lt hq_pos)
    (le_of_lt hq13) hpq
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hDH2Z : 0 ≤ (D_val * H - 2 * Z) / τ := by
    have hrew : (D_val * H - 2 * Z) / τ =
        (1 - 3 * q) * (p + q / τ) + b * H - 2 * (p - q) ^ 2 := by
      have hD_eq : D_val = b * τ + 1 - 3 * q := by linarith
      rw [hD_eq]
      dsimp only [H, Z]
      have hτ0 : τ ≠ 0 := ne_of_gt hτ_pos
      field_simp [hτ0]; ring
    rw [hrew]
    have h1 : (1 - 3 * q) * (p + (L + 3 * p - 1) / 3) ≤ (1 - 3 * q) * (p + q / τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : L * (2 * q * (p - q) / (2 * p - 1)) ≤ b * H := by
      calc L * (2 * q * (p - q) / (2 * p - 1))
          ≤ L * H := mul_le_mul_of_nonneg_left hH_gt hL_nn
        _ ≤ b * H := mul_le_mul_of_nonneg_right hL_le_b (le_of_lt hH_pos)
    have h3 : L * (2 * q * (p - q) / (2 * p - 1)) = 2 * L * q * (p - q) / (2 * p - 1) := by ring
    linarith
  have hDH_ge : 2 * Z ≤ D_val * H := by
    have := (div_nonneg_iff.1 hDH2Z).resolve_right (fun h => by linarith)
    linarith
  exact (div_le_iff₀ hH_pos).2 (by linarith)

/-- Oriented half (`twoBlockQ ≤ twoBlockP`) of the full biregular two-block half-ratio and
quadratic closure theorem. -/
private lemma biregular_twoBlock_halfRatio_of_le [Fintype V] [DecidableEq V]
    {D : Digraph V} (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    (hqp : twoBlockQ V₀ d₁₀ ≤ twoBlockP V₁ d₀₁)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v : V, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    2 * incomingGap D x π ≤ ((∑ v : V, x v) - 1) * dualLambda π (outMass D x) ∧
    stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1 := by
  set a := twoBlockA V₀ d₀₀
  set b := twoBlockB V₁ d₁₁
  set p := twoBlockP V₁ d₀₁
  set q := twoBlockQ V₀ d₁₀
  set e := twoBlockE V₀ V₁ d₀₁ d₁₀
  obtain ⟨ha_nn, hb_nn, he_nn, hprod⟩ := biregular_twoBlock_secondNbhd_product_bound hQ hB
  obtain ⟨⟨hX_pos, _, hp_pos, hq_pos, hτ_pos, hH_pos, hK_pos, hΛ_pos⟩,
    hsum_x, _, ⟨heq4_a, heq4_b, heq4_K⟩, hJt_eq, _, h1subC, h1subC_eq5, heq6⟩ :=
    biregular_twoBlock_exact_load_and_stationary hSC hQ hB hx hload hπ_pos hπ_sum hPπ
  obtain ⟨hd₀₁_pos, hd₁₀_pos⟩ := hB.pos_cross_degrees_of_strong hSC
  set X := ∑ v ∈ V₀, x v
  set Y := ∑ v ∈ V₁, x v
  set τ := Y / X
  set D_val := (X + Y - 1) / X
  set H := q + p * τ
  set K := q ^ 2 + p ^ 2 * τ
  set Z := (p - q) ^ 2 * τ
  set u := 2 * p + q - 1
  set v := p + 2 * q - 1
  have hfinish : 2 * Z / H ≤ D_val → Z / K ≤ D_val →
      2 * incomingGap D x π ≤ ((∑ v : V, x v) - 1) * dualLambda π (outMass D x) ∧
      stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1 := by
    intro h2Z hZK
    constructor
    · have h1 : 2 * (X * Z / H) ≤ X * D_val := by
        have := mul_le_mul_of_nonneg_left h2Z (le_of_lt hX_pos)
        linarith [show X * (2 * Z / H) = 2 * (X * Z / H) by ring]
      have hXD : X * D_val = (∑ v : V, x v) - 1 := by
        rw [hsum_x]; dsimp only [D_val]; exact mul_div_cancel₀ _ (ne_of_gt hX_pos)
      rw [← hJt_eq, hXD] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hΛ_pos)
      have hΛ0 : dualLambda π (outMass D x) ≠ 0 := ne_of_gt hΛ_pos
      have hrew : 2 * (incomingGap D x π / dualLambda π (outMass D x)) * dualLambda π (outMass D x) =
          2 * incomingGap D x π := by field_simp [hΛ0]
      linarith
    · have h1 : 0 ≤ K * D_val - Z := by
        have := (div_le_iff₀ hK_pos).1 hZK; linarith
      have h2 : 0 ≤ (K * D_val - Z) / H ^ 2 := div_nonneg h1 (sq_nonneg H)
      linarith [h1subC]
  -- Case 1: `u ≤ 0` (`2*p + q ≤ 1`, hence `p + q ≤ 2/3`!)
  by_cases hu : u ≤ 0
  · have hD_ge : 1 - 3 * q ≤ D_val := by
      have hbt : 0 ≤ b * τ := mul_nonneg hb_nn (le_of_lt hτ_pos)
      linarith [heq4_b]
    have hD_ge2 : 2 * (p - q) ≤ D_val := by dsimp only [u] at hu; linarith
    have h2Z : 2 * Z / H ≤ D_val := by
      rw [div_le_iff₀ hH_pos]
      have h1 : (q + p * τ) * (2 * (p - q)) ≤ H * D_val :=
        mul_le_mul_of_nonneg_left hD_ge2 (le_of_lt hH_pos)
      have hid : (q + p * τ) * (2 * (p - q)) - 2 * Z = 2 * q * (1 + τ) * (p - q) := by
        dsimp only [Z]; ring
      have hq_nn : 0 ≤ 2 * q * (1 + τ) * (p - q) := by
        have hpq_nn : 0 ≤ p - q := by linarith
        positivity
      linarith
    have hpq23 : p + q ≤ 2 / 3 := by dsimp only [u] at hu; linarith
    have hC_le1 : stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1 := by
      have hm₀_nn : 0 ≤ q / H := div_nonneg (le_of_lt hq_pos) (le_of_lt hH_pos)
      have hm₁_nn : 0 ≤ p * τ / H := div_nonneg (mul_nonneg (le_of_lt hp_pos) (le_of_lt hτ_pos)) (le_of_lt hH_pos)
      have h1 : 0 ≤ a * (q / H) ^ 2 + b * (p * τ / H) ^ 2 +
          (2 - 3 * p - 3 * q) * (q / H) * (p * τ / H) := by
        have h3 : 0 ≤ 2 - 3 * p - 3 * q := by linarith
        positivity
      linarith [h1subC_eq5]
    have hZK : Z / K ≤ D_val := by
      rw [div_le_iff₀ hK_pos]
      have h0 : 0 ≤ (K * D_val - Z) / H ^ 2 := by linarith [h1subC]
      have h1 := mul_nonneg h0 (sq_nonneg H)
      have hH2 : H ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hH_pos)
      rw [div_mul_cancel₀ _ hH2] at h1
      linarith
    exact hfinish h2Z hZK
  -- Case 2: `u > 0`
  push Not at hu
  have huv_le : u * v ≤ a * b := by
    by_cases hv : 0 < v
    · rw [max_eq_right (le_of_lt hu), max_eq_right (le_of_lt hv)] at hprod
      exact hprod
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) (le_of_not_gt hv)) (mul_nonneg ha_nn hb_nn)
  have hFD_nn : 0 ≤ D_val ^ 2 + (3 * H - 1 - τ) * D_val - 2 * Z := by
    rw [heq6]; exact mul_nonneg (le_of_lt hτ_pos) (by linarith)
  have hσ_ge1 : 1 ≤ ∑ v : V, x v :=
    (biregular_twoBlock_stationary_score_nonneg hSC hQ hB hx hload hπ_pos hπ_sum hPπ).2.2
  have hD_nn : 0 ≤ D_val := by
    dsimp only [D_val]; rw [← hsum_x]; exact div_nonneg (by linarith) (le_of_lt hX_pos)
  -- Subcase 2a: `p = q` (`Z = 0`)
  rcases eq_or_lt_of_le hqp with heq_pq | hlt_pq
  · have hZ0 : Z = 0 := by dsimp only [Z]; rw [heq_pq, sub_self]; ring
    exact hfinish (by rw [hZ0, mul_zero, zero_div]; exact hD_nn) (by rw [hZ0, zero_div]; exact hD_nn)
  -- Subcase 2b: `q < p` (`Z > 0`)
  have hZ_pos : 0 < Z := mul_pos (sq_pos_of_pos (by linarith)) hτ_pos
  have hp_lt1 : p < 1 := by dsimp only [e, twoBlockE] at he_nn; linarith
  have hq_lt1 : q < 1 := by dsimp only [e, twoBlockE] at he_nn; linarith
  have hK_lt_H : K < H := by
    have h1 : q ^ 2 < q := by
      calc q ^ 2 = q * q := sq q
        _ < q * 1 := mul_lt_mul_of_pos_left hq_lt1 hq_pos
        _ = q := mul_one q
    have h2 : p ^ 2 * τ < p * τ := by
      have hp2 : p ^ 2 < p := by
        calc p ^ 2 = p * p := sq p
          _ < p * 1 := mul_lt_mul_of_pos_left hp_lt1 hp_pos
          _ = p := mul_one p
      exact mul_lt_mul_of_pos_right hp2 hτ_pos
    dsimp only [K, H]; linarith
  by_cases hH2K : 2 * K ≤ H
  · -- Non-exceptional range `H ≥ 2 * K`: both `F(2Z/H) ≤ 0` and `F(Z/K) ≤ 0`!
    have hF_2ZH : (2 * Z / H) ^ 2 + (3 * H - 1 - τ) * (2 * Z / H) + (-2 * Z) =
        2 * Z * (1 + τ) * (2 * K - H) / H ^ 2 := by
      have hnum : 4 * Z ^ 2 + (3 * H - 1 - τ) * (2 * Z) * H - 2 * Z * H ^ 2 =
          2 * Z * (1 + τ) * (2 * K - H) := by
        calc 4 * Z ^ 2 + (3 * H - 1 - τ) * (2 * Z) * H - 2 * Z * H ^ 2
            = 2 * Z * (2 * (H ^ 2 + Z) - (1 + τ) * H) := by ring
          _ = 2 * Z * (2 * ((1 + τ) * K) - (1 + τ) * H) := by rw [← heq4_K]
          _ = 2 * Z * (1 + τ) * (2 * K - H) := by ring
      have hH0 : H ≠ 0 := ne_of_gt hH_pos
      calc (2 * Z / H) ^ 2 + (3 * H - 1 - τ) * (2 * Z / H) + (-2 * Z)
          = (4 * Z ^ 2 + (3 * H - 1 - τ) * (2 * Z) * H - 2 * Z * H ^ 2) / H ^ 2 := by
              field_simp [hH0]; ring
        _ = 2 * Z * (1 + τ) * (2 * K - H) / H ^ 2 := by rw [hnum]
    have hF_ZK : (Z / K) ^ 2 + (3 * H - 1 - τ) * (Z / K) + (-2 * Z) =
        -(Z * (H - K) * (H - 2 * K)) / K ^ 2 := by
      have hnum : Z ^ 2 + (3 * H - 1 - τ) * Z * K - 2 * Z * K ^ 2 =
          -(Z * (H - K) * (H - 2 * K)) := by
        calc Z ^ 2 + (3 * H - 1 - τ) * Z * K - 2 * Z * K ^ 2
            = Z * (Z + 3 * H * K - (1 + τ) * K - 2 * K ^ 2) := by ring
          _ = Z * (Z + 3 * H * K - (H ^ 2 + Z) - 2 * K ^ 2) := by rw [heq4_K]
          _ = -(Z * (H - K) * (H - 2 * K)) := by ring
      have hK0 : K ≠ 0 := ne_of_gt hK_pos
      calc (Z / K) ^ 2 + (3 * H - 1 - τ) * (Z / K) + (-2 * Z)
          = (Z ^ 2 + (3 * H - 1 - τ) * Z * K - 2 * Z * K ^ 2) / K ^ 2 := by
              field_simp [hK0]; ring
        _ = -(Z * (H - K) * (H - 2 * K)) / K ^ 2 := by rw [hnum]
    have h2Z_le : 2 * Z / H ≤ D_val := by
      refine monic_quad_ge_of_nonpos (B := 3 * H - 1 - τ) (C := -2 * Z)
        hD_nn (div_pos (by linarith) hH_pos) (by linarith) ?_ (by linarith)
      rw [hF_2ZH]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg H)
    have hZK_le : Z / K ≤ D_val := by
      refine monic_quad_ge_of_nonpos (B := 3 * H - 1 - τ) (C := -2 * Z)
        hD_nn (div_pos hZ_pos hK_pos) (by linarith) ?_ (by linarith)
      rw [hF_ZK]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (mul_nonneg (mul_nonneg (le_of_lt hZ_pos) (by linarith)) (by linarith)))
        (sq_nonneg K)
    exact hfinish h2Z_le hZK_le
  · -- Exceptional range `H < 2 * K`: proving `2 * Z / H ≤ D_val` implies `Z / K ≤ D_val` too!
    push Not at hH2K
    have hq_half : q < 1 / 2 := by dsimp only [e, twoBlockE] at he_nn; linarith
    have hp_half : 1 / 2 < p := by
      have h1 : q * (1 - 2 * q) < p * (2 * p - 1) * τ := by dsimp only [H, K] at hH2K; linarith
      have h2 : 0 < q * (1 - 2 * q) := mul_pos hq_pos (by linarith)
      have h3 : 0 < p * (2 * p - 1) * τ := lt_trans h2 h1
      have h4 : 0 < 2 * p - 1 :=
        pos_of_mul_pos_right (pos_of_mul_pos_left h3 (le_of_lt hτ_pos)) (le_of_lt hp_pos)
      linarith
    set T : ℝ := q * (1 - 2 * q) / (p * (2 * p - 1))
    have hT_pos : 0 < T := div_pos (mul_pos hq_pos (by linarith)) (mul_pos hp_pos (by linarith))
    have hT_lt_τ : T < τ := by
      dsimp only [T]
      rw [div_lt_iff₀ (mul_pos hp_pos (by linarith))]
      dsimp only [H, K] at hH2K; linarith
    suffices h2Z_le : 2 * Z / H ≤ D_val by
      have hZK_le : Z / K ≤ 2 * Z / H := by
        rw [div_le_div_iff₀ hK_pos hH_pos]
        have := mul_le_mul_of_nonneg_left (le_of_lt hH2K) (le_of_lt hZ_pos)
        linarith
      exact hfinish h2Z_le (le_trans hZK_le h2Z_le)
    -- Cut lower bound Eq. (8): `L ≤ b`
    have hcut := biregular_twoBlock_cut_lower_bound hQ hB hd₁₀_pos
    set L : ℝ := max 0 (3 * p + 3 * q / 2 - 2)
    have hL_le_b : L ≤ b := hcut
    by_cases hq13 : 1 / 3 ≤ q
    · -- Exceptional Case A (`1/3 ≤ q < 1/2`): contradict `D_val < 2 * Z / H` via Eqs. (8) & (9)!
      by_contra hD_lt
      push Not at hD_lt
      have hb_lt_τ : b < 2 * (p - q) ^ 2 / H + (3 * q - 1) / τ := by
        have h1 : b * τ = D_val + (3 * q - 1) := by linarith [heq4_b]
        have h2 : b * τ < 2 * Z / H + (3 * q - 1) := by linarith
        have h3 : b = (b * τ) / τ := (mul_div_cancel_right₀ b (ne_of_gt hτ_pos)).symm
        rw [h3]
        calc (b * τ) / τ < (2 * Z / H + (3 * q - 1)) / τ := div_lt_div_of_pos_right h2 hτ_pos
          _ = 2 * (p - q) ^ 2 / H + (3 * q - 1) / τ := by
              dsimp only [Z]; have hτ0 : τ ≠ 0 := ne_of_gt hτ_pos; field_simp [hτ0]
      have hHT_pos : 0 < q + p * T := by positivity
      have hdec1 : 2 * (p - q) ^ 2 / H < 2 * (p - q) ^ 2 / (q + p * T) :=
        div_lt_div_of_pos_left (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
          hHT_pos (by dsimp only [H]; have := mul_lt_mul_of_pos_left hT_lt_τ hp_pos; linarith)
      have hdec2 : (3 * q - 1) / τ ≤ (3 * q - 1) / T := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 3 * q - 1 by linarith) with h0 | hpos
        · rw [← h0, zero_div, zero_div]
        · exact le_of_lt (div_lt_div_of_pos_left hpos hT_pos hT_lt_τ)
      set bstar : ℝ := (2 * p - 1) * (p + 2 * q - 1) / (1 - 2 * q)
      have hT_eval : 2 * (p - q) ^ 2 / (q + p * T) + (3 * q - 1) / T = bstar := by
        dsimp only [bstar, T]
        have h1 : p ≠ 0 := ne_of_gt hp_pos
        have h2 : q ≠ 0 := ne_of_gt hq_pos
        have h3 : 2 * p - 1 ≠ 0 := by linarith
        have h4 : 1 - 2 * q ≠ 0 := by linarith
        have h5 : p - q ≠ 0 := by linarith
        have hHT_eq : q + p * (q * (1 - 2 * q) / (p * (2 * p - 1))) = 2 * q * (p - q) / (2 * p - 1) := by
          rw [mul_div_assoc', mul_div_mul_left _ _ h1, eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]
          ring
        rw [hHT_eq]
        field_simp [h1, h2, h3, h4, h5]
        ring
      have hb_lt_star : b < bstar := by linarith
      have hbstar_le_v : bstar ≤ v := by
        dsimp only [bstar, v]
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * q)]
        have hv_pos : 0 < p + 2 * q - 1 := by linarith
        have h2p_le : 2 * p - 1 ≤ 1 - 2 * q := by dsimp only [e, twoBlockE] at he_nn; linarith
        rw [mul_comm (p + 2 * q - 1)]
        exact mul_le_mul_of_nonneg_right h2p_le (le_of_lt hv_pos)
      have hb_lt_v : b < v := lt_of_lt_of_le hb_lt_star hbstar_le_v
      obtain ⟨_, hdiam⟩ := biregular_twoBlock_diam_five_bound hQ hB hd₀₁_pos hd₁₀_pos hp_half hb_lt_v
      exact twoBlock_exceptional_ge_third_false hp_half hq13 hq_half
        (by dsimp only [e, twoBlockE] at he_nn; linarith)
        (le_trans (le_max_right _ _) hL_le_b) hb_lt_star hdiam
    · -- Exceptional Case B (`q < 1/3`): prove `5/9 < p` and apply `bernstein_cubic_nonneg_on_region`!
      push Not at hq13
      have ha_le1 : a ≤ 1 := by
        dsimp only [a, twoBlockA]
        have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
        have hpos : 0 < (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ) := by positivity
        linarith
      exact twoBlock_exceptional_lt_third ha_le1 hb_nn hp_half hq_pos hq13
        (by dsimp only [e, twoBlockE] at he_nn; linarith) hτ_pos heq4_a heq4_b hL_le_b hT_lt_τ

/-- **Complete Two-Block Biregular Closure Theorem (Non-Cayley, Full `[0, 2]` Window + Half-Ratio):**
On EVERY strongly connected finite `QFree(3)` digraph `D` admitting a biregular two-block
partition `V = V₀ ⊔ V₁` (with NO group or Cayley hypothesis) and EVERY positive exact load
`(I + 3 • A) *ᵥ x = 1` and stationary probability `π`:
1. Exact half-ratio bound: `2 * incomingGap D x π ≤ ((∑ v, x v) - 1) * dualLambda π (outMass D x)`;
2. Stationary quadratic criterion: `stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1`;
3. Exact load total bound: `1 ≤ ∑ v, x v`;
4. Full `[0, 2]` power window: for all `0 ≤ β ≤ 2`, `0 ≤ powerScore D x h β` and
   `0 ≤ tiltedScore D x z (fun u => u ^ β)`;
5. All concave-ratio monotone tilts: for every positive nondecreasing `φ` on `(0, ∞)` with
   `u ↦ φ u / u` nonincreasing on `(0, ∞)`, `0 ≤ tiltedScore D x z φ`;
6. Stationary score nonnegativity `0 ≤ stationaryScore D x π` (strictly positive when `p ≠ q`). -/
theorem biregular_twoBlock_halfRatio_and_quadratic_le_one [Fintype V] [DecidableEq V]
    {D : Digraph V} (hSC : D.IsStronglyConnected) (hQ : QFree D 3)
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v) (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v : V, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    (2 * incomingGap D x π ≤ ((∑ v : V, x v) - 1) * dualLambda π (outMass D x)) ∧
    (stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1) ∧
    (1 ≤ ∑ v : V, x v) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x (normPotential π x (outMass D x)) β ∧
      0 ≤ tiltedScore D x (dualPotential π x (outMass D x)) (fun u => u ^ β)) ∧
    (∀ φ : ℝ → ℝ, (∀ u > 0, 0 < φ u) →
      MonotoneOn φ (Set.Ioi 0) →
      AntitoneOn (fun u => φ u / u) (Set.Ioi 0) →
      0 ≤ tiltedScore D x (dualPotential π x (outMass D x)) φ) ∧
    (0 ≤ stationaryScore D x π ∧
      (twoBlockP V₁ d₀₁ ≠ twoBlockQ V₀ d₁₀ → 0 < stationaryScore D x π)) := by
  have hhalf_C : 2 * incomingGap D x π ≤ ((∑ v : V, x v) - 1) * dualLambda π (outMass D x) ∧
      stationaryQuad D 3 (dualProb π (outMass D x)) ≤ 1 := by
    rcases le_total (twoBlockQ V₀ d₁₀) (twoBlockP V₁ d₀₁) with hle | hle
    · exact biregular_twoBlock_halfRatio_of_le hSC hQ hB hle hx hload hπ_pos hπ_sum hPπ
    · exact biregular_twoBlock_halfRatio_of_le hSC hQ hB.symm hle hx hload hπ_pos hπ_sum hPπ
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  obtain ⟨hσ, hφ, hβ, _⟩ := quadratic_le_one_implies_monotone_tilts_and_power_window
    hB.card_ge_two hSC hOr hx hload hπ_pos hPπ hhalf_C.2
  obtain ⟨hS_nn, hS_strict, _⟩ :=
    biregular_twoBlock_stationary_score_nonneg hSC hQ hB hx hload hπ_pos hπ_sum hPπ
  have hφ' : ∀ φ : ℝ → ℝ, (∀ u > 0, 0 < φ u) →
      MonotoneOn φ (Set.Ioi 0) →
      AntitoneOn (fun u => φ u / u) (Set.Ioi 0) →
      0 ≤ tiltedScore D x (dualPotential π x (outMass D x)) φ :=
    fun φ hpos hmono hanti =>
      hφ φ hpos (fun u v hu huv => hmono hu (lt_of_lt_of_le hu huv) huv)
        (fun u v hu huv => hanti hu (lt_of_lt_of_le hu huv) huv)
  exact ⟨hhalf_C.1, hhalf_C.2, hσ, hβ, hφ', ⟨hS_nn, hS_strict⟩⟩

end Pillar4BiregularTwoBlock

/-! ## Section 5: Convergent Stationary Chain (`L^r → m`), Exact Schur Trace on Separators, & Minimal-Support Quadratic Gap -/

section Pillar5ConvergentChainAndSchurTrace

variable {V : Type*}

/-- **Primitivity of the Second Markov Chain `L = (I + q • A) diag(x)`:**
For any strongly connected finite digraph `D` on `|V| ≥ 2` vertices, any real `q > 0`, and any
positive vector `x > 0` satisfying `(I + q • A) *ᵥ x = 1`, the lazy chain `L = secondMarkov D q x`
has strictly positive diagonal `L i i = x i > 0` and satisfies `0 < (L ^ (|V| - 1)) i j` for all
`i, j`, so `L` is primitive (even when `D` is periodic!). -/
theorem secondMarkov_isPrimitive [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℝ} (hq : 0 < q) {x : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1) :
    let L := secondMarkov D q x
    IsPrimitive L ∧ IsPos (L ^ (Fintype.card V - 1)) := by
  dsimp only
  let L := secondMarkov D q x
  have hL_nn : IsNonneg L := (secondMarkov_stochastic hq hx hload).1
  have hL_diag : ∀ i : V, 0 < L i i := fun i => by
    simp only [L, secondMarkov, Matrix.mul_diagonal, loadMatrix_apply, ↓reduceIte,
      D.loopless i, mul_zero, add_zero, one_mul]
    exact hx i
  have hL_adj : ∀ i j : V, D.adj i j → 0 < L i j := fun i j hij => by
    have hne : i ≠ j := fun h => D.loopless i (h ▸ hij)
    simp only [L, secondMarkov, Matrix.mul_diagonal, loadMatrix_apply, hne, hij, ↓reduceIte,
      zero_add, mul_one]
    exact mul_pos hq (hx j)
  have hpos_pow : IsPos (L ^ (Fintype.card V - 1)) := by
    intro i j
    rw [pow_apply_pos_iff_exists_walk hL_nn]
    obtain ⟨p, hp_ne, hp_nd, hp_walk, hp_head, hp_last⟩ :=
      (DirectedConnectivity.reaches_iff_exists_dirPath (D := D)).1 (hSC i j)
    have hp_len_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp_ne
    have hp_len_le : p.length ≤ Fintype.card V := by
      have hsub : p.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [List.toFinset_card_of_nodup hp_nd] at hsub
    let m : ℕ := Fintype.card V - 1
    let w : Fin (m + 1) → V := fun t =>
      if h : t.val < p.length then p[t.val]'h else j
    have hw0 : w 0 = i := by
      dsimp only [w]
      have h0 : 0 < p.length := hp_len_pos
      simp only [Fin.val_zero, h0, ↓reduceDIte]
      rw [← hp_head]
      exact (List.head_eq_getElem hp_ne).symm
    have hwlast : w (Fin.last m) = j := by
      dsimp only [w]
      by_cases hlt : m < p.length
      · simp only [Fin.val_last, hlt, ↓reduceDIte]
        have heq : m = p.length - 1 := by omega
        rw [← hp_last, List.getLast_eq_getElem hp_ne]
        congr 1
      · simp [Fin.val_last, hlt]
    have hstep_adj : ∀ k : ℕ, (hk : k + 1 < p.length) → D.adj (p[k]'(by omega)) (p[k + 1]'hk) := by
      clear hp_head hp_last hp_nd hp_len_pos hp_len_le hw0 hwlast w m hp_ne
      induction p with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        cases rest with
        | nil => intro k hk; simp at hk
        | cons b tail =>
          intro k hk
          cases k with
          | zero => exact hp_walk.1
          | succ k' => exact ih hp_walk.2 k' (by simpa using hk)
    refine ⟨w, hw0, hwlast, fun t => ?_⟩
    dsimp only [w]
    by_cases h1 : t.val + 1 < p.length
    · have h0 : t.val < p.length := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      exact hL_adj _ _ (hstep_adj t.val h1)
    · by_cases h0 : t.val < p.length
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        have hlast_idx : t.val = p.length - 1 := by omega
        have heq : p[t.val]'h0 = j := by
          rw [← hp_last, List.getLast_eq_getElem hp_ne]
          congr 1
        rw [heq]
        exact hL_diag j
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        exact hL_diag j
  exact ⟨⟨hL_nn, Fintype.card V - 1, by omega, hpos_pow⟩, hpos_pow⟩

/-- **Convergent Stationary Chain (`L^r → m`):**
For every strongly connected finite digraph `D` (`|V| ≥ 2`), every real `q > 0`, positive
`x > 0` satisfying `(I + q • A) *ᵥ x = 1`, and positive stationary probability `π` of
`weightBiasedMarkov D x`, the lazy chain `L = secondMarkov D q x` has Perron root `1` and its
powers converge entrywise to the dual stationary distribution `m = dualProb π (outMass D x)`:
`(L ^ r) i j → m j` as `r → ∞`, with NO girth or integrality hypothesis on `q`. -/
theorem secondMarkov_pow_tendsto [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℝ} (hq : 0 < q) {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let L := secondMarkov D q x
    let m := dualProb π (outMass D x)
    perronRoot L = 1 ∧
    ∀ i j : V, Filter.Tendsto (fun r : ℕ => (L ^ r) i j) Filter.atTop (nhds (m j)) := by
  dsimp only
  let L := secondMarkov D q x
  let m := dualProb π (outMass D x)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < outMass D x i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  obtain ⟨hL_nn, hL1⟩ := secondMarkov_stochastic hq hx hload
  have hL_prim : IsPrimitive L := (secondMarkov_isPrimitive hcard hSC hq hx hload).1
  have hρ1 : perronRoot L = 1 :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hL_nn (fun _ => zero_lt_one)
      (by simpa using hL1)).symm
  have hLm : Lᵀ *ᵥ m = perronRoot L • m := by
    rw [hρ1, one_smul]
    exact secondMarkov_stationary hx hO hload hπ_pos hPπ
  have hLv : L *ᵥ (fun _ => (1 : ℝ)) = perronRoot L • (fun _ => (1 : ℝ)) := by
    rw [hρ1, one_smul]; exact hL1
  refine ⟨hρ1, fun i j => ?_⟩
  have ht := perron_frobenius_primitive_power_converges hL_prim (fun _ => zero_lt_one) hm_pos
    hLv hLm i j
  have hdot : m ⬝ᵥ (fun _ => (1 : ℝ)) = 1 := by
    simp only [dotProduct, mul_one]; exact hm_sum
  simpa only [hρ1, inv_one, one_smul, one_mul, hdot, div_one] using ht

/-- **Exact Schur Trace Chain `T_S` on a Retained Subset `S ⊆ V`:**
`T_S = L_{S,S} + L_{S,Sᶜ} (I - L_{Sᶜ,Sᶜ})⁻¹ L_{Sᶜ,S}`. -/
noncomputable def schurTraceChain [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (S : Finset V) :
    Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ :=
  SignedSupport.principalSub L S +
    SchurMonotonicity.blockSub L S Sᶜ *
      (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ *
      SchurMonotonicity.blockSub L Sᶜ S

/-- Exact identity relating the Schur trace chain `T_S` and the Schur complement of `I - L`:
`I - T_S = schurComp (I - L) S`. -/
lemma one_sub_schurTraceChain_eq_schurComp [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (S : Finset V) :
    (1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - schurTraceChain L S =
      SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - L) S := by
  have hA : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) S =
      (1 : Matrix {x : V // x ∈ S} {x : V // x ∈ S} ℝ) - SignedSupport.principalSub L S := by
    ext i j
    simp only [SignedSupport.principalSub_apply, Matrix.sub_apply, Matrix.one_apply, Subtype.ext_iff]
  have hB : SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - L) S Sᶜ =
      -SchurMonotonicity.blockSub L S Sᶜ := by
    ext i j
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.mp j.2) (h ▸ i.2)
    simp [SchurMonotonicity.blockSub_apply, hne]
  have hC : SchurMonotonicity.blockSub ((1 : Matrix V V ℝ) - L) Sᶜ S =
      -SchurMonotonicity.blockSub L Sᶜ S := by
    ext i j
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.mp i.2) (h.symm ▸ j.2)
    simp [SchurMonotonicity.blockSub_apply, hne]
  unfold schurTraceChain SchurMonotonicity.schurComp
  rw [hA, hB, hC]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  ring

private lemma schurComp_transpose_eq [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) :
    (SchurMonotonicity.schurComp M S)ᵀ = SchurMonotonicity.schurComp Mᵀ S := by
  unfold SchurMonotonicity.schurComp
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hA : (SignedSupport.principalSub M S)ᵀ = SignedSupport.principalSub Mᵀ S := by ext i j; rfl
  have hD : (SignedSupport.principalSub M Sᶜ)ᵀ = SignedSupport.principalSub Mᵀ Sᶜ := by ext i j; rfl
  have hB : (SchurMonotonicity.blockSub M S Sᶜ)ᵀ = SchurMonotonicity.blockSub Mᵀ Sᶜ S := by ext i j; rfl
  have hC : (SchurMonotonicity.blockSub M Sᶜ S)ᵀ = SchurMonotonicity.blockSub Mᵀ S Sᶜ := by ext i j; rfl
  rw [hA, hD, hB, hC, Matrix.mul_assoc]

/-- **Invertibility & Nonnegative Inverse of Eliminated Block `I - L_{Sᶜ, Sᶜ}`:**
For ANY irreducible nonnegative row-stochastic matrix `L` and ANY nonempty retained subset
`S : Finset V`, the eliminated complement block `I - L_{Sᶜ, Sᶜ}` is a nonsingular `M`-matrix
(`IsInvNonneg (principalSub (1 - L) Sᶜ)`). -/
theorem isInvNonneg_one_sub_principalSub_compl [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hIrr : IsIrreducible L)
    (hL1 : L *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {S : Finset V} (hSne : S.Nonempty) :
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) := by
  let Q : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ := SignedSupport.principalSub L Sᶜ
  let M : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ :=
    SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ
  have hM_eq : M = (1 : Matrix _ _ ℝ) - Q := by
    ext i j
    simp only [M, Q, SignedSupport.principalSub_apply, Matrix.sub_apply, Matrix.one_apply, Subtype.ext_iff]
  have hQ_nn : IsNonneg Q := fun i j => hIrr.1 i.1 j.1
  have hZ : SchurMonotonicity.IsZMatrix M := by
    intro i j hij
    rw [hM_eq]
    simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, zero_sub]
    linarith [hQ_nn i j]
  have hQ1_le : ∀ i : {x : V // x ∈ Sᶜ}, (Q *ᵥ (fun _ => (1 : ℝ))) i ≤ 1 := fun i => by
    have hrow := congrFun hL1 i.1
    simp only [Matrix.mulVec, dotProduct, mul_one, Q, SignedSupport.principalSub_apply] at hrow ⊢
    rw [Finset.univ_eq_attach, Finset.sum_attach Sᶜ (fun j => L i.1 j)]
    calc ∑ j ∈ Sᶜ, L i.1 j ≤ ∑ j : V, L i.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hIrr.1 i.1 j)
      _ = 1 := hrow
  have hQ_pow_le1 : ∀ k : ℕ, ∀ i : {x : V // x ∈ Sᶜ}, ((Q ^ k) *ᵥ (fun _ => (1 : ℝ))) i ≤ 1 := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hQ_nn.mulVec_mono ih i).trans (hQ1_le i)
  have hQ_pow_antitone : ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ →
      ∀ i : {x : V // x ∈ Sᶜ}, ((Q ^ k₂) *ᵥ (fun _ => (1 : ℝ))) i ≤
        ((Q ^ k₁) *ᵥ (fun _ => (1 : ℝ))) i := by
    intro k₁ k₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    intro i
    rw [pow_add, ← Matrix.mulVec_mulVec]
    have hpow_nn : IsNonneg (Q ^ k₁) := hQ_nn.pow k₁
    exact hpow_nn.mulVec_mono (hQ_pow_le1 d) i
  have hQ_hit_lt1 : ∀ (k : ℕ) (w : Fin (k + 1) → V),
      (∀ t : Fin k, 0 < L (w t.castSucc) (w t.succ)) →
      w (Fin.last k) ∈ S →
      ∀ (hi : w 0 ∈ Sᶜ), ((Q ^ k) *ᵥ (fun _ => (1 : ℝ))) ⟨w 0, hi⟩ < 1 := by
    intro k
    induction k with
    | zero =>
      intro w _ hlast hi
      exact ((Finset.mem_compl.mp hi) hlast).elim
    | succ k ih =>
      intro w hsteps hlast hi
      have h01 : 0 < L (w 0) (w (0 : Fin (k + 1)).succ) := hsteps 0
      by_cases hnext : w (0 : Fin (k + 1)).succ ∈ S
      · have h1_lt : (Q *ᵥ (fun _ => (1 : ℝ))) ⟨w 0, hi⟩ < 1 := by
          have hrow := congrFun hL1 (w 0)
          simp only [Matrix.mulVec, dotProduct, mul_one, Q, SignedSupport.principalSub_apply] at hrow ⊢
          rw [Finset.univ_eq_attach, Finset.sum_attach Sᶜ (fun j => L (w 0) j)]
          have hsplit := Finset.sum_add_sum_compl S (fun j => L (w 0) j)
          have hS_pos : 0 < ∑ j ∈ S, L (w 0) j :=
            lt_of_lt_of_le h01 (Finset.single_le_sum (fun j _ => hIrr.1 (w 0) j) hnext)
          linarith
        exact lt_of_le_of_lt (hQ_pow_antitone 1 (k + 1) (by omega) ⟨w 0, hi⟩) (by simpa using h1_lt)
      · have hnext_c : w (0 : Fin (k + 1)).succ ∈ Sᶜ := Finset.mem_compl.mpr hnext
        let w' : Fin (k + 1) → V := fun t => w t.succ
        have hw'_steps : ∀ t : Fin k, 0 < L (w' t.castSucc) (w' t.succ) := fun t => by
          have h1 : t.succ.castSucc = t.castSucc.succ := by ext; simp
          have h2 : w' t.castSucc = w t.succ.castSucc := by dsimp only [w']; rw [h1]
          rw [h2]
          exact hsteps t.succ
        have hw'_last : w' (Fin.last k) ∈ S := hlast
        have hlt_tail : ((Q ^ k) *ᵥ (fun _ => (1 : ℝ))) ⟨w' 0, hnext_c⟩ < 1 :=
          ih w' hw'_steps hw'_last hnext_c
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have hsum_lt : (Q *ᵥ ((Q ^ k) *ᵥ (fun _ => (1 : ℝ)))) ⟨w 0, hi⟩ <
            (Q *ᵥ (fun _ => (1 : ℝ))) ⟨w 0, hi⟩ := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_lt_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hQ_pow_le1 k j) (hQ_nn _ j)) ?_
          refine ⟨⟨w' 0, hnext_c⟩, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_left hlt_tail h01
        exact lt_of_lt_of_le hsum_lt (hQ1_le ⟨w 0, hi⟩)
  -- For every `i ∈ Sᶜ`, extract a positive walk length `k i ≥ 1` hitting `S`
  obtain ⟨s₀, hs₀⟩ := hSne
  have hex_k : ∀ i : {x : V // x ∈ Sᶜ}, ∃ k : ℕ, 1 ≤ k ∧
      ((Q ^ k) *ᵥ (fun _ => (1 : ℝ))) i < 1 := fun i => by
    obtain ⟨k, hk1, hpos⟩ := hIrr.2 i.1 s₀
    obtain ⟨w, hw0, hwlast, hsteps⟩ := (pow_apply_pos_iff_exists_walk hIrr.1 k i.1 s₀).1 hpos
    refine ⟨k, hk1, ?_⟩
    have hi_eq : (⟨w 0, hw0.symm ▸ i.2⟩ : {x : V // x ∈ Sᶜ}) = i := Subtype.ext hw0
    have hlt := hQ_hit_lt1 k w hsteps (hwlast.symm ▸ hs₀) (hw0.symm ▸ i.2)
    rwa [hi_eq] at hlt
  choose k_of hk_ge1 hk_lt using hex_k
  let K : ℕ := max 1 (Finset.univ.sup k_of)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hQK_lt1 : ∀ i : {x : V // x ∈ Sᶜ}, ((Q ^ K) *ᵥ (fun _ => (1 : ℝ))) i < 1 := fun i =>
    lt_of_le_of_lt (hQ_pow_antitone (k_of i) K
      (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)) i) (hk_lt i)
  -- Positive strict-semipositivity witness `y = ∑ r < K, Q^r *ᵥ 1`
  let y : {x : V // x ∈ Sᶜ} → ℝ := fun i => ∑ r ∈ Finset.range K, ((Q ^ r) *ᵥ (fun _ => (1 : ℝ))) i
  have hy_pos : ∀ i : {x : V // x ∈ Sᶜ}, 0 < y i := fun i => by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ y i := by
      have hterm : ((Q ^ 0) *ᵥ (fun _ => (1 : ℝ))) i = 1 := by simp
      rw [← hterm]
      exact Finset.single_le_sum
        (fun r _ => (hQ_nn.pow r).mulVec_nonneg (fun _ => zero_le_one) i) h0
    linarith
  have hMy_pos : ∀ i : {x : V // x ∈ Sᶜ}, 0 < (M *ᵥ y) i := fun i => by
    have htel : (M *ᵥ y) i = 1 - ((Q ^ K) *ᵥ (fun _ => (1 : ℝ))) i := by
      rw [hM_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply]
      have hQy : (Q *ᵥ y) i = ∑ r ∈ Finset.range K, ((Q ^ (r + 1)) *ᵥ (fun _ => (1 : ℝ))) i := by
        change ∑ j : {x : V // x ∈ Sᶜ}, Q i j * (∑ r ∈ Finset.range K, ((Q ^ r) *ᵥ (fun _ => (1 : ℝ))) j) = _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hstep : (Q *ᵥ ((Q ^ r) *ᵥ (fun _ => (1 : ℝ)))) i = ((Q ^ (r + 1)) *ᵥ (fun _ => (1 : ℝ))) i := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        exact hstep
      rw [hQy]
      dsimp only [y]
      have hsum : ∀ n : ℕ,
          (∑ r ∈ Finset.range n, ((Q ^ r) *ᵥ (fun _ => (1 : ℝ))) i) -
          (∑ r ∈ Finset.range n, ((Q ^ (r + 1)) *ᵥ (fun _ => (1 : ℝ))) i) =
          1 - ((Q ^ n) *ᵥ (fun _ => (1 : ℝ))) i := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linarith
      exact hsum K
    rw [htel]
    linarith [hQK_lt1 i]
  exact (SchurMonotonicity.fiedler_ptak_m_matrix_equivalences hZ).1.mpr ⟨y, hy_pos, hMy_pos⟩

/-- **Exact Markov Schur-Trace Theorem (Stochasticity, Stationary Reduction, & Tower Property):**
For ANY irreducible nonnegative row-stochastic matrix `L`, positive left stationary probability
`m` (`Lᵀ *ᵥ m = m`, `∑ m = 1`, `m > 0`), and ANY nonempty retained subset `S : Finset V`:
1. `I - L_{Sᶜ, Sᶜ}` is invertible with nonnegative inverse;
2. `T_S = schurTraceChain L S` is entrywise nonnegative and row-stochastic (`T_S *ᵥ 1 = 1`);
3. The restricted probability `m_S i = m i / m(S)` is strictly positive, normalized, and stationary
   for `T_S` (`T_Sᵀ *ᵥ m_S = m_S`);
4. **Exact Tower / Quotient Property:** for any nonempty `K ⊆ S`, tracing `T_S` down to `K`
   produces `T_K` verbatim (via `SchurMonotonicity.crabtree_haynsworth_quotient`). -/
theorem schurTraceChain_stochastic_and_stationary [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hIrr : IsIrreducible L)
    (hL1 : L *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {m : V → ℝ} (hm_pos : ∀ i : V, 0 < m i) (hLm : Lᵀ *ᵥ m = m)
    {S : Finset V} (hSne : S.Nonempty) :
    let T_S := schurTraceChain L S
    let m_S : {x : V // x ∈ S} → ℝ := fun i => m i.1 / mass m S
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) ∧
    IsNonneg T_S ∧
    T_S *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
    (∀ i, 0 < m_S i) ∧
    (∑ i : {x : V // x ∈ S}, m_S i = 1) ∧
    T_Sᵀ *ᵥ m_S = m_S ∧
    (∀ (K : Finset V) (_hKne : K.Nonempty) (hKS : K ⊆ S),
      schurTraceChain T_S (SchurMonotonicity.nestedSub K S) =
        (schurTraceChain L K).submatrix
          (SchurMonotonicity.nestedSubEquiv hKS) (SchurMonotonicity.nestedSubEquiv hKS)) := by
  dsimp only
  let T_S := schurTraceChain L S
  let m_S : {x : V // x ∈ S} → ℝ := fun i => m i.1 / mass m S
  have hInv : SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) :=
    isInvNonneg_one_sub_principalSub_compl hIrr hL1 hSne
  have hT_nn : IsNonneg T_S := by
    intro i j
    unfold T_S schurTraceChain
    refine add_nonneg (hIrr.1 i.1 j.1) ?_
    simp only [Matrix.mul_apply, SchurMonotonicity.blockSub_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (Finset.sum_nonneg fun l _ => mul_nonneg (hIrr.1 i.1 l.1) (hInv.2 l k))
      (hIrr.1 k.1 j.1)
  have hT1 : T_S *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) := by
    have hQ1 : ((1 : Matrix V V ℝ) - L) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext i
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
      rw [congrFun hL1 i, sub_self]
    have helim := SchurMonotonicity.schurComp_mulVec_elimination ((1 : Matrix V V ℝ) - L) S hInv.1
      (fun _ => (1 : ℝ))
    have hzero : SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - L) S *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      rw [helim, hQ1]
      ext i
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_zero,
        Finset.sum_const_zero, sub_self]
    rw [← one_sub_schurTraceChain_eq_schurComp, Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
    ext i
    have hi := congrFun hzero i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi
    linarith
  have hmass_pos : 0 < mass m S := Finset.sum_pos (fun u _ => hm_pos u) hSne
  have hmS_pos : ∀ i, 0 < m_S i := fun i => div_pos (hm_pos i.1) hmass_pos
  have hmS_sum : ∑ i : {x : V // x ∈ S}, m_S i = 1 := by
    dsimp only [m_S]
    rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach S m]
    exact div_self (ne_of_gt hmass_pos)
  have hTm : T_Sᵀ *ᵥ m_S = m_S := by
    have hQtm : ((1 : Matrix V V ℝ) - L)ᵀ *ᵥ m = 0 := by
      ext i
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.zero_apply]
      rw [congrFun hLm i, sub_self]
    have hInvT : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L)ᵀ Sᶜ).det := by
      have hEq : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L)ᵀ Sᶜ =
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)ᵀ := by ext i j; rfl
      rw [hEq, Matrix.det_transpose]
      exact hInv.1
    have helim := SchurMonotonicity.schurComp_mulVec_elimination ((1 : Matrix V V ℝ) - L)ᵀ S hInvT m
    have hzero : (SchurMonotonicity.schurComp ((1 : Matrix V V ℝ) - L) S)ᵀ *ᵥ (fun i => m i.1) = 0 := by
      rw [schurComp_transpose_eq, helim, hQtm]
      ext i
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_zero,
        Finset.sum_const_zero, sub_self]
    rw [← one_sub_schurTraceChain_eq_schurComp, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
    have hTm_raw : T_Sᵀ *ᵥ (fun i => m i.1) = fun i => m i.1 := by
      ext i
      have hi := congrFun hzero i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi
      linarith
    have hmS_eq : m_S = (mass m S)⁻¹ • (fun i : {x : V // x ∈ S} => m i.1) := by
      ext i; simp [m_S, div_eq_inv_mul]
    rw [hmS_eq, Matrix.mulVec_smul, hTm_raw]
  refine ⟨hInv, hT_nn, hT1, hmS_pos, hmS_sum, hTm, ?_⟩
  intro K hKne hKS
  have hInvK := isInvNonneg_one_sub_principalSub_compl hIrr hL1 hKne
  have hQuot := (SchurMonotonicity.crabtree_haynsworth_quotient ((1 : Matrix V V ℝ) - L) hKS
    hInv.1 hInvK.1).2
  rw [← one_sub_schurTraceChain_eq_schurComp L S,
    ← one_sub_schurTraceChain_eq_schurComp T_S (SchurMonotonicity.nestedSub K S),
    ← one_sub_schurTraceChain_eq_schurComp L K] at hQuot
  ext i j
  have hij := congrFun (congrFun hQuot i) j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
    (SchurMonotonicity.nestedSubEquiv hKS).injective.eq_iff] at hij ⊢
  linarith

/-- **Exact Branch-Additive Separator Decomposition for `schurTraceChain`:**
If `S : Finset V` is nonempty and its complement splits as `Sᶜ = A ⊔ B` with ZERO direct
transitions between `A` and `B` (`∀ a ∈ A, ∀ b ∈ B, L a b = 0 ∧ L b a = 0`), then the excursion
inverse `(I - L_{Sᶜ, Sᶜ})⁻¹` is block-diagonal across `A` and `B`, so the trace chain decomposes
additively branch-by-branch:
`T_S = L_{S,S} + L_{S,A} (I - L_{A,A})⁻¹ L_{A,S} + L_{S,B} (I - L_{B,B})⁻¹ L_{B,S}`. -/
theorem schurTraceChain_separator_decomp [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hIrr : IsIrreducible L)
    (hL1 : L *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {S A B : Finset V} (hSne : S.Nonempty)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Sᶜ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, L a b = 0 ∧ L b a = 0) :
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A) ∧
    SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B) ∧
    schurTraceChain L S =
      SignedSupport.principalSub L S +
        SchurMonotonicity.blockSub L S A *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
          SchurMonotonicity.blockSub L A S +
        SchurMonotonicity.blockSub L S B *
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
          SchurMonotonicity.blockSub L B S := by
  have hInvSc := isInvNonneg_one_sub_principalSub_compl hIrr hL1 hSne
  have hAsub : A ⊆ Sᶜ := hcov ▸ Finset.subset_union_left
  have hBsub : B ⊆ Sᶜ := hcov ▸ Finset.subset_union_right
  have hZSc : SchurMonotonicity.IsZMatrix (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) := by
    intro i j hij
    simp only [SignedSupport.principalSub_apply, Matrix.sub_apply, Matrix.one_apply]
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp only [hne, ↓reduceIte, zero_sub]
    linarith [hIrr.1 i.1 j.1]
  have hInvSub : ∀ (U : Finset V), U ⊆ Sᶜ →
      SchurMonotonicity.IsInvNonneg (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) U) := by
    intro U hU
    by_cases hUne : U.Nonempty
    · let US : Finset {x : V // x ∈ Sᶜ} := SchurMonotonicity.nestedSub U Sᶜ
      have hUSne : US.Nonempty := by
        obtain ⟨u, hu⟩ := hUne
        exact ⟨⟨u, hU hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hInvUS := (SchurMonotonicity.fiedler_ptak_m_matrix_equivalences hZSc).2.2.1.mp hInvSc US hUSne
      let eU := SchurMonotonicity.nestedSubEquiv hU
      have hmat : SignedSupport.principalSub
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) US =
          (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) U).submatrix eU eU := by
        ext i j; rfl
      rw [hmat] at hInvUS
      have hdetU : IsUnit (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) U).det := by
        have h1 := hInvUS.1
        rwa [Matrix.det_submatrix_equiv_self] at h1
      refine ⟨hdetU, fun i j => ?_⟩
      have hinv := hInvUS.2 (eU.symm i) (eU.symm j)
      have hsubinv : ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) U).submatrix eU eU)⁻¹ =
          ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) U)⁻¹).submatrix eU eU :=
        SchurMonotonicity.inv_submatrix_equiv _ eU
      rw [hsubinv, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hinv
      exact hinv
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      have : IsEmpty {x : V // x ∈ (∅ : Finset V)} := ⟨fun x => (Finset.notMem_empty x.1 x.2)⟩
      refine ⟨by rw [Matrix.det_isEmpty]; exact isUnit_one, fun i => (IsEmpty.false i).elim⟩
  have hInvA := hInvSub A hAsub
  have hInvB := hInvSub B hBsub
  let invA := (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹
  let invB := (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹
  -- Explicit block-diagonal inverse `R` on `Sᶜ = A ⊔ B`
  let R : Matrix {x : V // x ∈ Sᶜ} {x : V // x ∈ Sᶜ} ℝ := fun i j =>
    if hiA : i.1 ∈ A then
      if hjA : j.1 ∈ A then invA ⟨i.1, hiA⟩ ⟨j.1, hjA⟩ else 0
    else if hiB : i.1 ∈ B then
      if hjB : j.1 ∈ B then invB ⟨i.1, hiB⟩ ⟨j.1, hjB⟩ else 0
    else 0
  -- Equivalence `{x // x ∈ A} ⊕ {x // x ∈ B} ≃ {x // x ∈ Sᶜ}` for clean sum splitting
  have hSc_mem : ∀ x : {x : V // x ∈ Sᶜ}, x.1 ∈ A ∨ x.1 ∈ B := fun x =>
    Finset.mem_union.mp (hcov.symm ▸ x.2)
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
      right_inv := fun x => by
        by_cases hA : x.1 ∈ A <;> simp [hA] }
  have hsum_Sc : ∀ f : {x : V // x ∈ Sᶜ} → ℝ,
      ∑ x : {x : V // x ∈ Sᶜ}, f x =
        (∑ a : {x : V // x ∈ A}, f ⟨a.1, hAsub a.2⟩) +
        (∑ b : {x : V // x ∈ B}, f ⟨b.1, hBsub b.2⟩) := fun f => by
    rw [← Equiv.sum_comp eAB f, Fintype.sum_sum_type]
    rfl
  have hMR : SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ * R = 1 := by
    ext i j
    simp only [Matrix.mul_apply, SignedSupport.principalSub_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [hsum_Sc]
    rcases hSc_mem i with hiA | hiB
    · have hiNotB : i.1 ∉ B := Finset.disjoint_left.mp hdisj hiA
      have hBzero : ∑ b : {x : V // x ∈ B}, ((1 : Matrix V V ℝ) - L) i.1 b.1 *
          R ⟨b.1, hBsub b.2⟩ j = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hib : i.1 ≠ b.1 := fun h => hiNotB (h ▸ b.2)
        simp [Matrix.sub_apply, hib, (hno i.1 hiA b.1 b.2).1]
      rw [hBzero, add_zero]
      rcases hSc_mem j with hjA | hjB
      · have hAeq : ∑ a : {x : V // x ∈ A}, ((1 : Matrix V V ℝ) - L) i.1 a.1 *
            R ⟨a.1, hAsub a.2⟩ j =
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A * invA) ⟨i.1, hiA⟩ ⟨j.1, hjA⟩ := by
          simp only [Matrix.mul_apply, SignedSupport.principalSub_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [R, a.2, hjA]
        rw [hAeq, Matrix.mul_nonsing_inv _ hInvA.1]
        simp only [Matrix.one_apply, Subtype.mk.injEq]
      · have hjNotA : j.1 ∉ A := Finset.disjoint_right.mp hdisj hjB
        have hij : i.1 ≠ j.1 := fun h => hjNotA (h ▸ hiA)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [R, a.2, hjNotA]
    · have hiNotA : i.1 ∉ A := Finset.disjoint_right.mp hdisj hiB
      have hAzero : ∑ a : {x : V // x ∈ A}, ((1 : Matrix V V ℝ) - L) i.1 a.1 *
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
      · have hBeq : ∑ b : {x : V // x ∈ B}, ((1 : Matrix V V ℝ) - L) i.1 b.1 *
            R ⟨b.1, hBsub b.2⟩ j =
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B * invB) ⟨i.1, hiB⟩ ⟨j.1, hjB⟩ := by
          simp only [Matrix.mul_apply, SignedSupport.principalSub_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
          simp [R, hbNotA, b.2, hjB]
        rw [hBeq, Matrix.mul_nonsing_inv _ hInvB.1]
        simp only [Matrix.one_apply, Subtype.mk.injEq]
  have hinv_eq : (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ = R := by
    calc (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹
        = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ * R) := by rw [hMR]
      _ = ((SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ)⁻¹ *
            SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) Sᶜ) * R := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R := by rw [Matrix.nonsing_inv_mul _ hInvSc.1]
      _ = R := Matrix.one_mul R
  refine ⟨hInvA, hInvB, ?_⟩
  ext i j
  unfold schurTraceChain
  rw [hinv_eq]
  simp only [Matrix.add_apply, Matrix.mul_apply, SchurMonotonicity.blockSub_apply,
    SignedSupport.principalSub_apply]
  rw [add_assoc]
  congr 1
  rw [hsum_Sc]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [hsum_Sc]
    have hB0 : ∑ b : {x : V // x ∈ B}, L i.1 b.1 * R ⟨b.1, hBsub b.2⟩ ⟨a.1, hAsub a.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
      have haNotB : a.1 ∉ B := Finset.disjoint_left.mp hdisj a.2
      simp [R, hbNotA, b.2, haNotB]
    rw [hB0, add_zero]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp [R, a'.2, a.2, invA]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [hsum_Sc]
    have hA0 : ∑ a : {x : V // x ∈ A}, L i.1 a.1 * R ⟨a.1, hAsub a.2⟩ ⟨b.1, hBsub b.2⟩ = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hbNotA : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
      simp [R, a.2, hbNotA]
    rw [hA0, zero_add]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have hb'NotA : b'.1 ∉ A := Finset.disjoint_right.mp hdisj b'.2
    simp [R, hb'NotA, b'.2, b.2, invB]

/-- **Second-Chain Separator Instantiation (General `S`, `1`-Cut, and `2`-Cut):**
Specializes `schurTraceChain_stochastic_and_stationary` and `schurTraceChain_separator_decomp` to
`L = secondMarkov D q x`, yielding exact branch-additive excursion decompositions across any
`DirectedConnectivity.IsOneCut` and `DirectedConnectivity.IsTwoCut`. -/
theorem secondMarkov_schurTrace_on_separators [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℝ} (hq : 0 < q) {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : loadMatrix D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let L := secondMarkov D q x
    let m := dualProb π (outMass D x)
    (∀ (S : Finset V), S.Nonempty →
      let T_S := schurTraceChain L S
      let m_S : {u : V // u ∈ S} → ℝ := fun u => m u.1 / mass m S
      IsNonneg T_S ∧
      T_S *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
      T_Sᵀ *ᵥ m_S = m_S ∧
      ∀ (K : Finset V) (_hKne : K.Nonempty) (hKS : K ⊆ S),
        schurTraceChain T_S (SchurMonotonicity.nestedSub K S) =
          (schurTraceChain L K).submatrix
            (SchurMonotonicity.nestedSubEquiv hKS) (SchurMonotonicity.nestedSubEquiv hKS)) ∧
    (∀ {c : V} {A B : Finset V}, DirectedConnectivity.IsOneCut D c A B →
      schurTraceChain L ({c} : Finset V) =
        SignedSupport.principalSub L ({c} : Finset V) +
          SchurMonotonicity.blockSub L ({c} : Finset V) A *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
            SchurMonotonicity.blockSub L A ({c} : Finset V) +
          SchurMonotonicity.blockSub L ({c} : Finset V) B *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
            SchurMonotonicity.blockSub L B ({c} : Finset V)) ∧
    (∀ {a b : V} {A B : Finset V}, DirectedConnectivity.IsTwoCut D a b A B →
      schurTraceChain L ({a, b} : Finset V) =
        SignedSupport.principalSub L ({a, b} : Finset V) +
          SchurMonotonicity.blockSub L ({a, b} : Finset V) A *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
            SchurMonotonicity.blockSub L A ({a, b} : Finset V) +
          SchurMonotonicity.blockSub L ({a, b} : Finset V) B *
            (SignedSupport.principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
            SchurMonotonicity.blockSub L B ({a, b} : Finset V)) := by
  dsimp only
  let L := secondMarkov D q x
  let m := dualProb π (outMass D x)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i, 0 < outMass D x i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_pos : ∀ i, 0 < m i := fun i => dualProb_pos hπ_pos hs_pos i
  obtain ⟨hL_nn, hL1⟩ := secondMarkov_stochastic hq hx hload
  have hL_prim := (secondMarkov_isPrimitive hcard hSC hq hx hload).1
  have hL_irr : IsIrreducible L := by
    rcases hL_prim with ⟨hnn, k, hk, hpos⟩
    exact ⟨hnn, fun i j => ⟨k, hk, hpos i j⟩⟩
  have hLm : Lᵀ *ᵥ m = m := secondMarkov_stationary hx hO hload hπ_pos hPπ
  have hL_zero_of_no_adj : ∀ u v : V, u ≠ v → ¬ D.adj u v → L u v = 0 := fun u v huv hna => by
    simp [L, secondMarkov, Matrix.mul_diagonal, loadMatrix_apply, huv, hna]
  refine ⟨fun S hSne => ?_, fun {c A B} hcut => ?_, fun {a b A B} hcut => ?_⟩
  · obtain ⟨_, hTnn, hT1, _, _, hTm, hTow⟩ :=
      schurTraceChain_stochastic_and_stationary hL_irr hL1 hm_pos hLm hSne
    exact ⟨hTnn, hT1, hTm, hTow⟩
  · have hcov : A ∪ B = ({c} : Finset V)ᶜ := by
      rw [hcut.2.2.2.2.2.1]
      ext v; simp
    have hnoL : ∀ a ∈ A, ∀ b ∈ B, L a b = 0 ∧ L b a = 0 := fun a ha b hb => by
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hcut.2.2.2.2.1 ha (h ▸ hb)
      exact ⟨hL_zero_of_no_adj a b hab (hcut.2.2.2.2.2.2 a ha b hb).1,
        hL_zero_of_no_adj b a hab.symm (hcut.2.2.2.2.2.2 a ha b hb).2⟩
    exact (schurTraceChain_separator_decomp hL_irr hL1 (Finset.singleton_nonempty c)
      hcut.2.2.2.2.1 hcov hnoL).2.2
  · have hcov : A ∪ B = ({a, b} : Finset V)ᶜ := by
      rw [hcut.2.2.2.2.2.2.2.2.1]
      ext v; simp [and_comm]
    have hnoL : ∀ u ∈ A, ∀ v ∈ B, L u v = 0 ∧ L v u = 0 := fun u hu v hv => by
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 hu (h ▸ hv)
      exact ⟨hL_zero_of_no_adj u v huv (hcut.2.2.2.2.2.2.2.2.2 u hu v hv).1,
        hL_zero_of_no_adj v u huv.symm (hcut.2.2.2.2.2.2.2.2.2 u hu v hv).2⟩
    exact (schurTraceChain_separator_decomp hL_irr hL1 ⟨a, Finset.mem_insert_self a {b}⟩
      hcut.2.2.2.2.2.2.2.1 hcov hnoL).2.2

/-- **Quantitative Minimal-Support Quadratic Gap (`C - 1 ≥ 1 / T` in Both Orientations):**
On any strongly connected finite digraph `D` (`|V| ≥ 2`) with minimal positive support
`IsMinimalPosSupport (loadMatrix D q - allOnes)`, let `B = (loadMatrix D q - allOnes)⁻¹`,
`u = B *ᵥ 1 > 0`, `v = Bᵀ *ᵥ 1 > 0`, common mass `T = ∑ u = ∑ v > 0`, and normalized load vectors
`x = (1 / (T + 1)) • u`, `y = (1 / (T + 1)) • v`. Then:
1. `0 < T`, `loadMatrix D q *ᵥ x = 1`, `loadMatrix D.op q *ᵥ y = 1`, and `∑ x = ∑ y = T / (T + 1)`;
2. For EVERY positive stationary law `π` of `weightBiasedMarkov D x`,
   `1 / T ≤ stationaryQuad D q (dualProb π (outMass D x)) - 1`;
3. Symmetrically, for EVERY positive stationary law `π_op` of `weightBiasedMarkov D.op y`,
   `1 / T ≤ stationaryQuad D.op q (dualProb π_op (outMass D.op y)) - 1` with the SAME `T`;
4. At `q = 3` (for oriented `D`), nonnegative stationary score `0 ≤ stationaryScore D x π` forces
   `1 / T ≤ stationaryStepCorrection D x (dualProb π (outMass D x)) (normPotential π x (outMass D x))`. -/
theorem minimal_support_load_stationaryQuad_sub_one_ge_inv_mass [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) (q : ℝ)
    (hmin : SignedSupport.IsMinimalPosSupport (loadMatrix D q - SignedSupport.allOnes)) :
    let B : Matrix V V ℝ := (loadMatrix D q - SignedSupport.allOnes)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let x : V → ℝ := fun i => u i / (T + 1)
    let y : V → ℝ := fun i => v i / (T + 1)
    0 < T ∧
    (∀ i : V, 0 < x i) ∧
    (∀ i : V, 0 < y i) ∧
    loadMatrix D q *ᵥ x = (fun _ => 1) ∧
    loadMatrix D.op q *ᵥ y = (fun _ => 1) ∧
    ∑ i : V, x i = T / (T + 1) ∧
    ∑ i : V, y i = T / (T + 1) ∧
    (∀ π : V → ℝ, (∀ i, 0 < π i) → (weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      1 / T ≤ stationaryQuad D q (dualProb π (outMass D x)) - 1) ∧
    (∀ π_op : V → ℝ, (∀ i, 0 < π_op i) → (weightBiasedMarkov D.op y)ᵀ *ᵥ π_op = π_op →
      1 / T ≤ stationaryQuad D.op q (dualProb π_op (outMass D.op y)) - 1) ∧
    (q = 3 → IsOriented D → ∀ π : V → ℝ, (∀ i, 0 < π i) →
      (weightBiasedMarkov D x)ᵀ *ᵥ π = π → 0 ≤ stationaryScore D x π →
      1 / T ≤ stationaryStepCorrection D x (dualProb π (outMass D x))
        (normPotential π x (outMass D x))) := by
  dsimp only
  let B : Matrix V V ℝ := (loadMatrix D q - SignedSupport.allOnes)⁻¹
  let u : V → ℝ := B *ᵥ fun _ => 1
  let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
  let T : ℝ := ∑ i : V, u i
  let x : V → ℝ := fun i => u i / (T + 1)
  let y : V → ℝ := fun i => v i / (T + 1)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hO, hI⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  obtain ⟨hu_pos, hv_pos, hsum_uv, hMu, hMtv⟩ :=
    SignedSupport.minimal_support_sub_allOnes_primal_dual_eq hmin
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  have hT1_pos : 0 < T + 1 := by linarith
  have hx_pos : ∀ i, 0 < x i := fun i => div_pos (hu_pos i) hT1_pos
  have hy_pos : ∀ i, 0 < y i := fun i => div_pos (hv_pos i) hT1_pos
  have hMx : loadMatrix D q *ᵥ x = fun _ => 1 := by
    ext i
    have hsm : x = (T + 1)⁻¹ • u := by ext j; simp [x, div_eq_inv_mul]
    rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMu i]
    exact inv_mul_cancel₀ (ne_of_gt hT1_pos)
  have hMt_eq : (loadMatrix D q)ᵀ = loadMatrix D.op q := by
    ext i j
    simp only [Matrix.transpose_apply, loadMatrix_apply, Digraph.op]
    by_cases hij : i = j
    · subst hij; simp [D.loopless i]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hMy : loadMatrix D.op q *ᵥ y = fun _ => 1 := by
    ext i
    have hsm : y = (T + 1)⁻¹ • v := by ext j; simp [y, div_eq_inv_mul]
    rw [← hMt_eq, hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMtv i, ← hsum_uv]
    exact inv_mul_cancel₀ (ne_of_gt hT1_pos)
  have hx_sum : ∑ i : V, x i = T / (T + 1) := by
    dsimp only [x]; rw [← Finset.sum_div]
  have hy_sum : ∑ i : V, y i = T / (T + 1) := by
    dsimp only [y]; rw [← Finset.sum_div, ← hsum_uv]
  have hC_ge : ∀ π : V → ℝ, (∀ i, 0 < π i) → (weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      1 / T ≤ stationaryQuad D q (dualProb π (outMass D x)) - 1 := fun π hπ hPπ => by
    have h1 := one_le_sigma_mul_stationaryQuad hx_pos hO hMx hπ hPπ
    rw [hx_sum] at h1
    have hmul : T + 1 ≤ T * stationaryQuad D q (dualProb π (outMass D x)) := by
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hT1_pos)
      have h3 : (T + 1) * (T / (T + 1) * stationaryQuad D q (dualProb π (outMass D x))) =
          T * stationaryQuad D q (dualProb π (outMass D x)) := by
        field_simp [hT1_pos.ne']
      linarith
    rw [div_le_iff₀ hT_pos]
    linarith
  have hCop_ge : ∀ π_op : V → ℝ, (∀ i, 0 < π_op i) → (weightBiasedMarkov D.op y)ᵀ *ᵥ π_op = π_op →
      1 / T ≤ stationaryQuad D.op q (dualProb π_op (outMass D.op y)) - 1 := fun π_op hπ hPπ => by
    have hO_op : ∀ i : V, (outNbhd D.op i).Nonempty := hI
    have h1 := one_le_sigma_mul_stationaryQuad hy_pos hO_op hMy hπ hPπ
    rw [hy_sum] at h1
    have hmul : T + 1 ≤ T * stationaryQuad D.op q (dualProb π_op (outMass D.op y)) := by
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hT1_pos)
      have h3 : (T + 1) * (T / (T + 1) * stationaryQuad D.op q (dualProb π_op (outMass D.op y))) =
          T * stationaryQuad D.op q (dualProb π_op (outMass D.op y)) := by
        field_simp [hT1_pos.ne']
      linarith
    rw [div_le_iff₀ hT_pos]
    linarith
  refine ⟨hT_pos, hx_pos, hy_pos, hMx, hMy, hx_sum, hy_sum, hC_ge, hCop_ge, ?_⟩
  rintro rfl hOr π hπ hPπ hS_nn
  have hs_pos : ∀ i, 0 < outMass D x i := fun i => Finset.sum_pos (fun a _ => hx_pos a) (hO i)
  have hΛ_pos : 0 < dualLambda π (outMass D x) := dualLambda_pos hπ hs_pos
  have hid := stationary_score_eq_one_sub_quad_add_correction hOr hx_pos hO hMx hπ hPπ
  have hdiv_nn : 0 ≤ stationaryScore D x π / dualLambda π (outMass D x) :=
    div_nonneg hS_nn (le_of_lt hΛ_pos)
  have hC := hC_ge π hπ hPπ
  linarith

end Pillar5ConvergentChainAndSchurTrace

end DATG.Core.StationaryQuadratic
