/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.DirectedTreewidth
import DATG.Targets.ES.AsymFiveAndWeightedDAG
import DATG.Targets.NL.HereditaryAndC4Free
import Mathlib.Tactic

/-!
# DATG.Targets.NL.TightCoreAndOrderBounds — Zero-Borodin Order Bounds & Tight-Core Convex Mixtures

Lean 4.35 certification of Carbon #5 Objective 2 (Theorems 2.1, 2.2, 2.3):

1. **Theorem 2.1 (`nonplanar_maxDeg_le_five_vecChiF_le_twelve_fifths`):**
   Unconditional, zero-4CT, zero-Borodin, non-planar bound: every finite nonempty oriented graph
   `D` with maximum total degree `Δ(D) ≤ 5` satisfies `HasRandomDAG D (5 / 12)` and
   `D.HasFracAcyclicCover (12 / 5)` via the random-permutation local-extremum law
   `order_dag_expectation` (`pOrd(i, o) ≥ 5 / 12` for all `i + o ≤ 5`).
2. **Theorem 2.2 (`avgDeg_lt_120_23_alphaAcyc_gt_two_fifths`):**
   Unconditional, zero-4CT, zero-Borodin, unbounded-`Δ` global affine floor
   `pOrd(i, o) ≥ 24 / 35 - (23 / 420) * (i + o)` for all `i, o : ℕ`, yielding an acyclic set `A`
   with `(24 / 35 - (23 / 420) * avgDeg D) * |V| ≤ |A|` (strictly `> (2 / 5) * |V|` whenever
   `avgDeg D < 120 / 23`, surpassing `36 / 7` with zero coloring assumptions) and the hereditary
   `MAD < 120 / 23` subset version.
3. **Theorem 2.3 (`borodin_tightCore_convexMixture_vecChiF_lt_five_halves`):**
   On any oriented graph with a proper dir-acyclic 5-coloring `c : V → Fin 5`, the Borodin-tight
   core `T = {v | 3 ≤ |C_out(v)| ∧ 3 ≤ |C_in(v)|} ⊆ V_{≥ 6}` isolates all vertices not reaching
   `25 / 60 = 5 / 12` coverage in Borodin's 60-palette law. Mixing `(1 - λ) μ_60 + λ μ_T` proves
   `HasFracAcyclicCover D ((5 + 12 * δ_T) / (2 + 5 * δ_T))` (`< 5 / 2`) whenever `D[T]` satisfies
   `HasRandomDAG (D.induce (· ∈ T)) (2 / 5 + δ_T)` (`δ_T > 0`), with explicit corollaries for
   empty `T` (`≤ 12 / 5`), independent/acyclic `T` (`≤ 61 / 25`), 2-dicolorable/bipartite `T`
   (`≤ 62 / 25`), `Δ(D[T]) ≤ 5` (`≤ 312 / 125`, covering dense `MAD → 6` triangulations such as
   the Triakis Icosahedron), and `MAD(D[T]) < 36 / 7`.
-/

namespace DATG.Targets.NL.TightCoreAndOrderBounds

open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Targets.ES.AsymFiveAndWeightedDAG
open DATG.Targets.NL.HereditaryAndC4Free
open scoped BigOperators Classical

/-! ## Section 1: Exact Lower Bounds on `pOrd` & Theorems 2.1–2.2 -/

section OrderDAGBounds

/-- Strict positivity of `pOrd i o = 1/(i+1) + 1/(o+1) - 1/(i+o+1)` for all `i, o : ℕ`. -/
lemma pOrd_pos (i o : ℕ) : (0 : ℝ) < pOrd i o := by
  unfold pOrd
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have ho : (0 : ℝ) < (o : ℝ) + 1 := by positivity
  have hio : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) / ((i : ℝ) + (o : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le hi (by linarith [Nat.cast_nonneg (α := ℝ) o])
  linarith [one_div_pos.mpr ho]

/-- For all `i, o : ℕ` with `i + o ≤ 5`, `pOrd i o ≥ 5 / 12` (tight at `(2, 3)` and `(3, 2)`). -/
lemma pOrd_ge_five_twelfths_of_add_le_five {i o : ℕ} (h : i + o ≤ 5) :
    (5 / 12 : ℝ) ≤ pOrd i o := by
  have hi : i ≤ 5 := by omega
  have ho : o ≤ 5 := by omega
  interval_cases i <;> interval_cases o <;>
    first | omega | (unfold pOrd; norm_num)

/-- Integer-cleared finite verification of the global affine tangent
`pOrd i o ≥ 24 / 35 - (23 / 420) * (i + o)` for all `i, o ≤ 12`. -/
private lemma pOrd_affine_int_le_12 :
    ∀ i o : Fin 13,
      ((288 : ℤ) - 23 * ((i.1 : ℤ) + (o.1 : ℤ))) *
        (((i.1 : ℤ) + 1) * ((o.1 : ℤ) + 1) * ((i.1 : ℤ) + (o.1 : ℤ) + 1)) ≤
      420 * (((o.1 : ℤ) + 1) * ((i.1 : ℤ) + (o.1 : ℤ) + 1) +
        ((i.1 : ℤ) + 1) * ((i.1 : ℤ) + (o.1 : ℤ) + 1) -
        ((i.1 : ℤ) + 1) * ((o.1 : ℤ) + 1)) := by
  decide

/-- **Global Affine Tangent Floor for `pOrd`:**
For ALL `i, o : ℕ`, `pOrd i o ≥ 24 / 35 - (23 / 420) * (i + o)`
(exact equality at `(2, 2)` and `(3, 3)`). -/
theorem pOrd_ge_affine_floor (i o : ℕ) :
    (24 / 35 : ℝ) - (23 / 420 : ℝ) * ((i + o : ℕ) : ℝ) ≤ pOrd i o := by
  by_cases h12 : i + o ≤ 12
  · have hi : i < 13 := by omega
    have ho : o < 13 := by omega
    have hint : ((288 : ℤ) - 23 * ((i : ℤ) + (o : ℤ))) *
        (((i : ℤ) + 1) * ((o : ℤ) + 1) * ((i : ℤ) + (o : ℤ) + 1)) ≤
      420 * (((o : ℤ) + 1) * ((i : ℤ) + (o : ℤ) + 1) +
        ((i : ℤ) + 1) * ((i : ℤ) + (o : ℤ) + 1) -
        ((i : ℤ) + 1) * ((o : ℤ) + 1)) :=
      pOrd_affine_int_le_12 ⟨i, hi⟩ ⟨o, ho⟩
    have hreal : ((288 : ℝ) - 23 * ((i : ℝ) + (o : ℝ))) *
        (((i : ℝ) + 1) * ((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1)) ≤
      420 * (((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1) +
        ((i : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1) -
        ((i : ℝ) + 1) * ((o : ℝ) + 1)) := by
      exact_mod_cast hint
    have hdi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hdo : (0 : ℝ) < (o : ℝ) + 1 := by positivity
    have hdio : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < 420 * (((i : ℝ) + 1) * ((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1)) := by
      positivity
    rw [← sub_nonneg]
    have hEq : pOrd i o - ((24 / 35 : ℝ) - (23 / 420 : ℝ) * ((i + o : ℕ) : ℝ)) =
        (420 * (((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1) +
          ((i : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1) -
          ((i : ℝ) + 1) * ((o : ℝ) + 1)) -
        ((288 : ℝ) - 23 * ((i : ℝ) + (o : ℝ))) *
          (((i : ℝ) + 1) * ((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1))) /
        (420 * (((i : ℝ) + 1) * ((o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 1))) := by
      unfold pOrd
      push_cast
      field_simp [hdi.ne', hdo.ne', hdio.ne']
      ring
    rw [hEq]
    exact div_nonneg (by linarith) hden.le
  · have hge13 : (13 : ℝ) ≤ ((i + o : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ i + o)
    have hneg : (24 / 35 : ℝ) - (23 / 420 : ℝ) * ((i + o : ℕ) : ℝ) ≤ 0 := by linarith
    linarith [pOrd_pos i o]

/-- For an oriented digraph `D`, `D.asym.IsAcyclic S` coincides with `D.IsAcyclic S`. -/
lemma isAcyclic_of_asym_of_isOriented {V : Type*} {D : Digraph V} (hOr : D.IsOriented)
    {S : Finset V} (h : D.asym.IsAcyclic S) : D.IsAcyclic S :=
  Digraph.isAcyclic_of_sub (fun u v huv => (D.asym_eq_self_of_isOriented hOr u v).mpr huv) h

/-- For an oriented digraph `D`, `D.asym.inDegOn M v = D.inDegOn M v` and
`D.asym.outDegOn M v = D.outDegOn M v`. -/
lemma asym_degOn_eq_of_isOriented {V : Type*} {D : Digraph V} (hOr : D.IsOriented)
    (M : Finset V) (v : V) :
    D.asym.inDegOn M v = D.inDegOn M v ∧ D.asym.outDegOn M v = D.outDegOn M v := by
  constructor
  · unfold Digraph.inDegOn Digraph.inNbrsOn
    congr 1; ext u; simp only [Finset.mem_filter]
    exact and_congr_right fun _ => D.asym_eq_self_of_isOriented hOr u v
  · unfold Digraph.outDegOn Digraph.outNbrsOn
    congr 1; ext u; simp only [Finset.mem_filter]
    exact and_congr_right fun _ => D.asym_eq_self_of_isOriented hOr v u

/-- Random-DAG law `HasRandomDAG D (5 / 12)` for every finite oriented graph (possibly empty!)
with maximum total degree `Δ(D) ≤ 5`. -/
theorem nonplanar_maxDeg_le_five_hasRandomDAG {V : Type*} [Fintype V]
    (D : Digraph V) (hOr : D.IsOriented) (hΔ : ∀ v : V, D.totDeg v ≤ 5) :
    HasRandomDAG D (5 / 12) := by
  by_cases hne : Nonempty V
  · rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 5 / 12)]
    intro w hw hsum
    obtain ⟨N, _, hN_asym, hN_wt⟩ := order_dag_expectation D Finset.univ w
    refine ⟨N, isAcyclic_of_asym_of_isOriented hOr hN_asym, ?_⟩
    calc (5 / 12 : ℝ)
        = ∑ v : V, w v * (5 / 12 : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ (Finset.univ : Finset V),
            w v * pOrd (D.asym.inDegOn Finset.univ v) (D.asym.outDegOn Finset.univ v) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw v)
          obtain ⟨hin, hout⟩ := asym_degOn_eq_of_isOriented hOr Finset.univ v
          rw [hin, hout]
          have hadd : D.inDegOn Finset.univ v + D.outDegOn Finset.univ v ≤ 5 := by
            have htot := D.totDegOn_eq_add_of_oriented hOr Finset.univ v
            have hv5 : D.totDegOn Finset.univ v ≤ 5 := hΔ v
            omega
          exact pOrd_ge_five_twelfths_of_add_le_five hadd
      _ ≤ ∑ v ∈ N, w v := hN_wt
  · -- Empty vertex set: degenerate distribution on `∅`.
    refine ⟨fun S => if S = ∅ then 1 else 0,
      fun S => by dsimp only; split_ifs <;> norm_num,
      fun S hS => by
        dsimp only at hS
        by_cases h0 : S = ∅
        · subst h0; exact ⟨Finset.empty_subset _, D.isAcyclic_empty⟩
        · simp [h0] at hS,
      by simp,
      fun v _ => False.elim (hne ⟨v⟩)⟩

/-- **Theorem 2.1 (`nonplanar_maxDeg_le_five_vecChiF_le_twelve_fifths`):**
Unconditional, zero-4CT, zero-Borodin, non-planar fractional dichromatic bound:
every finite oriented graph `D` with maximum total degree `Δ(D) ≤ 5` satisfies
`HasRandomDAG D (5 / 12)` and `D.HasFracAcyclicCover (12 / 5)`. -/
theorem nonplanar_maxDeg_le_five_vecChiF_le_twelve_fifths {V : Type*} [Fintype V]
    (D : Digraph V) (hOr : D.IsOriented) (hΔ : ∀ v : V, D.totDeg v ≤ 5) :
    HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5) := by
  have hrand := nonplanar_maxDeg_le_five_hasRandomDAG D hOr hΔ
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5 / 12) hrand
  convert hfrac using 1; norm_num

/-- Average total degree `avgDeg D = (∑ v, d(v)) / |V|` of a finite digraph. -/
noncomputable def avgDeg {V : Type*} [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v : V, (D.totDeg v : ℝ)) / (Fintype.card V : ℝ)

/-- **Subset Affine Acyclic-Stability Bound (Unconditional, Zero-4CT, Zero-Borodin):**
On ANY finite subset `M` of ANY oriented graph `D` (unbounded `Δ`), there exists an acyclic
subset `A ⊆ M` with `(24 / 35) * |M| - (23 / 420) * ∑_{v ∈ M} d_M(v) ≤ |A|`. -/
theorem subset_alphaAcyc_affine_bound {V : Type*} [Fintype V]
    (D : Digraph V) (hOr : D.IsOriented) (M : Finset V) :
    ∃ A : Finset V, A ⊆ M ∧ D.IsAcyclic A ∧
      (24 / 35 : ℝ) * (M.card : ℝ) - (23 / 420 : ℝ) * (∑ v ∈ M, (D.totDegOn M v : ℝ)) ≤
        (A.card : ℝ) := by
  obtain ⟨A, hAM, hA_asym, hA_sum⟩ := order_dag_expectation D M (fun _ => (1 : ℝ))
  refine ⟨A, hAM, isAcyclic_of_asym_of_isOriented hOr hA_asym, ?_⟩
  have hcard : ∑ _v ∈ A, (1 : ℝ) = (A.card : ℝ) := by simp
  rw [hcard] at hA_sum
  calc (24 / 35 : ℝ) * (M.card : ℝ) - (23 / 420 : ℝ) * (∑ v ∈ M, (D.totDegOn M v : ℝ))
      = ∑ v ∈ M, ((24 / 35 : ℝ) - (23 / 420 : ℝ) * (D.totDegOn M v : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (M.card : ℝ),
            ← Finset.mul_sum]
    _ ≤ ∑ v ∈ M, (1 : ℝ) * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [one_mul]
          obtain ⟨hin, hout⟩ := asym_degOn_eq_of_isOriented hOr M v
          rw [hin, hout]
          have htot : D.totDegOn M v = D.inDegOn M v + D.outDegOn M v := by
            rw [D.totDegOn_eq_add_of_oriented hOr M v, add_comm]
          rw [htot]
          exact pOrd_ge_affine_floor (D.inDegOn M v) (D.outDegOn M v)
    _ ≤ (A.card : ℝ) := hA_sum

/-- **Global Affine Acyclic-Stability Bound (Unconditional, Zero-4CT, Zero-Borodin):**
Every finite nonempty oriented graph `D` has an acyclic subset `A` of cardinality at least
`(24 / 35 - (23 / 420) * avgDeg D) * |V|`. -/
theorem unconditional_alphaAcyc_affine_bound {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) :
    ∃ A : Finset V, D.IsAcyclic A ∧
      ((24 / 35 : ℝ) - (23 / 420 : ℝ) * avgDeg D) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) := by
  obtain ⟨A, _, hA, hbound⟩ := subset_alphaAcyc_affine_bound D hOr Finset.univ
  refine ⟨A, hA, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hrew : ((24 / 35 : ℝ) - (23 / 420 : ℝ) * avgDeg D) * (Fintype.card V : ℝ) =
      (24 / 35 : ℝ) * ((Finset.univ : Finset V).card : ℝ) -
        (23 / 420 : ℝ) * (∑ v ∈ (Finset.univ : Finset V), (D.totDegOn Finset.univ v : ℝ)) := by
    unfold avgDeg Digraph.totDeg
    rw [Finset.card_univ]
    field_simp [hpos.ne']
  linarith

/-- **Theorem 2.2 (`avgDeg_lt_120_23_alphaAcyc_gt_two_fifths`):**
Unconditional, zero-4CT, zero-Borodin, unbounded-`Δ` acyclic stability past `36 / 7`:
every finite nonempty oriented graph `D` with `avgDeg D < 120 / 23` has an acyclic subset `A`
with `(24 / 35 - (23 / 420) * avgDeg D) * |V| ≤ |A|` and strictly `(2 / 5) * |V| < |A|`. -/
theorem avgDeg_lt_120_23_alphaAcyc_gt_two_fifths {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (havg : avgDeg D < 120 / 23) :
    ∃ A : Finset V, D.IsAcyclic A ∧
      ((24 / 35 : ℝ) - (23 / 420 : ℝ) * avgDeg D) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
      (2 / 5 : ℝ) * (Fintype.card V : ℝ) < (A.card : ℝ) := by
  obtain ⟨A, hA, hbound⟩ := unconditional_alphaAcyc_affine_bound D hOr
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hstrict : (2 / 5 : ℝ) < (24 / 35 : ℝ) - (23 / 420 : ℝ) * avgDeg D := by linarith
  have hmul : (2 / 5 : ℝ) * (Fintype.card V : ℝ) <
      ((24 / 35 : ℝ) - (23 / 420 : ℝ) * avgDeg D) * (Fintype.card V : ℝ) :=
    mul_lt_mul_of_pos_right hstrict hpos
  exact ⟨A, hA, hbound, lt_of_lt_of_le hmul hbound⟩

/-- **Hereditary `MAD < 120 / 23` Acyclic Stability (Unconditional, Zero-4CT, Zero-Borodin):**
If every nonempty induced subset `S` has average internal degree `≤ d < 120 / 23`, then every
nonempty subset `S` contains an acyclic subset `A ⊆ S` with `|A| ≥ (24/35 - (23/420) * d) |S| > (2/5) |S|`. -/
theorem hereditary_mad_lt_120_23_alphaAcyc_gt_two_fifths {V : Type*} [Fintype V]
    (D : Digraph V) (hOr : D.IsOriented) {d : ℝ} (hd : d < 120 / 23)
    (S : Finset V) (hS : S.Nonempty)
    (hdeg : (∑ v ∈ S, (D.totDegOn S v : ℝ)) ≤ d * (S.card : ℝ)) :
    ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧
      ((24 / 35 : ℝ) - (23 / 420 : ℝ) * d) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
      (2 / 5 : ℝ) * (S.card : ℝ) < (A.card : ℝ) := by
  obtain ⟨A, hAS, hA, hbound⟩ := subset_alphaAcyc_affine_bound D hOr S
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h1 : ((24 / 35 : ℝ) - (23 / 420 : ℝ) * d) * (S.card : ℝ) ≤ (A.card : ℝ) := by
    have hsub : (23 / 420 : ℝ) * (∑ v ∈ S, (D.totDegOn S v : ℝ)) ≤
        (23 / 420 : ℝ) * (d * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hdeg (by norm_num)
    linarith
  have hstrict : (2 / 5 : ℝ) < (24 / 35 : ℝ) - (23 / 420 : ℝ) * d := by linarith
  exact ⟨A, hAS, hA, h1, lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hSpos) h1⟩

end OrderDAGBounds

/-! ## Section 2: Borodin Tight-Core 60-Palette Coverage & Theorem 2.3 Convex Mixture -/

section TightCoreMixture

variable {V : Type*} [Fintype V]

/-- The **Borodin-tight core** of a 5-colored digraph `(D, c)`: vertices seeing at least `3`
distinct colors on their out-neighbors AND at least `3` distinct colors on their in-neighbors. -/
noncomputable def tightCore (D : Digraph V) (c : V → Fin 5) : Finset V :=
  Finset.univ.filter fun v : V =>
    3 ≤ ((D.outNbrs v).image c).card ∧ 3 ≤ ((D.inNbrs v).image c).card

/-- Every vertex in the Borodin-tight core of an oriented graph has total degree `≥ 6`. -/
lemma tightCore_subset_deg_ge_six (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5) :
    tightCore D c ⊆ Finset.univ.filter (fun v : V => 6 ≤ D.totDeg v) := by
  intro v hv
  obtain ⟨_, hout3, hin3⟩ := Finset.mem_filter.mp hv
  have hout : 3 ≤ D.outDeg v := hout3.trans Finset.card_image_le
  have hin : 3 ≤ D.inDeg v := hin3.trans Finset.card_image_le
  have htot : D.totDeg v = D.outDeg v + D.inDeg v := by
    unfold Digraph.totDeg Digraph.outDeg Digraph.inDeg
    exact D.totDegOn_eq_add_of_oriented hOr Finset.univ v
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- **Exact Tight-Core 60-Palette Coverage Lemma:**
For ANY finite digraph `D` equipped with a proper dir-acyclic 5-coloring `c : V → Fin 5`, there
exist `60` acyclic subsets `A : I → Finset V` such that every vertex `v ∈ V` is covered at least
`24` times (`24 / 60 = 2 / 5`), and every vertex `v ∉ tightCore D c` is covered at least `25`
times (`25 / 60 = 5 / 12`). -/
theorem borodin_sixty_palette_tightCore_coverage (D : Digraph V)
    (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : I → Finset V),
      Fintype.card I = 60 ∧
      (∀ idx : I, D.IsAcyclic (A idx)) ∧
      (∀ v : V,
        24 ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card ∧
        (v ∉ tightCore D c → 25 ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card)) := by
  let pairs2 : Finset (Finset (Fin 5)) := Finset.univ.filter fun P : Finset (Fin 5) => P.card = 2
  let IdxFin : Finset (Finset (Fin 5) × Fin 5 × Bool) :=
    (pairs2 ×ˢ (Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset Bool)).filter
      fun t => t.2.1 ∉ t.1
  have hIdx_card : IdxFin.card = 60 := by decide
  let I := {t : Finset (Fin 5) × Fin 5 × Bool // t ∈ IdxFin}
  let A : I → Finset V := fun idx =>
    Finset.univ.filter fun v : V =>
      c v ∈ idx.1.1 ∨
        (c v = idx.1.2.1 ∧ ∀ u : V, c u ∈ idx.1.1 →
          if idx.1.2.2 then ¬ D.adj v u else ¬ D.adj u v)
  refine ⟨I, inferInstance, inferInstance, A, by rw [Fintype.card_coe, hIdx_card], ?_, ?_⟩
  · intro idx
    have hmem := Finset.mem_filter.mp idx.2
    have hP2 : idx.1.1.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1).2
    obtain ⟨i, j, _, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hk_not : idx.1.2.1 ∉ ({i, j} : Finset (Fin 5)) := hPeq ▸ hmem.2
    have hki : idx.1.2.1 ≠ i := fun h => hk_not (by simp [h])
    have hkj : idx.1.2.1 ≠ j := fun h => hk_not (by simp [h])
    have hAeq : A idx = Finset.univ.filter fun v : V =>
        c v = i ∨ c v = j ∨
          (c v = idx.1.2.1 ∧ ∀ u : V, (c u = i ∨ c u = j) →
            if idx.1.2.2 then ¬ D.adj v u else ¬ D.adj u v) := by
      ext v; simp only [A, hPeq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, or_assoc]
    rw [hAeq]
    exact borodin_augmented_set_isAcyclic D c hprop hacyc i j idx.1.2.1 hki hkj idx.1.2.2
  · intro v
    let Cout : Finset (Fin 5) := (D.outNbrs v).image c
    let Cin : Finset (Fin 5) := (D.inNbrs v).image c
    have hcv_not_out : c v ∉ Cout := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop v u (D.mem_outNbrsOn.mp hu).2 hcu.symm
    have hcv_not_in : c v ∉ Cin := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop u v (D.mem_inNbrsOn.mp hu).2 hcu
    let Base := IdxFin.filter fun t => c v ∈ t.1
    let Sink := IdxFin.filter fun t => t.2.1 = c v ∧ t.2.2 = true ∧ Disjoint t.1 Cout
    let Src := IdxFin.filter fun t => t.2.1 = c v ∧ t.2.2 = false ∧ Disjoint t.1 Cin
    have hBase_card : Base.card = 24 := by
      have hconst : ∀ q : Fin 5, (IdxFin.filter fun t => q ∈ t.1).card = 24 := by decide
      exact hconst (c v)
    have hSink_card : Sink.card = (4 - Cout.card).choose 2 := by
      let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ Cout
      have hrem_card : rem.card = 4 - Cout.card := by
        have hsub : Cout ⊆ Finset.univ.erase (c v) := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hcv_not_out (h ▸ hq), Finset.mem_univ _⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [← hrem_card, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htI, htk, _, hdisj⟩ := Finset.mem_filter.mp ht
        have hP2 : t.1.card = 2 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp htI).1).1).2
        have hknot : t.2.1 ∉ t.1 := (Finset.mem_filter.mp htI).2
        refine Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, hP2⟩
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => hknot (htk.symm ▸ h ▸ hq), Finset.mem_univ _⟩,
            Finset.disjoint_left.mp hdisj hq⟩
      · intro t₁ h1 t₂ h2 heq
        obtain ⟨_, hk1, hb1, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hk2, hb2, _⟩ := Finset.mem_filter.mp h2
        exact Prod.ext heq (Prod.ext (hk1.trans hk2.symm) (hb1.trans hb2.symm))
      · intro P hP
        obtain ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
        have hcv_notP : c v ∉ P :=
          fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
        have hdisj : Disjoint P Cout :=
          Finset.disjoint_left.mpr fun q hq => (Finset.mem_sdiff.mp (hPsub hq)).2
        have hmemI : (P, c v, true) ∈ IdxFin := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcv_notP⟩
        exact ⟨(P, c v, true), Finset.mem_filter.mpr ⟨hmemI, rfl, rfl, hdisj⟩, rfl⟩
    have hSrc_card : Src.card = (4 - Cin.card).choose 2 := by
      let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ Cin
      have hrem_card : rem.card = 4 - Cin.card := by
        have hsub : Cin ⊆ Finset.univ.erase (c v) := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hcv_not_in (h ▸ hq), Finset.mem_univ _⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [← hrem_card, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htI, htk, _, hdisj⟩ := Finset.mem_filter.mp ht
        have hP2 : t.1.card = 2 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp htI).1).1).2
        have hknot : t.2.1 ∉ t.1 := (Finset.mem_filter.mp htI).2
        refine Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, hP2⟩
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => hknot (htk.symm ▸ h ▸ hq), Finset.mem_univ _⟩,
            Finset.disjoint_left.mp hdisj hq⟩
      · intro t₁ h1 t₂ h2 heq
        obtain ⟨_, hk1, hb1, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hk2, hb2, _⟩ := Finset.mem_filter.mp h2
        exact Prod.ext heq (Prod.ext (hk1.trans hk2.symm) (hb1.trans hb2.symm))
      · intro P hP
        obtain ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
        have hcv_notP : c v ∉ P :=
          fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
        have hdisj : Disjoint P Cin :=
          Finset.disjoint_left.mpr fun q hq => (Finset.mem_sdiff.mp (hPsub hq)).2
        have hmemI : (P, c v, false) ∈ IdxFin := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcv_notP⟩
        exact ⟨(P, c v, false), Finset.mem_filter.mpr ⟨hmemI, rfl, rfl, hdisj⟩, rfl⟩
    have hd1 : Disjoint Base Sink := Finset.disjoint_left.mpr fun t h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        ((Finset.mem_filter.mp h2).2.1.symm ▸ (Finset.mem_filter.mp h1).2)
    have hd2 : Disjoint (Base ∪ Sink) Src := Finset.disjoint_left.mpr fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with hb | hs
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          ((Finset.mem_filter.mp h2).2.1.symm ▸ (Finset.mem_filter.mp hb).2)
      · have htrue := (Finset.mem_filter.mp hs).2.2.1
        have hfalse := (Finset.mem_filter.mp h2).2.2.1
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hcov_card : Base.card + Sink.card + Src.card ≤
        (Finset.univ.filter fun idx : I => v ∈ A idx).card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      have hsubI : Base ∪ Sink ∪ Src ⊆ IdxFin :=
        Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      let S_att : Finset {t // t ∈ Base ∪ Sink ∪ Src} := (Base ∪ Sink ∪ Src).attach
      let embed : {t // t ∈ Base ∪ Sink ∪ Src} → I := fun t => ⟨t.1, hsubI t.2⟩
      have hembed_inj : Function.Injective embed := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : I → _) h)
      have hcard_att : (Base ∪ Sink ∪ Src).card = (S_att.image embed).card := by
        rw [Finset.card_image_of_injective S_att hembed_inj]
        exact (Finset.card_attach (s := Base ∪ Sink ∪ Src)).symm
      rw [hcard_att]
      refine Finset.card_le_card fun idx hidx => ?_
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hidx
      change (⟨t, hsubI ht⟩ : I) ∈ Finset.univ.filter fun idx : I => v ∈ A idx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases Finset.mem_union.mp ht with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · exact Or.inl (Finset.mem_filter.mp h1a).2
        · obtain ⟨_, htk, htb, hdisj⟩ := Finset.mem_filter.mp h2
          right; refine ⟨htk.symm, fun u hu => ?_⟩
          rw [htb]; simp only [↓reduceIte]
          intro hadj
          exact Finset.disjoint_left.mp hdisj hu
            (Finset.mem_image.mpr ⟨u, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · obtain ⟨_, htk, htb, hdisj⟩ := Finset.mem_filter.mp h3
        right; refine ⟨htk.symm, fun u hu => ?_⟩
        rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro hadj
        exact Finset.disjoint_left.mp hdisj hu
          (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    rw [hBase_card, hSink_card, hSrc_card] at hcov_card
    refine ⟨by omega, fun hv_not => ?_⟩
    have hle2 : Cout.card ≤ 2 ∨ Cin.card ≤ 2 := by
      by_contra h
      push Not at h
      exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩)
    rcases hle2 with hout2 | hin2
    · have hch : 1 ≤ (4 - Cout.card).choose 2 := by interval_cases Cout.card <;> decide
      omega
    · have hch : 1 ≤ (4 - Cin.card).choose 2 := by interval_cases Cin.card <;> decide
      omega

omit [Fintype V] in
/-- Lifting an acyclic subset of the induced subdigraph `D.induce P` back to `D`. -/
lemma isAcyclic_map_subtype_of_induce {D : Digraph V} {P : V → Prop}
    {S : Finset {v : V // P v}} (hS : (D.induce P).IsAcyclic S) :
    D.IsAcyclic (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro v hcyc
  have hlift : ∀ a b : V,
      Relation.TransGen (D.stepIn (S.map ⟨Subtype.val, Subtype.val_injective⟩)) a b →
      ∀ (ha : P a) (hb : P b),
        Relation.TransGen ((D.induce P).stepIn S) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b htr
    induction htr with
    | @single y hab =>
      intro ha hy
      obtain ⟨⟨a', ha'S⟩, ha'eq⟩ := Finset.mem_map.mp hab.1
      obtain ⟨⟨y', hy'S⟩, hy'eq⟩ := Finset.mem_map.mp hab.2.1
      have ha_mem : (⟨a, ha⟩ : {v // P v}) ∈ S := by
        have : (⟨a, ha⟩ : {v // P v}) = ⟨a', ha'S⟩ := Subtype.ext ha'eq.2.symm
        exact this ▸ ha'eq.1
      have hy_mem : (⟨y, hy⟩ : {v // P v}) ∈ S := by
        have : (⟨y, hy⟩ : {v // P v}) = ⟨y', hy'S⟩ := Subtype.ext hy'eq.2.symm
        exact this ▸ hy'eq.1
      exact Relation.TransGen.single ⟨ha_mem, hy_mem, hab.2.2⟩
    | @tail y z hay hyz ih =>
      intro ha hz
      obtain ⟨⟨y', hy'P⟩, hy'eq⟩ := Finset.mem_map.mp hyz.1
      have hyP : P y := hy'eq.2 ▸ hy'P
      have h1 := ih ha hyP
      obtain ⟨⟨z', hz'P⟩, hz'eq⟩ := Finset.mem_map.mp hyz.2.1
      have hy_mem : (⟨y, hyP⟩ : {v // P v}) ∈ S := by
        have : (⟨y, hyP⟩ : {v // P v}) = ⟨y', hy'P⟩ := Subtype.ext hy'eq.2.symm
        exact this ▸ hy'eq.1
      have hz_mem : (⟨z, hz⟩ : {v // P v}) ∈ S := by
        have : (⟨z, hz⟩ : {v // P v}) = ⟨z', hz'P⟩ := Subtype.ext hz'eq.2.symm
        exact this ▸ hz'eq.1
      exact h1.tail ⟨hy_mem, hz_mem, hyz.2.2⟩
  have hv_mem : v ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    cases hcyc with
    | single h => exact h.1
    | tail _ h => exact h.2.1
  obtain ⟨⟨v', hv'P⟩, hv'eq⟩ := Finset.mem_map.mp hv_mem
  have hvP : P v := hv'eq.2 ▸ hv'P
  exact hS ⟨v, hvP⟩ (hlift v v hcyc hvP hvP)

/-- **Theorem 2.3 (`borodin_tightCore_convexMixture_vecChiF_lt_five_halves`):**
On any finite nonempty digraph `D` with a proper dir-acyclic 5-coloring `c : V → Fin 5`,
let `T = tightCore D c`. Whenever the induced tight core `D[T]` has a random induced DAG
with marginal `2 / 5 + δ_T` (`δ_T > 0`), mixing Borodin's 60-palette law with `μ_T` at
`λ = 1 / (25 + 60 * δ_T)` yields:
- `HasRandomDAG D ((2 + 5 * δ_T) / (5 + 12 * δ_T))`,
- `D.HasFracAcyclicCover ((5 + 12 * δ_T) / (2 + 5 * δ_T))`, and
- `(5 + 12 * δ_T) / (2 + 5 * δ_T) < 5 / 2`. -/
theorem borodin_tightCore_convexMixture_vecChiF_lt_five_halves [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    {δ_T : ℝ} (hδ : 0 < δ_T)
    (hT : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 5 + δ_T)) :
    HasRandomDAG D ((2 + 5 * δ_T) / (5 + 12 * δ_T)) ∧
    D.HasFracAcyclicCover ((5 + 12 * δ_T) / (2 + 5 * δ_T)) ∧
    (5 + 12 * δ_T) / (2 + 5 * δ_T) < 5 / 2 := by
  let T := tightCore D c
  have hp_pos : (0 : ℝ) < (2 + 5 * δ_T) / (5 + 12 * δ_T) := by positivity
  have hlt_52 : (5 + 12 * δ_T) / (2 + 5 * δ_T) < 5 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ :=
    borodin_sixty_palette_tightCore_coverage D c hprop hacyc
  rcases hT with ⟨μT, hμT_nn, hμT_supp, hμT_sum, hμT_marg⟩
  have hrand : HasRandomDAG D ((2 + 5 * δ_T) / (5 + 12 * δ_T)) := by
    rw [hasRandomDAG_iff_weighted_stability D hp_pos]
    intro w hw hsum
    let W_T : ℝ := ∑ v ∈ T, w v
    -- 1. Best Borodin 60-palette acyclic set achieves weight `≥ (25 - W_T) / 60`.
    have havg60 : (25 : ℝ) - W_T ≤ ∑ idx : I, ∑ v ∈ A idx, w v := by
      have hswap : ∑ idx : I, ∑ v ∈ A idx, w v =
          ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            = ∑ idx : I, ∑ v : V, if v ∈ A idx then w v else 0 :=
                Finset.sum_congr rfl fun idx _ => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ v : V, ∑ idx : I, if v ∈ A idx then w v else 0 := Finset.sum_comm
          _ = ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hsplit : (25 : ℝ) - W_T =
          ∑ v : V, (if v ∈ T then (24 : ℝ) else (25 : ℝ)) * w v := by
        have h1 : ∑ v : V, (if v ∈ T then (24 : ℝ) else (25 : ℝ)) * w v =
            ∑ v : V, ((25 : ℝ) * w v - if v ∈ T then w v else 0) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsplit]
      refine Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hw v)
      split_ifs with hvT
      · exact_mod_cast (hA_cov v).1
      · exact_mod_cast (hA_cov v).2 hvT
    have hIne : (Finset.univ : Finset I).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
    obtain ⟨idx₀, _, hmax60⟩ :=
      Finset.exists_max_image (Finset.univ : Finset I) (fun idx => ∑ v ∈ A idx, w v) hIne
    have hA1_wt : (25 - W_T) / 60 ≤ ∑ v ∈ A idx₀, w v := by
      have hle : ∑ idx : I, ∑ v ∈ A idx, w v ≤ 60 * ∑ v ∈ A idx₀, w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            ≤ ∑ _idx : I, ∑ v ∈ A idx₀, w v :=
                Finset.sum_le_sum fun idx _ => hmax60 idx (Finset.mem_univ _)
          _ = 60 * ∑ v ∈ A idx₀, w v := by simp [hI60]
      linarith
    -- 2. Best support set `S₀` of `μT` achieves weight `≥ (2 / 5 + δ_T) * W_T`.
    have hexpT : (2 / 5 + δ_T) * W_T ≤
        ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) := by
      have hswapT : ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) =
          ∑ u : {v : V // v ∈ T}, w u.1 * (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) := by
        calc ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1)
            = ∑ S : Finset {v : V // v ∈ T}, ∑ u : {v : V // v ∈ T},
                if u ∈ S then μT S * w u.1 else 0 :=
                Finset.sum_congr rfl fun S _ => by
                  rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ u : {v : V // v ∈ T}, ∑ S : Finset {v : V // v ∈ T},
                if u ∈ S then μT S * w u.1 else 0 := Finset.sum_comm
          _ = ∑ u : {v : V // v ∈ T}, w u.1 *
                (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) :=
                Finset.sum_congr rfl fun u _ => by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [hswapT]
      have hWT_eq : W_T = ∑ u : {v : V // v ∈ T}, w u.1 :=
        (Finset.sum_coe_sort T w).symm
      rw [hWT_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hmarg_u : (2 / 5 + δ_T) ≤ ∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0 :=
        (hμT_marg u (Finset.mem_univ u)).trans_eq
          (Finset.sum_congr rfl fun S _ => by split_ifs <;> rfl)
      calc (2 / 5 + δ_T) * w u.1 = w u.1 * (2 / 5 + δ_T) := mul_comm _ _
        _ ≤ w u.1 * (∑ S : Finset {v : V // v ∈ T}, if u ∈ S then μT S else 0) :=
            mul_le_mul_of_nonneg_left hmarg_u (hw u.1)
    let SuppT : Finset (Finset {v : V // v ∈ T}) := Finset.univ.filter fun S => 0 < μT S
    have hSuppT_ne : SuppT.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hzero : ∑ S : Finset {v : V // v ∈ T}, μT S = 0 := by
        refine Finset.sum_eq_zero fun S _ => ?_
        have hnot : S ∉ SuppT := hEmp ▸ Finset.notMem_empty S
        have hle0 : μT S ≤ 0 := not_lt.mp (fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        linarith [hμT_nn S]
      linarith
    obtain ⟨S₀, hS₀_mem, hmaxT⟩ := Finset.exists_max_image SuppT (fun S => ∑ u ∈ S, w u.1) hSuppT_ne
    have hS₀_pos : 0 < μT S₀ := (Finset.mem_filter.mp hS₀_mem).2
    have hS₀_wt : (2 / 5 + δ_T) * W_T ≤ ∑ u ∈ S₀, w u.1 := by
      have hle : ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1) ≤ ∑ u ∈ S₀, w u.1 := by
        calc ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S, w u.1)
            ≤ ∑ S : Finset {v : V // v ∈ T}, μT S * (∑ u ∈ S₀, w u.1) := by
              refine Finset.sum_le_sum fun S _ => ?_
              by_cases hpos : 0 < μT S
              · exact mul_le_mul_of_nonneg_left
                  (hmaxT S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) hpos.le
              · have h0 : μT S = 0 := le_antisymm (not_lt.mp hpos) (hμT_nn S)
                simp [h0]
          _ = (∑ S : Finset {v : V // v ∈ T}, μT S) * (∑ u ∈ S₀, w u.1) := (Finset.sum_mul _ _ _).symm
          _ = ∑ u ∈ S₀, w u.1 := by rw [hμT_sum, one_mul]
      linarith
    -- 3. Convex combination at `λ = 1 / (25 + 60 * δ_T)` cancels `W_T` identically!
    let lam : ℝ := 1 / (25 + 60 * δ_T)
    have hden_pos : (0 : ℝ) < 25 + 60 * δ_T := by linarith
    have hlam_pos : 0 < lam := one_div_pos.mpr hden_pos
    have h1mlam_pos : 0 < 1 - lam := by
      dsimp only [lam]
      rw [sub_pos, div_lt_one hden_pos]
      linarith
    have hcomb : (2 + 5 * δ_T) / (5 + 12 * δ_T) =
        (1 - lam) * ((25 - W_T) / 60) + lam * ((2 / 5 + δ_T) * W_T) := by
      dsimp only [lam]
      have h5 : (5 : ℝ) + 12 * δ_T ≠ 0 := by linarith
      field_simp [hden_pos.ne', h5]
      ring
    by_cases hcmp : ∑ u ∈ S₀, w u.1 ≤ ∑ v ∈ A idx₀, w v
    · refine ⟨A idx₀, hA_acyc idx₀, ?_⟩
      nlinarith
    · let A₂ : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hA₂_acyc : D.IsAcyclic A₂ := isAcyclic_map_subtype_of_induce (hμT_supp S₀ hS₀_pos).2
      have hA₂_wt : ∑ v ∈ A₂, w v = ∑ u ∈ S₀, w u.1 := Finset.sum_map _ _ _
      refine ⟨A₂, hA₂_acyc, ?_⟩
      rw [hA₂_wt]
      nlinarith
  refine ⟨hrand, ?_, hlt_52⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand
  have hinv : 1 / ((2 + 5 * δ_T) / (5 + 12 * δ_T)) = (5 + 12 * δ_T) / (2 + 5 * δ_T) := by
    field_simp
  rwa [hinv] at hfrac

/-! ### Explicit Corollaries of Theorem 2.3 for Dense `MAD → 6`, Unbounded-`Δ` Families -/

/-- **Corollary 2.3a (Color-Asymmetric / Empty Tight-Core Closure, Arbitrary `Δ` and `MAD < 6`):**
If `tightCore D c = ∅` (e.g., `∀ v, min (D.outDeg v) (D.inDeg v) ≤ 2`), then
`HasRandomDAG D (5 / 12)` and `D.HasFracAcyclicCover (12 / 5)`. -/
theorem borodin_empty_tightCore_vecChiF_le_twelve_fifths [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hempty : tightCore D c = ∅) :
    HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5) := by
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ :=
    borodin_sixty_palette_tightCore_coverage D c hprop hacyc
  have hrand : HasRandomDAG D (5 / 12) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 5 / 12)]
    intro w hw hsum
    have havg : (25 : ℝ) ≤ ∑ idx : I, ∑ v ∈ A idx, w v := by
      have hswap : ∑ idx : I, ∑ v ∈ A idx, w v =
          ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            = ∑ idx : I, ∑ v : V, if v ∈ A idx then w v else 0 :=
                Finset.sum_congr rfl fun idx _ => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ v : V, ∑ idx : I, if v ∈ A idx then w v else 0 := Finset.sum_comm
          _ = ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc (25 : ℝ) = ∑ v : V, 25 * w v := by rw [← Finset.mul_sum, hsum, mul_one]
        _ ≤ ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (hA_cov v).2 (hempty ▸ Finset.notMem_empty v)) (hw v)
    have hIne : (Finset.univ : Finset I).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
    obtain ⟨idx₀, _, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset I) (fun idx => ∑ v ∈ A idx, w v) hIne
    have hle : ∑ idx : I, ∑ v ∈ A idx, w v ≤ 60 * ∑ v ∈ A idx₀, w v := by
      calc ∑ idx : I, ∑ v ∈ A idx, w v
          ≤ ∑ _idx : I, ∑ v ∈ A idx₀, w v :=
              Finset.sum_le_sum fun idx _ => hmax idx (Finset.mem_univ _)
        _ = 60 * ∑ v ∈ A idx₀, w v := by simp [hI60]
    exact ⟨A idx₀, hA_acyc idx₀, by linarith⟩
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5 / 12) hrand
  convert hfrac using 1; norm_num

/-- **Corollary 2.3b (Acyclic or Independent Tight-Core Closure — `≤ 61 / 25 = 2.44`):**
Covers all Kleetopes over cubic/fullerene planar maps (where `V_{≥ 6}` is independent) and all
orientations whose tight core is acyclic. -/
theorem borodin_tightCore_acyclic_vecChiF_le_61_25 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_acyc : D.IsAcyclic (tightCore D c)) :
    HasRandomDAG D (25 / 61) ∧ D.HasFracAcyclicCover (61 / 25) := by
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 5 + 3 / 5) := by
    let U : Finset {x // x ∈ tightCore D c} := Finset.univ
    refine ⟨fun S => if S = U then 1 else 0,
      fun S => by dsimp only; split_ifs <;> norm_num,
      fun S hS => by
        dsimp only at hS
        by_cases hU : S = U
        · subst hU
          refine ⟨Finset.subset_univ _, fun v hcyc => ?_⟩
          have hproj : ∀ a b : {x // x ∈ tightCore D c},
              Relation.TransGen ((D.induce (· ∈ tightCore D c)).stepIn U) a b →
              Relation.TransGen (D.stepIn (tightCore D c)) a.1 b.1 := by
            intro a b htr
            induction htr with
            | @single y h => exact Relation.TransGen.single ⟨a.2, y.2, h.2.2⟩
            | @tail y z _ h ih => exact ih.tail ⟨y.2, z.2, h.2.2⟩
          exact hT_acyc v.1 (hproj v v hcyc)
        · simp only [hU, ↓reduceIte] at hS; linarith,
      by rw [Finset.sum_ite_eq' Finset.univ U]; simp,
      fun v _ => by
        rw [Finset.sum_eq_single U]
        · have hvU : v ∈ U := Finset.mem_univ v
          dsimp only; simp only [hvU, ↓reduceIte]; norm_num
        · intro b _ hb; dsimp only; simp only [hb, ↓reduceIte]; split_ifs <;> rfl
        · intro h; exact False.elim (h (Finset.mem_univ U))⟩
  have hres := borodin_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (0 : ℝ) < 3 / 5) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Corollary 2.3b' (Independent Tight-Core Closure — `≤ 61 / 25 = 2.44`):** -/
theorem borodin_tightCore_indep_vecChiF_le_61_25 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_indep : D.IsIndep (tightCore D c)) :
    HasRandomDAG D (25 / 61) ∧ D.HasFracAcyclicCover (61 / 25) :=
  borodin_tightCore_acyclic_vecChiF_le_61_25 D c hprop hacyc (D.isAcyclic_of_isIndep hT_indep)

/-- **Corollary 2.3c (2-Dicolorable / Bipartite / Forest Tight-Core Closure — `≤ 62 / 25 = 2.48`):** -/
theorem borodin_tightCore_bipartite_vecChiF_le_62_25 [Nonempty V]
    (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_2col : ∃ b : {v : V // v ∈ tightCore D c} → Fin 2,
      (D.induce (· ∈ tightCore D c)).IsAcyclicColoring 2 b) :
    HasRandomDAG D (25 / 62) ∧ D.HasFracAcyclicCover (62 / 25) := by
  obtain ⟨b, hb⟩ := hT_2col
  have hfrac2 : (D.induce (· ∈ tightCore D c)).HasFracAcyclicCover 2 :=
    Digraph.hasFracAcyclicCover_of_isAcyclicColoring (by omega : 0 < 2) hb
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 5 + 1 / 10) := by
    have h := hasRandomDAG_of_hasFracAcyclicCover hfrac2
    convert h using 1; norm_num
  have hres := borodin_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (0 : ℝ) < 1 / 10) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Corollary 2.3d (`Δ(D[T]) ≤ 5` Tight-Core Closure — `≤ 312 / 125 = 2.496 < 5 / 2`):**
Combining Theorem 2.1 (zero-Borodin `Δ ≤ 5 ⇒ 5 / 12`) with Theorem 2.3 closes every planar
triangulation whose tight core (or `V_{≥ 6}` hub subgraph) has internal maximum degree `≤ 5`
(such as the Triakis Icosahedron with `n = 32, Δ = 10, MAD = 45 / 8 > 36 / 7` and arbitrarily
large `MAD → 6` families). -/
theorem borodin_tightCore_maxDeg_le_five_vecChiF_le_312_125 [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hT_deg5 : ∀ v ∈ tightCore D c, D.totDegOn (tightCore D c) v ≤ 5) :
    HasRandomDAG D (125 / 312) ∧ D.HasFracAcyclicCover (312 / 125) := by
  have hInd_or : (D.induce (· ∈ tightCore D c)).IsOriented := fun u v huv hvu => hOr u.1 v.1 huv hvu
  have hInd_deg : ∀ u : {v : V // v ∈ tightCore D c},
      (D.induce (· ∈ tightCore D c)).totDeg u ≤ 5 := by
    intro u
    have hcard_eq : (D.induce (· ∈ tightCore D c)).totDeg u = D.totDegOn (tightCore D c) u.1 := by
      unfold Digraph.totDeg Digraph.totDegOn Digraph.undirNbrsOn
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hadj := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨x.2, hadj⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hyT, hadj⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hyT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [hcard_eq]
    exact hT_deg5 u.1 u.2
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 5 + 1 / 60) := by
    have h := nonplanar_maxDeg_le_five_hasRandomDAG (D.induce (· ∈ tightCore D c)) hInd_or hInd_deg
    convert h using 1; norm_num
  have hres := borodin_tightCore_convexMixture_vecChiF_lt_five_halves
    D c hprop hacyc (by norm_num : (0 : ℝ) < 1 / 60) hT_rand
  refine ⟨?_, ?_⟩
  · convert hres.1 using 1; norm_num
  · convert hres.2.1 using 1; norm_num

/-- **Corollary 2.3e (`MAD(D[T]) ≤ d_T < 36 / 7` Tight-Core Closure):**
If `D[T]` satisfies crossing-edge `MAD ≤ d_T < 36 / 7`, combining `mad_lt_36_7_vecChiF_le` with
Theorem 2.3 yields `HasFracAcyclicCover D ((1482 - 84 * d_T) / (600 - 35 * d_T))` (`< 5 / 2`). -/
theorem borodin_tightCore_mad_lt_36_7_vecChiF_lt_five_halves [Nonempty V] [DecidableEq V]
    (D : Digraph V) (hOr : D.IsOriented) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    {d_T : ℝ} (hd_T : d_T < 36 / 7)
    (hmad_T : ∀ S : Finset {v : V // v ∈ tightCore D c},
      (∑ u ∈ S, ∑ v ∈ S, if (D.adj u.1 v.1 ∨ D.adj v.1 u.1) ∧ c u.1 ≠ c v.1 then (1 : ℝ) else 0) ≤
        d_T * (S.card : ℝ)) :
    HasRandomDAG D ((600 - 35 * d_T) / (1482 - 84 * d_T)) ∧
    D.HasFracAcyclicCover ((1482 - 84 * d_T) / (600 - 35 * d_T)) ∧
    (1482 - 84 * d_T) / (600 - 35 * d_T) < 5 / 2 := by
  let δ_T : ℝ := (36 - 7 * d_T) / 210
  have hδ : 0 < δ_T := by dsimp only [δ_T]; linarith
  have hT_rand : HasRandomDAG (D.induce (· ∈ tightCore D c)) (2 / 5 + δ_T) := by
    by_cases hne : Nonempty {v : V // v ∈ tightCore D c}
    · have hInd_or : (D.induce (· ∈ tightCore D c)).IsOriented := fun u v huv hvu => hOr u.1 v.1 huv hvu
      have hInd_acyc : ∀ i j : Fin 5,
          (D.induce (· ∈ tightCore D c)).IsAcyclic
            (Finset.univ.filter fun u : {v : V // v ∈ tightCore D c} => c u.1 = i ∨ c u.1 = j) := by
        intro i j u hcyc
        have hproj : ∀ a b : {v : V // v ∈ tightCore D c},
            Relation.TransGen ((D.induce (· ∈ tightCore D c)).stepIn
              (Finset.univ.filter fun x => c x.1 = i ∨ c x.1 = j)) a b →
            Relation.TransGen (D.stepIn (Finset.univ.filter fun x : V => c x = i ∨ c x = j))
              a.1 b.1 := by
          intro a b htr
          induction htr with
          | single h =>
            exact Relation.TransGen.single
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.1).2⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.2.1).2⟩,
               h.2.2⟩
          | tail _ h ih =>
            exact ih.tail
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.1).2⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.2.1).2⟩,
               h.2.2⟩
        exact hacyc i j u.1 (hproj u u hcyc)
      have hmad := mad_lt_36_7_vecChiF_le (D := D.induce (· ∈ tightCore D c)) hInd_or
        (fun u => c u.1) hInd_acyc hd_T hmad_T
      have hEq : (120 - 7 * d_T) / 210 = 2 / 5 + δ_T := by dsimp only [δ_T]; ring
      rw [← hEq]
      exact hmad.1
    · refine ⟨fun S => if S = ∅ then 1 else 0,
        fun S => by dsimp only; split_ifs <;> norm_num,
        fun S hS => by
          dsimp only at hS
          by_cases h0 : S = ∅
          · subst h0; exact ⟨Finset.empty_subset _, (D.induce (· ∈ tightCore D c)).isAcyclic_empty⟩
          · simp [h0] at hS,
        by simp,
        fun u _ => False.elim (hne ⟨u⟩)⟩
  have hres := borodin_tightCore_convexMixture_vecChiF_lt_five_halves D c hprop hacyc hδ hT_rand
  have hEq1 : (2 + 5 * δ_T) / (5 + 12 * δ_T) = (600 - 35 * d_T) / (1482 - 84 * d_T) := by
    dsimp only [δ_T]
    have h1 : (5 : ℝ) + 12 * ((36 - 7 * d_T) / 210) ≠ 0 := by linarith
    have h2 : (1482 : ℝ) - 84 * d_T ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have hEq2 : (5 + 12 * δ_T) / (2 + 5 * δ_T) = (1482 - 84 * d_T) / (600 - 35 * d_T) := by
    dsimp only [δ_T]
    have h1 : (2 : ℝ) + 5 * ((36 - 7 * d_T) / 210) ≠ 0 := by linarith
    have h2 : (600 : ℝ) - 35 * d_T ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hEq1, hEq2] at hres
  exact hres

end TightCoreMixture

end DATG.Targets.NL.TightCoreAndOrderBounds
