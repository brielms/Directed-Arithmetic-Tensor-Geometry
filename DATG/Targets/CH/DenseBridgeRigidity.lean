/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.StationaryQuadratic
import DATG.Targets.CH.SignedInverseAndStability
import Mathlib.Tactic

/-!
# DATG.Targets.CH.DenseBridgeRigidity — Dense 3-Block CH Bridge Rigidity, Strict Quadratic Bound, Both Stationary Scores, & Realizability Exclusion

Formalizes Astra #126 §5 (Theorems 5.1, 5.2, and §5.3 Realizability Exclusion) for finite `QFree(3)`
3-block biregular bridges `X →_a Y`, `Y →_b Z`, `Z →_c X`, `Y →_f X` above the density threshold
`min(a, b, c) > 2 / 5` and `2 * a + f > 1`:

1. **Block 1 — Overlap Equivalence, Equal-Halves Partition, Internal Confinement, & `WeightedCH D 3`
   (Theorem 5.1):**
   - `DenseBridgeData`: finite `QFree(3)` 3-block biregular bridge with arbitrary internal orientations.
   - `overlap_iff`: neighborhood-overlap equivalence between `O(x) ∩ Y` and `I(x) ∩ Z` with explicit
     intersection lower bounds `(2 * c + b - 1) * n_Z > 0`, `(2 * a + b - 1) * n_Y > 0`, and
     transitivity via `3 * a + 2 * b > 2`.
   - `two_equal_halves` & `confined_internal_arcs`: exact equal-halves split `X_0 ⊔ X_1`,
     `Y_0 ⊔ Y_1`, `Z_0 ⊔ Z_1` with forward flow `X_i → Y_i → Z_{1-i} → X_i`, density bounds
     `a, b, c ≤ 1 / 2`, and zero cross-half internal arcs inside `X` and `Y`.
   - `dense_bridge_weighted_ch3`: unconditional `WeightedCH D 3` with zero internal regularity.
2. **Block 2 — Confined-Half Deficit, Strict `C < 1`, & Both Strict Stationary Scores (Theorem 5.2):**
   - `regular_qFree3_five_mul_deg_le` & `confined_half_alpha_lt_three_fifths`: `5 * d ≤ 2 * N - 3`
     in every positive-degree `d`-regular `QFree(3)` half of order `N`, forcing `α_X, α_Y < 3 / 5`,
     coupled with `StationaryQuadratic.regular_qFree3_card_ge` on `Z` for `α_Z ≤ 1`.
   - `dense_bridge_strict_quad_lt_one`: whenever `M *ᵥ ℓ = 1` has `ℓ > 0`, `f < c ≤ 1 / 2`,
     `α_Y < 3 * (1 - 2 * f)`, and `m ⬝ᵥ (M *ᵥ m) < 1` for every probability `m` with `m_X + m_Y > 0`.
   - `dense_bridge_stationary_scores_pos`: lifts `ℓ` to the unique vertex load `ξ` via
     `loadMatrix_nat_mulVec_injective`, lifts the unique quotient stationary probability `m` to the
     unique vertex stationary laws `π` and `μ = dualProb π (outMass D ξ)` of `secondMarkov D 3 ξ`,
     and establishes both `U_1 ≥ 1 - C > 0` (via the elementary scalar inequality on `(0, 8 / 5]` and
     via `stationary_score_eq_one_sub_quad_add_correction` / `stationaryStepCorrection_nonneg`) and
     `U_2 = 1 - C + E_{R,2} > 0` (via `exponent_two_nonedge_sos` and direct block expansion),
     together with positivity across the full `[1, 2]` power window (`power_ge_one_lower_bound`).
3. **Block 3 — Non-Realizability Exclusion & Corrected Carbon #1 Quotient Identities (§5.3):**
   - `dense_bridge_avgBlockAlpha_lt_three_fourths` & `no_biregular_realization_of_C_gt_one_matrix`:
     no finite `QFree(3)` 3-block biregular bridge with `a = b = c = 1 / 2, f = 1 / 4` realizes
     `α_X = 1` or `α_Y = 1` (neither under regular interiors nor under average internal degrees).
   - `corrected_carbon1_bridge_matrix_identities`: exact rational verification of the misprinted load,
     corrected load `ℓ = (68, 26, 20) / 107`, stationary `m = (459, 221, 65) / 745`,
     `σ = 114 / 107`, `C = 555116 / 555025 > 1`, `U_1 = 6853 / 159430 > 0`,
     `U_2 = 134071 / 4440200 > 0`, and `E_{R,2} = 134799 / 4440200`.
-/

namespace DATG.Targets.CH.DenseBridgeRigidity

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Core.SpectralPerron
open DATG.Core.StationaryQuadratic
open DATG.Targets.CH.SignedInverseAndStability

/-! ## Section 0: Shared Block-Counting, Oriented Arc-Sum, & `QFree(3)` Regular-Half Primitives -/

section Primitives

variable {V : Type*}

/-- Internal `d`-regularity of a vertex block `S` inside a finite digraph `D`:
every vertex of `S` has exactly `d` out-neighbors and `d` in-neighbors inside `S`. -/
def IsBlockInternalRegular [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ v ∈ S, (outNbhd D v ∩ S).card = d ∧ (inNbhd D v ∩ S).card = d

/-- Average internal out-degree `(1 / |S|) ∑_{v ∈ S} |O(v) ∩ S|` of a block `S`. -/
noncomputable def avgInternalOutDeg [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) : ℝ :=
  (∑ v ∈ S, ((outNbhd D v ∩ S).card : ℝ)) / (S.card : ℝ)

/-- Average diagonal load quotient entry `(1 + 3 * d̄_S) / |S|` of a block `S`. -/
noncomputable def avgBlockAlpha [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) : ℝ :=
  (1 + 3 * avgInternalOutDeg D S) / (S.card : ℝ)

/-- Bipartite double-counting of arcs from `A` to `B` in `ℝ`. -/
lemma double_count_bipartite [Fintype V] [DecidableEq V] (D : Digraph V) (A B : Finset V) :
    ∑ u ∈ A, ((outNbhd D u ∩ B).card : ℝ) = ∑ v ∈ B, ((inNbhd D v ∩ A).card : ℝ) := by
  have hL : ∀ u ∈ A, ((outNbhd D u ∩ B).card : ℝ) = ∑ v ∈ B, if D.adj u v then (1 : ℝ) else 0 := by
    intro u _
    have hfilt : outNbhd D u ∩ B = B.filter fun v => D.adj u v := by
      ext v; simp [mem_outNbhd, and_comm]
    rw [hfilt, Finset.sum_boole]
  have hR : ∀ v ∈ B, ((inNbhd D v ∩ A).card : ℝ) = ∑ u ∈ A, if D.adj u v then (1 : ℝ) else 0 := by
    intro v _
    have hfilt : inNbhd D v ∩ A = A.filter fun u => D.adj u v := by
      ext u; simp [mem_inNbhd, and_comm]
    rw [hfilt, Finset.sum_boole]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

/-- Any oriented digraph `D` on a subset `S` satisfies `2 * ∑_{u ∈ S} |O(u) ∩ S| ≤ |S| * (|S| - 1)`. -/
lemma oriented_internal_arc_sum_le_nat [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (S : Finset V) :
    2 * ∑ u ∈ S, (outNbhd D u ∩ S).card ≤ S.card * (S.card - 1) := by
  have h1 : ∀ u ∈ S, (outNbhd D u ∩ S).card = ∑ v ∈ S, if D.adj u v then 1 else 0 := by
    intro u _
    have hfilt : outNbhd D u ∩ S = S.filter fun v => D.adj u v := by
      ext v; simp [mem_outNbhd, and_comm]
    rw [hfilt, Finset.sum_boole, Nat.cast_id]
  have h2 : ∑ u ∈ S, (outNbhd D u ∩ S).card = ∑ u ∈ S, ∑ v ∈ S, if D.adj u v then 1 else 0 :=
    Finset.sum_congr rfl h1
  have hswap : ∑ u ∈ S, ∑ v ∈ S, (if D.adj v u then 1 else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if D.adj u v then 1 else 0) := Finset.sum_comm
  have hdouble : 2 * ∑ u ∈ S, (outNbhd D u ∩ S).card =
      ∑ u ∈ S, ∑ v ∈ S, ((if D.adj u v then 1 else 0) + (if D.adj v u then 1 else 0)) := by
    simp_rw [Finset.sum_add_distrib, hswap, h2]
    omega
  have hpt : ∀ u ∈ S, ∀ v ∈ S,
      (if D.adj u v then 1 else 0) + (if D.adj v u then 1 else 0) ≤ if u ≠ v then 1 else 0 := by
    intro u _ v _
    by_cases huv : u = v
    · subst huv; simp [D.loopless u]
    · by_cases ha : D.adj u v
      · have hna : ¬ D.adj v u := hOr u v ha
        simp [huv, ha, hna]
      · by_cases hb : D.adj v u <;> simp [huv, ha, hb]
  have hle : ∑ u ∈ S, ∑ v ∈ S, ((if D.adj u v then 1 else 0) + (if D.adj v u then 1 else 0)) ≤
      ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then 1 else 0 :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
  have hrhs : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then 1 else 0) = S.card * (S.card - 1) := by
    have hrow : ∀ u ∈ S, ∑ v ∈ S, (if u ≠ v then 1 else 0) = S.card - 1 := by
      intro u hu
      have hfilt : S.filter (fun v => u ≠ v) = S.erase u := by
        ext v; simp [Finset.mem_erase, ne_comm, and_comm]
      calc ∑ v ∈ S, (if u ≠ v then 1 else 0)
          = (S.filter (fun v => u ≠ v)).card := by rw [Finset.sum_boole, Nat.cast_id]
        _ = (S.erase u).card := by rw [hfilt]
        _ = S.card - 1 := Finset.card_erase_of_mem hu
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  omega

/-- Real-valued version of `oriented_internal_arc_sum_le_nat`. -/
lemma oriented_internal_arc_sum_le_real [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (S : Finset V) :
    2 * ∑ u ∈ S, ((outNbhd D u ∩ S).card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  by_cases hS : S.card = 0
  · have hE : S = ∅ := Finset.card_eq_zero.1 hS
    subst hE; simp
  · have hnat := oriented_internal_arc_sum_le_nat hOr S
    have hcast : (2 : ℝ) * (∑ u ∈ S, ((outNbhd D u ∩ S).card : ℝ)) ≤
        (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hS), Nat.cast_one] at hcast

/-- Weighted oriented internal arc-sum bound: for nonnegative `w` on `S`,
`2 * ∑_{u ∈ S} w u * w(O(u) ∩ S) ≤ w(S)^2 - ∑_{u ∈ S} (w u)^2`. -/
lemma oriented_internal_weighted_arc_sum_le [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (S : Finset V) {w : V → ℝ} (hw : ∀ v ∈ S, 0 ≤ w v) :
    2 * ∑ u ∈ S, w u * mass w (outNbhd D u ∩ S) ≤ (mass w S) ^ 2 - ∑ u ∈ S, (w u) ^ 2 := by
  have h1 : ∀ u ∈ S, w u * mass w (outNbhd D u ∩ S) =
      ∑ v ∈ S, if D.adj u v then w u * w v else 0 := by
    intro u _
    have hfilt : outNbhd D u ∩ S = S.filter fun v => D.adj u v := by
      ext v; simp [mem_outNbhd, and_comm]
    unfold mass
    rw [hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hsum : ∑ u ∈ S, w u * mass w (outNbhd D u ∩ S) =
      ∑ u ∈ S, ∑ v ∈ S, if D.adj u v then w u * w v else 0 := Finset.sum_congr rfl h1
  have hswap : ∑ u ∈ S, ∑ v ∈ S, (if D.adj v u then w u * w v else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if D.adj u v then w u * w v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      split_ifs <;> ring
  have hdouble : 2 * ∑ u ∈ S, w u * mass w (outNbhd D u ∩ S) =
      ∑ u ∈ S, ∑ v ∈ S,
        ((if D.adj u v then w u * w v else 0) + (if D.adj v u then w u * w v else 0)) := by
    simp_rw [Finset.sum_add_distrib, hswap, hsum]; ring
  have hpt : ∀ u ∈ S, ∀ v ∈ S,
      (if D.adj u v then w u * w v else 0) + (if D.adj v u then w u * w v else 0) ≤
        if u ≠ v then w u * w v else 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp [D.loopless u]
    · by_cases ha : D.adj u v
      · have hna : ¬ D.adj v u := hOr u v ha
        simp [huv, ha, hna]
      · by_cases hb : D.adj v u
        · simp [huv, ha, hb]
        · simp [huv, ha, hb, mul_nonneg (hw u hu) (hw v hv)]
  have hle : ∑ u ∈ S, ∑ v ∈ S,
      ((if D.adj u v then w u * w v else 0) + (if D.adj v u then w u * w v else 0)) ≤
      ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then w u * w v else 0 :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
  have hrhs : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then w u * w v else 0) =
      (mass w S) ^ 2 - ∑ u ∈ S, (w u) ^ 2 := by
    have hsplit : ∀ u ∈ S, ∀ v ∈ S, (if u ≠ v then w u * w v else 0) =
        w u * w v - if u = v then (w u) ^ 2 else 0 := by
      intro u _ v _
      by_cases huv : u = v
      · subst huv; simp [sq]
      · simp [huv]
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hsplit u hu v hv]
    simp_rw [Finset.sum_sub_distrib]
    have htot : ∑ u ∈ S, ∑ v ∈ S, w u * w v = (mass w S) ^ 2 := by
      unfold mass
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hdiag : ∑ u ∈ S, ∑ v ∈ S, (if u = v then (w u) ^ 2 else 0) = ∑ u ∈ S, (w u) ^ 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_ite_eq S u]; simp [hu]
    rw [htot, hdiag]
  linarith

lemma induce_outNbhd_card [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V)
    (v : {x : V // x ∈ S}) :
    (outNbhd (D.induce S) v).card = (outNbhd D v.1 ∩ S).card := by
  refine Finset.card_nbij Subtype.val ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_inter.2 ⟨(mem_outNbhd (D := D)).2 ((mem_outNbhd (D := D.induce S)).1 hu), u.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro u hu
    rcases Finset.mem_inter.1 hu with ⟨huO, huS⟩
    exact ⟨⟨u, huS⟩, (mem_outNbhd (D := D.induce S)).2 ((mem_outNbhd (D := D)).1 huO), rfl⟩

lemma induce_inNbhd_card [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V)
    (v : {x : V // x ∈ S}) :
    (inNbhd (D.induce S) v).card = (inNbhd D v.1 ∩ S).card := by
  refine Finset.card_nbij Subtype.val ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_inter.2 ⟨(mem_inNbhd (D := D)).2 ((mem_inNbhd (D := D.induce S)).1 hu), u.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro u hu
    rcases Finset.mem_inter.1 hu with ⟨huI, huS⟩
    exact ⟨⟨u, huS⟩, (mem_inNbhd (D := D.induce S)).2 ((mem_inNbhd (D := D)).1 huI), rfl⟩

/-- **Regular `QFree(3)` Degree-Order Refinement:**
In every nonempty `d`-regular `QFree(3)` digraph `H` with `0 < d`, `5 * d + 3 ≤ 2 * |V|`
(equivalently `5 * d ≤ 2 * |V| - 3`). -/
theorem regular_qFree3_five_mul_deg_le [Fintype V] [DecidableEq V] [Nonempty V] {H : Digraph V}
    (hQ : GaloisResidual.QFree H 3) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, (outNbhd H v).card = d ∧ (inNbhd H v).card = d) :
    5 * d + 3 ≤ 2 * Fintype.card V := by
  have hOr : IsOriented H := isOriented_of_qFree (by omega) hQ
  let v₀ : V := Classical.arbitrary V
  let O : Finset V := outNbhd H v₀
  let I : Finset V := inNbhd H v₀
  let R : Finset V := nonNbhd H v₀
  have hO_card : O.card = d := (hreg v₀).1
  have hI_card : I.card = d := (hreg v₀).2
  have hdisj1 : Disjoint ({v₀} : Finset V) O := by
    rw [Finset.disjoint_singleton_left]; simp [O, mem_outNbhd, H.loopless]
  have hdisj2 : Disjoint ({v₀} ∪ O) I := by
    rw [Finset.disjoint_left]
    intro u hu hin
    rw [mem_inNbhd] at hin
    rcases Finset.mem_union.1 hu with hv | ho
    · rw [Finset.mem_singleton.1 hv] at hin; exact H.loopless v₀ hin
    · exact hOr v₀ u (mem_outNbhd.1 ho) hin
  have hpart : ({v₀} ∪ O ∪ I).card + R.card = Fintype.card V := by
    have hunion : ({v₀} ∪ O ∪ I) ∪ R = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj3 : Disjoint ({v₀} ∪ O ∪ I) R := disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hdisj3, hunion, Finset.card_univ]
  have hUI_card : ({v₀} ∪ O ∪ I).card = 1 + 2 * d := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, hO_card, hI_card]
    omega
  have hR_card : R.card + 1 + 2 * d = Fintype.card V := by omega
  -- Every arc leaving `u ∈ O` lands in `O ∪ R` (avoiding `v₀` by `IsOriented` and `I` by `QFree 3`)
  have hout_sub : ∀ u ∈ O, outNbhd H u ⊆ (outNbhd H u ∩ O) ∪ R := by
    intro u hu w hw
    have hv₀u : H.adj v₀ u := mem_outNbhd.1 hu
    have huw : H.adj u w := mem_outNbhd.1 hw
    by_cases hwO : w ∈ O
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hw, hwO⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ w, ?_⟩)
      intro hbad
      rcases Finset.mem_union.1 hbad with h1 | hwI
      · rcases Finset.mem_union.1 h1 with hwv₀ | hwO'
        · rw [Finset.mem_singleton.1 hwv₀] at huw
          exact hOr v₀ u hv₀u huw
        · exact hwO hwO'
      · have hwv₀ : H.adj w v₀ := mem_inNbhd.1 hwI
        exact hQ 3 (by omega) le_rfl ⟨v₀, ⟨u, hv₀u, ⟨w, huw, ⟨v₀, hwv₀, rfl⟩⟩⟩⟩
  have hdeg_le : ∀ u ∈ O, d ≤ (outNbhd H u ∩ O).card + R.card := by
    intro u hu
    calc d = (outNbhd H u).card := (hreg u).1.symm
      _ ≤ ((outNbhd H u ∩ O) ∪ R).card := Finset.card_le_card (hout_sub u hu)
      _ ≤ (outNbhd H u ∩ O).card + R.card := Finset.card_union_le _ _
  have hsum_le : d * d ≤ (∑ u ∈ O, (outNbhd H u ∩ O).card) + d * R.card := by
    calc d * d = ∑ _u ∈ O, d := by rw [Finset.sum_const, hO_card, smul_eq_mul]
      _ ≤ ∑ u ∈ O, ((outNbhd H u ∩ O).card + R.card) := Finset.sum_le_sum hdeg_le
      _ = (∑ u ∈ O, (outNbhd H u ∩ O).card) + d * R.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hO_card, smul_eq_mul]
  have hint := oriented_internal_arc_sum_le_nat hOr O
  rw [hO_card] at hint
  have hmul : d * (5 * d + 3) ≤ d * (2 * Fintype.card V) := by
    have h1 : 2 * (d * d) ≤ d * (d - 1) + 2 * (d * R.card) := by omega
    have h2 : d * (d - 1) + d = d * d := by
      cases d with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hd

end Primitives

/-! ## Section 1: Dense 3-Block Bridge Structure, Equal-Halves Partition, & `WeightedCH D 3` (Theorem 5.1) -/

section Block1PartitionAndWeightedCH

variable {V : Type*}

/-- **Dense 3-Block `QFree(3)` Bridge (`DenseBridgeData`, Astra #126 §5.1):**
A finite `QFree(3)` digraph `D` partitioned into three nonempty blocks `X, Y, Z` whose cross-block
arcs are restricted to four biregular relations `X →_a Y`, `Y →_b Z`, `Z →_c X`, `Y →_f X`
(with arbitrary internal orientations inside `X, Y, Z`) satisfying `(8)`:
`min(a, b, c) > 2 / 5` and `2 * a + f > 1`. -/
structure DenseBridgeData [Fintype V] [DecidableEq V] (D : Digraph V) where
  qFree3 : GaloisResidual.QFree D 3
  X : Finset V
  Y : Finset V
  Z : Finset V
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  Z_nonempty : Z.Nonempty
  disj_XY : Disjoint X Y
  disj_YZ : Disjoint Y Z
  disj_ZX : Disjoint Z X
  cover : X ∪ Y ∪ Z = Finset.univ
  no_XZ : ∀ x ∈ X, ∀ z ∈ Z, ¬ D.adj x z
  no_ZY : ∀ z ∈ Z, ∀ y ∈ Y, ¬ D.adj z y
  a : ℝ
  b : ℝ
  c : ℝ
  f : ℝ
  out_XY : ∀ x ∈ X, ((outNbhd D x ∩ Y).card : ℝ) = a * (Y.card : ℝ)
  in_XY : ∀ y ∈ Y, ((inNbhd D y ∩ X).card : ℝ) = a * (X.card : ℝ)
  out_YZ : ∀ y ∈ Y, ((outNbhd D y ∩ Z).card : ℝ) = b * (Z.card : ℝ)
  in_YZ : ∀ z ∈ Z, ((inNbhd D z ∩ Y).card : ℝ) = b * (Y.card : ℝ)
  out_ZX : ∀ z ∈ Z, ((outNbhd D z ∩ X).card : ℝ) = c * (X.card : ℝ)
  in_ZX : ∀ x ∈ X, ((inNbhd D x ∩ Z).card : ℝ) = c * (Z.card : ℝ)
  out_YX : ∀ y ∈ Y, ((outNbhd D y ∩ X).card : ℝ) = f * (X.card : ℝ)
  in_YX : ∀ x ∈ X, ((inNbhd D x ∩ Y).card : ℝ) = f * (Y.card : ℝ)
  ha : (2 / 5 : ℝ) < a
  hb : (2 / 5 : ℝ) < b
  hc : (2 / 5 : ℝ) < c
  h2af : (1 : ℝ) < 2 * a + f

namespace DenseBridgeData

variable [Fintype V] [DecidableEq V] {D : Digraph V} (B : DenseBridgeData D)

lemma isOriented (B : DenseBridgeData D) : IsOriented D := isOriented_of_qFree (by omega) B.qFree3

lemma no_triangle (B : DenseBridgeData D) {u v w : V}
    (huv : D.adj u v) (hvw : D.adj v w) (hwu : D.adj w u) : False :=
  B.qFree3 3 (by omega) le_rfl ⟨u, ⟨v, huv, ⟨w, hvw, ⟨u, hwu, rfl⟩⟩⟩⟩

lemma nX_pos : (0 : ℝ) < (B.X.card : ℝ) := Nat.cast_pos.mpr B.X_nonempty.card_pos
lemma nY_pos : (0 : ℝ) < (B.Y.card : ℝ) := Nat.cast_pos.mpr B.Y_nonempty.card_pos
lemma nZ_pos : (0 : ℝ) < (B.Z.card : ℝ) := Nat.cast_pos.mpr B.Z_nonempty.card_pos

lemma ha_pos : 0 < B.a := by linarith [B.ha]
lemma hb_pos : 0 < B.b := by linarith [B.hb]
lemma hc_pos : 0 < B.c := by linarith [B.hc]

lemma hf_nonneg : 0 ≤ B.f := by
  obtain ⟨x, hx⟩ := B.X_nonempty
  have h := B.in_YX x hx
  have hnn : (0 : ℝ) ≤ ((inNbhd D x ∩ B.Y).card : ℝ) := Nat.cast_nonneg _
  nlinarith [B.nY_pos]

lemma ha_le_one : B.a ≤ 1 := by
  obtain ⟨x, hx⟩ := B.X_nonempty
  have h := B.out_XY x hx
  have hle : ((outNbhd D x ∩ B.Y).card : ℝ) ≤ (B.Y.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  nlinarith [B.nY_pos]

lemma mem_blocks (v : V) : v ∈ B.X ∨ v ∈ B.Y ∨ v ∈ B.Z := by
  have hv : v ∈ B.X ∪ B.Y ∪ B.Z := by rw [B.cover]; exact Finset.mem_univ v
  rcases Finset.mem_union.1 hv with hXY | hZ
  · rcases Finset.mem_union.1 hXY with hX | hY
    · exact Or.inl hX
    · exact Or.inr (Or.inl hY)
  · exact Or.inr (Or.inr hZ)

lemma sum_univ_blocks (g : V → ℝ) :
    ∑ v : V, g v = (∑ v ∈ B.X, g v) + (∑ v ∈ B.Y, g v) + (∑ v ∈ B.Z, g v) := by
  have hdisj_XY_Z : Disjoint (B.X ∪ B.Y) B.Z :=
    Finset.disjoint_union_left.2 ⟨B.disj_ZX.symm, B.disj_YZ⟩
  rw [← B.cover, Finset.sum_union hdisj_XY_Z, Finset.sum_union B.disj_XY]

lemma sum_inter_blocks (S : Finset V) (g : V → ℝ) :
    ∑ v ∈ S, g v =
      (∑ v ∈ S ∩ B.X, g v) + (∑ v ∈ S ∩ B.Y, g v) + (∑ v ∈ S ∩ B.Z, g v) := by
  have hunion : (S ∩ B.X) ∪ (S ∩ B.Y) ∪ (S ∩ B.Z) = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases B.mem_blocks v with hX | hY | hZ
      · exact Or.inl (Or.inl ⟨h, hX⟩)
      · exact Or.inl (Or.inr ⟨h, hY⟩)
      · exact Or.inr ⟨h, hZ⟩
  have hd1 : Disjoint (S ∩ B.X) (S ∩ B.Y) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right B.disj_XY)
  have hd2 : Disjoint ((S ∩ B.X) ∪ (S ∩ B.Y)) (S ∩ B.Z) :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right B.disj_ZX.symm),
       Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right B.disj_YZ)⟩
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hd2, Finset.sum_union hd1]

end DenseBridgeData

/-- Forward `Y`-neighborhood `U_x = O(x) ∩ Y` of a vertex `x`. -/
noncomputable def bridgeU [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) (x : V) : Finset V :=
  outNbhd D x ∩ B.Y

/-- Backward `Z`-neighborhood `W_x = I(x) ∩ Z` of a vertex `x`. -/
noncomputable def bridgeW [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) (x : V) : Finset V :=
  inNbhd D x ∩ B.Z

/-- **Overlap Equivalence & Transitivity (Astra #126 §5.1):**
For every `x, x' ∈ X`:
1. `(U_x ∩ U_{x'}).Nonempty → (2 * c + b - 1) * |Z| ≤ |W_x ∩ W_{x'}|` (strictly positive);
2. `(W_x ∩ W_{x'}).Nonempty → (2 * a + b - 1) * |Y| ≤ |U_x ∩ U_{x'}|` (strictly positive);
3. `(U_x ∩ U_{x'}).Nonempty ↔ (W_x ∩ W_{x'}).Nonempty`;
4. Transitivity via `3 * a + 2 * b > 2`: overlap on `U` is an equivalence relation on `X`. -/
theorem overlap_iff [Fintype V] [DecidableEq V] {D : Digraph V} (B : DenseBridgeData D) :
    (∀ x ∈ B.X, ∀ x' ∈ B.X, (bridgeU B x ∩ bridgeU B x').Nonempty →
      (2 * B.c + B.b - 1) * (B.Z.card : ℝ) ≤ ((bridgeW B x ∩ bridgeW B x').card : ℝ)) ∧
    (∀ x ∈ B.X, ∀ x' ∈ B.X, (bridgeW B x ∩ bridgeW B x').Nonempty →
      (2 * B.a + B.b - 1) * (B.Y.card : ℝ) ≤ ((bridgeU B x ∩ bridgeU B x').card : ℝ)) ∧
    (∀ x ∈ B.X, ∀ x' ∈ B.X,
      (bridgeU B x ∩ bridgeU B x').Nonempty ↔ (bridgeW B x ∩ bridgeW B x').Nonempty) ∧
    (∀ x ∈ B.X, ∀ x' ∈ B.X, ∀ x'' ∈ B.X,
      (bridgeU B x ∩ bridgeU B x').Nonempty → (bridgeU B x' ∩ bridgeU B x'').Nonempty →
      (bridgeU B x ∩ bridgeU B x'').Nonempty) := by
  have h1 : ∀ x ∈ B.X, ∀ x' ∈ B.X, (bridgeU B x ∩ bridgeU B x').Nonempty →
      (2 * B.c + B.b - 1) * (B.Z.card : ℝ) ≤ ((bridgeW B x ∩ bridgeW B x').card : ℝ) := by
    intro x hx x' hx' ⟨y, hy⟩
    rcases Finset.mem_inter.1 hy with ⟨hyx, hyx'⟩
    have hyY : y ∈ B.Y := (Finset.mem_inter.1 hyx).2
    have hxy : D.adj x y := mem_outNbhd.1 (Finset.mem_inter.1 hyx).1
    have hx'y : D.adj x' y := mem_outNbhd.1 (Finset.mem_inter.1 hyx').1
    let S : Finset V := outNbhd D y ∩ B.Z
    have hdisj : Disjoint S (bridgeW B x ∪ bridgeW B x') := by
      rw [Finset.disjoint_left]
      intro z hzS hzW
      have hyz : D.adj y z := mem_outNbhd.1 (Finset.mem_inter.1 hzS).1
      rcases Finset.mem_union.1 hzW with hzx | hzx'
      · exact B.no_triangle hxy hyz (mem_inNbhd.1 (Finset.mem_inter.1 hzx).1)
      · exact B.no_triangle hx'y hyz (mem_inNbhd.1 (Finset.mem_inter.1 hzx').1)
    have hsub : S ∪ (bridgeW B x ∪ bridgeW B x') ⊆ B.Z :=
      Finset.union_subset Finset.inter_subset_right
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hcard_le : S.card + (bridgeW B x ∪ bridgeW B x').card ≤ B.Z.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hie := Finset.card_union_add_card_inter (bridgeW B x) (bridgeW B x')
    have hR : (S.card : ℝ) + ((bridgeW B x).card : ℝ) + ((bridgeW B x').card : ℝ) ≤
        (B.Z.card : ℝ) + ((bridgeW B x ∩ bridgeW B x').card : ℝ) := by
      exact_mod_cast (show S.card + (bridgeW B x).card + (bridgeW B x').card ≤
        B.Z.card + (bridgeW B x ∩ bridgeW B x').card by omega)
    rw [B.out_YZ y hyY, show ((bridgeW B x).card : ℝ) = B.c * (B.Z.card : ℝ) from B.in_ZX x hx,
      show ((bridgeW B x').card : ℝ) = B.c * (B.Z.card : ℝ) from B.in_ZX x' hx'] at hR
    linarith
  have h2 : ∀ x ∈ B.X, ∀ x' ∈ B.X, (bridgeW B x ∩ bridgeW B x').Nonempty →
      (2 * B.a + B.b - 1) * (B.Y.card : ℝ) ≤ ((bridgeU B x ∩ bridgeU B x').card : ℝ) := by
    intro x hx x' hx' ⟨z, hz⟩
    rcases Finset.mem_inter.1 hz with ⟨hzx, hzx'⟩
    have hzZ : z ∈ B.Z := (Finset.mem_inter.1 hzx).2
    have hzx_adj : D.adj z x := mem_inNbhd.1 (Finset.mem_inter.1 hzx).1
    have hzx'_adj : D.adj z x' := mem_inNbhd.1 (Finset.mem_inter.1 hzx').1
    let T : Finset V := inNbhd D z ∩ B.Y
    have hdisj : Disjoint T (bridgeU B x ∪ bridgeU B x') := by
      rw [Finset.disjoint_left]
      intro y hyT hyU
      have hyz : D.adj y z := mem_inNbhd.1 (Finset.mem_inter.1 hyT).1
      rcases Finset.mem_union.1 hyU with hxy | hx'y
      · exact B.no_triangle (mem_outNbhd.1 (Finset.mem_inter.1 hxy).1) hyz hzx_adj
      · exact B.no_triangle (mem_outNbhd.1 (Finset.mem_inter.1 hx'y).1) hyz hzx'_adj
    have hsub : T ∪ (bridgeU B x ∪ bridgeU B x') ⊆ B.Y :=
      Finset.union_subset Finset.inter_subset_right
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hcard_le : T.card + (bridgeU B x ∪ bridgeU B x').card ≤ B.Y.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hie := Finset.card_union_add_card_inter (bridgeU B x) (bridgeU B x')
    have hR : (T.card : ℝ) + ((bridgeU B x).card : ℝ) + ((bridgeU B x').card : ℝ) ≤
        (B.Y.card : ℝ) + ((bridgeU B x ∩ bridgeU B x').card : ℝ) := by
      exact_mod_cast (show T.card + (bridgeU B x).card + (bridgeU B x').card ≤
        B.Y.card + (bridgeU B x ∩ bridgeU B x').card by omega)
    rw [B.in_YZ z hzZ, show ((bridgeU B x).card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x hx,
      show ((bridgeU B x').card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x' hx'] at hR
    linarith
  have hiff : ∀ x ∈ B.X, ∀ x' ∈ B.X,
      (bridgeU B x ∩ bridgeU B x').Nonempty ↔ (bridgeW B x ∩ bridgeW B x').Nonempty := by
    intro x hx x' hx'
    constructor
    · intro hU
      have hlb := h1 x hx x' hx' hU
      have hpos : (0 : ℝ) < (2 * B.c + B.b - 1) * (B.Z.card : ℝ) :=
        mul_pos (by linarith [B.hb, B.hc]) B.nZ_pos
      exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le hpos hlb))
    · intro hW
      have hlb := h2 x hx x' hx' hW
      have hpos : (0 : ℝ) < (2 * B.a + B.b - 1) * (B.Y.card : ℝ) :=
        mul_pos (by linarith [B.ha, B.hb]) B.nY_pos
      exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le hpos hlb))
  have htrans : ∀ x ∈ B.X, ∀ x' ∈ B.X, ∀ x'' ∈ B.X,
      (bridgeU B x ∩ bridgeU B x').Nonempty → (bridgeU B x' ∩ bridgeU B x'').Nonempty →
      (bridgeU B x ∩ bridgeU B x'').Nonempty := by
    intro x hx x' hx' x'' hx'' h12 h23
    have hlb1 := h2 x hx x' hx' ((hiff x hx x' hx').1 h12)
    have hlb2 := h2 x' hx' x'' hx'' ((hiff x' hx' x'' hx'').1 h23)
    let A : Finset V := bridgeU B x ∩ bridgeU B x'
    let C : Finset V := bridgeU B x' ∩ bridgeU B x''
    have hsub : A ∪ C ⊆ bridgeU B x' :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
    have hie := Finset.card_union_add_card_inter A C
    have hle : (A ∪ C).card ≤ (bridgeU B x').card := Finset.card_le_card hsub
    have hR : (A.card : ℝ) + (C.card : ℝ) ≤ ((bridgeU B x').card : ℝ) + ((A ∩ C).card : ℝ) := by
      exact_mod_cast (show A.card + C.card ≤ (bridgeU B x').card + (A ∩ C).card by omega)
    rw [show ((bridgeU B x').card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x' hx'] at hR
    have hpos : (0 : ℝ) < (3 * B.a + 2 * B.b - 2) * (B.Y.card : ℝ) :=
      mul_pos (by linarith [B.ha, B.hb]) B.nY_pos
    have hAC_pos : (0 : ℝ) < ((A ∩ C).card : ℝ) := by linarith
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hAC_pos)
    rcases Finset.mem_inter.1 hy with ⟨hyA, hyC⟩
    exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hyA).1, (Finset.mem_inter.1 hyC).2⟩⟩
  exact ⟨h1, h2, hiff, htrans⟩

/-- Bundled equal-halves decomposition of a `DenseBridgeData D` (Theorem 5.1). -/
structure DenseBridgeHalves [Fintype V] [DecidableEq V] {D : Digraph V} (B : DenseBridgeData D) where
  X₀ : Finset V
  X₁ : Finset V
  Y₀ : Finset V
  Y₁ : Finset V
  Z₀ : Finset V
  Z₁ : Finset V
  X_disj : Disjoint X₀ X₁
  X_union : X₀ ∪ X₁ = B.X
  Y_disj : Disjoint Y₀ Y₁
  Y_union : Y₀ ∪ Y₁ = B.Y
  Z_disj : Disjoint Z₀ Z₁
  Z_union : Z₀ ∪ Z₁ = B.Z
  X₀_ne : X₀.Nonempty
  X₁_ne : X₁.Nonempty
  Y₀_ne : Y₀.Nonempty
  Y₁_ne : Y₁.Nonempty
  Z₀_ne : Z₀.Nonempty
  Z₁_ne : Z₁.Nonempty
  X₀_card : 2 * X₀.card = B.X.card
  X₁_card : 2 * X₁.card = B.X.card
  Y₀_card : 2 * Y₀.card = B.Y.card
  Y₁_card : 2 * Y₁.card = B.Y.card
  Z₀_card : 2 * Z₀.card = B.Z.card
  Z₁_card : 2 * Z₁.card = B.Z.card
  no_X0_Y1 : ∀ x ∈ X₀, ∀ y ∈ Y₁, ¬ D.adj x y
  no_X1_Y0 : ∀ x ∈ X₁, ∀ y ∈ Y₀, ¬ D.adj x y
  no_Y0_Z0 : ∀ y ∈ Y₀, ∀ z ∈ Z₀, ¬ D.adj y z
  no_Y1_Z1 : ∀ y ∈ Y₁, ∀ z ∈ Z₁, ¬ D.adj y z
  no_Z0_X1 : ∀ z ∈ Z₀, ∀ x ∈ X₁, ¬ D.adj z x
  no_Z1_X0 : ∀ z ∈ Z₁, ∀ x ∈ X₀, ¬ D.adj z x
  ha_le_half : B.a ≤ 1 / 2
  hb_le_half : B.b ≤ 1 / 2
  hc_le_half : B.c ≤ 1 / 2
  no_X0_X1 : ∀ x ∈ X₀, ∀ x' ∈ X₁, ¬ D.adj x x'
  no_X1_X0 : ∀ x ∈ X₁, ∀ x' ∈ X₀, ¬ D.adj x x'
  no_Y0_Y1 : ∀ y ∈ Y₀, ∀ y' ∈ Y₁, ¬ D.adj y y'
  no_Y1_Y0 : ∀ y ∈ Y₁, ∀ y' ∈ Y₀, ¬ D.adj y y'

private noncomputable def canonX0 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.X.filter fun x => (bridgeU B B.X_nonempty.choose ∩ bridgeU B x).Nonempty

private noncomputable def canonX1 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.X \ canonX0 B

private noncomputable def canonY0 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.Y.filter fun y => ∃ x ∈ canonX0 B, D.adj x y

private noncomputable def canonY1 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.Y.filter fun y => ∃ x ∈ canonX1 B, D.adj x y

private noncomputable def canonZ0 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.Z.filter fun z => ∃ x ∈ canonX0 B, D.adj z x

private noncomputable def canonZ1 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : Finset V :=
  B.Z.filter fun z => ∃ x ∈ canonX1 B, D.adj z x

private theorem canon_basic_and_forward [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) :
    Disjoint (canonX0 B) (canonX1 B) ∧ canonX0 B ∪ canonX1 B = B.X ∧
    Disjoint (canonY0 B) (canonY1 B) ∧ canonY0 B ∪ canonY1 B = B.Y ∧
    Disjoint (canonZ0 B) (canonZ1 B) ∧ canonZ0 B ∪ canonZ1 B = B.Z ∧
    (canonX0 B).Nonempty ∧ (canonX1 B).Nonempty ∧
    (canonY0 B).Nonempty ∧ (canonY1 B).Nonempty ∧
    (canonZ0 B).Nonempty ∧ (canonZ1 B).Nonempty ∧
    (∀ x ∈ canonX0 B, ∀ y ∈ canonY1 B, ¬ D.adj x y) ∧
    (∀ x ∈ canonX1 B, ∀ y ∈ canonY0 B, ¬ D.adj x y) ∧
    (∀ z ∈ canonZ0 B, ∀ x ∈ canonX1 B, ¬ D.adj z x) ∧
    (∀ z ∈ canonZ1 B, ∀ x ∈ canonX0 B, ¬ D.adj z x) ∧
    (∀ y ∈ canonY0 B, ∀ z ∈ canonZ0 B, ¬ D.adj y z) ∧
    (∀ y ∈ canonY1 B, ∀ z ∈ canonZ1 B, ¬ D.adj y z) ∧
    ((canonX0 B).card : ℝ) * (B.Y.card : ℝ) = ((canonY0 B).card : ℝ) * (B.X.card : ℝ) ∧
    ((canonZ0 B).card : ℝ) * (B.X.card : ℝ) = ((canonX0 B).card : ℝ) * (B.Z.card : ℝ) ∧
    ((canonZ1 B).card : ℝ) * (B.X.card : ℝ) = ((canonX1 B).card : ℝ) * (B.Z.card : ℝ) ∧
    (∀ x ∈ canonX0 B, ∀ x' ∈ canonX1 B, Disjoint (bridgeU B x) (bridgeU B x')) := by
  obtain ⟨_, hlbU, hiff, htrans⟩ := overlap_iff B
  let x₀ : V := B.X_nonempty.choose
  have hx₀ : x₀ ∈ B.X := B.X_nonempty.choose_spec
  let X₀ : Finset V := canonX0 B
  let X₁ : Finset V := canonX1 B
  have hX_disj : Disjoint X₀ X₁ := disjoint_sdiff_self_right
  have hX_union : X₀ ∪ X₁ = B.X := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hX₀_sub : X₀ ⊆ B.X := Finset.filter_subset _ _
  have hX₁_sub : X₁ ⊆ B.X := Finset.sdiff_subset
  have hx₀_in_X₀ : x₀ ∈ X₀ := by
    refine Finset.mem_filter.2 ⟨hx₀, ?_⟩
    rw [Finset.inter_self]
    have hpos : (0 : ℝ) < ((bridgeU B x₀).card : ℝ) := by
      rw [show ((bridgeU B x₀).card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x₀ hx₀]
      exact mul_pos B.ha_pos B.nY_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hX₀_ne : X₀.Nonempty := ⟨x₀, hx₀_in_X₀⟩
  have hX₁_ne : X₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x' ∈ B.X, (2 * B.a + B.b - 1) * (B.Y.card : ℝ) ≤
        ((bridgeU B x₀ ∩ bridgeU B x').card : ℝ) := by
      intro x' hx'
      have hx'0 : x' ∈ X₀ := by
        have : x' ∈ X₀ ∪ X₁ := by rw [hX_union]; exact hx'
        simpa [hemp] using this
      have hov : (bridgeU B x₀ ∩ bridgeU B x').Nonempty := (Finset.mem_filter.1 hx'0).2
      exact hlbU x₀ hx₀ x' hx' ((hiff x₀ hx₀ x' hx').1 hov)
    have hsum_lb : (2 * B.a + B.b - 1) * (B.X.card : ℝ) * (B.Y.card : ℝ) ≤
        ∑ x' ∈ B.X, ((bridgeU B x₀ ∩ bridgeU B x').card : ℝ) := by
      calc (2 * B.a + B.b - 1) * (B.X.card : ℝ) * (B.Y.card : ℝ)
          = ∑ _x' ∈ B.X, (2 * B.a + B.b - 1) * (B.Y.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x' ∈ B.X, ((bridgeU B x₀ ∩ bridgeU B x').card : ℝ) := Finset.sum_le_sum hall
    have hsum_eq : ∑ x' ∈ B.X, ((bridgeU B x₀ ∩ bridgeU B x').card : ℝ) =
        B.a ^ 2 * (B.X.card : ℝ) * (B.Y.card : ℝ) := by
      have hpt : ∀ x' ∈ B.X, ((bridgeU B x₀ ∩ bridgeU B x').card : ℝ) =
          ∑ y ∈ bridgeU B x₀, if D.adj x' y then (1 : ℝ) else 0 := by
        intro x' _
        have hfilt : bridgeU B x₀ ∩ bridgeU B x' = (bridgeU B x₀).filter fun y => D.adj x' y := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_filter, bridgeU, mem_outNbhd]
          tauto
        rw [hfilt, Finset.sum_boole]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      have hinner : ∀ y ∈ bridgeU B x₀,
          (∑ x' ∈ B.X, if D.adj x' y then (1 : ℝ) else 0) = B.a * (B.X.card : ℝ) := by
        intro y hy
        have hyY : y ∈ B.Y := (Finset.mem_inter.1 hy).2
        have hfilt : inNbhd D y ∩ B.X = B.X.filter fun x' => D.adj x' y := by
          ext x'; simp [mem_inNbhd, and_comm]
        rw [Finset.sum_boole, ← hfilt, B.in_XY y hyY]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
        show ((bridgeU B x₀).card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x₀ hx₀]
      ring
    have hineq : 2 * B.a + B.b - 1 ≤ B.a ^ 2 := by
      have hXY_pos : (0 : ℝ) < (B.X.card : ℝ) * (B.Y.card : ℝ) := mul_pos B.nX_pos B.nY_pos
      nlinarith only [hsum_lb, hsum_eq, hXY_pos]
    have hsq : (1 - B.a) ^ 2 < 2 / 5 := by nlinarith only [B.ha, B.ha_le_one]
    have hrel : B.b ≤ (1 - B.a) ^ 2 := by nlinarith only [hineq]
    linarith only [hrel, hsq, B.hb]
  have hU_disj : ∀ x ∈ X₀, ∀ x' ∈ X₁, Disjoint (bridgeU B x) (bridgeU B x') := by
    intro x hx x' hx'
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hov : (bridgeU B x ∩ bridgeU B x').Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have hx_ov : (bridgeU B x₀ ∩ bridgeU B x).Nonempty := (Finset.mem_filter.1 hx).2
    have hx'_ov : (bridgeU B x₀ ∩ bridgeU B x').Nonempty :=
      htrans x₀ hx₀ x (hX₀_sub hx) x' (hX₁_sub hx') hx_ov hov
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_filter.2 ⟨hX₁_sub hx', hx'_ov⟩)
  have hW_disj : ∀ x ∈ X₀, ∀ x' ∈ X₁, Disjoint (bridgeW B x) (bridgeW B x') := by
    intro x hx x' hx'
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hovW : (bridgeW B x ∩ bridgeW B x').Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have hovU : (bridgeU B x ∩ bridgeU B x').Nonempty :=
      (hiff x (hX₀_sub hx) x' (hX₁_sub hx')).2 hovW
    exact Finset.disjoint_iff_inter_eq_empty.1 (hU_disj x hx x' hx') |>
      fun he => hovU.ne_empty he
  let Y₀ : Finset V := canonY0 B
  let Y₁ : Finset V := canonY1 B
  let Z₀ : Finset V := canonZ0 B
  let Z₁ : Finset V := canonZ1 B
  have hY_disj : Disjoint Y₀ Y₁ := by
    rw [Finset.disjoint_left]
    rintro y hy0 hy1
    rcases (Finset.mem_filter.1 hy0) with ⟨hyY, x, hx0, hxy⟩
    rcases (Finset.mem_filter.1 hy1) with ⟨_, x', hx1, hx'y⟩
    exact Finset.disjoint_left.1 (hU_disj x hx0 x' hx1)
      (Finset.mem_inter.2 ⟨mem_outNbhd.2 hxy, hyY⟩)
      (Finset.mem_inter.2 ⟨mem_outNbhd.2 hx'y, hyY⟩)
  have hY_union : Y₀ ∪ Y₁ = B.Y := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Y₀, Y₁, canonY0, canonY1]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hyY
      have hpos : (0 : ℝ) < ((inNbhd D y ∩ B.X).card : ℝ) := by
        rw [B.in_XY y hyY]; exact mul_pos B.ha_pos B.nX_pos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hx with ⟨hxy, hxX⟩
      have hxy' : D.adj x y := mem_inNbhd.1 hxy
      have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact hxX
      rcases Finset.mem_union.1 hx01 with hx0 | hx1
      · exact Or.inl ⟨hyY, x, hx0, hxy'⟩
      · exact Or.inr ⟨hyY, x, hx1, hxy'⟩
  have hZ_disj : Disjoint Z₀ Z₁ := by
    rw [Finset.disjoint_left]
    rintro z hz0 hz1
    rcases (Finset.mem_filter.1 hz0) with ⟨hzZ, x, hx0, hzx⟩
    rcases (Finset.mem_filter.1 hz1) with ⟨_, x', hx1, hzx'⟩
    exact Finset.disjoint_left.1 (hW_disj x hx0 x' hx1)
      (Finset.mem_inter.2 ⟨mem_inNbhd.2 hzx, hzZ⟩)
      (Finset.mem_inter.2 ⟨mem_inNbhd.2 hzx', hzZ⟩)
  have hZ_union : Z₀ ∪ Z₁ = B.Z := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Z₀, Z₁, canonZ0, canonZ1]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hzZ
      have hpos : (0 : ℝ) < ((outNbhd D z ∩ B.X).card : ℝ) := by
        rw [B.out_ZX z hzZ]; exact mul_pos B.hc_pos B.nX_pos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hx with ⟨hzx, hxX⟩
      have hzx' : D.adj z x := mem_outNbhd.1 hzx
      have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact hxX
      rcases Finset.mem_union.1 hx01 with hx0 | hx1
      · exact Or.inl ⟨hzZ, x, hx0, hzx'⟩
      · exact Or.inr ⟨hzZ, x, hx1, hzx'⟩
  have hno_X0_Y1 : ∀ x ∈ X₀, ∀ y ∈ Y₁, ¬ D.adj x y := fun x hx y hy hxy =>
    Finset.disjoint_left.1 hY_disj
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, x, hx, hxy⟩) hy
  have hno_X1_Y0 : ∀ x ∈ X₁, ∀ y ∈ Y₀, ¬ D.adj x y := fun x hx y hy hxy =>
    Finset.disjoint_left.1 hY_disj hy
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, x, hx, hxy⟩)
  have hno_Z0_X1 : ∀ z ∈ Z₀, ∀ x ∈ X₁, ¬ D.adj z x := fun z hz x hx hzx =>
    Finset.disjoint_left.1 hZ_disj hz
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, x, hx, hzx⟩)
  have hno_Z1_X0 : ∀ z ∈ Z₁, ∀ x ∈ X₀, ¬ D.adj z x := fun z hz x hx hzx =>
    Finset.disjoint_left.1 hZ_disj
      (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, x, hx, hzx⟩) hz
  have hratio_XY : ∀ (Xi Yi : Finset V), Xi ⊆ B.X → Yi ⊆ B.Y →
      (∀ x ∈ Xi, outNbhd D x ∩ B.Y ⊆ Yi) →
      (∀ y ∈ Yi, inNbhd D y ∩ B.X ⊆ Xi) →
      (Xi.card : ℝ) * (B.Y.card : ℝ) = (Yi.card : ℝ) * (B.X.card : ℝ) := by
    intro Xi Yi hXi hYi hout hin
    have hdc := double_count_bipartite D Xi Yi
    have hL : ∑ x ∈ Xi, ((outNbhd D x ∩ Yi).card : ℝ) = (Xi.card : ℝ) * (B.a * (B.Y.card : ℝ)) := by
      have hpt : ∀ x ∈ Xi, ((outNbhd D x ∩ Yi).card : ℝ) = B.a * (B.Y.card : ℝ) := by
        intro x hx
        have heq : outNbhd D x ∩ Yi = outNbhd D x ∩ B.Y := by
          ext y; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hYi h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hout x hx (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.out_XY x (hXi hx)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ y ∈ Yi, ((inNbhd D y ∩ Xi).card : ℝ) = (Yi.card : ℝ) * (B.a * (B.X.card : ℝ)) := by
      have hpt : ∀ y ∈ Yi, ((inNbhd D y ∩ Xi).card : ℝ) = B.a * (B.X.card : ℝ) := by
        intro y hy
        have heq : inNbhd D y ∩ Xi = inNbhd D y ∩ B.X := by
          ext x; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hXi h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hin y hy (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.in_XY y (hYi hy)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR] at hdc
    have hmul : B.a * ((Xi.card : ℝ) * (B.Y.card : ℝ)) = B.a * ((Yi.card : ℝ) * (B.X.card : ℝ)) := by linarith
    exact mul_left_cancel₀ B.ha_pos.ne' hmul
  have hratio_ZX : ∀ (Zi Xi : Finset V), Zi ⊆ B.Z → Xi ⊆ B.X →
      (∀ z ∈ Zi, outNbhd D z ∩ B.X ⊆ Xi) →
      (∀ x ∈ Xi, inNbhd D x ∩ B.Z ⊆ Zi) →
      (Zi.card : ℝ) * (B.X.card : ℝ) = (Xi.card : ℝ) * (B.Z.card : ℝ) := by
    intro Zi Xi hZi hXi hout hin
    have hdc := double_count_bipartite D Zi Xi
    have hL : ∑ z ∈ Zi, ((outNbhd D z ∩ Xi).card : ℝ) = (Zi.card : ℝ) * (B.c * (B.X.card : ℝ)) := by
      have hpt : ∀ z ∈ Zi, ((outNbhd D z ∩ Xi).card : ℝ) = B.c * (B.X.card : ℝ) := by
        intro z hz
        have heq : outNbhd D z ∩ Xi = outNbhd D z ∩ B.X := by
          ext x; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hXi h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hout z hz (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.out_ZX z (hZi hz)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ x ∈ Xi, ((inNbhd D x ∩ Zi).card : ℝ) = (Xi.card : ℝ) * (B.c * (B.Z.card : ℝ)) := by
      have hpt : ∀ x ∈ Xi, ((inNbhd D x ∩ Zi).card : ℝ) = B.c * (B.Z.card : ℝ) := by
        intro x hx
        have heq : inNbhd D x ∩ Zi = inNbhd D x ∩ B.Z := by
          ext z; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hZi h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hin x hx (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.in_ZX x (hXi hx)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR] at hdc
    have hmul : B.c * ((Zi.card : ℝ) * (B.X.card : ℝ)) = B.c * ((Xi.card : ℝ) * (B.Z.card : ℝ)) := by linarith
    exact mul_left_cancel₀ B.hc_pos.ne' hmul
  have hY₀_sub : Y₀ ⊆ B.Y := Finset.filter_subset _ _
  have hY₁_sub : Y₁ ⊆ B.Y := Finset.filter_subset _ _
  have hZ₀_sub : Z₀ ⊆ B.Z := Finset.filter_subset _ _
  have hZ₁_sub : Z₁ ⊆ B.Z := Finset.filter_subset _ _
  have hout_X0 : ∀ x ∈ X₀, outNbhd D x ∩ B.Y ⊆ Y₀ := fun x hx y hy =>
    Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hy).2, x, hx, mem_outNbhd.1 (Finset.mem_inter.1 hy).1⟩
  have hout_X1 : ∀ x ∈ X₁, outNbhd D x ∩ B.Y ⊆ Y₁ := fun x hx y hy =>
    Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hy).2, x, hx, mem_outNbhd.1 (Finset.mem_inter.1 hy).1⟩
  have hin_Y0 : ∀ y ∈ Y₀, inNbhd D y ∩ B.X ⊆ X₀ := fun y hy x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact h0
    · exact (hno_X1_Y0 x h1 y hy (mem_inNbhd.1 (Finset.mem_inter.1 hx).1)).elim
  have hin_Y1 : ∀ y ∈ Y₁, inNbhd D y ∩ B.X ⊆ X₁ := fun y hy x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact (hno_X0_Y1 x h0 y hy (mem_inNbhd.1 (Finset.mem_inter.1 hx).1)).elim
    · exact h1
  have hin_X0 : ∀ x ∈ X₀, inNbhd D x ∩ B.Z ⊆ Z₀ := fun x hx z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hz).2, x, hx, mem_inNbhd.1 (Finset.mem_inter.1 hz).1⟩
  have hin_X1 : ∀ x ∈ X₁, inNbhd D x ∩ B.Z ⊆ Z₁ := fun x hx z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hz).2, x, hx, mem_inNbhd.1 (Finset.mem_inter.1 hz).1⟩
  have hout_Z0 : ∀ z ∈ Z₀, outNbhd D z ∩ B.X ⊆ X₀ := fun z hz x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact h0
    · exact (hno_Z0_X1 z hz x h1 (mem_outNbhd.1 (Finset.mem_inter.1 hx).1)).elim
  have hout_Z1 : ∀ z ∈ Z₁, outNbhd D z ∩ B.X ⊆ X₁ := fun z hz x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact (hno_Z1_X0 z hz x h0 (mem_outNbhd.1 (Finset.mem_inter.1 hx).1)).elim
    · exact h1
  have hrXY0 := hratio_XY X₀ Y₀ hX₀_sub hY₀_sub hout_X0 hin_Y0
  have hrXY1 := hratio_XY X₁ Y₁ hX₁_sub hY₁_sub hout_X1 hin_Y1
  have hrZX0 := hratio_ZX Z₀ X₀ hZ₀_sub hX₀_sub hout_Z0 hin_X0
  have hrZX1 := hratio_ZX Z₁ X₁ hZ₁_sub hX₁_sub hout_Z1 hin_X1
  have hY₀_ne : Y₀.Nonempty := by
    have hpos : (0 : ℝ) < (Y₀.card : ℝ) * (B.X.card : ℝ) := by
      rw [← hrXY0]; exact mul_pos (Nat.cast_pos.mpr hX₀_ne.card_pos) B.nY_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hpos B.nX_pos.le))
  have hY₁_ne : Y₁.Nonempty := by
    have hpos : (0 : ℝ) < (Y₁.card : ℝ) * (B.X.card : ℝ) := by
      rw [← hrXY1]; exact mul_pos (Nat.cast_pos.mpr hX₁_ne.card_pos) B.nY_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hpos B.nX_pos.le))
  have hZ₀_ne : Z₀.Nonempty := by
    have hpos : (0 : ℝ) < (Z₀.card : ℝ) * (B.X.card : ℝ) := by
      rw [hrZX0]; exact mul_pos (Nat.cast_pos.mpr hX₀_ne.card_pos) B.nZ_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hpos B.nX_pos.le))
  have hZ₁_ne : Z₁.Nonempty := by
    have hpos : (0 : ℝ) < (Z₁.card : ℝ) * (B.X.card : ℝ) := by
      rw [hrZX1]; exact mul_pos (Nat.cast_pos.mpr hX₁_ne.card_pos) B.nZ_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hpos B.nX_pos.le))
  have hX0_ge : B.a * (B.X.card : ℝ) ≤ (X₀.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY₀_ne
    have hle : ((inNbhd D y ∩ B.X).card : ℝ) ≤ (X₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hin_Y0 y hy)
    rwa [B.in_XY y (hY₀_sub hy)] at hle
  have hX1_ge : B.a * (B.X.card : ℝ) ≤ (X₁.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY₁_ne
    have hle : ((inNbhd D y ∩ B.X).card : ℝ) ≤ (X₁.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hin_Y1 y hy)
    rwa [B.in_XY y (hY₁_sub hy)] at hle
  have hX_card_sum : (X₀.card : ℝ) + (X₁.card : ℝ) = (B.X.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hX_disj, hX_union])
  have hX0_lt : (X₀.card : ℝ) < (3 / 5 : ℝ) * (B.X.card : ℝ) := by
    nlinarith only [hX_card_sum, hX1_ge, B.ha, B.nX_pos]
  have hX1_lt : (X₁.card : ℝ) < (3 / 5 : ℝ) * (B.X.card : ℝ) := by
    nlinarith only [hX_card_sum, hX0_ge, B.ha, B.nX_pos]
  have hno_YZ_same : ∀ (Xi Yi Zi : Finset V), Yi ⊆ B.Y → Zi ⊆ B.Z →
      (∀ y ∈ Yi, inNbhd D y ∩ B.X ⊆ Xi) →
      (∀ z ∈ Zi, outNbhd D z ∩ B.X ⊆ Xi) →
      (Xi.card : ℝ) < (3 / 5 : ℝ) * (B.X.card : ℝ) →
      ∀ y ∈ Yi, ∀ z ∈ Zi, ¬ D.adj y z := by
    intro Xi Yi Zi hYi hZi hinY houtZ hXi_lt y hy z hz hyz
    let P : Finset V := inNbhd D y ∩ B.X
    let Q : Finset V := outNbhd D z ∩ B.X
    have hsub : P ∪ Q ⊆ Xi := Finset.union_subset (hinY y hy) (houtZ z hz)
    have hie := Finset.card_union_add_card_inter P Q
    have hle : (P ∪ Q).card ≤ Xi.card := Finset.card_le_card hsub
    have hR : (P.card : ℝ) + (Q.card : ℝ) ≤ (Xi.card : ℝ) + ((P ∩ Q).card : ℝ) := by
      exact_mod_cast (show P.card + Q.card ≤ Xi.card + (P ∩ Q).card by omega)
    rw [show (P.card : ℝ) = B.a * (B.X.card : ℝ) from B.in_XY y (hYi hy),
      show (Q.card : ℝ) = B.c * (B.X.card : ℝ) from B.out_ZX z (hZi hz)] at hR
    have hpos : (0 : ℝ) < ((P ∩ Q).card : ℝ) := by
      nlinarith only [hR, hXi_lt, B.ha, B.hc, B.nX_pos]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    rcases Finset.mem_inter.1 hx with ⟨hxP, hxQ⟩
    exact B.no_triangle (mem_inNbhd.1 (Finset.mem_inter.1 hxP).1) hyz
      (mem_outNbhd.1 (Finset.mem_inter.1 hxQ).1)
  have hno_Y0_Z0 : ∀ y ∈ Y₀, ∀ z ∈ Z₀, ¬ D.adj y z :=
    hno_YZ_same X₀ Y₀ Z₀ hY₀_sub hZ₀_sub hin_Y0 hout_Z0 hX0_lt
  have hno_Y1_Z1 : ∀ y ∈ Y₁, ∀ z ∈ Z₁, ¬ D.adj y z :=
    hno_YZ_same X₁ Y₁ Z₁ hY₁_sub hZ₁_sub hin_Y1 hout_Z1 hX1_lt
  exact ⟨hX_disj, hX_union, hY_disj, hY_union, hZ_disj, hZ_union,
    hX₀_ne, hX₁_ne, hY₀_ne, hY₁_ne, hZ₀_ne, hZ₁_ne,
    hno_X0_Y1, hno_X1_Y0, hno_Z0_X1, hno_Z1_X0, hno_Y0_Z0, hno_Y1_Z1,
    hrXY0, hrZX0, hrZX1, hU_disj⟩

private theorem canon_cards_and_confinement [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) :
    2 * (canonX0 B).card = B.X.card ∧ 2 * (canonX1 B).card = B.X.card ∧
    2 * (canonY0 B).card = B.Y.card ∧ 2 * (canonY1 B).card = B.Y.card ∧
    2 * (canonZ0 B).card = B.Z.card ∧ 2 * (canonZ1 B).card = B.Z.card ∧
    B.a ≤ 1 / 2 ∧ B.b ≤ 1 / 2 ∧ B.c ≤ 1 / 2 ∧
    (∀ x ∈ canonX0 B, ∀ x' ∈ canonX1 B, ¬ D.adj x x') ∧
    (∀ x ∈ canonX1 B, ∀ x' ∈ canonX0 B, ¬ D.adj x x') ∧
    (∀ y ∈ canonY0 B, ∀ y' ∈ canonY1 B, ¬ D.adj y y') ∧
    (∀ y ∈ canonY1 B, ∀ y' ∈ canonY0 B, ¬ D.adj y y') := by
  obtain ⟨hX_disj, hX_union, hY_disj, hY_union, hZ_disj, hZ_union,
    _, _, hY₀_ne, _, hZ₀_ne, _,
    hno_X0_Y1, hno_X1_Y0, hno_Z0_X1, _, hno_Y0_Z0, hno_Y1_Z1,
    hrXY0, hrZX0, hrZX1, hU_disj⟩ := canon_basic_and_forward B
  let X₀ : Finset V := canonX0 B
  let X₁ : Finset V := canonX1 B
  let Y₀ : Finset V := canonY0 B
  let Y₁ : Finset V := canonY1 B
  let Z₀ : Finset V := canonZ0 B
  let Z₁ : Finset V := canonZ1 B
  have hX₀_sub : X₀ ⊆ B.X := Finset.filter_subset _ _
  have hX₁_sub : X₁ ⊆ B.X := Finset.sdiff_subset
  have hY₀_sub : Y₀ ⊆ B.Y := Finset.filter_subset _ _
  have hY₁_sub : Y₁ ⊆ B.Y := Finset.filter_subset _ _
  have hZ₀_sub : Z₀ ⊆ B.Z := Finset.filter_subset _ _
  have hZ₁_sub : Z₁ ⊆ B.Z := Finset.filter_subset _ _
  have hin_Y0 : ∀ y ∈ Y₀, inNbhd D y ∩ B.X ⊆ X₀ := fun y hy x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact h0
    · exact (hno_X1_Y0 x h1 y hy (mem_inNbhd.1 (Finset.mem_inter.1 hx).1)).elim
  have hin_Y1 : ∀ y ∈ Y₁, inNbhd D y ∩ B.X ⊆ X₁ := fun y hy x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact (hno_X0_Y1 x h0 y hy (mem_inNbhd.1 (Finset.mem_inter.1 hx).1)).elim
    · exact h1
  have hout_Z0 : ∀ z ∈ Z₀, outNbhd D z ∩ B.X ⊆ X₀ := fun z hz x hx => by
    have hx01 : x ∈ X₀ ∪ X₁ := by rw [hX_union]; exact (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx01 with h0 | h1
    · exact h0
    · exact (hno_Z0_X1 z hz x h1 (mem_outNbhd.1 (Finset.mem_inter.1 hx).1)).elim
  have hout_Y0_Z1 : ∀ y ∈ Y₀, outNbhd D y ∩ B.Z ⊆ Z₁ := fun y hy z hz => by
    have hz01 : z ∈ Z₀ ∪ Z₁ := by rw [hZ_union]; exact (Finset.mem_inter.1 hz).2
    rcases Finset.mem_union.1 hz01 with h0 | h1
    · exact (hno_Y0_Z0 y hy z h0 (mem_outNbhd.1 (Finset.mem_inter.1 hz).1)).elim
    · exact h1
  have hin_Z1_Y0 : ∀ z ∈ Z₁, inNbhd D z ∩ B.Y ⊆ Y₀ := fun z hz y hy => by
    have hy01 : y ∈ Y₀ ∪ Y₁ := by rw [hY_union]; exact (Finset.mem_inter.1 hy).2
    rcases Finset.mem_union.1 hy01 with h0 | h1
    · exact h0
    · exact (hno_Y1_Z1 y h1 z hz (mem_inNbhd.1 (Finset.mem_inter.1 hy).1)).elim
  have hYZ_eq : (Y₀.card : ℝ) * (B.Z.card : ℝ) = (Z₁.card : ℝ) * (B.Y.card : ℝ) := by
    have hdc := double_count_bipartite D Y₀ Z₁
    have hL : ∑ y ∈ Y₀, ((outNbhd D y ∩ Z₁).card : ℝ) = (Y₀.card : ℝ) * (B.b * (B.Z.card : ℝ)) := by
      have hpt : ∀ y ∈ Y₀, ((outNbhd D y ∩ Z₁).card : ℝ) = B.b * (B.Z.card : ℝ) := by
        intro y hy
        have heq : outNbhd D y ∩ Z₁ = outNbhd D y ∩ B.Z := by
          ext z; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hZ₁_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hout_Y0_Z1 y hy (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.out_YZ y (hY₀_sub hy)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ z ∈ Z₁, ((inNbhd D z ∩ Y₀).card : ℝ) = (Z₁.card : ℝ) * (B.b * (B.Y.card : ℝ)) := by
      have hpt : ∀ z ∈ Z₁, ((inNbhd D z ∩ Y₀).card : ℝ) = B.b * (B.Y.card : ℝ) := by
        intro z hz
        have heq : inNbhd D z ∩ Y₀ = inNbhd D z ∩ B.Y := by
          ext y; simp only [Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hY₀_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hin_Z1_Y0 z hz (Finset.mem_inter.2 ⟨h1, h2⟩)⟩⟩
        rw [heq, B.in_YZ z (hZ₁_sub hz)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR] at hdc
    have hmul : B.b * ((Y₀.card : ℝ) * (B.Z.card : ℝ)) = B.b * ((Z₁.card : ℝ) * (B.Y.card : ℝ)) := by linarith
    exact mul_left_cancel₀ B.hb_pos.ne' hmul
  have hX0_eq_X1 : (X₀.card : ℝ) = (X₁.card : ℝ) := by
    have h1 : (X₀.card : ℝ) * ((B.Y.card : ℝ) * (B.Z.card : ℝ)) =
        (X₁.card : ℝ) * ((B.Y.card : ℝ) * (B.Z.card : ℝ)) := by
      calc (X₀.card : ℝ) * ((B.Y.card : ℝ) * (B.Z.card : ℝ))
          = ((X₀.card : ℝ) * (B.Y.card : ℝ)) * (B.Z.card : ℝ) := by ring
        _ = ((Y₀.card : ℝ) * (B.X.card : ℝ)) * (B.Z.card : ℝ) := by rw [hrXY0]
        _ = ((Y₀.card : ℝ) * (B.Z.card : ℝ)) * (B.X.card : ℝ) := by ring
        _ = ((Z₁.card : ℝ) * (B.Y.card : ℝ)) * (B.X.card : ℝ) := by rw [hYZ_eq]
        _ = ((Z₁.card : ℝ) * (B.X.card : ℝ)) * (B.Y.card : ℝ) := by ring
        _ = ((X₁.card : ℝ) * (B.Z.card : ℝ)) * (B.Y.card : ℝ) := by rw [hrZX1]
        _ = (X₁.card : ℝ) * ((B.Y.card : ℝ) * (B.Z.card : ℝ)) := by ring
    exact mul_right_cancel₀ (mul_pos B.nY_pos B.nZ_pos).ne' h1
  have hX_card_sum : (X₀.card : ℝ) + (X₁.card : ℝ) = (B.X.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hX_disj, hX_union])
  have hX₀_card : 2 * X₀.card = B.X.card := by
    have hR : 2 * (X₀.card : ℝ) = (B.X.card : ℝ) := by linarith
    exact_mod_cast hR
  have hX₁_card : 2 * X₁.card = B.X.card := by
    have hR : 2 * (X₁.card : ℝ) = (B.X.card : ℝ) := by linarith
    exact_mod_cast hR
  have hY₀_card : 2 * Y₀.card = B.Y.card := by
    have hR : (2 * (Y₀.card : ℝ)) * (B.X.card : ℝ) = (B.Y.card : ℝ) * (B.X.card : ℝ) := by
      have hX0R : 2 * (X₀.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast hX₀_card
      calc (2 * (Y₀.card : ℝ)) * (B.X.card : ℝ)
          = 2 * ((Y₀.card : ℝ) * (B.X.card : ℝ)) := by ring
        _ = 2 * ((X₀.card : ℝ) * (B.Y.card : ℝ)) := by rw [← hrXY0]
        _ = (2 * (X₀.card : ℝ)) * (B.Y.card : ℝ) := by ring
        _ = (B.X.card : ℝ) * (B.Y.card : ℝ) := by rw [hX0R]
        _ = (B.Y.card : ℝ) * (B.X.card : ℝ) := by ring
    exact_mod_cast mul_right_cancel₀ B.nX_pos.ne' hR
  have hY₁_card : 2 * Y₁.card = B.Y.card := by
    have hsum : Y₀.card + Y₁.card = B.Y.card := by
      rw [← Finset.card_union_of_disjoint hY_disj, hY_union]
    omega
  have hZ₀_card : 2 * Z₀.card = B.Z.card := by
    have hR : (2 * (Z₀.card : ℝ)) * (B.X.card : ℝ) = (B.Z.card : ℝ) * (B.X.card : ℝ) := by
      have hX0R : 2 * (X₀.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast hX₀_card
      calc (2 * (Z₀.card : ℝ)) * (B.X.card : ℝ)
          = 2 * ((Z₀.card : ℝ) * (B.X.card : ℝ)) := by ring
        _ = 2 * ((X₀.card : ℝ) * (B.Z.card : ℝ)) := by rw [hrZX0]
        _ = (2 * (X₀.card : ℝ)) * (B.Z.card : ℝ) := by ring
        _ = (B.X.card : ℝ) * (B.Z.card : ℝ) := by rw [hX0R]
        _ = (B.Z.card : ℝ) * (B.X.card : ℝ) := by ring
    exact_mod_cast mul_right_cancel₀ B.nX_pos.ne' hR
  have hZ₁_card : 2 * Z₁.card = B.Z.card := by
    have hsum : Z₀.card + Z₁.card = B.Z.card := by
      rw [← Finset.card_union_of_disjoint hZ_disj, hZ_union]
    omega
  have ha_half : B.a ≤ 1 / 2 := by
    obtain ⟨y, hy⟩ := hY₀_ne
    have hle : ((inNbhd D y ∩ B.X).card : ℝ) ≤ (X₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hin_Y0 y hy)
    rw [B.in_XY y (hY₀_sub hy)] at hle
    have hX0R : 2 * (X₀.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast hX₀_card
    nlinarith only [hle, hX0R, B.nX_pos]
  have hb_half : B.b ≤ 1 / 2 := by
    obtain ⟨y, hy⟩ := hY₀_ne
    have hle : ((outNbhd D y ∩ B.Z).card : ℝ) ≤ (Z₁.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hout_Y0_Z1 y hy)
    rw [B.out_YZ y (hY₀_sub hy)] at hle
    have hZ1R : 2 * (Z₁.card : ℝ) = (B.Z.card : ℝ) := by exact_mod_cast hZ₁_card
    nlinarith only [hle, hZ1R, B.nZ_pos]
  have hc_half : B.c ≤ 1 / 2 := by
    obtain ⟨z, hz⟩ := hZ₀_ne
    have hle : ((outNbhd D z ∩ B.X).card : ℝ) ≤ (X₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hout_Z0 z hz)
    rw [B.out_ZX z (hZ₀_sub hz)] at hle
    have hX0R : 2 * (X₀.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast hX₀_card
    nlinarith only [hle, hX0R, B.nX_pos]
  have hconf_X : ∀ (x x' : V), x ∈ B.X → x' ∈ B.X → Disjoint (bridgeU B x) (bridgeU B x') →
      ¬ D.adj x x' := by
    intro x x' hx hx' hdisjU hxx'
    let A : Finset V := bridgeU B x
    let Bp : Finset V := bridgeU B x'
    let Cp : Finset V := inNbhd D x ∩ B.Y
    have hdAC : Disjoint A Cp := by
      rw [Finset.disjoint_left]
      intro y hyA hyC
      exact B.isOriented x y (mem_outNbhd.1 (Finset.mem_inter.1 hyA).1)
        (mem_inNbhd.1 (Finset.mem_inter.1 hyC).1)
    have hdBC : Disjoint Bp Cp := by
      rw [Finset.disjoint_left]
      intro y hyB hyC
      exact B.no_triangle hxx' (mem_outNbhd.1 (Finset.mem_inter.1 hyB).1)
        (mem_inNbhd.1 (Finset.mem_inter.1 hyC).1)
    have hsub : (A ∪ Bp) ∪ Cp ⊆ B.Y :=
      Finset.union_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        Finset.inter_subset_right
    have hcard_le : A.card + Bp.card + Cp.card ≤ B.Y.card := by
      rw [← Finset.card_union_of_disjoint hdisjU,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdAC, hdBC⟩)]
      exact Finset.card_le_card hsub
    have hR : (A.card : ℝ) + (Bp.card : ℝ) + (Cp.card : ℝ) ≤ (B.Y.card : ℝ) := by exact_mod_cast hcard_le
    rw [show (A.card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x hx,
      show (Bp.card : ℝ) = B.a * (B.Y.card : ℝ) from B.out_XY x' hx',
      show (Cp.card : ℝ) = B.f * (B.Y.card : ℝ) from B.in_YX x hx] at hR
    nlinarith only [hR, B.h2af, B.nY_pos]
  have hno_X0_X1 : ∀ x ∈ X₀, ∀ x' ∈ X₁, ¬ D.adj x x' := fun x hx x' hx' =>
    hconf_X x x' (hX₀_sub hx) (hX₁_sub hx') (hU_disj x hx x' hx')
  have hno_X1_X0 : ∀ x ∈ X₁, ∀ x' ∈ X₀, ¬ D.adj x x' := fun x hx x' hx' =>
    hconf_X x x' (hX₁_sub hx) (hX₀_sub hx') (hU_disj x' hx' x hx).symm
  have hconf_Y : ∀ (y y' : V), y ∈ B.Y → y' ∈ B.Y →
      Disjoint (inNbhd D y ∩ B.X) (inNbhd D y' ∩ B.X) → ¬ D.adj y y' := by
    intro y y' hy hy' hdisjI hyy'
    let A : Finset V := inNbhd D y ∩ B.X
    let Bp : Finset V := inNbhd D y' ∩ B.X
    let Cp : Finset V := outNbhd D y' ∩ B.X
    have hdBC : Disjoint Bp Cp := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact B.isOriented x y' (mem_inNbhd.1 (Finset.mem_inter.1 hxB).1)
        (mem_outNbhd.1 (Finset.mem_inter.1 hxC).1)
    have hdAC : Disjoint A Cp := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact B.no_triangle (mem_inNbhd.1 (Finset.mem_inter.1 hxA).1) hyy'
        (mem_outNbhd.1 (Finset.mem_inter.1 hxC).1)
    have hsub : (A ∪ Bp) ∪ Cp ⊆ B.X :=
      Finset.union_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        Finset.inter_subset_right
    have hcard_le : A.card + Bp.card + Cp.card ≤ B.X.card := by
      rw [← Finset.card_union_of_disjoint hdisjI,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdAC, hdBC⟩)]
      exact Finset.card_le_card hsub
    have hR : (A.card : ℝ) + (Bp.card : ℝ) + (Cp.card : ℝ) ≤ (B.X.card : ℝ) := by exact_mod_cast hcard_le
    rw [show (A.card : ℝ) = B.a * (B.X.card : ℝ) from B.in_XY y hy,
      show (Bp.card : ℝ) = B.a * (B.X.card : ℝ) from B.in_XY y' hy',
      show (Cp.card : ℝ) = B.f * (B.X.card : ℝ) from B.out_YX y' hy'] at hR
    nlinarith only [hR, B.h2af, B.nX_pos]
  have hno_Y0_Y1 : ∀ y ∈ Y₀, ∀ y' ∈ Y₁, ¬ D.adj y y' := fun y hy y' hy' =>
    hconf_Y y y' (hY₀_sub hy) (hY₁_sub hy')
      (Finset.disjoint_of_subset_left (hin_Y0 y hy)
        (Finset.disjoint_of_subset_right (hin_Y1 y' hy') hX_disj))
  have hno_Y1_Y0 : ∀ y ∈ Y₁, ∀ y' ∈ Y₀, ¬ D.adj y y' := fun y hy y' hy' =>
    hconf_Y y y' (hY₁_sub hy) (hY₀_sub hy')
      (Finset.disjoint_of_subset_left (hin_Y1 y hy)
        (Finset.disjoint_of_subset_right (hin_Y0 y' hy') hX_disj.symm))
  exact ⟨hX₀_card, hX₁_card, hY₀_card, hY₁_card, hZ₀_card, hZ₁_card,
    ha_half, hb_half, hc_half, hno_X0_X1, hno_X1_X0, hno_Y0_Y1, hno_Y1_Y0⟩

/-- **Exact Equal-Halves Partition & Internal Confinement Construction (Theorem 5.1):**
Constructs the unique equal-halves partition `X₀ ⊔ X₁`, `Y₀ ⊔ Y₁`, `Z₀ ⊔ Z₁` of any
`DenseBridgeData D` together with all forward-flow, density `≤ 1 / 2`, and confinement properties. -/
noncomputable def canonicalHalves [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : DenseBridgeHalves B := by
  have h1 := canon_basic_and_forward B
  have h2 := canon_cards_and_confinement B
  have hX_disj := h1.1; have h1 := h1.2
  have hX_union := h1.1; have h1 := h1.2
  have hY_disj := h1.1; have h1 := h1.2
  have hY_union := h1.1; have h1 := h1.2
  have hZ_disj := h1.1; have h1 := h1.2
  have hZ_union := h1.1; have h1 := h1.2
  have hX₀_ne := h1.1; have h1 := h1.2
  have hX₁_ne := h1.1; have h1 := h1.2
  have hY₀_ne := h1.1; have h1 := h1.2
  have hY₁_ne := h1.1; have h1 := h1.2
  have hZ₀_ne := h1.1; have h1 := h1.2
  have hZ₁_ne := h1.1; have h1 := h1.2
  have hno_X0_Y1 := h1.1; have h1 := h1.2
  have hno_X1_Y0 := h1.1; have h1 := h1.2
  have hno_Z0_X1 := h1.1; have h1 := h1.2
  have hno_Z1_X0 := h1.1; have h1 := h1.2
  have hno_Y0_Z0 := h1.1; have h1 := h1.2
  have hno_Y1_Z1 := h1.1
  have hX₀_card := h2.1; have h2 := h2.2
  have hX₁_card := h2.1; have h2 := h2.2
  have hY₀_card := h2.1; have h2 := h2.2
  have hY₁_card := h2.1; have h2 := h2.2
  have hZ₀_card := h2.1; have h2 := h2.2
  have hZ₁_card := h2.1; have h2 := h2.2
  have ha_half := h2.1; have h2 := h2.2
  have hb_half := h2.1; have h2 := h2.2
  have hc_half := h2.1; have h2 := h2.2
  have hno_X0_X1 := h2.1; have h2 := h2.2
  have hno_X1_X0 := h2.1; have h2 := h2.2
  have hno_Y0_Y1 := h2.1
  have hno_Y1_Y0 := h2.2
  exact
    { X₀ := canonX0 B, X₁ := canonX1 B
      Y₀ := canonY0 B, Y₁ := canonY1 B
      Z₀ := canonZ0 B, Z₁ := canonZ1 B
      X_disj := hX_disj, X_union := hX_union
      Y_disj := hY_disj, Y_union := hY_union
      Z_disj := hZ_disj, Z_union := hZ_union
      X₀_ne := hX₀_ne, X₁_ne := hX₁_ne
      Y₀_ne := hY₀_ne, Y₁_ne := hY₁_ne
      Z₀_ne := hZ₀_ne, Z₁_ne := hZ₁_ne
      X₀_card := hX₀_card, X₁_card := hX₁_card
      Y₀_card := hY₀_card, Y₁_card := hY₁_card
      Z₀_card := hZ₀_card, Z₁_card := hZ₁_card
      no_X0_Y1 := hno_X0_Y1, no_X1_Y0 := hno_X1_Y0
      no_Y0_Z0 := hno_Y0_Z0, no_Y1_Z1 := hno_Y1_Z1
      no_Z0_X1 := hno_Z0_X1, no_Z1_X0 := hno_Z1_X0
      ha_le_half := ha_half, hb_le_half := hb_half, hc_le_half := hc_half
      no_X0_X1 := hno_X0_X1, no_X1_X0 := hno_X1_X0
      no_Y0_Y1 := hno_Y0_Y1, no_Y1_Y0 := hno_Y1_Y0 }

/-- **Equal-Halves Partition Theorem (Theorem 5.1, part 1):**
Every `DenseBridgeData D` has a partition into six equal nonempty halves
`X₀ ⊔ X₁`, `Y₀ ⊔ Y₁`, `Z₀ ⊔ Z₁` with forward arcs restricted to `X_i → Y_i → Z_{1-i} → X_i`
and forward densities `a, b, c ≤ 1 / 2`. -/
theorem two_equal_halves [Fintype V] [DecidableEq V] {D : Digraph V} (B : DenseBridgeData D) :
    Nonempty (DenseBridgeHalves B) ∧ B.a ≤ 1 / 2 ∧ B.b ≤ 1 / 2 ∧ B.c ≤ 1 / 2 :=
  let H := canonicalHalves B
  ⟨⟨H⟩, H.ha_le_half, H.hb_le_half, H.hc_le_half⟩

/-- **Internal Arc Confinement Theorem (Theorem 5.1, part 2):**
No internal arc of `X` or `Y` crosses between the two halves of `H : DenseBridgeHalves B`. -/
theorem confined_internal_arcs [Fintype V] [DecidableEq V] {D : Digraph V}
    {B : DenseBridgeData D} (H : DenseBridgeHalves B) :
    (∀ x ∈ H.X₀, ∀ x' ∈ H.X₁, ¬ D.adj x x') ∧
    (∀ x ∈ H.X₁, ∀ x' ∈ H.X₀, ¬ D.adj x x') ∧
    (∀ y ∈ H.Y₀, ∀ y' ∈ H.Y₁, ¬ D.adj y y') ∧
    (∀ y ∈ H.Y₁, ∀ y' ∈ H.Y₀, ¬ D.adj y y') :=
  ⟨H.no_X0_X1, H.no_X1_X0, H.no_Y0_Y1, H.no_Y1_Y0⟩

/-- **Astra #126 Theorem 5.1 (`WeightedCH D 3` with Zero Internal Regularity):**
Every finite `QFree(3)` 3-block biregular bridge satisfying `min(a, b, c) > 2 / 5` and
`2 * a + f > 1` satisfies `WeightedCH D 3`: for every nonnegative vertex weight `w ≥ 0`,
some vertex `v` satisfies `w v + 3 * w(O(v)) ≤ w(V)`. -/
theorem dense_bridge_weighted_ch3 [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) : WeightedCH D 3 := by
  let H := canonicalHalves B
  intro w hw
  set W : ℝ := mass w Finset.univ
  have hW_nn : 0 ≤ W := mass_nonneg hw Finset.univ
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · -- Zero total mass: every vertex weight vanishes
    obtain ⟨v₀, _⟩ := B.X_nonempty
    have hw0 : ∀ u : V, w u = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).1 hW0.symm u (Finset.mem_univ u)
    refine ⟨v₀, ?_⟩
    simp [mass, hw0, W]
  · -- Positive total mass: normalize to `w' v = w v / W` with total mass `1`
    by_contra hfail
    push Not at hfail
    let w' : V → ℝ := fun v => w v / W
    have hw'_nn : ∀ v : V, 0 ≤ w' v := fun v => div_nonneg (hw v) hW_pos.le
    have hw'_sum : mass w' Finset.univ = 1 := by
      unfold mass w'
      rw [← Finset.sum_div]
      exact div_self hW_pos.ne'
    have hgt1 : ∀ v : V, 1 < w' v + 3 * mass w' (outNbhd D v) := fun v => by
      have hv := hfail v
      have hdiv : W / W < (w v + 3 * mass w (outNbhd D v)) / W := by
        simpa only [Nat.cast_ofNat] using div_lt_div_of_pos_right hv hW_pos
      rw [div_self hW_pos.ne', add_div, mul_div_assoc] at hdiv
      have hm : mass w (outNbhd D v) / W = mass w' (outNbhd D v) := by
        unfold mass w'; rw [Finset.sum_div]
      rwa [hm] at hdiv
    -- Half-averaging lemma for `X_i` (`i = 0, 1`)
    have hhalf_lb : ∀ (Xi Yi : Finset V), Xi.Nonempty →
        (∀ v ∈ Xi, outNbhd D v ⊆ (outNbhd D v ∩ Xi) ∪ Yi) →
        1 < (3 / 2 : ℝ) * mass w' Xi + 3 * mass w' Yi := by
      intro Xi Yi hXi_ne hout
      have hbd : ∀ v ∈ Xi, 1 < w' v + 3 * mass w' (outNbhd D v ∩ Xi) + 3 * mass w' Yi := by
        intro v hv
        have hle : mass w' (outNbhd D v) ≤ mass w' (outNbhd D v ∩ Xi) + mass w' Yi := by
          calc mass w' (outNbhd D v)
              ≤ mass w' ((outNbhd D v ∩ Xi) ∪ Yi) := mass_mono hw'_nn (hout v hv)
            _ ≤ mass w' (outNbhd D v ∩ Xi) + mass w' Yi := by
                  have hui := Finset.sum_union_inter (s₁ := outNbhd D v ∩ Xi) (s₂ := Yi) (f := w')
                  have hnn : 0 ≤ ∑ u ∈ (outNbhd D v ∩ Xi) ∩ Yi, w' u :=
                    Finset.sum_nonneg fun u _ => hw'_nn u
                  unfold mass; linarith
        linarith [hgt1 v]
      set xi : ℝ := mass w' Xi
      set yi : ℝ := mass w' Yi
      have hxi_nn : 0 ≤ xi := mass_nonneg hw'_nn Xi
      rcases eq_or_lt_of_le hxi_nn with hxi0 | hxi_pos
      · obtain ⟨v₀, hv₀⟩ := hXi_ne
        have hv_zero : ∀ u ∈ Xi, w' u = 0 := fun u hu =>
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw'_nn x).1 hxi0.symm u hu
        have hinter0 : mass w' (outNbhd D v₀ ∩ Xi) = 0 :=
          Finset.sum_eq_zero fun u hu => hv_zero u (Finset.mem_inter.1 hu).2
        have h := hbd v₀ hv₀
        rw [hv_zero v₀ hv₀, hinter0] at h
        linarith
      · -- Multiply `1 < w' v + 3 * w'(O(v) ∩ Xi) + 3 * yi` by `w' v` and sum over `Xi`
        have hex_pos : ∃ v ∈ Xi, 0 < w' v := by
          by_contra hall
          push Not at hall
          have h0 : xi = 0 := Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hw'_nn v)
          linarith
        obtain ⟨v₁, hv₁, hv₁_pos⟩ := hex_pos
        have hstrict : xi < ∑ v ∈ Xi, w' v * (w' v + 3 * mass w' (outNbhd D v ∩ Xi) + 3 * yi) := by
          have h1 : xi = ∑ v ∈ Xi, w' v * 1 := by simp [xi, mass]
          rw [h1]
          refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₁, hv₁, ?_⟩
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hbd v hv)) (hw'_nn v)
          · exact mul_lt_mul_of_pos_left (hbd v₁ hv₁) hv₁_pos
        have hexpand : ∑ v ∈ Xi, w' v * (w' v + 3 * mass w' (outNbhd D v ∩ Xi) + 3 * yi) =
            (∑ v ∈ Xi, (w' v) ^ 2) +
            3 * (∑ v ∈ Xi, w' v * mass w' (outNbhd D v ∩ Xi)) +
            3 * xi * yi := by
          have hpt : ∀ v ∈ Xi, w' v * (w' v + 3 * mass w' (outNbhd D v ∩ Xi) + 3 * yi) =
              (w' v) ^ 2 + 3 * (w' v * mass w' (outNbhd D v ∩ Xi)) + w' v * (3 * yi) :=
            fun v _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul]
          change _ + _ + xi * (3 * yi) = _
          ring
        have harc := oriented_internal_weighted_arc_sum_le B.isOriented Xi (fun v _ => hw'_nn v)
        have hsq_nn : 0 ≤ ∑ v ∈ Xi, (w' v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
        have hquad : xi < (3 / 2 : ℝ) * xi ^ 2 + 3 * xi * yi := by linarith
        nlinarith
    -- Verify out-neighborhood inclusions for `X₀` and `X₁`
    have hout_X0 : ∀ v ∈ H.X₀, outNbhd D v ⊆ (outNbhd D v ∩ H.X₀) ∪ H.Y₀ := by
      intro v hv u hu
      have hvX : v ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_left _ hv
      have hvu : D.adj v u := mem_outNbhd.1 hu
      rcases B.mem_blocks u with huX | huY | huZ
      · rw [← H.X_union] at huX
        rcases Finset.mem_union.1 huX with hu0 | hu1
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hu, hu0⟩)
        · exact (H.no_X0_X1 v hv u hu1 hvu).elim
      · rw [← H.Y_union] at huY
        rcases Finset.mem_union.1 huY with hu0 | hu1
        · exact Finset.mem_union_right _ hu0
        · exact (H.no_X0_Y1 v hv u hu1 hvu).elim
      · exact (B.no_XZ v hvX u huZ hvu).elim
    have hout_X1 : ∀ v ∈ H.X₁, outNbhd D v ⊆ (outNbhd D v ∩ H.X₁) ∪ H.Y₁ := by
      intro v hv u hu
      have hvX : v ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_right _ hv
      have hvu : D.adj v u := mem_outNbhd.1 hu
      rcases B.mem_blocks u with huX | huY | huZ
      · rw [← H.X_union] at huX
        rcases Finset.mem_union.1 huX with hu0 | hu1
        · exact (H.no_X1_X0 v hv u hu0 hvu).elim
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hu, hu1⟩)
      · rw [← H.Y_union] at huY
        rcases Finset.mem_union.1 huY with hu0 | hu1
        · exact (H.no_X1_Y0 v hv u hu0 hvu).elim
        · exact Finset.mem_union_right _ hu1
      · exact (B.no_XZ v hvX u huZ hvu).elim
    have hlb0 := hhalf_lb H.X₀ H.Y₀ H.X₀_ne hout_X0
    have hlb1 := hhalf_lb H.X₁ H.Y₁ H.X₁_ne hout_X1
    -- Combine half bounds with total mass `1`
    set x0 : ℝ := mass w' H.X₀
    set x1 : ℝ := mass w' H.X₁
    set y0 : ℝ := mass w' H.Y₀
    set y1 : ℝ := mass w' H.Y₁
    set z : ℝ := mass w' B.Z
    have htot : x0 + x1 + y0 + y1 + z = 1 := by
      have hX : mass w' B.X = x0 + x1 := by
        dsimp only [x0, x1, mass]; rw [← H.X_union, Finset.sum_union H.X_disj]
      have hY : mass w' B.Y = y0 + y1 := by
        dsimp only [y0, y1, mass]; rw [← H.Y_union, Finset.sum_union H.Y_disj]
      have hall := B.sum_univ_blocks w'
      change mass w' Finset.univ = mass w' B.X + mass w' B.Y + z at hall
      linarith
    have hxz : 3 * ((x0 + x1) / 2 + z) < 1 := by linarith
    -- Pick the lighter `X`-half and evaluate the load at any vertex of the matching `Z`-half
    have hZ_contra : ∀ (Zi Xi : Finset V), Zi.Nonempty → Zi ⊆ B.Z → Xi ⊆ B.X →
        (∀ v ∈ Zi, outNbhd D v ⊆ B.Z ∪ Xi) →
        mass w' Xi ≤ (x0 + x1) / 2 → False := by
      intro Zi Xi hZi_ne hZi_sub hXi_sub houtZ hXi_le
      obtain ⟨v, hv⟩ := hZi_ne
      have hv_not : v ∉ outNbhd D v := by simp [mem_outNbhd, D.loopless]
      have hins_sub : insert v (outNbhd D v) ⊆ B.Z ∪ Xi :=
        Finset.insert_subset (Finset.mem_union_left _ (hZi_sub hv)) (houtZ v hv)
      have hdisj_ZXi : Disjoint B.Z Xi :=
        Finset.disjoint_of_subset_right hXi_sub B.disj_ZX
      have hle : w' v + mass w' (outNbhd D v) ≤ z + mass w' Xi := by
        calc w' v + mass w' (outNbhd D v)
            = mass w' (insert v (outNbhd D v)) := by unfold mass; rw [Finset.sum_insert hv_not]
          _ ≤ mass w' (B.Z ∪ Xi) := mass_mono hw'_nn hins_sub
          _ = z + mass w' Xi := by dsimp only [z, mass]; rw [Finset.sum_union hdisj_ZXi]
      have hv_nn : 0 ≤ w' v := hw'_nn v
      linarith [hgt1 v]
    have hout_Z0 : ∀ v ∈ H.Z₀, outNbhd D v ⊆ B.Z ∪ H.X₀ := by
      intro v hv u hu
      have hvZ : v ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_left _ hv
      have hvu : D.adj v u := mem_outNbhd.1 hu
      rcases B.mem_blocks u with huX | huY | huZ
      · rw [← H.X_union] at huX
        rcases Finset.mem_union.1 huX with hu0 | hu1
        · exact Finset.mem_union_right _ hu0
        · exact (H.no_Z0_X1 v hv u hu1 hvu).elim
      · exact (B.no_ZY v hvZ u huY hvu).elim
      · exact Finset.mem_union_left _ huZ
    have hout_Z1 : ∀ v ∈ H.Z₁, outNbhd D v ⊆ B.Z ∪ H.X₁ := by
      intro v hv u hu
      have hvZ : v ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_right _ hv
      have hvu : D.adj v u := mem_outNbhd.1 hu
      rcases B.mem_blocks u with huX | huY | huZ
      · rw [← H.X_union] at huX
        rcases Finset.mem_union.1 huX with hu0 | hu1
        · exact (H.no_Z1_X0 v hv u hu0 hvu).elim
        · exact Finset.mem_union_right _ hu1
      · exact (B.no_ZY v hvZ u huY hvu).elim
      · exact Finset.mem_union_left _ huZ
    rcases le_total x0 x1 with hle | hle
    · exact hZ_contra H.Z₀ H.X₀ H.Z₀_ne (by rw [← H.Z_union]; exact Finset.subset_union_left)
        (by rw [← H.X_union]; exact Finset.subset_union_left) hout_Z0 (by linarith)
    · exact hZ_contra H.Z₁ H.X₁ H.Z₁_ne (by rw [← H.Z_union]; exact Finset.subset_union_right)
        (by rw [← H.X_union]; exact Finset.subset_union_right) hout_Z1 (by linarith)

end Block1PartitionAndWeightedCH

/-! ## Section 2: Strict Quadratic Bound & Both Stationary Scores (Theorem 5.2) -/

section Block2StrictQuadraticAndScores

variable {V : Type*}

/-- `3 × 3` load quotient matrix on total block masses `(X, Y, Z)`. -/
def bridgeQuotientMat (αX αY αZ a b c f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![αX, 3 * a, 0;
     3 * f, αY, 3 * b;
     3 * c, 0, αZ]

@[simp] lemma bridgeQuotientMat_00 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 0 0 = αX := rfl
@[simp] lemma bridgeQuotientMat_01 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 0 1 = 3 * a := rfl
@[simp] lemma bridgeQuotientMat_02 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 0 2 = 0 := rfl
@[simp] lemma bridgeQuotientMat_10 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 1 0 = 3 * f := rfl
@[simp] lemma bridgeQuotientMat_11 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 1 1 = αY := rfl
@[simp] lemma bridgeQuotientMat_12 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 1 2 = 3 * b := rfl
@[simp] lemma bridgeQuotientMat_20 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 2 0 = 3 * c := rfl
@[simp] lemma bridgeQuotientMat_21 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 2 1 = 0 := rfl
@[simp] lemma bridgeQuotientMat_22 (αX αY αZ a b c f : ℝ) : bridgeQuotientMat αX αY αZ a b c f 2 2 = αZ := rfl

private lemma dotProduct_mulVec_eq_transpose {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Quotient gap vector `g_i = (∑ ℓ) - 1 - (1 / 3) ∑_j (M_{j i} - M_{i j}) ℓ_j`. -/
noncomputable def quotientGap (M : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (∑ k : Fin 3, ℓ k) - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j

/-- Quotient exponent-1 stationary score `U_1 = ∑_i m_i g_i`. -/
noncomputable def quotientU1 (M : Matrix (Fin 3) (Fin 3) ℝ) (ℓ m : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, m i * quotientGap M ℓ i

/-- Quotient exponent-2 stationary score `U_2 = ∑_i m_i (m_i / ℓ_i) g_i`. -/
noncomputable def quotientU2 (M : Matrix (Fin 3) (Fin 3) ℝ) (ℓ m : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, m i * (m i / ℓ i) * quotientGap M ℓ i

/-- Quotient unordered non-edge energy
`E_{R,2} = ∑_{i < j} (1 - (M_{i j} + M_{j i}) / 3) ℓ_i ℓ_j (h_i - h_j)^2` with `h_i = m_i / ℓ_i`. -/
noncomputable def quotientER2 (M : Matrix (Fin 3) (Fin 3) ℝ) (ℓ m : Fin 3 → ℝ) : ℝ :=
  let h : Fin 3 → ℝ := fun i => m i / ℓ i
  (1 - (M 0 1 + M 1 0) / 3) * ℓ 0 * ℓ 1 * (h 0 - h 1) ^ 2 +
  (1 - (M 0 2 + M 2 0) / 3) * ℓ 0 * ℓ 2 * (h 0 - h 2) ^ 2 +
  (1 - (M 1 2 + M 2 1) / 3) * ℓ 1 * ℓ 2 * (h 1 - h 2) ^ 2

/-- **Confined-Half Diagonal Load Deficit (Theorem 5.2, part 1):**
In a `DenseBridgeData D` with regular interiors `(d_X, d_Y, d_Z)`:
1. In every confined `QFree(3)` half of size `N = |X| / 2` (resp. `|Y| / 2`), positive degree
   forces `5 * d_X + 3 ≤ 2 * N` (resp. `5 * d_Y + 3 ≤ 2 * N`), hence `α_X < 3 / 5` and `α_Y < 3 / 5`;
2. On `Z`, `StationaryQuadratic.regular_qFree3_card_ge` gives `1 + 3 * d_Z ≤ |Z|`, hence `α_Z ≤ 1`. -/
theorem confined_half_alpha_lt_three_fifths [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ) :
    let H := canonicalHalves B
    (0 < dX → 5 * dX + 3 ≤ 2 * H.X₀.card) ∧
    (0 < dY → 5 * dY + 3 ≤ 2 * H.Y₀.card) ∧
    (0 < (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ) ∧ (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ) < 3 / 5) ∧
    (0 < (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ) ∧ (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ) < 3 / 5) ∧
    (1 + 3 * dZ ≤ B.Z.card) ∧
    (0 < (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ) ∧ (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ) ≤ 1) := by
  dsimp only
  let H := canonicalHalves B
  -- Helper for a confined half `S₀` of a block `S` with `2 * |S₀| = |S|`
  have hhalf_deg : ∀ (S S₀ S₁ : Finset V) (d : ℕ),
      S₀ ∪ S₁ = S → S₀.Nonempty → 2 * S₀.card = S.card →
      IsBlockInternalRegular D S d →
      (∀ u ∈ S₀, ∀ v ∈ S₁, ¬ D.adj u v) → (∀ u ∈ S₁, ∀ v ∈ S₀, ¬ D.adj u v) →
      (0 < d → 5 * d + 3 ≤ 2 * S₀.card) ∧
      (0 < (1 + 3 * (d : ℝ)) / (S.card : ℝ) ∧ (1 + 3 * (d : ℝ)) / (S.card : ℝ) < 3 / 5) := by
    intro S S₀ S₁ d hunion hne h2card hreg hno01 hno10
    have hS₀_sub : S₀ ⊆ S := by rw [← hunion]; exact Finset.subset_union_left
    have hreg0 : ∀ v : {x : V // x ∈ S₀},
        (outNbhd (D.induce S₀) v).card = d ∧ (inNbhd (D.induce S₀) v).card = d := by
      intro v
      rw [induce_outNbhd_card, induce_inNbhd_card]
      have hout_eq : outNbhd D v.1 ∩ S₀ = outNbhd D v.1 ∩ S := by
        ext u; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, hS₀_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← hunion] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (hno01 v.1 v.2 u h1' (mem_outNbhd.1 h1)).elim
      have hin_eq : inNbhd D v.1 ∩ S₀ = inNbhd D v.1 ∩ S := by
        ext u; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, hS₀_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← hunion] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (hno10 u h1' v.1 v.2 (mem_inNbhd.1 h1)).elim
      rw [hout_eq, hin_eq]
      exact hreg v.1 (hS₀_sub v.2)
    have h5d : 0 < d → 5 * d + 3 ≤ 2 * S₀.card := by
      intro hd
      have : Nonempty {x : V // x ∈ S₀} := hne.to_subtype
      have h := regular_qFree3_five_mul_deg_le (qFree_induce' D S₀ B.qFree3) hd hreg0
      simpa only [Fintype.card_coe] using h
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := by have := hne.card_pos; omega
      exact Nat.cast_pos.mpr this
    have halpha_pos : 0 < (1 + 3 * (d : ℝ)) / (S.card : ℝ) := by positivity
    have halpha_lt : (1 + 3 * (d : ℝ)) / (S.card : ℝ) < 3 / 5 := by
      rw [div_lt_iff₀ hS_pos]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by
          have : 2 ≤ S.card := by have := hne.card_pos; omega
          exact_mod_cast this
        linarith
      · have h5 := h5d hd
        have hnat : 5 * (1 + 3 * d) < 3 * S.card := by omega
        have hR : (5 : ℝ) * (1 + 3 * (d : ℝ)) < 3 * (S.card : ℝ) := by exact_mod_cast hnat
        linarith
    exact ⟨h5d, halpha_pos, halpha_lt⟩
  have hX := hhalf_deg B.X H.X₀ H.X₁ dX H.X_union H.X₀_ne H.X₀_card hregX H.no_X0_X1 H.no_X1_X0
  have hY := hhalf_deg B.Y H.Y₀ H.Y₁ dY H.Y_union H.Y₀_ne H.Y₀_card hregY H.no_Y0_Y1 H.no_Y1_Y0
  have hZ_card : 1 + 3 * dZ ≤ B.Z.card := by
    have : Nonempty {x : V // x ∈ B.Z} := B.Z_nonempty.to_subtype
    have hregZ' : ∀ v : {x : V // x ∈ B.Z},
        (outNbhd (D.induce B.Z) v).card = dZ ∧ (inNbhd (D.induce B.Z) v).card = dZ := by
      intro v
      rw [induce_outNbhd_card, induce_inNbhd_card]
      exact hregZ v.1 v.2
    have h := StationaryQuadratic.regular_qFree3_card_ge (qFree_induce' D B.Z B.qFree3) hregZ'
    simpa only [Fintype.card_coe] using h
  have hαZ_pos : 0 < (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ) := by
    have := B.nZ_pos; positivity
  have hαZ_le : (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ) ≤ 1 := by
    rw [div_le_one B.nZ_pos]
    exact_mod_cast hZ_card
  exact ⟨hX.1, hY.1, hX.2, hY.2, hZ_card, hαZ_pos, hαZ_le⟩

/-- **Strict Quadratic Bound `C < 1` (Astra #126 Theorem 5.2, part 2):**
Whenever `M *ᵥ ℓ = 1` has a strictly positive solution `ℓ > 0` for the quotient matrix `M` of a
regular-interior `DenseBridgeData D`:
1. `f < c ≤ 1 / 2`, `ℓ 0 < 5 / 6`, `1 / 3 < ℓ 1`, and `α_Y < 3 * (1 - 2 * f)`;
2. `m ⬝ᵥ (M *ᵥ m) < 1` STRICTLY for EVERY probability vector `m : Fin 3 → ℝ` with `m 0 + m 1 > 0`
   (zero group action assumed, via the 3-interval split `f ≤ 13 / 30`, `13 / 30 < f ≤ 4 / 9`, `f > 4 / 9`). -/
theorem dense_bridge_strict_quad_lt_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ)
    {ℓ : Fin 3 → ℝ} (hℓ_pos : ∀ i : Fin 3, 0 < ℓ i)
    (hload : bridgeQuotientMat
        ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
        ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
        ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
        B.a B.b B.c B.f *ᵥ ℓ = fun _ => 1) :
    let αX : ℝ := (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
    let αY : ℝ := (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
    let αZ : ℝ := (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
    let M := bridgeQuotientMat αX αY αZ B.a B.b B.c B.f
    B.f < B.c ∧ B.c ≤ 1 / 2 ∧ αY < 3 * (1 - 2 * B.f) ∧
    ∀ m : Fin 3 → ℝ, (∀ i : Fin 3, 0 ≤ m i) → (∑ i : Fin 3, m i = 1) →
      0 < m 0 + m 1 → m ⬝ᵥ (M *ᵥ m) < 1 := by
  dsimp only
  set αX : ℝ := (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
  set αY : ℝ := (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
  set αZ : ℝ := (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
  let M := bridgeQuotientMat αX αY αZ B.a B.b B.c B.f
  obtain ⟨_, ha_half, hb_half, hc_half⟩ := two_equal_halves B
  obtain ⟨_, _, ⟨hαX_pos, hαX_lt⟩, ⟨hαY_pos, hαY_lt⟩, _, ⟨hαZ_pos, hαZ_le⟩⟩ :=
    confined_half_alpha_lt_three_fifths B hregX hregY hregZ
  change 0 < αX at hαX_pos; change αX < 3 / 5 at hαX_lt
  change 0 < αY at hαY_pos; change αY < 3 / 5 at hαY_lt
  change 0 < αZ at hαZ_pos; change αZ ≤ 1 at hαZ_le
  have hrow0 : αX * ℓ 0 + 3 * B.a * ℓ 1 = 1 := by
    have h := congrFun hload 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_00,
      bridgeQuotientMat_01, bridgeQuotientMat_02, zero_mul, add_zero] at h
    exact h
  have hrow1 : 3 * B.f * ℓ 0 + αY * ℓ 1 + 3 * B.b * ℓ 2 = 1 := by
    have h := congrFun hload 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_10,
      bridgeQuotientMat_11, bridgeQuotientMat_12] at h
    exact h
  have hrow2 : 3 * B.c * ℓ 0 + αZ * ℓ 2 = 1 := by
    have h := congrFun hload 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_20,
      bridgeQuotientMat_21, bridgeQuotientMat_22, zero_mul, add_zero] at h
    exact h
  have hℓ0 := hℓ_pos 0
  have hℓ1 := hℓ_pos 1
  have hℓ2 := hℓ_pos 2
  -- Step 1: `f < c ≤ 1 / 2`
  have hf_lt_c : B.f < B.c := by
    have h3b_gt : αZ < 3 * B.b := by linarith [B.hb, hαZ_le]
    have h1 : 3 * B.f * ℓ 0 + 3 * B.b * ℓ 2 < 3 * B.c * ℓ 0 + αZ * ℓ 2 := by
      nlinarith only [hrow1, hrow2, hαY_pos, hℓ1]
    nlinarith only [h1, h3b_gt, hℓ0, hℓ2]
  -- Step 2: `ℓ 0 < 5 / 6`, `1 / 3 < ℓ 1`, and `αY < 3 * (1 - 2 * f)`
  have hℓ0_lt : ℓ 0 < 5 / 6 := by nlinarith only [hrow2, B.hc, hαZ_pos, hℓ0, hℓ2]
  have hℓ1_gt : 1 / 3 < ℓ 1 := by nlinarith only [hrow0, ha_half, hαX_pos, hαX_lt, hℓ0, hℓ0_lt, hℓ1]
  have hmid_ge : 2 * B.f ≤ 3 * B.f * ℓ 0 + 3 * B.b * ℓ 2 := by
    have hf_nn : 0 ≤ B.f := B.hf_nonneg
    have ht1 : 2 * B.f * (3 * B.c * ℓ 0) ≤ 3 * B.f * ℓ 0 := by
      have h2c : 2 * B.c ≤ 1 := by linarith [hc_half]
      have hfl : 0 ≤ 3 * B.f * ℓ 0 := by positivity
      nlinarith only [h2c, hfl]
    have ht2 : 2 * B.f * (αZ * ℓ 2) ≤ 3 * B.b * ℓ 2 := by
      have h2f_le1 : 2 * B.f ≤ 1 := by linarith [hf_lt_c, hc_half]
      have h2fα : 2 * B.f * αZ ≤ 1 := by nlinarith only [h2f_le1, hαZ_pos, hαZ_le]
      have h3b : 1 < 3 * B.b := by linarith [B.hb]
      nlinarith only [h2fα, h3b, hℓ2]
    calc 2 * B.f = 2 * B.f * (3 * B.c * ℓ 0 + αZ * ℓ 2) := by rw [hrow2, mul_one]
      _ = 2 * B.f * (3 * B.c * ℓ 0) + 2 * B.f * (αZ * ℓ 2) := by ring
      _ ≤ 3 * B.f * ℓ 0 + 3 * B.b * ℓ 2 := add_le_add ht1 ht2
  have hαY_lt_f : αY < 3 * (1 - 2 * B.f) := by
    have h1 : αY * ℓ 1 ≤ 1 - 2 * B.f := by linarith [hrow1, hmid_ge]
    nlinarith only [h1, hαY_pos, hℓ1_gt]
  refine ⟨hf_lt_c, hc_half, hαY_lt_f, fun m hm_nn hm_sum hrs_pos => ?_⟩
  set r : ℝ := m 0
  set s : ℝ := m 1
  set t : ℝ := m 2
  have hr_nn : 0 ≤ r := hm_nn 0
  have hs_nn : 0 ≤ s := hm_nn 1
  have ht_nn : 0 ≤ t := hm_nn 2
  have hrst : r + s + t = 1 := by simpa [Fin.sum_univ_three, r, s, t] using hm_sum
  -- Exact identity (11) for `1 - m ⬝ᵥ (M *ᵥ m)`
  have hid11 : 1 - m ⬝ᵥ (M *ᵥ m) =
      (1 - αX) * r ^ 2 + (1 - αY) * s ^ 2 + (1 - αZ) * t ^ 2 +
      (2 - 3 * (B.a + B.f)) * r * s + (2 - 3 * B.b) * s * t + (2 - 3 * B.c) * t * r := by
    have hq : m ⬝ᵥ (M *ᵥ m) =
        αX * r ^ 2 + 3 * B.a * r * s + 3 * B.f * s * r + αY * s ^ 2 + 3 * B.b * s * t +
        3 * B.c * t * r + αZ * t ^ 2 := by
      simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        bridgeQuotientMat_00, bridgeQuotientMat_01, bridgeQuotientMat_02,
        bridgeQuotientMat_10, bridgeQuotientMat_11, bridgeQuotientMat_12,
        bridgeQuotientMat_20, bridgeQuotientMat_21, bridgeQuotientMat_22, r, s, t]
      ring
    have h1 : (1 : ℝ) = (r + s + t) ^ 2 := by rw [hrst]; ring
    linarith
  -- Three-interval discriminant bound `k^2 < 4 * (1 - αX) * (1 - αY)`
  set k : ℝ := max 0 (3 * (B.a + B.f) - 2)
  have hk_nn : 0 ≤ k := le_max_left _ _
  have hk_ge : 3 * (B.a + B.f) - 2 ≤ k := le_max_right _ _
  have h1αX_gt : (2 / 5 : ℝ) < 1 - αX := by linarith [hαX_lt]
  have h1αY_gt : (2 / 5 : ℝ) < 1 - αY := by linarith [hαY_lt]
  have hdisc : k ^ 2 < 4 * (1 - αX) * (1 - αY) := by
    by_cases hf1 : B.f ≤ 13 / 30
    · have hk_le : k ≤ 4 / 5 := max_le (by norm_num) (by linarith [ha_half, hf1])
      have hk2 : k ^ 2 ≤ 16 / 25 := by nlinarith only [hk_nn, hk_le]
      have hrhs : (2 / 5 : ℝ) * (2 / 5) < (1 - αX) * (1 - αY) :=
        mul_lt_mul'' h1αX_gt h1αY_gt (by norm_num) (by norm_num)
      linarith
    · by_cases hf2 : B.f ≤ 4 / 9
      · have hk_le : k ≤ 5 / 6 := max_le (by norm_num) (by linarith [ha_half, hf2])
        have hk2 : k ^ 2 ≤ 25 / 36 := by nlinarith only [hk_nn, hk_le]
        have h1αY : 3 / 5 < 1 - αY := by linarith [hαY_lt_f, hf1]
        have hrhs : (2 / 5 : ℝ) * (3 / 5) < (1 - αX) * (1 - αY) :=
          mul_lt_mul'' h1αX_gt h1αY (by norm_num) (by norm_num)
        linarith
      · have hk_lt : k < 1 := max_lt (by norm_num) (by linarith [ha_half, hf_lt_c, hc_half])
        have hk2 : k ^ 2 < 1 := by nlinarith only [hk_nn, hk_lt]
        have h1αY : 2 / 3 < 1 - αY := by linarith [hαY_lt_f, hf2]
        have hrhs : (2 / 5 : ℝ) * (2 / 3) < (1 - αX) * (1 - αY) :=
          mul_lt_mul'' h1αX_gt h1αY (by norm_num) (by norm_num)
        linarith
  -- Complete the square in `(r, s)`
  have h1αX_pos : 0 < 1 - αX := by linarith [h1αX_gt]
  have hquad_pos : 0 < (1 - αX) * r ^ 2 - k * r * s + (1 - αY) * s ^ 2 := by
    have hcs : 4 * (1 - αX) * ((1 - αX) * r ^ 2 - k * r * s + (1 - αY) * s ^ 2) =
        (2 * (1 - αX) * r - k * s) ^ 2 + (4 * (1 - αX) * (1 - αY) - k ^ 2) * s ^ 2 := by ring
    have hpos4 : 0 < (2 * (1 - αX) * r - k * s) ^ 2 + (4 * (1 - αX) * (1 - αY) - k ^ 2) * s ^ 2 := by
      rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
      · have hr_pos : 0 < r := by linarith [hrs_pos, hs0]
        rw [← hs0]
        have hsq : 0 < (2 * (1 - αX) * r) ^ 2 := by positivity
        simpa using hsq
      · have h1 : 0 ≤ (2 * (1 - αX) * r - k * s) ^ 2 := sq_nonneg _
        have h2 : 0 < (4 * (1 - αX) * (1 - αY) - k ^ 2) * s ^ 2 :=
          mul_pos (by linarith [hdisc]) (sq_pos_of_pos hs_pos)
        linarith
    nlinarith only [hcs, hpos4, h1αX_pos]
  have ht_terms : 0 ≤ (1 - αZ) * t ^ 2 + (2 - 3 * B.b) * s * t + (2 - 3 * B.c) * t * r := by
    have h1 : 0 ≤ (1 - αZ) * t ^ 2 := mul_nonneg (by linarith [hαZ_le]) (sq_nonneg t)
    have h2 : 0 ≤ (2 - 3 * B.b) * s * t := mul_nonneg (mul_nonneg (by linarith [hb_half]) hs_nn) ht_nn
    have h3 : 0 ≤ (2 - 3 * B.c) * t * r := mul_nonneg (mul_nonneg (by linarith [hc_half]) ht_nn) hr_nn
    linarith
  have hrs_le : -k * r * s ≤ (2 - 3 * (B.a + B.f)) * r * s := by
    have hrs_nn : 0 ≤ r * s := mul_nonneg hr_nn hs_nn
    nlinarith only [hk_ge, hrs_nn]
  linarith only [hid11, hquad_pos, ht_terms, hrs_le]

/-- **Closed-Form Existence, Strict Positivity, & Uniqueness of the 3×3 Quotient Stationary Law:**
For `M = bridgeQuotientMat αX αY αZ a b c f` with `a, b, c > 0`, `f ≥ 0`, `ℓ > 0`, and
`M *ᵥ ℓ = 1`, `L_q = M * diagonal ℓ` is row-stochastic and has a UNIQUE stationary probability
`m : Fin 3 → ℝ`, which is strictly positive in all three coordinates. -/
theorem quotient_stationary_exists_unique {αX αY αZ a b c f : ℝ} {ℓ : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 ≤ f)
    (hαX : 0 ≤ αX) (hαY : 0 ≤ αY) (hαZ : 0 ≤ αZ)
    (hℓ : ∀ i : Fin 3, 0 < ℓ i)
    (hload : bridgeQuotientMat αX αY αZ a b c f *ᵥ ℓ = fun _ => 1) :
    let M := bridgeQuotientMat αX αY αZ a b c f
    let Lq := M * Matrix.diagonal ℓ
    (∀ i j : Fin 3, 0 ≤ Lq i j) ∧
    Lq *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
    ∃! m : Fin 3 → ℝ, (∑ i : Fin 3, m i = 1) ∧ Lqᵀ *ᵥ m = m ∧ ∀ i : Fin 3, 0 < m i := by
  dsimp only
  let M := bridgeQuotientMat αX αY αZ a b c f
  let Lq := M * Matrix.diagonal ℓ
  have hℓ0 := hℓ 0
  have hℓ1 := hℓ 1
  have hℓ2 := hℓ 2
  have hrow0 : αX * ℓ 0 + 3 * a * ℓ 1 = 1 := by
    have h := congrFun hload 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_00,
      bridgeQuotientMat_01, bridgeQuotientMat_02, zero_mul, add_zero] at h
    exact h
  have hrow1 : 3 * f * ℓ 0 + αY * ℓ 1 + 3 * b * ℓ 2 = 1 := by
    have h := congrFun hload 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_10,
      bridgeQuotientMat_11, bridgeQuotientMat_12] at h
    exact h
  have hrow2 : 3 * c * ℓ 0 + αZ * ℓ 2 = 1 := by
    have h := congrFun hload 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, bridgeQuotientMat_20,
      bridgeQuotientMat_21, bridgeQuotientMat_22, zero_mul, add_zero] at h
    exact h
  have hLq_nn : ∀ i j : Fin 3, 0 ≤ Lq i j := by
    intro i j
    simp only [Lq, M, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hℓ0, hℓ1, hℓ2]
  have hLq_row : Lq *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    ext i
    calc (Lq *ᵥ (fun _ => (1 : ℝ))) i
        = (M *ᵥ (Matrix.diagonal ℓ *ᵥ (fun _ => (1 : ℝ)))) i := by
            rw [Matrix.mulVec_mulVec]
      _ = (M *ᵥ ℓ) i := by congr 1; ext j; simp [Matrix.mulVec_diagonal]
      _ = 1 := congrFun hload i
  -- Explicit positive unnormalized eigenvector `w`
  let w0 : ℝ := c * ℓ 0 * (f * ℓ 0 + b * ℓ 2)
  let w1 : ℝ := a * c * ℓ 0 * ℓ 1
  let w2 : ℝ := a * b * ℓ 1 * ℓ 2
  have hw0_pos : 0 < w0 := by
    have : 0 < f * ℓ 0 + b * ℓ 2 := by nlinarith
    exact mul_pos (mul_pos hc hℓ0) this
  have hw1_pos : 0 < w1 := by positivity
  have hw2_pos : 0 < w2 := by positivity
  set Z : ℝ := w0 + w1 + w2
  have hZ_pos : 0 < Z := by linarith
  let m₀ : Fin 3 → ℝ := ![w0 / Z, w1 / Z, w2 / Z]
  have hm₀_pos : ∀ i : Fin 3, 0 < m₀ i := by
    intro i; fin_cases i <;> simp [m₀] <;> positivity
  have hm₀_sum : ∑ i : Fin 3, m₀ i = 1 := by
    simp only [Fin.sum_univ_three, m₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hZ0 : Z ≠ 0 := hZ_pos.ne'
    dsimp only [Z] at hZ0 ⊢
    field_simp [hZ0]
  have hm₀_stat : Lqᵀ *ᵥ m₀ = m₀ := by
    ext i
    have hZ0 : Z ≠ 0 := hZ_pos.ne'
    fin_cases i
    · change (Lqᵀ *ᵥ m₀) 0 = m₀ 0
      simp only [Lq, M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal,
        Fin.sum_univ_three, m₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, bridgeQuotientMat_00, bridgeQuotientMat_10,
        bridgeQuotientMat_20]
      field_simp [hZ0]
      dsimp only [w0, w1, w2]
      linear_combination (c * ℓ 0 * (f * ℓ 0 + b * ℓ 2)) * hrow0
    · change (Lqᵀ *ᵥ m₀) 1 = m₀ 1
      simp only [Lq, M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal,
        Fin.sum_univ_three, m₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, bridgeQuotientMat_01, bridgeQuotientMat_11,
        bridgeQuotientMat_21, zero_mul, add_zero]
      field_simp [hZ0]
      dsimp only [w0, w1, w2]
      linear_combination (a * c * ℓ 0 * ℓ 1) * hrow1
    · change (Lqᵀ *ᵥ m₀) 2 = m₀ 2
      simp only [Lq, M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal,
        Fin.sum_univ_three, m₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, bridgeQuotientMat_02, bridgeQuotientMat_12,
        bridgeQuotientMat_22, zero_mul, zero_add]
      field_simp [hZ0]
      dsimp only [w0, w1, w2]
      linear_combination (a * b * ℓ 1 * ℓ 2) * hrow2
  refine ⟨hLq_nn, hLq_row, m₀, ⟨hm₀_sum, hm₀_stat, hm₀_pos⟩, ?_⟩
  rintro m ⟨hm_sum, hm_stat, _⟩
  have hstat1 : 3 * a * ℓ 1 * m 0 + αY * ℓ 1 * m 1 = m 1 := by
    have h := congrFun hm_stat 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal,
      Fin.sum_univ_three, bridgeQuotientMat_01, bridgeQuotientMat_11, bridgeQuotientMat_21,
      zero_mul, add_zero] at h
    exact h
  have hstat2 : 3 * b * ℓ 2 * m 1 + αZ * ℓ 2 * m 2 = m 2 := by
    have h := congrFun hm_stat 2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal,
      Fin.sum_univ_three, bridgeQuotientMat_02, bridgeQuotientMat_12, bridgeQuotientMat_22,
      zero_mul, zero_add] at h
    exact h
  have hm0_rel : a * ℓ 1 * m 0 = (f * ℓ 0 + b * ℓ 2) * m 1 := by
    linear_combination (1 / 3 : ℝ) * hstat1 - (1 / 3 : ℝ) * m 1 * hrow1
  have hm2_rel : c * ℓ 0 * m 2 = b * ℓ 2 * m 1 := by
    linear_combination (1 / 3 : ℝ) * m 2 * hrow2 - (1 / 3 : ℝ) * hstat2
  have hsum_m : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hm_sum
  have hm1_eq : m 1 = w1 / Z := by
    have hmul : w1 * 1 = Z * m 1 := by
      dsimp only [Z, w0, w1, w2]
      linear_combination -(a * c * ℓ 0 * ℓ 1) * hsum_m + (c * ℓ 0) * hm0_rel + (a * ℓ 1) * hm2_rel
    field_simp [hZ_pos.ne']
    linarith
  have hm0_eq : m 0 = w0 / Z := by
    have haℓ : a * ℓ 1 ≠ 0 := (mul_pos ha hℓ1).ne'
    have hmul : a * ℓ 1 * (m 0 * Z) = a * ℓ 1 * w0 := by
      calc a * ℓ 1 * (m 0 * Z) = (a * ℓ 1 * m 0) * Z := by ring
        _ = (f * ℓ 0 + b * ℓ 2) * (m 1 * Z) := by rw [hm0_rel]; ring
        _ = (f * ℓ 0 + b * ℓ 2) * w1 := by rw [hm1_eq, div_mul_cancel₀ _ hZ_pos.ne']
        _ = a * ℓ 1 * w0 := by dsimp only [w0, w1]; ring
    have hZeq : m 0 * Z = w0 := mul_left_cancel₀ haℓ hmul
    exact (eq_div_iff hZ_pos.ne').2 hZeq
  have hm2_eq : m 2 = w2 / Z := by
    have hcℓ : c * ℓ 0 ≠ 0 := (mul_pos hc hℓ0).ne'
    have hmul : c * ℓ 0 * (m 2 * Z) = c * ℓ 0 * w2 := by
      calc c * ℓ 0 * (m 2 * Z) = (c * ℓ 0 * m 2) * Z := by ring
        _ = b * ℓ 2 * (m 1 * Z) := by rw [hm2_rel]; ring
        _ = b * ℓ 2 * w1 := by rw [hm1_eq, div_mul_cancel₀ _ hZ_pos.ne']
        _ = c * ℓ 0 * w2 := by dsimp only [w1, w2]; ring
    have hZeq : m 2 * Z = w2 := mul_left_cancel₀ hcℓ hmul
    exact (eq_div_iff hZ_pos.ne').2 hZeq
  ext i
  fin_cases i
  · simpa [m₀] using hm0_eq
  · simpa [m₀] using hm1_eq
  · simpa [m₀] using hm2_eq

/-- **Elementary Scalar Exponent-One Inequality (Astra #126 §5.2):**
For all `0 < t, u ≤ 8 / 5` and `F(x) = (x - 1)^2 / x`,
`(1 - t) * (u - 1) / t ≤ F(t) + F(u)`. -/
theorem scalar_exponent_one_ineq {t u : ℝ} (ht0 : 0 < t) (_ht : t ≤ 8 / 5)
    (hu0 : 0 < u) (hu : u ≤ 8 / 5) :
    (1 - t) * (u - 1) / t ≤ (t - 1) ^ 2 / t + (u - 1) ^ 2 / u := by
  have htu : 0 < t * u := mul_pos ht0 hu0
  have hpoly : u * (1 - t) * (u - 1) ≤ u * (t - 1) ^ 2 + t * (u - 1) ^ 2 := by
    by_cases h4 : u ≤ 4 * t
    · have hid : 4 * (u * (t - 1) ^ 2 + t * (u - 1) ^ 2 - u * (1 - t) * (u - 1)) =
          u * (2 * (1 - t) - (u - 1)) ^ 2 + (4 * t - u) * (u - 1) ^ 2 := by ring
      have hnn : 0 ≤ u * (2 * (1 - t) - (u - 1)) ^ 2 + (4 * t - u) * (u - 1) ^ 2 := by
        have h1 : 0 ≤ u * (2 * (1 - t) - (u - 1)) ^ 2 := mul_nonneg hu0.le (sq_nonneg _)
        have h2 : 0 ≤ (4 * t - u) * (u - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      linarith
    · have hid : u * (t - 1) ^ 2 + t * (u - 1) ^ 2 - u * (1 - t) * (u - 1) =
          u * (1 - t) * ((1 - t) - (u - 1)) + t * (u - 1) ^ 2 := by ring
      have ht_small : t < 2 / 5 := by linarith
      have h1t : 0 < 1 - t := by linarith
      have hdiff : 0 < (1 - t) - (u - 1) := by linarith
      have hnn : 0 ≤ u * (1 - t) * ((1 - t) - (u - 1)) + t * (u - 1) ^ 2 := by
        have h1 : 0 ≤ u * (1 - t) * ((1 - t) - (u - 1)) := by positivity
        have h2 : 0 ≤ t * (u - 1) ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
        linarith
      linarith
  have hrew : (t - 1) ^ 2 / t + (u - 1) ^ 2 / u - (1 - t) * (u - 1) / t =
      (u * (t - 1) ^ 2 + t * (u - 1) ^ 2 - u * (1 - t) * (u - 1)) / (t * u) := by
    field_simp [ht0.ne', hu0.ne']
  have hdiv : 0 ≤ (u * (t - 1) ^ 2 + t * (u - 1) ^ 2 - u * (1 - t) * (u - 1)) / (t * u) :=
    div_nonneg (by linarith) htu.le
  linarith

/-- **Purely Algebraic Quotient Exponent-2 Identity (Astra #126 §§5.2–5.3):**
For ANY `3 × 3` matrix `M`, strictly positive `ℓ`, and stationary probability `m` of
`L_q = M * diagonal ℓ` (`M *ᵥ ℓ = 1`, `L_qᵀ *ᵥ m = m`, `∑ m = 1`),
`quotientU2 M ℓ m = 1 - m ⬝ᵥ (M *ᵥ m) + quotientER2 M ℓ m`. -/
theorem quotient_U2_eq_one_sub_C_add_ER2 (M : Matrix (Fin 3) (Fin 3) ℝ) {ℓ m : Fin 3 → ℝ}
    (hℓ : ∀ i : Fin 3, 0 < ℓ i) (hload : M *ᵥ ℓ = fun _ => 1)
    (hm_sum : ∑ i : Fin 3, m i = 1)
    (hm_stat : (M * Matrix.diagonal ℓ)ᵀ *ᵥ m = m) :
    quotientU2 M ℓ m = 1 - m ⬝ᵥ (M *ᵥ m) + quotientER2 M ℓ m := by
  let h : Fin 3 → ℝ := fun i => m i / ℓ i
  have hm_eq : ∀ i : Fin 3, m i = ℓ i * h i := fun i =>
    (mul_div_cancel₀ (m i) (hℓ i).ne').symm
  have hMt : Mᵀ *ᵥ m = h := by
    ext i
    have hi := congrFun hm_stat i
    have hmul : ((Matrix.diagonal ℓ * Mᵀ) *ᵥ m) i = ℓ i * (Mᵀ *ᵥ m) i := by
      rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec_diagonal]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at hi
    rw [hmul] at hi
    exact (eq_div_iff (hℓ i).ne').2 (by linarith)
  have hC : m ⬝ᵥ (M *ᵥ m) = ∑ i : Fin 3, m i * h i := by
    calc m ⬝ᵥ (M *ᵥ m) = (Mᵀ *ᵥ m) ⬝ᵥ m := dotProduct_mulVec_eq_transpose M m m
      _ = ∑ i : Fin 3, h i * m i := by rw [hMt]; rfl
      _ = ∑ i : Fin 3, m i * h i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  set σ : ℝ := ∑ k : Fin 3, ℓ k
  -- Rewrite `quotientER2` as `(1/2) ∑ i, ∑ j, (1 - (M i j + M j i)/3) ℓ_i ℓ_j (h_i - h_j)^2`
  have hER2_double : quotientER2 M ℓ m =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (1 - (M i j + M j i) / 3) * ℓ i * ℓ j * (h i - h j) ^ 2 := by
    unfold quotientER2
    simp only [Fin.sum_univ_three]
    dsimp only [h]
    ring
  have hER2_expand : quotientER2 M ℓ m =
      (σ * m ⬝ᵥ (M *ᵥ m) - 1) + (1 / 3 : ℝ) * m ⬝ᵥ (M *ᵥ m) -
      (1 / 3 : ℝ) * ∑ i : Fin 3, m i * h i * ∑ j : Fin 3, M j i * ℓ j := by
    rw [hER2_double]
    have hsplit : ∀ i j : Fin 3,
        (1 - (M i j + M j i) / 3) * ℓ i * ℓ j * (h i - h j) ^ 2 =
        ℓ i * ℓ j * (h i - h j) ^ 2 -
        (1 / 3 : ℝ) * (M i j * ℓ i * ℓ j * (h i - h j) ^ 2 +
          M j i * ℓ i * ℓ j * (h i - h j) ^ 2) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    -- Part 1: `(1/2) ∑ i, ∑ j, ℓ_i ℓ_j (h_i - h_j)^2 = σ * C - 1`
    have hP1 : ∑ i : Fin 3, ∑ j : Fin 3, ℓ i * ℓ j * (h i - h j) ^ 2 =
        2 * σ * m ⬝ᵥ (M *ᵥ m) - 2 := by
      have ht : ∀ i j : Fin 3, ℓ i * ℓ j * (h i - h j) ^ 2 =
          (m i * h i) * ℓ j - 2 * (m i * m j) + ℓ i * (m j * h j) := fun i j => by
        rw [hm_eq i, hm_eq j]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hm_sum, ← hC]
      change m ⬝ᵥ (M *ᵥ m) * σ - 2 * (1 * 1) + σ * m ⬝ᵥ (M *ᵥ m) = _
      ring
    -- Part 2: symmetry of `M j i` term with `M i j` term
    have hsym : ∑ i : Fin 3, ∑ j : Fin 3, M j i * ℓ i * ℓ j * (h i - h j) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3, M i j * ℓ i * ℓ j * (h i - h j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hP2 : ∑ i : Fin 3, ∑ j : Fin 3, M i j * ℓ i * ℓ j * (h i - h j) ^ 2 =
        (∑ i : Fin 3, m i * h i * ∑ j : Fin 3, M i j * ℓ j) -
        2 * m ⬝ᵥ (M *ᵥ m) +
        ∑ j : Fin 3, m j * h j * ∑ i : Fin 3, M i j * ℓ i := by
      have ht : ∀ i j : Fin 3, M i j * ℓ i * ℓ j * (h i - h j) ^ 2 =
          m i * h i * (M i j * ℓ j) - 2 * (m i * (M i j * m j)) +
          m j * h j * (M i j * ℓ i) := fun i j => by
        rw [hm_eq i, hm_eq j]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hfirst : ∑ i : Fin 3, ∑ j : Fin 3, m i * h i * (M i j * ℓ j) =
          ∑ i : Fin 3, m i * h i * ∑ j : Fin 3, M i j * ℓ j :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hmid : ∑ i : Fin 3, ∑ j : Fin 3, 2 * (m i * (M i j * m j)) = 2 * m ⬝ᵥ (M *ᵥ m) := by
        simp_rw [← Finset.mul_sum]
        rfl
      have hlast : ∑ i : Fin 3, ∑ j : Fin 3, m j * h j * (M i j * ℓ i) =
          ∑ j : Fin 3, m j * h j * ∑ i : Fin 3, M i j * ℓ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hfirst, hmid, hlast]
    have hMℓ1 : ∀ i : Fin 3, ∑ j : Fin 3, M i j * ℓ j = 1 := fun i => congrFun hload i
    simp_rw [hMℓ1, mul_one] at hP2
    rw [← hC] at hP2
    rw [hP1, hsym, hP2]
    ring
  have hU2_expand : quotientU2 M ℓ m =
      (σ - 1) * m ⬝ᵥ (M *ᵥ m) + (1 / 3 : ℝ) * m ⬝ᵥ (M *ᵥ m) -
      (1 / 3 : ℝ) * ∑ i : Fin 3, m i * h i * ∑ j : Fin 3, M j i * ℓ j := by
    unfold quotientU2 quotientGap
    have hpt : ∀ i : Fin 3,
        m i * h i * (σ - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j) =
        (σ - 1) * (m i * h i) + (1 / 3 : ℝ) * (m i * h i) -
        (1 / 3 : ℝ) * (m i * h i * ∑ j : Fin 3, M j i * ℓ j) := fun i => by
      have hsub : ∑ j : Fin 3, (M j i - M i j) * ℓ j =
          (∑ j : Fin 3, M j i * ℓ j) - 1 := by
        have hs : ∀ j : Fin 3, (M j i - M i j) * ℓ j = M j i * ℓ j - M i j * ℓ j := fun j => by ring
        simp_rw [hs, Finset.sum_sub_distrib]
        congr 1
        exact congrFun hload i
      rw [hsub]; ring
    change ∑ i : Fin 3, m i * h i * (σ - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j) = _
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hC]
  linarith

/-- **Quotient Exponent-1 Comparison `U_1 ≥ 1 - C` via `scalar_exponent_one_ineq` (Astra #126 §5.2):**
Whenever `L_q = M * diagonal ℓ` is nonnegative row-stochastic with stationary probability `m`,
`ℓ > 0`, and `h_i = m_i / ℓ_i ∈ (0, 8 / 5]`, we have `quotientU1 M ℓ m ≥ 1 - m ⬝ᵥ (M *ᵥ m)`. -/
theorem quotient_U1_ge_one_sub_C (M : Matrix (Fin 3) (Fin 3) ℝ) {ℓ m : Fin 3 → ℝ}
    (hℓ : ∀ i : Fin 3, 0 < ℓ i) (hload : M *ᵥ ℓ = fun _ => 1)
    (hLq_nn : ∀ i j : Fin 3, 0 ≤ (M * Matrix.diagonal ℓ) i j)
    (hm_pos : ∀ i : Fin 3, 0 < m i) (hm_sum : ∑ i : Fin 3, m i = 1)
    (hm_stat : (M * Matrix.diagonal ℓ)ᵀ *ᵥ m = m)
    (hh_le : ∀ i : Fin 3, m i / ℓ i ≤ 8 / 5) :
    1 - m ⬝ᵥ (M *ᵥ m) ≤ quotientU1 M ℓ m := by
  let Lq := M * Matrix.diagonal ℓ
  let h : Fin 3 → ℝ := fun i => m i / ℓ i
  have hh_pos : ∀ i : Fin 3, 0 < h i := fun i => div_pos (hm_pos i) (hℓ i)
  have hLq_row : ∀ i : Fin 3, ∑ j : Fin 3, Lq i j = 1 := fun i => by
    have hi := congrFun hload i
    simpa [Lq, Matrix.mulVec, dotProduct, Matrix.mul_diagonal] using hi
  have hLq_col : ∀ j : Fin 3, ∑ i : Fin 3, m i * Lq i j = m j := fun j => by
    have hj := congrFun hm_stat j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
    simpa only [mul_comm] using hj
  set σ : ℝ := ∑ i : Fin 3, ℓ i
  set C : ℝ := m ⬝ᵥ (M *ᵥ m)
  have hC : C = ∑ i : Fin 3, m i * h i := by
    have hMt : Mᵀ *ᵥ m = h := by
      ext i
      have hi := congrFun hm_stat i
      have hmul : ((Matrix.diagonal ℓ * Mᵀ) *ᵥ m) i = ℓ i * (Mᵀ *ᵥ m) i := by
        rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec_diagonal]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at hi
      rw [hmul] at hi
      exact (eq_div_iff (hℓ i).ne').2 (by linarith)
    calc C = (Mᵀ *ᵥ m) ⬝ᵥ m := dotProduct_mulVec_eq_transpose M m m
      _ = ∑ i : Fin 3, h i * m i := by rw [hMt]; rfl
      _ = ∑ i : Fin 3, m i * h i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Pointwise expectation of `scalar_exponent_one_ineq` under `p_{i j} = m_i L_{i j}`
  have hsum_ineq :
      ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * ((1 - h i) * (h j - 1) / h i) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * ((h i - 1) ^ 2 / h i + (h j - 1) ^ 2 / h j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (scalar_exponent_one_ineq (hh_pos i) (hh_le i) (hh_pos j) (hh_le j))
        (mul_nonneg (hm_pos i).le (hLq_nn i j))
  -- Evaluate the marginal expectations
  have hE_hi : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * h i = C := by
    rw [hC]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ j : Fin 3, m i * Lq i j * h i = (m i * h i) * ∑ j : Fin 3, Lq i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hLq_row i, mul_one]
  have hE_hj : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * h j = C := by
    rw [Finset.sum_comm, hC]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hLq_col j]
  have hE_invi : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * (h i)⁻¹ = σ := by
    dsimp only [σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ j : Fin 3, m i * Lq i j * (h i)⁻¹ = (m i * (h i)⁻¹) * ∑ j : Fin 3, Lq i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hLq_row i, mul_one]
    dsimp only [h]
    field_simp [(hm_pos i).ne', (hℓ i).ne']
  have hE_invj : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * (h j)⁻¹ = σ := by
    rw [Finset.sum_comm]
    dsimp only [σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hLq_col j]
    dsimp only [h]
    field_simp [(hm_pos j).ne', (hℓ j).ne']
  have hE_one : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j = 1 := by
    have h1 : ∀ i : Fin 3, ∑ j : Fin 3, m i * Lq i j = m i := fun i => by
      rw [← Finset.mul_sum, hLq_row i, mul_one]
    simp_rw [h1, hm_sum]
  have hE_ratio : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * (h j / h i) = ℓ ⬝ᵥ (M *ᵥ m) := by
    have hpt : ∀ i j : Fin 3, m i * Lq i j * (h j / h i) = ℓ i * (M i j * m j) := fun i j => by
      dsimp only [Lq, h]
      rw [Matrix.mul_diagonal]
      field_simp [(hm_pos i).ne', (hℓ i).ne', (hℓ j).ne']
    simp_rw [hpt, ← Finset.mul_sum]
    rfl
  have hLHS_eval : ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * ((1 - h i) * (h j - 1) / h i) =
      ℓ ⬝ᵥ (M *ᵥ m) - σ - C + 1 := by
    have hpt : ∀ i j : Fin 3, m i * Lq i j * ((1 - h i) * (h j - 1) / h i) =
        m i * Lq i j * (h j / h i) - m i * Lq i j * (h i)⁻¹ - m i * Lq i j * h j +
        m i * Lq i j := fun i j => by
      have hi0 : h i ≠ 0 := (hh_pos i).ne'
      field_simp [hi0]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hE_ratio, hE_invi, hE_hj, hE_one]
  have hRHS_eval :
      ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j * ((h i - 1) ^ 2 / h i + (h j - 1) ^ 2 / h j) =
      2 * (σ + C - 2) := by
    have hpt : ∀ i j : Fin 3,
        m i * Lq i j * ((h i - 1) ^ 2 / h i + (h j - 1) ^ 2 / h j) =
        (m i * Lq i j * h i - 2 * (m i * Lq i j) + m i * Lq i j * (h i)⁻¹) +
        (m i * Lq i j * h j - 2 * (m i * Lq i j) + m i * Lq i j * (h j)⁻¹) := fun i j => by
      have hi0 : h i ≠ 0 := (hh_pos i).ne'
      have hj0 : h j ≠ 0 := (hh_pos j).ne'
      field_simp [hi0, hj0]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2one : ∑ i : Fin 3, ∑ j : Fin 3, 2 * (m i * Lq i j) = 2 := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, 2 * (m i * Lq i j)
          = 2 * ∑ i : Fin 3, ∑ j : Fin 3, m i * Lq i j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 2 := by rw [hE_one, mul_one]
    rw [hE_hi, hE_hj, hE_invi, hE_invj, h2one]
    ring
  -- Express `quotientU1` in terms of `σ` and `ℓ ⬝ᵥ (M *ᵥ m)`
  have hU1_eval : quotientU1 M ℓ m = σ - 1 - (1 / 3 : ℝ) * (ℓ ⬝ᵥ (M *ᵥ m) - 1) := by
    unfold quotientU1 quotientGap
    have hpt : ∀ i : Fin 3,
        m i * (σ - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j) =
        (σ - 1) * m i + (1 / 3 : ℝ) * m i - (1 / 3 : ℝ) * ∑ j : Fin 3, ℓ j * (M j i * m i) := by
      intro i
      have hsub : ∑ j : Fin 3, (M j i - M i j) * ℓ j =
          (∑ j : Fin 3, M j i * ℓ j) - 1 := by
        have hs : ∀ j : Fin 3, (M j i - M i j) * ℓ j = M j i * ℓ j - M i j * ℓ j := fun j => by ring
        simp_rw [hs, Finset.sum_sub_distrib]
        congr 1
        exact congrFun hload i
      rw [hsub]
      have hmul : m i * ∑ j : Fin 3, M j i * ℓ j = ∑ j : Fin 3, ℓ j * (M j i * m i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hrew : ∑ i : Fin 3, m i * (σ - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j) =
        (∑ i : Fin 3, (σ - 1) * m i) + (∑ i : Fin 3, (1 / 3 : ℝ) * m i) -
        (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ℓ j * (M j i * m i) := by
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
    have hcomm : ∑ i : Fin 3, ∑ j : Fin 3, ℓ j * (M j i * m i) = ℓ ⬝ᵥ (M *ᵥ m) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    change ∑ i : Fin 3, m i * (σ - 1 - (1 / 3 : ℝ) * ∑ j : Fin 3, (M j i - M i j) * ℓ j) = _
    rw [hrew, ← Finset.mul_sum, ← Finset.mul_sum, hm_sum, hcomm]
    ring
  linarith

/-- **Strong Connectivity of Dense 3-Block Bridges (Astra #126 §5.2):**
Every `DenseBridgeData D` has `6 ≤ |V|` (hence `2 ≤ |V|`), nonempty out- and in-neighborhoods at
every vertex, and is strongly connected via the 6-half cycle `X₀ → Y₀ → Z₁ → X₁ → Y₁ → Z₀ → X₀`. -/
theorem dense_bridge_stronglyConnected [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) :
    2 ≤ Fintype.card V ∧ D.IsStronglyConnected ∧
    (∀ v : V, (outNbhd D v).Nonempty) ∧ (∀ v : V, (inNbhd D v).Nonempty) := by
  let H := canonicalHalves B
  have hcard6 : 6 ≤ Fintype.card V := by
    have hX : 2 ≤ B.X.card := by have := H.X₀_ne.card_pos; have := H.X₀_card; omega
    have hY : 2 ≤ B.Y.card := by have := H.Y₀_ne.card_pos; have := H.Y₀_card; omega
    have hZ : 2 ≤ B.Z.card := by have := H.Z₀_ne.card_pos; have := H.Z₀_card; omega
    have hdisj_XY_Z : Disjoint (B.X ∪ B.Y) B.Z :=
      Finset.disjoint_union_left.2 ⟨B.disj_ZX.symm, B.disj_YZ⟩
    have htot : B.X.card + B.Y.card + B.Z.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint B.disj_XY,
        ← Finset.card_union_of_disjoint hdisj_XY_Z, B.cover, Finset.card_univ]
    omega
  -- Universal 2-step bridge helper: `(A.card + C.card > M.card)` inside a middle half `M`
  have htwo_step : ∀ (u w : V) (M : Finset V),
      outNbhd D u ∩ M ⊆ M → inNbhd D w ∩ M ⊆ M →
      (M.card : ℝ) < ((outNbhd D u ∩ M).card : ℝ) + ((inNbhd D w ∩ M).card : ℝ) →
      Relation.ReflTransGen D.adj u w := by
    intro u w M _ _ hgt
    let P := outNbhd D u ∩ M
    let Q := inNbhd D w ∩ M
    have hie := Finset.card_union_add_card_inter P Q
    have hle : (P ∪ Q).card ≤ M.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hR : (P.card : ℝ) + (Q.card : ℝ) ≤ (M.card : ℝ) + ((P ∩ Q).card : ℝ) := by
      exact_mod_cast (show P.card + Q.card ≤ M.card + (P ∩ Q).card by omega)
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < ((P ∩ Q).card : ℝ)))
    rcases Finset.mem_inter.1 hm with ⟨hmP, hmQ⟩
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (mem_outNbhd.1 (Finset.mem_inter.1 hmP).1))
      (Relation.ReflTransGen.single (mem_inNbhd.1 (Finset.mem_inter.1 hmQ).1))
  -- Six cyclic halves indexed by `Fin 6`: `0: X₀, 1: Y₀, 2: Z₁, 3: X₁, 4: Y₁, 5: Z₀`
  let half : Fin 6 → Finset V := fun
    | 0 => H.X₀
    | 1 => H.Y₀
    | 2 => H.Z₁
    | 3 => H.X₁
    | 4 => H.Y₁
    | 5 => H.Z₀
  have hhalf_ne : ∀ k : Fin 6, (half k).Nonempty := by
    intro k; fin_cases k
    · exact H.X₀_ne
    · exact H.Y₀_ne
    · exact H.Z₁_ne
    · exact H.X₁_ne
    · exact H.Y₁_ne
    · exact H.Z₀_ne
  have hmem_half : ∀ v : V, ∃ k : Fin 6, v ∈ half k := by
    intro v
    rcases B.mem_blocks v with hX | hY | hZ
    · rw [← H.X_union] at hX
      rcases Finset.mem_union.1 hX with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨3, h1⟩
    · rw [← H.Y_union] at hY
      rcases Finset.mem_union.1 hY with h0 | h1
      · exact ⟨1, h0⟩
      · exact ⟨4, h1⟩
    · rw [← H.Z_union] at hZ
      rcases Finset.mem_union.1 hZ with h0 | h1
      · exact ⟨5, h0⟩
      · exact ⟨2, h1⟩
  -- Every vertex in `half k` has an out-neighbor in `half (k + 1)`
  have hstep1 : ∀ (k : Fin 6) (u : V), u ∈ half k → ∃ v ∈ half (k + 1), D.adj u v := by
    intro k u hu
    fin_cases k
    · have huX : u ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_left _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.Y).card : ℝ) := by
        rw [B.out_XY u huX]; exact mul_pos B.ha_pos B.nY_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvY⟩
      rw [← H.Y_union] at hvY
      rcases Finset.mem_union.1 hvY with hv0 | hv1
      · exact ⟨v, hv0, mem_outNbhd.1 huv⟩
      · exact (H.no_X0_Y1 u hu v hv1 (mem_outNbhd.1 huv)).elim
    · have huY : u ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_left _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.Z).card : ℝ) := by
        rw [B.out_YZ u huY]; exact mul_pos B.hb_pos B.nZ_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvZ⟩
      rw [← H.Z_union] at hvZ
      rcases Finset.mem_union.1 hvZ with hv0 | hv1
      · exact (H.no_Y0_Z0 u hu v hv0 (mem_outNbhd.1 huv)).elim
      · exact ⟨v, hv1, mem_outNbhd.1 huv⟩
    · have huZ : u ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_right _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.X).card : ℝ) := by
        rw [B.out_ZX u huZ]; exact mul_pos B.hc_pos B.nX_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvX⟩
      rw [← H.X_union] at hvX
      rcases Finset.mem_union.1 hvX with hv0 | hv1
      · exact (H.no_Z1_X0 u hu v hv0 (mem_outNbhd.1 huv)).elim
      · exact ⟨v, hv1, mem_outNbhd.1 huv⟩
    · have huX : u ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_right _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.Y).card : ℝ) := by
        rw [B.out_XY u huX]; exact mul_pos B.ha_pos B.nY_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvY⟩
      rw [← H.Y_union] at hvY
      rcases Finset.mem_union.1 hvY with hv0 | hv1
      · exact (H.no_X1_Y0 u hu v hv0 (mem_outNbhd.1 huv)).elim
      · exact ⟨v, hv1, mem_outNbhd.1 huv⟩
    · have huY : u ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_right _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.Z).card : ℝ) := by
        rw [B.out_YZ u huY]; exact mul_pos B.hb_pos B.nZ_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvZ⟩
      rw [← H.Z_union] at hvZ
      rcases Finset.mem_union.1 hvZ with hv0 | hv1
      · exact ⟨v, hv0, mem_outNbhd.1 huv⟩
      · exact (H.no_Y1_Z1 u hu v hv1 (mem_outNbhd.1 huv)).elim
    · have huZ : u ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_left _ hu
      have hpos : (0 : ℝ) < ((outNbhd D u ∩ B.X).card : ℝ) := by
        rw [B.out_ZX u huZ]; exact mul_pos B.hc_pos B.nX_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases Finset.mem_inter.1 hv with ⟨huv, hvX⟩
      rw [← H.X_union] at hvX
      rcases Finset.mem_union.1 hvX with hv0 | hv1
      · exact ⟨v, hv0, mem_outNbhd.1 huv⟩
      · exact (H.no_Z0_X1 u hu v hv1 (mem_outNbhd.1 huv)).elim
  -- Every vertex in `half k` reaches EVERY vertex in `half (k + 2)` in 2 steps!
  have hstep2 : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half (k + 2) →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    have hX0R : 2 * (H.X₀.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast H.X₀_card
    have hX1R : 2 * (H.X₁.card : ℝ) = (B.X.card : ℝ) := by exact_mod_cast H.X₁_card
    have hY0R : 2 * (H.Y₀.card : ℝ) = (B.Y.card : ℝ) := by exact_mod_cast H.Y₀_card
    have hY1R : 2 * (H.Y₁.card : ℝ) = (B.Y.card : ℝ) := by exact_mod_cast H.Y₁_card
    have hZ0R : 2 * (H.Z₀.card : ℝ) = (B.Z.card : ℝ) := by exact_mod_cast H.Z₀_card
    have hZ1R : 2 * (H.Z₁.card : ℝ) = (B.Z.card : ℝ) := by exact_mod_cast H.Z₁_card
    fin_cases k
    · -- `X₀ → Y₀ → Z₁`
      have huX : u ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_left _ hu
      have hwZ : w ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_right _ hw
      have heq1 : outNbhd D u ∩ H.Y₀ = outNbhd D u ∩ B.Y := by
        ext y; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Y_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Y_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_X0_Y1 u hu y h1' (mem_outNbhd.1 h1)).elim
      have heq2 : inNbhd D w ∩ H.Y₀ = inNbhd D w ∩ B.Y := by
        ext y; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Y_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Y_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_Y1_Z1 y h1' w hw (mem_inNbhd.1 h1)).elim
      refine htwo_step u w H.Y₀ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_XY u huX, B.in_YZ w hwZ]
      nlinarith [B.ha, B.hb, B.nY_pos]
    · -- `Y₀ → Z₁ → X₁`
      have huY : u ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_left _ hu
      have hwX : w ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_right _ hw
      have heq1 : outNbhd D u ∩ H.Z₁ = outNbhd D u ∩ B.Z := by
        ext z; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Z_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Z_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_Y0_Z0 u hu z h0 (mem_outNbhd.1 h1)).elim
        · exact h1'
      have heq2 : inNbhd D w ∩ H.Z₁ = inNbhd D w ∩ B.Z := by
        ext z; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Z_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Z_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_Z0_X1 z h0 w hw (mem_inNbhd.1 h1)).elim
        · exact h1'
      refine htwo_step u w H.Z₁ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_YZ u huY, B.in_ZX w hwX]
      nlinarith [B.hb, B.hc, B.nZ_pos]
    · -- `Z₁ → X₁ → Y₁`
      have huZ : u ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_right _ hu
      have hwY : w ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_right _ hw
      have heq1 : outNbhd D u ∩ H.X₁ = outNbhd D u ∩ B.X := by
        ext x; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.X_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.X_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_Z1_X0 u hu x h0 (mem_outNbhd.1 h1)).elim
        · exact h1'
      have heq2 : inNbhd D w ∩ H.X₁ = inNbhd D w ∩ B.X := by
        ext x; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.X_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.X_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_X0_Y1 x h0 w hw (mem_inNbhd.1 h1)).elim
        · exact h1'
      refine htwo_step u w H.X₁ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_ZX u huZ, B.in_XY w hwY]
      nlinarith [B.hc, B.ha, B.nX_pos]
    · -- `X₁ → Y₁ → Z₀`
      have huX : u ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_right _ hu
      have hwZ : w ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_left _ hw
      have heq1 : outNbhd D u ∩ H.Y₁ = outNbhd D u ∩ B.Y := by
        ext y; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Y_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Y_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_X1_Y0 u hu y h0 (mem_outNbhd.1 h1)).elim
        · exact h1'
      have heq2 : inNbhd D w ∩ H.Y₁ = inNbhd D w ∩ B.Y := by
        ext y; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Y_union]; exact Finset.mem_union_right _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Y_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact (H.no_Y0_Z0 y h0 w hw (mem_inNbhd.1 h1)).elim
        · exact h1'
      refine htwo_step u w H.Y₁ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_XY u huX, B.in_YZ w hwZ]
      nlinarith [B.ha, B.hb, B.nY_pos]
    · -- `Y₁ → Z₀ → X₀`
      have huY : u ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_right _ hu
      have hwX : w ∈ B.X := by rw [← H.X_union]; exact Finset.mem_union_left _ hw
      have heq1 : outNbhd D u ∩ H.Z₀ = outNbhd D u ∩ B.Z := by
        ext z; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Z_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Z_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_Y1_Z1 u hu z h1' (mem_outNbhd.1 h1)).elim
      have heq2 : inNbhd D w ∩ H.Z₀ = inNbhd D w ∩ B.Z := by
        ext z; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.Z_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.Z_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_Z1_X0 z h1' w hw (mem_inNbhd.1 h1)).elim
      refine htwo_step u w H.Z₀ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_YZ u huY, B.in_ZX w hwX]
      nlinarith [B.hb, B.hc, B.nZ_pos]
    · -- `Z₀ → X₀ → Y₀`
      have huZ : u ∈ B.Z := by rw [← H.Z_union]; exact Finset.mem_union_left _ hu
      have hwY : w ∈ B.Y := by rw [← H.Y_union]; exact Finset.mem_union_left _ hw
      have heq1 : outNbhd D u ∩ H.X₀ = outNbhd D u ∩ B.X := by
        ext x; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.X_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.X_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_Z0_X1 u hu x h1' (mem_outNbhd.1 h1)).elim
      have heq2 : inNbhd D w ∩ H.X₀ = inNbhd D w ∩ B.X := by
        ext x; simp only [Finset.mem_inter]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← H.X_union]; exact Finset.mem_union_left _ h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        rw [← H.X_union] at h2
        rcases Finset.mem_union.1 h2 with h0 | h1'
        · exact h0
        · exact (H.no_X1_Y0 x h1' w hw (mem_inNbhd.1 h1)).elim
      refine htwo_step u w H.X₀ Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [heq1, heq2, B.out_ZX u huZ, B.in_XY w hwY]
      nlinarith [B.hc, B.ha, B.nX_pos]
  -- Reachability between any two halves in `≤ 7` steps (case split on `kw - ku : Fin 6`)
  have hstep3 : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half (k + 3) →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    obtain ⟨v, hv, huv⟩ := hstep1 k u hu
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single huv)
      (hstep2 (k + 1) v w hv (by simpa [add_assoc] using hw))
  have hstep4 : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half (k + 4) →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    obtain ⟨v, hv⟩ := hhalf_ne (k + 2)
    exact Relation.ReflTransGen.trans (hstep2 k u v hu hv)
      (hstep2 (k + 2) v w hv (by simpa [add_assoc] using hw))
  have hstep5 : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half (k + 5) →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    obtain ⟨v, hv, huv⟩ := hstep1 k u hu
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single huv)
      (hstep4 (k + 1) v w hv (by simpa [add_assoc] using hw))
  have hstep0 : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half k →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    obtain ⟨v, hv⟩ := hhalf_ne (k + 2)
    exact Relation.ReflTransGen.trans (hstep2 k u v hu hv)
      (hstep4 (k + 2) v w hv (by
        have h6 : (k + 2) + 4 = k := by fin_cases k <;> rfl
        rwa [h6]))
  have hstep1_all : ∀ (k : Fin 6) (u w : V), u ∈ half k → w ∈ half (k + 1) →
      Relation.ReflTransGen D.adj u w := by
    intro k u w hu hw
    obtain ⟨v, hv⟩ := hhalf_ne (k + 2)
    exact Relation.ReflTransGen.trans (hstep2 k u v hu hv)
      (hstep5 (k + 2) v w hv (by
        have h7 : (k + 2) + 5 = k + 1 := by fin_cases k <;> rfl
        rwa [h7]))
  have hstep_all : ∀ (r ku : Fin 6) (u w : V), u ∈ half ku → w ∈ half (ku + r) →
      Relation.ReflTransGen D.adj u w := by
    intro r ku u w hku hkw
    fin_cases r
    · exact hstep0 ku u w hku (by simpa using hkw)
    · exact hstep1_all ku u w hku (by simpa using hkw)
    · exact hstep2 ku u w hku (by simpa using hkw)
    · exact hstep3 ku u w hku (by simpa using hkw)
    · exact hstep4 ku u w hku (by simpa using hkw)
    · exact hstep5 ku u w hku (by simpa using hkw)
  have hSC : D.IsStronglyConnected := by
    intro u w
    obtain ⟨ku, hku⟩ := hmem_half u
    obtain ⟨kw, hkw⟩ := hmem_half w
    exact hstep_all (kw - ku) ku u w hku (by simpa [add_sub_cancel] using hkw)
  obtain ⟨hO, hI⟩ := StationaryQuadratic.strong_card_ge_two_nbhd_nonempty (by omega) hSC
  exact ⟨by omega, hSC, hO, hI⟩

private lemma dense_bridge_lift_out [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ)
    (u : Fin 3 → ℝ) (v : V) :
    let blk : V → Fin 3 := fun w => if w ∈ B.X then 0 else if w ∈ B.Y then 1 else 2
    let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
    let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
    let M := bridgeQuotientMat
      ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
      ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
      ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
      B.a B.b B.c B.f
    uV v + 3 * outMass D uV v = (M *ᵥ u) (blk v) := by
  dsimp only
  let blk : V → Fin 3 := fun w => if w ∈ B.X then 0 else if w ∈ B.Y then 1 else 2
  let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
  let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
  have hblkX : ∀ w ∈ B.X, blk w = 0 := fun w hw => by simp [blk, hw]
  have hblkY : ∀ w ∈ B.Y, blk w = 1 := fun w hw => by
    have hnotX : w ∉ B.X := Finset.disjoint_right.1 B.disj_XY hw
    simp [blk, hnotX, hw]
  have hblkZ : ∀ w ∈ B.Z, blk w = 2 := fun w hw => by
    have hnotX : w ∉ B.X := Finset.disjoint_left.1 B.disj_ZX hw
    have hnotY : w ∉ B.Y := Finset.disjoint_right.1 B.disj_YZ hw
    simp [blk, hnotX, hnotY]
  have hmass_eq : ∀ (S : Finset V) (i : Fin 3), (∀ w ∈ S, blk w = i) →
      mass uV S = (S.card : ℝ) * (u i / nblk i) := fun S i hbi => by
    have hc : ∑ w ∈ S, uV w = ∑ _w ∈ S, (u i / nblk i) :=
      Finset.sum_congr rfl fun w hw => by simp [uV, hbi w hw]
    unfold mass; rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hpart := B.sum_inter_blocks (outNbhd D v) uV
  change outMass D uV v =
    mass uV (outNbhd D v ∩ B.X) + mass uV (outNbhd D v ∩ B.Y) + mass uV (outNbhd D v ∩ B.Z) at hpart
  rw [hmass_eq _ 0 (fun w hw => hblkX w (Finset.mem_inter.1 hw).2),
    hmass_eq _ 1 (fun w hw => hblkY w (Finset.mem_inter.1 hw).2),
    hmass_eq _ 2 (fun w hw => hblkZ w (Finset.mem_inter.1 hw).2)] at hpart
  have hn0 : nblk 0 = (B.X.card : ℝ) := rfl
  have hn1 : nblk 1 = (B.Y.card : ℝ) := rfl
  have hn2 : nblk 2 = (B.Z.card : ℝ) := rfl
  let M := bridgeQuotientMat
    ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
    ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
    ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
    B.a B.b B.c B.f
  change uV v + 3 * outMass D uV v = (M *ᵥ u) (blk v)
  rcases B.mem_blocks v with hvX | hvY | hvZ
  · have hZ0 : outNbhd D v ∩ B.Z = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz =>
      B.no_XZ v hvX z (Finset.mem_inter.1 hz).2 (mem_outNbhd.1 (Finset.mem_inter.1 hz).1)
    have hMu0 : (M *ᵥ u) 0 = ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)) * u 0 + 3 * B.a * u 1 := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        bridgeQuotientMat_00, bridgeQuotientMat_01, bridgeQuotientMat_02, zero_mul, add_zero]
    rw [hpart, (hregX v hvX).1, B.out_XY v hvX, hZ0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    dsimp only [uV]
    rw [hblkX v hvX, hMu0, hn0, hn1]
    have hY : B.a * (B.Y.card : ℝ) * (u 1 / (B.Y.card : ℝ)) = B.a * u 1 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nY_pos.ne']
    rw [hY]; ring
  · have hMu1 : (M *ᵥ u) 1 =
        3 * B.f * u 0 + ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)) * u 1 + 3 * B.b * u 2 := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        bridgeQuotientMat_10, bridgeQuotientMat_11, bridgeQuotientMat_12]
    rw [hpart, B.out_YX v hvY, (hregY v hvY).1, B.out_YZ v hvY]
    dsimp only [uV]
    rw [hblkY v hvY, hMu1, hn0, hn1, hn2]
    have hX : B.f * (B.X.card : ℝ) * (u 0 / (B.X.card : ℝ)) = B.f * u 0 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nX_pos.ne']
    have hZ : B.b * (B.Z.card : ℝ) * (u 2 / (B.Z.card : ℝ)) = B.b * u 2 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nZ_pos.ne']
    rw [hX, hZ]; ring
  · have hY0 : outNbhd D v ∩ B.Y = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun y hy =>
      B.no_ZY v hvZ y (Finset.mem_inter.1 hy).2 (mem_outNbhd.1 (Finset.mem_inter.1 hy).1)
    have hMu2 : (M *ᵥ u) 2 = 3 * B.c * u 0 + ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)) * u 2 := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        bridgeQuotientMat_20, bridgeQuotientMat_21, bridgeQuotientMat_22, zero_mul, add_zero]
    rw [hpart, B.out_ZX v hvZ, hY0, (hregZ v hvZ).1, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    dsimp only [uV]
    rw [hblkZ v hvZ, hMu2, hn0, hn2]
    have hX : B.c * (B.X.card : ℝ) * (u 0 / (B.X.card : ℝ)) = B.c * u 0 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nX_pos.ne']
    rw [hX]; ring

private lemma dense_bridge_lift_in [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ)
    (u : Fin 3 → ℝ) (v : V) :
    let blk : V → Fin 3 := fun w => if w ∈ B.X then 0 else if w ∈ B.Y then 1 else 2
    let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
    let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
    let M := bridgeQuotientMat
      ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
      ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
      ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
      B.a B.b B.c B.f
    uV v + 3 * inMass D uV v = (Mᵀ *ᵥ u) (blk v) := by
  dsimp only
  let blk : V → Fin 3 := fun w => if w ∈ B.X then 0 else if w ∈ B.Y then 1 else 2
  let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
  let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
  have hblkX : ∀ w ∈ B.X, blk w = 0 := fun w hw => by simp [blk, hw]
  have hblkY : ∀ w ∈ B.Y, blk w = 1 := fun w hw => by
    have hnotX : w ∉ B.X := Finset.disjoint_right.1 B.disj_XY hw
    simp [blk, hnotX, hw]
  have hblkZ : ∀ w ∈ B.Z, blk w = 2 := fun w hw => by
    have hnotX : w ∉ B.X := Finset.disjoint_left.1 B.disj_ZX hw
    have hnotY : w ∉ B.Y := Finset.disjoint_right.1 B.disj_YZ hw
    simp [blk, hnotX, hnotY]
  have hmass_eq : ∀ (S : Finset V) (i : Fin 3), (∀ w ∈ S, blk w = i) →
      mass uV S = (S.card : ℝ) * (u i / nblk i) := fun S i hbi => by
    have hc : ∑ w ∈ S, uV w = ∑ _w ∈ S, (u i / nblk i) :=
      Finset.sum_congr rfl fun w hw => by simp [uV, hbi w hw]
    unfold mass; rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hpart := B.sum_inter_blocks (inNbhd D v) uV
  change inMass D uV v =
    mass uV (inNbhd D v ∩ B.X) + mass uV (inNbhd D v ∩ B.Y) + mass uV (inNbhd D v ∩ B.Z) at hpart
  rw [hmass_eq _ 0 (fun w hw => hblkX w (Finset.mem_inter.1 hw).2),
    hmass_eq _ 1 (fun w hw => hblkY w (Finset.mem_inter.1 hw).2),
    hmass_eq _ 2 (fun w hw => hblkZ w (Finset.mem_inter.1 hw).2)] at hpart
  have hn0 : nblk 0 = (B.X.card : ℝ) := rfl
  have hn1 : nblk 1 = (B.Y.card : ℝ) := rfl
  have hn2 : nblk 2 = (B.Z.card : ℝ) := rfl
  let M := bridgeQuotientMat
    ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
    ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
    ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
    B.a B.b B.c B.f
  change uV v + 3 * inMass D uV v = (Mᵀ *ᵥ u) (blk v)
  rcases B.mem_blocks v with hvX | hvY | hvZ
  · have hMtu0 : (Mᵀ *ᵥ u) 0 =
        ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)) * u 0 + 3 * B.f * u 1 + 3 * B.c * u 2 := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        bridgeQuotientMat_00, bridgeQuotientMat_10, bridgeQuotientMat_20]
    rw [hpart, (hregX v hvX).2, B.in_YX v hvX, B.in_ZX v hvX]
    dsimp only [uV]
    rw [hblkX v hvX, hMtu0, hn0, hn1, hn2]
    have hY : B.f * (B.Y.card : ℝ) * (u 1 / (B.Y.card : ℝ)) = B.f * u 1 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nY_pos.ne']
    have hZ : B.c * (B.Z.card : ℝ) * (u 2 / (B.Z.card : ℝ)) = B.c * u 2 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nZ_pos.ne']
    rw [hY, hZ]; ring
  · have hZ0 : inNbhd D v ∩ B.Z = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz =>
      B.no_ZY z (Finset.mem_inter.1 hz).2 v hvY (mem_inNbhd.1 (Finset.mem_inter.1 hz).1)
    have hMtu1 : (Mᵀ *ᵥ u) 1 = 3 * B.a * u 0 + ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)) * u 1 := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        bridgeQuotientMat_01, bridgeQuotientMat_11, bridgeQuotientMat_21, zero_mul, add_zero]
    rw [hpart, B.in_XY v hvY, (hregY v hvY).2, hZ0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    dsimp only [uV]
    rw [hblkY v hvY, hMtu1, hn0, hn1]
    have hX : B.a * (B.X.card : ℝ) * (u 0 / (B.X.card : ℝ)) = B.a * u 0 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nX_pos.ne']
    rw [hX]; ring
  · have hX0 : inNbhd D v ∩ B.X = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx =>
      B.no_XZ x (Finset.mem_inter.1 hx).2 v hvZ (mem_inNbhd.1 (Finset.mem_inter.1 hx).1)
    have hMtu2 : (Mᵀ *ᵥ u) 2 = 3 * B.b * u 1 + ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)) * u 2 := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        bridgeQuotientMat_02, bridgeQuotientMat_12, bridgeQuotientMat_22, zero_mul, zero_add]
    rw [hpart, hX0, B.in_YZ v hvZ, (hregZ v hvZ).2, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    dsimp only [uV]
    rw [hblkZ v hvZ, hMtu2, hn1, hn2]
    have hY : B.b * (B.Y.card : ℝ) * (u 1 / (B.Y.card : ℝ)) = B.b * u 1 := by
      rw [mul_assoc, mul_div_cancel₀ _ B.nY_pos.ne']
    rw [hY]; ring

/-- **Astra #126 Theorem 5.2 (Full Vertex Lift & Both Strict Stationary Scores):**
For any regular-interior `DenseBridgeData D` whose quotient load equation `M *ᵥ ℓ = 1` has a
strictly positive solution `ℓ > 0`, let `m` be the unique stationary probability of
`L_q = M * diagonal ℓ`, let `ξ` be the block-constant lift `ξ_v = ℓ_i / n_i`, let `μ` be the
block-constant lift `μ_v = m_i / n_i`, and let `π_v ∝ μ_v * o_v` be the normalized outgoing-walk
law. Then:
1. `ξ > 0` is the UNIQUE solution of `loadMatrix D 3 *ᵥ ξ = 1` (via `loadMatrix_nat_mulVec_injective`);
2. `π > 0` is the UNIQUE stationary probability of `weightBiasedMarkov D ξ`, `dualProb π (outMass D ξ) = μ`,
   `secondMarkov D 3 ξ` is row-stochastic (`secondMarkov_stochastic`), and `μ` is stationary for
   `secondMarkov D 3 ξ` (`secondMarkov_stationary`);
3. `stationaryQuad D 3 μ = m ⬝ᵥ (M *ᵥ m) < 1`;
4. **Exponent-1 score:** `U_1 = stationaryScore D ξ π / dualLambda π (outMass D ξ) = powerScore D ξ h 1 ≥ 1 - C > 0`,
   with `0 < stationaryScore D ξ π`, `U_1 = 1 - C + stationaryStepCorrection D ξ μ h`, and
   `0 ≤ stationaryStepCorrection D ξ μ h`;
5. **Exponent-2 score:** `U_2 = powerScore D ξ h 2 = 1 - C + E_{R,2} > 0` with
   `E_{R,2} = nonEdgeEnergy D ξ h 2 ≥ 0` (via `exponent_two_nonedge_sos`);
6. **Full `[1, 2]` power window:** `0 < 1 - C ≤ powerScore D ξ h β` for every `1 ≤ β ≤ 2`
   (via `power_ge_one_lower_bound`). -/
theorem dense_bridge_stationary_scores_pos [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) {dX dY dZ : ℕ}
    (hregX : IsBlockInternalRegular D B.X dX)
    (hregY : IsBlockInternalRegular D B.Y dY)
    (hregZ : IsBlockInternalRegular D B.Z dZ)
    {ℓ : Fin 3 → ℝ} (hℓ_pos : ∀ i : Fin 3, 0 < ℓ i)
    (hload : bridgeQuotientMat
        ((1 + 3 * (dX : ℝ)) / (B.X.card : ℝ))
        ((1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ))
        ((1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ))
        B.a B.b B.c B.f *ᵥ ℓ = fun _ => 1) :
    let αX : ℝ := (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
    let αY : ℝ := (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
    let αZ : ℝ := (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
    let M := bridgeQuotientMat αX αY αZ B.a B.b B.c B.f
    let blk : V → Fin 3 := fun v => if v ∈ B.X then 0 else if v ∈ B.Y then 1 else 2
    let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
    let ξ : V → ℝ := fun v => ℓ (blk v) / nblk (blk v)
    ∃ (m : Fin 3 → ℝ) (π : V → ℝ),
      let μ : V → ℝ := fun v => m (blk v) / nblk (blk v)
      let hV : V → ℝ := normPotential π ξ (outMass D ξ)
      let C : ℝ := m ⬝ᵥ (M *ᵥ m)
      -- Quotient stationarity & strictness
      (∀ i : Fin 3, 0 < m i) ∧ (∑ i : Fin 3, m i = 1) ∧
      ((M * Matrix.diagonal ℓ)ᵀ *ᵥ m = m) ∧
      -- Unique vertex load lift
      (∀ v : V, 0 < ξ v) ∧
      (loadMatrix D 3 *ᵥ ξ = fun _ => 1) ∧
      (∀ ξ' : V → ℝ, loadMatrix D 3 *ᵥ ξ' = (fun _ => 1) → ξ' = ξ) ∧
      -- Unique vertex stationary laws (`weightBiasedMarkov` & `secondMarkov`)
      (∀ v : V, 0 < π v) ∧ (∑ v : V, π v = 1) ∧
      ((weightBiasedMarkov D ξ)ᵀ *ᵥ π = π) ∧
      (∀ π' : V → ℝ, (∀ v, 0 ≤ π' v) → (∑ v, π' v = 1) →
        (weightBiasedMarkov D ξ)ᵀ *ᵥ π' = π' → π' = π) ∧
      (dualProb π (outMass D ξ) = μ) ∧
      (IsNonneg (secondMarkov D 3 ξ) ∧ secondMarkov D 3 ξ *ᵥ (fun _ => 1) = fun _ => 1) ∧
      ((secondMarkov D 3 ξ)ᵀ *ᵥ μ = μ) ∧
      -- Strict quadratic bound & BOTH stationary scores
      (stationaryQuad D 3 μ = C ∧ C < 1) ∧
      (quotientU1 M ℓ m = stationaryScore D ξ π / dualLambda π (outMass D ξ) ∧
        quotientU1 M ℓ m = powerScore D ξ hV 1 ∧
        1 - C ≤ quotientU1 M ℓ m ∧ 0 < quotientU1 M ℓ m ∧
        0 < stationaryScore D ξ π ∧
        quotientU1 M ℓ m = 1 - C + stationaryStepCorrection D ξ μ hV ∧
        0 ≤ stationaryStepCorrection D ξ μ hV) ∧
      (quotientU2 M ℓ m = powerScore D ξ hV 2 ∧
        quotientER2 M ℓ m = nonEdgeEnergy D ξ hV 2 ∧
        0 ≤ quotientER2 M ℓ m ∧
        quotientU2 M ℓ m = 1 - C + quotientER2 M ℓ m ∧
        0 < quotientU2 M ℓ m) ∧
      (∀ β : ℝ, 1 ≤ β → β ≤ 2 → 0 < powerScore D ξ hV β) := by
  dsimp only
  set αX : ℝ := (1 + 3 * (dX : ℝ)) / (B.X.card : ℝ)
  set αY : ℝ := (1 + 3 * (dY : ℝ)) / (B.Y.card : ℝ)
  set αZ : ℝ := (1 + 3 * (dZ : ℝ)) / (B.Z.card : ℝ)
  let M := bridgeQuotientMat αX αY αZ B.a B.b B.c B.f
  let blk : V → Fin 3 := fun v => if v ∈ B.X then 0 else if v ∈ B.Y then 1 else 2
  let nblk : Fin 3 → ℝ := ![(B.X.card : ℝ), (B.Y.card : ℝ), (B.Z.card : ℝ)]
  let ξ : V → ℝ := fun v => ℓ (blk v) / nblk (blk v)
  obtain ⟨_, ha_half, hb_half, hc_half⟩ := two_equal_halves B
  obtain ⟨_, _, ⟨hαX_pos, hαX_lt⟩, ⟨hαY_pos, hαY_lt⟩, _, ⟨hαZ_pos, hαZ_le⟩⟩ :=
    confined_half_alpha_lt_three_fifths B hregX hregY hregZ
  obtain ⟨hf_lt_c, _, _, hC_lt_all⟩ :=
    dense_bridge_strict_quad_lt_one B hregX hregY hregZ hℓ_pos hload
  obtain ⟨hcard2, hSC, hO, _⟩ := dense_bridge_stronglyConnected B
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hLq_nn, _, m, ⟨hm_sum, hm_stat, hm_pos⟩, _⟩ :=
    quotient_stationary_exists_unique B.ha_pos B.hb_pos B.hc_pos B.hf_nonneg
      hαX_pos.le hαY_pos.le hαZ_pos.le hℓ_pos hload
  -- Block indicator helper lemmas
  have hblkX : ∀ v ∈ B.X, blk v = 0 := fun v hv => by simp [blk, hv]
  have hblkY : ∀ v ∈ B.Y, blk v = 1 := fun v hv => by
    have hnotX : v ∉ B.X := Finset.disjoint_right.1 B.disj_XY hv
    simp [blk, hnotX, hv]
  have hblkZ : ∀ v ∈ B.Z, blk v = 2 := fun v hv => by
    have hnotX : v ∉ B.X := Finset.disjoint_left.1 B.disj_ZX hv
    have hnotY : v ∉ B.Y := Finset.disjoint_right.1 B.disj_YZ hv
    simp [blk, hnotX, hnotY]
  have hnblk_pos : ∀ i : Fin 3, 0 < nblk i := by
    intro i; fin_cases i
    · exact B.nX_pos
    · exact B.nY_pos
    · exact B.nZ_pos
  have hlift_out : ∀ (u : Fin 3 → ℝ) (v : V),
      let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
      uV v + 3 * outMass D uV v = (M *ᵥ u) (blk v) :=
    fun u v => dense_bridge_lift_out B hregX hregY hregZ u v
  have hlift_in : ∀ (u : Fin 3 → ℝ) (v : V),
      let uV : V → ℝ := fun w => u (blk w) / nblk (blk w)
      uV v + 3 * inMass D uV v = (Mᵀ *ᵥ u) (blk v) :=
    fun u v => dense_bridge_lift_in B hregX hregY hregZ u v
  -- Vertex load `ξ > 0`, `(I + 3 A) ξ = 1`, and uniqueness via `loadMatrix_nat_mulVec_injective`
  have hξ_pos : ∀ v : V, 0 < ξ v := fun v => div_pos (hℓ_pos (blk v)) (hnblk_pos (blk v))
  have hξ_load : loadMatrix D 3 *ᵥ ξ = fun _ => 1 := by
    ext v
    rw [loadMatrix_mulVec]
    exact (hlift_out ℓ v).trans (congrFun hload (blk v))
  have hξ_uniq : ∀ ξ' : V → ℝ, loadMatrix D 3 *ᵥ ξ' = (fun _ => 1) → ξ' = ξ := fun ξ' h' =>
    loadMatrix_nat_mulVec_injective D (q := 3) (by omega) (by rw [Nat.cast_ofNat, h', hξ_load])
  -- Construct vertex stationary laws `μ` and `π`
  let μ : V → ℝ := fun v => m (blk v) / nblk (blk v)
  have hμ_pos : ∀ v : V, 0 < μ v := fun v => div_pos (hm_pos (blk v)) (hnblk_pos (blk v))
  have hμ_sum : ∑ v : V, μ v = 1 := by
    rw [B.sum_univ_blocks]
    have hblk_m : ∀ (S : Finset V) (i : Fin 3), (∀ v ∈ S, blk v = i) → (S.card : ℝ) = nblk i →
        ∑ v ∈ S, μ v = m i := fun S i hbi hcard => by
      have hc : ∑ v ∈ S, μ v = ∑ _v ∈ S, (m i / nblk i) :=
        Finset.sum_congr rfl fun v hv => by simp [μ, hbi v hv]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ (hnblk_pos i).ne']
    rw [hblk_m B.X 0 hblkX rfl, hblk_m B.Y 1 hblkY rfl, hblk_m B.Z 2 hblkZ rfl]
    simpa [Fin.sum_univ_three] using hm_sum
  have ho_pos : ∀ v : V, 0 < outMass D ξ v := fun v =>
    Finset.sum_pos (fun u _ => hξ_pos u) (hO v)
  set Zπ : ℝ := ∑ v : V, μ v * outMass D ξ v
  have hZπ_pos : 0 < Zπ :=
    Finset.sum_pos (fun v _ => mul_pos (hμ_pos v) (ho_pos v)) Finset.univ_nonempty
  let π : V → ℝ := fun v => μ v * outMass D ξ v / Zπ
  have hπ_pos : ∀ v : V, 0 < π v := fun v => div_pos (mul_pos (hμ_pos v) (ho_pos v)) hZπ_pos
  have hπ_sum : ∑ v : V, π v = 1 := by
    unfold π; rw [← Finset.sum_div]; exact div_self hZπ_pos.ne'
  -- Verify `dualProb π (outMass D ξ) = μ` and `normPotential = m_i / ℓ_i`
  have hdual_Λ : dualLambda π (outMass D ξ) = Zπ⁻¹ := by
    unfold dualLambda dualMeasure π
    have hpt : ∀ v : V, (μ v * outMass D ξ v / Zπ) / outMass D ξ v = μ v / Zπ := fun v => by
      rw [div_right_comm, mul_div_cancel_right₀ _ (ho_pos v).ne']
    simp_rw [hpt, ← Finset.sum_div, hμ_sum, one_div]
  have hdual_eq : dualProb π (outMass D ξ) = μ := by
    ext v
    unfold dualProb dualMeasure
    rw [hdual_Λ]
    dsimp only [π]
    calc (μ v * outMass D ξ v / Zπ) / outMass D ξ v / Zπ⁻¹
        = (μ v * (outMass D ξ v / outMass D ξ v)) * (Zπ⁻¹ / Zπ⁻¹) := by ring
      _ = μ v := by rw [div_self (ho_pos v).ne', div_self (inv_ne_zero hZπ_pos.ne'), mul_one, mul_one]
  have hhV_eq : ∀ v : V, normPotential π ξ (outMass D ξ) v = m (blk v) / ℓ (blk v) := fun v => by
    unfold normPotential
    rw [hdual_eq]
    dsimp only [μ, ξ]
    exact div_div_div_cancel_right₀ (hnblk_pos (blk v)).ne' _ _
  -- Verify `(weightBiasedMarkov D ξ)ᵀ *ᵥ π = π`
  have hMt_m : ∀ i : Fin 3, (Mᵀ *ᵥ m) i = m i / ℓ i := fun i => by
    have hi := congrFun hm_stat i
    have hmul : ((Matrix.diagonal ℓ * Mᵀ) *ᵥ m) i = ℓ i * (Mᵀ *ᵥ m) i := by
      rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec_diagonal]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at hi
    rw [hmul] at hi
    exact (eq_div_iff (hℓ_pos i).ne').2 (by linarith)
  have hPπ : (weightBiasedMarkov D ξ)ᵀ *ᵥ π = π := by
    ext w
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov, Matrix.of_apply]
    have hpt : ∀ v : V, (if D.adj v w then ξ w / outMass D ξ v else 0) * π v =
        (ξ w / Zπ) * (if D.adj v w then μ v else 0) := fun v => by
      dsimp only [π]
      split_ifs
      · calc (ξ w / outMass D ξ v) * (μ v * outMass D ξ v / Zπ)
            = (ξ w / Zπ) * (μ v * (outMass D ξ v / outMass D ξ v)) := by ring
          _ = (ξ w / Zπ) * μ v := by rw [div_self (ho_pos v).ne', mul_one]
      · simp
    simp_rw [hpt, ← Finset.mul_sum]
    have hin_filt : ∑ v : V, (if D.adj v w then μ v else 0) = inMass D μ w := by
      have hfilt : inNbhd D w = Finset.univ.filter fun v => D.adj v w := by
        ext v; simp [mem_inNbhd]
      unfold inMass mass
      rw [hfilt, Finset.sum_filter]
    rw [hin_filt]
    have hrow_ξ : ξ w + 3 * outMass D ξ w = 1 := by
      have h := congrFun hξ_load w; rwa [loadMatrix_mulVec] at h
    have hin_μ : μ w + 3 * inMass D μ w = μ w / ξ w := by
      have h1 := hlift_in m w
      rw [hMt_m (blk w)] at h1
      have hratio : m (blk w) / ℓ (blk w) = μ w / ξ w := by
        dsimp only [μ, ξ]
        exact (div_div_div_cancel_right₀ (hnblk_pos (blk w)).ne' _ _).symm
      linarith
    have hbal : ξ w * inMass D μ w = μ w * outMass D ξ w := by
      have hξ0 : ξ w ≠ 0 := (hξ_pos w).ne'
      have hmul : ξ w * (μ w + 3 * inMass D μ w) = μ w := by
        rw [hin_μ]; exact mul_div_cancel₀ _ hξ0
      linear_combination (1 / 3 : ℝ) * hmul - (1 / 3 : ℝ) * μ w * hrow_ξ
    dsimp only [π]
    rw [div_mul_eq_mul_div, hbal]
  have hπ_uniq : ∀ π' : V → ℝ, (∀ v, 0 ≤ π' v) → (∑ v, π' v = 1) →
      (weightBiasedMarkov D ξ)ᵀ *ᵥ π' = π' → π' = π := fun π' hnn hsum hstat =>
    weightBiased_stationary_unique hcard2 hSC hξ_pos hπ_pos hπ_sum hPπ hnn hsum hstat
  have hL_st := secondMarkov_stochastic (by norm_num : (0 : ℝ) < 3) hξ_pos hξ_load
  have hL_stat : (secondMarkov D 3 ξ)ᵀ *ᵥ μ = μ := by
    rw [← hdual_eq]
    exact secondMarkov_stationary hξ_pos hO hξ_load hπ_pos hPπ
  -- Quotient quadratic form `C = m ⬝ᵥ (M *ᵥ m)` matches `stationaryQuad D 3 μ` and satisfies `C < 1`
  have hC_lt1 : m ⬝ᵥ (M *ᵥ m) < 1 :=
    hC_lt_all m (fun i => (hm_pos i).le) hm_sum (add_pos (hm_pos 0) (hm_pos 1))
  have hQuad_eq : stationaryQuad D 3 μ = m ⬝ᵥ (M *ᵥ m) := by
    rw [← hdual_eq, stationaryQuad_eq_sum_mul_sq hξ_pos hO hξ_load hπ_pos hPπ]
    simp_rw [hhV_eq]
    rw [B.sum_univ_blocks]
    have hblk_sum : ∀ (S : Finset V) (i : Fin 3), (∀ v ∈ S, blk v = i) → (S.card : ℝ) = nblk i →
        ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) ^ 2 = m i * (m i / ℓ i) := fun S i hbi hcard => by
      have hc : ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) ^ 2 =
          ∑ _v ∈ S, (ℓ i / nblk i) * (m i / ℓ i) ^ 2 :=
        Finset.sum_congr rfl fun v hv => by simp [ξ, hbi v hv]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard]
      calc nblk i * ((ℓ i / nblk i) * (m i / ℓ i) ^ 2)
          = (nblk i * (ℓ i / nblk i)) * (m i / ℓ i) ^ 2 := by ring
        _ = (ℓ i * (m i / ℓ i)) * (m i / ℓ i) := by
              rw [mul_div_cancel₀ _ (hnblk_pos i).ne']; ring
        _ = m i * (m i / ℓ i) := by rw [mul_div_cancel₀ _ (hℓ_pos i).ne']
    rw [hblk_sum B.X 0 hblkX rfl, hblk_sum B.Y 1 hblkY rfl, hblk_sum B.Z 2 hblkZ rfl]
    have hC_m : m ⬝ᵥ (M *ᵥ m) = ∑ i : Fin 3, m i * (m i / ℓ i) := by
      calc m ⬝ᵥ (M *ᵥ m) = (Mᵀ *ᵥ m) ⬝ᵥ m := dotProduct_mulVec_eq_transpose M m m
        _ = ∑ i : Fin 3, (m i / ℓ i) * m i := Finset.sum_congr rfl fun i _ => by rw [hMt_m i]
        _ = ∑ i : Fin 3, m i * (m i / ℓ i) := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hC_m, Fin.sum_univ_three]
  -- Pointwise gap match: `nonMass D ξ v - outMass D ξ v = quotientGap M ℓ (blk v)`
  have hσ_eq : ∑ v : V, ξ v = ∑ i : Fin 3, ℓ i := by
    rw [B.sum_univ_blocks, Fin.sum_univ_three]
    have hblk_ξ : ∀ (S : Finset V) (i : Fin 3), (∀ v ∈ S, blk v = i) → (S.card : ℝ) = nblk i →
        ∑ v ∈ S, ξ v = ℓ i := fun S i hbi hcard => by
      have hc : ∑ v ∈ S, ξ v = ∑ _v ∈ S, (ℓ i / nblk i) :=
        Finset.sum_congr rfl fun v hv => by simp [ξ, hbi v hv]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ (hnblk_pos i).ne']
    rw [hblk_ξ B.X 0 hblkX rfl, hblk_ξ B.Y 1 hblkY rfl, hblk_ξ B.Z 2 hblkZ rfl]
  have hgap_eq : ∀ v : V, nonMass D ξ v - outMass D ξ v = quotientGap M ℓ (blk v) := fun v => by
    have hpart := oriented_vertex_partition_sum B.isOriented ξ v
    change ∑ w : V, ξ w = ξ v + outMass D ξ v + inMass D ξ v + nonMass D ξ v at hpart
    have hout_v : ξ v + 3 * outMass D ξ v = (M *ᵥ ℓ) (blk v) := hlift_out ℓ v
    have hin_v : ξ v + 3 * inMass D ξ v = (Mᵀ *ᵥ ℓ) (blk v) := hlift_in ℓ v
    have hrow_v : ξ v + 3 * outMass D ξ v = 1 := by
      rw [hout_v]; exact congrFun hload (blk v)
    have hdiff_M : (Mᵀ *ᵥ ℓ) (blk v) - (M *ᵥ ℓ) (blk v) =
        ∑ j : Fin 3, (M j (blk v) - M (blk v) j) * ℓ j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold quotientGap
    rw [← hσ_eq, ← hdiff_M]
    linarith
  -- Match `quotientU1` with `powerScore D ξ hV 1` and `stationaryScore D ξ π / dualLambda`
  let hV : V → ℝ := normPotential π ξ (outMass D ξ)
  have hU1_pow1 : quotientU1 M ℓ m = powerScore D ξ hV 1 := by
    unfold powerScore
    dsimp only [hV]
    simp_rw [Real.rpow_one, hhV_eq, hgap_eq]
    rw [B.sum_univ_blocks]
    have hblk_sum : ∀ (S : Finset V) (i : Fin 3), (∀ v ∈ S, blk v = i) → (S.card : ℝ) = nblk i →
        ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) * quotientGap M ℓ (blk v) =
          m i * quotientGap M ℓ i := fun S i hbi hcard => by
      have hc : ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) * quotientGap M ℓ (blk v) =
          ∑ _v ∈ S, (ℓ i / nblk i) * (m i / ℓ i) * quotientGap M ℓ i :=
        Finset.sum_congr rfl fun v hv => by simp [ξ, hbi v hv]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard]
      calc nblk i * ((ℓ i / nblk i) * (m i / ℓ i) * quotientGap M ℓ i)
          = (nblk i * (ℓ i / nblk i)) * (m i / ℓ i) * quotientGap M ℓ i := by ring
        _ = (ℓ i * (m i / ℓ i)) * quotientGap M ℓ i := by
              rw [mul_div_cancel₀ _ (hnblk_pos i).ne']
        _ = m i * quotientGap M ℓ i := by rw [mul_div_cancel₀ _ (hℓ_pos i).ne']
    rw [hblk_sum B.X 0 hblkX rfl, hblk_sum B.Y 1 hblkY rfl, hblk_sum B.Z 2 hblkZ rfl]
    unfold quotientU1
    rw [Fin.sum_univ_three]
  have hU1_stat : quotientU1 M ℓ m = stationaryScore D ξ π / dualLambda π (outMass D ξ) := by
    rw [hU1_pow1]
    unfold powerScore stationaryScore
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.rpow_one]
    have hξh : ξ v * hV v = dualProb π (outMass D ξ) v :=
      mul_div_cancel₀ _ (hξ_pos v).ne'
    rw [hξh]
    dsimp only [dualProb, dualMeasure]
    ring
  -- `U_1 ≥ 1 - C > 0` via the elementary scalar inequality (`h_i ≤ 3 / 2 ≤ 8 / 5`)
  have hM_le : ∀ i j : Fin 3, M i j ≤ 3 / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M] <;>
      linarith [ha_half, hb_half, hc_half, hf_lt_c, hαX_lt, hαY_lt, hαZ_le]
  have hh_le_85 : ∀ i : Fin 3, m i / ℓ i ≤ 8 / 5 := fun i => by
    rw [← hMt_m i]
    calc (Mᵀ *ᵥ m) i = ∑ j : Fin 3, M j i * m j := rfl
      _ ≤ ∑ j : Fin 3, (3 / 2 : ℝ) * m j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM_le j i) (hm_pos j).le
      _ = (3 / 2 : ℝ) * ∑ j : Fin 3, m j := (Finset.mul_sum _ _ _).symm
      _ = 3 / 2 := by rw [hm_sum, mul_one]
      _ ≤ 8 / 5 := by norm_num
  have hU1_ge : 1 - m ⬝ᵥ (M *ᵥ m) ≤ quotientU1 M ℓ m :=
    quotient_U1_ge_one_sub_C M hℓ_pos hload hLq_nn hm_pos hm_sum hm_stat hh_le_85
  have hU1_pos : 0 < quotientU1 M ℓ m := by linarith
  have hS_pos : 0 < stationaryScore D ξ π := by
    have hΛ_pos : 0 < dualLambda π (outMass D ξ) := dualLambda_pos hπ_pos ho_pos
    have : 0 < stationaryScore D ξ π / dualLambda π (outMass D ξ) := by linarith
    exact (div_pos_iff_of_pos_right hΛ_pos).1 this
  have hU1_corr := stationary_score_eq_one_sub_quad_add_correction B.isOriented hξ_pos hO hξ_load hπ_pos hPπ
  dsimp only at hU1_corr
  rw [← hU1_stat, hdual_eq, hQuad_eq] at hU1_corr
  have hcorr_nn := stationaryStepCorrection_nonneg B.isOriented hξ_pos hO hξ_load hπ_pos hPπ
  dsimp only at hcorr_nn
  rw [hdual_eq] at hcorr_nn
  -- Match `quotientU2` with `powerScore D ξ hV 2` and `quotientER2` with `nonEdgeEnergy D ξ hV 2`
  have hU2_pow2 : quotientU2 M ℓ m = powerScore D ξ hV 2 := by
    unfold powerScore
    have hpow : ∀ v : V, (hV v) ^ (2 : ℝ) = (m (blk v) / ℓ (blk v)) ^ 2 := fun v => by
      dsimp only [hV]
      rw [hhV_eq v, Real.rpow_two]
    simp_rw [hpow, hgap_eq]
    rw [B.sum_univ_blocks]
    have hblk_sum : ∀ (S : Finset V) (i : Fin 3), (∀ v ∈ S, blk v = i) → (S.card : ℝ) = nblk i →
        ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) ^ 2 * quotientGap M ℓ (blk v) =
          m i * (m i / ℓ i) * quotientGap M ℓ i := fun S i hbi hcard => by
      have hc : ∑ v ∈ S, ξ v * (m (blk v) / ℓ (blk v)) ^ 2 * quotientGap M ℓ (blk v) =
          ∑ _v ∈ S, (ℓ i / nblk i) * (m i / ℓ i) ^ 2 * quotientGap M ℓ i :=
        Finset.sum_congr rfl fun v hv => by simp [ξ, hbi v hv]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hcard]
      calc nblk i * ((ℓ i / nblk i) * (m i / ℓ i) ^ 2 * quotientGap M ℓ i)
          = (nblk i * (ℓ i / nblk i)) * (m i / ℓ i) ^ 2 * quotientGap M ℓ i := by ring
        _ = (ℓ i * (m i / ℓ i)) * (m i / ℓ i) * quotientGap M ℓ i := by
              rw [mul_div_cancel₀ _ (hnblk_pos i).ne']; ring
        _ = m i * (m i / ℓ i) * quotientGap M ℓ i := by rw [mul_div_cancel₀ _ (hℓ_pos i).ne']
    rw [hblk_sum B.X 0 hblkX rfl, hblk_sum B.Y 1 hblkY rfl, hblk_sum B.Z 2 hblkZ rfl]
    unfold quotientU2
    rw [Fin.sum_univ_three]
  have hER2_eq_ne : nonEdgeEnergy D ξ hV 2 =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if NonEdge D i j then ξ i * ξ j * (hV i - hV j) ^ 2 else 0 := by
    unfold nonEdgeEnergy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring
    · rfl
  have hU2_sos := exponent_two_nonedge_sos B.isOriented hξ_pos hO hπ_pos hPπ
  dsimp only at hU2_sos
  rw [hdual_eq, hQuad_eq] at hU2_sos
  change powerScore D ξ hV 2 =
    1 - m ⬝ᵥ (M *ᵥ m) +
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if NonEdge D i j then ξ i * ξ j * (hV i - hV j) ^ 2 else 0 at hU2_sos
  rw [← hU2_pow2, ← hER2_eq_ne] at hU2_sos
  have hU2_alg := quotient_U2_eq_one_sub_C_add_ER2 M hℓ_pos hload hm_sum hm_stat
  have hER2_match : quotientER2 M ℓ m = nonEdgeEnergy D ξ hV 2 := by linarith
  have hER2_nn : 0 ≤ quotientER2 M ℓ m := by
    unfold quotientER2
    have c01 : 0 ≤ 1 - (M 0 1 + M 1 0) / 3 := by
      simp only [M, bridgeQuotientMat_01, bridgeQuotientMat_10]
      linarith [ha_half, hf_lt_c, hc_half]
    have c02 : 0 ≤ 1 - (M 0 2 + M 2 0) / 3 := by
      simp only [M, bridgeQuotientMat_02, bridgeQuotientMat_20]
      linarith [hc_half]
    have c12 : 0 ≤ 1 - (M 1 2 + M 2 1) / 3 := by
      simp only [M, bridgeQuotientMat_12, bridgeQuotientMat_21]
      linarith [hb_half]
    have h0 := (hℓ_pos 0).le
    have h1 := (hℓ_pos 1).le
    have h2 := (hℓ_pos 2).le
    positivity
  have hU2_pos : 0 < quotientU2 M ℓ m := by linarith
  -- Full `[1, 2]` power-window positivity via `power_ge_one_lower_bound`
  have hpow_pos : ∀ β : ℝ, 1 ≤ β → β ≤ 2 → 0 < powerScore D ξ hV β := by
    intro β hβ1 hβ2
    obtain ⟨hEβ_nn, hUβ_ge⟩ :=
      power_ge_one_lower_bound B.isOriented hξ_pos hO hξ_load hπ_pos hPπ hβ1 hβ2
    rw [hdual_eq, hQuad_eq] at hUβ_ge
    linarith
  exact ⟨m, π, hm_pos, hm_sum, hm_stat, hξ_pos, hξ_load, hξ_uniq, hπ_pos, hπ_sum, hPπ, hπ_uniq,
    hdual_eq, hL_st, hL_stat, ⟨hQuad_eq, hC_lt1⟩,
    ⟨hU1_stat, hU1_pow1, hU1_ge, hU1_pos, hS_pos, hU1_corr, hcorr_nn⟩,
    ⟨hU2_pow2, hER2_match, hER2_nn, hU2_alg, hU2_pos⟩, hpow_pos⟩

end Block2StrictQuadraticAndScores

/-! ## Section 3: Non-Realizability Exclusion & Corrected Carbon #1 Quotient Verification (§5.3) -/

section Block3RealizabilityExclusionAndVerification

variable {V : Type*}

/-- **Average Internal Degree Ceiling in Confined Halves (Astra #126 §5.3):**
Even without assuming internal regularity, the two confined equal halves of `X` and `Y` in any
`DenseBridgeData D` force the average diagonal quotient entries to satisfy
`avgBlockAlpha D B.X < 3 / 4` and `avgBlockAlpha D B.Y < 3 / 4` (strictly below `1`). -/
theorem dense_bridge_avgBlockAlpha_lt_three_fourths [Fintype V] [DecidableEq V] {D : Digraph V}
    (B : DenseBridgeData D) :
    avgBlockAlpha D B.X < 3 / 4 ∧ avgBlockAlpha D B.Y < 3 / 4 := by
  let H := canonicalHalves B
  have hblock : ∀ (S S₀ S₁ : Finset V),
      Disjoint S₀ S₁ → S₀ ∪ S₁ = S → S₀.Nonempty → 2 * S₀.card = S.card → 2 * S₁.card = S.card →
      (∀ u ∈ S₀, ∀ v ∈ S₁, ¬ D.adj u v) → (∀ u ∈ S₁, ∀ v ∈ S₀, ¬ D.adj u v) →
      avgBlockAlpha D S < 3 / 4 := by
    intro S S₀ S₁ hdisj hunion hne h20 h21 hno01 hno10
    have hS₀_sub : S₀ ⊆ S := by rw [← hunion]; exact Finset.subset_union_left
    have hS₁_sub : S₁ ⊆ S := by rw [← hunion]; exact Finset.subset_union_right
    have hout0 : ∀ u ∈ S₀, outNbhd D u ∩ S = outNbhd D u ∩ S₀ := fun u hu => by
      ext v; simp only [Finset.mem_inter]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, hS₀_sub h2⟩⟩
      rw [← hunion] at h2
      rcases Finset.mem_union.1 h2 with h0 | h1'
      · exact h0
      · exact (hno01 u hu v h1' (mem_outNbhd.1 h1)).elim
    have hout1 : ∀ u ∈ S₁, outNbhd D u ∩ S = outNbhd D u ∩ S₁ := fun u hu => by
      ext v; simp only [Finset.mem_inter]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, hS₁_sub h2⟩⟩
      rw [← hunion] at h2
      rcases Finset.mem_union.1 h2 with h0 | h1'
      · exact (hno10 u hu v h0 (mem_outNbhd.1 h1)).elim
      · exact h1'
    have hsum_split : ∑ u ∈ S, ((outNbhd D u ∩ S).card : ℝ) =
        (∑ u ∈ S₀, ((outNbhd D u ∩ S₀).card : ℝ)) + (∑ u ∈ S₁, ((outNbhd D u ∩ S₁).card : ℝ)) := by
      calc ∑ u ∈ S, ((outNbhd D u ∩ S).card : ℝ)
          = ∑ u ∈ S₀ ∪ S₁, ((outNbhd D u ∩ S).card : ℝ) := by rw [hunion]
        _ = (∑ u ∈ S₀, ((outNbhd D u ∩ S).card : ℝ)) + ∑ u ∈ S₁, ((outNbhd D u ∩ S).card : ℝ) :=
              Finset.sum_union hdisj
        _ = (∑ u ∈ S₀, ((outNbhd D u ∩ S₀).card : ℝ)) + ∑ u ∈ S₁, ((outNbhd D u ∩ S₁).card : ℝ) := by
              congr 1
              · exact Finset.sum_congr rfl fun u hu => by rw [hout0 u hu]
              · exact Finset.sum_congr rfl fun u hu => by rw [hout1 u hu]
    have hb0 := oriented_internal_arc_sum_le_real B.isOriented S₀
    have hb1 := oriented_internal_arc_sum_le_real B.isOriented S₁
    set N : ℝ := (S₀.card : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr hne.card_pos
    have hS₁_eq : (S₁.card : ℝ) = N := by dsimp only [N]; exact_mod_cast (show S₁.card = S₀.card by omega)
    have hS_eq : (S.card : ℝ) = 2 * N := by dsimp only [N]; exact_mod_cast h20.symm
    have hsum_le : ∑ u ∈ S, ((outNbhd D u ∩ S).card : ℝ) ≤ N * (N - 1) := by
      rw [hS₁_eq] at hb1
      linarith
    have havg_le : avgInternalOutDeg D S ≤ (N - 1) / 2 := by
      unfold avgInternalOutDeg
      rw [hS_eq, div_le_iff₀ (by linarith)]
      linarith
    unfold avgBlockAlpha
    rw [hS_eq, div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hblock B.X H.X₀ H.X₁ H.X_disj H.X_union H.X₀_ne H.X₀_card H.X₁_card H.no_X0_X1 H.no_X1_X0,
    hblock B.Y H.Y₀ H.Y₁ H.Y_disj H.Y_union H.Y₀_ne H.Y₀_card H.Y₁_card H.no_Y0_Y1 H.no_Y1_Y0⟩

/-- **Non-Realizability Exclusion for Carbon #1's `C > 1` Matrix (Astra #126 §5.3):**
No finite `QFree(3)` 3-block biregular bridge with parameters `a = b = c = 1 / 2` and `f = 1 / 4`
can realize diagonal quotient entries `α_X = 1` or `α_Y = 1`:
1. Even under average internal degrees (arbitrary internal orientations!), `avgBlockAlpha D X < 3 / 4 < 1`
   and `avgBlockAlpha D Y < 3 / 4 < 1`, so neither equals `1`;
2. Under regular internal degrees `(d_X, d_Y)`, `(1 + 3 * d_X) / |X| < 3 / 5 < 1` and
   `(1 + 3 * d_Y) / |Y| < 3 / 5 < 1`, so neither equals `1`. -/
theorem no_biregular_realization_of_C_gt_one_matrix [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : GaloisResidual.QFree D 3) {X Y Z : Finset V}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty)
    (hdXY : Disjoint X Y) (hdYZ : Disjoint Y Z) (hdZX : Disjoint Z X)
    (hcov : X ∪ Y ∪ Z = Finset.univ)
    (hno_XZ : ∀ x ∈ X, ∀ z ∈ Z, ¬ D.adj x z) (hno_ZY : ∀ z ∈ Z, ∀ y ∈ Y, ¬ D.adj z y)
    (hout_XY : ∀ x ∈ X, ((outNbhd D x ∩ Y).card : ℝ) = (1 / 2 : ℝ) * (Y.card : ℝ))
    (hin_XY : ∀ y ∈ Y, ((inNbhd D y ∩ X).card : ℝ) = (1 / 2 : ℝ) * (X.card : ℝ))
    (hout_YZ : ∀ y ∈ Y, ((outNbhd D y ∩ Z).card : ℝ) = (1 / 2 : ℝ) * (Z.card : ℝ))
    (hin_YZ : ∀ z ∈ Z, ((inNbhd D z ∩ Y).card : ℝ) = (1 / 2 : ℝ) * (Y.card : ℝ))
    (hout_ZX : ∀ z ∈ Z, ((outNbhd D z ∩ X).card : ℝ) = (1 / 2 : ℝ) * (X.card : ℝ))
    (hin_ZX : ∀ x ∈ X, ((inNbhd D x ∩ Z).card : ℝ) = (1 / 2 : ℝ) * (Z.card : ℝ))
    (hout_YX : ∀ y ∈ Y, ((outNbhd D y ∩ X).card : ℝ) = (1 / 4 : ℝ) * (X.card : ℝ))
    (hin_YX : ∀ x ∈ X, ((inNbhd D x ∩ Y).card : ℝ) = (1 / 4 : ℝ) * (Y.card : ℝ)) :
    avgBlockAlpha D X < 3 / 4 ∧ avgBlockAlpha D Y < 3 / 4 ∧
    avgBlockAlpha D X ≠ 1 ∧ avgBlockAlpha D Y ≠ 1 ∧
    (∀ dX : ℕ, IsBlockInternalRegular D X dX →
      (1 + 3 * (dX : ℝ)) / (X.card : ℝ) < 3 / 5 ∧ (1 + 3 * (dX : ℝ)) / (X.card : ℝ) ≠ 1) ∧
    (∀ dY : ℕ, IsBlockInternalRegular D Y dY →
      (1 + 3 * (dY : ℝ)) / (Y.card : ℝ) < 3 / 5 ∧ (1 + 3 * (dY : ℝ)) / (Y.card : ℝ) ≠ 1) := by
  let B : DenseBridgeData D :=
    { qFree3 := hQ, X := X, Y := Y, Z := Z
      X_nonempty := hX_ne, Y_nonempty := hY_ne, Z_nonempty := hZ_ne
      disj_XY := hdXY, disj_YZ := hdYZ, disj_ZX := hdZX, cover := hcov
      no_XZ := hno_XZ, no_ZY := hno_ZY
      a := 1 / 2, b := 1 / 2, c := 1 / 2, f := 1 / 4
      out_XY := hout_XY, in_XY := hin_XY
      out_YZ := hout_YZ, in_YZ := hin_YZ
      out_ZX := hout_ZX, in_ZX := hin_ZX
      out_YX := hout_YX, in_YX := hin_YX
      ha := by norm_num, hb := by norm_num, hc := by norm_num, h2af := by norm_num }
  obtain ⟨hαX_avg, hαY_avg⟩ := dense_bridge_avgBlockAlpha_lt_three_fourths B
  let H := canonicalHalves B
  have hreg_bound : ∀ (S S₀ S₁ : Finset V) (d : ℕ),
      S₀ ∪ S₁ = S → S₀.Nonempty → 2 * S₀.card = S.card →
      IsBlockInternalRegular D S d →
      (∀ u ∈ S₀, ∀ v ∈ S₁, ¬ D.adj u v) → (∀ u ∈ S₁, ∀ v ∈ S₀, ¬ D.adj u v) →
      (1 + 3 * (d : ℝ)) / (S.card : ℝ) < 3 / 5 := by
    intro S S₀ S₁ d hunion hne h2card hreg hno01 hno10
    have hS₀_sub : S₀ ⊆ S := by rw [← hunion]; exact Finset.subset_union_left
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := by have := hne.card_pos; omega
      exact Nat.cast_pos.mpr this
    rw [div_lt_iff₀ hS_pos]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by
        have : 2 ≤ S.card := by have := hne.card_pos; omega
        exact_mod_cast this
      linarith
    · have : Nonempty {x : V // x ∈ S₀} := hne.to_subtype
      have hreg0 : ∀ v : {x : V // x ∈ S₀},
          (outNbhd (D.induce S₀) v).card = d ∧ (inNbhd (D.induce S₀) v).card = d := by
        intro v
        rw [induce_outNbhd_card, induce_inNbhd_card]
        have hout_eq : outNbhd D v.1 ∩ S₀ = outNbhd D v.1 ∩ S := by
          ext u; simp only [Finset.mem_inter]
          refine ⟨fun ⟨h1, h2⟩ => ⟨h1, hS₀_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
          rw [← hunion] at h2
          rcases Finset.mem_union.1 h2 with h0 | h1'
          · exact h0
          · exact (hno01 v.1 v.2 u h1' (mem_outNbhd.1 h1)).elim
        have hin_eq : inNbhd D v.1 ∩ S₀ = inNbhd D v.1 ∩ S := by
          ext u; simp only [Finset.mem_inter]
          refine ⟨fun ⟨h1, h2⟩ => ⟨h1, hS₀_sub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
          rw [← hunion] at h2
          rcases Finset.mem_union.1 h2 with h0 | h1'
          · exact h0
          · exact (hno10 u h1' v.1 v.2 (mem_inNbhd.1 h1)).elim
        rw [hout_eq, hin_eq]
        exact hreg v.1 (hS₀_sub v.2)
      have h5 := regular_qFree3_five_mul_deg_le (qFree_induce' D S₀ hQ) hd hreg0
      rw [Fintype.card_coe] at h5
      have hnat : 5 * (1 + 3 * d) < 3 * S.card := by omega
      have hR : (5 : ℝ) * (1 + 3 * (d : ℝ)) < 3 * (S.card : ℝ) := by exact_mod_cast hnat
      linarith
  refine ⟨hαX_avg, hαY_avg, by linarith, by linarith, ?_, ?_⟩
  · intro dX hregX
    have hlt := hreg_bound X H.X₀ H.X₁ dX H.X_union H.X₀_ne H.X₀_card hregX H.no_X0_X1 H.no_X1_X0
    exact ⟨hlt, by linarith⟩
  · intro dY hregY
    have hlt := hreg_bound Y H.Y₀ H.Y₁ dY H.Y_union H.Y₀_ne H.Y₀_card hregY H.no_Y0_Y1 H.no_Y1_Y0
    exact ⟨hlt, by linarith⟩

/-- **Exact Rational Verification of Carbon #1's Relaxed Bridge Matrix `M_*` (Astra #126 §5.3):**
Certifies the misprinted vector `(71, 24, 19) / 107`, the corrected load `ℓ = (68, 26, 20) / 107`,
stationary probability `m = (459, 221, 65) / 745`, total load `σ = 114 / 107`, quadratic value
`C = 555116 / 555025 > 1`, both strictly positive scores `U_1 = 6853 / 159430 > 0` and
`U_2 = 134071 / 4440200 > 0`, non-edge energy `E_{R,2} = 134799 / 4440200`, the algebraic identity
`U_2 = 1 - C + E_{R,2}`, and `U_1 ≠ U_2`. -/
theorem corrected_carbon1_bridge_matrix_identities :
    let Mstar : Matrix (Fin 3) (Fin 3) ℝ :=
      bridgeQuotientMat 1 1 (1 / 4) (1 / 2) (1 / 2) (1 / 2) (1 / 4)
    let ℓ_printed : Fin 3 → ℝ := ![71 / 107, 24 / 107, 19 / 107]
    let ℓ : Fin 3 → ℝ := ![68 / 107, 26 / 107, 20 / 107]
    let m : Fin 3 → ℝ := ![459 / 745, 221 / 745, 65 / 745]
    (Mstar *ᵥ ℓ_printed = ![1, 423 / 428, 445 / 428]) ∧
    (∀ i : Fin 3, 0 < ℓ i) ∧
    (Mstar *ᵥ ℓ = fun _ => 1) ∧
    (∑ i : Fin 3, ℓ i = 114 / 107) ∧
    (∀ i : Fin 3, 0 < m i) ∧
    (∑ i : Fin 3, m i = 1) ∧
    ((Mstar * Matrix.diagonal ℓ)ᵀ *ᵥ m = m) ∧
    (m ⬝ᵥ (Mstar *ᵥ m) = 555116 / 555025 ∧ (1 : ℝ) < m ⬝ᵥ (Mstar *ᵥ m)) ∧
    (quotientU1 Mstar ℓ m = 6853 / 159430 ∧ 0 < quotientU1 Mstar ℓ m) ∧
    (quotientU2 Mstar ℓ m = 134071 / 4440200 ∧ 0 < quotientU2 Mstar ℓ m) ∧
    (quotientER2 Mstar ℓ m = 134799 / 4440200) ∧
    (quotientU2 Mstar ℓ m = 1 - m ⬝ᵥ (Mstar *ᵥ m) + quotientER2 Mstar ℓ m) ∧
    (quotientU1 Mstar ℓ m ≠ quotientU2 Mstar ℓ m) := by
  dsimp only
  let Mstar : Matrix (Fin 3) (Fin 3) ℝ :=
    bridgeQuotientMat 1 1 (1 / 4) (1 / 2) (1 / 2) (1 / 2) (1 / 4)
  let ℓ_printed : Fin 3 → ℝ := ![71 / 107, 24 / 107, 19 / 107]
  let ℓ : Fin 3 → ℝ := ![68 / 107, 26 / 107, 20 / 107]
  let m : Fin 3 → ℝ := ![459 / 745, 221 / 745, 65 / 745]
  have hprinted : Mstar *ᵥ ℓ_printed = ![1, 423 / 428, 445 / 428] := by
    ext i; fin_cases i <;>
    · simp [Mstar, bridgeQuotientMat, ℓ_printed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hℓ_pos : ∀ i : Fin 3, 0 < ℓ i := by
    intro i; fin_cases i <;> simp [ℓ]
  have hload : Mstar *ᵥ ℓ = fun _ => 1 := by
    ext i; fin_cases i <;>
    · simp [Mstar, bridgeQuotientMat, ℓ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hσ : ∑ i : Fin 3, ℓ i = 114 / 107 := by
    simp [ℓ, Fin.sum_univ_three]; norm_num
  have hm_pos : ∀ i : Fin 3, 0 < m i := by
    intro i; fin_cases i <;> simp [m]
  have hm_sum : ∑ i : Fin 3, m i = 1 := by
    simp [m, Fin.sum_univ_three]; norm_num
  have hm_stat : (Mstar * Matrix.diagonal ℓ)ᵀ *ᵥ m = m := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
    ext i; fin_cases i <;>
    · simp [Mstar, bridgeQuotientMat, ℓ, m, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_three]
      norm_num
  have hC : m ⬝ᵥ (Mstar *ᵥ m) = 555116 / 555025 := by
    simp [Mstar, bridgeQuotientMat, m, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num
  have hU1 : quotientU1 Mstar ℓ m = 6853 / 159430 := by
    simp [quotientU1, quotientGap, Mstar, bridgeQuotientMat, ℓ, m, Fin.sum_univ_three]
    norm_num
  have hU2 : quotientU2 Mstar ℓ m = 134071 / 4440200 := by
    simp [quotientU2, quotientGap, Mstar, bridgeQuotientMat, ℓ, m, Fin.sum_univ_three]
    norm_num
  have hER2 : quotientER2 Mstar ℓ m = 134799 / 4440200 := by
    simp [quotientER2, Mstar, bridgeQuotientMat, ℓ, m]
    norm_num
  have hU2_id := quotient_U2_eq_one_sub_C_add_ER2 Mstar hℓ_pos hload hm_sum hm_stat
  refine ⟨hprinted, hℓ_pos, hload, hσ, hm_pos, hm_sum, hm_stat,
    ⟨hC, by rw [hC]; norm_num⟩,
    ⟨hU1, by rw [hU1]; norm_num⟩,
    ⟨hU2, by rw [hU2]; norm_num⟩,
    hER2, hU2_id, by rw [hU1, hU2]; norm_num⟩

end Block3RealizabilityExclusionAndVerification

end DATG.Targets.CH.DenseBridgeRigidity
