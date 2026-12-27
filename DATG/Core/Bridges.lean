/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage

/-!
# DATG.Core.Bridges — Canonical Equivalence & Cross-Engine Unification Across `DATG.Core`

This module constructs lossless canonical bijections between the three digraph representations
in `DATG.Core`:

- `DATG.Core.DPCG.SimpleDigraph V`
- `DATG.Core.HoleRotation.Digraph V`
- `DATG.Core.Coverage.Digraph V`

proves exact preservation of sink-freeness, independent sets, closed in-neighborhoods,
`t`-step quasi-kernels, reachability, strong connectivity, homogeneous modules, module-primality,
acyclicity, and fractional dichromatic covers, and establishes cross-engine theorems combining
the minimax (`DPCG`), hole-rotation (`HoleRotation`), and asymmetric coverage (`Coverage`)
engines on a single unified digraph:

1. **Minimax Identification of Coverage Invariants (`DPCG` ↔ `Coverage`)**:
   - `hasCovGe_iff_le_dpcg_gammaCov` and `cov_gammaCov_eq_dpcg_gammaCov`:
     `(dpcgToCov D).HasCovGe θ ↔ θ ≤ DPCG.gammaCov D 2` and `(dpcgToCov D).gammaCov = DPCG.gammaCov D 2`
     via `DPCG.vonNeumann_minimax`.
   - `hasHalfCovGe_iff_le_dpcg_gammaCovHalf` and `cov_gammaHalfCov_eq_dpcg_gammaCovHalf`:
     `(dpcgToCov D).HasHalfCovGe θ ↔ θ ≤ DPCG.gammaCovHalf D` and
     `(dpcgToCov D).gammaHalfCov = DPCG.gammaCovHalf D`.
2. **Primal Coverage Minimax → Cardinality (`DPCG` → `Coverage`)**:
   - `sinkFree_q2_le_half_of_dpcg_gammaCov`: `1 / 2 ≤ DPCG.gammaCov D 2 → 2 * (dpcgToCov D).q2 ≤ |V|`.
3. **Unified `NL ⇒ ES-QK` Triple-Engine Bridge (`DPCG` × `HoleRotation` × `Coverage`)**:
   - `vecChiF_le_two_implies_es_qk_unified`: `DPCG.vecChiF D ≤ 2` on a sink-free digraph implies
     simultaneously `(dpcgToCov D).HasCovGe (1 / 2)`, `1 / 2 ≤ DPCG.gammaCov D 2`,
     `DPCG.vQK D 2 ≤ 1 / 2`, and `2 * (dpcgToCov D).q2 ≤ |V|`.
4. **Cross-Engine Transfers from `Coverage` and `HoleRotation` into `DPCG` & `Coverage`**:
   - `four_colorable_dpcg_gammaCov_ge_half` (`Coverage` → `DPCG`),
   - `deltaIn_le_four_q2_le_half` (`HoleRotation` → `Coverage`),
   - `deltaIn_le_three_dpcg_vQK_le_half` (`HoleRotation` → `DPCG`),
   - `one_apex_deg_le_four_unified_es_qk` (`HoleRotation` → `DPCG` × `Coverage`).
-/

namespace DATG.Core.Bridges

open scoped BigOperators Classical

/-! ## Section 1: Canonical Bijections Between the Three Digraph Representations -/

section Bijections

variable {V : Type*}

/-- Convert a `DPCG.SimpleDigraph` to a `HoleRotation.Digraph`. -/
def dpcgToHR (D : DPCG.SimpleDigraph V) : HoleRotation.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `HoleRotation.Digraph` to a `DPCG.SimpleDigraph`. -/
def hrToDPCG (D : HoleRotation.Digraph V) : DPCG.SimpleDigraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `DPCG.SimpleDigraph` to a `Coverage.Digraph`. -/
def dpcgToCov (D : DPCG.SimpleDigraph V) : Coverage.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `Coverage.Digraph` to a `DPCG.SimpleDigraph`. -/
def covToDPCG (D : Coverage.Digraph V) : DPCG.SimpleDigraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `HoleRotation.Digraph` to a `Coverage.Digraph`. -/
def hrToCov (D : HoleRotation.Digraph V) : Coverage.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `Coverage.Digraph` to a `HoleRotation.Digraph`. -/
def covToHR (D : Coverage.Digraph V) : HoleRotation.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Canonical bijection `DPCG.SimpleDigraph V ≃ HoleRotation.Digraph V`. -/
def dpcgEquivHR : DPCG.SimpleDigraph V ≃ HoleRotation.Digraph V where
  toFun := dpcgToHR
  invFun := hrToDPCG
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection `DPCG.SimpleDigraph V ≃ Coverage.Digraph V`. -/
def dpcgEquivCov : DPCG.SimpleDigraph V ≃ Coverage.Digraph V where
  toFun := dpcgToCov
  invFun := covToDPCG
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection `HoleRotation.Digraph V ≃ Coverage.Digraph V`. -/
def hrEquivCov : HoleRotation.Digraph V ≃ Coverage.Digraph V where
  toFun := hrToCov
  invFun := covToHR
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hrToCov_dpcgToHR (D : DPCG.SimpleDigraph V) :
    hrToCov (dpcgToHR D) = dpcgToCov D := rfl

@[simp] theorem covToHR_dpcgToCov (D : DPCG.SimpleDigraph V) :
    covToHR (dpcgToCov D) = dpcgToHR D := rfl

@[simp] theorem covToDPCG_hrToCov (D : HoleRotation.Digraph V) :
    covToDPCG (hrToCov D) = hrToDPCG D := rfl

@[simp] theorem dpcgToHR_adj (D : DPCG.SimpleDigraph V) (u v : V) :
    (dpcgToHR D).adj u v = D.adj u v := rfl

@[simp] theorem dpcgToCov_adj (D : DPCG.SimpleDigraph V) (u v : V) :
    (dpcgToCov D).adj u v = D.adj u v := rfl

@[simp] theorem hrToCov_adj (D : HoleRotation.Digraph V) (u v : V) :
    (hrToCov D).adj u v = D.adj u v := rfl

end Bijections

/-! ## Section 2: Exact Preservation of Digraph Predicates and Invariants -/

section Preservation

variable {V : Type*}

/-! ### Sink-Freeness and Independent Sets -/

theorem dpcgToHR_isSinkFree_iff (D : DPCG.SimpleDigraph V) :
    (dpcgToHR D).IsSinkFree ↔ D.IsSinkFree := Iff.rfl

theorem dpcgToCov_sinkFree_iff [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V) :
    (dpcgToCov D).SinkFree ↔ D.IsSinkFree := Iff.rfl

theorem hrToCov_sinkFree_iff [Fintype V] [DecidableEq V] (D : HoleRotation.Digraph V) :
    (hrToCov D).SinkFree ↔ D.IsSinkFree := Iff.rfl

theorem dpcgToHR_isIndep_iff (D : DPCG.SimpleDigraph V) (S : Finset V) :
    (dpcgToHR D).IsIndep S ↔ D.IsIndep S := Iff.rfl

theorem dpcgToCov_isIndep_iff [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V) (S : Finset V) :
    (dpcgToCov D).IsIndep S ↔ D.IsIndep S := Iff.rfl

theorem hrToCov_isIndep_iff [Fintype V] [DecidableEq V] (D : HoleRotation.Digraph V) (S : Finset V) :
    (hrToCov D).IsIndep S ↔ D.IsIndep S := Iff.rfl

/-! ### Neighborhoods and Quasi-Kernels -/

theorem dpcgToCov_inN_eq [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] (S : Finset V) :
    (dpcgToCov D).inN S = D.inNSet S := by
  ext u
  simp [Coverage.Digraph.mem_inN, DPCG.SimpleDigraph.mem_inNSet, dpcgToCov]

theorem dpcgToCov_closedIn_eq [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] (S : Finset V) :
    (dpcgToCov D).closedIn S = D.closedIn S := by
  ext u
  simp [Coverage.Digraph.mem_closedIn, DPCG.SimpleDigraph.mem_closedIn, dpcgToCov]

theorem dpcgToHR_closedIn_eq [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] (S : Finset V) :
    (dpcgToHR D).closedIn S = D.closedIn S := by
  ext u
  simp [HoleRotation.Digraph.mem_closedIn, DPCG.SimpleDigraph.mem_closedIn, dpcgToHR]

theorem hrToCov_closedIn_eq [Fintype V] [DecidableEq V] (D : HoleRotation.Digraph V)
    (S : Finset V) :
    (hrToCov D).closedIn S = D.closedIn S := by
  ext u
  simp [Coverage.Digraph.mem_closedIn, HoleRotation.Digraph.mem_closedIn, hrToCov]

theorem dpcgToHR_iterClosedIn_eq [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] (t : ℕ) (S : Finset V) :
    (dpcgToHR D).iterClosedIn t S = D.closedInIter t S := by
  induction t with
  | zero =>
    simp [HoleRotation.Digraph.iterClosedIn_zero, DPCG.SimpleDigraph.closedInIter]
  | succ t ih =>
    rw [HoleRotation.Digraph.iterClosedIn_succ, DPCG.SimpleDigraph.closedInIter, ih]
    exact dpcgToHR_closedIn_eq D (D.closedInIter t S)

theorem dpcgToHR_isQuasiKernel_iff [Fintype V] (D : DPCG.SimpleDigraph V) (t : ℕ) (Q : Finset V) :
    (dpcgToHR D).IsQuasiKernel t Q ↔ D.IsQuasiKernel t Q := by
  classical
  rw [DPCG.SimpleDigraph.isQuasiKernel_iff_closedInIter]
  simp only [HoleRotation.Digraph.IsQuasiKernel, HoleRotation.Digraph.IsQuasiKernelOn,
    dpcgToHR_isIndep_iff, Finset.subset_univ, true_and]
  have hiter : (dpcgToHR D).iterClosedInOn Finset.univ t Q = D.closedInIter t Q :=
    dpcgToHR_iterClosedIn_eq D t Q
  rw [hiter]
  constructor
  · rintro ⟨hind, hcov⟩
    exact ⟨hind, Finset.eq_univ_iff_forall.mpr fun v => hcov (Finset.mem_univ v)⟩
  · rintro ⟨hind, hcov⟩
    exact ⟨hind, by rw [hcov]⟩

theorem dpcgToCov_isQuasiKernel_iff [Fintype V] [DecidableEq V] (D : DPCG.SimpleDigraph V)
    (Q : Finset V) :
    (dpcgToCov D).IsQuasiKernel Q ↔ D.IsQuasiKernel 2 Q := by
  classical
  rw [DPCG.SimpleDigraph.isQuasiKernel_iff_closedInIter]
  simp only [Coverage.Digraph.IsQuasiKernel, dpcgToCov_isIndep_iff]
  have h2 : D.closedInIter 2 Q = (dpcgToCov D).closedIn ((dpcgToCov D).closedIn Q) := by
    simp only [DPCG.SimpleDigraph.closedInIter, dpcgToCov_closedIn_eq]
  rw [h2]

theorem hrToCov_isQuasiKernel_iff [Fintype V] [DecidableEq V] (D : HoleRotation.Digraph V)
    (Q : Finset V) :
    (hrToCov D).IsQuasiKernel Q ↔ D.IsQuasiKernel 2 Q := by
  have h1 := dpcgToCov_isQuasiKernel_iff (hrToDPCG D) Q
  have h2 := dpcgToHR_isQuasiKernel_iff (hrToDPCG D) 2 Q
  exact h1.trans h2.symm

/-- Chvátal–Lovász existence transferred to `DPCG.QKSet D 2`. -/
theorem nonempty_qkSet_two [Fintype V] (D : DPCG.SimpleDigraph V) :
    Nonempty (DPCG.QKSet D 2) := by
  classical
  obtain ⟨Q, hQ⟩ := (dpcgToCov D).chvatal_lovasz_exists_qk
  exact ⟨⟨Q, (dpcgToCov_isQuasiKernel_iff D Q).mp hQ⟩⟩

/-! ### Reachability, Strong Connectivity, Modules, and Primality -/

theorem dpcgToCov_reaches_iff (D : DPCG.SimpleDigraph V) (u v : V) :
    (dpcgToCov D).Reaches u v ↔ D.Reachable u v := by
  constructor
  · intro h
    induction h with
    | refl => exact D.reachable_refl u
    | tail _ hbc ih => exact D.reachable_trans ih ⟨1, _, hbc, rfl⟩
  · rintro ⟨k, hk⟩
    induction k generalizing u with
    | zero =>
      cases hk
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      obtain ⟨w, huw, hwk⟩ := hk
      exact Relation.ReflTransGen.head huw (ih w hwk)

theorem dpcgToCov_isStronglyConnected_iff (D : DPCG.SimpleDigraph V) :
    (dpcgToCov D).IsStronglyConnected ↔ D.IsStronglyConnected := by
  constructor
  · intro h u v
    exact (dpcgToCov_reaches_iff D u v).mp (h u v)
  · intro h u v
    exact (dpcgToCov_reaches_iff D u v).mpr (h u v)

theorem dpcgToCov_isModule_iff (D : DPCG.SimpleDigraph V) (M : Finset V) :
    (dpcgToCov D).IsModule M ↔ D.IsModule M := by
  constructor
  · intro h w hw u hu v hv
    exact ⟨(h u hu v hv w hw).2, (h u hu v hv w hw).1⟩
  · intro h u hu v hv w hw
    exact ⟨(h w hw u hu v hv).2, (h w hw u hu v hv).1⟩

theorem dpcgToCov_isProperModule_iff [Fintype V] (D : DPCG.SimpleDigraph V) (M : Finset V) :
    (dpcgToCov D).IsProperNontrivialModule M ↔ D.IsProperModule M := by
  simp only [Coverage.Digraph.IsProperNontrivialModule, DPCG.SimpleDigraph.IsProperModule,
    dpcgToCov_isModule_iff]

theorem dpcgToCov_isPrime_iff [Fintype V] (D : DPCG.SimpleDigraph V) :
    (dpcgToCov D).IsPrime ↔ D.IsModulePrime := by
  simp only [Coverage.Digraph.IsPrime, DPCG.SimpleDigraph.IsModulePrime,
    dpcgToCov_isProperModule_iff, not_exists]

/-! ### Acyclicity and Fractional Dichromatic Covers (`DPCG` ↔ `HoleRotation`) -/

private lemma transGen_stepIn_iff_reachIn (D : DPCG.SimpleDigraph V) (S : Finset V)
    (u v : V) :
    Relation.TransGen ((dpcgToHR D).stepIn S) u v ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ (hu : u ∈ S) (hv : v ∈ S),
        (D.induce S).ReachIn k ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · intro h
    induction h with
    | single hab =>
      exact ⟨1, le_rfl, hab.1, hab.2.1, ⟨⟨_, hab.2.1⟩, hab.2.2, rfl⟩⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk, hu, hb, hwalk⟩ := ih
      refine ⟨k + 1, by omega, hu, hbc.2.1, ?_⟩
      exact (D.induce S).reachIn_trans hwalk ⟨⟨_, hbc.2.1⟩, hbc.2.2, rfl⟩
  · rintro ⟨k, hk, hu, hv, hwalk⟩
    cases k with
    | zero => omega
    | succ k' =>
      clear hk
      induction k' generalizing u with
      | zero =>
        obtain ⟨w, huw, hwv⟩ := hwalk
        cases hwv
        exact Relation.TransGen.single ⟨hu, hv, huw⟩
      | succ k'' ih =>
        obtain ⟨w, huw, hwalk'⟩ := hwalk
        exact Relation.TransGen.head ⟨hu, w.2, huw⟩ (ih w.1 w.2 hwalk')

theorem dpcgToHR_isAcyclic_iff (D : DPCG.SimpleDigraph V) (S : Finset V) :
    (dpcgToHR D).IsAcyclic S ↔ (D.induce S).IsAcyclic := by
  constructor
  · intro hA k hk ⟨v, hv⟩
    exact hA v.1 ((transGen_stepIn_iff_reachIn D S v.1 v.1).mpr ⟨k, hk, v.2, v.2, hv⟩)
  · intro hA v hv
    obtain ⟨k, hk, hvS, _, hwalk⟩ := (transGen_stepIn_iff_reachIn D S v v).mp hv
    exact hA k hk ⟨⟨v, hvS⟩, hwalk⟩

/-- Exact identification of `HoleRotation.HasFracAcyclicCover` with `DPCG.vecChiF ≤ θ`. -/
theorem dpcgToHR_hasFracAcyclicCover_iff_vecChiF_le [Fintype V] [DecidableEq V] [Nonempty V]
    (D : DPCG.SimpleDigraph V) [Fintype (DPCG.AcyclicSet D)] {θ : ℝ} (hθ : 0 < θ) :
    (dpcgToHR D).HasFracAcyclicCover θ ↔ DPCG.vecChiF D ≤ θ := by
  rw [DPCG.vecChiF_eq_inv_vPrimal]
  have hv_pos : 0 < DPCG.vPrimal (DPCG.nlMatrix D) :=
    DPCG.vPrimal_pos_of_row_pos (DPCG.nlMatrix_row_pos D)
  constructor
  · rintro ⟨_, x, hx_nonneg, hx_acyc, hx_sum, hx_cov⟩
    let S_sum : ℝ := ∑ U : DPCG.AcyclicSet D, x U.1
    have hS_le : S_sum ≤ θ := by
      have hsub : S_sum ≤ ∑ U : Finset V, x U := by
        dsimp only [S_sum]
        have hsum_val :
            ∑ U : DPCG.AcyclicSet D, x U.1 =
              ∑ U ∈ (Finset.univ : Finset (DPCG.AcyclicSet D)).image Subtype.val, x U := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Subtype.ext hab
        rw [hsum_val]
        exact Finset.sum_le_univ_sum_of_nonneg hx_nonneg
      exact hsub.trans hx_sum
    have hcov_sub : ∀ v : V, 1 ≤ ∑ U : DPCG.AcyclicSet D, DPCG.nlMatrix D v U * x U.1 := by
      intro v
      have h1 : (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := by
        convert hx_cov v using 2
        ext U; simp
      have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U := by
        symm
        refine Finset.sum_subset (fun U hU => Finset.mem_filter.mpr
          ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.1⟩) fun U hU hnot => ?_
        have hle0 : x U ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (hx_nonneg U)
      have h3 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U ≤
          ∑ U : DPCG.AcyclicSet D, DPCG.nlMatrix D v U * x U.1 := by
        have hrewrite :
            ∑ U : DPCG.AcyclicSet D, DPCG.nlMatrix D v U * x U.1 =
              ∑ U ∈ (Finset.univ.filter (fun U : DPCG.AcyclicSet D => v ∈ U.1)).image Subtype.val,
                x U := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => ?_
          unfold DPCG.nlMatrix
          split_ifs <;> ring
        rw [hrewrite]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) (fun U _ _ => hx_nonneg U)
        rcases (Finset.mem_filter.mp hU).2 with ⟨hvU, hxpos⟩
        have hAcyc : (D.induce U).IsAcyclic :=
          (dpcgToHR_isAcyclic_iff D U).mp (hx_acyc U hxpos)
        exact Finset.mem_image.mpr
          ⟨⟨U, ⟨v, hvU⟩, hAcyc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩
      linarith
    have hS_pos : 0 < S_sum := by
      let v0 : V := Classical.arbitrary V
      have h1 := hcov_sub v0
      have h2 : ∑ U : DPCG.AcyclicSet D, DPCG.nlMatrix D v0 U * x U.1 ≤ S_sum := by
        refine Finset.sum_le_sum fun U _ => ?_
        unfold DPCG.nlMatrix
        split_ifs
        · simp
        · simp [hx_nonneg U.1]
      linarith
    let p : DPCG.Simplex (DPCG.AcyclicSet D) :=
      { toFun := fun U => x U.1 / S_sum
        nonneg := fun U => div_nonneg (hx_nonneg U.1) (le_of_lt hS_pos)
        sum_eq_one := by
          rw [← Finset.sum_div]
          exact div_self (ne_of_gt hS_pos) }
    have hrow : 1 / S_sum ≤ DPCG.rowMin (DPCG.nlMatrix D) p := by
      rw [DPCG.le_rowMin_iff]
      intro v
      have hmv : DPCG.matVec (DPCG.nlMatrix D) p v =
          (∑ U : DPCG.AcyclicSet D, DPCG.nlMatrix D v U * x U.1) / S_sum := by
        simp only [DPCG.matVec, Finset.sum_div]
        refine Finset.sum_congr rfl fun U _ => by
          change DPCG.nlMatrix D v U * (x U.1 / S_sum) = DPCG.nlMatrix D v U * x U.1 / S_sum
          ring
      rw [hmv]
      exact div_le_div_of_nonneg_right (hcov_sub v) (le_of_lt hS_pos)
    have hvp : 1 / θ ≤ DPCG.vPrimal (DPCG.nlMatrix D) :=
      (one_div_le_one_div_of_le hS_pos hS_le).trans (hrow.trans (DPCG.rowMin_le_vPrimal _ p))
    have hinv : (DPCG.vPrimal (DPCG.nlMatrix D))⁻¹ ≤ (1 / θ)⁻¹ :=
      inv_anti₀ (one_div_pos.mpr hθ) hvp
    simpa [one_div] using hinv
  · intro hchi
    obtain ⟨p, hp⟩ := DPCG.exists_rowMin_eq_vPrimal (DPCG.nlMatrix D)
    have hv_ge : 1 / θ ≤ DPCG.vPrimal (DPCG.nlMatrix D) := by
      have hinv := inv_anti₀ (inv_pos.mpr hv_pos) hchi
      simpa [one_div] using hinv
    let x : Finset V → ℝ := fun U =>
      if h : U.Nonempty ∧ (D.induce U).IsAcyclic then θ * p ⟨U, h⟩ else 0
    refine ⟨hθ, x, ?_, ?_, ?_, ?_⟩
    · intro U
      dsimp only [x]
      split_ifs
      · exact mul_nonneg (le_of_lt hθ) (p.nonneg _)
      · exact le_rfl
    · intro U hpos
      dsimp only [x] at hpos
      split_ifs at hpos with h
      · exact (dpcgToHR_isAcyclic_iff D U).mpr h.2
      · linarith
    · have hsum_eq : ∑ U : Finset V, x U = θ * ∑ U : DPCG.AcyclicSet D, p U := by
        rw [Finset.mul_sum]
        have h1 : ∑ U : DPCG.AcyclicSet D, θ * p U =
            ∑ U ∈ (Finset.univ : Finset (DPCG.AcyclicSet D)).image Subtype.val, x U := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun U _ => ?_
          dsimp only [x]
          split_ifs with h
          · rfl
          · exact False.elim (h U.2)
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hnot => ?_
        dsimp only [x]
        split_ifs with h
        · exfalso
          exact hnot (Finset.mem_image.mpr ⟨⟨U, h⟩, Finset.mem_univ _, rfl⟩)
        · rfl
      rw [hsum_eq, p.sum_eq_one, mul_one]
    · intro v
      have hmv_ge : 1 / θ ≤ DPCG.matVec (DPCG.nlMatrix D) p v := by
        calc 1 / θ ≤ DPCG.vPrimal (DPCG.nlMatrix D) := hv_ge
          _ = DPCG.rowMin (DPCG.nlMatrix D) p := hp.symm
          _ ≤ DPCG.matVec (DPCG.nlMatrix D) p v := DPCG.rowMin_le _ _ _
      have hmul : 1 ≤ θ * DPCG.matVec (DPCG.nlMatrix D) p v := by
        have := mul_le_mul_of_nonneg_left hmv_ge (le_of_lt hθ)
        rwa [mul_one_div_cancel (ne_of_gt hθ)] at this
      have hsum_v : θ * DPCG.matVec (DPCG.nlMatrix D) p v =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := by
        unfold DPCG.matVec DPCG.nlMatrix
        rw [Finset.mul_sum]
        have hsub : ∑ U : DPCG.AcyclicSet D, θ * ((if v ∈ U.1 then (1 : ℝ) else 0) * p U) =
            ∑ U ∈ (Finset.univ.filter (fun U : DPCG.AcyclicSet D => v ∈ U.1)).image Subtype.val,
              x U := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab), Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => ?_
          dsimp only [x]
          split_ifs with h1 h2
          · ring
          · exact False.elim (h2 U.2)
          · ring
        rw [hsub]
        refine Finset.sum_subset (fun U hU => ?_) (fun U hU hnot => ?_)
        · rcases Finset.mem_image.mp hU with ⟨U', hU', rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU').2⟩
        · have hvU : v ∈ U := (Finset.mem_filter.mp hU).2
          dsimp only [x]
          split_ifs with h
          · exfalso
            exact hnot (Finset.mem_image.mpr
              ⟨⟨U, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩)
          · rfl
      have h1 : (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := by
        linarith
      convert h1 using 2
      ext U; simp

/-- Any fractional acyclic cover of `D` immediately transfers to `D.asym` (since deleting digons
preserves acyclicity of every induced vertex subset). -/
theorem dpcgToHR_asym_hasFracAcyclicCover_of_vecChiF_le [Fintype V] [DecidableEq V] [Nonempty V]
    (D : DPCG.SimpleDigraph V) [Fintype (DPCG.AcyclicSet D)] {θ : ℝ}
    (hchi : DPCG.vecChiF D ≤ θ) :
    (dpcgToHR D).asym.HasFracAcyclicCover θ := by
  have hθ : 0 < θ := lt_of_lt_of_le zero_lt_one ((DPCG.one_le_vecChiF D).trans hchi)
  rcases (dpcgToHR_hasFracAcyclicCover_iff_vecChiF_le D hθ).mpr hchi with
    ⟨hθ', x, hx_nn, hx_acyc, hx_sum, hx_cov⟩
  refine ⟨hθ', x, hx_nn, fun U hpos => ?_, hx_sum, hx_cov⟩
  exact HoleRotation.Digraph.isAcyclic_of_sub
    (fun _ _ h => HoleRotation.Digraph.asym_adj_imp h) (hx_acyc U hpos)

end Preservation

/-! ## Section 3: Genuine Cross-Engine Theorems Combining `DPCG`, `HoleRotation`, and `Coverage` -/

section CrossEngine

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma matTVec_qkCovMatrix_eq [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    (y : DPCG.Simplex V) (Q : DPCG.QKSet D 2) :
    DPCG.matTVec (DPCG.qkCovMatrix D 2) y Q = ∑ v ∈ (dpcgToCov D).closedIn Q.1, y v := by
  unfold DPCG.matTVec DPCG.qkCovMatrix
  have h1 : D.closedInIter (2 - 1) Q.1 = (dpcgToCov D).closedIn Q.1 := by
    simp [DPCG.SimpleDigraph.closedInIter, dpcgToCov_closedIn_eq]
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

private lemma matTVec_qkHalfCovMatrix_eq [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] (y : DPCG.Simplex V) (Q : DPCG.QKSet D 2) :
    DPCG.matTVec (DPCG.qkHalfCovMatrix D) y Q = (dpcgToCov D).halfWeight y Q.1 := by
  unfold DPCG.matTVec DPCG.qkHalfCovMatrix Coverage.Digraph.halfWeight
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← dpcgToCov_inN_eq D Q.1]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  · rw [Finset.mul_sum]
    have hterm : ∀ v : V, (1 / 2 : ℝ) * (if v ∈ Q.1 then 1 else 0) * y v =
        if v ∈ Q.1 then (1 / 2 : ℝ) * y v else 0 := fun v => by
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Cross-Engine Theorem 1 (`DPCG.vonNeumann_minimax` ↔ `Coverage.HasCovGe`)**:
On any nonempty finite digraph `D`, the dual weighted-coverage predicate `(dpcgToCov D).HasCovGe θ`
is equivalent to the primal minimax bound `θ ≤ DPCG.gammaCov D 2`. -/
theorem hasCovGe_iff_le_dpcg_gammaCov [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] (θ : ℝ) :
    (dpcgToCov D).HasCovGe θ ↔ θ ≤ DPCG.gammaCov D 2 := by
  unfold DPCG.gammaCov
  rw [DPCG.vonNeumann_minimax (DPCG.qkCovMatrix D 2)]
  constructor
  · intro hcov
    obtain ⟨y, hy⟩ := DPCG.exists_colMax_eq_vDual (DPCG.qkCovMatrix D 2)
    rw [← hy]
    obtain ⟨Q, hQ, hbound⟩ := hcov y y.nonneg
    rw [y.sum_eq_one, mul_one] at hbound
    let Q' : DPCG.QKSet D 2 := ⟨Q, (dpcgToCov_isQuasiKernel_iff D Q).mp hQ⟩
    calc θ ≤ ∑ v ∈ (dpcgToCov D).closedIn Q'.1, y v := hbound
      _ = DPCG.matTVec (DPCG.qkCovMatrix D 2) y Q' := (matTVec_qkCovMatrix_eq D y Q').symm
      _ ≤ DPCG.colMax (DPCG.qkCovMatrix D 2) y := DPCG.le_colMax _ _ _
  · intro hle f hf
    have hsum_nn : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · obtain ⟨Q, hQ⟩ := (dpcgToCov D).chvatal_lovasz_exists_qk
      exact ⟨Q, hQ, by rw [← hzero, mul_zero]; exact Finset.sum_nonneg fun v _ => hf v⟩
    · set S : ℝ := ∑ v : V, f v
      let y : DPCG.Simplex V :=
        { toFun := fun v => f v / S
          nonneg := fun v => div_nonneg (hf v) (le_of_lt hpos)
          sum_eq_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hpos) }
      obtain ⟨Q', hQ'⟩ := DPCG.exists_colMax_eq (DPCG.qkCovMatrix D 2) y
      have hθ_le : θ ≤ DPCG.matTVec (DPCG.qkCovMatrix D 2) y Q' := by
        rw [hQ']
        exact hle.trans (DPCG.vDual_le_colMax (DPCG.qkCovMatrix D 2) y)
      rw [matTVec_qkCovMatrix_eq D y Q'] at hθ_le
      have hdiv : ∑ v ∈ (dpcgToCov D).closedIn Q'.1, y v =
          (∑ v ∈ (dpcgToCov D).closedIn Q'.1, f v) / S := by
        simp [y, Finset.sum_div]
      rw [hdiv, le_div_iff₀ hpos] at hθ_le
      exact ⟨Q'.1, (dpcgToCov_isQuasiKernel_iff D Q'.1).mpr Q'.2, hθ_le⟩

/-- **Exact Invariant Equality (`Coverage.gammaCov = DPCG.gammaCov`)**:
The supremum coverage invariant in `Coverage` equals the primal minimax invariant in `DPCG`. -/
theorem cov_gammaCov_eq_dpcg_gammaCov [Nonempty V] (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] :
    (dpcgToCov D).gammaCov = DPCG.gammaCov D 2 := by
  apply le_antisymm
  · exact (hasCovGe_iff_le_dpcg_gammaCov D _).mp
      (((dpcgToCov D).hasCovGe_iff_le_gammaCov _).mpr le_rfl)
  · exact ((dpcgToCov D).hasCovGe_iff_le_gammaCov _).mp
      ((hasCovGe_iff_le_dpcg_gammaCov D _).mpr le_rfl)

/-- **Cross-Engine Theorem 2 (`DPCG.vonNeumann_minimax` ↔ `Coverage.HasHalfCovGe`)**:
Identical minimax identification for the half-self-credit renormalization invariant. -/
theorem hasHalfCovGe_iff_le_dpcg_gammaCovHalf [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] (θ : ℝ) :
    (dpcgToCov D).HasHalfCovGe θ ↔ θ ≤ DPCG.gammaCovHalf D := by
  unfold DPCG.gammaCovHalf
  rw [DPCG.vonNeumann_minimax (DPCG.qkHalfCovMatrix D)]
  constructor
  · intro hcov
    obtain ⟨y, hy⟩ := DPCG.exists_colMax_eq_vDual (DPCG.qkHalfCovMatrix D)
    rw [← hy]
    obtain ⟨Q, hQ, hbound⟩ := hcov y y.nonneg
    rw [y.sum_eq_one, mul_one] at hbound
    let Q' : DPCG.QKSet D 2 := ⟨Q, (dpcgToCov_isQuasiKernel_iff D Q).mp hQ⟩
    calc θ ≤ (dpcgToCov D).halfWeight y Q'.1 := hbound
      _ = DPCG.matTVec (DPCG.qkHalfCovMatrix D) y Q' := (matTVec_qkHalfCovMatrix_eq D y Q').symm
      _ ≤ DPCG.colMax (DPCG.qkHalfCovMatrix D) y := DPCG.le_colMax _ _ _
  · intro hle f hf
    have hsum_nn : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · obtain ⟨Q, hQ⟩ := (dpcgToCov D).chvatal_lovasz_exists_qk
      refine ⟨Q, hQ, ?_⟩
      rw [← hzero, mul_zero, Coverage.Digraph.halfWeight]
      have h1 : 0 ≤ ∑ v ∈ (dpcgToCov D).inN Q, f v := Finset.sum_nonneg fun v _ => hf v
      have h2 : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
      linarith
    · set S : ℝ := ∑ v : V, f v
      let y : DPCG.Simplex V :=
        { toFun := fun v => f v / S
          nonneg := fun v => div_nonneg (hf v) (le_of_lt hpos)
          sum_eq_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hpos) }
      obtain ⟨Q', hQ'⟩ := DPCG.exists_colMax_eq (DPCG.qkHalfCovMatrix D) y
      have hθ_le : θ ≤ DPCG.matTVec (DPCG.qkHalfCovMatrix D) y Q' := by
        rw [hQ']
        exact hle.trans (DPCG.vDual_le_colMax (DPCG.qkHalfCovMatrix D) y)
      rw [matTVec_qkHalfCovMatrix_eq D y Q'] at hθ_le
      have hdiv : (dpcgToCov D).halfWeight y Q'.1 = (dpcgToCov D).halfWeight f Q'.1 / S := by
        simp only [Coverage.Digraph.halfWeight, y, ← Finset.sum_div]
        ring
      rw [hdiv, le_div_iff₀ hpos] at hθ_le
      exact ⟨Q'.1, (dpcgToCov_isQuasiKernel_iff D Q'.1).mpr Q'.2, hθ_le⟩

/-- **Exact Half-Credit Invariant Equality (`Coverage.gammaHalfCov = DPCG.gammaCovHalf`)**. -/
theorem cov_gammaHalfCov_eq_dpcg_gammaCovHalf [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] :
    (dpcgToCov D).gammaHalfCov = DPCG.gammaCovHalf D := by
  apply le_antisymm
  · exact (hasHalfCovGe_iff_le_dpcg_gammaCovHalf D _).mp
      (((dpcgToCov D).hasHalfCovGe_iff_le_gammaHalfCov _).mpr le_rfl)
  · exact ((dpcgToCov D).hasHalfCovGe_iff_le_gammaHalfCov _).mp
      ((hasHalfCovGe_iff_le_dpcg_gammaCovHalf D _).mpr le_rfl)

/-- **Cross-Engine Theorem 3 (`DPCG` → `Coverage`)**:
On any nonempty sink-free digraph, the primal minimax floor `1 / 2 ≤ DPCG.gammaCov D 2`
forces the Erdős–Székely small quasi-kernel bound `2 * q₂(D) ≤ |V|`. -/
theorem sinkFree_q2_le_half_of_dpcg_gammaCov [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hγ : (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2) :
    2 * (dpcgToCov D).q2 ≤ Fintype.card V :=
  (dpcgToCov D).sinkFree_q2_le_half_of_hasCovGe_half
    ((dpcgToCov_sinkFree_iff D).mpr hsf)
    ((hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mpr hγ)

/-- Helper transferring a `HoleRotation.Digraph.IsProbDist` over `qkFinset 2` into `DPCG.vQK D 2 ≤ c`. -/
private lemma dpcg_vQK_le_of_hr_probDist [Nonempty V] (D : DPCG.SimpleDigraph V)
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)] {c : ℝ}
    {μ : Finset V → ℝ}
    (hprob : HoleRotation.Digraph.IsProbDist ((dpcgToHR D).qkFinset 2) μ)
    (hload : ∀ v : V,
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ c) :
    DPCG.vQK D 2 ≤ c := by
  have hbij_sum : ∀ f : Finset V → ℝ,
      ∑ Q : DPCG.QKSet D 2, f Q.1 = ∑ Q ∈ (dpcgToHR D).qkFinset 2, f Q := by
    intro f
    have himg : (Finset.univ : Finset (DPCG.QKSet D 2)).image Subtype.val =
        (dpcgToHR D).qkFinset 2 := by
      ext Q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, HoleRotation.Digraph.mem_qkFinset,
        dpcgToHR_isQuasiKernel_iff]
      exact ⟨fun ⟨Q', hQ'⟩ => hQ' ▸ Q'.2, fun hQ => ⟨⟨Q, hQ⟩, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  let y : DPCG.Simplex (DPCG.QKSet D 2) :=
    { toFun := fun Q => μ Q.1
      nonneg := fun Q =>
        hprob.1 Q.1 ((HoleRotation.Digraph.mem_qkFinset).mpr
          ((dpcgToHR_isQuasiKernel_iff D 2 Q.1).mpr Q.2))
      sum_eq_one := by
        rw [hbij_sum μ]
        exact hprob.2.2 }
  refine (DPCG.vDual_le_colMax (DPCG.qkMemMatrix D 2) y).trans ?_
  rw [DPCG.colMax_le_iff]
  intro v
  have hcol : DPCG.matTVec (DPCG.qkMemMatrix D 2) y v =
      ∑ Q ∈ (dpcgToHR D).qkFinset 2, (if v ∈ Q then μ Q else 0) := by
    unfold DPCG.matTVec DPCG.qkMemMatrix
    rw [← hbij_sum (fun Q => if v ∈ Q then μ Q else 0)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if v ∈ Q.1 then (1 : ℝ) else 0) * μ Q.1 = if v ∈ Q.1 then μ Q.1 else 0
    split_ifs <;> ring
  rw [hcol]
  exact hload v

/-- **Cross-Engine Theorem 4 (Triple-Engine `NL ⇒ ES-QK` Unification: `DPCG` × `HoleRotation` × `Coverage`)**:
On any nonempty finite sink-free digraph `D : DPCG.SimpleDigraph V`, the fractional dichromatic
bound `DPCG.vecChiF D ≤ 2` simultaneously implies ALL FOUR cross-engine Erdős–Székely bounds:
1. `(dpcgToCov D).HasCovGe (1 / 2)` (`Coverage`),
2. `1 / 2 ≤ DPCG.gammaCov D 2` (`DPCG`),
3. `DPCG.vQK D 2 ≤ 1 / 2` (`DPCG`),
4. `2 * (dpcgToCov D).q2 ≤ Fintype.card V` (`Coverage`). -/
theorem vecChiF_le_two_implies_es_qk_unified [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.AcyclicSet D)]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hchi : DPCG.vecChiF D ≤ 2) :
    (dpcgToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 ∧
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) ∧
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  have hcov_asym : (dpcgToHR D).asym.HasFracAcyclicCover 2 :=
    dpcgToHR_asym_hasFracAcyclicCover_of_vecChiF_le D hchi
  obtain ⟨⟨Q, hQ_hr, hQ_card⟩, ⟨μ, hprob, hload⟩, hcov_hr⟩ :=
    (dpcgToHR D).nl_le_two_implies_es_qk ((dpcgToHR_isSinkFree_iff D).mpr hsf) hcov_asym le_rfl
  have hHasCov : (dpcgToCov D).HasCovGe (1 / 2 : ℝ) := by
    intro f hf
    obtain ⟨Q', hQ', hle⟩ := hcov_hr f hf
    refine ⟨Q', (hrToCov_isQuasiKernel_iff (dpcgToHR D) Q').mpr hQ', ?_⟩
    have hcl : (dpcgToCov D).closedIn Q' = (dpcgToHR D).closedIn Q' :=
      hrToCov_closedIn_eq (dpcgToHR D) Q'
    rw [hcl]
    linarith
  have hGamma : (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 :=
    (hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mp hHasCov
  have hVQK : DPCG.vQK D 2 ≤ (1 / 2 : ℝ) :=
    dpcg_vQK_le_of_hr_probDist D hprob (fun v => by
      convert hload v using 2 with Q _
      split_ifs <;> rfl)
  have hQ2 : 2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
    have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
      (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ_hr)
    omega
  exact ⟨hHasCov, hGamma, hVQK, hQ2⟩

/-- **Cross-Engine Theorem 5 (`Coverage` → `DPCG`)**:
Every properly 4-colorable nonempty finite digraph achieves primal minimax coverage
`1 / 2 ≤ DPCG.gammaCov D 2` (hence admits a probability distribution over `QK₂(D)` covering
every vertex with probability `≥ 1 / 2`). -/
theorem four_colorable_dpcg_gammaCov_ge_half [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (c : V → Fin 4) (hc : ∀ u v : V, D.adj u v → c u ≠ c v) :
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 :=
  (hasCovGe_iff_le_dpcg_gammaCov D (1 / 2)).mp
    ((dpcgToCov D).four_colorable_hasCovGe_half c hc)

/-- **Cross-Engine Theorem 6 (`HoleRotation` → `Coverage` & `DPCG`)**:
Transferring the `Astra #114` slot-burning headlines (`Δ⁻ ≤ 4 ⇒ 2 q₂ ≤ n` and `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1/2`)
directly into `Coverage.q2` and `DPCG.vQK`. -/
theorem deltaIn_le_four_q2_le_half (D : DPCG.SimpleDigraph V) [DecidableRel D.adj]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 4) :
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 4 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]
    exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ :=
    (dpcgToHR D).deltaIn_le_four_es_qk ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  have hq_le : (dpcgToCov D).q2 ≤ Q.card :=
    (dpcgToCov D).q2_le_of_isQuasiKernel ((hrToCov_isQuasiKernel_iff (dpcgToHR D) Q).mpr hQ)
  omega

theorem deltaIn_le_three_dpcg_vQK_le_half [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, (D.inN v).card ≤ 3) :
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) := by
  have hΔ_hr : ∀ v : V, (dpcgToHR D).inDeg v ≤ 3 := by
    intro v
    have heq : (dpcgToHR D).inNbrsOn Finset.univ v = D.inN v := by
      ext u
      simp [HoleRotation.Digraph.mem_inNbrsOn, DPCG.SimpleDigraph.mem_inN, dpcgToHR]
    dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
    rw [heq]
    exact hΔ v
  obtain ⟨μ, hprob, hload⟩ :=
    (dpcgToHR D).deltaIn_le_three_es_qk_weighted ((dpcgToHR_isSinkFree_iff D).mpr hsf) hΔ_hr
  exact dpcg_vQK_le_of_hr_probDist D hprob (fun v => by
    convert hload v using 2 with Q _
    split_ifs <;> rfl)

/-- **Cross-Engine Theorem 7 (`HoleRotation` `1`-Apex Degree-`≤ 4` → `DPCG` × `Coverage`)**:
Every nonempty sink-free oriented graph having at most one vertex of undirected degree `≥ 5`
satisfies `DPCG.vecChiF D ≤ 2` and therefore all four unified `ES-QK` bounds across `Coverage`
and `DPCG`. -/
theorem one_apex_deg_le_four_unified_es_qk [Nonempty V] (D : DPCG.SimpleDigraph V)
    [DecidableRel D.adj] [Fintype (DPCG.AcyclicSet D)]
    [Fintype (DPCG.QKSet D 2)] [Nonempty (DPCG.QKSet D 2)]
    (hOr : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    (hsf : D.IsSinkFree)
    (hapex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → (dpcgToHR D).totDeg v ≤ 4) :
    DPCG.vecChiF D ≤ 2 ∧
    (dpcgToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov D 2 ∧
    DPCG.vQK D 2 ≤ (1 / 2 : ℝ) ∧
    2 * (dpcgToCov D).q2 ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := (dpcgToHR D).one_apex_deg_le_four_dichromatic_le_two hOr hapex
  have hfrac : (dpcgToHR D).HasFracAcyclicCover 2 := by
    simpa using HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring (by omega) hc
  have hchi : DPCG.vecChiF D ≤ 2 :=
    (dpcgToHR_hasFracAcyclicCover_iff_vecChiF_le D (by norm_num)).mp hfrac
  exact ⟨hchi, vecChiF_le_two_implies_es_qk_unified D hsf hchi⟩

end CrossEngine

end DATG.Core.Bridges
