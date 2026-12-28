/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.CutFlow
import DATG.Core.DirectedTreewidth
import DATG.Core.PlanarDuality
import DATG.Core.MatroidIntersection
import DATG.Core.CombinatorialNullstellensatz
import DATG.Core.DirectedConnectivity
import DATG.Core.LayeredGirth
import DATG.Core.AdditiveStructure
import DATG.Core.GaloisResidual

/-!
# DATG.Core.Bridges — Grand Canonical Representation Bridges & Multi-Engine Corollaries

Pure representation-equivalence and multi-engine unification layer across `DATG.Core`:

1. **Canonical Digraph Bijections:** `dpcgEquivHR`, `dpcgEquivCov`, `hrEquivCov`.
2. **Exact Invariant Preservation:** `IsSinkFree`/`SinkFree`, `IsIndep`, `inN`/`closedIn`/`iterClosedIn`,
   `IsQuasiKernel`, `Reachable`, `IsStronglyConnected`, `IsModule`/`IsPrime`, `IsAcyclic`, and
   `HasFracAcyclicCover ↔ DPCG.vecChiF ≤ θ`.
3. **Pure Minimax–Coverage Equalities:** `hasCovGe_iff_le_dpcg_gammaCov`,
   `cov_gammaCov_eq_dpcg_gammaCov`, `hasHalfCovGe_iff_le_dpcg_gammaCovHalf`, and
   `cov_gammaHalfCov_eq_dpcg_gammaCovHalf`.
4. **Grand Canonical Unification Across All Core Graph/Digraph Representations:**
   - `Coverage.Digraph ↔ CutFlow.MultiDigraph` (`covToMulti` delegating to
     `DirectedConnectivity.toMultiDigraph`, `multiToCov`), fiberwise weighted capacity bridge
     `multiToCapWeighted` preserving cuts and divergence, and
     `Coverage.Digraph ↔ DirectedConnectivity.CapDigraph` (`covToCap`, `capToCov`).
   - Underlying `SimpleGraph` unification across `HoleRotation`, `Coverage`, `DPCG`, `CutFlow`,
     and `PlanarDuality.CombMap.toSimpleGraph`.
   - `PlanarDuality.OrientedCombMap` → `CutFlow.MultiDigraph`, `HoleRotation.Digraph`,
     `Coverage.Digraph`, and `DPCG.SimpleDigraph`.
   - `AdditiveStructure.IsVertexTransitive ↔ LayeredGirth.IsVertexTransitive`.
   - `DirectedConnectivity.dirGirth = LayeredGirth.dirGirth` and exact `GaloisResidual.QFree`
     characterizations.
5. **Flagship Four-Engine Corollaries — Strict Bounded-Outdegree Orientations, Variable-List-Size
   `(b(v) + 1)`-Choosability, & Alon–Tarsi (1992) Planar Bipartite 3-List-Colorability:**
   - `triangleFree_planar_exists_two_forest_cover`,
     `planar_bipartite_exists_strict_orientation_outDeg_le_two`,
     `exists_strict_orientation_outDeg_le_iff` (Hakimi–Rado–Hall via `MatroidIntersection`),
     `alon_tarsi_strict_orientation_variable_list_colorable`,
     `bipartite_variable_list_colorable_of_edge_density_le`, and
     `planar_bipartite_three_list_colorable`, fusing `PlanarDuality` × `CutFlow` ×
     `MatroidIntersection` × `CombinatorialNullstellensatz`.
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
  have hv_pos : 0 < DPCG.vPrimal (DPCG.acyclicCoverMatrix D) :=
    DPCG.vPrimal_pos_of_row_pos (DPCG.acyclicCoverMatrix_row_pos D)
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
    have hcov_sub : ∀ v : V, 1 ≤ ∑ U : DPCG.AcyclicSet D, DPCG.acyclicCoverMatrix D v U * x U.1 := by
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
          ∑ U : DPCG.AcyclicSet D, DPCG.acyclicCoverMatrix D v U * x U.1 := by
        have hrewrite :
            ∑ U : DPCG.AcyclicSet D, DPCG.acyclicCoverMatrix D v U * x U.1 =
              ∑ U ∈ (Finset.univ.filter (fun U : DPCG.AcyclicSet D => v ∈ U.1)).image Subtype.val,
                x U := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => ?_
          unfold DPCG.acyclicCoverMatrix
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
      have h2 : ∑ U : DPCG.AcyclicSet D, DPCG.acyclicCoverMatrix D v0 U * x U.1 ≤ S_sum := by
        refine Finset.sum_le_sum fun U _ => ?_
        unfold DPCG.acyclicCoverMatrix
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
    have hrow : 1 / S_sum ≤ DPCG.rowMin (DPCG.acyclicCoverMatrix D) p := by
      rw [DPCG.le_rowMin_iff]
      intro v
      have hmv : DPCG.matVec (DPCG.acyclicCoverMatrix D) p v =
          (∑ U : DPCG.AcyclicSet D, DPCG.acyclicCoverMatrix D v U * x U.1) / S_sum := by
        simp only [DPCG.matVec, Finset.sum_div]
        refine Finset.sum_congr rfl fun U _ => by
          change DPCG.acyclicCoverMatrix D v U * (x U.1 / S_sum) = DPCG.acyclicCoverMatrix D v U * x U.1 / S_sum
          ring
      rw [hmv]
      exact div_le_div_of_nonneg_right (hcov_sub v) (le_of_lt hS_pos)
    have hvp : 1 / θ ≤ DPCG.vPrimal (DPCG.acyclicCoverMatrix D) :=
      (one_div_le_one_div_of_le hS_pos hS_le).trans (hrow.trans (DPCG.rowMin_le_vPrimal _ p))
    have hinv : (DPCG.vPrimal (DPCG.acyclicCoverMatrix D))⁻¹ ≤ (1 / θ)⁻¹ :=
      inv_anti₀ (one_div_pos.mpr hθ) hvp
    simpa [one_div] using hinv
  · intro hchi
    obtain ⟨p, hp⟩ := DPCG.exists_rowMin_eq_vPrimal (DPCG.acyclicCoverMatrix D)
    have hv_ge : 1 / θ ≤ DPCG.vPrimal (DPCG.acyclicCoverMatrix D) := by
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
      have hmv_ge : 1 / θ ≤ DPCG.matVec (DPCG.acyclicCoverMatrix D) p v := by
        calc 1 / θ ≤ DPCG.vPrimal (DPCG.acyclicCoverMatrix D) := hv_ge
          _ = DPCG.rowMin (DPCG.acyclicCoverMatrix D) p := hp.symm
          _ ≤ DPCG.matVec (DPCG.acyclicCoverMatrix D) p v := DPCG.rowMin_le _ _ _
      have hmul : 1 ≤ θ * DPCG.matVec (DPCG.acyclicCoverMatrix D) p v := by
        have := mul_le_mul_of_nonneg_left hmv_ge (le_of_lt hθ)
        rwa [mul_one_div_cancel (ne_of_gt hθ)] at this
      have hsum_v : θ * DPCG.matVec (DPCG.acyclicCoverMatrix D) p v =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := by
        unfold DPCG.matVec DPCG.acyclicCoverMatrix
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


end CrossEngine

/-! ## Section 4: Multigraph, Capacity, Underlying-Graph, Planar-Map, VT & Girth Bridges -/

section MultiAndCapBridges

variable {V A : Type*}

/-- Arc subtype of a simple loopless `Coverage.Digraph`. -/
abbrev CovArc (D : Coverage.Digraph V) : Type _ :=
  {e : V × V // D.adj e.1 e.2}

/-- Canonical simple-multidigraph embedding `Coverage.Digraph → CutFlow.MultiDigraph`,
delegating directly to `DirectedConnectivity.toMultiDigraph`. -/
def covToMulti (D : Coverage.Digraph V) : CutFlow.MultiDigraph V (CovArc D) :=
  DirectedConnectivity.toMultiDigraph D

@[simp] theorem covToMulti_eq_directedConnectivity_toMultiDigraph (D : Coverage.Digraph V) :
    covToMulti D = DirectedConnectivity.toMultiDigraph D := rfl

/-- Underlying simple digraph projection `CutFlow.MultiDigraph → Coverage.Digraph`. -/
def multiToCov (H : CutFlow.MultiDigraph V A) : Coverage.Digraph V where
  adj u v := ∃ a : A, H.src a = u ∧ H.tgt a = v
  loopless v := by
    rintro ⟨a, hs, ht⟩
    exact H.loopless a (hs.trans ht.symm)

@[simp] theorem multiToCov_adj_iff (H : CutFlow.MultiDigraph V A) (u v : V) :
    (multiToCov H).adj u v ↔ ∃ a : A, H.src a = u ∧ H.tgt a = v := Iff.rfl

@[simp] theorem covToMulti_adj_iff (D : Coverage.Digraph V) (u v : V) :
    (∃ e : CovArc D, (covToMulti D).src e = u ∧ (covToMulti D).tgt e = v) ↔ D.adj u v := by
  constructor
  · rintro ⟨⟨⟨u', v'⟩, h⟩, rfl, rfl⟩; exact h
  · intro h; exact ⟨⟨(u, v), h⟩, rfl, rfl⟩

/-- Exact round-trip: `multiToCov (covToMulti D) = D`. -/
@[simp] theorem multiToCov_covToMulti (D : Coverage.Digraph V) :
    multiToCov (covToMulti D) = D := by
  ext u v
  exact covToMulti_adj_iff D u v

/-- `covToMulti D` has no parallel arcs. -/
theorem covToMulti_no_parallel (D : Coverage.Digraph V) {e₁ e₂ : CovArc D}
    (hs : (covToMulti D).src e₁ = (covToMulti D).src e₂)
    (ht : (covToMulti D).tgt e₁ = (covToMulti D).tgt e₂) : e₁ = e₂ :=
  Subtype.ext (Prod.ext hs ht)

/-- Reversal commutes with `multiToCov`. -/
@[simp] theorem multiToCov_rev (H : CutFlow.MultiDigraph V A) :
    multiToCov H.rev = (multiToCov H).op := by
  ext u v
  constructor <;> rintro ⟨a, h1, h2⟩ <;> exact ⟨a, h2, h1⟩

/-- Canonical unit-capacity embedding `Coverage.Digraph → DirectedConnectivity.CapDigraph`. -/
noncomputable def covToCap (D : Coverage.Digraph V) : DirectedConnectivity.CapDigraph V where
  cap u v := if D.adj u v then 1 else 0
  loopless v := by simp [D.loopless v]

/-- Positive-capacity support projection `DirectedConnectivity.CapDigraph → Coverage.Digraph`. -/
def capToCov (G : DirectedConnectivity.CapDigraph V) : Coverage.Digraph V where
  adj u v := 0 < G.cap u v
  loopless v h := by simp [G.loopless v] at h

@[simp] theorem covToCap_cap_eq_one_iff (D : Coverage.Digraph V) (u v : V) :
    (covToCap D).cap u v = 1 ↔ D.adj u v := by
  simp [covToCap]

theorem covToCap_cap_le_one (D : Coverage.Digraph V) (u v : V) :
    (covToCap D).cap u v ≤ 1 := by
  dsimp only [covToCap]
  split_ifs <;> omega

/-- Exact round-trip: `capToCov (covToCap D) = D`. -/
@[simp] theorem capToCov_covToCap (D : Coverage.Digraph V) :
    capToCov (covToCap D) = D := by
  ext u v
  simp only [capToCov, covToCap]
  split_ifs with h <;> simp [h]

/-- Reversal commutes with `covToCap`. -/
@[simp] theorem covToCap_rev (D : Coverage.Digraph V) :
    (covToCap D).rev = covToCap D.op := by
  ext u v
  rfl

/-- Fiberwise weighted capacity-sum bridge `CutFlow.MultiDigraph → DirectedConnectivity.CapDigraph`:
aggregates arc weights `w` over all parallel arcs sharing endpoints `(u, v)`, preserving all cut
capacities, vertex in/out capacities, and net divergences. -/
noncomputable def multiToCapWeighted [Fintype A] [DecidableEq V]
    (H : CutFlow.MultiDigraph V A) (w : A → ℕ) : DirectedConnectivity.CapDigraph V where
  cap u v := ∑ a ∈ Finset.univ.filter (fun a : A => H.src a = u ∧ H.tgt a = v), w a
  loopless v := by
    have hemp : Finset.univ.filter (fun a : A => H.src a = v ∧ H.tgt a = v) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact H.loopless a (h1.trans h2.symm)
    simp [hemp]

/-- Fiberwise weighted capacity aggregation preserves every cut capacity exactly. -/
theorem multiToCapWeighted_cutCap_eq [Fintype V] [DecidableEq V] [Fintype A]
    (H : CutFlow.MultiDigraph V A) (w : A → ℕ) (S : Finset V) :
    DirectedConnectivity.cutCap (multiToCapWeighted H w) S = CutFlow.cutCap H w S := by
  dsimp only [DirectedConnectivity.cutCap, DirectedConnectivity.crossCap, multiToCapWeighted,
    CutFlow.cutCap, CutFlow.dicut]
  rw [← Finset.sum_product']
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := CutFlow.outArcs H S) (t := S ×ˢ Sᶜ)
    (g := fun a : A => (H.src a, H.tgt a)) (f := w)
    (fun a ha => by
      rcases CutFlow.mem_outArcs.mp ha with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h2⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CutFlow.mem_outArcs, Prod.ext_iff]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hp1, h2 ▸ Finset.mem_compl.mp hp2⟩, h1, h2⟩

/-- Fiberwise weighted capacity aggregation preserves every vertex out-capacity. -/
theorem multiToCapWeighted_outCap_eq [Fintype V] [DecidableEq V] [Fintype A]
    (H : CutFlow.MultiDigraph V A) (w : A → ℕ) (v : V) :
    DirectedConnectivity.outCap (multiToCapWeighted H w) v =
      ∑ a ∈ Finset.univ.filter (fun a : A => H.src a = v), w a := by
  dsimp only [DirectedConnectivity.outCap, multiToCapWeighted]
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun a : A => H.src a = v)) (t := (Finset.univ : Finset V))
    (g := H.tgt) (f := w) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp

/-- Fiberwise weighted capacity aggregation preserves every vertex in-capacity. -/
theorem multiToCapWeighted_inCap_eq [Fintype V] [DecidableEq V] [Fintype A]
    (H : CutFlow.MultiDigraph V A) (w : A → ℕ) (v : V) :
    DirectedConnectivity.inCap (multiToCapWeighted H w) v =
      ∑ a ∈ Finset.univ.filter (fun a : A => H.tgt a = v), w a := by
  dsimp only [DirectedConnectivity.inCap, multiToCapWeighted]
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun a : A => H.tgt a = v)) (t := (Finset.univ : Finset V))
    (g := H.src) (f := w) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp [and_comm]

/-- Fiberwise weighted capacity aggregation preserves integer net vertex divergence. -/
theorem multiToCapWeighted_divergence_eq [Fintype V] [DecidableEq V] [Fintype A]
    (H : CutFlow.MultiDigraph V A) (w : A → ℕ) (v : V) :
    (DirectedConnectivity.outCap (multiToCapWeighted H w) v : ℤ) -
      (DirectedConnectivity.inCap (multiToCapWeighted H w) v : ℤ) =
    (∑ a ∈ Finset.univ.filter (fun a : A => H.src a = v), (w a : ℤ)) -
      (∑ a ∈ Finset.univ.filter (fun a : A => H.tgt a = v), (w a : ℤ)) := by
  rw [multiToCapWeighted_outCap_eq, multiToCapWeighted_inCap_eq, Nat.cast_sum, Nat.cast_sum]

/-- Unit-weight fiberwise aggregation on `covToMulti D` recovers `covToCap D` identically. -/
@[simp] theorem multiToCapWeighted_covToMulti_unit [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) :
    multiToCapWeighted (covToMulti D) (fun _ => 1) = covToCap D := by
  ext u v
  change (∑ a ∈ Finset.univ.filter (fun a : CovArc D =>
      (covToMulti D).src a = u ∧ (covToMulti D).tgt a = v), (1 : ℕ)) =
    if D.adj u v then 1 else 0
  by_cases huv : D.adj u v
  · simp only [huv, ↓reduceIte]
    have hsing : Finset.univ.filter (fun a : CovArc D =>
        (covToMulti D).src a = u ∧ (covToMulti D).tgt a = v) = {⟨(u, v), huv⟩} := by
      ext ⟨⟨x, y⟩, hxy⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [covToMulti, DirectedConnectivity.toMultiDigraph]
    rw [hsing, Finset.sum_singleton]
  · simp only [huv, ↓reduceIte]
    have hemp : Finset.univ.filter (fun a : CovArc D =>
        (covToMulti D).src a = u ∧ (covToMulti D).tgt a = v) = ∅ := by
      ext ⟨⟨x, y⟩, hxy⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, covToMulti,
        DirectedConnectivity.toMultiDigraph]
      rintro ⟨rfl, rfl⟩
      exact huv hxy
    rw [hemp, Finset.sum_empty]

/-- Exact cut-capacity equality between `covToCap` and `CutFlow.outArcs` of `covToMulti`. -/
theorem covToCap_cutCap_eq_outArcs_card [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (S : Finset V) :
    DirectedConnectivity.cutCap (covToCap D) S = (CutFlow.outArcs (covToMulti D) S).card := by
  rw [← multiToCapWeighted_covToMulti_unit D, multiToCapWeighted_cutCap_eq]
  simp [CutFlow.cutCap, CutFlow.dicut]

/-- Exact cut-capacity equality between `covToCap` and `DirectedConnectivity.outArcsSimple`. -/
theorem covToCap_cutCap_eq_outArcsSimple_card [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (S : Finset V) :
    DirectedConnectivity.cutCap (covToCap D) S = (DirectedConnectivity.outArcsSimple D S).card := by
  rw [← multiToCapWeighted_covToMulti_unit D, multiToCapWeighted_cutCap_eq,
    covToMulti_eq_directedConnectivity_toMultiDigraph]
  exact DirectedConnectivity.cutCap_toMultiDigraph_unit D S

end MultiAndCapBridges

section UnderlyingGraphBridges

variable {V A : Type*}

/-- Underlying simple graph of a `Coverage.Digraph`. -/
def covUnderlying (D : Coverage.Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Underlying simple graph of a `DPCG.SimpleDigraph`. -/
def dpcgUnderlying (D : DPCG.SimpleDigraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Underlying simple graph of a `CutFlow.MultiDigraph`. -/
def multiUnderlying (H : CutFlow.MultiDigraph V A) : SimpleGraph V where
  Adj u v := ∃ a : A, (H.src a = u ∧ H.tgt a = v) ∨ (H.src a = v ∧ H.tgt a = u)
  symm := ⟨fun _ _ ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  loopless := ⟨fun v ⟨a, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact H.loopless a (h1.trans h2.symm)⟩

@[simp] theorem covUnderlying_hrToCov (D : HoleRotation.Digraph V) :
    covUnderlying (hrToCov D) = DirectedTreewidth.digraphUnderlying D := rfl

@[simp] theorem dpcgUnderlying_eq_hr (D : DPCG.SimpleDigraph V) :
    dpcgUnderlying D = DirectedTreewidth.digraphUnderlying (dpcgToHR D) := rfl

@[simp] theorem dpcgUnderlying_eq_cov (D : DPCG.SimpleDigraph V) :
    dpcgUnderlying D = covUnderlying (dpcgToCov D) := rfl

theorem multiUnderlying_eq_covUnderlying (H : CutFlow.MultiDigraph V A) :
    multiUnderlying H = covUnderlying (multiToCov H) := by
  ext u v
  simp only [multiUnderlying, covUnderlying, multiToCov_adj_iff]
  constructor
  · rintro ⟨a, h | h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨a, h⟩
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · exact ⟨a, Or.inl h⟩
    · exact ⟨a, Or.inr h⟩

@[simp] theorem multiUnderlying_covToMulti (D : Coverage.Digraph V) :
    multiUnderlying (covToMulti D) = covUnderlying D := by
  rw [multiUnderlying_eq_covUnderlying, multiToCov_covToMulti]

/-- Reachability in `multiUnderlying H` coincides with `CutFlow.UndirReach H Finset.univ`. -/
theorem multiUnderlying_reachable_iff_undirReach [Fintype A]
    (H : CutFlow.MultiDigraph V A) (u v : V) :
    (multiUnderlying H).Reachable u v ↔ CutFlow.UndirReach H Finset.univ u v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact CutFlow.undirReach_refl H Finset.univ _
    | @cons x y z hxy _ ih =>
      rcases hxy with ⟨a, ha⟩
      exact (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, ha⟩).trans ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl u
    | tail _ hstep ih =>
      rcases hstep with ⟨a, _, ha⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨a, ha⟩)

end UnderlyingGraphBridges

section PlanarMapBridges

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Simple oriented combinatorial map viewed as a `CutFlow.MultiDigraph`. -/
def orientedCombMapToMultiDigraph (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    CutFlow.MultiDigraph M.Vertex M.FwdDarts :=
  M.orientedToMultiDigraph (fun e => hS.1 e.1)

/-- Simple oriented combinatorial map viewed as a `HoleRotation.Digraph`. -/
def orientedCombMapToHR (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    HoleRotation.Digraph M.Vertex :=
  M.toDigraph hS

/-- Simple oriented combinatorial map viewed as a `Coverage.Digraph`. -/
def orientedCombMapToCov (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    Coverage.Digraph M.Vertex :=
  hrToCov (M.toDigraph hS)

/-- Simple oriented combinatorial map viewed as a `DPCG.SimpleDigraph`. -/
def orientedCombMapToDPCG (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    DPCG.SimpleDigraph M.Vertex :=
  hrToDPCG (M.toDigraph hS)

/-- Exact consistency between `orientedCombMapToMultiDigraph` and `orientedCombMapToCov`. -/
@[simp] theorem orientedCombMap_multiToCov_eq
    (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    multiToCov (orientedCombMapToMultiDigraph M hS) = orientedCombMapToCov M hS := rfl

/-- Every simple oriented combinatorial map yields an oriented (digon-free) `Coverage.Digraph`. -/
theorem orientedCombMapToCov_isOriented
    (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    (orientedCombMapToCov M hS).IsOriented :=
  M.toDigraph_isOriented hS

/-- The underlying simple graph of `M.toDigraph hS` equals `M.toSimpleGraph`. -/
theorem orientedCombMap_underlying_eq_toSimpleGraph
    (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    DirectedTreewidth.digraphUnderlying (M.toDigraph hS) = M.toSimpleGraph := by
  ext u v
  rw [M.toCombMap.toSimpleGraph_adj_iff_of_simple hS]
  constructor
  · rintro (⟨e, hs, ht⟩ | ⟨e, hs, ht⟩)
    · exact ⟨e.1, hs, ht⟩
    · exact ⟨M.α e.1, ht, by rwa [M.α_invol]⟩
  · rintro ⟨d, h1, h2⟩
    by_cases hd : M.dir d = true
    · exact Or.inl ⟨⟨d, hd⟩, h1, h2⟩
    · have hαd : M.dir (M.α d) = true := by
        rw [M.dir_α]; cases h : M.dir d <;> simp_all
      exact Or.inr ⟨⟨M.α d, hαd⟩, h2, by unfold PlanarDuality.OrientedCombMap.tgt; rwa [M.α_invol]⟩

/-- The underlying simple graph of `orientedCombMapToMultiDigraph` equals `M.toSimpleGraph`. -/
theorem orientedCombMap_multiUnderlying_eq_toSimpleGraph
    (M : PlanarDuality.OrientedCombMap D) (hS : M.IsSimpleMap) :
    multiUnderlying (orientedCombMapToMultiDigraph M hS) = M.toSimpleGraph := by
  rw [multiUnderlying_eq_covUnderlying, orientedCombMap_multiToCov_eq,
    orientedCombMapToCov, covUnderlying_hrToCov]
  exact orientedCombMap_underlying_eq_toSimpleGraph M hS

end PlanarMapBridges

section VertexTransitivityBridges

variable {V : Type*}

/-- Canonical bijection between `AdditiveStructure.digraphAutSubgroup G` and
`LayeredGirth.DigraphIso G G`. -/
def digraphAutEquivIso (G : Coverage.Digraph V) :
    AdditiveStructure.digraphAutSubgroup G ≃ LayeredGirth.DigraphIso G G where
  toFun σ := ⟨σ.1, σ.2⟩
  invFun φ := ⟨φ.toEquiv, φ.map_adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact equivalence between `AdditiveStructure.IsVertexTransitive` and
`LayeredGirth.IsVertexTransitive`. -/
theorem additive_isVertexTransitive_iff_layered (G : Coverage.Digraph V) :
    AdditiveStructure.IsVertexTransitive G ↔ LayeredGirth.IsVertexTransitive G := by
  constructor
  · intro h u v
    obtain ⟨σ, hσ⟩ := h u v
    exact ⟨digraphAutEquivIso G σ, hσ⟩
  · intro h u v
    obtain ⟨φ, hφ⟩ := h u v
    exact ⟨(digraphAutEquivIso G).symm φ, hφ⟩

end VertexTransitivityBridges

section GirthAndQFreeBridges

variable {V : Type*}

private lemma isDirWalk_reachIn_of_cons (D : Coverage.Digraph V) :
    ∀ (a : V) (t : List V), DirectedConnectivity.IsDirWalk D (a :: t) →
      GaloisResidual.ReachIn D t.length a ((a :: t).getLast (List.cons_ne_nil a t))
  | a, [], _ => rfl
  | a, b :: rest, hw => by
    have ih := isDirWalk_reachIn_of_cons D b rest hw.2
    rw [List.getLast_cons (List.cons_ne_nil b rest)]
    exact ⟨b, hw.1, ih⟩

private lemma hasCycleOfLen_of_isDirCycle {D : Coverage.Digraph V} {c : List V}
    (hc : DirectedConnectivity.IsDirCycle D c) :
    1 ≤ c.length ∧ GaloisResidual.HasCycleOfLen D c.length := by
  rcases hc with ⟨hne, _, hwalk, hclose⟩
  cases c with
  | nil => exact (hne rfl).elim
  | cons a t =>
    refine ⟨by simp, a, ?_⟩
    have hreach := isDirWalk_reachIn_of_cons D a t hwalk
    have hstep : GaloisResidual.ReachIn D 1 ((a :: t).getLast (List.cons_ne_nil a t)) a :=
      ⟨a, hclose, rfl⟩
    simpa [List.length_cons] using GaloisResidual.reachIn_trans hreach hstep

private lemma reachIn_iff_exists_walkFun (D : Coverage.Digraph V) (k : ℕ) (u v : V) :
    GaloisResidual.ReachIn D k u v ↔
      ∃ f : ℕ → V, f 0 = u ∧ f k = v ∧ ∀ i < k, D.adj (f i) (f (i + 1)) := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h; change u = v at h; exact ⟨fun _ => u, rfl, h, fun _ hi => by omega⟩
    · rintro ⟨f, hf0, hfk, _⟩; exact hf0.symm.trans hfk
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwk⟩
      obtain ⟨g, hg0, hgk, hgstep⟩ := (ih w).mp hwk
      refine ⟨fun i => match i with | 0 => u | j + 1 => g j, rfl, hgk, fun i hi => ?_⟩
      cases i with
      | zero => simpa [hg0] using huw
      | succ j => exact hgstep j (by omega)
    · rintro ⟨f, hf0, hfk, hfstep⟩
      refine ⟨f 1, hf0 ▸ hfstep 0 (Nat.succ_pos k), (ih (f 1)).mpr ?_⟩
      exact ⟨fun j => f (j + 1), rfl, hfk, fun j hj => hfstep (j + 1) (by omega)⟩

private lemma exists_isDirCycle_of_min_hasCycleOfLen {D : Coverage.Digraph V} {m : ℕ}
    (hm1 : 1 ≤ m) (hcyc : GaloisResidual.HasCycleOfLen D m)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < m → ¬ GaloisResidual.HasCycleOfLen D k) :
    ∃ c : List V, DirectedConnectivity.IsDirCycle D c ∧ c.length = m := by
  rcases hcyc with ⟨v₀, hreach⟩
  obtain ⟨f, hf0, hfm, hfstep⟩ := (reachIn_iff_exists_walkFun D m v₀ v₀).mp hreach
  let c : List V := List.ofFn (fun i : Fin m => f i.val)
  have hclen : c.length = m := List.length_ofFn
  have hcne : c ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
  have hnodup : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < m := by omega
    have hj' : j < m := by omega
    have hfeq : f i = f j := by simpa [c] using heq
    by_contra hne
    have hcontra : ∀ a b, a < b → b < m → f a = f b → False := fun a b hab hbm hfab => by
      have hshort : GaloisResidual.HasCycleOfLen D (b - a) := by
        refine ⟨f a, (reachIn_iff_exists_walkFun D (b - a) (f a) (f a)).mpr ?_⟩
        refine ⟨fun t => f (a + t), by simp, ?_, fun t ht => ?_⟩
        · dsimp only; rw [show a + (b - a) = b by omega, hfab]
        · simpa [Nat.add_assoc] using hfstep (a + t) (by omega)
      exact hmin (b - a) (by omega) (by omega) hshort
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hcontra i j hlt hj' hfeq
    · exact hcontra j i hgt hi' hfeq.symm
  have hwalk : DirectedConnectivity.IsDirWalk D c := by
    suffices ∀ (k : ℕ) (hk : k ≤ m) (l : List V) (hl : l.length = k),
        (∀ (i : ℕ) (hi : i < k), l[i]'(by omega) = f (m - k + i)) →
        DirectedConnectivity.IsDirWalk D l by
      exact this m le_rfl c hclen (fun i hi => by simp [c])
    intro k
    induction k with
    | zero =>
      intro _ l hl _; cases l with | nil => trivial | cons _ _ => simp at hl
    | succ k ih =>
      intro hk l hl hget
      cases l with
      | nil => simp at hl
      | cons a r =>
        cases r with
        | nil => trivial
        | cons b rest =>
          have ha : a = f (m - (k + 1)) := by
            have := hget 0 (Nat.succ_pos k); simpa using this
          have hb : b = f (m - (k + 1) + 1) := by
            have h1 : 1 < k + 1 := by simp at hl; omega
            have := hget 1 h1; simpa using this
          refine ⟨by rw [ha, hb]; exact hfstep (m - (k + 1)) (by omega),
            ih (by omega) (b :: rest) (by simpa using hl) (fun i hi => ?_)⟩
          have h1 := hget (i + 1) (by omega)
          have hidx : m - (k + 1) + (i + 1) = m - k + i := by omega
          simpa [hidx] using h1
  have hhead : c.head hcne = f 0 := by
    rw [List.head_eq_getElem_zero]; simp [c]
  have hlast : c.getLast hcne = f (m - 1) := by
    rw [List.getLast_eq_getElem]; simp [c, hclen]
  have hclose : D.adj (c.getLast hcne) (c.head hcne) := by
    rw [hlast, hhead, hf0, ← hfm]
    have h1 := hfstep (m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at h1
  exact ⟨c, ⟨hcne, hnodup, hwalk, hclose⟩, hclen⟩

/-- **Exact Directed-Girth Equality (`DirectedConnectivity.dirGirth = LayeredGirth.dirGirth`):**
The infimum length of a simple directed cycle equals the minimum length of a closed directed walk. -/
theorem directedConnectivity_dirGirth_eq_layeredGirth (D : Coverage.Digraph V) :
    DirectedConnectivity.dirGirth D = LayeredGirth.dirGirth D := by
  unfold DirectedConnectivity.dirGirth LayeredGirth.dirGirth
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ GaloisResidual.HasCycleOfLen D m
  · rw [dite_eq_left h]
    let m := Nat.find h
    have hm_spec : 1 ≤ m ∧ GaloisResidual.HasCycleOfLen D m := Nat.find_spec h
    have hm_min : ∀ k : ℕ, 1 ≤ k → k < m → ¬ GaloisResidual.HasCycleOfLen D k :=
      fun k hk1 hkm hcyc => Nat.find_min h hkm ⟨hk1, hcyc⟩
    apply le_antisymm
    · obtain ⟨c, hc, hclen⟩ := exists_isDirCycle_of_min_hasCycleOfLen hm_spec.1 hm_spec.2 hm_min
      exact sInf_le ⟨c, hc, by rw [hclen]⟩
    · refine le_sInf ?_
      rintro d ⟨c, hc, rfl⟩
      obtain ⟨hlen1, hcyc⟩ := hasCycleOfLen_of_isDirCycle hc
      exact Nat.cast_le.mpr (Nat.find_min' h ⟨hlen1, hcyc⟩)
  · rw [dite_eq_right h]
    rw [sInf_eq_top]
    rintro d ⟨c, hc, rfl⟩
    obtain ⟨hlen1, hcyc⟩ := hasCycleOfLen_of_isDirCycle hc
    exact (h ⟨c.length, hlen1, hcyc⟩).elim

/-- Exact equivalence `GaloisResidual.QFree D q ↔ (q : ENat) < LayeredGirth.dirGirth D`. -/
theorem qFree_iff_lt_layeredDirGirth (D : Coverage.Digraph V) (q : ℕ) :
    GaloisResidual.QFree D q ↔ (q : ENat) < LayeredGirth.dirGirth D := by
  unfold GaloisResidual.QFree LayeredGirth.dirGirth
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ GaloisResidual.HasCycleOfLen D m
  · rw [dite_eq_left h, Nat.cast_lt]
    constructor
    · intro hq
      by_contra hle
      push Not at hle
      have hspec := Nat.find_spec h
      exact hq (Nat.find h) hspec.1 hle hspec.2
    · intro hlt m hm1 hmq hcyc
      have hle : Nat.find h ≤ m := Nat.find_min' h ⟨hm1, hcyc⟩
      omega
  · rw [dite_eq_right h]
    constructor
    · intro _; exact ENat.natCast_lt_top q
    · intro _ m hm1 _ hcyc; exact h ⟨m, hm1, hcyc⟩

/-- Exact equivalence `GaloisResidual.QFree D q ↔ (q : ENat) < DirectedConnectivity.dirGirth D`. -/
theorem qFree_iff_lt_directedConnectivity_dirGirth (D : Coverage.Digraph V) (q : ℕ) :
    GaloisResidual.QFree D q ↔ (q : ENat) < DirectedConnectivity.dirGirth D := by
  rw [directedConnectivity_dirGirth_eq_layeredGirth]
  exact qFree_iff_lt_layeredDirGirth D q

end GirthAndQFreeBridges

/-! ## Section 5: Alon–Tarsi (1992) Planar Bipartite 3-List-Colorability

Four-engine fusion combining:
- `DATG.Core.PlanarDuality` (Euler's formula & triangle-free planar edge bound on edge submaps),
- `DATG.Core.CutFlow` (`MultiDigraph` & undirected connected components),
- `DATG.Core.MatroidIntersection` (Edmonds's 1965 Matroid Covering Theorem on `graphicMatroid`),
- `DATG.Core.CombinatorialNullstellensatz` (Alon–Tarsi 1992 bipartite list-coloring theorem).
-/

section AlonTarsiPlanarBipartite

/-- Every finite simple triangle-free planar combinatorial map satisfies
`M.numEdges ≤ 2 * (M.numVertices - M.numComps)` (allowing pendant vertices and disconnected maps). -/
theorem triangleFree_planar_numEdges_le_two_mul_sub_comps.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : PlanarDuality.CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ d₁ d₂ d₃ : D,
        M.vertOf (M.α d₁) = M.vertOf d₂ →
        M.vertOf (M.α d₂) = M.vertOf d₃ →
        M.vertOf (M.α d₃) ≠ M.vertOf d₁) →
      M.numEdges ≤ 2 * (M.numVertices - M.numComps) := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : PlanarDuality.CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap →
      (∀ d₁ d₂ d₃ : D,
        M.vertOf (M.α d₁) = M.vertOf d₂ →
        M.vertOf (M.α d₂) = M.vertOf d₃ →
        M.vertOf (M.α d₃) ≠ M.vertOf d₁) →
      M.numEdges ≤ 2 * (M.numVertices - M.numComps) from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS htf
    by_cases hE : IsEmpty D
    · have h0 : M.numEdges = 0 := by
        have h1 := M.two_mul_numEdges_eq_card
        have hc : Fintype.card D = 0 := Fintype.card_eq_zero
        omega
      omega
    · rw [not_isEmpty_iff] at hE
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hbound := M.triangleFree_planar_edge_bound hconn hP
            (PlanarDuality.CombMap.triangleFree_faceDeg_ge_four M hS htf hmin)
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := PlanarDuality.orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := by
            have h1 : d₀ ∈ Finset.univ.filter fun x => PlanarDuality.orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩
            have h2 : M.σ d₀ ∈ Finset.univ.filter fun x => PlanarDuality.orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PlanarDuality.orbitOf_apply M.σ d₀).trans hd₀⟩
            exact Finset.card_le_one.mp (by omega : M.vertexDeg v ≤ 1) _ h2 _ h1
          have hVge2 : 2 ≤ M.numVertices := by
            have hne : M.vertOf d₀ ≠ M.vertOf (M.α d₀) := hS.1 d₀
            have hpair : ({M.vertOf d₀, M.vertOf (M.α d₀)} : Finset M.Vertex).card ≤ Fintype.card M.Vertex :=
              Finset.card_le_univ _
            rw [Finset.card_pair hne] at hpair
            exact hpair
          by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
          · have hsub : Subsingleton M.Comp :=
              Fintype.card_le_one_iff_subsingleton.mp (by unfold PlanarDuality.CombMap.numComps at hconn; omega)
            have hall : ∀ d : D, d = d₀ ∨ d = M.α d₀ := fun d => by
              have hrel : M.compRel d₀ d := M.compOf_eq_iff.mp (hsub.elim _ _)
              exact (M.compRel_invariant (P := fun x => x = d₀ ∨ x = M.α d₀)
                (fun x => by
                  constructor
                  · rintro (rfl | rfl)
                    · exact Or.inl hσ0
                    · exact Or.inr hfix1
                  · rintro (h | h)
                    · exact Or.inl (M.σ.injective (h.trans hσ0.symm))
                    · exact Or.inr (M.σ.injective (h.trans hfix1.symm)))
                (fun x => by
                  constructor
                  · rintro (rfl | rfl)
                    · exact Or.inr rfl
                    · exact Or.inl (M.α_invol d₀)
                  · rintro (h | h)
                    · exact Or.inr (by rw [← h, M.α_invol])
                    · exact Or.inl (M.α.injective h))
                hrel).mp (Or.inl rfl)
            have hcardD : Fintype.card D = 2 := by
              have huniv : (Finset.univ : Finset D) = {d₀, M.α d₀} := by
                ext d; simp [hall d]
              rw [← Finset.card_univ, huniv, Finset.card_pair (M.α_ne d₀).symm]
            have hE1 : M.numEdges = 1 := by
              have := M.two_mul_numEdges_eq_card; omega
            omega
          · let d₁ := M.σ (M.α d₀)
            have hd1_ne0 : d₁ ≠ d₀ := by
              intro h
              have h1 : M.σ (M.α d₀) = M.σ d₀ := h.trans hσ0.symm
              exact M.α_ne d₀ (M.σ.injective h1)
            have hd1_neα : d₁ ≠ M.α d₀ := hfix1
            let M' := M.deleteEdge d₀
            have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
              have := M.deleteEdge_card d₀; omega
            have htf' : ∀ x₁ x₂ x₃ : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀},
                M'.vertOf (M'.α x₁) = M'.vertOf x₂ →
                M'.vertOf (M'.α x₂) = M'.vertOf x₃ →
                M'.vertOf (M'.α x₃) ≠ M'.vertOf x₁ := by
              intro x₁ x₂ x₃ h12 h23 h31
              exact htf x₁.1 x₂.1 x₃.1
                ((M.deleteEdge_vertOf_eq_iff d₀ (M'.α x₁) x₂).mp h12)
                ((M.deleteEdge_vertOf_eq_iff d₀ (M'.α x₂) x₃).mp h23)
                ((M.deleteEdge_vertOf_eq_iff d₀ (M'.α x₃) x₁).mp h31)
            have hih := ih _ hcard_lt M' rfl (M.isPlanarMap_deleteEdge hP d₀)
              (M.isSimpleMap_deleteEdge hS d₀) htf'
            have hE' : M'.numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
            have hC' : 1 ≤ M'.numComps :=
              Fintype.card_pos_iff.mpr ⟨M'.compOf ⟨d₁, hd1_ne0, hd1_neα⟩⟩
            have hdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 1 := by
              have hsp := PlanarDuality.numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
              change (M.numVertices : ℤ) - (M'.numVertices : ℤ) = _ at hsp
              rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hsp
              exact hsp
            omega
      · have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hcomp_bound : ∀ c : M.Comp,
            (M.compSub c).numEdges ≤ 2 * ((M.compSub c).numVertices - 1) ∧
            1 ≤ (M.compSub c).numVertices := by
          intro c
          obtain ⟨d_c, hd_c⟩ := M.compOf_surjective c
          have hVc1 : 1 ≤ (M.compSub c).numVertices :=
            Fintype.card_pos_iff.mpr ⟨(M.compSub c).vertOf ⟨d_c, hd_c⟩⟩
          have hother : ∃ c' : M.Comp, c' ≠ c := by
            by_contra hall; push Not at hall
            have hsub : Subsingleton M.Comp := ⟨fun a b => (hall a).trans (hall b).symm⟩
            have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
            obtain ⟨d₀⟩ := hE
            have : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
            omega
          obtain ⟨c', hc'ne⟩ := hother
          obtain ⟨d', hd'⟩ := M.compOf_surjective c'
          have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
              fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
          have htfc : ∀ x₁ x₂ x₃ : {d : D // M.compOf d = c},
              (M.compSub c).vertOf ((M.compSub c).α x₁) = (M.compSub c).vertOf x₂ →
              (M.compSub c).vertOf ((M.compSub c).α x₂) = (M.compSub c).vertOf x₃ →
              (M.compSub c).vertOf ((M.compSub c).α x₃) ≠ (M.compSub c).vertOf x₁ := by
            intro x₁ x₂ x₃ h12 h23 h31
            exact htf x₁.1 x₂.1 x₃.1
              ((M.compSub_vertOf_eq_iff c ((M.compSub c).α x₁) x₂).mp h12)
              ((M.compSub_vertOf_eq_iff c ((M.compSub c).α x₂) x₃).mp h23)
              ((M.compSub_vertOf_eq_iff c ((M.compSub c).α x₃) x₁).mp h31)
          have hih := ih _ hlt (M.compSub c) rfl (M.isPlanarMap_compSub hP c)
            (M.isSimpleMap_compSub hS c) htfc
          rw [M.compSub_numComps c] at hih
          exact ⟨hih, hVc1⟩
        have hsum_ineq : M.numEdges + 2 * M.numComps ≤ 2 * M.numVertices := by
          have hC_sum : ∑ _c : M.Comp, (2 : ℕ) = 2 * M.numComps := by
            simp [PlanarDuality.CombMap.numComps, mul_comm]
          rw [← hEsum, ← hVsum, ← hC_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          obtain ⟨hb, hv1⟩ := hcomp_bound c
          omega
        omega

/-- **Forest Out-Degree-`≤ 1` Orientation Lemma:**
Every finite forest `F` in a loopless `CutFlow.MultiDigraph` admits an orientation `ori : B → Bool`
such that every vertex has out-degree at most `1` inside `F`. -/
theorem exists_outDeg_le_one_orientation_of_isForest {V B : Type*}
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (H : CutFlow.MultiDigraph V B) :
    ∀ (m : ℕ) (F : Finset B), F.card = m → MatroidIntersection.IsForest H F →
      ∃ ori : B → Bool, ∀ v : V,
        (F.filter fun b => (ori b = true ∧ H.src b = v) ∨ (ori b = false ∧ H.tgt b = v)).card ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro F hF _
    rw [Finset.card_eq_zero.mp hF]
    exact ⟨fun _ => true, fun _ => by simp⟩
  | succ m ih =>
    intro F hFcard hForest
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let inc (v : V) : Finset B := F.filter fun b => H.src b = v ∨ H.tgt b = v
    let VF : Finset V := Finset.univ.filter fun v => (inc v).Nonempty
    have hVF_ne : VF.Nonempty := by
      obtain ⟨b, hb⟩ := hFne
      exact ⟨H.src b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_filter.mpr ⟨hb, Or.inl rfl⟩⟩⟩⟩
    have hsum_deg : ∑ v ∈ VF, (inc v).card = 2 * F.card := by
      have h1 : ∑ v ∈ VF, (inc v).card = ∑ v : V, (inc v).card := by
        refine Finset.sum_subset (Finset.subset_univ VF) fun v _ hvNot => ?_
        have hemp : inc v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb; exact hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨b, hb⟩⟩)
        simp [hemp]
      rw [h1]
      simp only [inc, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ b ∈ F, (∑ v : V, if H.src b = v ∨ H.tgt b = v then 1 else 0) = 2 := by
        intro b _
        have hfilt : (Finset.univ.filter fun v : V => H.src b = v ∨ H.tgt b = v) = {H.src b, H.tgt b} := by
          ext v; simp [eq_comm]
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hfilt, Finset.card_pair (H.loopless b)]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      simp
    have hF_lt_VF : F.card < VF.card := by
      have hFeq := (MatroidIntersection.isForest_iff_card_add_numComps H F).mp hForest
      obtain ⟨v₀, hv₀⟩ := hVF_ne
      have hiso : ∀ v : V, v ∉ VF → CutFlow.undirComp H F v = {v} := by
        intro v hvNot
        ext w
        simp only [CutFlow.mem_undirComp, Finset.mem_singleton]
        constructor
        · intro hr
          cases hr using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hstep _ _ =>
            rcases hstep with ⟨b, hbF, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact (hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_filter.mpr ⟨hbF, Or.inl h1⟩⟩⟩)).elim
            · exact (hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_filter.mpr ⟨hbF, Or.inr h2⟩⟩⟩)).elim
        · rintro rfl; exact CutFlow.undirReach_refl H F w
      let isoComps : Finset (Finset V) := (Finset.univ \ VF).image fun v => ({v} : Finset V)
      have hv0_comp_not_iso : CutFlow.undirComp H F v₀ ∉ isoComps := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        have hv0_in : v₀ ∈ ({u} : Finset V) := heq ▸ CutFlow.self_mem_undirComp H F v₀
        rw [Finset.mem_singleton.mp hv0_in] at hv₀
        exact (Finset.mem_sdiff.mp hu).2 hv₀
      have hsub_comps : insert (CutFlow.undirComp H F v₀) isoComps ⊆ CutFlow.undirComps H F := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hCiso
        · exact Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, rfl⟩
        · rcases Finset.mem_image.mp hCiso with ⟨u, hu, rfl⟩
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hiso u (Finset.mem_sdiff.mp hu).2⟩
      have hcomp_lb : (Fintype.card V - VF.card) + 1 ≤ MatroidIntersection.numComps H F := by
        have h1 := Finset.card_le_card hsub_comps
        rw [Finset.card_insert_of_notMem hv0_comp_not_iso] at h1
        have h2 : isoComps.card = Fintype.card V - VF.card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
            Finset.card_sdiff_of_subset (Finset.subset_univ VF), Finset.card_univ]
        rw [h2] at h1
        exact h1
      have hVF_le : VF.card ≤ Fintype.card V := Finset.card_le_univ VF
      omega
    have hex_leaf : ∃ v ∈ VF, (inc v).card = 1 := by
      by_contra hno
      push Not at hno
      have hge2 : ∀ v ∈ VF, 2 ≤ (inc v).card := fun v hv => by
        have hpos : 1 ≤ (inc v).card := Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
        have hne1 := hno v hv
        omega
      have hsum_ge : 2 * VF.card ≤ ∑ v ∈ VF, (inc v).card := by
        calc 2 * VF.card = ∑ _v ∈ VF, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ VF, (inc v).card := Finset.sum_le_sum hge2
      omega
    obtain ⟨v, _, hv1⟩ := hex_leaf
    obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hv1
    have hb₀_inc : b₀ ∈ inc v := hb₀_eq ▸ Finset.mem_singleton_self b₀
    have hb₀F : b₀ ∈ F := (Finset.mem_filter.mp hb₀_inc).1
    have hb₀_end : H.src b₀ = v ∨ H.tgt b₀ = v := (Finset.mem_filter.mp hb₀_inc).2
    have hF'_card : (F.erase b₀).card = m := by
      rw [Finset.card_erase_of_mem hb₀F, hFcard]; rfl
    have hF'_forest : MatroidIntersection.IsForest H (F.erase b₀) :=
      (MatroidIntersection.graphicMatroid H).indep_subset (Finset.erase_subset b₀ F) hForest
    obtain ⟨ori', hori'⟩ := ih (F.erase b₀) hF'_card hF'_forest
    let dir₀ : Bool := decide (H.src b₀ = v)
    let ori : B → Bool := Function.update ori' b₀ dir₀
    refine ⟨ori, fun w => ?_⟩
    by_cases hwv : w = v
    · subst hwv
      have hsub : (F.filter fun b => (ori b = true ∧ H.src b = w) ∨ (ori b = false ∧ H.tgt b = w)) ⊆ {b₀} := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbF, hor⟩
        have hb_in : b ∈ inc w := Finset.mem_filter.mpr ⟨hbF, by rcases hor with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h⟩
        rwa [hb₀_eq] at hb_in
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (F.filter fun b => (ori b = true ∧ H.src b = w) ∨ (ori b = false ∧ H.tgt b = w)) ⊆
          ((F.erase b₀).filter fun b => (ori' b = true ∧ H.src b = w) ∨ (ori' b = false ∧ H.tgt b = w)) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbF, hor⟩
        have hbb0 : b ≠ b₀ := by
          rintro rfl
          simp only [ori, Function.update_self, dir₀] at hor
          rcases hor with ⟨hdir, hs⟩ | ⟨hdir, ht⟩
          · have : H.src b = v := of_decide_eq_true hdir
            exact hwv (hs.symm.trans this)
          · have hns : H.src b ≠ v := of_decide_eq_false hdir
            have htv : H.tgt b = v := hb₀_end.resolve_left hns
            exact hwv (ht.symm.trans htv)
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbb0, hbF⟩, ?_⟩
        simpa [ori, Function.update_of_ne hbb0] using hor
      exact (Finset.card_le_card hsub).trans (hori' w)

/-- **Triangle-Free Planar 2-Forest Covering Theorem (Nash-Williams / Edmonds Arboricity ≤ 2):**
Every finite simple triangle-free planar oriented combinatorial map admits a partition of its
edge set (`M₀.FwdDarts`) into two disjoint spanning forests of `orientedCombMapToMultiDigraph M₀ hS`. -/
theorem triangleFree_planar_exists_two_forest_cover
    {D : Type*} [Fintype D] [DecidableEq D]
    (M₀ : PlanarDuality.OrientedCombMap D)
    (hP : M₀.IsPlanarMap) (hS : M₀.IsSimpleMap)
    (htf : ∀ d₁ d₂ d₃ : D,
      M₀.vertOf (M₀.α d₁) = M₀.vertOf d₂ →
      M₀.vertOf (M₀.α d₂) = M₀.vertOf d₃ →
      M₀.vertOf (M₀.α d₃) ≠ M₀.vertOf d₁) :
    let H : CutFlow.MultiDigraph M₀.Vertex M₀.FwdDarts := orientedCombMapToMultiDigraph M₀ hS
    ∃ F₀ F₁ : Finset M₀.FwdDarts,
      Disjoint F₀ F₁ ∧ F₀ ∪ F₁ = Finset.univ ∧
      MatroidIntersection.IsForest H F₀ ∧ MatroidIntersection.IsForest H F₁ := by
  let M : PlanarDuality.CombMap D := M₀.toCombMap
  let H : CutFlow.MultiDigraph M₀.Vertex M₀.FwdDarts := orientedCombMapToMultiDigraph M₀ hS
  have hrank_cond : ∀ A : Finset M₀.FwdDarts, A.card ≤ 2 * (MatroidIntersection.graphicMatroid H).rank A := by
    intro A
    rw [MatroidIntersection.graphicMatroid_rank H A]
    let kept : Finset D := (A.image Subtype.val) ∪ (A.image fun e : M₀.FwdDarts => M.α e.1)
    let delSet : Finset D := Finset.univ \ kept
    have hkept_α : ∀ d ∈ kept, M.α d ∈ kept := by
      intro d hd
      rcases Finset.mem_union.mp hd with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e, heA, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩)
      · rcases Finset.mem_image.mp h2 with ⟨e, heA, rfl⟩
        rw [M.α_invol]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩)
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_sdiff, Finset.mem_univ, true_and] at hd ⊢
      intro hk; exact hd (by simpa [M.α_invol] using hkept_α (M.α d) hk)
    obtain ⟨M', hP', hV', hα'⟩ :=
      PlanarDuality.CombMap.deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
    have hnotDel_iff : ∀ d : D, d ∉ delSet ↔ d ∈ kept := fun d => by simp [delSet]
    have hM'_simple : M'.IsSimpleMap := by
      refine ⟨fun x h => hS.1 x.1 (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
        fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hV' x y).mp h1)
          (by have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this))⟩
    have hM'_tf : ∀ x₁ x₂ x₃ : {d : D // d ∉ delSet},
        M'.vertOf (M'.α x₁) = M'.vertOf x₂ →
        M'.vertOf (M'.α x₂) = M'.vertOf x₃ →
        M'.vertOf (M'.α x₃) ≠ M'.vertOf x₁ := by
      intro x₁ x₂ x₃ h12 h23 h31
      have he1 : M.vertOf (M.α x₁.1) = M.vertOf x₂.1 := by simpa [hα'] using (hV' (M'.α x₁) x₂).mp h12
      have he2 : M.vertOf (M.α x₂.1) = M.vertOf x₃.1 := by simpa [hα'] using (hV' (M'.α x₂) x₃).mp h23
      have he3 : M.vertOf (M.α x₃.1) = M.vertOf x₁.1 := by simpa [hα'] using (hV' (M'.α x₃) x₁).mp h31
      exact htf x₁.1 x₂.1 x₃.1 he1 he2 he3
    have hM'_edge_bound := triangleFree_planar_numEdges_le_two_mul_sub_comps M' hP' hM'_simple hM'_tf
    have hdisj_kept : Disjoint (A.image Subtype.val) (A.image fun e : M₀.FwdDarts => M.α e.1) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, heq⟩
      have hd1 : M₀.dir e₁.1 = true := e₁.2
      have hd2 : M₀.dir (M.α e₂.1) = false := by rw [M₀.dir_α, e₂.2]; rfl
      rw [← heq] at hd1; exact Bool.noConfusion (hd2.symm.trans hd1)
    have hkept_card : kept.card = 2 * A.card := by
      rw [Finset.card_union_of_disjoint hdisj_kept,
        Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ (fun a b h => Subtype.ext (M.α.injective h))]
      omega
    have hM'_E : M'.numEdges = A.card := by
      have h1 := M'.two_mul_numEdges_eq_card
      have h2 : Fintype.card {d : D // d ∉ delSet} = kept.card := by
        rw [Fintype.card_subtype]
        congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnotDel_iff d
      omega
    let VA : Finset M.Vertex := Finset.univ.image fun x : {d : D // d ∉ delSet} => M.vertOf x.1
    have hM'_V : M'.numVertices = VA.card := by
      let fV : M'.Vertex → M.Vertex := fun v => M.vertOf (PlanarDuality.orbitOf_surjective M'.σ v).choose.1
      have hfV_eq : ∀ x : {d : D // d ∉ delSet}, fV (M'.vertOf x) = M.vertOf x.1 := fun x =>
        (hV' _ x).mp (PlanarDuality.orbitOf_surjective M'.σ (M'.vertOf x)).choose_spec
      have hfV_inj : Function.Injective fV := fun v₁ v₂ h => by
        obtain ⟨x₁, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ v₁
        obtain ⟨x₂, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ v₂
        change fV (M'.vertOf x₁) = fV (M'.vertOf x₂) at h
        rw [hfV_eq, hfV_eq] at h
        exact (hV' x₁ x₂).mpr h
      have hfV_img : Finset.univ.image fV = VA := by
        ext v
        simp only [VA, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v', rfl⟩
          obtain ⟨x, rfl⟩ := PlanarDuality.orbitOf_surjective M'.σ v'
          exact ⟨x, (hfV_eq x).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨M'.vertOf x, hfV_eq x⟩
      calc M'.numVertices = (Finset.univ : Finset M'.Vertex).card := rfl
        _ = (Finset.univ.image fV).card := (Finset.card_image_of_injective _ hfV_inj).symm
        _ = VA.card := by rw [hfV_img]
    have hcomp_iff : ∀ x y : {d : D // d ∉ delSet},
        M'.compRel x y ↔ CutFlow.UndirReach H A (M.vertOf x.1) (M.vertOf y.1) := by
      intro x y
      constructor
      · intro hrel
        induction hrel with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · have hveq : M.vertOf u.1 = M.vertOf (M'.σ u).1 :=
              (hV' u (M'.σ u)).mp (M'.vertOf_σ u).symm
            rw [hveq]; exact CutFlow.undirReach_refl H A _
          · rw [hα' u]
            rcases Finset.mem_union.mp ((hnotDel_iff u.1).mp u.2) with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨e, heA, heq⟩
              rw [← heq]
              exact Relation.ReflTransGen.single ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
            · rcases Finset.mem_image.mp h2 with ⟨e, heA, heq⟩
              rw [← heq, M.α_invol]
              exact Relation.ReflTransGen.single ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩
        | refl _ => exact CutFlow.undirReach_refl H A _
        | symm _ _ _ ih => exact CutFlow.undirReach_symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · intro hr
        have hstep_lift : ∀ {u v : M.Vertex}, CutFlow.UndirReach H A u v →
            ∀ (x y : {d : D // d ∉ delSet}), M.vertOf x.1 = u → M.vertOf y.1 = v → M'.compRel x y := by
          intro u v h
          induction h with
          | refl =>
            intro x y hx hy
            exact M'.compRel_of_sameCycle_σ (PlanarDuality.orbitOf_eq_iff.mp ((hV' x y).mpr (hx.trans hy.symm)))
          | @tail w z _ hstep ih =>
            intro x y hx hy
            rcases hstep with ⟨e, heA, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
            · have he1 : e.1 ∉ delSet := (hnotDel_iff e.1).mpr
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩))
              let xe : {d : D // d ∉ delSet} := ⟨e.1, he1⟩
              have h1 : M'.compRel x xe := ih x xe hx hs
              have h2 : M'.compRel xe (M'.α xe) := M'.compRel_α xe
              have h3 : M'.compRel (M'.α xe) y :=
                M'.compRel_of_sameCycle_σ (PlanarDuality.orbitOf_eq_iff.mp ((hV' (M'.α xe) y).mpr
                  (by rw [hα']; exact ht.trans hy.symm)))
              exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
            · have he2 : M.α e.1 ∉ delSet := (hnotDel_iff (M.α e.1)).mpr
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩))
              let xe : {d : D // d ∉ delSet} := ⟨M.α e.1, he2⟩
              have h1 : M'.compRel x xe := ih x xe hx ht
              have h2 : M'.compRel xe (M'.α xe) := M'.compRel_α xe
              have h3 : M'.compRel (M'.α xe) y :=
                M'.compRel_of_sameCycle_σ (PlanarDuality.orbitOf_eq_iff.mp ((hV' (M'.α xe) y).mpr
                  (by rw [hα', show xe.1 = M.α e.1 from rfl, M.α_invol]; exact hs.trans hy.symm)))
              exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
        exact hstep_lift hr x y rfl rfl
    let CA : Finset (Finset M.Vertex) := VA.image (CutFlow.undirComp H A)
    let Ciso : Finset (Finset M.Vertex) := (Finset.univ \ VA).image fun v => ({v} : Finset M.Vertex)
    have hiso_A : ∀ v : M.Vertex, v ∉ VA → CutFlow.undirComp H A v = {v} := by
      intro v hvNot
      ext w
      simp only [CutFlow.mem_undirComp, Finset.mem_singleton]
      constructor
      · intro hr
        cases hr using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ _ =>
          rcases hstep with ⟨e, heA, ⟨hs, _⟩ | ⟨_, ht⟩⟩
          · have he1 : e.1 ∉ delSet := (hnotDel_iff e.1).mpr
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩))
            exact (hvNot (Finset.mem_image.mpr ⟨⟨e.1, he1⟩, Finset.mem_univ _, hs⟩)).elim
          · have he2 : M.α e.1 ∉ delSet := (hnotDel_iff (M.α e.1)).mpr
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩))
            exact (hvNot (Finset.mem_image.mpr ⟨⟨M.α e.1, he2⟩, Finset.mem_univ _, ht⟩)).elim
      · rintro rfl; exact CutFlow.undirReach_refl H A w
    have hdisj_C : Disjoint CA Ciso := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      rcases Finset.mem_image.mp hC1 with ⟨v, hvVA, rfl⟩
      rcases Finset.mem_image.mp hC2 with ⟨u, huNot, heq⟩
      have hv_in : v ∈ ({u} : Finset M.Vertex) := heq ▸ CutFlow.self_mem_undirComp H A v
      rw [Finset.mem_singleton.mp hv_in] at hvVA
      exact (Finset.mem_sdiff.mp huNot).2 hvVA
    have hunion_C : CutFlow.undirComps H A = CA ∪ Ciso := by
      ext C
      simp only [CutFlow.undirComps, CA, Ciso, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ VA
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, (hiso_A v hv).symm⟩
      · rintro (⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, rfl⟩
        · exact ⟨v, hiso_A v hv⟩
    have hCA_card : CA.card = M'.numComps := by
      let fC : M'.Comp → Finset M.Vertex := fun c =>
        CutFlow.undirComp H A (M.vertOf (M'.compOf_surjective c).choose.1)
      have hfC_eq : ∀ x : {d : D // d ∉ delSet}, fC (M'.compOf x) = CutFlow.undirComp H A (M.vertOf x.1) := by
        intro x
        apply CutFlow.undirComp_eq_of_reach
        exact (hcomp_iff _ x).mp (M'.compOf_eq_iff.mp (M'.compOf_surjective (M'.compOf x)).choose_spec)
      have hfC_inj : Function.Injective fC := fun c₁ c₂ h => by
        obtain ⟨x₁, rfl⟩ := M'.compOf_surjective c₁
        obtain ⟨x₂, rfl⟩ := M'.compOf_surjective c₂
        rw [hfC_eq, hfC_eq] at h
        exact M'.compOf_eq_iff.mpr ((hcomp_iff x₁ x₂).mpr (CutFlow.undirComp_eq_iff_reach.mp h))
      have hfC_img : Finset.univ.image fC = CA := by
        ext C
        simp only [CA, VA, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, rfl⟩
          obtain ⟨x, rfl⟩ := M'.compOf_surjective c
          exact ⟨M.vertOf x.1, ⟨x, rfl⟩, (hfC_eq x).symm⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨M'.compOf x, hfC_eq x⟩
      calc CA.card = (Finset.univ.image fC).card := by rw [hfC_img]
        _ = (Finset.univ : Finset M'.Comp).card := Finset.card_image_of_injective _ hfC_inj
        _ = M'.numComps := rfl
    have hCiso_card : Ciso.card = Fintype.card M.Vertex - VA.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_sdiff_of_subset (Finset.subset_univ VA), Finset.card_univ]
    have hnumComps_eq : MatroidIntersection.numComps H A = M'.numComps + (Fintype.card M.Vertex - M'.numVertices) := by
      unfold MatroidIntersection.numComps
      rw [hunion_C, Finset.card_union_of_disjoint hdisj_C, hCA_card, hCiso_card, hM'_V]
    have hM'_C_le_V : M'.numComps ≤ M'.numVertices := by
      let gVC : M'.Vertex → M'.Comp := fun v => M'.compOf (PlanarDuality.orbitOf_surjective M'.σ v).choose
      have hg_surj : Function.Surjective gVC := fun c => by
        obtain ⟨x, rfl⟩ := M'.compOf_surjective c
        refine ⟨M'.vertOf x, M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ ?_)⟩
        exact PlanarDuality.orbitOf_eq_iff.mp (PlanarDuality.orbitOf_surjective M'.σ (M'.vertOf x)).choose_spec
      exact Fintype.card_le_of_surjective gVC hg_surj
    have hVA_le : M'.numVertices ≤ Fintype.card M.Vertex := by
      rw [hM'_V]; exact Finset.card_le_univ VA
    rw [hnumComps_eq]
    rw [hM'_E] at hM'_edge_bound
    change A.card ≤ 2 * (Fintype.card M.Vertex - (M'.numComps + (Fintype.card M.Vertex - M'.numVertices)))
    omega
  obtain ⟨f, hf_ind, hf_cov⟩ :=
    (MatroidIntersection.edmonds_matroid_covering_iff (MatroidIntersection.graphicMatroid H) 2).mpr hrank_cond
  let F₀ : Finset M₀.FwdDarts := f 0
  let F₁ : Finset M₀.FwdDarts := f 1 \ f 0
  have hF₀ : MatroidIntersection.IsForest H F₀ := hf_ind 0
  have hF₁ : MatroidIntersection.IsForest H F₁ :=
    (MatroidIntersection.graphicMatroid H).indep_subset Finset.sdiff_subset (hf_ind 1)
  have hdisj : Disjoint F₀ F₁ := Finset.disjoint_sdiff
  have hunion : F₀ ∪ F₁ = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, F₀, F₁, Finset.mem_sdiff]
    have hmem : e ∈ Finset.univ.biUnion f := hf_cov ▸ Finset.mem_univ e
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
    by_cases h0 : e ∈ f 0
    · exact Or.inl h0
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr ⟨hi, h0⟩
  exact ⟨F₀, F₁, hdisj, hunion, hF₀, hF₁⟩

/-- **Planar Bipartite Strict Single-Direction Out-Degree-`≤ 2` Orientation Theorem:**
Every finite simple planar bipartite combinatorial map admits a **strict** (digon-free, single-direction)
orientation `D_ori` of `M.toSimpleGraph` (`D_ori.IsOriented`, every undirected edge oriented in strictly
one direction) with every vertex having out-degree at most `2`. -/
theorem planar_bipartite_exists_strict_orientation_outDeg_le_two
    {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hBip : ∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) :
    ∃ D_ori : Coverage.Digraph M.Vertex,
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u) ∧
      D_ori.IsOriented ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → (D_ori.adj u v ↔ ¬ D_ori.adj v u)) ∧
      (∀ v : M.Vertex, CombinatorialNullstellensatz.outDeg D_ori v ≤ 2) := by
  rcases hBip with ⟨φ, hφ⟩
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let M₀ : PlanarDuality.OrientedCombMap D :=
    { toCombMap := M
      dir := fun d => decide ((eD d).val < (eD (M.α d)).val)
      dir_α := fun d => by
        have hne : (eD d).val ≠ (eD (M.α d)).val := fun h =>
          (M.α_ne d).symm (eD.injective (Fin.ext h))
        rw [M.α_invol]
        by_cases hlt : (eD d).val < (eD (M.α d)).val
        · have hnot : ¬ (eD (M.α d)).val < (eD d).val := by omega
          simp [hlt, hnot]
        · have hgt : (eD (M.α d)).val < (eD d).val := by omega
          simp [hlt, hgt] }
  let H : CutFlow.MultiDigraph M.Vertex M₀.FwdDarts := orientedCombMapToMultiDigraph M₀ hS
  have htf : ∀ d₁ d₂ d₃ : D,
      M₀.vertOf (M₀.α d₁) = M₀.vertOf d₂ →
      M₀.vertOf (M₀.α d₂) = M₀.vertOf d₃ →
      M₀.vertOf (M₀.α d₃) ≠ M₀.vertOf d₁ := by
    intro d₁ d₂ d₃ h12 h23 h31
    have ha1 : M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) :=
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₁, rfl, h12⟩
    have ha2 : M.toSimpleGraph.Adj (M.vertOf d₂) (M.vertOf d₃) :=
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₂, rfl, h23⟩
    have ha3 : M.toSimpleGraph.Adj (M.vertOf d₃) (M.vertOf d₁) :=
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d₃, rfl, h31⟩
    have c1 := hφ _ _ ha1
    have c2 := hφ _ _ ha2
    have c3 := hφ _ _ ha3
    cases h1 : φ (M.vertOf d₁) <;> cases h2 : φ (M.vertOf d₂) <;> cases h3 : φ (M.vertOf d₃) <;>
      simp_all
  obtain ⟨F₀, F₁, _, hunion01, hF₀, hF₁⟩ :=
    triangleFree_planar_exists_two_forest_cover M₀ hP hS htf
  have hcov01 : ∀ e : M₀.FwdDarts, e ∈ F₀ ∨ e ∈ F₁ := fun e =>
    Finset.mem_union.mp (hunion01 ▸ Finset.mem_univ e)
  obtain ⟨ori₀, hori₀⟩ := exists_outDeg_le_one_orientation_of_isForest H F₀.card F₀ rfl hF₀
  obtain ⟨ori₁, hori₁⟩ := exists_outDeg_le_one_orientation_of_isForest H F₁.card F₁ rfl hF₁
  let ori : M₀.FwdDarts → Bool := fun e => if e ∈ F₀ then ori₀ e else ori₁ e
  let D_ori : Coverage.Digraph M.Vertex :=
    { adj := fun u v => ∃ e : M₀.FwdDarts,
        (ori e = true ∧ H.src e = u ∧ H.tgt e = v) ∨
        (ori e = false ∧ H.tgt e = u ∧ H.src e = v)
      loopless := fun v ⟨e, h⟩ => by
        rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact H.loopless e (h1.trans h2.symm)
        · exact H.loopless e (h2.trans h1.symm) }
  have hadj_undir : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u := by
    intro u v
    have hsimp := orientedCombMap_multiUnderlying_eq_toSimpleGraph M₀ hS
    have hadj_iff : M.toSimpleGraph.Adj u v ↔
        ∃ e : M₀.FwdDarts, (H.src e = u ∧ H.tgt e = v) ∨ (H.src e = v ∧ H.tgt e = u) := by
      change M₀.toSimpleGraph.Adj u v ↔ (multiUnderlying H).Adj u v
      rw [hsimp]
    rw [hadj_iff]
    constructor
    · rintro ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · cases ho : ori e
        · exact Or.inr ⟨e, Or.inr ⟨ho, ht, hs⟩⟩
        · exact Or.inl ⟨e, Or.inl ⟨ho, hs, ht⟩⟩
      · cases ho : ori e
        · exact Or.inl ⟨e, Or.inr ⟨ho, ht, hs⟩⟩
        · exact Or.inr ⟨e, Or.inl ⟨ho, hs, ht⟩⟩
    · rintro (⟨e, ⟨_, hs, ht⟩ | ⟨_, ht, hs⟩⟩ | ⟨e, ⟨_, hs, ht⟩ | ⟨_, ht, hs⟩⟩)
      · exact ⟨e, Or.inl ⟨hs, ht⟩⟩
      · exact ⟨e, Or.inr ⟨hs, ht⟩⟩
      · exact ⟨e, Or.inr ⟨hs, ht⟩⟩
      · exact ⟨e, Or.inl ⟨hs, ht⟩⟩
  have huniq_dart : ∀ (e₁ e₂ : M₀.FwdDarts),
      ((H.src e₁ = H.src e₂ ∧ H.tgt e₁ = H.tgt e₂) ∨
       (H.src e₁ = H.tgt e₂ ∧ H.tgt e₁ = H.src e₂)) → e₁ = e₂ := by
    intro e₁ e₂ hor
    rcases hor with ⟨hs, ht⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (hS.2 e₁.1 e₂.1 hs ht)
    · exfalso
      have h1' : M.vertOf e₁.1 = M.vertOf (M.α e₂.1) := h1
      have h2' : M.vertOf (M.α e₁.1) = M.vertOf (M.α (M.α e₂.1)) := by
        rw [M.α_invol]; exact h2
      have hαeq : e₁.1 = M.α e₂.1 := hS.2 e₁.1 (M.α e₂.1) h1' h2'
      have hd1 : M₀.dir e₁.1 = true := e₁.2
      have hd2 : M₀.dir (M.α e₂.1) = false := by rw [M₀.dir_α, e₂.2]; rfl
      rw [hαeq] at hd1
      exact Bool.noConfusion (hd1.symm.trans hd2)
  have hori_strict : D_ori.IsOriented := by
    rintro u v ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    have heq : e₁ = e₂ := by
      rcases h₁ with ⟨_, hs1, ht1⟩ | ⟨_, ht1, hs1⟩ <;>
        rcases h₂ with ⟨_, hs2, ht2⟩ | ⟨_, ht2, hs2⟩
      · exact huniq_dart e₁ e₂ (Or.inr ⟨hs1.trans ht2.symm, ht1.trans hs2.symm⟩)
      · exact huniq_dart e₁ e₂ (Or.inl ⟨hs1.trans hs2.symm, ht1.trans ht2.symm⟩)
      · exact huniq_dart e₁ e₂ (Or.inl ⟨hs1.trans hs2.symm, ht1.trans ht2.symm⟩)
      · exact huniq_dart e₁ e₂ (Or.inr ⟨hs1.trans ht2.symm, ht1.trans hs2.symm⟩)
    subst heq
    rcases h₁ with ⟨ho1, hs1, ht1⟩ | ⟨ho1, ht1, hs1⟩ <;>
      rcases h₂ with ⟨ho2, hs2, ht2⟩ | ⟨ho2, ht2, hs2⟩
    · exact H.loopless e₁ (hs1.trans ht2.symm)
    · exact Bool.noConfusion (ho1.symm.trans ho2)
    · exact Bool.noConfusion (ho1.symm.trans ho2)
    · exact H.loopless e₁ (hs1.trans ht2.symm)
  have hout_le2 : ∀ v : M.Vertex, CombinatorialNullstellensatz.outDeg D_ori v ≤ 2 := by
    intro v
    let outE : Finset M₀.FwdDarts := Finset.univ.filter fun e =>
      (ori e = true ∧ H.src e = v) ∨ (ori e = false ∧ H.tgt e = v)
    have hout_le : CombinatorialNullstellensatz.outDeg D_ori v ≤ outE.card := by
      unfold CombinatorialNullstellensatz.outDeg
      have hsub : (Finset.univ.filter fun u : M.Vertex => D_ori.adj v u) ⊆
          outE.image fun e => if ori e = true then H.tgt e else H.src e := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨e, ⟨ho, hs, ht⟩ | ⟨ho, ht, hs⟩⟩
        · exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ho, hs⟩⟩, by simp [ho, ht]⟩
        · exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ho, ht⟩⟩, by simp [ho, hs]⟩
      convert (Finset.card_le_card hsub).trans Finset.card_image_le
    let outE₀ : Finset M₀.FwdDarts := F₀.filter fun e =>
      (ori₀ e = true ∧ H.src e = v) ∨ (ori₀ e = false ∧ H.tgt e = v)
    let outE₁ : Finset M₀.FwdDarts := F₁.filter fun e =>
      (ori₁ e = true ∧ H.src e = v) ∨ (ori₁ e = false ∧ H.tgt e = v)
    have houtE_sub : outE ⊆ outE₀ ∪ outE₁ := by
      intro e he
      have hcond := (Finset.mem_filter.mp he).2
      by_cases he0 : e ∈ F₀
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨he0, ?_⟩
        simpa [ori, he0] using hcond
      · apply Finset.mem_union_right
        have he1 : e ∈ F₁ := (hcov01 e).resolve_left he0
        refine Finset.mem_filter.mpr ⟨he1, ?_⟩
        simpa [ori, he0] using hcond
    calc CombinatorialNullstellensatz.outDeg D_ori v
        ≤ outE.card := hout_le
      _ ≤ (outE₀ ∪ outE₁).card := Finset.card_le_card houtE_sub
      _ ≤ outE₀.card + outE₁.card := Finset.card_union_le outE₀ outE₁
      _ ≤ 1 + 1 := Nat.add_le_add (hori₀ v) (hori₁ v)
      _ = 2 := rfl
  refine ⟨D_ori, hadj_undir, hori_strict, ?_, hout_le2⟩
  intro u v huv
  constructor
  · exact hori_strict u v
  · intro hnv
    exact ((hadj_undir u v).mp huv).resolve_right hnv

/-- **Planar Bipartite `2`-Arboricity & Out-Degree-`≤ 2` Orientation Theorem:**
Every finite simple planar bipartite combinatorial map admits an orientation `D_ori` of
`M.toSimpleGraph` with every vertex having out-degree at most `2` (proved by fusing
`PlanarDuality` × `CutFlow` × `MatroidIntersection.edmonds_matroid_covering_iff`). -/
theorem planar_bipartite_exists_orientation_outDeg_le_two
    {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hBip : ∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) :
    ∃ D_ori : Coverage.Digraph M.Vertex,
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u) ∧
      (∀ v : M.Vertex, CombinatorialNullstellensatz.outDeg D_ori v ≤ 2) := by
  obtain ⟨D_ori, hadj, _, _, hout⟩ :=
    planar_bipartite_exists_strict_orientation_outDeg_le_two M hP hS hBip
  exact ⟨D_ori, hadj, hout⟩

/-- Number of undirected edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card

/-- Free matroid on a finite ground type `E` (every subset is independent, `rank S = |S|`). -/
def freeMatroid (E : Type*) [Fintype E] [DecidableEq E] : MatroidIntersection.FinMatroid E where
  Indep _ := True
  indep_empty := trivial
  indep_subset _ _ := trivial
  indep_aug _ _ hlt := by
    obtain ⟨e, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e, Finset.mem_sdiff.mpr he, trivial⟩

@[simp] theorem freeMatroid_rank {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) :
    (freeMatroid E).rank S = S.card :=
  (freeMatroid E).rank_eq_card_iff_indep.mpr trivial

/-- **Hakimi–Rado–Hall Bounded-Outdegree Strict Orientation Equivalence:**
A finite simple graph `G` admits a strict single-direction orientation `D_ori` (`D_ori.IsOriented`,
every edge oriented in strictly one direction, zero digons) with `d^+(v) ≤ b(v)` for all `v` if
and only if `inducedEdgeCard G S ≤ ∑ v ∈ S, b v` for every vertex subset `S`.
Proved directly from `MatroidIntersection.rado_transversal_iff_of_matroid_intersection` on vertex
slots `(v, i)` (`i < b v`). -/
theorem exists_strict_orientation_outDeg_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b : V → ℕ) :
    (∃ D_ori : Coverage.Digraph V,
      (∀ u v : V, G.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u) ∧
      D_ori.IsOriented ∧
      (∀ u v : V, G.Adj u v → (D_ori.adj u v ↔ ¬ D_ori.adj v u)) ∧
      (∀ v : V, CombinatorialNullstellensatz.outDeg D_ori v ≤ b v)) ↔
    ∀ S : Finset V, inducedEdgeCard G S ≤ ∑ v ∈ S, b v := by
  constructor
  · rintro ⟨D_ori, hadj, _, _, hout⟩ S
    let A_S : Finset (V × V) := (S ×ˢ S).filter fun p => D_ori.adj p.1 p.2
    have hsub : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S) ⊆
        A_S.image (fun p : V × V => s(p.1, p.2)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp heG
        have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
        have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
        rcases (hadj u v).mp huv with h1 | h2
        · exact Finset.mem_image.mpr
            ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvS⟩, h1⟩, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvS, huS⟩, h2⟩, Sym2.eq_swap⟩
    have hcard_A : A_S.card ≤ ∑ v ∈ S, CombinatorialNullstellensatz.outDeg D_ori v := by
      have hfib : A_S.card = ∑ v ∈ S, (A_S.filter fun p => p.1 = v).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      rw [hfib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hinj : (A_S.filter fun p => p.1 = v).card ≤
          (Finset.univ.filter fun w : V => D_ori.adj v w).card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
        · rcases Finset.mem_filter.mp hp with ⟨hpA, hp1⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ (Finset.mem_filter.mp hpA).2⟩
        · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
      exact hinj
    calc inducedEdgeCard G S
        ≤ (A_S.image fun p : V × V => s(p.1, p.2)).card := Finset.card_le_card hsub
      _ ≤ A_S.card := Finset.card_image_le
      _ ≤ ∑ v ∈ S, CombinatorialNullstellensatz.outDeg D_ori v := hcard_A
      _ ≤ ∑ v ∈ S, b v := Finset.sum_le_sum fun v _ => hout v
  · intro hdens
    let ι := {e : Sym2 V // e ∈ G.edgeFinset}
    let Slot := Σ v : V, Fin (b v)
    let fam : ι → Finset Slot := fun e => Finset.univ.filter fun x : Slot => x.1 ∈ e.1
    have hrado : ∀ J : Finset ι, J.card ≤ (freeMatroid Slot).rank (J.biUnion fam) := by
      intro J
      rw [freeMatroid_rank]
      let U : Finset V := Finset.univ.filter fun v : V => ∃ e ∈ J, v ∈ e.1
      have hbi : J.biUnion fam = Finset.univ.filter (fun x : Slot => x.1 ∈ U) := by
        ext x
        simp only [Finset.mem_biUnion, fam, U, Finset.mem_filter, Finset.mem_univ, true_and]
      have hslot_card : (Finset.univ.filter (fun x : Slot => x.1 ∈ U)).card = ∑ v ∈ U, b v := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter (fun x : Slot => x.1 ∈ U))
          (t := U) (f := Sigma.fst) (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [hfib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hbij : ((Finset.univ.filter (fun x : Slot => x.1 ∈ U)).filter fun x : Slot => x.1 = v).card =
            (Finset.univ : Finset (Fin (b v))).card := by
          refine Finset.card_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 : x₁.1 = v := (Finset.mem_filter.mp hx₁).2
            have h2 : x₂.1 = v := (Finset.mem_filter.mp hx₂).2
            cases x₁ with
            | mk v₁ i₁ =>
              cases x₂ with
              | mk v₂ i₂ =>
                dsimp only at h1 h2 heq
                subst h1; subst h2
                congr
          · intro i _
            exact ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hJ_sub : J.image Subtype.val ⊆ G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he'J, rfl⟩
        exact Finset.mem_filter.mpr ⟨e'.2, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, e', he'J, hv⟩⟩
      calc J.card = (J.image Subtype.val).card := (Finset.card_image_of_injective J Subtype.val_injective).symm
        _ ≤ inducedEdgeCard G U := Finset.card_le_card hJ_sub
        _ ≤ ∑ v ∈ U, b v := hdens U
        _ = (J.biUnion fam).card := by rw [hbi, hslot_card]
    obtain ⟨f, hf_mem, hf_inj, _⟩ :=
      (MatroidIntersection.rado_transversal_iff_of_matroid_intersection (freeMatroid Slot) fam).mpr hrado
    have hf_end : ∀ e : ι, (f e).1 ∈ e.1 := fun e => (Finset.mem_filter.mp (hf_mem e)).2
    let D_ori : Coverage.Digraph V :=
      { adj := fun u v => ∃ e : ι, e.1 = s(u, v) ∧ (f e).1 = u
        loopless := fun v ⟨e, he, _⟩ => by
          have hadj : G.Adj v v := by
            have hm := G.mem_edgeFinset.mp e.2
            rwa [he, SimpleGraph.mem_edgeSet] at hm
          exact G.loopless.irrefl v hadj }
    have hadj_iff : ∀ u v : V, G.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u := by
      intro u v
      constructor
      · intro huv
        let e : ι := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        rcases Sym2.mem_iff.mp (hf_end e) with h1 | h2
        · exact Or.inl ⟨e, rfl, h1⟩
        · exact Or.inr ⟨e, Sym2.eq_swap, h2⟩
      · rintro (⟨e, he, _⟩ | ⟨e, he, _⟩)
        · have hm := G.mem_edgeFinset.mp e.2
          rwa [he, SimpleGraph.mem_edgeSet] at hm
        · have hm := G.mem_edgeFinset.mp e.2
          rw [he, SimpleGraph.mem_edgeSet] at hm
          exact hm.symm
    have hori : D_ori.IsOriented := by
      rintro u v ⟨e₁, he₁, hf₁⟩ ⟨e₂, he₂, hf₂⟩
      have heq : e₁ = e₂ := Subtype.ext (he₁.trans (Sym2.eq_swap.trans he₂.symm))
      have huv : u = v := hf₁.symm.trans ((congrArg (fun x => (f x).1) heq).trans hf₂)
      subst huv
      exact D_ori.loopless u ⟨e₁, he₁, hf₁⟩
    have hout : ∀ v : V, CombinatorialNullstellensatz.outDeg D_ori v ≤ b v := by
      intro v
      let outV : Finset V := Finset.univ.filter fun w : V => D_ori.adj v w
      have hsig : ∀ (x : Slot) (hx : x.1 = v), (⟨v, hx ▸ x.2⟩ : Slot) = x :=
        fun ⟨_, _⟩ hx => by subst hx; rfl
      have hcard_le : Fintype.card {w : V // w ∈ outV} ≤ Fintype.card (Fin (b v)) := by
        let edgeOf : {w : V // w ∈ outV} → ι := fun w =>
          ⟨s(v, w.1), G.mem_edgeFinset.mpr ((hadj_iff v w.1).mpr (Or.inl (Finset.mem_filter.mp w.2).2))⟩
        have hf_fst : ∀ w : {w : V // w ∈ outV}, (f (edgeOf w)).1 = v := fun w => by
          rcases (Finset.mem_filter.mp w.2).2 with ⟨e', he', hf'⟩
          have : edgeOf w = e' := Subtype.ext he'.symm
          rw [this]; exact hf'
        let g : {w : V // w ∈ outV} → Fin (b v) := fun w => hf_fst w ▸ (f (edgeOf w)).2
        have hg_mk : ∀ w : {w : V // w ∈ outV}, (⟨v, g w⟩ : Slot) = f (edgeOf w) := fun w =>
          hsig (f (edgeOf w)) (hf_fst w)
        refine Fintype.card_le_of_injective g ?_
        intro w₁ w₂ heq
        have hfeq : f (edgeOf w₁) = f (edgeOf w₂) := by
          rw [← hg_mk w₁, ← hg_mk w₂, heq]
        have he12 : edgeOf w₁ = edgeOf w₂ := hf_inj hfeq
        have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val he12
        rcases Sym2.eq_iff.mp hsym with ⟨_, hw⟩ | ⟨hvw2, _⟩
        · exact Subtype.ext hw
        · exact False.elim (D_ori.loopless v (hvw2 ▸ (Finset.mem_filter.mp w₂.2).2))
      have hout_eq : CombinatorialNullstellensatz.outDeg D_ori v = outV.card := by
        unfold CombinatorialNullstellensatz.outDeg
        congr 1; ext w; simp [outV]
      rw [hout_eq]
      simpa [Fintype.card_coe, Fintype.card_fin] using hcard_le
    exact ⟨D_ori, hadj_iff, hori, fun u v huv => ⟨hori u v, fun hnv => ((hadj_iff u v).mp huv).resolve_right hnv⟩, hout⟩

/-- **Alon–Tarsi Variable-List-Size `(b(v) + 1)`-List-Colorability from Strict Orientation:**
If a finite simple graph `G` admits a strict single-direction orientation `D_ori` with out-degree
`d^+(v) ≤ b(v)` and unbalanced Eulerian subgraphs (`|EE(D_ori)| ≠ |EO(D_ori)|`), then `G` is
properly `L`-list-colorable for EVERY vertex-varying list assignment `L` with `|L v| ≥ b(v) + 1`. -/
theorem alon_tarsi_strict_orientation_variable_list_colorable
    {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) (b : V → ℕ)
    (D_ori : Coverage.Digraph V)
    (hadj : ∀ u v : V, G.Adj u v ↔ D_ori.adj u v ∨ D_ori.adj v u)
    (_hori : D_ori.IsOriented)
    (hout : ∀ v : V, CombinatorialNullstellensatz.outDeg D_ori v ≤ b v)
    (heul : (CombinatorialNullstellensatz.evenEulerian D_ori).card ≠
      (CombinatorialNullstellensatz.oddEulerian D_ori).card)
    (L : V → Finset α) (hL : ∀ v : V, b v + 1 ≤ (L v).card) :
    ∃ c : V → α,
      (∀ v : V, c v ∈ L v) ∧
      (∀ u v : V, G.Adj u v → c u ≠ c v) := by
  have hL' : ∀ v : V, CombinatorialNullstellensatz.outDeg D_ori v + 1 ≤ (L v).card :=
    fun v => by have := hout v; have := hL v; omega
  obtain ⟨c, hcL, hcprop⟩ :=
    CombinatorialNullstellensatz.alon_tarsi_list_coloring D_ori heul L hL'
  refine ⟨c, hcL, fun u v huv => ?_⟩
  rcases (hadj u v).mp huv with h1 | h2
  · exact hcprop u v h1
  · exact (hcprop v u h2).symm

/-- **Rado–Hall + Alon–Tarsi Bipartite Variable-List-Size `(b(v) + 1)`-Choosability Theorem:**
For every finite bipartite simple graph `G` and vertex budget `b : V → ℕ` obeying the induced-edge
density condition `inducedEdgeCard G S ≤ ∑ v ∈ S, b v` for all `S`:
1. `G` admits a strict single-direction orientation `D_ori` with `outDeg D_ori v ≤ b v` for all `v`, and
2. `G` is properly `L`-list-colorable for EVERY vertex-varying list assignment `L` with
   `b(v) + 1 ≤ (L v).card`. -/
theorem bipartite_variable_list_colorable_of_edge_density_le
    {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V)
    (hBip : ∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v)
    (b : V → ℕ)
    (hdens : ∀ S : Finset V, inducedEdgeCard G S ≤ ∑ v ∈ S, b v)
    (L : V → Finset α) (hL : ∀ v : V, b v + 1 ≤ (L v).card) :
    ∃ c : V → α,
      (∀ v : V, c v ∈ L v) ∧
      (∀ u v : V, G.Adj u v → c u ≠ c v) := by
  obtain ⟨D_ori, hori_iff, _, _, hout⟩ :=
    (exists_strict_orientation_outDeg_le_iff G b).mpr hdens
  have hBip_D : CombinatorialNullstellensatz.IsBipartite D_ori := by
    rcases hBip with ⟨φ, hφ⟩
    exact ⟨φ, fun u v huv => hφ u v ((hori_iff u v).mpr (Or.inl huv))⟩
  have hL' : ∀ v : V, CombinatorialNullstellensatz.outDeg D_ori v + 1 ≤ (L v).card :=
    fun v => by have := hout v; have := hL v; omega
  obtain ⟨c, hcL, hcprop⟩ :=
    CombinatorialNullstellensatz.alon_tarsi_bipartite_list_coloring D_ori hBip_D L hL'
  refine ⟨c, hcL, fun u v huv => ?_⟩
  rcases (hori_iff u v).mp huv with h1 | h2
  · exact hcprop u v h1
  · exact (hcprop v u h2).symm

/-- **Planar Bipartite Variable-List-Size `(b(v) + 1)`-List-Colorability Specialization:**
If a finite simple planar bipartite combinatorial map satisfies `inducedEdgeCard M.toSimpleGraph S ≤ ∑ v ∈ S, b v`
for all `S`, then `M` is `(b(v) + 1)`-list-colorable for any vertex-varying lists `L`. -/
theorem planar_bipartite_variable_list_colorable
    {D : Type*} [Fintype D] [DecidableEq D] {α : Type*} [DecidableEq α]
    (M : PlanarDuality.CombMap D)
    (_hP : M.IsPlanarMap) (_hS : M.IsSimpleMap)
    (hBip : ∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v)
    (b : M.Vertex → ℕ)
    (hdens : ∀ S : Finset M.Vertex, inducedEdgeCard M.toSimpleGraph S ≤ ∑ v ∈ S, b v)
    (L : M.Vertex → Finset α) (hL : ∀ v : M.Vertex, b v + 1 ≤ (L v).card) :
    ∃ c : M.Vertex → α,
      (∀ v : M.Vertex, c v ∈ L v) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → c u ≠ c v) :=
  bipartite_variable_list_colorable_of_edge_density_le M.toSimpleGraph hBip b hdens L hL

/-- **Alon–Tarsi Theorem (1992) — Planar Bipartite 3-List-Colorability:**
Every finite simple planar bipartite combinatorial map `M` is `3`-list-colorable: for every list
assignment `L : M.Vertex → Finset α` with `∀ v, 3 ≤ (L v).card`, there exists a proper coloring
`c : M.Vertex → α` with `∀ v, c v ∈ L v` and `∀ u v, M.toSimpleGraph.Adj u v → c u ≠ c v`. -/
theorem planar_bipartite_three_list_colorable
    {D : Type*} [Fintype D] [DecidableEq D] {α : Type*} [DecidableEq α]
    (M : PlanarDuality.CombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hBip : ∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v)
    (L : M.Vertex → Finset α) (hL : ∀ v : M.Vertex, 3 ≤ (L v).card) :
    ∃ c : M.Vertex → α,
      (∀ v : M.Vertex, c v ∈ L v) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → c u ≠ c v) := by
  have hdens : ∀ S : Finset M.Vertex, inducedEdgeCard M.toSimpleGraph S ≤ ∑ _v ∈ S, (2 : ℕ) :=
    (exists_strict_orientation_outDeg_le_iff M.toSimpleGraph (fun _ => 2)).mp
      (planar_bipartite_exists_strict_orientation_outDeg_le_two M hP hS hBip)
  exact planar_bipartite_variable_list_colorable M hP hS hBip (fun _ => 2) hdens L hL

end AlonTarsiPlanarBipartite

end DATG.Core.Bridges
