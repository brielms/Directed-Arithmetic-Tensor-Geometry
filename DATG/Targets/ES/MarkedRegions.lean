/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.NL.MarkedRegions
import DATG.Targets.ES.MarkedAsym
import Mathlib.Tactic

/-!
# DATG.Targets.ES.MarkedRegions — Study #125 Planar Asymmetric-Part `ES-QK` Closures (Digons Allowed!)

Public Erdős–Székely (`ES-QK`) target exports built directly on `DATG.Targets.NL.MarkedRegions` and
`DATG.Targets.ES.MarkedAsym`:

For ANY finite nonempty sink-free loopless digraph `D : HoleRotation.Digraph V` (**arbitrary digons
and unbounded degrees allowed!**) whose asymmetric part `D.asym` (globally or on every weak
component `c : WeakComp D.asym`, allowing edgeless digon-only components and arbitrary mixing of
regimes across distinct components!) satisfies any of the Study #125 planar 2-dicoloring theorems:

1. **Theorem 8:** Weighted Petersen sphere triangulations (`N + N / 3 < 2 * g`, plus `N ≤ 4, 5, 7`),
2. **Theorem 1:** Ordered-gaps & unboundedly many unbalanced groups (neutral clusters & `ClusterTree`
   routed transshipment),
3. **Theorem 2:** 5-connected sphere triangulations with 3 separated marks,
4. **Theorem 6:** Rooted marked triangle covering all defective faces,
5. **Theorem 7:** Connected `≤ 3`-mark subgraph covering all defective faces (all orientations of
   3-mark paths, marked triangles, and `≤ 2` marks),
6. **§7.4:** Connected DAG-tree marks with no outside common neighbors,

exports the full 8-part exact `ES-QK` half-bound package (`HasFracAcyclicCover 2`, `HasCovGe (1/2)`,
`γ_cov ≥ 1/2`, `v_QK ≤ 1/2`, `2 * q₂ ≤ |V|`, half-size quasi-kernel, and weighted half-weight
quasi-kernel for every `w : V → ℝ`, `w ≥ 0`).
-/

namespace DATG.Targets.ES.MarkedRegions

open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Core.CutFlow
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.OrientationBalance
open DATG.Core.MapPeriods
open DATG.Core.FluxSplitting
open DATG.Core.SignedTransshipment
open DATG.Core.RootedSectors
open DATG.Targets.NL.MarkedRegions
open DATG.Targets.ES.MarkedAsym

/-! ## Section 1: Single-Component Digons-Allowed `ES-QK` Exports -/

section SingleComponentESQK

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Theorem 8 Weighted Petersen Triangulation `ES-QK` Export
(`planar_triangulation_weighted_matching_asym_es_qk`):** -/
theorem planar_triangulation_weighted_matching_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (g : ℕ)
    (hg : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → g ≤ w.length)
    (hN : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card
      N + N / 3 < 2 * g) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ :=
    planar_triangulation_weighted_matching_vecChi_le_two M hconn hP hS htri hV4 g hg hN
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 4` Simple Sphere Triangulation `ES-QK`):** -/
theorem planar_triangulation_le_four_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 4) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ := planar_triangulation_le_four_vecChi_le_two M hconn hP hS htri hV4 hN
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 5`, Separating Girth `≥ 4`, `ES-QK`):** -/
theorem planar_triangulation_sepGirth4_le_five_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 4 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 5) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ :=
    planar_triangulation_sepGirth4_le_five_vecChi_le_two M hconn hP hS htri hV4 hg4 hN
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 7`, Separating Girth `≥ 5`, `ES-QK`):** -/
theorem planar_triangulation_sepGirth5_le_seven_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg5 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 5 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 7) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ :=
    planar_triangulation_sepGirth5_le_seven_vecChi_le_two M hconn hP hS htri hV4 hg5 hN
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem 1 Ordered-Gaps `ES-QK` Export (`planar_ordered_gaps_asym_es_qk`):** -/
theorem planar_ordered_gaps_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex)
    (hind : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
    {err : FaceGroup M S → ℤ} (herr : IsValidErrorVector M S err)
    (hR_upper : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        ∑ U ∈ X, err U ≤ 2 * walkK w - 6)
    (pos gap : M.Vertex → ℕ) (hadm : IsAdmissibleGap M S pos gap)
    (h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, err U) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨p, _, hp⟩, _⟩ :=
    planar_ordered_gaps_simultaneous_vecChi_le_two M hconn hP hS S hind herr hR_upper pos gap hadm h6
  exact es_qk_full_of_asym_two_dicoloring D hsf
    ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem 1 Cluster-Tree Unbounded Unbalanced Groups `ES-QK` Export
(`planar_cluster_tree_unbounded_unbalanced_asym_es_qk`):** -/
theorem planar_cluster_tree_unbounded_unbalanced_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S P : Finset M.Vertex)
    (hind : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
    (hPG : IsTwoGapSet M S P)
    {err : FaceGroup M S → ℤ} (herr : IsValidErrorVector M S err)
    (hR_upper : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        ∑ U ∈ X, err U ≤ 2 * walkK w - 6)
    (T : ClusterTree (FaceGroup M S)) (hT : T.IsPartition)
    (rep : Finset (FaceGroup M S) → FaceGroup M S)
    (hrep_sing : ∀ U : FaceGroup M S, rep {U} = U)
    (route : Finset (FaceGroup M S) × Finset (FaceGroup M S) → DualArc M S → ℤ)
    (hroute_div : ∀ ep ∈ clusterTreeEdges T, ∀ U : FaceGroup M S,
      DATG.Core.CutFlow.div (dualTransDigraph M S) (route ep) U =
        (if U = rep ep.1 then -(∑ x ∈ ep.1, err x) else 0) +
        (if U = rep ep.2 then (∑ x ∈ ep.1, err x) else 0))
    (hcap_cancel : ∀ a : DualArc M S,
      ((clusterTreeEdges T).map fun ep => route ep a).sum -
      ((clusterTreeEdges T).map fun ep => route ep (dualArcRev a)).sum ≤
        (dualArcCap M S P a : ℤ)) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨p, _, hp⟩, _⟩ :=
    planar_cluster_tree_unbounded_unbalanced_vecChi_le_two
      M hconn hP hS S P hind hPG herr hR_upper T hT rep hrep_sing route hroute_div hcap_cancel
  exact es_qk_full_of_asym_two_dicoloring D hsf
    ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem 2 Five-Connected Three Separated Marks `ES-QK` Export
(`planar_fiveConn_three_separated_marks_asym_es_qk`):** -/
theorem planar_fiveConn_three_separated_marks_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (htri : IsTriangulation M.toCombMap)
    (h5 : IsFiveConnected M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hone : EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨p, _, hp⟩, _⟩ :=
    planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  exact es_qk_full_of_asym_two_dicoloring D hsf
    ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem 6 Rooted Marked Triangle `ES-QK` Export (`planar_rooted_triangle_asym_es_qk`):** -/
theorem planar_rooted_triangle_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, _, _, _, hcol, _⟩, _⟩ :=
    planar_rooted_triangle_nonconstant_vecChi_le_two
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef ![1, 1, 0] (by decide)
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem 7 Connected `≤ 3`-Mark Subgraph `ES-QK` Export
(`planar_connected_three_marks_asym_es_qk`):** -/
theorem planar_connected_three_marks_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ :=
    planar_connected_three_marks_vecChi_le_two M hconn hP hS S hScard hS_conn hdef
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **§7.4 DAG-Tree Marks `ES-QK` Export (`planar_dag_tree_marks_asym_es_qk`):** -/
theorem planar_dag_tree_marks_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hS_ac : (M.toDigraph hS).IsAcyclic S)
    (hno_com : ∀ v : M.Vertex, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      (M.toDigraph hS).undirAdj s₁ v → (M.toDigraph hS).undirAdj s₂ v → s₁ = s₂)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol, _⟩, _⟩ :=
    planar_dag_tree_marks_vecChi_le_two M hconn hP hS S hS_conn hS_ac hno_com hdef
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

end SingleComponentESQK

/-! ## Section 2: Weak-Componentwise Heterogeneous Study #125 `ES-QK` Lift (Digons Allowed!) -/

section WeakComponentwiseESQK

/-- A weak component `H` of `D.asym` satisfies `IsMarkedRegionComponent.{u, v} H` if it is either
edgeless (e.g., an isolated vertex incident only to digons of `D`) OR isomorphic to `M.toDigraph hS`
for a connected simple planar oriented map `M` covered by ANY of Study #125's planar 2-dicoloring
regimes:
1. Theorem 8 weighted Petersen triangulation (`N + N / 3 < 2 * g`),
2. Theorem 1 ordered gaps (including unbounded unbalanced cluster-tree transshipment),
3. Theorem 2 5-connected sphere triangulation with `≤ 3` separated marks,
4. Theorem 7 connected `≤ 3`-mark subgraph (subsuming Theorem 6 rooted triangles & `≤ 2` marks),
5. §7.4 connected DAG-tree marks with no outside common neighbors. -/
def IsMarkedRegionComponent.{u, v} {W : Type u} [Fintype W] [DecidableEq W]
    (H : HoleRotation.Digraph W) : Prop :=
  (∀ x y : W, ¬ H.adj x y) ∨
  ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
    (M : OrientedCombMap Dart) (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : W ≃ M.Vertex),
    (∀ x y : W, H.adj x y ↔ (M.toDigraph hS).adj (e x) (e y)) ∧
    ( -- (a) Theorem 8: Weighted Petersen sphere triangulation
      ((∀ f : M.Face, M.faceDeg f = 3) ∧ 4 ≤ M.numVertices ∧
        ∃ g : ℕ,
          (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
            IsSeparatingDirCircuit M u w → g ≤ w.length) ∧
          let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card
          N + N / 3 < 2 * g) ∨
      -- (b) Theorem 1: Ordered gaps / unbounded unbalanced groups
      (∃ (S : Finset M.Vertex)
         (_ : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
         (err : FaceGroup M S → ℤ) (_ : IsValidErrorVector M S err)
         (pos gap : M.Vertex → ℕ),
         IsAdmissibleGap M S pos gap ∧
         (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
           IsSimpleCircuit M.src M.tgt u w →
           (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
           ∀ X : Finset (FaceGroup M S),
             (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
               M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
             (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
               M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
             ∑ U ∈ X, err U ≤ 2 * walkK w - 6) ∧
         (∀ X : Finset (FaceGroup M S),
           0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, err U)) ∨
      -- (c) Theorem 2: 5-connected sphere triangulation with 3 separated marks
      (IsTriangulation M.toCombMap ∧ IsFiveConnected M.toCombMap ∧
        ∃ S : Finset M.Vertex, S.card ≤ 3 ∧ PairwiseDistGe M.toCombMap S 5 ∧
          (∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f) ∧
          EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) ∨
      -- (d) Theorems 6 & 7: Connected `≤ 3`-mark subgraph (triangles, all 3-mark paths, `≤ 2` marks)
      (∃ S : Finset M.Vertex, S.card ≤ 3 ∧
        (∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v) ∧
        (∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f)) ∨
      -- (e) §7.4: Connected DAG-tree marks with no outside common neighbors
      (∃ S : Finset M.Vertex,
        (∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v) ∧
        (M.toDigraph hS).IsAcyclic S ∧
        (∀ v : M.Vertex, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
          (M.toDigraph hS).undirAdj s₁ v → (M.toDigraph hS).undirAdj s₂ v → s₁ = s₂) ∧
        (∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f)) )

/-- **Unified Weak-Componentwise Study #125 `ES-QK` Lift
(`planar_marked_regions_weakComps_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D : HoleRotation.Digraph V` (arbitrary digons allowed!),
if EVERY weak component `c : WeakComp D.asym` of `D.asym` satisfies `IsMarkedRegionComponent.{u, v}`
(allowing different weak components to belong to DIFFERENT Study #125 regimes, plus edgeless
digon-only components!), then ALL EIGHT exact `ES-QK` half-bounds hold on `D`! -/
theorem planar_marked_regions_weakComps_asym_es_qk.{u, v}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (hcomps : ∀ c : WeakComp D.asym,
      IsMarkedRegionComponent.{u, v} (induceWeakComp D.asym c)) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  refine es_qk_full_of_asym_two_dicoloring D hsf (isAcyclicColoring_of_weakComps D.asym 2 fun c => ?_)
  rcases hcomps c with hedgeless | ⟨Dart, _, _, M, hconn, hP, hS, e, he, hreg⟩
  · exact ⟨fun _ => 0, isAcyclicColoring_two_of_edgeless (induceWeakComp D.asym c) hedgeless⟩
  · rcases hreg with ⟨htri, hV4, g, hg, hN⟩ |
        ⟨S, hind, err, herr, pos, gap, hadm, hR_upper, h6⟩ |
        ⟨htri, h5, S, hScard, hdist5, hcov, hone⟩ |
        ⟨S, hScard, hS_conn, hdef⟩ |
        ⟨S, hS_conn, hS_ac, hno_com, hdef⟩
    · obtain ⟨⟨col, hcol⟩, _⟩ :=
        planar_triangulation_weighted_matching_vecChi_le_two M hconn hP hS htri hV4 g hg hN
      exact ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩
    · obtain ⟨⟨p, _, hp⟩, _⟩ :=
        planar_ordered_gaps_simultaneous_vecChi_le_two M hconn hP hS S hind herr hR_upper pos gap hadm h6
      exact ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩
    · obtain ⟨⟨p, _, hp⟩, _⟩ :=
        planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two
          M hconn hP hS htri h5 S hScard hdist5 hcov hone
      exact ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩
    · obtain ⟨⟨col, hcol⟩, _⟩ :=
        planar_connected_three_marks_vecChi_le_two M hconn hP hS S hScard hS_conn hdef
      exact ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩
    · obtain ⟨⟨col, hcol, _⟩, _⟩ :=
        planar_dag_tree_marks_vecChi_le_two M hconn hP hS S hS_conn hS_ac hno_com hdef
      exact ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

end WeakComponentwiseESQK

end DATG.Targets.ES.MarkedRegions
