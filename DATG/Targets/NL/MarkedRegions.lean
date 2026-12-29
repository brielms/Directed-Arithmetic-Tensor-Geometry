/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FluxSplitting
import DATG.Core.SignedTransshipment
import DATG.Core.RootedSectors
import Mathlib.Tactic

/-!
# DATG.Targets.NL.MarkedRegions — Multi-Region, Transshipment & Rooted-Sector Neumann–Lara Exports

Public Neumann–Lara (`NL`) target exports built directly on Sovereign Core Engines #38–#40
(`DATG.Core.FluxSplitting`, `DATG.Core.SignedTransshipment`, `DATG.Core.RootedSectors`), exporting
both exact integral `IsAcyclicColoring _ 2` and fractional `HasFracAcyclicCover _ 2`:

1. **Theorem 8 — Weighted Petersen Matching 2-Dicoloring for Sphere Triangulations:**
   - `planar_triangulation_weighted_matching_vecChi_le_two` (`N + N / 3 < 2 * g`),
   - `planar_triangulation_le_four_vecChi_le_two` (`N ≤ 4` general),
   - `planar_triangulation_sepGirth4_le_five_vecChi_le_two` (`N ≤ 5`, separating girth `≥ 4`),
   - `planar_triangulation_sepGirth5_le_seven_vecChi_le_two` (`N ≤ 7`, separating girth `≥ 5`).
2. **Theorem 1 — Ordered Gaps & Unboundedly Many Unbalanced Groups (Simultaneous Precoloring):**
   - `planar_ordered_gaps_simultaneous_vecChi_le_two`,
   - `planar_neutral_clusters_unbounded_unbalanced_vecChi_le_two`,
   - `planar_cluster_tree_unbounded_unbalanced_vecChi_le_two`.
3. **Theorem 2 — Three Separated Marks in 5-Connected Sphere Triangulations (Simultaneous Precoloring):**
   - `planar_sharp_three_separated_marks_simultaneous_vecChi_le_two`,
   - `planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two`.
4. **Theorems 6, 7 & §7.4 — Rooted Marked Triangle, Connected 3-Mark Subgraphs & DAG-Tree Marks:**
   - `planar_rooted_triangle_nonconstant_vecChi_le_two`,
   - `planar_connected_three_marks_vecChi_le_two`,
   - `planar_dag_tree_marks_vecChi_le_two`.
-/

namespace DATG.Targets.NL.MarkedRegions

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.OrientationBalance
open DATG.Core.MapPeriods
open DATG.Core.FluxSplitting
open DATG.Core.SignedTransshipment
open DATG.Core.RootedSectors

section Helpers

variable {V : Type*} [Fintype V]

private lemma fracCover_two_of_acyclic {H : DATG.Core.HoleRotation.Digraph V}
    {col : V → Fin 2} (hcol : H.IsAcyclicColoring 2 col) :
    H.HasFracAcyclicCover 2 := by
  simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
    (H := H) (k := 2) (by omega) hcol

/-- Upgrade a `Bool`-valued simultaneous precoloring witness into both `Bool` and `Fin 2`
universal precoloring extension + `HasFracAcyclicCover 2`. -/
private lemma simultaneous_fin2_of_bool [DecidableEq V] {H : DATG.Core.HoleRotation.Digraph V}
    (S : Finset V) (p : V → Bool)
    (hp : ∀ q : V → Bool, (∀ v : V, v ∉ S → q v = p v) →
      H.IsAcyclicColoring 2 (fun v => if q v then 1 else 0)) :
    (∃ pF : V → Fin 2,
      (∀ q : V → Bool,
        H.IsAcyclicColoring 2 (fun v => if v ∈ S then (if q v then 1 else 0) else pF v)) ∧
      (∀ q : V → Fin 2, (∀ v : V, v ∉ S → q v = pF v) →
        H.IsAcyclicColoring 2 q)) ∧
    H.HasFracAcyclicCover 2 := by
  let pF : V → Fin 2 := fun v => if p v then 1 else 0
  have hfin2 : ∀ q : V → Fin 2, (∀ v : V, v ∉ S → q v = pF v) → H.IsAcyclicColoring 2 q := by
    intro q hqp
    let qB : V → Bool := fun v => decide (q v = 1)
    have hqB_eq : ∀ v : V, (if qB v then (1 : Fin 2) else 0) = q v := fun v => by
      dsimp only [qB]
      have hcases : q v = 0 ∨ q v = 1 := by
        rcases q v with ⟨val, hlt⟩
        interval_cases val
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcases with h | h <;> simp [h]
    have hagree : ∀ v : V, v ∉ S → qB v = p v := fun v hv => by
      dsimp only [qB]
      rw [hqp v hv]
      dsimp only [pF]
      by_cases hpv : p v = true <;> simp [hpv]
    have hcol := hp qB hagree
    have hfun : (fun v => if qB v then (1 : Fin 2) else 0) = q := funext hqB_eq
    rwa [hfun] at hcol
  have hbool : ∀ q : V → Bool,
      H.IsAcyclicColoring 2 (fun v => if v ∈ S then (if q v then 1 else 0) else pF v) :=
    fun q => hfin2 _ (fun v hv => by simp [hv])
  exact ⟨⟨pF, hbool, hfin2⟩, fracCover_two_of_acyclic (hfin2 pF (fun _ _ => rfl))⟩

end Helpers

/-! ## Section 1: Theorem 8 — Weighted Petersen Matching 2-Dicoloring for Sphere Triangulations -/

section TheoremEightTriangulations

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 8 (`planar_triangulation_weighted_matching_vecChi_le_two`):**
On any connected simple planar triangulation `M` on `≥ 4` vertices with `N` transitive faces, if
every separating directed simple circuit has length `≥ g` and `N + N / 3 < 2 * g`, then
`M.toDigraph hS` satisfies both integral `vecChi ≤ 2` (`IsAcyclicColoring _ 2`) and fractional
`vecChiF ≤ 2` (`HasFracAcyclicCover _ 2`). -/
theorem planar_triangulation_weighted_matching_vecChi_le_two
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (g : ℕ)
    (hg : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → g ≤ w.length)
    (hN : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card
      N + N / 3 < 2 * g) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ :=
    planar_triangulation_weighted_matching_two_dicoloring M hconn hP hS htri hV4 g hg hN
  exact ⟨⟨col, hcol⟩, fracCover_two_of_acyclic hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 4` General Simple Sphere Triangulations):** -/
theorem planar_triangulation_le_four_vecChi_le_two
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 4) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ :=
    planar_triangulation_le_four_transitive_two_dicoloring M hconn hP hS htri hV4 hN
  exact ⟨⟨col, hcol⟩, fracCover_two_of_acyclic hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 5` with Separating Directed Girth `≥ 4`):** -/
theorem planar_triangulation_sepGirth4_le_five_vecChi_le_two
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 4 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 5) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ :=
    planar_triangulation_sepGirth4_le_five_transitive_two_dicoloring M hconn hP hS htri hV4 hg4 hN
  exact ⟨⟨col, hcol⟩, fracCover_two_of_acyclic hcol⟩

/-- **Theorem 8 Corollary (`N ≤ 7` with Separating Directed Girth `≥ 5`):** -/
theorem planar_triangulation_sepGirth5_le_seven_vecChi_le_two
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg5 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 5 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 7) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ :=
    planar_triangulation_sepGirth5_le_seven_transitive_two_dicoloring M hconn hP hS htri hV4 hg5 hN
  exact ⟨⟨col, hcol⟩, fracCover_two_of_acyclic hcol⟩

end TheoremEightTriangulations

/-! ## Section 2: Theorem 1 — Ordered Gaps & Unbounded Unbalanced Groups Simultaneous 2-Dicoloring -/

section TheoremOneNL

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 1 Ordered-Gaps Simultaneous 2-Dicoloring (`planar_ordered_gaps_simultaneous_vecChi_le_two`):**
Uses the weaker coloring-only upper bound `∑_{U ∈ X} e U ≤ 2 * walkK w - 6` on simple ordinary
circuits together with `(6)` for admissible `(pos, gap)`: produces ONE fixed coloring off `S`
extending to `IsAcyclicColoring (M.toDigraph hS) 2` for EVERY precoloring of `S`, plus
`HasFracAcyclicCover _ 2`. -/
theorem planar_ordered_gaps_simultaneous_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (hR_upper : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        ∑ U ∈ X, e U ≤ 2 * walkK w - 6)
    (pos gap : M.Vertex → ℕ) (hadm : IsAdmissibleGap M S pos gap)
    (h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, e U) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨p, _, _, _, _, _, _, hq⟩ :=
    ordered_gaps_simultaneous_dicoloring_only M hconn hP (simple_hloop_hnd hS).1 S hind he
      hR_upper pos gap hadm h6
  exact simultaneous_fin2_of_bool S p (fun q hqp => (hq q hqp).2 hS)

/-- **Theorem 1 Neutral-Cluster Unbounded Unbalanced Groups Simultaneous 2-Dicoloring
(`planar_neutral_clusters_unbounded_unbalanced_vecChi_le_two`):** -/
theorem planar_neutral_clusters_unbounded_unbalanced_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S P : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hPG : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (Cs : Finset (Finset (FaceGroup M S)))
    (hdisj : (Cs : Set (Finset (FaceGroup M S))).PairwiseDisjoint id)
    (hcov : Cs.biUnion id = Finset.univ)
    (hneut : ∀ C ∈ Cs, ∑ U ∈ C, e U = 0)
    (h9 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        0 < splitClusterBound e Cs X →
        splitClusterBound e Cs X < walkK w ∧
        splitClusterBound e Cs X ≤ walkQF M S (twoGapReservedSet M S P) w) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨_, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    neutral_cluster_partition_orders_and_dicoloring
      M hconn hP (simple_hloop_hnd hS).1 (simple_hloop_hnd hS).2 S P hind hPG he Cs hdisj hcov hneut h9
  exact simultaneous_fin2_of_bool S p (fun q hqp => (hq q hqp).2 hS)

/-- **Theorem 1 Hierarchical Cluster-Tree Unbounded Unbalanced Groups Simultaneous 2-Dicoloring
(`planar_cluster_tree_unbounded_unbalanced_vecChi_le_two`):**
Combines `cluster_tree_routed_transshipment` with `ordered_gaps_simultaneous_dicoloring_only` to
certify ONE fixed coloring off `S` extending to `IsAcyclicColoring (M.toDigraph hS) 2` for EVERY
precoloring of `S`, plus `HasFracAcyclicCover _ 2`. -/
theorem planar_cluster_tree_unbounded_unbalanced_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S P : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hPG : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (hR_upper : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        ∑ U ∈ X, e U ≤ 2 * walkK w - 6)
    (T : ClusterTree (FaceGroup M S)) (hT : T.IsPartition)
    (rep : Finset (FaceGroup M S) → FaceGroup M S)
    (hrep_sing : ∀ U : FaceGroup M S, rep {U} = U)
    (route : Finset (FaceGroup M S) × Finset (FaceGroup M S) → DualArc M S → ℤ)
    (hroute_div : ∀ ep ∈ clusterTreeEdges T, ∀ U : FaceGroup M S,
      DATG.Core.CutFlow.div (dualTransDigraph M S) (route ep) U =
        (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
        (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0))
    (hcap_cancel : ∀ a : DualArc M S,
      ((clusterTreeEdges T).map fun ep => route ep a).sum -
      ((clusterTreeEdges T).map fun ep => route ep (dualArcRev a)).sum ≤
        (dualArcCap M S P a : ℤ)) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  have h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U :=
    (cluster_tree_routed_transshipment M hconn hPG he.2.2 T hT rep hrep_sing route hroute_div hcap_cancel).2
  exact planar_ordered_gaps_simultaneous_vecChi_le_two M hconn hP hS S hind he hR_upper
    (twoGapPos M) (twoGapAssign M P) (isAdmissibleGap_of_twoGap M hPG) h6

end TheoremOneNL

/-! ## Section 3: Theorem 2 — 5-Connected Sphere Triangulations with Three Separated Marks -/

section TheoremTwoNL

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 2 Sharper Pentagon Simultaneous 2-Dicoloring
(`planar_sharp_three_separated_marks_simultaneous_vecChi_le_two`):** -/
theorem planar_sharp_three_separated_marks_simultaneous_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hnoBadPent : ¬ HasBadChordlessPentagon M S)
    (hnoBadPentRev : ¬ HasBadChordlessPentagon (reorientMap M (fun _ => true)) S) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨_, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    planar_sharp_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri hmin5 hV4 hno4 S hScard hdist5 hcov hnoBadPent hnoBadPentRev
  exact simultaneous_fin2_of_bool S p (fun q hqp => (hq q hqp).2 hS)

/-- **Theorem 2 Five-Connected Simultaneous 2-Dicoloring
(`planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two`):**
On ANY connected simple `5`-connected planar sphere triangulation with at most `3` marks at pairwise
distance `≥ 5` covering all defective faces and satisfying `EveryChordlessMarkPentagonHasOneInteriorSide`:
produces ONE fixed coloring off `S` extending to `IsAcyclicColoring (M.toDigraph hS) 2` for EVERY
precoloring of `S`, together with `HasFracAcyclicCover _ 2`. -/
theorem planar_fiveConn_three_separated_marks_simultaneous_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (h5 : IsFiveConnected M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hone : EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨_, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  exact simultaneous_fin2_of_bool S p (fun q hqp => (hq q hqp).2)

end TheoremTwoNL

/-! ## Section 4: Theorems 6, 7 & §7.4 — Rooted Marked Triangle, Connected 3-Marks & DAG-Tree Marks -/

section TheoremsSixSevenNL

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 6B Rooted Marked Triangle Extension (`planar_rooted_triangle_nonconstant_vecChi_le_two`):**
EVERY nonconstant 2-coloring `cR` on a marked triangle `{a, b, c}` covering all defective faces
extends to an `IsAcyclicColoring (M.toDigraph hS) 2` in which every ordinary common neighbor of the
equal-colored pair receives the opposite color, AND yields `HasFracAcyclicCover _ 2`. -/
theorem planar_rooted_triangle_nonconstant_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (cR : Fin 3 → Fin 2)
    (hnonconst : ¬ (cR 0 = cR 1 ∧ cR 1 = cR 2)) :
    (∃ col : M.Vertex → Fin 2,
      col a = cR 0 ∧ col b = cR 1 ∧ col c = cR 2 ∧
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧
      (∀ (p q : Fin 3) (x : M.Vertex), p ≠ q → cR p = cR q →
        x ∉ ({a, b, c} : Finset M.Vertex) →
        (M.toDigraph hS).undirAdj (![a, b, c] p) x →
        (M.toDigraph hS).undirAdj (![a, b, c] q) x →
        col x ≠ cR p)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hca', hcb', hcc', hcol, hcom⟩ :=
    planar_rooted_triangle_nonconstant_two_dicoloring_extension
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef cR hnonconst
  exact ⟨⟨col, hca', hcb', hcc', hcol, hcom⟩, fracCover_two_of_acyclic hcol⟩

/-- **Theorem 7 Unified Connected 3-Mark Neumann–Lara (`planar_connected_three_marks_vecChi_le_two`):**
In ANY connected simple planar oriented map `M` whose defective faces all meet a connected vertex
subset `S` of size `≤ 3` (covering `≤ 2` marks, marked triangles, and ALL orientations of a 3-mark
path): yields both `IsAcyclicColoring (M.toDigraph hS) 2` and `HasFracAcyclicCover _ 2`. -/
theorem planar_connected_three_marks_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ :=
    planar_connected_three_marks_two_dicoloring M hconn hP hS S hScard hS_conn hdef
  exact ⟨⟨col, hcol⟩, fracCover_two_of_acyclic hcol⟩

/-- **§7.4 DAG-Tree Marks Neumann–Lara (`planar_dag_tree_marks_vecChi_le_two`):**
In ANY connected simple planar oriented map `M` whose defective faces all meet a connected mark set
`S` inducing a DAG (`(M.toDigraph hS).IsAcyclic S`, e.g., any oriented tree of adjacent marks) with
no outside vertex adjacent to two distinct marks of `S`: yields `IsAcyclicColoring _ 2` (constant on
`S`) and `HasFracAcyclicCover _ 2`. -/
theorem planar_dag_tree_marks_vecChi_le_two
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (MarkAdj M.toCombMap S) u v)
    (hS_ac : (M.toDigraph hS).IsAcyclic S)
    (hno_com : ∀ v : M.Vertex, v ∉ S → ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      (M.toDigraph hS).undirAdj s₁ v → (M.toDigraph hS).undirAdj s₂ v → s₁ = s₂)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ s ∈ S, col s = 1) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol, hsame⟩ :=
    planar_dag_tree_marks_no_common_two_dicoloring M hconn hP hS S hS_conn hS_ac hno_com hdef
  exact ⟨⟨col, hcol, hsame⟩, fracCover_two_of_acyclic hcol⟩

end TheoremsSixSevenNL

end DATG.Targets.NL.MarkedRegions
