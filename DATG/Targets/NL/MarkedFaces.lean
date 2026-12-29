/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MapSectors
import Mathlib.Tactic

/-!
# DATG.Targets.NL.MarkedFaces — Planar Marked-Face Neumann–Lara Acyclic 2-Coloring Exports

Public Neumann–Lara (`NL`) target exports built directly on `DATG.Core.MapSectors` and
`DATG.Core.MapPeriods`:

1. **`planar_zero_or_one_mark_vecChi_le_two`:**
   Connected simple planar oriented map with all defective faces (`¬ (3 ∣ faceLoad M f)`) incident
   to `≤ 1` marked vertex: exact integral `IsAcyclicColoring (M.toDigraph hS) 2` (same color on `S`)
   AND fractional `HasFracAcyclicCover (M.toDigraph hS) 2`.
2. **`planar_two_mark_vecChi_le_two` (Theorem I(2)):**
   Unconditional connected simple planar oriented map with all defective faces incident to `≤ 2`
   marked vertices: exact integral `IsAcyclicColoring (M.toDigraph hS) 2` (both marks receiving the
   same color) AND `HasFracAcyclicCover (M.toDigraph hS) 2`.
3. **`planar_two_mark_vecChi_le_two_uncond`:**
   Componentwise unconditional version (NO connectedness hypothesis `M.numComps = 1`): if each
   connected component of `M` has all its defective faces covered by `≤ 2` vertices, then
   `IsAcyclicColoring (M.toDigraph hS) 2` AND `HasFracAcyclicCover (M.toDigraph hS) 2`.
4. **`planar_separated_marks_simultaneous_vecChi_le_two` &
   `planar_dist_three_marks_simultaneous_vecChi_le_two` (Theorem II):**
   For separated mark sets (`3 * t(w) ≤ walkK w` or pairwise undirected graph distance `≥ 3`) with
   at most two unbalanced mod-3 mark groups: produces ONE fixed coloring off `S` extending to an
   exact `IsAcyclicColoring (M.toDigraph hS) 2` for EVERY precoloring `q : M.Vertex → Bool` (and
   every `q : M.Vertex → Fin 2`) of `S`, together with `HasFracAcyclicCover (M.toDigraph hS) 2`.
-/

namespace DATG.Targets.NL.MarkedFaces

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.MapPeriods
open DATG.Core.MapSectors

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Zero- or One-Mark Planar Neumann–Lara Theorem (`planar_zero_or_one_mark_vecChi_le_two`):**
Any connected simple planar oriented combinatorial map whose defective faces (`¬ (3 ∣ faceLoad M f)`)
are all incident to a vertex set `S` of size `≤ 1` satisfies `vecChi ≤ 2` (exact integral
`IsAcyclicColoring _ 2`, constant on `S`) and `vecChiF ≤ 2` (`HasFracAcyclicCover _ 2`). -/
theorem planar_zero_or_one_mark_vecChi_le_two (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 1)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    (∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ u ∈ S, ∀ v ∈ S, col u = col v) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol, hsame⟩ := planar_zero_or_one_mark_two_dicoloring M hconn hP hS S hScard hdef
  have hcov : (M.toDigraph hS).HasFracAcyclicCover (2 : ℝ) := by
    simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := M.toDigraph hS) (k := 2) (by omega) hcol
  exact ⟨⟨col, hcol, hsame⟩, hcov⟩

/-- **Theorem I(2) — Planar Two-Mark Neumann–Lara Theorem (`planar_two_mark_vecChi_le_two`):**
For ANY connected simple planar oriented combinatorial map `M` whose defective faces
(`¬ (3 ∣ faceLoad M f)`) are all incident to a vertex set `S` of size `≤ 2`, the induced oriented
graph `M.toDigraph hS` satisfies both integral `vecChi ≤ 2` (`IsAcyclicColoring _ 2`, with all
marks in `S` receiving the same color) and fractional `vecChiF ≤ 2` (`HasFracAcyclicCover _ 2`). -/
theorem planar_two_mark_vecChi_le_two (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    (∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ ∀ u ∈ S, ∀ v ∈ S, col u = col v) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol, hsame⟩ := planar_two_mark_two_dicoloring M hconn hP hS S hScard hdef
  have hcov : (M.toDigraph hS).HasFracAcyclicCover (2 : ℝ) := by
    simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := M.toDigraph hS) (k := 2) (by omega) hcol
  exact ⟨⟨col, hcol, hsame⟩, hcov⟩

/-- **Componentwise Unconditional Two-Mark Planar Neumann–Lara Theorem
(`planar_two_mark_vecChi_le_two_uncond`):**
For ANY (not necessarily connected!) simple planar oriented combinatorial map `M`, if each
connected component `c : M.Comp` has all its defective faces covered by at most `2` vertices, then
`M.toDigraph hS` has both an exact integral acyclic 2-coloring (`IsAcyclicColoring _ 2`) and
a fractional acyclic 2-cover (`HasFracAcyclicCover _ 2`). -/
theorem planar_two_mark_vecChi_le_two_uncond (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hdef_comp : ∀ c : M.Comp, ∃ S_c : Finset M.Vertex, S_c.card ≤ 2 ∧
      ∀ f : M.Face, faceComp M.toCombMap f = c → ¬ (3 ∣ faceLoad M f) →
        ∃ v ∈ S_c, FaceIncident M.toCombMap v f) :
    (∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨col, hcol⟩ := planar_two_mark_two_dicoloring_uncond M hP hS hdef_comp
  have hcov : (M.toDigraph hS).HasFracAcyclicCover (2 : ℝ) := by
    simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := M.toDigraph hS) (k := 2) (by omega) hcol
  exact ⟨⟨col, hcol⟩, hcov⟩

/-- **Theorem II — Separated Marks Simultaneous Precoloring Neumann–Lara Theorem
(`planar_separated_marks_simultaneous_vecChi_le_two`):**
On any connected simple planar oriented combinatorial map `M` with an independent mark set `S`
satisfying `3 * t(w) ≤ walkK w` on every simple circuit and at most two unbalanced mod-3 mark
groups: there exists ONE fixed coloring `p : M.Vertex → Fin 2` off `S` that extends to an exact
`IsAcyclicColoring (M.toDigraph hS) 2` for EVERY precoloring `q : M.Vertex → Bool` (and every
`q : M.Vertex → Fin 2`) of `S`, and hence `(M.toDigraph hS).HasFracAcyclicCover 2`. -/
theorem planar_separated_marks_simultaneous_vecChi_le_two (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f)
    (hK_ge : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨p, hp⟩ := planar_separated_marks_simultaneous_two_dicoloring
    M hconn hP hS S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  have hp_self : (M.toDigraph hS).IsAcyclicColoring 2 p := hp p (fun _ _ => rfl)
  have hcov : (M.toDigraph hS).HasFracAcyclicCover (2 : ℝ) := by
    simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := M.toDigraph hS) (k := 2) (by omega) hp_self
  refine ⟨⟨p, fun q => hp (fun v => if v ∈ S then (if q v then 1 else 0) else p v)
    (fun v hv => by simp [hv]), hp⟩, hcov⟩

/-- **Theorem II — Graph-Distance `≥ 3` Marks Simultaneous Precoloring Neumann–Lara Theorem
(`planar_dist_three_marks_simultaneous_vecChi_le_two`):**
For any connected simple planar oriented combinatorial map `M` with marks `S` at pairwise
undirected graph distance `≥ 3` (non-adjacent and sharing no common neighbor) and at most two
unbalanced mod-3 mark groups: there exists ONE fixed coloring `p : M.Vertex → Fin 2` off `S`
extending to an exact `IsAcyclicColoring (M.toDigraph hS) 2` for EVERY precoloring
`q : M.Vertex → Bool` (and every `q : M.Vertex → Fin 2`) of `S`, together with
`(M.toDigraph hS).HasFracAcyclicCover 2`. -/
theorem planar_dist_three_marks_simultaneous_vecChi_le_two (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hno_adj : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
      m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
      ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
      ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) :
    (∃ p : M.Vertex → Fin 2,
      (∀ q : M.Vertex → Bool,
        (M.toDigraph hS).IsAcyclicColoring 2
          (fun v => if v ∈ S then (if q v then 1 else 0) else p v)) ∧
      (∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q)) ∧
    (M.toDigraph hS).HasFracAcyclicCover 2 := by
  obtain ⟨p, hp⟩ := planar_dist_three_marks_simultaneous_two_dicoloring
    M hconn hP hS S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  have hp_self : (M.toDigraph hS).IsAcyclicColoring 2 p := hp p (fun _ _ => rfl)
  have hcov : (M.toDigraph hS).HasFracAcyclicCover (2 : ℝ) := by
    simpa using DATG.Core.HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := M.toDigraph hS) (k := 2) (by omega) hp_self
  refine ⟨⟨p, fun q => hp (fun v => if v ∈ S then (if q v then 1 else 0) else p v)
    (fun v hv => by simp [hv]), hp⟩, hcov⟩

end DATG.Targets.NL.MarkedFaces
