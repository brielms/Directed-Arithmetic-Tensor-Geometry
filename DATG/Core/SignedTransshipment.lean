/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.SignedTraversal
import DATG.Core.OrientationBalance
import DATG.Core.MapPeriods
import DATG.Core.CutFlow
import DATG.Core.DirectedConnectivity
import DATG.Core.HoleRotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# DATG.Core.SignedTransshipment — Signed Dual Transshipment, Ordered Gaps & Separated-Mark Sphere Triangulations

Pure, maximum-generality engine for dual star contraction, prescribed even period errors,
reserved-edge realization, ordered-gap acyclic routing, nonnegative two-gap cut capacities,
integral dual transshipment, neutral cluster-tree routing, and three separated marks in
5-connected sphere triangulations:

1. **Section 1 — Dual Star Contraction, Prescribed Even Errors & Reserved-Edge Realization:**
   - Dual contraction of spokes incident with an independent mark set `S` into `FaceGroup M S`,
     contracted load `contractedLoad`, exact ordinary shore-cost identities `3 A = K + e(X)` and
     `3 R = 2 K - e(X)`.
   - Exact reserved-edge realization theorem `exists_ordinary_orientation_with_reserved_iff`
     (necessary and sufficient condition `Q_F(X) + e(X) ≥ 0` on all shores `X`, equivalently on
     all simple ordinary circuits).
2. **Section 2 — Ordered Gaps & Master Ordered-Gap Synthesis:**
   - Admissible mark positions `pos` and ordinary gaps `gap`, marked-circuit cost identity,
     and full equivalence `ordered_gaps_existence_iff`.
   - `ordered_gaps_exact_orders_and_simultaneous_dicoloring`: yields exact 3-way DAG-reversal
     partition, 3 dual strong flips, exact 2-of-3 linear orders, and universal simultaneous
     2-dicoloring (`IsAcyclicColoring (M.toDigraph hS) 2` for every precoloring of `S`).
   - Coloring-only variant `ordered_gaps_simultaneous_dicoloring_only` (dropping `A ≥ 1` on
     ordinary circuits).
3. **Section 3 — Two-Gap Capacities, Integral Dual Transshipment & Neutral Cluster Routing:**
   - Nonnegative step capacity `twoGapStepCap`, exact cut identity `shore_twoGapCutCap_eq_shoreQF`,
     and `exists_integral_dual_transshipment_iff` via `DirectedConnectivity.maxFlow_minCut_integral`.
   - Optimal mod-3 error subset bound, neutral cluster-partition theorem
     `neutral_cluster_partition_orders_and_dicoloring`, hierarchical cluster-tree routing
     `cluster_tree_routed_transshipment`, and exact three-residue-one donor reduction
     `three_residue_one_donor_reduction`.
4. **Section 4 — Sphere Triangulation Geometry & Euler-Formula Donor Selection:**
   - Graph 5-connectivity (`IsFiveConnected`), non-separating short cycles, nonplanarity of `K_5`,
     exact empty-side polygon classification for lengths 3, 4, and 5, chord shore-splitting, and
     `exists_mark_with_two_defective_faces` via Euler's discharging identity `∑ (6 - deg v) = 12`.
5. **Section 5 — Unit-Cost Circuit Classification & Three Separated Marks in 5-Connected Sphere
   Triangulations:**
   - `unit_QF_circuit_isolates_single_defect_mark`: complete case analysis of empty windows of
     lengths 3, 4, and 5 proving that any unit-cost splitting circuit isolates a single mark
     having exactly one defective incident face.
   - `planar_sharp_three_separated_marks_exact_orders_and_dicoloring` and
     `planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring`.
-/

namespace DATG.Core.SignedTransshipment

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.DirectedConnectivity
open DATG.Core.SignedTraversal
open DATG.Core.OrientationBalance
open DATG.Core.MapPeriods
open DATG.Core.CutFlow

/-! ## Section 1: Dual Star Contraction, Prescribed Even Errors & Reserved-Edge Realization -/

section DualStarContraction

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Spoke dual-endpoint adjacency: two faces are linked by a dual spoke edge incident to `S`. -/
def spokeFaceRel (M : OrientedCombMap D) (S : Finset M.Vertex) (f₁ f₂ : M.Face) : Prop :=
  ∃ e : MarkedDarts M S, dSrc M e.1 = f₁ ∧ dDst M e.1 = f₂

/-- Equivalence closure of `spokeFaceRel`, contracting all dual spoke stars into face groups. -/
def faceGroupSetoid (M : OrientedCombMap D) (S : Finset M.Vertex) : Setoid M.Face where
  r := Relation.EqvGen (spokeFaceRel M S)
  iseqv := Relation.EqvGen.is_equivalence _

/-- Contracted dual vertices (face groups) obtained by contracting all spokes incident with `S`. -/
abbrev FaceGroup (M : OrientedCombMap D) (S : Finset M.Vertex) : Type _ :=
  Quotient (faceGroupSetoid M S)

/-- Canonical quotient map from faces of `M` to contracted face groups. -/
def groupOf (M : OrientedCombMap D) (S : Finset M.Vertex) (f : M.Face) : FaceGroup M S :=
  Quotient.mk (faceGroupSetoid M S) f

lemma groupOf_surjective (M : OrientedCombMap D) (S : Finset M.Vertex) :
    Function.Surjective (groupOf M S) :=
  fun q => Quotient.inductionOn q fun f => ⟨f, rfl⟩

lemma groupOf_eq_iff (M : OrientedCombMap D) (S : Finset M.Vertex) {f₁ f₂ : M.Face} :
    groupOf M S f₁ = groupOf M S f₂ ↔ Relation.EqvGen (spokeFaceRel M S) f₁ f₂ :=
  Quotient.eq'

/-- The finset of faces of `M` belonging to contracted group `U`. -/
noncomputable def groupFaces (M : OrientedCombMap D) (S : Finset M.Vertex)
    (U : FaceGroup M S) : Finset M.Face :=
  Finset.univ.filter fun f => groupOf M S f = U

/-- Pullback of a contracted group shore `X` to a face shore of `M`. -/
noncomputable def liftGroupShore (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) : Finset M.Face :=
  Finset.univ.filter fun f => groupOf M S f ∈ X

@[simp]
lemma mem_groupFaces {M : OrientedCombMap D} {S : Finset M.Vertex}
    {U : FaceGroup M S} {f : M.Face} :
    f ∈ groupFaces M S U ↔ groupOf M S f = U := by
  simp [groupFaces]

@[simp]
lemma mem_liftGroupShore {M : OrientedCombMap D} {S : Finset M.Vertex}
    {X : Finset (FaceGroup M S)} {f : M.Face} :
    f ∈ liftGroupShore M S X ↔ groupOf M S f ∈ X := by
  simp [liftGroupShore]

lemma liftGroupShore_nonempty_iff (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) :
    (liftGroupShore M S X).Nonempty ↔ X.Nonempty := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨groupOf M S f, mem_liftGroupShore.mp hf⟩
  · rintro ⟨U, hU⟩
    obtain ⟨f, rfl⟩ := groupOf_surjective M S U
    exact ⟨f, mem_liftGroupShore.mpr hU⟩

lemma liftGroupShore_eq_univ_iff (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) :
    liftGroupShore M S X = Finset.univ ↔ X = Finset.univ := by
  constructor
  · intro h
    ext U; simp only [Finset.mem_univ, iff_true]
    obtain ⟨f, rfl⟩ := groupOf_surjective M S U
    exact mem_liftGroupShore.mp (h ▸ Finset.mem_univ f)
  · intro h; subst h; ext f; simp

lemma groupOf_dSrc_eq_dDst_of_marked (M : OrientedCombMap D) (S : Finset M.Vertex)
    (e : MarkedDarts M S) :
    groupOf M S (dSrc M e.1) = groupOf M S (dDst M e.1) :=
  (groupOf_eq_iff M S).mpr (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)

/-- Both dual endpoints of a spoke incident with `S` are incident to the same mark in `S`. -/
lemma spoke_faces_incident_same_mark (M : OrientedCombMap D) (S : Finset M.Vertex)
    (e : MarkedDarts M S) :
    ∃ m ∈ S, FaceIncident M.toCombMap m (dSrc M e.1) ∧ FaceIncident M.toCombMap m (dDst M e.1) := by
  rcases e.2 with hs | ht
  · refine ⟨M.src e.1, hs, ⟨e.1.1, rfl, rfl⟩, ⟨M.σ⁻¹ e.1.1, ?_, ?_⟩⟩
    · change M.vertOf (M.σ⁻¹ e.1.1) = M.vertOf e.1.1
      exact orbitOf_symm_apply M.σ e.1.1
    · have h1 := M.faceOf_α_σ (M.σ⁻¹ e.1.1)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm
  · refine ⟨M.tgt e.1, ht, ⟨M.σ⁻¹ (M.α e.1.1), ?_, ?_⟩, ⟨M.α e.1.1, rfl, rfl⟩⟩
    · change M.vertOf (M.σ⁻¹ (M.α e.1.1)) = M.vertOf (M.α e.1.1)
      exact orbitOf_symm_apply M.σ (M.α e.1.1)
    · have h1 := M.faceOf_α_σ (M.σ⁻¹ (M.α e.1.1))
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, M.α_invol] at h1
      exact h1.symm

/-- Every two faces incident with the same mark `m ∈ S` lie in the same contracted `FaceGroup`. -/
lemma groupOf_eq_of_faceIncident_mark (M : OrientedCombMap D) (S : Finset M.Vertex)
    {m : M.Vertex} (hm : m ∈ S) {f₁ f₂ : M.Face}
    (h1 : FaceIncident M.toCombMap m f₁) (h2 : FaceIncident M.toCombMap m f₂) :
    groupOf M S f₁ = groupOf M S f₂ := by
  obtain ⟨d₁, hv₁, hf₁⟩ := h1
  obtain ⟨d₂, hv₂, hf₂⟩ := h2
  have hstep : ∀ d : D, M.vertOf d = m → groupOf M S (M.faceOf d) = groupOf M S (M.faceOf (M.σ d)) := by
    intro d hd
    let d' := M.σ d
    have hd'v : M.vertOf d' = m := (M.vertOf_σ d).trans hd
    have hface : M.faceOf (M.α d') = M.faceOf d := M.faceOf_α_σ d
    cases hdir : M.dir d'
    · have hα : M.dir (M.α d') = true := by rw [M.dir_α, hdir]; rfl
      let e : M.FwdDarts := ⟨M.α d', hα⟩
      have ht : M.tgt e ∈ S := by
        simpa [OrientedCombMap.tgt, e, M.α_invol, hd'v] using hm
      have h := groupOf_dSrc_eq_dDst_of_marked M S ⟨e, Or.inr ht⟩
      simpa [dSrc, dDst, e, M.α_invol, hface] using h
    · let e : M.FwdDarts := ⟨d', hdir⟩
      have hs : M.src e ∈ S := by simpa [OrientedCombMap.src, e, hd'v] using hm
      have h := groupOf_dSrc_eq_dDst_of_marked M S ⟨e, Or.inl hs⟩
      simpa [dSrc, dDst, e, hface] using h.symm
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp (orbitOf_eq_iff.mp (hv₁.trans hv₂.symm))
  rw [← hf₁, ← hf₂, ← hk]
  clear hf₁ hf₂ hk hv₂ f₁ f₂ d₂
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hvk : M.vertOf ((M.σ ^ k) d₁) = m := by
      have : M.σ.SameCycle d₁ ((M.σ ^ k) d₁) := (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨k, rfl⟩
      exact (orbitOf_eq_iff.mpr this.symm).trans hv₁
    exact ih.trans (hstep _ hvk)

/-- Dual source in the contracted multigraph `L` for an ordinary edge `e : UnmarkedDarts M S`. -/
def dSrcL (M : OrientedCombMap D) (S : Finset M.Vertex) (e : UnmarkedDarts M S) : FaceGroup M S :=
  groupOf M S (dSrc M e.1)

/-- Dual target in the contracted multigraph `L` for an ordinary edge `e : UnmarkedDarts M S`. -/
def dDstL (M : OrientedCombMap D) (S : Finset M.Vertex) (e : UnmarkedDarts M S) : FaceGroup M S :=
  groupOf M S (dDst M e.1)

/-- Contracted load `b_U := |δ_L⁺(U)| + 2 |δ_L⁻(U)|` on the ordinary dual multigraph `L`. -/
noncomputable def contractedLoad (M : OrientedCombMap D) (S : Finset M.Vertex)
    (U : FaceGroup M S) : ℕ :=
  oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => false) U +
  2 * oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => true) U

/-- Total contracted load equals `3 * |E(L)|`. -/
theorem sum_contractedLoad (M : OrientedCombMap D) (S : Finset M.Vertex) :
    ∑ U : FaceGroup M S, contractedLoad M S U = 3 * Fintype.card (UnmarkedDarts M S) := by
  simp_rw [contractedLoad, Finset.sum_add_distrib, ← Finset.mul_sum, sum_oriOutDeg]
  omega

/-- Exact group-load identity: `∑_{f ∈ U} d_f = b_U + 3 * (#spokes internal to U)`. -/
theorem sum_faceLoad_groupFaces_eq (M : OrientedCombMap D) (S : Finset M.Vertex)
    (U : FaceGroup M S) :
    ∑ f ∈ groupFaces M S U, faceLoad M f =
      contractedLoad M S U +
      3 * internalCount (fun e : MarkedDarts M S => dSrc M e.1)
            (fun e : MarkedDarts M S => dDst M e.1) (groupFaces M S U) := by
  let uM : MarkedDarts M S → M.Face := fun e => dSrc M e.1
  let vM : MarkedDarts M S → M.Face := fun e => dDst M e.1
  have hM_same : ∀ e : MarkedDarts M S,
      uM e ∈ groupFaces M S U ↔ vM e ∈ groupFaces M S U := fun e => by
    simp only [mem_groupFaces, uM, vM, groupOf_dSrc_eq_dDst_of_marked M S e]
  have hsplit_dir : ∀ (b : Bool),
      ∑ f ∈ groupFaces M S U, oriOutDeg (dSrc M) (dDst M) (fun _ => b) f =
        oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => b) U +
        internalCount uM vM (groupFaces M S U) := by
    intro b
    rw [sum_oriOutDeg_subset]
    have hdisj : Disjoint
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S)
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.elim h1.1 h1.2
    have hunion :
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S) ∪
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S) =
        (Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hL :
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S).card =
        oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => b) U := by
      unfold oriOutDeg
      refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
          have hs := mem_groupFaces.mp (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases b <;> simpa [oriSrc, dSrcL, dDstL] using hs)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          have hs := (Finset.mem_filter.mp he).2
          refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.2⟩, rfl⟩
          rw [mem_groupFaces]; cases b <;> simpa [oriSrc, dSrcL, dDstL] using hs)
    have hM :
        ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) (fun _ => b) e ∈ groupFaces M S U).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S).card =
        internalCount uM vM (groupFaces M S U) := by
      unfold internalCount internalEdges
      refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
          have hs := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases b
          · simp only [oriSrc, Bool.false_eq_true, ↓reduceIte] at hs
            exact ⟨hs, (hM_same ⟨e, h2⟩).mp hs⟩
          · simp only [oriSrc, ↓reduceIte] at hs
            exact ⟨(hM_same ⟨e, h2⟩).mpr hs, hs⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hu, hv⟩
          refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.2⟩, rfl⟩
          cases b <;> simp [oriSrc, uM, vM, hu, hv])
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hL, hM]
  simp_rw [faceLoad_eq_oriOutDeg, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsplit_dir false, hsplit_dir true, contractedLoad]
  dsimp only [uM, vM]
  omega

/-- Contracted load preserves face-load residues modulo `3`:
`b_U ≡ ∑_{f ∈ U} faceLoad M f (mod 3)`. -/
theorem contractedLoad_mod_three (M : OrientedCombMap D) (S : Finset M.Vertex)
    (U : FaceGroup M S) :
    (contractedLoad M S U : ZMod 3) = ∑ f ∈ groupFaces M S U, (faceLoad M f : ZMod 3) := by
  have h := congrArg (Nat.cast (R := ZMod 3)) (sum_faceLoad_groupFaces_eq M S U)
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at h
  exact h.symm

/-- Outgoing ordinary dual arcs of a group shore `X`. -/
noncomputable def dualOutL (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) : Finset (UnmarkedDarts M S) :=
  Finset.univ.filter fun e => dSrcL M S e ∈ X ∧ dDstL M S e ∉ X

/-- Incoming ordinary dual arcs of a group shore `X`. -/
noncomputable def dualInL (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) : Finset (UnmarkedDarts M S) :=
  Finset.univ.filter fun e => dSrcL M S e ∉ X ∧ dDstL M S e ∈ X

/-- Contracted shore `k_L(X) := |δ_L⁺(X)| + 2 |δ_L⁻(X)| = ∑_{U ∈ X} b_U - 3 i_L(X)`. -/
noncomputable def shoreKL (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) : ℕ :=
  (dualOutL M S X).card + 2 * (dualInL M S X).card

lemma sum_contractedLoad_eq_three_internal_add_shoreKL (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) :
    ∑ U ∈ X, contractedLoad M S U =
      3 * internalCount (dSrcL M S) (dDstL M S) X + shoreKL M S X := by
  have hF : ∑ U ∈ X, oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => false) U =
      internalCount (dSrcL M S) (dDstL M S) X + (dualOutL M S X).card := by
    rw [sum_oriOutDeg_subset]
    unfold internalCount internalEdges dualOutL
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        oriSrc, Bool.false_eq_true, ↓reduceIte]; tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hT : ∑ U ∈ X, oriOutDeg (dSrcL M S) (dDstL M S) (fun _ => true) U =
      internalCount (dSrcL M S) (dDstL M S) X + (dualInL M S X).card := by
    rw [sum_oriOutDeg_subset]
    unfold internalCount internalEdges dualInL
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        oriSrc, ↓reduceIte]; tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  simp_rw [contractedLoad, Finset.sum_add_distrib, ← Finset.mul_sum, hF, hT, shoreKL]
  omega

/-- Every lifted group shore has `markedDualHalfCut = 0` and exact `dualOut`/`dualIn` match with `L`. -/
lemma liftGroupShore_dualOut_dualIn (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset (FaceGroup M S)) :
    (∀ e : M.FwdDarts, e ∈ M.dualOutDarts (liftGroupShore M S X) → M.src e ∉ S ∧ M.tgt e ∉ S) ∧
    (∀ e : M.FwdDarts, e ∈ M.dualInDarts (liftGroupShore M S X) → M.src e ∉ S ∧ M.tgt e ∉ S) ∧
    (M.dualOutDarts (liftGroupShore M S X)).card = (dualOutL M S X).card ∧
    (M.dualInDarts (liftGroupShore M S X)).card = (dualInL M S X).card ∧
    markedDualHalfCut M S (liftGroupShore M S X) = 0 := by
  have hnoM : ∀ e : MarkedDarts M S,
      (M.faceOf e.1.1 ∈ liftGroupShore M S X ↔ M.faceOf (M.α e.1.1) ∈ liftGroupShore M S X) := by
    intro e
    simp only [mem_liftGroupShore]
    have h := groupOf_dSrc_eq_dDst_of_marked M S e
    exact by rw [show M.faceOf e.1.1 = dSrc M e.1 from rfl,
      show M.faceOf (M.α e.1.1) = dDst M e.1 from rfl, h]
  have hout_ord : ∀ e : M.FwdDarts, e ∈ M.dualOutDarts (liftGroupShore M S X) → M.src e ∉ S ∧ M.tgt e ∉ S := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
    constructor <;> intro hS
    · exact h2 ((hnoM ⟨e, Or.inl hS⟩).mp h1)
    · exact h2 ((hnoM ⟨e, Or.inr hS⟩).mp h1)
  have hin_ord : ∀ e : M.FwdDarts, e ∈ M.dualInDarts (liftGroupShore M S X) → M.src e ∉ S ∧ M.tgt e ∉ S := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
    constructor <;> intro hS
    · exact h1 ((hnoM ⟨e, Or.inl hS⟩).mpr h2)
    · exact h1 ((hnoM ⟨e, Or.inr hS⟩).mpr h2)
  refine ⟨hout_ord, hin_ord, ?_, ?_, ?_⟩
  · refine Finset.card_bij (fun e he => ⟨e, hout_ord e he⟩)
      (fun e he => by
        rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_liftGroupShore.mp h1,
          fun h => h2 (mem_liftGroupShore.mpr h)⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e he => by
        rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_liftGroupShore.mpr h1,
          fun h => h2 (mem_liftGroupShore.mp h)⟩, rfl⟩)
  · refine Finset.card_bij (fun e he => ⟨e, hin_ord e he⟩)
      (fun e he => by
        rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => h1 (mem_liftGroupShore.mpr h), mem_liftGroupShore.mp h2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e he => by
        rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => h1 (mem_liftGroupShore.mp h), mem_liftGroupShore.mpr h2⟩, rfl⟩)
  · unfold markedDualHalfCut
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ ⟨h1, h2⟩
    cases hc : markedSourceBit M S e
    · simp only [oriSrc, oriDst, hc, Bool.false_eq_true, ↓reduceIte, dSrc, dDst] at h1 h2
      exact h2 ((hnoM e).mp h1)
    · simp only [oriSrc, oriDst, hc, ↓reduceIte, dSrc, dDst] at h1 h2
      exact h2 ((hnoM e).mpr h1)

/-- Combine `markedSourceBit M S` on spokes with an ordinary dual orientation `dirL` on
`UnmarkedDarts M S` into a full dual orientation of `M`. -/
noncomputable def combineMarkOrd (M : OrientedCombMap D) (S : Finset M.Vertex)
    (dirL : UnmarkedDarts M S → Bool) (e : M.FwdDarts) : Bool :=
  if h : M.src e ∈ S ∨ M.tgt e ∈ S then markedSourceBit M S ⟨e, h⟩
  else dirL ⟨e, fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩

lemma combineMarkOrd_marked (M : OrientedCombMap D) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (dirL : UnmarkedDarts M S → Bool) (e : M.FwdDarts) :
    (M.src e ∈ S → combineMarkOrd M S dirL e = false) ∧
    (M.tgt e ∈ S → combineMarkOrd M S dirL e = true) := by
  constructor
  · intro hs
    have hnt : M.tgt e ∉ S := fun ht => hind e ⟨hs, ht⟩
    simp [combineMarkOrd, hs, markedSourceBit, hnt]
  · intro ht
    simp [combineMarkOrd, ht, markedSourceBit]

lemma combineMarkOrd_unmarked (M : OrientedCombMap D) (S : Finset M.Vertex)
    (dirL : UnmarkedDarts M S → Bool) (e : UnmarkedDarts M S) :
    combineMarkOrd M S dirL e.1 = dirL e := by
  have hnot : ¬ (M.src e.1 ∈ S ∨ M.tgt e.1 ∈ S) := fun h => h.elim e.2.1 e.2.2
  simp [combineMarkOrd, hnot]

/-- Every simple ordinary circuit (avoiding `S`) corresponds to a proper nonempty contracted group
shore `X : Finset (FaceGroup M S)` whose pullback `liftGroupShore M S X` is its exact dual shore! -/
theorem simple_ordinary_circuit_group_shore (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (S : Finset M.Vertex)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w)
    (hord : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) :
    ∃ X : Finset (FaceGroup M S),
      X.Nonempty ∧ X ≠ Finset.univ ∧
      let U := liftGroupShore M S X
      (∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U) ∧
      (∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U) ∧
      (walkK w = (shoreKL M S X : ℤ)) ∧
      (∀ dirL : UnmarkedDarts M S → Bool,
        walkA (combineMarkOrd M S dirL) w =
          (∑ G ∈ X, (oriOutDeg (dSrcL M S) (dDstL M S) dirL G : ℤ)) -
          (internalCount (dSrcL M S) (dDstL M S) X : ℤ) ∧
        walkR (combineMarkOrd M S dirL) w =
          (∑ G ∈ X, ((contractedLoad M S G : ℤ) -
            (oriOutDeg (dSrcL M S) (dDstL M S) dirL G : ℤ))) -
          2 * (internalCount (dSrcL M S) (dDstL M S) X : ℤ)) := by
  obtain ⟨U₀, hU₀ne, hU₀nu, hmf, hmt, hK, _, hAR, hfib⟩ :=
    exists_shore_of_simple_circuit M hconn hP hsc
  have hinv : ∀ f₁ f₂ : M.Face, groupOf M S f₁ = groupOf M S f₂ → (f₁ ∈ U₀ ↔ f₂ ∈ U₀) := by
    intro f₁ f₂ heq
    have hrel := (groupOf_eq_iff M S).mp heq
    clear heq
    induction hrel with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      obtain ⟨m, hmS, hinc1, hinc2⟩ := spoke_faces_incident_same_mark M S e
      exact hfib m (fun hm => hord m hm hmS) _ _ hinc1 hinc2
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let X : Finset (FaceGroup M S) := U₀.image (groupOf M S)
  have hU₀_eq : U₀ = liftGroupShore M S X := by
    ext f
    simp only [mem_liftGroupShore, X, Finset.mem_image]
    exact ⟨fun hf => ⟨f, hf, rfl⟩, fun ⟨f', hf', heq⟩ => (hinv f' f heq).mp hf'⟩
  have hXne : X.Nonempty := (liftGroupShore_nonempty_iff M S X).mp (hU₀_eq ▸ hU₀ne)
  have hXnu : X ≠ Finset.univ := fun h => hU₀nu (hU₀_eq.trans ((liftGroupShore_eq_univ_iff M S X).mpr h))
  rw [hU₀_eq] at hmf hmt hK hAR
  have hK_eq : walkK w = (shoreKL M S X : ℤ) := by
    have h1 := sum_faceLoad_eq_three_internal_add_cut M (liftGroupShore M S X)
    have h2 := liftGroupShore_dualOut_dualIn M S X
    have hsumZ : (∑ f ∈ liftGroupShore M S X, (faceLoad M f : ℤ)) =
        3 * (internalCount (dSrc M) (dDst M) (liftGroupShore M S X) : ℤ) +
        ((M.dualOutDarts (liftGroupShore M S X)).card : ℤ) +
        2 * ((M.dualInDarts (liftGroupShore M S X)).card : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast h1
    rw [hK, hsumZ, h2.2.2.1, h2.2.2.2.1]
    unfold shoreKL; push_cast; omega
  refine ⟨X, hXne, hXnu, hmf, hmt, hK_eq, fun dirL => ?_⟩
  let c := combineMarkOrd M S dirL
  have hA_eq : walkA c w =
      (∑ G ∈ X, (oriOutDeg (dSrcL M S) (dDstL M S) dirL G : ℤ)) -
      (internalCount (dSrcL M S) (dDstL M S) X : ℤ) := by
    rw [(hAR c).1]
    let U := liftGroupShore M S X
    have hsum_out := sum_oriOutDeg_eq_internal_add_out M c U
    have hsum_outL : ∑ G ∈ X, oriOutDeg (dSrcL M S) (dDstL M S) dirL G =
        internalCount (dSrcL M S) (dDstL M S) X +
        (Finset.univ.filter fun e : UnmarkedDarts M S =>
          oriSrc (dSrcL M S) (dDstL M S) dirL e ∈ X ∧
          oriDst (dSrcL M S) (dDstL M S) dirL e ∉ X).card := by
      rw [sum_oriOutDeg_subset]
      unfold internalCount internalEdges
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : dirL e <;> simp [oriSrc, oriDst, h] <;> tauto
      · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
          cases h : dirL e <;> simp [oriSrc, oriDst, h] at h2 <;> tauto
    have hcross_eq :
        (Finset.univ.filter fun e : M.FwdDarts =>
          oriSrc (dSrc M) (dDst M) c e ∈ U ∧ oriDst (dSrc M) (dDst M) c e ∉ U).card =
        (Finset.univ.filter fun e : UnmarkedDarts M S =>
          oriSrc (dSrcL M S) (dDstL M S) dirL e ∈ X ∧
          oriDst (dSrcL M S) (dDstL M S) dirL e ∉ X).card := by
      have hno_marked : ∀ e : M.FwdDarts,
          oriSrc (dSrc M) (dDst M) c e ∈ U → oriDst (dSrc M) (dDst M) c e ∉ U →
          M.src e ∉ S ∧ M.tgt e ∉ S := by
        intro e hs ht
        have hcr : e ∈ M.dualOutDarts U ∨ e ∈ M.dualInDarts U := by
          cases hc : c e
          · left; simp only [oriSrc, oriDst, hc, Bool.false_eq_true, ↓reduceIte, dSrc, dDst] at hs ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩
          · right; simp only [oriSrc, oriDst, hc, ↓reduceIte, dSrc, dDst] at hs ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hs⟩
        rcases hcr with ho | hi
        · exact (liftGroupShore_dualOut_dualIn M S X).1 e ho
        · exact (liftGroupShore_dualOut_dualIn M S X).2.1 e hi
      refine Finset.card_bij (fun e he => ⟨e, hno_marked e (Finset.mem_filter.mp he).2.1
          (Finset.mem_filter.mp he).2.2⟩)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hs, ht⟩
          have hord_e := hno_marked e hs ht
          have hce : c e = dirL ⟨e, hord_e⟩ := combineMarkOrd_unmarked M S dirL ⟨e, hord_e⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · cases hd : dirL ⟨e, hord_e⟩ <;>
              simp only [oriSrc, hce, hd, Bool.false_eq_true, ↓reduceIte, dSrcL, dDstL, U,
                mem_liftGroupShore] at hs ⊢ <;> exact hs
          · cases hd : dirL ⟨e, hord_e⟩ <;>
              simp only [oriDst, hce, hd, Bool.false_eq_true, ↓reduceIte, dSrcL, dDstL, U,
                mem_liftGroupShore] at ht ⊢ <;> exact ht)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hs, ht⟩
          have hce : c e.1 = dirL e := combineMarkOrd_unmarked M S dirL e
          refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · cases hd : dirL e <;>
              simp only [oriSrc, hce, hd, Bool.false_eq_true, ↓reduceIte, dSrcL, dDstL, U,
                mem_liftGroupShore] at hs ⊢ <;> exact hs
          · cases hd : dirL e <;>
              simp only [oriDst, hce, hd, Bool.false_eq_true, ↓reduceIte, dSrcL, dDstL, U,
                mem_liftGroupShore] at ht ⊢ <;> exact ht)
    have hZ1 : (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) =
        (internalCount (dSrc M) (dDst M) U : ℤ) +
        ((Finset.univ.filter fun e : M.FwdDarts =>
          oriSrc (dSrc M) (dDst M) c e ∈ U ∧ oriDst (dSrc M) (dDst M) c e ∉ U).card : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum_out
    have hZ2 : (∑ G ∈ X, (oriOutDeg (dSrcL M S) (dDstL M S) dirL G : ℤ)) =
        (internalCount (dSrcL M S) (dDstL M S) X : ℤ) +
        ((Finset.univ.filter fun e : UnmarkedDarts M S =>
          oriSrc (dSrcL M S) (dDstL M S) dirL e ∈ X ∧
          oriDst (dSrcL M S) (dDstL M S) dirL e ∉ X).card : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum_outL
    rw [hZ1, hZ2, hcross_eq]
    dsimp only [U, c] at *
    omega
  refine ⟨hA_eq, ?_⟩
  have hKR := walkK_eq_add c w
  have hb := sum_contractedLoad_eq_three_internal_add_shoreKL M S X
  have hbZ : (∑ G ∈ X, (contractedLoad M S G : ℤ)) =
      3 * (internalCount (dSrcL M S) (dDstL M S) X : ℤ) + (shoreKL M S X : ℤ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hb
  rw [Finset.sum_sub_distrib]
  dsimp only [c] at *
  omega

/-- Prescribed even integer error vector `e : FaceGroup M S → ℤ` satisfying `(2)`:
`e_U ≡ -b_U (mod 3)`, `2 ∣ e_U`, and `∑_U e_U = 0`. -/
def IsValidErrorVector (M : OrientedCombMap D) (S : Finset M.Vertex)
    (e : FaceGroup M S → ℤ) : Prop :=
  (∀ U : FaceGroup M S, (3 : ℤ) ∣ ((contractedLoad M S U : ℤ) + e U)) ∧
  (∀ U : FaceGroup M S, Even (e U)) ∧
  (∑ U : FaceGroup M S, e U = 0)

/-- Target integer outdegree demand `a_U := (b_U + e_U) / 3` on `L`. -/
noncomputable def demandOfError (M : OrientedCombMap D) (S : Finset M.Vertex)
    (e : FaceGroup M S → ℤ) (U : FaceGroup M S) : ℤ :=
  ((contractedLoad M S U : ℤ) + e U) / 3

lemma three_mul_demandOfError {M : OrientedCombMap D} {S : Finset M.Vertex}
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e) (U : FaceGroup M S) :
    3 * demandOfError M S e U = (contractedLoad M S U : ℤ) + e U := by
  unfold demandOfError
  exact Int.mul_ediv_cancel' (he.1 U)

lemma sum_demandOfError {M : OrientedCombMap D} {S : Finset M.Vertex}
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e) :
    ∑ U : FaceGroup M S, demandOfError M S e U = (Fintype.card (UnmarkedDarts M S) : ℤ) := by
  have h3 : 3 * ∑ U : FaceGroup M S, demandOfError M S e U =
      3 * (Fintype.card (UnmarkedDarts M S) : ℤ) := by
    rw [Finset.mul_sum]
    have hcongr : ∑ U : FaceGroup M S, 3 * demandOfError M S e U =
        ∑ U : FaceGroup M S, ((contractedLoad M S U : ℤ) + e U) :=
      Finset.sum_congr rfl fun U _ => three_mul_demandOfError he U
    rw [hcongr, Finset.sum_add_distrib, he.2.2, add_zero]
    rw [← Nat.cast_sum, sum_contractedLoad M S]
    push_cast; rfl
  omega

/-- **Exact Ordinary Shore Identities `(3)`:**
When `dirL` realizes `demandOfError M S e`, every simple ordinary circuit `w` with left group-shore
`X` satisfies `3 * walkA = walkK + e(X)` and `3 * walkR = 2 * walkK - e(X)` (hence `Even (walkR)`). -/
theorem ordinary_circuit_exact_AR_identities (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (S : Finset M.Vertex) {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    {dirL : UnmarkedDarts M S → Bool}
    (hdir : ∀ U : FaceGroup M S,
      (oriOutDeg (dSrcL M S) (dDstL M S) dirL U : ℤ) = demandOfError M S e U)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w)
    (hord : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) :
    ∃ X : Finset (FaceGroup M S),
      X.Nonempty ∧ X ≠ Finset.univ ∧
      (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
        M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) ∧
      (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
        M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) ∧
      walkK w = (shoreKL M S X : ℤ) ∧
      3 * walkA (combineMarkOrd M S dirL) w = walkK w + ∑ U ∈ X, e U ∧
      3 * walkR (combineMarkOrd M S dirL) w = 2 * walkK w - ∑ U ∈ X, e U ∧
      Even (walkR (combineMarkOrd M S dirL) w) := by
  obtain ⟨X, hXne, hXnu, hmf, hmt, hK, hAR⟩ :=
    simple_ordinary_circuit_group_shore M hconn hP S hsc hord
  obtain ⟨hA, _⟩ := hAR dirL
  have h3a : 3 * ∑ U ∈ X, (oriOutDeg (dSrcL M S) (dDstL M S) dirL U : ℤ) =
      (∑ U ∈ X, (contractedLoad M S U : ℤ)) + ∑ U ∈ X, e U := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [hdir U, three_mul_demandOfError he U]
  have hb := sum_contractedLoad_eq_three_internal_add_shoreKL M S X
  have hbZ : (∑ U ∈ X, (contractedLoad M S U : ℤ)) =
      3 * (internalCount (dSrcL M S) (dDstL M S) X : ℤ) + (shoreKL M S X : ℤ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hb
  have h3A : 3 * walkA (combineMarkOrd M S dirL) w = walkK w + ∑ U ∈ X, e U := by
    omega
  have hKR := walkK_eq_add (combineMarkOrd M S dirL) w
  have h3R : 3 * walkR (combineMarkOrd M S dirL) w = 2 * walkK w - ∑ U ∈ X, e U := by
    omega
  have hev_sum : ∀ s : Finset (FaceGroup M S), Even (∑ U ∈ s, e U) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (he.2.1 a).add ih
  have hev_R : Even (walkR (combineMarkOrd M S dirL) w) := by
    obtain ⟨k, hk⟩ := hev_sum X
    refine ⟨walkK w - k - walkR (combineMarkOrd M S dirL) w, ?_⟩
    omega
  exact ⟨X, hXne, hXnu, hmf, hmt, hK, h3A, h3R, hev_R⟩

/-- Number of reserved ordinary edges in `F` entering a group shore `X` (`B_F(X)`). -/
noncomputable def reservedIncomingCount (M : OrientedCombMap D) (S : Finset M.Vertex)
    (F : Finset (UnmarkedDarts M S)) (X : Finset (FaceGroup M S)) : ℕ :=
  (F.filter fun e => dSrcL M S e ∉ X ∧ dDstL M S e ∈ X).card

/-- Reserved-edge shore capacity `Q_F(X) := k_L(X) - 3 * B_F(X)` in `ℤ`. -/
noncomputable def shoreQF (M : OrientedCombMap D) (S : Finset M.Vertex)
    (F : Finset (UnmarkedDarts M S)) (X : Finset (FaceGroup M S)) : ℤ :=
  (shoreKL M S X : ℤ) - 3 * (reservedIncomingCount M S F X : ℤ)

/-- Backward `F`-step count `B_F(w)` along a signed walk `w` in `M`. -/
noncomputable def walkBF (M : OrientedCombMap D) (S : Finset M.Vertex)
    (F : Finset (UnmarkedDarts M S)) (w : List (M.FwdDarts × Bool)) : ℕ :=
  (w.filter fun s =>
    decide (s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S, ⟨s.1, h⟩ ∈ F)).length

/-- Walk capacity `Q_F(w) := walkK w - 3 * B_F(w)` in `ℤ`. -/
noncomputable def walkQF (M : OrientedCombMap D) (S : Finset M.Vertex)
    (F : Finset (UnmarkedDarts M S)) (w : List (M.FwdDarts × Bool)) : ℤ :=
  walkK w - 3 * (walkBF M S F w : ℤ)

/-- On any simple ordinary circuit `w` with left group-shore `X`, `walkQF = shoreQF X`. -/
lemma walkQF_eq_shoreQF (M : OrientedCombMap D) (S : Finset M.Vertex)
    (F : Finset (UnmarkedDarts M S))
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w)
    {X : Finset (FaceGroup M S)}
    (hmt : ∀ e : M.FwdDarts, (e, true) ∈ w ↔
      M.faceOf e.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α e.1) ∈ liftGroupShore M S X)
    (hK : walkK w = (shoreKL M S X : ℤ)) :
    walkQF M S F w = shoreQF M S F X := by
  have hBF : walkBF M S F w = reservedIncomingCount M S F X := by
    unfold walkBF reservedIncomingCount
    let p : M.FwdDarts × Bool → Bool := fun s =>
      decide (s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S, ⟨s.1, h⟩ ∈ F)
    have hnd : ((w.filter p).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.filter_sublist.map Prod.fst) hsc.2.2.2
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
    have hord_mem : ∀ e ∈ ((w.filter p).map Prod.fst).toFinset, M.src e ∉ S ∧ M.tgt e ∉ S := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact (of_decide_eq_true (List.mem_filter.mp hs).2).2.choose
    refine Finset.card_bij (fun e he => ⟨e, hord_mem e he⟩) (fun e he => ?_)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun e he => ?_)
    · simp only [Finset.mem_filter]
      have hm := List.mem_toFinset.mp he
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
      have hsw := (List.mem_filter.mp hs).1
      have hp := of_decide_eq_true (List.mem_filter.mp hs).2
      have hsb : s = (e, true) := Prod.ext hse hp.1
      have htr := (hmt e).mp (hsb ▸ hsw)
      simp only [mem_liftGroupShore] at htr
      have hFmem : (⟨e, hord_mem e he⟩ : UnmarkedDarts M S) ∈ F := by
        have : (⟨e, hord_mem e he⟩ : UnmarkedDarts M S) = ⟨s.1, hp.2.choose⟩ := Subtype.ext hse.symm
        exact this ▸ hp.2.choose_spec
      exact ⟨hFmem, htr.1, htr.2⟩
    · rcases Finset.mem_filter.mp he with ⟨heF, hns, hd⟩
      refine ⟨e.1, ?_, Subtype.ext rfl⟩
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e.1, true), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
      · exact (hmt e.1).mpr ⟨fun h => hns (mem_liftGroupShore.mp h), mem_liftGroupShore.mpr hd⟩
      · exact decide_eq_true ⟨rfl, e.2, heF⟩
  unfold walkQF shoreQF
  rw [hK, hBF]

/-- **Exact Reserved-Edge Realization Theorem `(6)` (`exists_ordinary_orientation_with_reserved_iff`):**
For any prescribed valid even error vector `e` and any reserved set `F ⊆ UnmarkedDarts M S`,
there exists an ordinary dual orientation `dirL` realizing `demandOfError M S e` with
`∀ ed ∈ F, dirL ed = true` IF AND ONLY IF `0 ≤ shoreQF M S F X + ∑ U ∈ X, e U` holds on EVERY
contracted shore `X : Finset (FaceGroup M S)` (without assuming nonnegativity of demands in advance). -/
theorem exists_ordinary_orientation_with_reserved_iff (M : OrientedCombMap D) (S : Finset M.Vertex)
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (F : Finset (UnmarkedDarts M S)) :
    (∃ dirL : UnmarkedDarts M S → Bool,
      (∀ ed ∈ F, dirL ed = true) ∧
      (∀ U : FaceGroup M S,
        (oriOutDeg (dSrcL M S) (dDstL M S) dirL U : ℤ) = demandOfError M S e U)) ↔
    (∀ X : Finset (FaceGroup M S), 0 ≤ shoreQF M S F X + ∑ U ∈ X, e U) := by
  let Free := {ed : UnmarkedDarts M S // ed ∉ F}
  let uFr : Free → FaceGroup M S := fun ed => dSrcL M S ed.1
  let vFr : Free → FaceGroup M S := fun ed => dDstL M S ed.1
  let fixedDeg : FaceGroup M S → ℕ := fun U => (F.filter fun ed => dDstL M S ed = U).card
  have hsum_fixed_subset : ∀ X : Finset (FaceGroup M S),
      ∑ U ∈ X, fixedDeg U =
        internalCount (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dSrcL M S ed.1)
          (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dDstL M S ed.1) X +
        reservedIncomingCount M S F X := by
    intro X
    have h1 : ∑ U ∈ X, fixedDeg U = (F.filter fun ed => dDstL M S ed ∈ X).card := by
      unfold fixedDeg
      symm
      rw [Finset.card_eq_sum_card_fiberwise
        (s := F.filter fun ed => dDstL M S ed ∈ X) (f := dDstL M S) (t := X)
        (fun ed hed => (Finset.mem_filter.mp hed).2)]
      refine Finset.sum_congr rfl fun U hU => ?_
      congr 1; ext ed; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hU⟩, h.2⟩⟩
    rw [h1]
    have hdisj : Disjoint (F.filter fun ed => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X)
        (F.filter fun ed => dSrcL M S ed ∉ X ∧ dDstL M S ed ∈ X) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
    have hunion : (F.filter fun ed => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X) ∪
        (F.filter fun ed => dSrcL M S ed ∉ X ∧ dDstL M S ed ∈ X) =
        (F.filter fun ed => dDstL M S ed ∈ X) := by
      ext ed; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hintF : internalCount (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dSrcL M S ed.1)
        (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dDstL M S ed.1) X =
        (F.filter fun ed => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).card := by
      unfold internalCount internalEdges
      refine Finset.card_bij (fun ed _ => ed.1)
        (fun ed hed => Finset.mem_filter.mpr ⟨ed.2, (Finset.mem_filter.mp hed).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun ed hed => ⟨⟨ed, (Finset.mem_filter.mp hed).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hed).2⟩, rfl⟩)
    rw [hintF, reservedIncomingCount, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hint_split : ∀ X : Finset (FaceGroup M S),
      internalCount (dSrcL M S) (dDstL M S) X =
        internalCount (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dSrcL M S ed.1)
          (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dDstL M S ed.1) X +
        internalCount uFr vFr X := by
    intro X
    unfold internalCount internalEdges
    have hdisj : Disjoint
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∈ F))
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∉ F)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion :
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∈ F)) ∪
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∉ F)) =
        (Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X) := by
      ext ed; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h1 : (Finset.univ.filter fun ed : {x : UnmarkedDarts M S // x ∈ F} =>
        dSrcL M S ed.1 ∈ X ∧ dDstL M S ed.1 ∈ X).card =
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∈ F)).card :=
      Finset.card_bij (fun ed _ => ed.1)
        (fun ed hed => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hed).2⟩, ed.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun ed hed => ⟨⟨ed, (Finset.mem_filter.mp hed).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hed).1).2⟩, rfl⟩)
    have h2 : (Finset.univ.filter fun ed : Free => uFr ed ∈ X ∧ vFr ed ∈ X).card =
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => dSrcL M S ed ∈ X ∧ dDstL M S ed ∈ X).filter (· ∉ F)).card :=
      Finset.card_bij (fun ed _ => ed.1)
        (fun ed hed => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hed).2⟩, ed.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun ed hed => ⟨⟨ed, (Finset.mem_filter.mp hed).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hed).1).2⟩, rfl⟩)
    rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]
  -- Exact algebraic identity: `3 * (∑_{U ∈ X} (a_U - fixedDeg U) - i_Free(X)) = Q_F(X) + e(X)`.
  have hkey : ∀ X : Finset (FaceGroup M S),
      3 * ((∑ U ∈ X, (demandOfError M S e U - (fixedDeg U : ℤ))) - (internalCount uFr vFr X : ℤ)) =
        shoreQF M S F X + ∑ U ∈ X, e U := by
    intro X
    rw [Finset.sum_sub_distrib]
    have h3a : 3 * ∑ U ∈ X, demandOfError M S e U =
        (∑ U ∈ X, (contractedLoad M S U : ℤ)) + ∑ U ∈ X, e U := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun U _ => three_mul_demandOfError he U
    have hbZ : (∑ U ∈ X, (contractedLoad M S U : ℤ)) =
        3 * (internalCount (dSrcL M S) (dDstL M S) X : ℤ) + (shoreKL M S X : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast sum_contractedLoad_eq_three_internal_add_shoreKL M S X
    have hfZ : (∑ U ∈ X, (fixedDeg U : ℤ)) =
        (internalCount (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dSrcL M S ed.1)
          (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dDstL M S ed.1) X : ℤ) +
        (reservedIncomingCount M S F X : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum_fixed_subset X
    have hiZ : (internalCount (dSrcL M S) (dDstL M S) X : ℤ) =
        (internalCount (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dSrcL M S ed.1)
          (fun ed : {x : UnmarkedDarts M S // x ∈ F} => dDstL M S ed.1) X : ℤ) +
        (internalCount uFr vFr X : ℤ) := by
      exact_mod_cast hint_split X
    unfold shoreQF
    linarith
  have hdeg_split : ∀ (dirL : UnmarkedDarts M S → Bool), (∀ ed ∈ F, dirL ed = true) →
      ∀ U : FaceGroup M S,
        oriOutDeg (dSrcL M S) (dDstL M S) dirL U =
          fixedDeg U + oriOutDeg uFr vFr (fun ed => dirL ed.1) U := by
    intro dirL hF U
    unfold oriOutDeg fixedDeg
    have hdisj : Disjoint
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∈ F))
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∉ F)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion :
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∈ F)) ∪
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∉ F)) =
        (Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U) := by
      ext ed; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h1 :
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∈ F)).card =
        (F.filter fun ed => dDstL M S ed = U).card := by
      congr 1; ext ed
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hedF⟩; exact ⟨hedF, by simpa [oriSrc, hF ed hedF] using hs⟩
      · rintro ⟨hedF, hd⟩; exact ⟨by simpa [oriSrc, hF ed hedF] using hd, hedF⟩
    have h2 :
        ((Finset.univ.filter fun ed : UnmarkedDarts M S => oriSrc (dSrcL M S) (dDstL M S) dirL ed = U).filter (· ∉ F)).card =
        (Finset.univ.filter fun ed : Free => oriSrc uFr vFr (fun x => dirL x.1) ed = U).card :=
      Finset.card_bij (fun ed hed => ⟨ed, (Finset.mem_filter.mp hed).2⟩)
        (fun ed hed => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hed).1).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ed hed => ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hed).2⟩, ed.2⟩, rfl⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, h1, h2]
  constructor
  · rintro ⟨dirL, hF, hdir⟩ X
    have hle := internalCount_le_sum_oriOutDeg uFr vFr (fun ed => dirL ed.1) X
    have hsum_eq : ∑ U ∈ X, (demandOfError M S e U - (fixedDeg U : ℤ)) =
        ((∑ U ∈ X, oriOutDeg uFr vFr (fun ed => dirL ed.1) U : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      have h1 := hdir U
      have h2 := hdeg_split dirL hF U
      omega
    have hk := hkey X
    rw [hsum_eq] at hk
    omega
  · intro hQF
    let z : FaceGroup M S → ℤ := fun U => demandOfError M S e U - (fixedDeg U : ℤ)
    have hz_cut : ∀ X : Finset (FaceGroup M S), (internalCount uFr vFr X : ℤ) ≤ ∑ U ∈ X, z U := fun X => by
      have hk := hkey X
      have hq := hQF X
      dsimp only [z]
      omega
    have hz_nn : ∀ U : FaceGroup M S, 0 ≤ z U := fun U => by
      have h := hz_cut {U}
      simp only [Finset.sum_singleton] at h
      omega
    let zNat : FaceGroup M S → ℕ := fun U => (z U).toNat
    have hz_cast : ∀ U : FaceGroup M S, (zNat U : ℤ) = z U := fun U => Int.toNat_of_nonneg (hz_nn U)
    have hsum_fixed_all : ∑ U : FaceGroup M S, fixedDeg U = F.card := by
      unfold fixedDeg
      symm
      exact Finset.card_eq_sum_card_fiberwise (f := dDstL M S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have hcard_free : Fintype.card Free + F.card = Fintype.card (UnmarkedDarts M S) := by
      have h1 := Fintype.card_subtype_compl (p := fun ed : UnmarkedDarts M S => ed ∈ F)
      have h2 : Fintype.card {ed : UnmarkedDarts M S // ed ∈ F} = F.card := Fintype.card_coe F
      have h3 : Fintype.card {ed : UnmarkedDarts M S // ed ∈ F} ≤ Fintype.card (UnmarkedDarts M S) :=
        Fintype.card_subtype_le _
      change Fintype.card Free = _ at h1
      omega
    have hsum_zNat : ∑ U : FaceGroup M S, zNat U = Fintype.card Free := by
      have hZ : ((∑ U : FaceGroup M S, zNat U : ℕ) : ℤ) = (Fintype.card Free : ℤ) := by
        rw [Nat.cast_sum]
        have h1 : ∑ U : FaceGroup M S, (zNat U : ℤ) = ∑ U : FaceGroup M S, z U :=
          Finset.sum_congr rfl fun U _ => hz_cast U
        rw [h1]
        dsimp only [z]
        rw [Finset.sum_sub_distrib, sum_demandOfError he, ← Nat.cast_sum, hsum_fixed_all]
        omega
      exact_mod_cast hZ
    have hcut_zNat : ∀ X : Finset (FaceGroup M S), internalCount uFr vFr X ≤ ∑ U ∈ X, zNat U := by
      intro X
      have hZ : (internalCount uFr vFr X : ℤ) ≤ ((∑ U ∈ X, zNat U : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        have h1 : ∑ U ∈ X, (zNat U : ℤ) = ∑ U ∈ X, z U :=
          Finset.sum_congr rfl fun U _ => hz_cast U
        rw [h1]; exact hz_cut X
      exact_mod_cast hZ
    obtain ⟨dirFr, hdirFr⟩ := exists_orientation_of_outdeg_demands uFr vFr zNat hsum_zNat hcut_zNat
    let dirL : UnmarkedDarts M S → Bool := fun ed =>
      if h : ed ∈ F then true else dirFr ⟨ed, h⟩
    have hdirL_F : ∀ ed ∈ F, dirL ed = true := fun ed hed => by simp [dirL, hed]
    refine ⟨dirL, hdirL_F, fun U => ?_⟩
    rw [hdeg_split dirL hdirL_F U]
    have hfun_eq : (fun ed : Free => dirL ed.1) = dirFr := by
      funext ed; simp [dirL, ed.2]
    rw [hfun_eq, hdirFr U]
    have hzc := hz_cast U
    dsimp only [z] at hzc
    omega

/-- Helper: trace a simple primal directed cycle of `M' := reorientMap M flip` into a simple
signed circuit `w` of `M` whose steps match `C` bijectively. -/
lemma simpleDicycle_to_simpleCircuit_reorient (M : OrientedCombMap D)
    (flip : M.FwdDarts → Bool) {C : Finset (reorientMap M flip).FwdDarts}
    (hC : (reorientMap M flip).IsSimpleDicycle C) :
    ∃ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w ∧
      (w.map fun s => reorientFwdEquiv M flip s.1).toFinset = C ∧
      (∀ s ∈ w, s.2 = flip s.1) := by
  let inv := (reorientFwdEquiv M flip).symm
  let M' := reorientMap M flip
  obtain ⟨e₀, he₀⟩ := hC.1.1
  have hnext : ∀ v : M'.Vertex, (∃ e ∈ C, M'.tgt e = v) → ∃ e ∈ C, M'.src e = v := by
    rintro v ⟨e, he, ht⟩
    have hin : 0 < M'.inDegC C v := Finset.card_pos.mpr ⟨e, by simp [he, ht]⟩
    have hout : 0 < M'.outDegC C v := by rw [hC.1.2 v]; exact hin
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
    exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  let step : M'.Vertex → M'.FwdDarts := fun v =>
    if h : ∃ e ∈ C, M'.src e = v then h.choose else e₀
  have hstep_spec : ∀ v : M'.Vertex, (∃ e ∈ C, M'.src e = v) →
      step v ∈ C ∧ M'.src (step v) = v := fun v h => by
    simp only [step, h, ↓reduceDIte]; exact h.choose_spec
  let seq : ℕ → M'.FwdDarts := fun k => Nat.rec e₀ (fun _ prev => step (M'.tgt prev)) k
  have hseq_mem : ∀ k : ℕ, seq k ∈ C := by
    intro k; induction k with
    | zero => exact he₀
    | succ k ih => exact (hstep_spec _ (hnext _ ⟨seq k, ih, rfl⟩)).1
  have hseq_chain : ∀ k : ℕ, M'.src (seq (k + 1)) = M'.tgt (seq k) := fun k =>
    (hstep_spec _ (hnext _ ⟨seq k, hseq_mem k, rfl⟩)).2
  have hrep : ∃ j : ℕ, ∃ i < j, M'.src (seq i) = M'.src (seq j) := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => M'.src (seq k))
    by_cases hlt : i < j
    · exact ⟨j, i, hlt, heq⟩
    · exact ⟨i, j, by omega, heq.symm⟩
  let j₀ := Nat.find hrep
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hrep
  have hnodup_idx : ∀ a b : ℕ, i₀ ≤ a → a < j₀ → i₀ ≤ b → b < j₀ →
      M'.src (seq a) = M'.src (seq b) → a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    by_contra hne
    by_cases hlt : a < b
    · exact Nat.find_min hrep hb2 ⟨a, hlt, hab⟩
    · exact Nat.find_min hrep ha2 ⟨b, by omega, hab.symm⟩
  let idxList : List ℕ := (List.range (j₀ - i₀)).map fun k => i₀ + k
  let eList : List M'.FwdDarts := idxList.map seq
  have hCsub : eList.toFinset ⊆ C := by
    intro e he; obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he); exact hseq_mem k
  have hsrc_inj_list : (eList.map M'.src).Nodup := by
    simp only [eList, idxList, List.map_map, Function.comp_def]
    refine List.nodup_range.map_on fun a ha b hb hab => ?_
    have ha' := List.mem_range.mp ha; have hb' := List.mem_range.mp hb
    have := hnodup_idx (i₀ + a) (i₀ + b) (by omega) (by omega) (by omega) (by omega) hab
    omega
  have heList_nd : eList.Nodup := List.Nodup.of_map M'.src hsrc_inj_list
  have hCsub_dc : M'.IsDicycle eList.toFinset := by
    have hne_e : eList.toFinset.Nonempty :=
      ⟨seq i₀, List.mem_toFinset.mpr (List.mem_map.mpr ⟨i₀, List.mem_map.mpr
        ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩)⟩
    refine ⟨hne_e, fun v => ?_⟩
    have hout_eq : M'.outDegC eList.toFinset v = (eList.filter fun e => decide (M'.src e = v)).length := by
      unfold OrientedCombMap.outDegC
      rw [← List.toFinset_card_of_nodup (heList_nd.filter _)]
      congr 1; ext e; simp
    have hin_eq : M'.inDegC eList.toFinset v = (eList.filter fun e => decide (M'.tgt e = v)).length := by
      unfold OrientedCombMap.inDegC
      rw [← List.toFinset_card_of_nodup (heList_nd.filter _)]
      congr 1; ext e; simp
    rw [hout_eq, hin_eq]
    have hperm_tgt : (eList.map M'.tgt).Perm (eList.map M'.src) := by
      have hr : j₀ - i₀ = (j₀ - i₀ - 1) + 1 := by omega
      have h1 : eList.map M'.src = M'.src (seq i₀) :: ((List.range (j₀ - i₀ - 1)).map fun k => M'.src (seq (i₀ + k + 1))) := by
        simp only [eList, idxList, List.map_map, Function.comp_def]
        rw [hr, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc]
      have h2 : eList.map M'.tgt = ((List.range (j₀ - i₀ - 1)).map fun k => M'.src (seq (i₀ + k + 1))) ++ [M'.src (seq i₀)] := by
        simp only [eList, idxList, List.map_map, Function.comp_def]
        rw [hr, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun k _ => (hseq_chain (i₀ + k)).symm
        · simp only [List.cons.injEq, and_true]
          have hlast : i₀ + (j₀ - i₀ - 1) + 1 = j₀ := by omega
          have hch := hseq_chain (i₀ + (j₀ - i₀ - 1))
          rw [hlast] at hch
          exact hch.symm.trans hi₀_eq.symm
      rw [h1, h2]
      exact List.perm_append_singleton _ _
    have hcnt : ∀ (l : List M'.FwdDarts) (f : M'.FwdDarts → M'.Vertex),
        (l.filter fun e => decide (f e = v)).length = (l.map f).count v := by
      intro l f
      rw [← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map]
      apply congrArg (fun p => List.countP p l)
      ext e; exact Bool.eq_iff_iff.mpr (by simp)
    rw [hcnt eList M'.src, hcnt eList M'.tgt, hperm_tgt.count_eq]
  have hCeq : eList.toFinset = C := hC.2.2 eList.toFinset hCsub hCsub_dc
  let toStep : M'.FwdDarts → M.FwdDarts × Bool := fun e' => (inv e', flip (inv e'))
  let w : List (M.FwdDarts × Bool) := eList.map toStep
  have hstep_src : ∀ e' : M'.FwdDarts, stepSrc M.src M.tgt (toStep e') = M'.src e' := fun e' => by
    have h := reorientFwdEquiv_src M flip (inv e')
    rw [(reorientFwdEquiv M flip).apply_symm_apply e'] at h
    dsimp only [toStep, stepSrc]
    rw [h]
  have hstep_dst : ∀ e' : M'.FwdDarts, stepDst M.src M.tgt (toStep e') = M'.tgt e' := fun e' => by
    have h := reorientFwdEquiv_tgt M flip (inv e')
    rw [(reorientFwdEquiv M flip).apply_symm_apply e'] at h
    dsimp only [toStep, stepDst]
    rw [h]
  have hw_ne : w ≠ [] := by
    simp only [w, eList, idxList, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  have hw_walk : IsSignedWalk M.src M.tgt (M'.src (seq i₀)) (M'.src (seq i₀)) w := by
    have hbuild : ∀ (m start : ℕ),
        IsSignedWalk M.src M.tgt (M'.src (seq start)) (M'.src (seq (start + m)))
          (((List.range m).map fun k => seq (start + k)).map toStep) := by
      intro m
      induction m with
      | zero =>
        intro start
        change (M'.src (seq start) : M.Vertex) = M'.src (seq (start + 0))
        rw [Nat.add_zero]
      | succ m ih =>
        intro start
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
        refine ⟨by rw [hstep_src, Nat.add_zero], ?_⟩
        rw [hstep_dst, Nat.add_zero, ← hseq_chain start]
        have h1 := ih (start + 1)
        have heq_list :
            List.map toStep (List.map (fun k => seq (start + 1 + k)) (List.range m)) =
            List.map toStep (List.map (fun k => seq (start + k)) (List.map Nat.succ (List.range m))) := by
          simp only [List.map_map, Function.comp_def]
          refine List.map_congr_left fun k _ =>
            congrArg toStep (congrArg seq (show start + 1 + k = start + k.succ by omega))
        rw [heq_list] at h1
        rwa [show start + 1 + m = start + (m + 1) by omega] at h1
    have h0 := hbuild (j₀ - i₀) i₀
    rw [show i₀ + (j₀ - i₀) = j₀ by omega, ← hi₀_eq] at h0
    simpa only [w, eList, idxList, List.map_map, Function.comp_def] using h0
  have hw_ndV : (w.map (stepSrc M.src M.tgt)).Nodup := by
    have : w.map (stepSrc M.src M.tgt) = eList.map M'.src := by
      simp only [w, List.map_map, Function.comp_def, hstep_src]; rfl
    rw [this]; exact hsrc_inj_list
  have hw_ndE : (w.map Prod.fst).Nodup := by
    have : w.map Prod.fst = eList.map inv := by simp [w, toStep, List.map_map, Function.comp_def]
    rw [this]; exact heList_nd.map inv.injective
  refine ⟨M'.src (seq i₀), w, ⟨hw_ne, hw_walk, hw_ndV, hw_ndE⟩, ?_, ?_⟩
  · have : w.map (fun s => reorientFwdEquiv M flip s.1) = eList := by
      simp [w, toStep, inv, List.map_map, Function.comp_def]
    rw [this, hCeq]
  · intro s hs
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp hs
    rfl

/-- Helper: on a connected combinatorial map, any face function constant across every edge
(`g (dSrc e) = g (dDst e)`) is globally constant on `M.Face`. -/
lemma face_fn_const_of_connected {β : Type*} (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (g : M.Face → β)
    (hedge : ∀ e : M.FwdDarts, g (M.faceOf e.1) = g (M.faceOf (M.α e.1))) :
    ∀ f₁ f₂ : M.Face, g f₁ = g f₂ := by
  have hα : ∀ d : D, g (M.faceOf (M.α d)) = g (M.faceOf d) := by
    intro d
    cases hd : M.dir d
    · have hαd : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
      have h := hedge ⟨M.α d, hαd⟩
      simpa [M.α_invol] using h
    · exact (hedge ⟨d, hd⟩).symm
  have hφ : ∀ d : D, g (M.faceOf (M.φ d)) = g (M.faceOf d) := fun d =>
    congrArg g (M.faceOf_φ d)
  have hcomp_eq : ∀ d₁ d₂ : D, M.dualMap.compRel d₁ d₂ := by
    intro d₁ d₂
    rw [M.toCombMap.dualMap_compRel_iff]
    have hsub : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
    exact M.compOf_eq_iff.mp (hsub.elim _ _)
  intro f₁ f₂
  obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.φ f₁
  obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.φ f₂
  exact CombMap.compRel_map_eq (M := M.toCombMap.dualMap) (f := fun d => g (M.faceOf d))
    hφ hα (hcomp_eq d₁ d₂)

private lemma int_indicator_diff_eq_of_cut_iff {a b c d : Prop} [Decidable a] [Decidable b]
    [Decidable c] [Decidable d]
    (h1 : (a ∧ ¬ b) ↔ (c ∧ ¬ d)) (h2 : (¬ a ∧ b) ↔ (¬ c ∧ d)) :
    ((if a then (1 : ℤ) else 0) - (if c then (1 : ℤ) else 0)) =
    ((if b then (1 : ℤ) else 0) - (if d then (1 : ℤ) else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

private lemma iff_of_indicator_sub_eq_zero {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ℤ) else 0) - (if q then (1 : ℤ) else 0) = 0) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- Uniqueness of contracted group shore for a nonempty signed walk with prescribed dual boundary. -/
lemma groupShore_eq_of_same_circuit_boundary (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (S : Finset M.Vertex)
    {w : List (M.FwdDarts × Bool)} (hne : w ≠ [])
    {X X' : Finset (FaceGroup M S)}
    (hmf : ∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
      M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X)
    (hmt : ∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
      M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X)
    (hmf' : ∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
      M.faceOf ed.1 ∈ liftGroupShore M S X' ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X')
    (hmt' : ∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
      M.faceOf ed.1 ∉ liftGroupShore M S X' ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X') :
    X = X' := by
  have hdiff : ∀ ed : M.FwdDarts,
      ((if M.faceOf ed.1 ∈ liftGroupShore M S X then (1 : ℤ) else 0) -
       (if M.faceOf ed.1 ∈ liftGroupShore M S X' then (1 : ℤ) else 0)) =
      ((if M.faceOf (M.α ed.1) ∈ liftGroupShore M S X then (1 : ℤ) else 0) -
       (if M.faceOf (M.α ed.1) ∈ liftGroupShore M S X' then (1 : ℤ) else 0)) := fun ed =>
    int_indicator_diff_eq_of_cut_iff ((hmf ed).symm.trans (hmf' ed)) ((hmt ed).symm.trans (hmt' ed))
  have hconst := face_fn_const_of_connected M hconn
    (fun f => (if f ∈ liftGroupShore M S X then (1 : ℤ) else 0) -
              (if f ∈ liftGroupShore M S X' then (1 : ℤ) else 0)) hdiff
  obtain ⟨s, hs⟩ : ∃ s, s ∈ w := match w, hne with | s :: _, _ => ⟨s, List.mem_cons_self ..⟩
  cases s with | mk ed dir =>
  cases dir
  · have hL := ((hmf ed).mp hs).1
    have hL' := ((hmf' ed).mp hs).1
    ext U
    obtain ⟨f, rfl⟩ := groupOf_surjective M S U
    have h0 := hconst f (M.faceOf ed.1)
    simp only [hL, hL', ↓reduceIte, sub_self, mem_liftGroupShore] at h0
    exact iff_of_indicator_sub_eq_zero h0
  · have hR := ((hmt ed).mp hs).2
    have hR' := ((hmt' ed).mp hs).2
    ext U
    obtain ⟨f, rfl⟩ := groupOf_surjective M S U
    have h0 := hconst f (M.faceOf (M.α ed.1))
    simp only [hR, hR', ↓reduceIte, sub_self, mem_liftGroupShore] at h0
    exact iff_of_indicator_sub_eq_zero h0

/-- **Simple-Ordinary-Circuit Equivalence for Reserved-Edge Condition `(6)`:**
For any zero-sum error vector `e : FaceGroup M S → ℤ` and reserved set `F ⊆ UnmarkedDarts M S`,
`0 ≤ shoreQF M S F X + ∑ U ∈ X, e U` holds on ALL contracted shores `X` if and only if
`0 ≤ walkQF M S F w + ∑ U ∈ X_w, e U` holds on every simple ordinary circuit `w` (with left
group-shore `X_w`). -/
theorem shore_QF_add_err_nonneg_iff_simple_ordinary_circuits (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (S : Finset M.Vertex) {e : FaceGroup M S → ℤ} (hsum0 : ∑ U : FaceGroup M S, e U = 0)
    (F : Finset (UnmarkedDarts M S)) :
    (∀ X : Finset (FaceGroup M S), 0 ≤ shoreQF M S F X + ∑ U ∈ X, e U) ↔
    (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        0 ≤ walkQF M S F w + ∑ U ∈ X, e U) := by
  constructor
  · intro hall u w hsc hord X hmf hmt
    obtain ⟨X', _, _, hmf', hmt', hK', _⟩ :=
      simple_ordinary_circuit_group_shore M hconn hP S hsc hord
    have hX_eq : X = X' :=
      groupShore_eq_of_same_circuit_boundary M hconn S hsc.1 hmf hmt hmf' hmt'
    subst hX_eq
    rw [walkQF_eq_shoreQF M S F hsc hmt hK']
    exact hall X
  · intro hcirc X
    by_cases hemp : X = ∅
    · subst hemp
      simp [shoreQF, shoreKL, dualOutL, dualInL, reservedIncomingCount]
    · by_cases hfull : X = Finset.univ
      · subst hfull
        simp [shoreQF, shoreKL, dualOutL, dualInL, reservedIncomingCount, hsum0]
      · let U := liftGroupShore M S X
        have hUne : U.Nonempty := (liftGroupShore_nonempty_iff M S X).mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hUnu : U ≠ Finset.univ := fun h => hfull ((liftGroupShore_eq_univ_iff M S X).mp h)
        let flipX : M.FwdDarts → Bool := fun ed =>
          decide (M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U)
        let MX := reorientMap M flipX
        let inv := (reorientFwdEquiv M flipX).symm
        have hMX_in : MX.dualInDarts U = ∅ := by
          ext e'
          simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          have heq : e' = reorientFwdEquiv M flipX (inv e') := ((reorientFwdEquiv M flipX).apply_symm_apply e').symm
          rw [heq]
          change ¬ (M.faceOf (reorientFwdEquiv M flipX (inv e')).1 ∉ U ∧
            M.faceOf (M.α (reorientFwdEquiv M flipX (inv e')).1) ∈ U)
          rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
          by_cases h : M.faceOf (inv e').1 ∉ U ∧ M.faceOf (M.α (inv e').1) ∈ U <;> simp [flipX, h]
        have hCX_dc : MX.IsDicycle (MX.dualOutDarts U) :=
          MX.dual_dicut_is_dicycle hconn ⟨hUne, hUnu, hMX_in⟩
        have hCX_iff : ∀ ed : M.FwdDarts,
            reorientFwdEquiv M flipX ed ∈ MX.dualOutDarts U ↔
              (M.faceOf ed.1 ∈ U ∧ M.faceOf (M.α ed.1) ∉ U) ∨
              (M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U) := by
          intro ed
          simp only [OrientedCombMap.dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
          change (M.faceOf (reorientFwdEquiv M flipX ed).1 ∈ U ∧
            M.faceOf (M.α (reorientFwdEquiv M flipX ed).1) ∉ U) ↔ _
          rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
          by_cases h1 : M.faceOf ed.1 ∈ U <;> by_cases h2 : M.faceOf (M.α ed.1) ∈ U <;> simp [flipX, h1, h2]
        have hCX_ord : ∀ e' ∈ MX.dualOutDarts U, M.src (inv e') ∉ S ∧ M.tgt (inv e') ∉ S := by
          intro e' he'
          have h1 := (hCX_iff (inv e')).mp (by simpa [inv] using he')
          rcases h1 with ho | hi
          · exact (liftGroupShore_dualOut_dualIn M S X).1 (inv e') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
          · exact (liftGroupShore_dualOut_dualIn M S X).2.1 (inv e') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        let wQ : MX.FwdDarts → ℤ := fun e' =>
          if flipX (inv e') then
            2 - (if ∃ h : M.src (inv e') ∉ S ∧ M.tgt (inv e') ∉ S, ⟨inv e', h⟩ ∈ F then 3 else 0)
          else 1
        -- Decompose any ordinary sub-circulation `C ⊆ MX.dualOutDarts U` into simple circuits `X_j`!
        have hdecomp : ∀ (n : ℕ) (C : Finset MX.FwdDarts),
            C.card = n → C ⊆ MX.dualOutDarts U → (C = ∅ ∨ MX.IsDicycle C) →
            ∃ (shs : List (Finset (FaceGroup M S))),
              (∀ ed : M.FwdDarts,
                (shs.map fun Xj =>
                  (if M.faceOf ed.1 ∈ liftGroupShore M S Xj then (1 : ℤ) else 0) -
                  (if M.faceOf (M.α ed.1) ∈ liftGroupShore M S Xj then (1 : ℤ) else 0)).sum =
                if reorientFwdEquiv M flipX ed ∈ C then (if flipX ed then -1 else 1) else 0) ∧
              0 ≤ (∑ e' ∈ C, wQ e') + (shs.map fun Xj => ∑ U ∈ Xj, e U).sum := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro C hcard hCsub hC
            rcases hC with rfl | hCdc
            · exact ⟨[], fun _ => by simp, by simp⟩
            · obtain ⟨C₀, hC₀_sub, hC₀_simp⟩ := MX.exists_simple_dicycle_subset hCdc
              obtain ⟨u₀, w₀, hsc₀, hw₀_fin, hw₀_flip⟩ :=
                simpleDicycle_to_simpleCircuit_reorient M flipX hC₀_simp
              have hw₀_ord : ∀ x ∈ w₀.map (stepSrc M.src M.tgt), x ∉ S := by
                intro x hx
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
                have he' : reorientFwdEquiv M flipX s.1 ∈ MX.dualOutDarts U :=
                  hCsub (hC₀_sub (hw₀_fin ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)))
                have hord_s := hCX_ord _ he'
                rw [(reorientFwdEquiv M flipX).symm_apply_apply] at hord_s
                cases s with | mk ed b => cases b <;> simp [stepSrc, hord_s]
              obtain ⟨X₀, _, _, hmf₀, hmt₀, hK₀, _⟩ :=
                simple_ordinary_circuit_group_shore M hconn hP S hsc₀ hw₀_ord
              have hq₀ : 0 ≤ walkQF M S F w₀ + ∑ U ∈ X₀, e U :=
                hcirc u₀ w₀ hsc₀ hw₀_ord X₀ hmf₀ hmt₀
              have hw₀_nd' : (w₀.map fun s => reorientFwdEquiv M flipX s.1).Nodup := by
                have : (w₀.map fun s => reorientFwdEquiv M flipX s.1) =
                    (w₀.map Prod.fst).map (reorientFwdEquiv M flipX) := by
                  simp [List.map_map, Function.comp_def]
                rw [this]; exact hsc₀.2.2.2.map (reorientFwdEquiv M flipX).injective
              have hC₀_sum : ∑ e' ∈ C₀, wQ e' = walkQF M S F w₀ := by
                rw [← hw₀_fin]
                have haux : ∀ l : List (M.FwdDarts × Bool),
                    (l.map fun s => reorientFwdEquiv M flipX s.1).Nodup →
                    (∀ s ∈ l, s.2 = flipX s.1) →
                    ∑ e' ∈ (l.map fun s => reorientFwdEquiv M flipX s.1).toFinset, wQ e' =
                      walkQF M S F l := by
                  intro l
                  induction l with
                  | nil => intro _ _; simp [walkQF, walkBF]
                  | cons s ws ihl =>
                    intro hnd hfl
                    rw [List.map_cons, List.nodup_cons] at hnd
                    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1),
                      ihl hnd.2 (fun x hx => hfl x (List.mem_cons_of_mem _ hx))]
                    have hs2 := hfl s (List.mem_cons_self ..)
                    unfold walkQF walkBF
                    rw [walkK_cons, List.filter_cons]
                    dsimp only [wQ, inv]
                    rw [(reorientFwdEquiv M flipX).symm_apply_apply, ← hs2]
                    cases hb : s.2
                    · simp [stepK, hb]; omega
                    · by_cases hF : ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S, ⟨s.1, h⟩ ∈ F
                      · simp only [hb, ↓reduceIte, hF, true_and, decide_true, List.length_cons,
                          Nat.cast_add, Nat.cast_one, stepK]; omega
                      · simp only [hb, ↓reduceIte, hF, true_and, decide_false, Bool.false_eq_true,
                          stepK]; omega
                exact haux w₀ hw₀_nd' hw₀_flip
              have hC₀_edge : ∀ ed : M.FwdDarts,
                  ((if M.faceOf ed.1 ∈ liftGroupShore M S X₀ then (1 : ℤ) else 0) -
                   (if M.faceOf (M.α ed.1) ∈ liftGroupShore M S X₀ then (1 : ℤ) else 0)) =
                  if reorientFwdEquiv M flipX ed ∈ C₀ then (if flipX ed then -1 else 1) else 0 := by
                intro ed
                by_cases hmem : reorientFwdEquiv M flipX ed ∈ C₀
                · simp only [hmem, ↓reduceIte]
                  rw [← hw₀_fin, List.mem_toFinset, List.mem_map] at hmem
                  obtain ⟨s, hsw, hseq⟩ := hmem
                  have hs1 : s.1 = ed := (reorientFwdEquiv M flipX).injective hseq
                  have hs2 : s.2 = flipX ed := hs1 ▸ hw₀_flip s hsw
                  have hsw' : (ed, flipX ed) ∈ w₀ := by
                    have : s = (ed, flipX ed) := Prod.ext hs1 hs2
                    exact this ▸ hsw
                  cases hfl : flipX ed
                  · rw [hfl] at hsw'
                    obtain ⟨h1, h2⟩ := (hmf₀ ed).mp hsw'
                    simp [h1, h2]
                  · rw [hfl] at hsw'
                    obtain ⟨h1, h2⟩ := (hmt₀ ed).mp hsw'
                    simp [h1, h2]
                · simp only [hmem, ↓reduceIte]
                  have hnf : (ed, false) ∉ w₀ := fun hw =>
                    hmem (hw₀_fin ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨(ed, false), hw, rfl⟩))
                  have hnt : (ed, true) ∉ w₀ := fun hw =>
                    hmem (hw₀_fin ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨(ed, true), hw, rfl⟩))
                  have h1 := mt (hmf₀ ed).mpr hnf
                  have h2 := mt (hmt₀ ed).mpr hnt
                  by_cases a : M.faceOf ed.1 ∈ liftGroupShore M S X₀ <;>
                  by_cases b : M.faceOf (M.α ed.1) ∈ liftGroupShore M S X₀
                  · simp [a, b]
                  · exact (h1 ⟨a, b⟩).elim
                  · exact (h2 ⟨a, b⟩).elim
                  · simp [a, b]
              let C₁ := C \ C₀
              have hC₁_lt : C₁.card < n := by
                rw [← hcard, Finset.card_sdiff_of_subset hC₀_sub]
                have hpos : 0 < C₀.card := Finset.card_pos.mpr hC₀_simp.1.1
                have hle : C₀.card ≤ C.card := Finset.card_le_card hC₀_sub
                omega
              have hC₁_or : C₁ = ∅ ∨ MX.IsDicycle C₁ := by
                by_cases he1 : C₁ = ∅
                · exact Or.inl he1
                · right
                  refine ⟨Finset.nonempty_iff_ne_empty.mpr he1, fun v => ?_⟩
                  have hdisj : Disjoint C₁ C₀ := Finset.sdiff_disjoint
                  have hunion : C₁ ∪ C₀ = C := Finset.sdiff_union_of_subset hC₀_sub
                  have hout : MX.outDegC C₁ v + MX.outDegC C₀ v = MX.outDegC C v := by
                    unfold OrientedCombMap.outDegC
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
                      ← Finset.filter_union, hunion]
                  have hin : MX.inDegC C₁ v + MX.inDegC C₀ v = MX.inDegC C v := by
                    unfold OrientedCombMap.inDegC
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
                      ← Finset.filter_union, hunion]
                  have h1 := hCdc.2 v; have h2 := hC₀_simp.1.2 v
                  omega
              obtain ⟨shs₁, hshs₁_edge, hshs₁_nn⟩ :=
                ih C₁.card hC₁_lt C₁ rfl (Finset.sdiff_subset.trans hCsub) hC₁_or
              refine ⟨X₀ :: shs₁, fun ed => ?_, ?_⟩
              · rw [List.map_cons, List.sum_cons, hC₀_edge ed, hshs₁_edge ed]
                by_cases h0 : reorientFwdEquiv M flipX ed ∈ C₀
                · have hCmem : reorientFwdEquiv M flipX ed ∈ C := hC₀_sub h0
                  have h1not : reorientFwdEquiv M flipX ed ∉ C₁ := fun h => (Finset.mem_sdiff.mp h).2 h0
                  simp [h0, hCmem, h1not]
                · by_cases hCmem : reorientFwdEquiv M flipX ed ∈ C
                  · have h1mem : reorientFwdEquiv M flipX ed ∈ C₁ := Finset.mem_sdiff.mpr ⟨hCmem, h0⟩
                    simp [h0, hCmem, h1mem]
                  · have h1not : reorientFwdEquiv M flipX ed ∉ C₁ := fun h => hCmem (Finset.mem_sdiff.mp h).1
                    simp [h0, hCmem, h1not]
              · have hsum_C : ∑ e' ∈ C, wQ e' = ∑ e' ∈ C₁, wQ e' + ∑ e' ∈ C₀, wQ e' := by
                  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC₀_sub]
                rw [hsum_C, hC₀_sum, List.map_cons, List.sum_cons]
                omega
        obtain ⟨shs, hshs_edge, hshs_nn⟩ :=
          hdecomp (MX.dualOutDarts U).card (MX.dualOutDarts U) rfl Finset.Subset.rfl (Or.inr hCX_dc)
        -- Prove `(shs.map fun Xj => ∑ U ∈ Xj, e U).sum = ∑ U ∈ X, e U` via connectedness of `M.dualMap`!
        have hdiff_zero : ∀ ed : M.FwdDarts,
            ((shs.map fun Xj => if M.faceOf ed.1 ∈ liftGroupShore M S Xj then (1 : ℤ) else 0).sum -
             (if M.faceOf ed.1 ∈ U then (1 : ℤ) else 0)) =
            ((shs.map fun Xj => if M.faceOf (M.α ed.1) ∈ liftGroupShore M S Xj then (1 : ℤ) else 0).sum -
             (if M.faceOf (M.α ed.1) ∈ U then (1 : ℤ) else 0)) := by
          intro ed
          have hsub_sum : ∀ l : List (Finset (FaceGroup M S)),
              (l.map fun Xj =>
                (if M.faceOf ed.1 ∈ liftGroupShore M S Xj then (1 : ℤ) else 0) -
                (if M.faceOf (M.α ed.1) ∈ liftGroupShore M S Xj then (1 : ℤ) else 0)).sum =
              (l.map fun Xj => if M.faceOf ed.1 ∈ liftGroupShore M S Xj then (1 : ℤ) else 0).sum -
              (l.map fun Xj => if M.faceOf (M.α ed.1) ∈ liftGroupShore M S Xj then (1 : ℤ) else 0).sum := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
                List.sum_cons, ih]
              ring
          have h1 := hshs_edge ed
          rw [hsub_sum] at h1
          have hU_step : (if M.faceOf ed.1 ∈ U then (1 : ℤ) else 0) -
              (if M.faceOf (M.α ed.1) ∈ U then (1 : ℤ) else 0) =
              if reorientFwdEquiv M flipX ed ∈ MX.dualOutDarts U then (if flipX ed then -1 else 1) else 0 := by
            by_cases hmem : reorientFwdEquiv M flipX ed ∈ MX.dualOutDarts U
            · simp only [hmem, ↓reduceIte]
              rcases (hCX_iff ed).mp hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [flipX, ha, hb]
            · simp only [hmem, ↓reduceIte]
              have hnot := mt (hCX_iff ed).mpr hmem
              by_cases a : M.faceOf ed.1 ∈ U <;> by_cases b : M.faceOf (M.α ed.1) ∈ U
              · simp [a, b]
              · exact (hnot (Or.inl ⟨a, b⟩)).elim
              · exact (hnot (Or.inr ⟨a, b⟩)).elim
              · simp [a, b]
          omega
        let g : M.Face → ℤ := fun f =>
          (shs.map fun Xj => if f ∈ liftGroupShore M S Xj then (1 : ℤ) else 0).sum -
          (if f ∈ U then (1 : ℤ) else 0)
        have hg_const := face_fn_const_of_connected M hconn g hdiff_zero
        obtain ⟨f₀, _⟩ := hUne
        let c₀ : ℤ := g f₀
        have hg_group : ∀ G : FaceGroup M S,
            (shs.map fun Xj => if G ∈ Xj then (1 : ℤ) else 0).sum =
              (if G ∈ X then (1 : ℤ) else 0) + c₀ := by
          intro G
          obtain ⟨f, rfl⟩ := groupOf_surjective M S G
          have h : g f = c₀ := hg_const f f₀
          dsimp only [g] at h
          have hmap : (shs.map fun Xj => if f ∈ liftGroupShore M S Xj then (1 : ℤ) else 0) =
              (shs.map fun Xj => if groupOf M S f ∈ Xj then (1 : ℤ) else 0) :=
            List.map_congr_left fun Xj _ => by simp [mem_liftGroupShore]
          rw [hmap] at h
          simp only [U, mem_liftGroupShore] at h
          omega
        have herr_eq : (shs.map fun Xj => ∑ G ∈ Xj, e G).sum = ∑ G ∈ X, e G := by
          have hsum_ind : ∀ s : Finset (FaceGroup M S),
              ∑ G : FaceGroup M S, e G * (if G ∈ s then (1 : ℤ) else 0) = ∑ G ∈ s, e G := by
            intro s
            simp [mul_ite]
          have hswap : ∀ l : List (Finset (FaceGroup M S)),
              (l.map fun Xj => ∑ G ∈ Xj, e G).sum =
                ∑ G : FaceGroup M S, e G * (l.map fun Xj => if G ∈ Xj then (1 : ℤ) else 0).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
              rw [List.map_cons, List.sum_cons, ih, ← hsum_ind a, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun G _ => by simp [mul_add]
          rw [hswap shs]
          have hrew : ∑ G : FaceGroup M S, e G * (shs.map fun Xj => if G ∈ Xj then (1 : ℤ) else 0).sum =
              ∑ G : FaceGroup M S, (e G * (if G ∈ X then (1 : ℤ) else 0) + e G * c₀) :=
            Finset.sum_congr rfl fun G _ => by rw [hg_group G, mul_add]
          rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, add_zero, hsum_ind X]
        -- Finally show `∑ e' ∈ MX.dualOutDarts U, wQ e' = shoreQF M S F X`!
        have hwQ_eq : ∑ e' ∈ MX.dualOutDarts U, wQ e' = shoreQF M S F X := by
          have hdisj : Disjoint (M.dualOutDarts U) (M.dualInDarts U) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
          have hbij : ∑ e' ∈ MX.dualOutDarts U, wQ e' =
              ∑ ed ∈ M.dualOutDarts U ∪ M.dualInDarts U,
                (if flipX ed then
                  2 - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0)
                else 1) := by
            refine Finset.sum_bij (fun e' _ => inv e') (fun e' he' => ?_)
              (fun _ _ _ _ h => inv.injective h) (fun ed hed => ?_) (fun _ _ => rfl)
            · have h1 := (hCX_iff (inv e')).mp (by simpa [inv] using he')
              simp only [Finset.mem_union, OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
                Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
            · refine ⟨reorientFwdEquiv M flipX ed, (hCX_iff ed).mpr ?_,
                (reorientFwdEquiv M flipX).symm_apply_apply ed⟩
              simp only [Finset.mem_union, OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
                Finset.mem_filter, Finset.mem_univ, true_and] at hed; exact hed
          rw [hbij, Finset.sum_union hdisj]
          have h1 : ∑ ed ∈ M.dualOutDarts U,
              (if flipX ed then
                2 - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0)
              else 1) = ((dualOutL M S X).card : ℤ) := by
            have hc : ∀ ed ∈ M.dualOutDarts U,
                (if flipX ed then
                  2 - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0)
                else 1) = (1 : ℤ) := fun ed hed => by
              have h := (Finset.mem_filter.mp hed).2; simp [flipX, h.1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one,
              (liftGroupShore_dualOut_dualIn M S X).2.2.1]
          have h2 : ∑ ed ∈ M.dualInDarts U,
              (if flipX ed then
                2 - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0)
              else 1) = 2 * ((dualInL M S X).card : ℤ) - 3 * (reservedIncomingCount M S F X : ℤ) := by
            have hc : ∀ ed ∈ M.dualInDarts U,
                (if flipX ed then
                  2 - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0)
                else 1) =
                (2 : ℤ) - (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then 3 else 0) := fun ed hed => by
              have h := (Finset.mem_filter.mp hed).2; simp [flipX, h.1, h.2]
            rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_comm _ (2 : ℤ), (liftGroupShore_dualOut_dualIn M S X).2.2.2.1]
            congr 1
            have hcnt : ∑ ed ∈ M.dualInDarts U,
                (if ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F then (3 : ℤ) else 0) =
                3 * (((M.dualInDarts U).filter fun ed =>
                  ∃ h : M.src ed ∉ S ∧ M.tgt ed ∉ S, ⟨ed, h⟩ ∈ F).card : ℤ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hcnt]; congr 1; congr 1
            unfold reservedIncomingCount
            refine Finset.card_bij (fun ed hed => ⟨ed, (Finset.mem_filter.mp hed).2.choose⟩)
              (fun ed hed => by
                rcases Finset.mem_filter.mp hed with ⟨hIn, hFex⟩
                rcases (Finset.mem_filter.mp hIn).2 with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨hFex.choose_spec,
                  fun h => h1 (mem_liftGroupShore.mpr h), mem_liftGroupShore.mp h2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ed hed => by
                rcases Finset.mem_filter.mp hed with ⟨hedF, hns, hd⟩
                exact ⟨ed.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hns (mem_liftGroupShore.mp h), mem_liftGroupShore.mpr hd⟩, ed.2, hedF⟩,
                  Subtype.ext rfl⟩)
          rw [h1, h2]; unfold shoreQF shoreKL; push_cast; omega
        rw [herr_eq, hwQ_eq] at hshs_nn
        exact hshs_nn

end DualStarContraction

/-! ## Section 2: Ordered Gaps, Marked-Circuit Identity & Master Ordered-Gap Synthesis -/

section OrderedGaps

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Admissible mark positions `pos` and ordinary gap assignments `gap`:
arcs out of mark `m ∈ S` go to `gap ≥ pos m`, arcs into `m ∈ S` come from `gap < pos m`. -/
def IsAdmissibleGap (M : OrientedCombMap D) (S : Finset M.Vertex)
    (pos gap : M.Vertex → ℕ) : Prop :=
  (∀ e : M.FwdDarts, M.src e ∈ S → pos (M.src e) ≤ gap (M.tgt e)) ∧
  (∀ e : M.FwdDarts, M.tgt e ∈ S → gap (M.src e) < pos (M.tgt e))

/-- Reserved ordinary arcs `F(gap)`: ordinary arcs directed to a strictly earlier gap. -/
noncomputable def gapReservedSet (M : OrientedCombMap D) (S : Finset M.Vertex)
    (gap : M.Vertex → ℕ) : Finset (UnmarkedDarts M S) :=
  Finset.univ.filter fun e => gap (M.tgt e.1) < gap (M.src e.1)

/-- Parity-interleaved rank witnessing acyclicity of spokes plus non-reserved ordinary arcs:
marks receive even rank `2 * pos v`, ordinary vertices receive odd rank `2 * gap v + 1`. -/
noncomputable def gapRank (M : OrientedCombMap D) (S : Finset M.Vertex)
    (pos gap : M.Vertex → ℕ) (v : M.Vertex) : ℕ :=
  if v ∈ S then 2 * pos v else 2 * gap v + 1

/-- **Marked-Circuit Exact Cost Identity `(7)`:**
When `S` is independent and every mark is a source of `H`, every closed signed walk `w` visiting
`t` marks satisfies `walkA c w ≥ t` and
`walkR c w = t + #{backward steps} + #{ordinary steps against H}`.
In particular `walkR c w ≥ t`, and equality `walkR c w = t` holds iff every step of `w` is
forward (`s.2 = false`) and every ordinary step has `c s.1 = false`. -/
theorem marked_circuit_exact_AR (M : OrientedCombMap D) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {c : M.FwdDarts → Bool}
    (hsrc_mark : ∀ e : M.FwdDarts, (M.src e ∈ S → c e = false) ∧ (M.tgt e ∈ S → c e = true))
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hw : IsSignedWalk M.src M.tgt u u w) :
    let t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
    ((t : ℤ) ≤ walkA c w) ∧
    ((t : ℤ) ≤ walkR c w) ∧
    (walkR c w = (t : ℤ) ↔
      (∀ s ∈ w, s.2 = false) ∧
      (∀ s ∈ w, M.src s.1 ∉ S → M.tgt s.1 ∉ S → c s.1 = false)) := by
  dsimp only
  let ordPred : M.FwdDarts × Bool → Bool := fun s =>
    decide (M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S ∧ c s.1 ≠ s.2)
  let backCnt : List (M.FwdDarts × Bool) → ℕ := fun l => (l.filter fun s => s.2).length
  let ordAgainst : List (M.FwdDarts × Bool) → ℕ := fun l => (l.filter ordPred).length
  have hA_aux : ∀ l : List (M.FwdDarts × Bool),
      (((l.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkA c l := by
    intro l
    induction l with
    | nil => simp
    | cons s ws ih =>
      simp only [List.map_cons, List.filter_cons, walkA_cons]
      have hsA_nn := stepA_nonneg c s
      by_cases hsS : stepSrc M.src M.tgt s ∈ S
      · have hsA1 : stepA c s = 1 := by
          cases s with | mk e b =>
          cases b
          · simp only [stepSrc, Bool.false_eq_true, ↓reduceIte] at hsS
            simp [stepA, (hsrc_mark e).1 hsS]
          · simp only [stepSrc, ↓reduceIte] at hsS
            simp [stepA, (hsrc_mark e).2 hsS]
        simp only [hsS, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, hsA1]
        omega
      · simp only [hsS, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  have hR_aux : ∀ l : List (M.FwdDarts × Bool),
      walkR c l =
        (((l.map (stepDst M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) +
        (backCnt l : ℤ) + (ordAgainst l : ℤ) := by
    intro l
    induction l with
    | nil => simp [backCnt, ordAgainst]
    | cons s ws ih =>
      dsimp only [backCnt, ordAgainst] at ih ⊢
      rw [walkR_cons, List.map_cons, List.filter_cons, List.filter_cons, List.filter_cons]
      cases s with | mk e b =>
      have hind_e := hind e
      by_cases hs : M.src e ∈ S <;> by_cases ht : M.tgt e ∈ S
      · exact (hind_e ⟨hs, ht⟩).elim
      · have hc := (hsrc_mark e).1 hs
        have hpo : ordPred (e, b) = false := by simp [ordPred, hs]
        rw [hpo]
        cases b <;> simp only [stepR, stepDst, bitInt, hs, ht, hc, Bool.false_eq_true, ↓reduceIte,
          decide_false, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega
      · have hc := (hsrc_mark e).2 ht
        have hpo : ordPred (e, b) = false := by simp [ordPred, ht]
        rw [hpo]
        cases b <;> simp only [stepR, stepDst, bitInt, hs, ht, hc, Bool.false_eq_true, ↓reduceIte,
          decide_false, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega
      · cases b <;> cases hc : c e
        · have hpo : ordPred (e, false) = false := by simp [ordPred, hc]
          rw [hpo]
          simp only [stepR, stepDst, bitInt, ht, hc, Bool.false_eq_true, ↓reduceIte,
            decide_false]
          omega
        · have hpo : ordPred (e, false) = true := by simp [ordPred, hs, ht, hc]
          rw [hpo]
          simp only [stepR, stepDst, bitInt, ht, hc, Bool.false_eq_true, ↓reduceIte,
            decide_false, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
        · have hpo : ordPred (e, true) = true := by simp [ordPred, hs, ht, hc]
          rw [hpo]
          simp only [stepR, stepDst, bitInt, hs, hc, Bool.false_eq_true, ↓reduceIte,
            decide_false, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
        · have hpo : ordPred (e, true) = false := by simp [ordPred, hc]
          rw [hpo]
          simp only [stepR, stepDst, bitInt, hs, hc, Bool.false_eq_true, ↓reduceIte,
            decide_false, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
  have hperm_len :
      ((w.map (stepDst M.src M.tgt)).filter fun x => decide (x ∈ S)).length =
      ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length :=
    ((map_stepDst_perm_map_stepSrc hw).filter _).length_eq
  have hR_eq := hR_aux w
  rw [hperm_len] at hR_eq
  refine ⟨hA_aux w, by omega, ?_⟩
  constructor
  · intro heq
    have hb0 : backCnt w = 0 := by omega
    have ho0 : ordAgainst w = 0 := by omega
    have hfwd : ∀ s ∈ w, s.2 = false := by
      intro s hs
      by_contra hne
      have ht : s.2 = true := Bool.eq_true_of_not_eq_false hne
      have hmem : s ∈ w.filter (fun x => x.2) := List.mem_filter.mpr ⟨hs, ht⟩
      rw [List.eq_nil_of_length_eq_zero hb0] at hmem
      exact List.not_mem_nil hmem
    refine ⟨hfwd, fun s hs hns hnt => ?_⟩
    by_contra hne
    have hct : c s.1 = true := Bool.eq_true_of_not_eq_false hne
    have hsf : s.2 = false := hfwd s hs
    have hmem : s ∈ w.filter (fun x => decide (M.src x.1 ∉ S ∧ M.tgt x.1 ∉ S ∧ c x.1 ≠ x.2)) :=
      List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hns, hnt, by rw [hct, hsf]; decide⟩⟩
    rw [List.eq_nil_of_length_eq_zero ho0] at hmem
    exact List.not_mem_nil hmem
  · rintro ⟨hfwd, hord0⟩
    have hb0 : backCnt w = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs; simp [hfwd s hs]
    have ho0 : ordAgainst w = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs
      simp only [ordPred, decide_eq_true_eq, not_and]
      intro hns hnt hne
      exact hne ((hord0 s hs hns hnt).trans (hfwd s hs).symm)
    omega

/-- Under admissible `(pos, gap)` with `c = true` on `gapReservedSet`, every closed signed walk
visiting `t ≥ 1` marks satisfies `t < walkR c w`! -/
theorem marked_circuit_R_gt_of_admissible_gap (M : OrientedCombMap D) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {pos gap : M.Vertex → ℕ} (hadm : IsAdmissibleGap M S pos gap)
    {c : M.FwdDarts → Bool}
    (hsrc_mark : ∀ e : M.FwdDarts, (M.src e ∈ S → c e = false) ∧ (M.tgt e ∈ S → c e = true))
    (hres : ∀ e : UnmarkedDarts M S, e ∈ gapReservedSet M S gap → c e.1 = true)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hw : IsSignedWalk M.src M.tgt u u w)
    (ht : 1 ≤ ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length) :
    (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) < walkR c w := by
  obtain ⟨_, hge, hiff⟩ := marked_circuit_exact_AR M S hind hsrc_mark hw
  by_contra hnot
  have heq : walkR c w = (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) := by
    omega
  obtain ⟨hfwd, hord0⟩ := hiff.mp heq
  -- Along `w`, `gapRank` is nondecreasing at every step and strictly increases at every mark step!
  have hstep_le : ∀ s ∈ w,
      gapRank M S pos gap (stepSrc M.src M.tgt s) ≤ gapRank M S pos gap (stepDst M.src M.tgt s) ∧
      (stepSrc M.src M.tgt s ∈ S →
        gapRank M S pos gap (stepSrc M.src M.tgt s) < gapRank M S pos gap (stepDst M.src M.tgt s)) := by
    intro s hs
    have hsf := hfwd s hs
    cases s with | mk e b =>
    dsimp only at hsf; subst hsf
    simp only [stepSrc, stepDst, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : M.src e ∈ S
    · have h2 : M.tgt e ∉ S := fun ht' => hind e ⟨h1, ht'⟩
      have hpg := hadm.1 e h1
      simp only [gapRank, h1, h2, ↓reduceIte]
      omega
    · by_cases h2 : M.tgt e ∈ S
      · have hgp := hadm.2 e h2
        simp only [gapRank, h1, h2, ↓reduceIte]
        omega
      · have hcf : c e = false := hord0 (e, false) hs h1 h2
        have hnotF : (⟨e, h1, h2⟩ : UnmarkedDarts M S) ∉ gapReservedSet M S gap := fun hmem => by
          have hct := hres ⟨e, h1, h2⟩ hmem
          rw [hcf] at hct; exact Bool.noConfusion hct
        simp only [gapReservedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotF
        simp only [gapRank, h1, h2, ↓reduceIte]
        exact ⟨by omega, fun h => h.elim⟩
  have hwalk_rank : ∀ {a b : M.Vertex} {l : List (M.FwdDarts × Bool)},
      IsSignedWalk M.src M.tgt a b l →
      (∀ s ∈ l, gapRank M S pos gap (stepSrc M.src M.tgt s) ≤ gapRank M S pos gap (stepDst M.src M.tgt s)) →
      (∀ s ∈ l, stepSrc M.src M.tgt s ∈ S →
        gapRank M S pos gap (stepSrc M.src M.tgt s) < gapRank M S pos gap (stepDst M.src M.tgt s)) →
      gapRank M S pos gap a ≤ gapRank M S pos gap b ∧
      ((∃ s ∈ l, stepSrc M.src M.tgt s ∈ S) → gapRank M S pos gap a < gapRank M S pos gap b) := by
    intro a b l
    induction l generalizing a with
    | nil =>
      intro hab _ _
      have : a = b := hab; subst this
      exact ⟨le_rfl, fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩
    | cons s ws ih =>
      intro hwl hle hlt
      obtain ⟨hih_le, hih_lt⟩ := ih hwl.2
        (fun x hx => hle x (List.mem_cons_of_mem _ hx))
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      have hs_le := hle s (List.mem_cons_self ..)
      rw [hwl.1] at hs_le
      refine ⟨le_trans hs_le hih_le, ?_⟩
      rintro ⟨s', hs', hs'S⟩
      rcases List.mem_cons.mp hs' with rfl | hs'ws
      · have hs_lt := hlt s' (List.mem_cons_self ..) hs'S
        rw [hwl.1] at hs_lt
        exact lt_of_lt_of_le hs_lt hih_le
      · exact lt_of_le_of_lt hs_le (hih_lt ⟨s', hs'ws, hs'S⟩)
  have hex_mark : ∃ s ∈ w, stepSrc M.src M.tgt s ∈ S := by
    have hne_flt : ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_flt
    rcases List.mem_filter.mp hx with ⟨hxm, hxS⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hxm
    exact ⟨s, hs, of_decide_eq_true hxS⟩
  have hstrict := (hwalk_rank hw (fun s hs => (hstep_le s hs).1)
    (fun s hs => (hstep_le s hs).2)).2 hex_mark
  exact lt_irrefl _ hstrict

/-- Bridge: no monochromatic directed cycle in `flipDigraph ... (fun _ => false)` on a simple map
directly yields `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`. -/
theorem isAcyclicColoring_toDigraph_of_no_mono_dicycle (M : OrientedCombMap D)
    (hS : M.IsSimpleMap)
    (q : M.Vertex → Bool)
    (hno : ∀ (b : Bool) (cyc : List M.Vertex),
      IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) (fun e => hS.1 e.1)) cyc →
      ¬ (∀ v ∈ cyc, q v = b)) :
    (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0) := by
  intro i v htg
  let T : Finset M.Vertex := Finset.univ.filter fun x => (if q x then (1 : Fin 2) else 0) = i
  obtain ⟨k₀, f₀, hk₀, hf₀0, hf₀k, hstep₀⟩ :=
    (HoleRotation.Digraph.transGen_iff_exists_walk).mp htg
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ f : ℕ → M.Vertex,
      f k = f 0 ∧ ∀ j < k, (M.toDigraph hS).stepIn T (f j) (f (j + 1)) :=
    ⟨k₀, hk₀, f₀, hf₀k.trans hf₀0.symm, hstep₀⟩
  let k := Nat.find hex
  obtain ⟨hk_pos, f, hfk, hstep⟩ := Nat.find_spec hex
  have hk_min : ∀ m < k, 0 < m →
      ¬ ∃ g : ℕ → M.Vertex, g m = g 0 ∧ ∀ j < m, (M.toDigraph hS).stepIn T (g j) (g (j + 1)) :=
    fun m hmk hm0 hg => Nat.find_min hex hmk ⟨hm0, hg⟩
  -- Minimality of `k` forces `f 0, ..., f (k - 1)` to be pairwise distinct!
  have hinj : ∀ a b : ℕ, a < k → b < k → f a = f b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    exact hk_min (b - a) (by omega) (by omega)
      ⟨fun j => f (a + j), by dsimp only; rw [Nat.add_sub_of_le (le_of_lt hlt), Nat.add_zero]; exact hab.symm,
       fun j hj => by simpa [Nat.add_assoc] using hstep (a + j) (by omega)⟩
  let cyc : List M.Vertex := (List.range k).map f
  have hcyc_ne : cyc ≠ [] := by
    simp only [cyc, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  have hcyc_nd : cyc.Nodup := List.nodup_range.map_on fun a ha b hb hab =>
    hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb) hab
  let Dpr := flipDigraph M.src M.tgt (fun _ => false) (fun e => hS.1 e.1)
  have hadj_lift : ∀ x y : M.Vertex, (M.toDigraph hS).adj x y → Dpr.adj x y := by
    rintro x y ⟨e, hs, ht⟩; exact ⟨e, hs, ht⟩
  have hcyc_walk : IsDirWalk Dpr cyc := by
    have haux : ∀ (m s : ℕ), s + m ≤ k →
        IsDirWalk Dpr ((List.range m).map fun j => f (s + j)) := by
      intro m
      induction m with
      | zero => intro _ _; simp [IsDirWalk]
      | succ m ih =>
        intro s hsm
        cases m with
        | zero => simp [IsDirWalk]
        | succ m' =>
          have hLHS : ((List.range (m' + 2)).map fun j => f (s + j)) =
              f s :: f (s + 1) :: ((List.range m').map fun j => f (s + 2 + j)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map,
              List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
            exact List.map_congr_left fun j _ => congrArg f (by omega)
          have hRHS : ((List.range (m' + 1)).map fun j => f (s + 1 + j)) =
              f (s + 1) :: ((List.range m').map fun j => f (s + 2 + j)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
            exact List.map_congr_left fun j _ => congrArg f (by omega)
          rw [hLHS]
          exact ⟨hadj_lift _ _ (hstep s (by omega)).2.2, hRHS ▸ ih (s + 1) (by omega)⟩
    simpa [cyc] using haux k 0 (by omega)
  have hhead : cyc.head hcyc_ne = f 0 := by
    cases hk : k with
    | zero => omega
    | succ k' => simp [cyc, hk, List.range_succ_eq_map]
  have hlast : cyc.getLast hcyc_ne = f (k - 1) := by
    cases hk : k with
    | zero => omega
    | succ k' => simp [cyc, hk, List.range_succ]
  have hclose : Dpr.adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
    rw [hhead, hlast]
    have hs := hstep (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), hfk] at hs
    exact hadj_lift _ _ hs.2.2
  have hdc : IsDirCycle Dpr cyc := ⟨hcyc_ne, hcyc_nd, hcyc_walk, hclose⟩
  let b : Bool := decide (i = 1)
  refine hno b cyc hdc fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj_lt : j < k := List.mem_range.mp hj
  have hmemT : f j ∈ T := (hstep j hj_lt).1
  have hcol := (Finset.mem_filter.mp hmemT).2
  fin_cases i <;> cases hq : q (f j) <;> simp [b, hq] at hcol ⊢

/-- Helper: acyclicity of reversing a color class `col e = i` certifies that the flipped dual has
no dual dicut (i.e., is strongly connected). -/
lemma no_dual_dicut_of_acyclic_flip (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (flip : M.FwdDarts → Bool)
    (hacyc : ∀ cyc : List M.Vertex, ¬ IsDirCycle (flipDigraph M.src M.tgt flip hloop) cyc) :
    ∀ U : Finset M.Face, ¬ (reorientMap M flip).IsDualDicutShore U := by
  intro U hU
  let M' := reorientMap M flip
  have hdc : M'.IsDicycle (M'.dualOutDarts U) := M'.dual_dicut_is_dicycle hconn hU
  obtain ⟨C₀, _, hC₀⟩ := M'.exists_simple_dicycle_subset hdc
  obtain ⟨u, w, hsc, _, hfl⟩ := simpleDicycle_to_simpleCircuit_reorient M flip hC₀
  let cyc : List M.Vertex := w.map (stepSrc M.src M.tgt)
  have hne : cyc ≠ [] := by simp [cyc, hsc.1]
  have hstep_adj : ∀ s ∈ w, (flipDigraph M.src M.tgt flip hloop).adj
      (stepSrc M.src M.tgt s) (stepDst M.src M.tgt s) := by
    intro s hs
    have hsf := hfl s hs
    cases s with | mk e b =>
    dsimp only at hsf; subst hsf
    exact ⟨e, by cases flip e <;> rfl, by cases flip e <;> rfl⟩
  have hwalk : IsDirWalk (flipDigraph M.src M.tgt flip hloop) cyc := by
    have haux : ∀ {a b : M.Vertex} {l : List (M.FwdDarts × Bool)},
        IsSignedWalk M.src M.tgt a b l →
        (∀ s ∈ l, (flipDigraph M.src M.tgt flip hloop).adj (stepSrc M.src M.tgt s) (stepDst M.src M.tgt s)) →
        IsDirWalk (flipDigraph M.src M.tgt flip hloop) (l.map (stepSrc M.src M.tgt)) := by
      intro a b l
      induction l generalizing a with
      | nil => intro _ _; trivial
      | cons s ws ih =>
        intro hwl hadj
        cases ws with
        | nil => trivial
        | cons s' ws' =>
          refine ⟨?_, ih hwl.2 (fun x hx => hadj x (List.mem_cons_of_mem _ hx))⟩
          have h1 := hadj s (List.mem_cons_self ..)
          rw [hwl.2.1]; exact h1
    exact haux hsc.2.1 hstep_adj
  have hclose : (flipDigraph M.src M.tgt flip hloop).adj (cyc.getLast hne) (cyc.head hne) := by
    have hgl : cyc.getLast hne = stepSrc M.src M.tgt (w.getLast hsc.1) := by
      simp only [cyc, List.getLast_map]
    have hhd : cyc.head hne = u := by
      cases w with
      | nil => exact (hsc.1 rfl).elim
      | cons s ws => simp [cyc, hsc.2.1.1]
    have hlast_dst : stepDst M.src M.tgt (w.getLast hsc.1) = u := by
      have haux : ∀ {a b : M.Vertex} {l : List (M.FwdDarts × Bool)} (hl : l ≠ []),
          IsSignedWalk M.src M.tgt a b l → stepDst M.src M.tgt (l.getLast hl) = b := by
        intro a b l
        induction l generalizing a with
        | nil => intro hl _; exact (hl rfl).elim
        | cons s ws ih =>
          intro _ hwl
          cases ws with
          | nil => exact hwl.2
          | cons s' ws' =>
            rw [List.getLast_cons (List.cons_ne_nil s' ws')]
            exact ih (List.cons_ne_nil s' ws') hwl.2
      exact haux hsc.1 hsc.2.1
    rw [hgl, hhd]
    have hlast_adj := hstep_adj _ (List.getLast_mem hsc.1)
    rwa [hlast_dst] at hlast_adj
  exact hacyc cyc ⟨hne, hsc.2.2.1, hwalk, hclose⟩

/-- **Theorem 1 — Exact Ordered-Gap Equivalence (`ordered_gaps_existence_iff`):**
For a prescribed valid even error vector `e` on a connected planar loopless digon-free oriented map
with independent mark set `S`, an ordinary orientation `dirL` realizing `demandOfError M S e`
such that `c := combineMarkOrd M S dirL` satisfies:
- `1 ≤ walkA c w` and `2 ≤ walkR c w` on all ordinary simple circuits, and
- `t < walkR c w` on every simple circuit through `t ≥ 1` marks,
exists IF AND ONLY IF:
1. `(4)` (`3 - walkK w ≤ e(X) ≤ 2 * walkK w - 6`) holds on all simple ordinary circuits, AND
2. there exist admissible mark positions `pos` and ordinary gaps `gap` satisfying `(6)`
   (`0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, e U` on all contracted shores `X`). -/
theorem ordered_gaps_existence_iff (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e) :
    (∃ dirL : UnmarkedDarts M S → Bool,
      (∀ U : FaceGroup M S,
        (oriOutDeg (dSrcL M S) (dDstL M S) dirL U : ℤ) = demandOfError M S e U) ∧
      (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        1 ≤ walkA (combineMarkOrd M S dirL) w ∧ 2 ≤ walkR (combineMarkOrd M S dirL) w) ∧
      (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        let t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
        1 ≤ t → (t : ℤ) < walkR (combineMarkOrd M S dirL) w)) ↔
    ((∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
          3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6) ∧
     (∃ pos gap : M.Vertex → ℕ,
        IsAdmissibleGap M S pos gap ∧
        ∀ X : Finset (FaceGroup M S),
          0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, e U)) := by
  constructor
  · rintro ⟨dirL, hdir, hordAR, hmarkR⟩
    let c := combineMarkOrd M S dirL
    have h4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
          3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6 := by
      intro u w hsc hord X hmf hmt
      obtain ⟨X', _, _, hmf', hmt', _, h3A, h3R, _⟩ :=
        ordinary_circuit_exact_AR_identities M hconn hP S he hdir hsc hord
      have hX_eq : X = X' :=
        groupShore_eq_of_same_circuit_boundary M hconn S hsc.1 hmf hmt hmf' hmt'
      subst hX_eq
      obtain ⟨hA1, hR2⟩ := hordAR u w hsc hord
      omega
    -- Build digraph `J` of all spokes + ordinary bit-0 arcs and prove `J` is acyclic!
    let J : DATG.Core.Coverage.Digraph M.Vertex :=
      { adj := fun x y => ∃ ed : M.FwdDarts, M.src ed = x ∧ M.tgt ed = y ∧
          (M.src ed ∈ S ∨ M.tgt ed ∈ S ∨ c ed = false)
        loopless := fun x ⟨ed, hs, ht, _⟩ => hloop ed (hs.trans ht.symm) }
    have hJ_acyc : ∀ cyc : List M.Vertex, ¬ IsDirCycle J cyc := by
      intro cyc hcyc
      -- Lift `cyc` specifically using `J`-arcs into a forward simple circuit!
      have hliftJ : ∀ {p : List M.Vertex} (hp : p ≠ []), IsDirWalk J p →
          ∃ w : List (M.FwdDarts × Bool),
            IsSignedWalk M.src M.tgt (p.head hp) (p.getLast hp) w ∧
            (∀ s ∈ w, s.2 = false ∧ (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S ∨ c s.1 = false)) ∧
            w.map (stepSrc M.src M.tgt) = p.dropLast := by
        intro p
        induction p with
        | nil => intro hp _; exact (hp rfl).elim
        | cons a rest ih =>
          intro _ hwJ
          cases rest with
          | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
          | cons b t =>
            obtain ⟨ed, hs, ht, hJarc⟩ := hwJ.1
            obtain ⟨w', hw', hJ', hmap'⟩ := ih (List.cons_ne_nil b t) hwJ.2
            refine ⟨(ed, false) :: w', ⟨hs, by simpa [stepDst, ht] using hw'⟩, ?_, ?_⟩
            · intro s hmem; rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact ⟨rfl, hJarc⟩
              · exact hJ' s hmem'
            · simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), stepSrc, hs, hmap']
      rcases hcyc with ⟨hne, hnd, hwJ, ⟨edL, hsL, htL, hJL⟩⟩
      obtain ⟨w₁, hw₁, hJ₁, hmap₁⟩ := hliftJ hne hwJ
      let w : List (M.FwdDarts × Bool) := w₁ ++ [(edL, false)]
      have hw_walk : IsSignedWalk M.src M.tgt (cyc.head hne) (cyc.head hne) w :=
        isSignedWalk_append hw₁ ⟨hsL, by simp [IsSignedWalk, stepDst, htL]⟩
      have hw_map : w.map (stepSrc M.src M.tgt) = cyc := by
        simp only [w, List.map_append, List.map_cons, List.map_nil, hmap₁, stepSrc,
          Bool.false_eq_true, ↓reduceIte, hsL]
        exact List.dropLast_append_getLast hne
      have hw_J : ∀ s ∈ w, s.2 = false ∧ (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S ∨ c s.1 = false) := by
        intro s hs; rcases List.mem_append.mp hs with h1 | h2
        · exact hJ₁ s h1
        · rw [List.mem_singleton.mp h2]; exact ⟨rfl, hJL⟩
      have hw_ndE : (w.map Prod.fst).Nodup := by
        have hinj_src : ∀ s₁ ∈ w, ∀ s₂ ∈ w, s₁.1 = s₂.1 → stepSrc M.src M.tgt s₁ = stepSrc M.src M.tgt s₂ := by
          intro s₁ h1 s₂ h2 heq
          rw [stepSrc, stepSrc, (hw_J s₁ h1).1, (hw_J s₂ h2).1, heq]
        have hndV : (w.map (stepSrc M.src M.tgt)).Nodup := hw_map ▸ hnd
        rw [List.nodup_iff_injective_get] at hndV ⊢
        intro i j hij
        have h1 : (w.get (i.cast (List.length_map _))).1 = (w.get (j.cast (List.length_map _))).1 := by
          simpa using hij
        have h2 := hinj_src _ (List.get_mem _ _) _ (List.get_mem _ _) h1
        have h3 : (w.map (stepSrc M.src M.tgt)).get (i.cast (by simp)) =
            (w.map (stepSrc M.src M.tgt)).get (j.cast (by simp)) := by
          simpa using h2
        exact Fin.ext (by simpa using congrArg Fin.val (hndV h3))
      have hsc : IsSimpleCircuit M.src M.tgt (cyc.head hne) w :=
        ⟨by simp [w], hw_walk, hw_map ▸ hnd, hw_ndE⟩
      set t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
      by_cases ht0 : t = 0
      · have hav : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S := fun x hx hxS => by
          have hmem : x ∈ (w.map (stepSrc M.src M.tgt)).filter fun y => decide (y ∈ S) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true hxS⟩
          rw [List.eq_nil_of_length_eq_zero ht0] at hmem; exact List.not_mem_nil hmem
        have hR0 : walkR c w = 0 := by
          suffices ∀ l : List (M.FwdDarts × Bool), (∀ s ∈ l, s.2 = false ∧ c s.1 = false) → walkR c l = 0 from
            this w fun s hs => ⟨(hw_J s hs).1, by
              have hns : M.src s.1 ∉ S := by
                have h1 := hav (stepSrc M.src M.tgt s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
                simpa [stepSrc, (hw_J s hs).1] using h1
              have hnt : M.tgt s.1 ∉ S := by
                have h1 := hav (stepDst M.src M.tgt s) (stepDst_mem_map_stepSrc_of_closed hw_walk hs)
                simpa [stepDst, (hw_J s hs).1] using h1
              rcases (hw_J s hs).2 with h | h | h
              · exact (hns h).elim
              · exact (hnt h).elim
              · exact h⟩
          intro l hl; induction l with
          | nil => rfl
          | cons s ws ih =>
            have h1 := hl s (List.mem_cons_self ..)
            simp [walkR_cons, stepR, h1.1, h1.2, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        have hR2 := (hordAR _ _ hsc hav).2
        dsimp only [c] at hR0; omega
      · have hR_eq := (marked_circuit_exact_AR M S hind (combineMarkOrd_marked M S hind dirL) hw_walk).2.2.mpr
          ⟨fun s hs => (hw_J s hs).1, fun s hs hns hnt => by
            rcases (hw_J s hs).2 with h | h | h
            · exact (hns h).elim
            · exact (hnt h).elim
            · exact h⟩
        have hgt := hmarkR _ _ hsc (by omega)
        omega
    obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (Fintype.card M.Vertex) J rfl hJ_acyc
    let pos : M.Vertex → ℕ := fun v => (ord v).1
    let gap : M.Vertex → ℕ := fun v => (ord v).1
    have hadm : IsAdmissibleGap M S pos gap := by
      refine ⟨fun ed hs => ?_, fun ed ht => ?_⟩
      · have hlt := hord (M.src ed) (M.tgt ed) ⟨ed, rfl, rfl, Or.inl hs⟩
        dsimp only [pos, gap]; omega
      · exact hord (M.src ed) (M.tgt ed) ⟨ed, rfl, rfl, Or.inr (Or.inl ht)⟩
    have hdir_F : ∀ ed ∈ gapReservedSet M S gap, dirL ed = true := by
      intro ed hed
      have hlt : (ord (M.tgt ed.1)).1 < (ord (M.src ed.1)).1 := (Finset.mem_filter.mp hed).2
      by_contra hne
      have hcf : dirL ed = false := Bool.eq_false_iff.mpr hne
      have hce : c ed.1 = false := (combineMarkOrd_unmarked M S dirL ed).trans hcf
      have hgt := hord (M.src ed.1) (M.tgt ed.1) ⟨ed.1, rfl, rfl, Or.inr (Or.inr hce)⟩
      omega
    exact ⟨h4, pos, gap, hadm,
      (exists_ordinary_orientation_with_reserved_iff M S he (gapReservedSet M S gap)).mp
        ⟨dirL, hdir_F, hdir⟩⟩
  · rintro ⟨h4, pos, gap, hadm, h6⟩
    obtain ⟨dirL, hdir_F, hdir⟩ :=
      (exists_ordinary_orientation_with_reserved_iff M S he (gapReservedSet M S gap)).mpr h6
    refine ⟨dirL, hdir, ?_, ?_⟩
    · intro u w hsc hord
      obtain ⟨X, _, _, hmf, hmt, _, h3A, h3R, _⟩ :=
        ordinary_circuit_exact_AR_identities M hconn hP S he hdir hsc hord
      obtain ⟨hlo, hhi⟩ := h4 u w hsc hord X hmf hmt
      omega
    · intro u w hsc
      dsimp only
      intro ht
      exact marked_circuit_R_gt_of_admissible_gap M S hind hadm
        (combineMarkOrd_marked M S hind dirL)
        (fun ed hed => (combineMarkOrd_unmarked M S dirL ed).trans (hdir_F ed hed))
        hsc.2.1 ht

/-- **Theorem 1 — Master Ordered-Gap Synthesis (`ordered_gaps_exact_orders_and_simultaneous_dicoloring`):**
Under prescribed valid even errors `e` satisfying `(4)` on simple ordinary circuits and admissible
positions/gaps `(pos, gap)` satisfying `(6)` on all contracted shores `X`:
1. produces a 3-way arc partition `col : M.FwdDarts → Fin 3` whose three single-class reversals
   are all acyclic (and whose three flipped duals have no dual dicuts — three dual strong flips)
   AND three linear orders `ord : Fin 3 → M.Vertex ≃ Fin |V|` giving every arc **exactly 2**
   forward votes, AND
2. produces ONE fixed ordinary coloring `p : M.Vertex → Bool` whose extension to **EVERY**
   precoloring `q` of `S` has no monochromatic directed cycle (and yields
   `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2` whenever `M` is simple)! -/
theorem ordered_gaps_exact_orders_and_simultaneous_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (h4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6)
    (pos gap : M.Vertex → ℕ) (hadm : IsAdmissibleGap M S pos gap)
    (h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, e U) :
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS : M.IsSimpleMap,
          (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) := by
  obtain ⟨dirL, hdir, hordAR, hmarkR⟩ :=
    (ordered_gaps_existence_iff M hconn hP hloop S hind he).mpr ⟨h4, pos, gap, hadm, h6⟩
  let c := combineMarkOrd M S dirL
  have hsrc_mark := combineMarkOrd_marked M S hind dirL
  have hA : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 1 ≤ walkA c w := by
    intro u w hsc
    set t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
    by_cases ht0 : t = 0
    · have hav : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S := fun x hx hxS => by
        have hmem : x ∈ (w.map (stepSrc M.src M.tgt)).filter fun y => decide (y ∈ S) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true hxS⟩
        rw [List.eq_nil_of_length_eq_zero ht0] at hmem; exact List.not_mem_nil hmem
      exact (hordAR u w hsc hav).1
    · have hge := (marked_circuit_exact_AR M S hind hsrc_mark hsc.2.1).1
      dsimp only [c]; omega
  have hR : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 2 ≤ walkR c w := by
    intro u w hsc
    set t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
    by_cases ht0 : t = 0
    · have hav : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S := fun x hx hxS => by
        have hmem : x ∈ (w.map (stepSrc M.src M.tgt)).filter fun y => decide (y ∈ S) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true hxS⟩
        rw [List.eq_nil_of_length_eq_zero ht0] at hmem; exact List.not_mem_nil hmem
      exact (hordAR u w hsc hav).2
    · have hgt := hmarkR u w hsc (by omega)
      dsimp only [c]; omega
  have heven : ∀ u w, IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → Even (walkR c w) := fun u w hsc hord =>
    (ordinary_circuit_exact_AR_identities M hconn hP S he hdir hsc hord).choose_spec.2.2.2.2.2.2.2
  obtain ⟨p, hp⟩ := exists_ordinary_bit_of_even_R S heven
  obtain ⟨col, ord, hacyc, hord_dir, hvote⟩ :=
    split_of_marked_cost hA hR hp (fun u w hsc ht => by
      have ht' : 2 ≤ ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
        convert ht
      have hgt := hmarkR u w hsc (by omega)
      convert hgt)
  obtain ⟨hd01, hd0S, hd1S, hcov, hno0, hno1, hq_all⟩ :=
    simultaneous_dicoloring_of_marked_sources hloop hind hsrc_mark hp
      (fun u w hsc _ hav => by have := (hordAR u w hsc hav).2; omega)
      (fun u w hsc _ ht => by
        have hgt := hmarkR u w hsc (by convert ht)
        convert hgt)
  refine ⟨⟨col, ord, hacyc, fun i => no_dual_dicut_of_acyclic_flip M hconn hloop _ (hacyc i),
    hord_dir, hvote⟩, p, hd01, hd0S, hd1S, hcov, hno0, hno1, fun q hq => ⟨hq_all q hq, fun hS => ?_⟩⟩
  exact isAcyclicColoring_toDigraph_of_no_mono_dicycle M hS q (hq_all q hq)

/-- **Theorem 1 — Coloring-Only Variant (`ordered_gaps_simultaneous_dicoloring_only`):**
Drops the ordinary `A ≥ 1` lower bound (`3 - K ≤ e(X)`), retaining only `e(X) ≤ 2 * K - 6`
(equivalently `R ≥ 2` on ordinary simple circuits) and `(6)` for admissible `(pos, gap)`, and
still produces ONE fixed ordinary coloring `p` extending every simultaneous precoloring of `S`
to an acyclic 2-coloring! -/
theorem ordered_gaps_simultaneous_dicoloring_only (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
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
    ∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS : M.IsSimpleMap,
          (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0))) := by
  obtain ⟨dirL, hdir_F, hdir⟩ :=
    (exists_ordinary_orientation_with_reserved_iff M S he (gapReservedSet M S gap)).mpr h6
  let c := combineMarkOrd M S dirL
  have hsrc_mark := combineMarkOrd_marked M S hind dirL
  have hord_R2 : ∀ u w, IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → 2 ≤ walkR c w := by
    intro u w hsc hord
    obtain ⟨X, _, _, hmf, hmt, _, _, h3R, _⟩ :=
      ordinary_circuit_exact_AR_identities M hconn hP S he hdir hsc hord
    have hhi := hR_upper u w hsc hord X hmf hmt
    dsimp only [c]; omega
  have heven : ∀ u w, IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → Even (walkR c w) := fun u w hsc hord =>
    (ordinary_circuit_exact_AR_identities M hconn hP S he hdir hsc hord).choose_spec.2.2.2.2.2.2.2
  obtain ⟨p, hp⟩ := exists_ordinary_bit_of_even_R S heven
  obtain ⟨hd01, hd0S, hd1S, hcov, hno0, hno1, hq_all⟩ :=
    simultaneous_dicoloring_of_marked_sources hloop hind hsrc_mark hp
      (fun u w hsc _ hav => by have := hord_R2 u w hsc hav; dsimp only [c] at this; omega)
      (fun u w hsc _ ht => by
        have hgt := marked_circuit_R_gt_of_admissible_gap M S hind hadm hsrc_mark
          (fun ed hed => (combineMarkOrd_unmarked M S dirL ed).trans (hdir_F ed hed)) hsc.2.1 (by convert ht)
        convert hgt)
  exact ⟨p, hd01, hd0S, hd1S, hcov, hno0, hno1, fun q hq =>
    ⟨hq_all q hq, fun hS => isAcyclicColoring_toDigraph_of_no_mono_dicycle M hS q (hq_all q hq)⟩⟩

end OrderedGaps

/-! ## Section 3: Two-Gap Capacities, Integral Dual Transshipment & Neutral Cluster Routing -/

section TwoGapTransshipment

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A two-gap partition set `P ⊆ O`: disjoint from `S`, containing every out-neighbor of `S`,
and containing no in-neighbor of `S`. -/
def IsTwoGapSet (M : OrientedCombMap D) (S P : Finset M.Vertex) : Prop :=
  (∀ v ∈ P, v ∉ S) ∧
  (∀ e : M.FwdDarts, M.src e ∈ S → M.tgt e ∈ P) ∧
  (∀ e : M.FwdDarts, M.tgt e ∈ S → M.src e ∉ P)

/-- Constant mark position `1` for a two-gap block. -/
def twoGapPos (M : OrientedCombMap D) (_ : M.Vertex) : ℕ := 1

/-- Two-gap ordinary assignment: `1` on `P`, `0` on `O \ P`. -/
noncomputable def twoGapAssign (M : OrientedCombMap D) (P : Finset M.Vertex) (v : M.Vertex) : ℕ :=
  if v ∈ P then 1 else 0

/-- Reserved ordinary arcs `F_P` for a two-gap set `P`: ordinary arcs going `P → O \ P`. -/
noncomputable def twoGapReservedSet (M : OrientedCombMap D) (S P : Finset M.Vertex) :
    Finset (UnmarkedDarts M S) :=
  gapReservedSet M S (twoGapAssign M P)

lemma isAdmissibleGap_of_twoGap (M : OrientedCombMap D) {S P : Finset M.Vertex}
    (hP : IsTwoGapSet M S P) :
    IsAdmissibleGap M S (twoGapPos M) (twoGapAssign M P) := by
  refine ⟨fun e hs => ?_, fun e ht => ?_⟩
  · simp [twoGapPos, twoGapAssign, hP.2.1 e hs]
  · simp [twoGapPos, twoGapAssign, hP.2.2 e ht]

lemma mem_twoGapReservedSet_iff (M : OrientedCombMap D) (S P : Finset M.Vertex)
    (e : UnmarkedDarts M S) :
    e ∈ twoGapReservedSet M S P ↔ M.src e.1 ∈ P ∧ M.tgt e.1 ∉ P := by
  rw [twoGapReservedSet, gapReservedSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, twoGapAssign]
  by_cases hs : M.src e.1 ∈ P <;> by_cases ht : M.tgt e.1 ∈ P <;> simp [hs, ht]

/-- Under `IsTwoGapSet M S P`, every arc with `src ∈ P` and `tgt ∉ P` is automatically ordinary
(both endpoints avoid `S`). -/
lemma unmarked_of_mem_P_not_mem_P {M : OrientedCombMap D} {S P : Finset M.Vertex}
    (hP : IsTwoGapSet M S P) {e : M.FwdDarts} (hs : M.src e ∈ P) (_ht : M.tgt e ∉ P) :
    M.src e ∉ S ∧ M.tgt e ∉ S :=
  ⟨hP.1 _ hs, fun hts => hP.2.2 e hts hs⟩

/-- **Nonnegative Two-Gap Step Capacity `(8)` (`twoGapStepCap`):**
`q(s) := K(s) - 3 * 1_{backward on F_P} + 1_P(stepDst s) - 1_P(stepSrc s) ∈ {0, 1, 2}`.
Vanishes in BOTH traversal directions precisely on arcs `P → O \ P`. -/
noncomputable def twoGapStepCap (M : OrientedCombMap D) (P : Finset M.Vertex)
    (s : M.FwdDarts × Bool) : ℕ :=
  match s.2 with
  | false =>
    if M.src s.1 ∈ P then
      if M.tgt s.1 ∈ P then 1 else 0
    else
      if M.tgt s.1 ∈ P then 2 else 1
  | true =>
    if M.src s.1 ∈ P then
      if M.tgt s.1 ∈ P then 2 else 0
    else
      if M.tgt s.1 ∈ P then 1 else 2

/-- `twoGapStepCap M P s = 0` iff the underlying arc goes `P → O \ P` (in either traversal sense). -/
lemma twoGapStepCap_eq_zero_iff (M : OrientedCombMap D) (P : Finset M.Vertex)
    (s : M.FwdDarts × Bool) :
    twoGapStepCap M P s = 0 ↔ M.src s.1 ∈ P ∧ M.tgt s.1 ∉ P := by
  cases s with | mk e b =>
  cases b <;> by_cases hs : M.src e ∈ P <;> by_cases ht : M.tgt e ∈ P <;>
    simp [twoGapStepCap, hs, ht]

/-- Exact characterization of unit-cost steps `twoGapStepCap M P s = 1`. -/
lemma twoGapStepCap_eq_one_iff (M : OrientedCombMap D) (P : Finset M.Vertex)
    (s : M.FwdDarts × Bool) :
    twoGapStepCap M P s = 1 ↔
      (s.2 = false ∧ (M.src s.1 ∈ P ↔ M.tgt s.1 ∈ P)) ∨
      (s.2 = true ∧ M.src s.1 ∉ P ∧ M.tgt s.1 ∈ P) := by
  cases s with | mk e b =>
  cases b <;> by_cases hs : M.src e ∈ P <;> by_cases ht : M.tgt e ∈ P <;>
    simp [twoGapStepCap, hs, ht]

/-- Exact integer identity `(8)` for every step `s` under `IsTwoGapSet M S P`. -/
lemma twoGapStepCap_int_identity (M : OrientedCombMap D) {S P : Finset M.Vertex}
    (hP : IsTwoGapSet M S P) (s : M.FwdDarts × Bool) :
    (twoGapStepCap M P s : ℤ) =
      stepK s -
      3 * (if s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S, ⟨s.1, h⟩ ∈ twoGapReservedSet M S P
           then (1 : ℤ) else 0) +
      ((if stepDst M.src M.tgt s ∈ P then (1 : ℤ) else 0) -
       (if stepSrc M.src M.tgt s ∈ P then (1 : ℤ) else 0)) := by
  cases s with | mk e b =>
  have hF_iff : (∃ h : M.src e ∉ S ∧ M.tgt e ∉ S, ⟨e, h⟩ ∈ twoGapReservedSet M S P) ↔
      (M.src e ∈ P ∧ M.tgt e ∉ P) := by
    constructor
    · rintro ⟨h, hm⟩; exact (mem_twoGapReservedSet_iff M S P ⟨e, h⟩).mp hm
    · rintro ⟨hs, ht⟩
      exact ⟨unmarked_of_mem_P_not_mem_P hP hs ht,
        (mem_twoGapReservedSet_iff M S P ⟨e, unmarked_of_mem_P_not_mem_P hP hs ht⟩).mpr ⟨hs, ht⟩⟩
  cases b <;> by_cases hs : M.src e ∈ P <;> by_cases ht : M.tgt e ∈ P
  all_goals
    simp only [twoGapStepCap, stepK, stepSrc, stepDst, Bool.false_eq_true, ↓reduceIte, hs, ht,
      hF_iff, and_true, and_false, not_true_eq_false, not_false_eq_true]
    omega

/-- Along any closed signed walk `w` under `IsTwoGapSet M S P`, the sum of nonnegative step
capacities `twoGapStepCap M P` equals `walkQF M S (twoGapReservedSet M S P) w`! -/
theorem walk_sum_twoGapStepCap_eq_walkQF (M : OrientedCombMap D) {S P : Finset M.Vertex}
    (hP : IsTwoGapSet M S P) {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hw : IsSignedWalk M.src M.tgt u u w) :
    ((w.map (twoGapStepCap M P)).sum : ℤ) = walkQF M S (twoGapReservedSet M S P) w := by
  have hsum_all : ∀ l : List (M.FwdDarts × Bool),
      ((l.map (twoGapStepCap M P)).sum : ℤ) =
        walkQF M S (twoGapReservedSet M S P) l +
        ((l.map fun s => if stepDst M.src M.tgt s ∈ P then (1 : ℤ) else 0).sum -
         (l.map fun s => if stepSrc M.src M.tgt s ∈ P then (1 : ℤ) else 0).sum) := by
    intro l
    induction l with
    | nil => simp [walkQF, walkBF]
    | cons s ws ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      unfold walkQF walkBF
      rw [walkK_cons, List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hst := twoGapStepCap_int_identity M hP s
      by_cases hcond : s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S, ⟨s.1, h⟩ ∈ twoGapReservedSet M S P
      · have hdec : decide (s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S,
            ⟨s.1, h⟩ ∈ twoGapReservedSet M S P) = true := decide_eq_true hcond
        have h1 : (if s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S,
            ⟨s.1, h⟩ ∈ twoGapReservedSet M S P then (1 : ℤ) else 0) = 1 := by simp [hcond]
        rw [h1] at hst
        simp only [hdec, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · have hdec : decide (s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S,
            ⟨s.1, h⟩ ∈ twoGapReservedSet M S P) = false := decide_eq_false hcond
        have h0 : (if s.2 = true ∧ ∃ h : M.src s.1 ∉ S ∧ M.tgt s.1 ∉ S,
            ⟨s.1, h⟩ ∈ twoGapReservedSet M S P then (1 : ℤ) else 0) = 0 := by simp [hcond]
        rw [h0] at hst
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        omega
  have hperm := map_stepDst_perm_map_stepSrc hw
  have hphi_eq :
      (w.map fun s => if stepDst M.src M.tgt s ∈ P then (1 : ℤ) else 0).sum =
      (w.map fun s => if stepSrc M.src M.tgt s ∈ P then (1 : ℤ) else 0).sum := by
    have h1 : (w.map fun s => if stepDst M.src M.tgt s ∈ P then (1 : ℤ) else 0) =
        (w.map (stepDst M.src M.tgt)).map fun v => if v ∈ P then (1 : ℤ) else 0 := by
      simp [List.map_map, Function.comp_def]
    have h2 : (w.map fun s => if stepSrc M.src M.tgt s ∈ P then (1 : ℤ) else 0) =
        (w.map (stepSrc M.src M.tgt)).map fun v => if v ∈ P then (1 : ℤ) else 0 := by
      simp [List.map_map, Function.comp_def]
    rw [h1, h2]
    exact (hperm.map _).sum_eq
  rw [hsum_all w, hphi_eq, sub_self, add_zero]

/-- Corollary: `walkQF ≥ 0` on every closed signed walk under `IsTwoGapSet M S P`. -/
lemma walkQF_nonneg_of_twoGap (M : OrientedCombMap D) {S P : Finset M.Vertex}
    (hP : IsTwoGapSet M S P) {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hw : IsSignedWalk M.src M.tgt u u w) :
    0 ≤ walkQF M S (twoGapReservedSet M S P) w := by
  rw [← walk_sum_twoGapStepCap_eq_walkQF M hP hw]
  exact Int.natCast_nonneg _

/-- Non-loop directed dual arcs of the contracted ordinary multigraph `L` (both directions per
non-loop ordinary edge). -/
abbrev DualArc (M : OrientedCombMap D) (S : Finset M.Vertex) :=
  { p : UnmarkedDarts M S × Bool // dSrcL M S p.1 ≠ dDstL M S p.1 }

/-- Capacitated dual transshipment `MultiDigraph` on `FaceGroup M S`.
Arc `(e, false)` runs `dSrcL e → dDstL e`; arc `(e, true)` runs `dDstL e → dSrcL e`. -/
noncomputable def dualTransDigraph (M : OrientedCombMap D) (S : Finset M.Vertex) :
    MultiDigraph (FaceGroup M S) (DualArc M S) where
  src a := if a.1.2 then dDstL M S a.1.1 else dSrcL M S a.1.1
  tgt a := if a.1.2 then dSrcL M S a.1.1 else dDstL M S a.1.1
  loopless a := by
    cases h : a.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact a.2
    · exact Ne.symm a.2

/-- Reversal involution on `DualArc M S`. -/
noncomputable def dualArcRev {M : OrientedCombMap D} {S : Finset M.Vertex}
    (a : DualArc M S) : DualArc M S :=
  ⟨(a.1.1, !a.1.2), a.2⟩

lemma dualArcRev_invol {M : OrientedCombMap D} {S : Finset M.Vertex} (a : DualArc M S) :
    dualArcRev (dualArcRev a) = a := by
  apply Subtype.ext; apply Prod.ext; · rfl
  · simp [dualArcRev]

lemma dualArcRev_src {M : OrientedCombMap D} {S : Finset M.Vertex} (a : DualArc M S) :
    (dualTransDigraph M S).src (dualArcRev a) = (dualTransDigraph M S).tgt a := by
  cases h : a.1.2 <;> simp [dualTransDigraph, dualArcRev, h]

lemma dualArcRev_tgt {M : OrientedCombMap D} {S : Finset M.Vertex} (a : DualArc M S) :
    (dualTransDigraph M S).tgt (dualArcRev a) = (dualTransDigraph M S).src a := by
  cases h : a.1.2 <;> simp [dualTransDigraph, dualArcRev, h]

/-- Directed dual arc capacity induced by `twoGapStepCap` `(8)`. -/
noncomputable def dualArcCap (M : OrientedCombMap D) (S P : Finset M.Vertex)
    (a : DualArc M S) : ℕ :=
  twoGapStepCap M P (a.1.1.1, a.1.2)

/-- **Exact Dual Cut Capacity Identity (`shore_twoGapCutCap_eq_shoreQF`):**
On any connected oriented map `M` with `IsTwoGapSet M S P`, for EVERY group shore
`X : Finset (FaceGroup M S)`, the outgoing dual cut capacity `cutCap (dualTransDigraph M S)
(dualArcCap M S P) X` equals `shoreQF M S (twoGapReservedSet M S P) X`! -/
theorem shore_twoGapCutCap_eq_shoreQF (M : OrientedCombMap D)
    (hconn : M.numComps = 1) {S P : Finset M.Vertex} (hP : IsTwoGapSet M S P)
    (X : Finset (FaceGroup M S)) :
    (CutFlow.cutCap (dualTransDigraph M S) (dualArcCap M S P) X : ℤ) =
      shoreQF M S (twoGapReservedSet M S P) X := by
  by_cases hemp : X = ∅
  · subst hemp
    have h0 : CutFlow.dicut (dualTransDigraph M S) ∅ = ∅ := by
      ext a; simp [CutFlow.dicut, CutFlow.outArcs]
    simp [CutFlow.cutCap, h0, shoreQF, shoreKL, dualOutL, dualInL, reservedIncomingCount]
  · by_cases hfull : X = Finset.univ
    · subst hfull
      have h0 : CutFlow.dicut (dualTransDigraph M S) Finset.univ = ∅ := by
        ext a; simp [CutFlow.dicut, CutFlow.outArcs]
      simp [CutFlow.cutCap, h0, shoreQF, shoreKL, dualOutL, dualInL, reservedIncomingCount]
    · let U := liftGroupShore M S X
      have hUne : U.Nonempty := (liftGroupShore_nonempty_iff M S X).mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hUnu : U ≠ Finset.univ := fun h => hfull ((liftGroupShore_eq_univ_iff M S X).mp h)
      let flipX : M.FwdDarts → Bool := fun ed =>
        decide (M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U)
      let MX := reorientMap M flipX
      let inv := (reorientFwdEquiv M flipX).symm
      have hMX_in : MX.dualInDarts U = ∅ := by
        ext e'
        simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have heq : e' = reorientFwdEquiv M flipX (inv e') :=
          ((reorientFwdEquiv M flipX).apply_symm_apply e').symm
        rw [heq]
        change ¬ (M.faceOf (reorientFwdEquiv M flipX (inv e')).1 ∉ U ∧
          M.faceOf (M.α (reorientFwdEquiv M flipX (inv e')).1) ∈ U)
        rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
        by_cases h : M.faceOf (inv e').1 ∉ U ∧ M.faceOf (M.α (inv e').1) ∈ U <;> simp [flipX, h]
      have hCX_dc : MX.IsDicycle (MX.dualOutDarts U) :=
        MX.dual_dicut_is_dicycle hconn ⟨hUne, hUnu, hMX_in⟩
      have hCX_iff : ∀ ed : M.FwdDarts,
          reorientFwdEquiv M flipX ed ∈ MX.dualOutDarts U ↔
            (M.faceOf ed.1 ∈ U ∧ M.faceOf (M.α ed.1) ∉ U) ∨
            (M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U) := by
        intro ed
        simp only [OrientedCombMap.dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
        change (M.faceOf (reorientFwdEquiv M flipX ed).1 ∈ U ∧
          M.faceOf (M.α (reorientFwdEquiv M flipX ed).1) ∉ U) ↔ _
        rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
        by_cases h1 : M.faceOf ed.1 ∈ U <;> by_cases h2 : M.faceOf (M.α ed.1) ∈ U <;> simp [flipX, h1, h2]
      -- Along any primal dicycle `C = MX.dualOutDarts U`, `∑_{e' ∈ C} (1_P(tgt e') - 1_P(src e')) = 0`!
      let φ : M.Vertex → ℤ := fun v => if v ∈ P then 1 else 0
      have hphi_zero : ∑ e' ∈ MX.dualOutDarts U, (φ (MX.tgt e') - φ (MX.src e')) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsrc_sum : ∑ e' ∈ MX.dualOutDarts U, φ (MX.src e') =
            ∑ v : MX.Vertex, φ v * (MX.outDegC (MX.dualOutDarts U) v : ℤ) := by
          have h1 := Finset.sum_fiberwise_of_maps_to (s := MX.dualOutDarts U)
            (t := (Finset.univ : Finset MX.Vertex)) (g := MX.src)
            (fun _ _ => Finset.mem_univ _) (fun e' => φ (MX.src e'))
          rw [← h1]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∑ e' ∈ (MX.dualOutDarts U).filter (fun e' => MX.src e' = v), φ (MX.src e') =
              ∑ _e' ∈ (MX.dualOutDarts U).filter (fun e' => MX.src e' = v), φ v :=
            Finset.sum_congr rfl fun e' he' => congrArg φ (Finset.mem_filter.mp he').2
          rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rfl
        have htgt_sum : ∑ e' ∈ MX.dualOutDarts U, φ (MX.tgt e') =
            ∑ v : MX.Vertex, φ v * (MX.inDegC (MX.dualOutDarts U) v : ℤ) := by
          have h1 := Finset.sum_fiberwise_of_maps_to (s := MX.dualOutDarts U)
            (t := (Finset.univ : Finset MX.Vertex)) (g := MX.tgt)
            (fun _ _ => Finset.mem_univ _) (fun e' => φ (MX.tgt e'))
          rw [← h1]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∑ e' ∈ (MX.dualOutDarts U).filter (fun e' => MX.tgt e' = v), φ (MX.tgt e') =
              ∑ _e' ∈ (MX.dualOutDarts U).filter (fun e' => MX.tgt e' = v), φ v :=
            Finset.sum_congr rfl fun e' he' => congrArg φ (Finset.mem_filter.mp he').2
          rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rfl
        rw [hsrc_sum, htgt_sum]
        have heq : ∑ v : MX.Vertex, φ v * (MX.inDegC (MX.dualOutDarts U) v : ℤ) =
            ∑ v : MX.Vertex, φ v * (MX.outDegC (MX.dualOutDarts U) v : ℤ) :=
          Finset.sum_congr rfl fun v _ => by rw [hCX_dc.2 v]
        omega
      -- Biject `CutFlow.dicut (dualTransDigraph M S) X` with `dualOutL M S X ⊔ dualInL M S X`!
      have hdisjL : Disjoint (dualOutL M S X) (dualInL M S X) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
      have hcut_split :
          (CutFlow.cutCap (dualTransDigraph M S) (dualArcCap M S P) X : ℤ) =
            (∑ ed ∈ dualOutL M S X, (twoGapStepCap M P (ed.1, false) : ℤ)) +
            (∑ ed ∈ dualInL M S X, (twoGapStepCap M P (ed.1, true) : ℤ)) := by
        rw [CutFlow.cutCap, Nat.cast_sum]
        let A₀ := (CutFlow.dicut (dualTransDigraph M S) X).filter fun a => a.1.2 = false
        let A₁ := (CutFlow.dicut (dualTransDigraph M S) X).filter fun a => a.1.2 = true
        have hdisjA : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
        have hunionA : A₀ ∪ A₁ = CutFlow.dicut (dualTransDigraph M S) X := by
          ext a; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; cases a.1.2 <;> simp
        rw [← hunionA, Finset.sum_union hdisjA]
        congr 1
        · refine Finset.sum_bij (fun a _ => a.1.1) (fun a ha => ?_) (fun a₁ h1 a₂ h2 heq => ?_)
            (fun ed hed => ?_) (fun a ha => ?_)
          · rcases Finset.mem_filter.mp ha with ⟨hmem, hf⟩
            rcases CutFlow.mem_outArcs.mp hmem with ⟨hs, ht⟩
            simp only [dualTransDigraph, hf, Bool.false_eq_true, ↓reduceIte] at hs ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩
          · have hf1 := (Finset.mem_filter.mp h1).2
            have hf2 := (Finset.mem_filter.mp h2).2
            exact Subtype.ext (Prod.ext heq (hf1.trans hf2.symm))
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, ht⟩
            have hne : dSrcL M S ed ≠ dDstL M S ed := fun h => ht (h ▸ hs)
            refine ⟨⟨(ed, false), hne⟩, Finset.mem_filter.mpr ⟨CutFlow.mem_outArcs.mpr ?_, rfl⟩, rfl⟩
            simp [dualTransDigraph, hs, ht]
          · have hf := (Finset.mem_filter.mp ha).2
            dsimp only [dualArcCap]; rw [hf]
        · refine Finset.sum_bij (fun a _ => a.1.1) (fun a ha => ?_) (fun a₁ h1 a₂ h2 heq => ?_)
            (fun ed hed => ?_) (fun a ha => ?_)
          · rcases Finset.mem_filter.mp ha with ⟨hmem, ht⟩
            rcases CutFlow.mem_outArcs.mp hmem with ⟨h1, h2⟩
            simp only [dualTransDigraph, ht, ↓reduceIte] at h1 h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩
          · have ht1 := (Finset.mem_filter.mp h1).2
            have ht2 := (Finset.mem_filter.mp h2).2
            exact Subtype.ext (Prod.ext heq (ht1.trans ht2.symm))
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, ht⟩
            have hne : dSrcL M S ed ≠ dDstL M S ed := fun h => hs (h.symm ▸ ht)
            refine ⟨⟨(ed, true), hne⟩, Finset.mem_filter.mpr ⟨CutFlow.mem_outArcs.mpr ?_, rfl⟩, rfl⟩
            simp [dualTransDigraph, hs, ht]
          · have ht := (Finset.mem_filter.mp ha).2
            dsimp only [dualArcCap]; rw [ht]
      -- Expand `twoGapStepCap` via `(8)` on `dualOutL` and `dualInL`, and identify the `φ` sum with `hphi_zero`!
      have hout_exp : ∑ ed ∈ dualOutL M S X, (twoGapStepCap M P (ed.1, false) : ℤ) =
          ((dualOutL M S X).card : ℤ) +
          ∑ ed ∈ dualOutL M S X, (φ (M.tgt ed.1) - φ (M.src ed.1)) := by
        have hcongr : ∑ ed ∈ dualOutL M S X, (twoGapStepCap M P (ed.1, false) : ℤ) =
            ∑ ed ∈ dualOutL M S X, ((1 : ℤ) + (φ (M.tgt ed.1) - φ (M.src ed.1))) := by
          refine Finset.sum_congr rfl fun ed _ => ?_
          have h := twoGapStepCap_int_identity M hP (ed.1, false)
          simpa [stepK, stepSrc, stepDst, φ] using h
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hin_exp : ∑ ed ∈ dualInL M S X, (twoGapStepCap M P (ed.1, true) : ℤ) =
          2 * ((dualInL M S X).card : ℤ) - 3 * (reservedIncomingCount M S (twoGapReservedSet M S P) X : ℤ) +
          ∑ ed ∈ dualInL M S X, (φ (M.src ed.1) - φ (M.tgt ed.1)) := by
        have hcongr : ∑ ed ∈ dualInL M S X, (twoGapStepCap M P (ed.1, true) : ℤ) =
            ∑ ed ∈ dualInL M S X,
              (((2 : ℤ) - (if ed ∈ twoGapReservedSet M S P then 3 else 0)) +
                (φ (M.src ed.1) - φ (M.tgt ed.1))) := by
          refine Finset.sum_congr rfl fun ed _ => ?_
          have h := twoGapStepCap_int_identity M hP (ed.1, true)
          have hex_iff : (∃ h' : M.src ed.1 ∉ S ∧ M.tgt ed.1 ∉ S, ⟨ed.1, h'⟩ ∈ twoGapReservedSet M S P) ↔
              ed ∈ twoGapReservedSet M S P :=
            ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨ed.2, hm⟩⟩
          simp only [stepK, stepSrc, stepDst, ↓reduceIte, true_and, hex_iff] at h
          dsimp only [φ]
          by_cases hm : ed ∈ twoGapReservedSet M S P <;> simp only [hm, ↓reduceIte] at h ⊢ <;> omega
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_comm _ (2 : ℤ)]
        have h3 : ∑ ed ∈ dualInL M S X, (if ed ∈ twoGapReservedSet M S P then (3 : ℤ) else 0) =
            3 * (reservedIncomingCount M S (twoGapReservedSet M S P) X : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1; congr 1
          unfold reservedIncomingCount dualInL
          congr 1; ext ed; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [h3]
      -- Show `(∑_{dualOutL} (φ tgt - φ src)) + (∑_{dualInL} (φ src - φ tgt)) = ∑_{MX.dualOutDarts U} (φ MX.tgt - φ MX.src) = 0`!
      have hphi_split :
          (∑ ed ∈ dualOutL M S X, (φ (M.tgt ed.1) - φ (M.src ed.1))) +
          (∑ ed ∈ dualInL M S X, (φ (M.src ed.1) - φ (M.tgt ed.1))) =
          ∑ e' ∈ MX.dualOutDarts U, (φ (MX.tgt e') - φ (MX.src e')) := by
        let E₀ := (MX.dualOutDarts U).filter fun e' => flipX (inv e') = false
        let E₁ := (MX.dualOutDarts U).filter fun e' => flipX (inv e') = true
        have hdisjE : Disjoint E₀ E₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
        have hunionE : E₀ ∪ E₁ = MX.dualOutDarts U := by
          ext e'; simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]; cases flipX (inv e') <;> simp
        rw [← hunionE, Finset.sum_union hdisjE]
        congr 1
        · refine Finset.sum_bij (fun ed _ => reorientFwdEquiv M flipX ed.1) (fun ed hed => ?_)
            (fun _ _ _ _ h => Subtype.ext ((reorientFwdEquiv M flipX).injective h))
            (fun e' he' => ?_) (fun ed hed => ?_)
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, ht⟩
            have h1 : M.faceOf ed.1.1 ∈ U := mem_liftGroupShore.mpr hs
            have h2 : M.faceOf (M.α ed.1.1) ∉ U := fun h => ht (mem_liftGroupShore.mp h)
            refine Finset.mem_filter.mpr ⟨(hCX_iff ed.1).mpr (Or.inl ⟨h1, h2⟩), ?_⟩
            dsimp only [inv]; rw [(reorientFwdEquiv M flipX).symm_apply_apply]; simp [flipX, h1]
          · rcases Finset.mem_filter.mp he' with ⟨hmem, hfl⟩
            have hcr := (hCX_iff (inv e')).mp (by simpa [inv] using hmem)
            have hout_f : M.faceOf (inv e').1 ∈ U ∧ M.faceOf (M.α (inv e').1) ∉ U := by
              rcases hcr with h | h
              · exact h
              · exfalso; simp [flipX, h.1, h.2] at hfl
            have hord := (liftGroupShore_dualOut_dualIn M S X).1 (inv e')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_f⟩)
            refine ⟨⟨inv e', hord⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_liftGroupShore.mp hout_f.1, fun h => hout_f.2 (mem_liftGroupShore.mpr h)⟩,
              (reorientFwdEquiv M flipX).apply_symm_apply e'⟩
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, _⟩
            have h1 : M.faceOf ed.1.1 ∈ U := mem_liftGroupShore.mpr hs
            have hfl : flipX ed.1 = false := by simp [flipX, h1]
            have hts := reorientFwdEquiv_tgt M flipX ed.1
            have hss := reorientFwdEquiv_src M flipX ed.1
            simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hts hss
            rw [hts, hss]
        · refine Finset.sum_bij (fun ed _ => reorientFwdEquiv M flipX ed.1) (fun ed hed => ?_)
            (fun _ _ _ _ h => Subtype.ext ((reorientFwdEquiv M flipX).injective h))
            (fun e' he' => ?_) (fun ed hed => ?_)
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, ht⟩
            have h1 : M.faceOf ed.1.1 ∉ U := fun h => hs (mem_liftGroupShore.mp h)
            have h2 : M.faceOf (M.α ed.1.1) ∈ U := mem_liftGroupShore.mpr ht
            refine Finset.mem_filter.mpr ⟨(hCX_iff ed.1).mpr (Or.inr ⟨h1, h2⟩), ?_⟩
            dsimp only [inv]; rw [(reorientFwdEquiv M flipX).symm_apply_apply]; simp [flipX, h1, h2]
          · rcases Finset.mem_filter.mp he' with ⟨hmem, hfl⟩
            have hcr := (hCX_iff (inv e')).mp (by simpa [inv] using hmem)
            have hin_f : M.faceOf (inv e').1 ∉ U ∧ M.faceOf (M.α (inv e').1) ∈ U := by
              rcases hcr with h | h
              · exfalso; simp [flipX, h.1] at hfl
              · exact h
            have hord := (liftGroupShore_dualOut_dualIn M S X).2.1 (inv e')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_f⟩)
            refine ⟨⟨inv e', hord⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => hin_f.1 (mem_liftGroupShore.mpr h), mem_liftGroupShore.mp hin_f.2⟩,
              (reorientFwdEquiv M flipX).apply_symm_apply e'⟩
          · rcases (Finset.mem_filter.mp hed).2 with ⟨hs, ht⟩
            have h1 : M.faceOf ed.1.1 ∉ U := fun h => hs (mem_liftGroupShore.mp h)
            have h2 : M.faceOf (M.α ed.1.1) ∈ U := mem_liftGroupShore.mpr ht
            have hfl : flipX ed.1 = true := by simp [flipX, h1, h2]
            have hts := reorientFwdEquiv_tgt M flipX ed.1
            have hss := reorientFwdEquiv_src M flipX ed.1
            simp only [hfl, ↓reduceIte] at hts hss
            rw [hts, hss]
      rw [hcut_split, hout_exp, hin_exp]
      unfold shoreQF shoreKL; push_cast
      omega

/-- Every group shore has nonnegative `shoreQF` under `IsTwoGapSet M S P`. -/
lemma shoreQF_nonneg_of_twoGap (M : OrientedCombMap D)
    (hconn : M.numComps = 1) {S P : Finset M.Vertex} (hP : IsTwoGapSet M S P)
    (X : Finset (FaceGroup M S)) :
    0 ≤ shoreQF M S (twoGapReservedSet M S P) X := by
  rw [← shore_twoGapCutCap_eq_shoreQF M hconn hP X]
  exact Int.natCast_nonneg _

/-- **Integral Dual Transshipment Sufficiency & Necessity (`exists_integral_dual_transshipment_iff`):**
For any connected map `M`, two-gap set `P`, and zero-sum integer vector `e : FaceGroup M S → ℤ`,
there exists an integral flow `f : DualArc M S → ℕ` respecting `dualArcCap M S P` of divergence
`CutFlow.div (dualTransDigraph M S) f = -e` IF AND ONLY IF condition `(6)`
(`0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U`) holds on every shore `X`! -/
theorem exists_integral_dual_transshipment_iff (M : OrientedCombMap D)
    (hconn : M.numComps = 1) {S P : Finset M.Vertex} (hP : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (hsum0 : ∑ U : FaceGroup M S, e U = 0) :
    (∃ f : DualArc M S → ℕ,
      (∀ a : DualArc M S, f a ≤ dualArcCap M S P a) ∧
      (∀ U : FaceGroup M S,
        CutFlow.div (dualTransDigraph M S) (fun a => (f a : ℤ)) U = -e U)) ↔
    (∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U) := by
  let DG := dualTransDigraph M S
  let cap := dualArcCap M S P
  constructor
  · rintro ⟨f, hfcap, hfdiv⟩ X
    have hsum_div := CutFlow.sum_div_eq_sub DG (fun a => (f a : ℤ)) X
    have hlhs : ∑ U ∈ X, CutFlow.div DG (fun a => (f a : ℤ)) U = -(∑ U ∈ X, e U) := by
      rw [Finset.sum_congr rfl fun U _ => hfdiv U, Finset.sum_neg_distrib]
    have hout_le : ∑ a ∈ CutFlow.outArcs DG X, (f a : ℤ) ≤ (CutFlow.cutCap DG cap X : ℤ) := by
      rw [CutFlow.cutCap, Nat.cast_sum]
      exact Finset.sum_le_sum fun a _ => Int.ofNat_le.mpr (hfcap a)
    have hin_nn : (0 : ℤ) ≤ ∑ a ∈ CutFlow.inArcs DG X, (f a : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hcap_eq := shore_twoGapCutCap_eq_shoreQF M hconn hP X
    change (CutFlow.cutCap DG cap X : ℤ) = shoreQF M S (twoGapReservedSet M S P) X at hcap_eq
    linarith
  · intro hQF
    -- Build the augmented `src0–snk0` network on `Bool ⊕ FaceGroup M S` and invoke `maxFlow_minCut_integral`!
    let VAug := Bool ⊕ FaceGroup M S
    let AAug := DualArc M S ⊕ FaceGroup M S ⊕ FaceGroup M S
    let src0 : VAug := Sum.inl false
    let snk0 : VAug := Sum.inl true
    let DAug : MultiDigraph VAug AAug :=
      { src := fun a => match a with
          | Sum.inl e' => Sum.inr (DG.src e')
          | Sum.inr (Sum.inl _) => src0
          | Sum.inr (Sum.inr U) => Sum.inr U
        tgt := fun a => match a with
          | Sum.inl e' => Sum.inr (DG.tgt e')
          | Sum.inr (Sum.inl U) => Sum.inr U
          | Sum.inr (Sum.inr _) => snk0
        loopless := fun a => by
          rcases a with e' | (U | U)
          · intro h; exact DG.loopless e' (Sum.inr.inj h)
          · simp [src0]
          · simp [snk0] }
    let capAug : AAug → ℕ := fun a => match a with
      | Sum.inl e' => cap e'
      | Sum.inr (Sum.inl U) => (-e U).toNat
      | Sum.inr (Sum.inr U) => (e U).toNat
    have hpart_e : ∀ U : FaceGroup M S, ((e U).toNat : ℤ) - ((-e U).toNat : ℤ) = e U := fun U => by
      by_cases h : 0 ≤ e U
      · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega)]; omega
      · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; omega
    let Stot : ℕ := ∑ U : FaceGroup M S, (-e U).toNat
    let Dtot : ℕ := ∑ U : FaceGroup M S, (e U).toNat
    have hSD_eq : Stot = Dtot := by
      have hZ : (Dtot : ℤ) - (Stot : ℤ) = 0 := by
        dsimp only [Dtot, Stot]
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun U _ => hpart_e U, hsum0]
      omega
    have hsrc_ne_snk : src0 ≠ snk0 := fun h => Bool.noConfusion (Sum.inl.inj h)
    obtain ⟨g, W, hg_flow, hsrcW, hsnkW, hval_eq⟩ :=
      maxFlow_minCut_integral DAug capAug hsrc_ne_snk
    -- Every `src0–snk0` cut `W` has `cutCap DAug capAug W ≥ Stot` by `(6)`!
    have hW_ge : (Stot : ℤ) ≤ (CutFlow.cutCap DAug capAug W : ℤ) := by
      let X : Finset (FaceGroup M S) := Finset.univ.filter fun U => Sum.inr U ∈ W
      have hcapW : CutFlow.cutCap DAug capAug W =
          CutFlow.cutCap DG cap X +
          (∑ U ∈ Finset.univ.filter (fun U => U ∉ X), (-e U).toNat) +
          (∑ U ∈ X, (e U).toNat) := by
        rw [CutFlow.cutCap]
        let P₁ := (CutFlow.dicut DAug W).filter fun a => a.isLeft
        let P₂ := (CutFlow.dicut DAug W).filter fun a => match a with
          | Sum.inr (Sum.inl _) => true | _ => false
        let P₃ := (CutFlow.dicut DAug W).filter fun a => match a with
          | Sum.inr (Sum.inr _) => true | _ => false
        have hd12 : Disjoint P₁ P₂ := Finset.disjoint_filter.mpr fun a _ h1 h2 => by
          rcases a with _ | (_ | _) <;> simp at h1 h2
        have hd13 : Disjoint P₁ P₃ := Finset.disjoint_filter.mpr fun a _ h1 h2 => by
          rcases a with _ | (_ | _) <;> simp at h1 h2
        have hd23 : Disjoint P₂ P₃ := Finset.disjoint_filter.mpr fun a _ h1 h2 => by
          rcases a with _ | (_ | _) <;> simp at h1 h2
        have hun : P₁ ∪ P₂ ∪ P₃ = CutFlow.dicut DAug W := by
          ext a; simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter]
          rcases a with _ | (_ | _) <;> simp
        rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.sum_union hd12]
        have h1 : CutFlow.cutCap DG cap X = ∑ a ∈ P₁, capAug a := by
          rw [CutFlow.cutCap]
          refine Finset.sum_bij (fun e' _ => Sum.inl e') (fun e' he' => ?_)
            (fun _ _ _ _ h => Sum.inl.inj h) (fun a ha => ?_) (fun _ _ => rfl)
          · rcases CutFlow.mem_outArcs.mp he' with ⟨hs, ht⟩
            refine Finset.mem_filter.mpr ⟨CutFlow.mem_outArcs.mpr ⟨?_, ?_⟩, rfl⟩
            · exact (Finset.mem_filter.mp hs).2
            · intro hmem; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · rcases Finset.mem_filter.mp ha with ⟨hmem, hl⟩
            cases a with
            | inl e' =>
              rcases CutFlow.mem_outArcs.mp hmem with ⟨hs, ht⟩
              refine ⟨e', CutFlow.mem_outArcs.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
                fun h => ht (Finset.mem_filter.mp h).2⟩, rfl⟩
            | inr _ => simp at hl
        have h2 : ∑ U ∈ Finset.univ.filter (fun U => U ∉ X), (-e U).toNat = ∑ a ∈ P₂, capAug a := by
          refine Finset.sum_bij (fun U _ => Sum.inr (Sum.inl U)) (fun U hU => ?_)
            (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fun a ha => ?_) (fun _ _ => rfl)
          · have hnotX : U ∉ X := (Finset.mem_filter.mp hU).2
            refine Finset.mem_filter.mpr ⟨CutFlow.mem_outArcs.mpr ⟨hsrcW, ?_⟩, rfl⟩
            intro hmem; exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · rcases Finset.mem_filter.mp ha with ⟨hmem, htag⟩
            rcases a with _ | (U | _)
            · simp at htag
            · rcases CutFlow.mem_outArcs.mp hmem with ⟨_, ht⟩
              exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ht (Finset.mem_filter.mp h).2⟩, rfl⟩
            · simp at htag
        have h3 : ∑ U ∈ X, (e U).toNat = ∑ a ∈ P₃, capAug a := by
          refine Finset.sum_bij (fun U _ => Sum.inr (Sum.inr U)) (fun U hU => ?_)
            (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h)) (fun a ha => ?_) (fun _ _ => rfl)
          · exact Finset.mem_filter.mpr ⟨CutFlow.mem_outArcs.mpr ⟨(Finset.mem_filter.mp hU).2, hsnkW⟩, rfl⟩
          · rcases Finset.mem_filter.mp ha with ⟨hmem, htag⟩
            rcases a with _ | (_ | U)
            · simp at htag
            · simp at htag
            · rcases CutFlow.mem_outArcs.mp hmem with ⟨hs, _⟩
              exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        rw [h1, h2, h3]
      have hStot_split : (Stot : ℤ) =
          (∑ U ∈ X, ((-e U).toNat : ℤ)) +
          (∑ U ∈ Finset.univ.filter (fun U => U ∉ X), ((-e U).toNat : ℤ)) := by
        dsimp only [Stot]
        have hdisjX : Disjoint X (Finset.univ.filter fun U => U ∉ X) :=
          Finset.disjoint_right.mpr fun U hU => (Finset.mem_filter.mp hU).2
        rw [Nat.cast_sum, ← Finset.sum_union hdisjX]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext U; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => by by_cases h : U ∈ X; exact Or.inl h; exact Or.inr h, fun _ => trivial⟩
      have hdiff_X : (∑ U ∈ X, ((e U).toNat : ℤ)) - (∑ U ∈ X, ((-e U).toNat : ℤ)) = ∑ U ∈ X, e U := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ => hpart_e U
      have hcapX_eq := shore_twoGapCutCap_eq_shoreQF M hconn hP X
      have hqX := hQF X
      have hcapW_Z : (CutFlow.cutCap DAug capAug W : ℤ) =
          (CutFlow.cutCap DG cap X : ℤ) +
          (∑ U ∈ Finset.univ.filter (fun U => U ∉ X), ((-e U).toNat : ℤ)) +
          (∑ U ∈ X, ((e U).toNat : ℤ)) := by
        rw [hcapW]; push_cast; rfl
      change (CutFlow.cutCap DG cap X : ℤ) = shoreQF M S (twoGapReservedSet M S P) X at hcapX_eq
      linarith
    -- Upper bound: `flowVal DAug src0 g ≤ cutCap DAug capAug {src0} = Stot`!
    have hsrc_out_eq : CutFlow.outArcs DAug {src0} =
        Finset.univ.image (fun U : FaceGroup M S => (Sum.inr (Sum.inl U) : AAug)) := by
      ext a
      simp only [CutFlow.mem_outArcs, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases a with e' | (U | U)
      · simp [DAug, src0]
      · exact ⟨fun _ => ⟨U, rfl⟩, fun _ => ⟨rfl, by simp [DAug, src0]⟩⟩
      · simp [DAug, src0]; intro x h; cases h
    have hsrc_in_eq : CutFlow.inArcs DAug {src0} = ∅ := by
      ext a
      simp only [CutFlow.mem_inArcs, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rcases a with e' | (U | U)
      · simp [DAug, src0]
      · simp [DAug, src0]
      · intro _; exact hsrc_ne_snk.symm
    have hsnk_out_eq : CutFlow.outArcs DAug {snk0} = ∅ := by
      ext a
      simp only [CutFlow.mem_outArcs, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rcases a with e' | (U | U)
      · simp [DAug, snk0]
      · intro h; exact (hsrc_ne_snk h).elim
      · simp [DAug, snk0]
    have hsnk_in_eq : CutFlow.inArcs DAug {snk0} =
        Finset.univ.image (fun U : FaceGroup M S => (Sum.inr (Sum.inr U) : AAug)) := by
      ext a
      simp only [CutFlow.mem_inArcs, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases a with e' | (U | U)
      · simp [DAug, snk0]
      · simp [DAug, snk0]; intro x h; cases h
      · exact ⟨fun _ => ⟨U, rfl⟩, fun _ => ⟨by simp [DAug, snk0], rfl⟩⟩
    have hval_src : flowVal DAug src0 g = ∑ U : FaceGroup M S, (g (Sum.inr (Sum.inl U)) : ℤ) := by
      simp only [flowVal, CutFlow.div, hsrc_out_eq, hsrc_in_eq, Finset.sum_empty, sub_zero]
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
    have hval_snk : flowVal DAug src0 g = ∑ U : FaceGroup M S, (g (Sum.inr (Sum.inr U)) : ℤ) := by
      have htot0 := CutFlow.sum_div_univ DAug (fun a => (g a : ℤ))
      have hdiv_snk : CutFlow.div DAug (fun a => (g a : ℤ)) snk0 = -flowVal DAug src0 g := by
        have hsum_pair : ∑ v : VAug, CutFlow.div DAug (fun a => (g a : ℤ)) v =
            CutFlow.div DAug (fun a => (g a : ℤ)) src0 +
            CutFlow.div DAug (fun a => (g a : ℤ)) snk0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({src0, snk0} : Finset VAug))]
          · rw [Finset.sum_pair hsrc_ne_snk]
          · intro v _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hg_flow.2 v hnot.1 hnot.2
        rw [hsum_pair] at htot0
        change flowVal DAug src0 g + CutFlow.div DAug (fun a => (g a : ℤ)) snk0 = 0 at htot0
        omega
      have hdiv_snk2 : CutFlow.div DAug (fun a => (g a : ℤ)) snk0 =
          -(∑ U : FaceGroup M S, (g (Sum.inr (Sum.inr U)) : ℤ)) := by
        simp only [CutFlow.div, hsnk_out_eq, hsnk_in_eq, Finset.sum_empty, zero_sub]
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))]
      omega
    have hsrc_le : ∀ U : FaceGroup M S, g (Sum.inr (Sum.inl U)) ≤ (-e U).toNat :=
      fun U => hg_flow.1 (Sum.inr (Sum.inl U))
    have hsnk_le : ∀ U : FaceGroup M S, g (Sum.inr (Sum.inr U)) ≤ (e U).toNat :=
      fun U => hg_flow.1 (Sum.inr (Sum.inr U))
    have hsrc_sum_eq : ∑ U : FaceGroup M S, g (Sum.inr (Sum.inl U)) = Stot := by
      have hle : ∑ U : FaceGroup M S, g (Sum.inr (Sum.inl U)) ≤ Stot :=
        Finset.sum_le_sum fun U _ => hsrc_le U
      have hge : (Stot : ℤ) ≤ ((∑ U : FaceGroup M S, g (Sum.inr (Sum.inl U)) : ℕ) : ℤ) := by
        conv_rhs => rw [Nat.cast_sum]
        rw [← hval_src, hval_eq]; exact hW_ge
      omega
    have hsnk_sum_eq : ∑ U : FaceGroup M S, g (Sum.inr (Sum.inr U)) = Dtot := by
      have hle : ∑ U : FaceGroup M S, g (Sum.inr (Sum.inr U)) ≤ Dtot :=
        Finset.sum_le_sum fun U _ => hsnk_le U
      have hge : (Dtot : ℤ) ≤ ((∑ U : FaceGroup M S, g (Sum.inr (Sum.inr U)) : ℕ) : ℤ) := by
        conv_rhs => rw [Nat.cast_sum]
        rw [← hval_snk, hval_eq, ← hSD_eq]; exact hW_ge
      omega
    have hsrc_sat : ∀ U : FaceGroup M S, g (Sum.inr (Sum.inl U)) = (-e U).toNat := fun U =>
      (Finset.sum_eq_sum_iff_of_le (fun U' _ => hsrc_le U')).mp hsrc_sum_eq U (Finset.mem_univ U)
    have hsnk_sat : ∀ U : FaceGroup M S, g (Sum.inr (Sum.inr U)) = (e U).toNat := fun U =>
      (Finset.sum_eq_sum_iff_of_le (fun U' _ => hsnk_le U')).mp hsnk_sum_eq U (Finset.mem_univ U)
    -- Restrict `g` to `DualArc M S` and check exact divergence `-e U`!
    refine ⟨fun a => g (Sum.inl a), fun a => hg_flow.1 (Sum.inl a), fun U => ?_⟩
    have hdiv0 : CutFlow.div DAug (fun a => (g a : ℤ)) (Sum.inr U) = 0 :=
      hg_flow.2 (Sum.inr U) (by simp [src0]) (by simp [snk0])
    have houtU : CutFlow.outArcs DAug {Sum.inr U} =
        insert (Sum.inr (Sum.inr U) : AAug)
          ((CutFlow.outArcs DG {U}).image Sum.inl) := by
      ext a
      simp only [CutFlow.mem_outArcs, Finset.mem_singleton, Finset.mem_insert, Finset.mem_image]
      rcases a with e' | (U' | U')
      · constructor
        · rintro ⟨hs, ht⟩
          right
          refine ⟨e', ⟨Sum.inr.inj hs, fun h => ht (congrArg Sum.inr h)⟩, rfl⟩
        · rintro (h | ⟨e'', ⟨hs, ht⟩, heq⟩)
          · cases h
          · cases Sum.inl.inj heq
            exact ⟨congrArg Sum.inr hs, fun h => ht (Sum.inr.inj h)⟩
      · constructor
        · rintro ⟨h, _⟩; cases h
        · rintro (h | ⟨_, _, h⟩) <;> cases h
      · constructor
        · rintro ⟨h, _⟩; left; exact congrArg (fun x => Sum.inr (Sum.inr x)) (Sum.inr.inj h)
        · rintro (h | ⟨_, _, h⟩)
          · exact ⟨congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h)), by simp [DAug, snk0]⟩
          · cases h
    have hinU : CutFlow.inArcs DAug {Sum.inr U} =
        insert (Sum.inr (Sum.inl U) : AAug)
          ((CutFlow.inArcs DG {U}).image Sum.inl) := by
      ext a
      simp only [CutFlow.mem_inArcs, Finset.mem_singleton, Finset.mem_insert, Finset.mem_image]
      rcases a with e' | (U' | U')
      · constructor
        · rintro ⟨hs, ht⟩
          right
          refine ⟨e', ⟨fun h => hs (congrArg Sum.inr h), Sum.inr.inj ht⟩, rfl⟩
        · rintro (h | ⟨e'', ⟨hs, ht⟩, heq⟩)
          · cases h
          · cases Sum.inl.inj heq
            exact ⟨fun h => hs (Sum.inr.inj h), congrArg Sum.inr ht⟩
      · constructor
        · rintro ⟨_, h⟩; left; exact congrArg (fun x => Sum.inr (Sum.inl x)) (Sum.inr.inj h)
        · rintro (h | ⟨_, _, h⟩)
          · exact ⟨by simp [DAug, src0], congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))⟩
          · cases h
      · constructor
        · rintro ⟨_, h⟩; cases h
        · rintro (h | ⟨_, _, h⟩) <;> cases h
    have hnot_out : (Sum.inr (Sum.inr U) : AAug) ∉ (CutFlow.outArcs DG {U}).image Sum.inl := by
      simp
    have hnot_in : (Sum.inr (Sum.inl U) : AAug) ∉ (CutFlow.inArcs DG {U}).image Sum.inl := by
      simp
    rw [CutFlow.div, houtU, hinU, Finset.sum_insert hnot_out, Finset.sum_insert hnot_in,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      hsrc_sat U, hsnk_sat U] at hdiv0
    have hpe := hpart_e U
    change ((e U).toNat : ℤ) + ∑ a ∈ CutFlow.outArcs (dualTransDigraph M S) {U}, (g (Sum.inl a) : ℤ) -
        (((-e U).toNat : ℤ) + ∑ a ∈ CutFlow.inArcs (dualTransDigraph M S) {U}, (g (Sum.inl a) : ℤ)) = 0 at hdiv0
    rw [CutFlow.div]
    dsimp only
    omega

/-- **Optimal Subset Error Bound `(5)` (`optimal_three_mod_error_bound`):**
Let `a = #{U | b_U ≡ 1 (mod 3)}` and `b' = #{U | b_U ≡ 2 (mod 3)}`.
1. For EVERY valid even zero-sum error vector `e` (`IsValidErrorVector M S e`), its total positive
   mass `B(e) := ∑_U max(e_U, 0)` satisfies `3 * B(e) ≥ 6 * min(a, b') + 4 * |a - b'|` (equivalently
   `B(e) ≥ 2 * min(a, b') + 4 * |a - b'| / 3`).
2. Conversely, there exists a valid error vector `e*` achieving exact equality
   `3 * B(e*) = 6 * min(a, b') + 4 * |a - b'|` (by pairing opposites `(+2, -2)` and grouping the
   remaining equal residues in neutral triples `(+2, +2, -4)` or `(-2, -2, +4)`). -/
theorem optimal_three_mod_error_bound (M : OrientedCombMap D) (S : Finset M.Vertex) :
    let A1 : Finset (FaceGroup M S) := Finset.univ.filter fun U => (contractedLoad M S U : ZMod 3) = 1
    let A2 : Finset (FaceGroup M S) := Finset.univ.filter fun U => (contractedLoad M S U : ZMod 3) = 2
    let a : ℕ := A1.card
    let b' : ℕ := A2.card
    (∀ e : FaceGroup M S → ℤ, IsValidErrorVector M S e →
      6 * (min a b' : ℤ) + 4 * |(a : ℤ) - (b' : ℤ)| ≤
        3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ)) ∧
    (∃ e : FaceGroup M S → ℤ, IsValidErrorVector M S e ∧
      3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
        6 * (min a b' : ℤ) + 4 * |(a : ℤ) - (b' : ℤ)|) := by
  dsimp only
  let A1 : Finset (FaceGroup M S) := Finset.univ.filter fun U => (contractedLoad M S U : ZMod 3) = 1
  let A2 : Finset (FaceGroup M S) := Finset.univ.filter fun U => (contractedLoad M S U : ZMod 3) = 2
  have hdisj12 : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    rw [h1] at h2; exact absurd h2 (by decide)
  -- Helper: integer characterization of `e U` by residue mod 3 and parity.
  have hres1_char : ∀ (b : ℕ) (x : ℤ), (b : ZMod 3) = 1 → (3 : ℤ) ∣ ((b : ℤ) + x) → Even x →
      (2 ≤ x ∨ x ≤ -4) := by
    intro b x hb h3 ⟨k, hk⟩
    have hbmod : (b : ℤ) % 3 = 1 := by
      have hZ : ((b % 3 : ℕ) : ZMod 3) = 1 := by rw [ZMod.natCast_mod]; exact hb
      have hlt : b % 3 < 3 := Nat.mod_lt b (by decide)
      have hb1 : b % 3 = 1 := by
        interval_cases h : b % 3
        · exact absurd hZ (by decide)
        · rfl
        · exact absurd hZ (by decide)
      omega
    obtain ⟨q, hq⟩ := h3
    omega
  have hres2_char : ∀ (b : ℕ) (x : ℤ), (b : ZMod 3) = 2 → (3 : ℤ) ∣ ((b : ℤ) + x) → Even x →
      (4 ≤ x ∨ x ≤ -2) := by
    intro b x hb h3 ⟨k, hk⟩
    have hbmod : (b : ℤ) % 3 = 2 := by
      have hZ : ((b % 3 : ℕ) : ZMod 3) = 2 := by rw [ZMod.natCast_mod]; exact hb
      have hlt : b % 3 < 3 := Nat.mod_lt b (by decide)
      have hb2 : b % 3 = 2 := by
        interval_cases h : b % 3
        · exact absurd hZ (by decide)
        · exact absurd hZ (by decide)
        · rfl
      omega
    obtain ⟨q, hq⟩ := h3
    omega
  constructor
  · intro e he
    have hpos_neg : ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
        ∑ U : FaceGroup M S, ((-e U).toNat : ℤ) := by
      have hsub : (∑ U : FaceGroup M S, ((e U).toNat : ℤ)) -
          (∑ U : FaceGroup M S, ((-e U).toNat : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hc : ∀ U, ((e U).toNat : ℤ) - ((-e U).toNat : ℤ) = e U := fun U => by
          by_cases h : 0 ≤ e U
          · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega)]; omega
          · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; omega
        rw [Finset.sum_congr rfl fun U _ => hc U, he.2.2]
      omega
    have h42 : 4 * (A1.card : ℤ) + 2 * (A2.card : ℤ) ≤
        3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) := by
      have h3B : 3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
          ∑ U : FaceGroup M S, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hpos_neg]; ring
      rw [h3B]
      have hsub_le : ∑ U ∈ A1 ∪ A2, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) ≤
          ∑ U : FaceGroup M S, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun U => by omega
      have hA1 : 4 * (A1.card : ℤ) ≤ ∑ U ∈ A1, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) := by
        calc 4 * (A1.card : ℤ) = ∑ _U ∈ A1, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ U ∈ A1, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) := by
              refine Finset.sum_le_sum fun U hU => ?_
              rcases hres1_char (contractedLoad M S U) (e U) (Finset.mem_filter.mp hU).2 (he.1 U) (he.2.1 U) with h | h <;> omega
      have hA2 : 2 * (A2.card : ℤ) ≤ ∑ U ∈ A2, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) := by
        calc 2 * (A2.card : ℤ) = ∑ _U ∈ A2, (2 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ U ∈ A2, (2 * ((e U).toNat : ℤ) + ((-e U).toNat : ℤ)) := by
              refine Finset.sum_le_sum fun U hU => ?_
              rcases hres2_char (contractedLoad M S U) (e U) (Finset.mem_filter.mp hU).2 (he.1 U) (he.2.1 U) with h | h <;> omega
      rw [Finset.sum_union hdisj12] at hsub_le
      omega
    have h24 : 2 * (A1.card : ℤ) + 4 * (A2.card : ℤ) ≤
        3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) := by
      have h3B : 3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
          ∑ U : FaceGroup M S, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hpos_neg]; ring
      rw [h3B]
      have hsub_le : ∑ U ∈ A1 ∪ A2, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) ≤
          ∑ U : FaceGroup M S, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun U => by omega
      have hA1 : 2 * (A1.card : ℤ) ≤ ∑ U ∈ A1, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) := by
        calc 2 * (A1.card : ℤ) = ∑ _U ∈ A1, (2 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ U ∈ A1, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) := by
              refine Finset.sum_le_sum fun U hU => ?_
              rcases hres1_char (contractedLoad M S U) (e U) (Finset.mem_filter.mp hU).2 (he.1 U) (he.2.1 U) with h | h <;> omega
      have hA2 : 4 * (A2.card : ℤ) ≤ ∑ U ∈ A2, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) := by
        calc 4 * (A2.card : ℤ) = ∑ _U ∈ A2, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ U ∈ A2, (((e U).toNat : ℤ) + 2 * ((-e U).toNat : ℤ)) := by
              refine Finset.sum_le_sum fun U hU => ?_
              rcases hres2_char (contractedLoad M S U) (e U) (Finset.mem_filter.mp hU).2 (he.1 U) (he.2.1 U) with h | h <;> omega
      rw [Finset.sum_union hdisj12] at hsub_le
      omega
    change 6 * min (A1.card : ℤ) (A2.card : ℤ) + 4 * |(A1.card : ℤ) - (A2.card : ℤ)| ≤ _
    by_cases hle : A1.card ≤ A2.card
    · rw [min_eq_left (Int.ofNat_le.mpr hle), abs_of_nonpos (by omega)]; omega
    · rw [min_eq_right (Int.ofNat_le.mpr (by omega : A2.card ≤ A1.card)), abs_of_nonneg (by omega)]; omega
  · -- Construct the explicit optimal error vector achieving `3 * B = 6 * min a b' + 4 * |a - b'|`!
    have hmod_eq : (A1.card : ZMod 3) = (A2.card : ZMod 3) := by
      have hsumZ : ∑ U : FaceGroup M S, (contractedLoad M S U : ZMod 3) = 0 := by
        rw [← Nat.cast_sum, sum_contractedLoad M S, Nat.cast_mul]
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [h3, zero_mul]
      have hsplit : ∑ U : FaceGroup M S, (contractedLoad M S U : ZMod 3) =
          (A1.card : ZMod 3) + 2 * (A2.card : ZMod 3) := by
        have h0 : ∀ U : FaceGroup M S, U ∉ A1 ∪ A2 → (contractedLoad M S U : ZMod 3) = 0 := by
          intro U hU
          simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hU
          rcases hU with ⟨h1, h2⟩
          revert h1 h2; generalize (contractedLoad M S U : ZMod 3) = z
          fin_cases z <;> intro h1 h2
          · rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
        rw [← Finset.sum_subset (Finset.subset_univ (A1 ∪ A2)) (fun U _ h => h0 U h),
          Finset.sum_union hdisj12]
        have h1 : ∑ U ∈ A1, (contractedLoad M S U : ZMod 3) = (A1.card : ZMod 3) := by
          rw [Finset.sum_congr rfl fun U hU => (Finset.mem_filter.mp hU).2]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ U ∈ A2, (contractedLoad M S U : ZMod 3) = 2 * (A2.card : ZMod 3) := by
          rw [Finset.sum_congr rfl fun U hU => (Finset.mem_filter.mp hU).2]
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h1, h2]
      rw [hsplit] at hsumZ
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc (A1.card : ZMod 3) = (A1.card : ZMod 3) + 2 * (A2.card : ZMod 3) + (A2.card : ZMod 3) - 3 * (A2.card : ZMod 3) := by ring
        _ = (A2.card : ZMod 3) := by rw [hsumZ, h3]; ring
    have h3dvd_diff : (3 : ℤ) ∣ ((A1.card : ℤ) - (A2.card : ℤ)) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((A1.card : ℤ) - (A2.card : ℤ)) 3).mp ?_
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hmod_eq, sub_self]
    -- Helper: assign `(+2, +2, -4)` on `3q` elements (sum `0`, pos mass `4q`).
    have htriple_sum : ∀ (m : ℕ), 3 ∣ m →
        (∑ i : Fin m, (if i.1 % 3 = 2 then (-4 : ℤ) else 2)) = 0 ∧
        (∑ i : Fin m, ((if i.1 % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ)) = 4 * ((m / 3 : ℕ) : ℤ) := by
      intro m ⟨q, hq⟩
      subst hq
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : 3 * (q + 1) = 3 * q + 3 := by omega
        have heq1 : (∑ i : Fin (3 * (q + 1)), (if i.1 % 3 = 2 then (-4 : ℤ) else 2)) =
            (∑ i : Fin (3 * q), (if i.1 % 3 = 2 then (-4 : ℤ) else 2)) +
            (∑ j : Fin 3, (if (3 * q + j.1) % 3 = 2 then (-4 : ℤ) else 2)) := by
          rw [← Equiv.sum_comp (finCongr hstep.symm), Fin.sum_univ_add]
          rfl
        have heq2 : (∑ i : Fin (3 * (q + 1)), ((if i.1 % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ)) =
            (∑ i : Fin (3 * q), ((if i.1 % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ)) +
            (∑ j : Fin 3, ((if (3 * q + j.1) % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ)) := by
          rw [← Equiv.sum_comp (finCongr hstep.symm), Fin.sum_univ_add]
          rfl
        have h3_1 : (∑ j : Fin 3, (if (3 * q + j.1) % 3 = 2 then (-4 : ℤ) else 2)) = 0 := by
          rw [Fin.sum_univ_three]
          have h1 : (3 * q + 1) % 3 = 1 := by omega
          have h2 : (3 * q + 2) % 3 = 2 := by omega
          simp [h1, h2]
        have h3_2 : (∑ j : Fin 3, ((if (3 * q + j.1) % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ)) = 4 := by
          rw [Fin.sum_univ_three]
          have h1 : (3 * q + 1) % 3 = 1 := by omega
          have h2 : (3 * q + 2) % 3 = 2 := by omega
          simp [h1, h2]
        rw [heq1, heq2, ih.1, ih.2, h3_1, h3_2]
        have hdiv1 : 3 * q / 3 = q := Nat.mul_div_right q (by decide)
        have hdiv2 : 3 * (q + 1) / 3 = q + 1 := Nat.mul_div_right (q + 1) (by decide)
        rw [hdiv1, hdiv2]; constructor; · omega
        · push_cast; ring
    have htriple_neg : ∀ (m : ℕ), 3 ∣ m →
        (∑ i : Fin m, (if i.1 % 3 = 2 then (4 : ℤ) else -2)) = 0 ∧
        (∑ i : Fin m, ((if i.1 % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ)) = 4 * ((m / 3 : ℕ) : ℤ) := by
      intro m ⟨q, hq⟩
      subst hq
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : 3 * (q + 1) = 3 * q + 3 := by omega
        have heq1 : (∑ i : Fin (3 * (q + 1)), (if i.1 % 3 = 2 then (4 : ℤ) else -2)) =
            (∑ i : Fin (3 * q), (if i.1 % 3 = 2 then (4 : ℤ) else -2)) +
            (∑ j : Fin 3, (if (3 * q + j.1) % 3 = 2 then (4 : ℤ) else -2)) := by
          rw [← Equiv.sum_comp (finCongr hstep.symm), Fin.sum_univ_add]; rfl
        have heq2 : (∑ i : Fin (3 * (q + 1)), ((if i.1 % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ)) =
            (∑ i : Fin (3 * q), ((if i.1 % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ)) +
            (∑ j : Fin 3, ((if (3 * q + j.1) % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ)) := by
          rw [← Equiv.sum_comp (finCongr hstep.symm), Fin.sum_univ_add]; rfl
        have h3_1 : (∑ j : Fin 3, (if (3 * q + j.1) % 3 = 2 then (4 : ℤ) else -2)) = 0 := by
          rw [Fin.sum_univ_three]
          have h1 : (3 * q + 1) % 3 = 1 := by omega
          have h2 : (3 * q + 2) % 3 = 2 := by omega
          simp [h1, h2]
        have h3_2 : (∑ j : Fin 3, ((if (3 * q + j.1) % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ)) = 4 := by
          rw [Fin.sum_univ_three]
          have h1 : (3 * q + 1) % 3 = 1 := by omega
          have h2 : (3 * q + 2) % 3 = 2 := by omega
          simp [h1, h2]
        rw [heq1, heq2, ih.1, ih.2, h3_1, h3_2]
        have hdiv1 : 3 * q / 3 = q := Nat.mul_div_right q (by decide)
        have hdiv2 : 3 * (q + 1) / 3 = q + 1 := Nat.mul_div_right (q + 1) (by decide)
        rw [hdiv1, hdiv2]; constructor; · omega
        · push_cast; ring
    by_cases hle : A2.card ≤ A1.card
    · let e1 : {U : FaceGroup M S // U ∈ A1} ≃ Fin A1.card :=
        (Fintype.equivFin _).trans (finCongr (Fintype.card_coe A1))
      let e : FaceGroup M S → ℤ := fun U =>
        if h1 : U ∈ A1 then
          let i := (e1 ⟨U, h1⟩).1
          if i < A2.card then 2
          else if (i - A2.card) % 3 = 2 then -4 else 2
        else if U ∈ A2 then -2 else 0
      have hdvd_nat : 3 ∣ (A1.card - A2.card) := by
        obtain ⟨k, hk⟩ := h3dvd_diff
        refine ⟨k.toNat, ?_⟩; omega
      have hA1_sum : (∑ U ∈ A1, e U) = 2 * (A2.card : ℤ) ∧
          (∑ U ∈ A1, ((e U).toNat : ℤ)) =
            2 * (A2.card : ℤ) + 4 * (((A1.card - A2.card) / 3 : ℕ) : ℤ) := by
        have hrew : ∀ (g : ℤ → ℤ), ∑ U ∈ A1, g (e U) =
            ∑ i : Fin A1.card, g (if i.1 < A2.card then 2 else if (i.1 - A2.card) % 3 = 2 then -4 else 2) := by
          intro g
          rw [← Finset.sum_attach A1]
          refine Equiv.sum_comp e1.symm _ |>.symm.trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmem : (e1.symm i).1 ∈ A1 := (e1.symm i).2
          have hidx : e1 ⟨(e1.symm i).1, hmem⟩ = i := e1.apply_symm_apply i
          simp only [e, hmem, ↓reduceDIte, hidx]
        have hadd : A2.card + (A1.card - A2.card) = A1.card := by omega
        obtain ⟨ht1, ht2⟩ := htriple_sum (A1.card - A2.card) hdvd_nat
        constructor
        · rw [hrew (fun x => x), ← Equiv.sum_comp (finCongr hadd), Fin.sum_univ_add]
          have hp1 : ∑ i : Fin A2.card,
              (if (Fin.castAdd (A1.card - A2.card) i).1 < A2.card then (2 : ℤ)
               else if ((Fin.castAdd (A1.card - A2.card) i).1 - A2.card) % 3 = 2 then -4 else 2) =
              2 * (A2.card : ℤ) := by
            simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm]
          have hp2 : ∑ i : Fin (A1.card - A2.card),
              (if (Fin.natAdd A2.card i).1 < A2.card then (2 : ℤ)
               else if ((Fin.natAdd A2.card i).1 - A2.card) % 3 = 2 then -4 else 2) = 0 := by
            have hc : ∀ i : Fin (A1.card - A2.card),
                (if A2.card + i.1 < A2.card then (2 : ℤ)
                 else if (A2.card + i.1 - A2.card) % 3 = 2 then -4 else 2) =
                (if i.1 % 3 = 2 then (-4 : ℤ) else 2) := fun i => by
              have hnot : ¬ (A2.card + i.1 < A2.card) := by omega
              simp [hnot]
            simpa [Fin.val_natAdd, hc] using ht1
          simpa using congrArg₂ (· + ·) hp1 hp2
        · rw [hrew (fun x => (x.toNat : ℤ)), ← Equiv.sum_comp (finCongr hadd), Fin.sum_univ_add]
          have hp1 : ∑ i : Fin A2.card,
              ((if (Fin.castAdd (A1.card - A2.card) i).1 < A2.card then (2 : ℤ)
                else if ((Fin.castAdd (A1.card - A2.card) i).1 - A2.card) % 3 = 2 then -4 else 2).toNat : ℤ) =
              2 * (A2.card : ℤ) := by
            simp [Fin.is_lt, mul_comm]
          have hp2 : ∑ i : Fin (A1.card - A2.card),
              ((if (Fin.natAdd A2.card i).1 < A2.card then (2 : ℤ)
                else if ((Fin.natAdd A2.card i).1 - A2.card) % 3 = 2 then -4 else 2).toNat : ℤ) =
              4 * (((A1.card - A2.card) / 3 : ℕ) : ℤ) := by
            have hc : ∀ i : Fin (A1.card - A2.card),
                ((if A2.card + i.1 < A2.card then (2 : ℤ)
                  else if (A2.card + i.1 - A2.card) % 3 = 2 then -4 else 2).toNat : ℤ) =
                ((if i.1 % 3 = 2 then (-4 : ℤ) else 2).toNat : ℤ) := fun i => by
              have hnot : ¬ (A2.card + i.1 < A2.card) := by omega
              simp [hnot]
            simpa [Fin.val_natAdd, hc] using ht2
          simpa using congrArg₂ (· + ·) hp1 hp2
      have hA2_val : ∀ U ∈ A2, e U = -2 := fun U hU => by
        have hnot1 : U ∉ A1 := Finset.disjoint_right.mp hdisj12 hU
        simp [e, hnot1, hU]
      have hout_val : ∀ U : FaceGroup M S, U ∉ A1 ∪ A2 → e U = 0 := fun U hU => by
        simp only [Finset.mem_union, not_or] at hU
        simp [e, hU.1, hU.2]
      refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro U
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((contractedLoad M S U : ℤ) + e U) 3).mp ?_
        rw [Int.cast_add, Int.cast_natCast]
        by_cases h1 : U ∈ A1
        · have hb : (contractedLoad M S U : ZMod 3) = 1 := (Finset.mem_filter.mp h1).2
          have heZ : (e U : ZMod 3) = 2 := by
            dsimp only [e]; simp only [h1, ↓reduceDIte]
            split_ifs <;> decide
          rw [hb, heZ]; decide
        · by_cases h2 : U ∈ A2
          · have hb : (contractedLoad M S U : ZMod 3) = 2 := (Finset.mem_filter.mp h2).2
            rw [hA2_val U h2, hb]; decide
          · have he0 : e U = 0 := hout_val U (by simp [h1, h2])
            have hb0 : (contractedLoad M S U : ZMod 3) = 0 := by
              simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              revert h1 h2; generalize (contractedLoad M S U : ZMod 3) = z
              fin_cases z <;> intro h1 h2
              · rfl
              · exact absurd rfl h1
              · exact absurd rfl h2
            rw [he0, hb0]; decide
      · intro U
        dsimp only [e]
        split_ifs
        · exact ⟨1, by omega⟩
        · exact ⟨-2, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
        · exact ⟨0, by omega⟩
      · rw [← Finset.sum_subset (Finset.subset_univ (A1 ∪ A2)) (fun U _ h => hout_val U h),
          Finset.sum_union hdisj12, hA1_sum.1,
          Finset.sum_congr rfl hA2_val, Finset.sum_const, nsmul_eq_mul]
        ring
      · change 3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
          6 * min (A1.card : ℤ) (A2.card : ℤ) + 4 * |(A1.card : ℤ) - (A2.card : ℤ)|
        rw [← Finset.sum_subset (Finset.subset_univ (A1 ∪ A2)) (fun U _ h => by simp [hout_val U h]),
          Finset.sum_union hdisj12, hA1_sum.2]
        have hA2_pos : ∑ U ∈ A2, ((e U).toNat : ℤ) = 0 :=
          Finset.sum_eq_zero fun U hU => by simp [hA2_val U hU]
        rw [hA2_pos, add_zero, min_eq_right (Int.ofNat_le.mpr hle), abs_of_nonneg (by omega)]
        obtain ⟨q, hq⟩ := hdvd_nat
        have hdiv : (A1.card - A2.card) / 3 = q := by rw [hq]; exact Nat.mul_div_right q (by decide)
        rw [hdiv]; omega
    · have hlt : A1.card ≤ A2.card := by omega
      let e2 : {U : FaceGroup M S // U ∈ A2} ≃ Fin A2.card :=
        (Fintype.equivFin _).trans (finCongr (Fintype.card_coe A2))
      let e : FaceGroup M S → ℤ := fun U =>
        if h2 : U ∈ A2 then
          let i := (e2 ⟨U, h2⟩).1
          if i < A1.card then -2
          else if (i - A1.card) % 3 = 2 then 4 else -2
        else if U ∈ A1 then 2 else 0
      have hdvd_nat : 3 ∣ (A2.card - A1.card) := by
        obtain ⟨k, hk⟩ := h3dvd_diff
        refine ⟨(-k).toNat, ?_⟩; omega
      have hA2_sum : (∑ U ∈ A2, e U) = -2 * (A1.card : ℤ) ∧
          (∑ U ∈ A2, ((e U).toNat : ℤ)) =
            4 * (((A2.card - A1.card) / 3 : ℕ) : ℤ) := by
        have hrew : ∀ (g : ℤ → ℤ), ∑ U ∈ A2, g (e U) =
            ∑ i : Fin A2.card, g (if i.1 < A1.card then -2 else if (i.1 - A1.card) % 3 = 2 then 4 else -2) := by
          intro g
          rw [← Finset.sum_attach A2]
          refine Equiv.sum_comp e2.symm _ |>.symm.trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmem : (e2.symm i).1 ∈ A2 := (e2.symm i).2
          have hidx : e2 ⟨(e2.symm i).1, hmem⟩ = i := e2.apply_symm_apply i
          simp only [e, hmem, ↓reduceDIte, hidx]
        have hadd : A1.card + (A2.card - A1.card) = A2.card := by omega
        obtain ⟨ht1, ht2⟩ := htriple_neg (A2.card - A1.card) hdvd_nat
        constructor
        · rw [hrew (fun x => x), ← Equiv.sum_comp (finCongr hadd), Fin.sum_univ_add]
          have hp1 : ∑ i : Fin A1.card,
              (if (Fin.castAdd (A2.card - A1.card) i).1 < A1.card then (-2 : ℤ)
               else if ((Fin.castAdd (A2.card - A1.card) i).1 - A1.card) % 3 = 2 then 4 else -2) =
              -2 * (A1.card : ℤ) := by
            simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm]
          have hp2 : ∑ i : Fin (A2.card - A1.card),
              (if (Fin.natAdd A1.card i).1 < A1.card then (-2 : ℤ)
               else if ((Fin.natAdd A1.card i).1 - A1.card) % 3 = 2 then 4 else -2) = 0 := by
            have hc : ∀ i : Fin (A2.card - A1.card),
                (if A1.card + i.1 < A1.card then (-2 : ℤ)
                 else if (A1.card + i.1 - A1.card) % 3 = 2 then 4 else -2) =
                (if i.1 % 3 = 2 then (4 : ℤ) else -2) := fun i => by
              have hnot : ¬ (A1.card + i.1 < A1.card) := by omega
              simp [hnot]
            simpa [Fin.val_natAdd, hc] using ht1
          simpa using congrArg₂ (· + ·) hp1 hp2
        · rw [hrew (fun x => (x.toNat : ℤ)), ← Equiv.sum_comp (finCongr hadd), Fin.sum_univ_add]
          have hp1 : ∑ i : Fin A1.card,
              ((if (Fin.castAdd (A2.card - A1.card) i).1 < A1.card then (-2 : ℤ)
                else if ((Fin.castAdd (A2.card - A1.card) i).1 - A1.card) % 3 = 2 then 4 else -2).toNat : ℤ) = 0 := by
            simp [Fin.is_lt]
          have hp2 : ∑ i : Fin (A2.card - A1.card),
              ((if (Fin.natAdd A1.card i).1 < A1.card then (-2 : ℤ)
                else if ((Fin.natAdd A1.card i).1 - A1.card) % 3 = 2 then 4 else -2).toNat : ℤ) =
              4 * (((A2.card - A1.card) / 3 : ℕ) : ℤ) := by
            have hc : ∀ i : Fin (A2.card - A1.card),
                ((if A1.card + i.1 < A1.card then (-2 : ℤ)
                  else if (A1.card + i.1 - A1.card) % 3 = 2 then 4 else -2).toNat : ℤ) =
                ((if i.1 % 3 = 2 then (4 : ℤ) else -2).toNat : ℤ) := fun i => by
              have hnot : ¬ (A1.card + i.1 < A1.card) := by omega
              simp [hnot]
            simpa [Fin.val_natAdd, hc] using ht2
          simpa using congrArg₂ (· + ·) hp1 hp2
      have hA1_val : ∀ U ∈ A1, e U = 2 := fun U hU => by
        have hnot2 : U ∉ A2 := Finset.disjoint_left.mp hdisj12 hU
        simp [e, hnot2, hU]
      have hout_val : ∀ U : FaceGroup M S, U ∉ A1 ∪ A2 → e U = 0 := fun U hU => by
        simp only [Finset.mem_union, not_or] at hU
        simp [e, hU.1, hU.2]
      refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro U
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((contractedLoad M S U : ℤ) + e U) 3).mp ?_
        rw [Int.cast_add, Int.cast_natCast]
        by_cases h2 : U ∈ A2
        · have hb : (contractedLoad M S U : ZMod 3) = 2 := (Finset.mem_filter.mp h2).2
          have heZ : (e U : ZMod 3) = 1 := by
            dsimp only [e]; simp only [h2, ↓reduceDIte]
            split_ifs <;> decide
          rw [hb, heZ]; decide
        · by_cases h1 : U ∈ A1
          · have hb : (contractedLoad M S U : ZMod 3) = 1 := (Finset.mem_filter.mp h1).2
            rw [hA1_val U h1, hb]; decide
          · have he0 : e U = 0 := hout_val U (by simp [h1, h2])
            have hb0 : (contractedLoad M S U : ZMod 3) = 0 := by
              simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              revert h1 h2; generalize (contractedLoad M S U : ZMod 3) = z
              fin_cases z <;> intro h1 h2
              · rfl
              · exact absurd rfl h1
              · exact absurd rfl h2
            rw [he0, hb0]; decide
      · intro U
        dsimp only [e]
        split_ifs
        · exact ⟨-1, by omega⟩
        · exact ⟨2, by omega⟩
        · exact ⟨-1, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨0, by omega⟩
      · rw [← Finset.sum_subset (Finset.subset_univ (A1 ∪ A2)) (fun U _ h => hout_val U h),
          Finset.sum_union hdisj12, hA2_sum.1,
          Finset.sum_congr rfl hA1_val, Finset.sum_const, nsmul_eq_mul]
        ring
      · change 3 * ∑ U : FaceGroup M S, ((e U).toNat : ℤ) =
          6 * min (A1.card : ℤ) (A2.card : ℤ) + 4 * |(A1.card : ℤ) - (A2.card : ℤ)|
        rw [← Finset.sum_subset (Finset.subset_univ (A1 ∪ A2)) (fun U _ h => by simp [hout_val U h]),
          Finset.sum_union hdisj12, hA2_sum.2]
        have hA1_pos : ∑ U ∈ A1, ((e U).toNat : ℤ) = 2 * (A1.card : ℤ) := by
          rw [Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) fun U hU => by simp [hA1_val U hU],
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hA1_pos, min_eq_left (Int.ofNat_le.mpr hlt), abs_of_nonpos (by omega)]
        obtain ⟨q, hq⟩ := hdvd_nat
        have hdiv : (A2.card - A1.card) / 3 = q := by rw [hq]; exact Nat.mul_div_right q (by decide)
        rw [hdiv]; omega

/-- Split-cluster positive mass bound `B(X)`: sum of `∑_{U ∈ C} max(e_U, 0)` over clusters `C ∈ Cs`
strictly split by `X`. -/
noncomputable def splitClusterBound {M : OrientedCombMap D} {S : Finset M.Vertex}
    (e : FaceGroup M S → ℤ) (Cs : Finset (Finset (FaceGroup M S)))
    (X : Finset (FaceGroup M S)) : ℤ :=
  ∑ C ∈ Cs.filter (fun C => (C ∩ X).Nonempty ∧ (C \ X).Nonempty), ∑ U ∈ C, ((e U).toNat : ℤ)

/-- For any partition `Cs` into neutral clusters (`∑_{U ∈ C} e_U = 0`), every shore `X` satisfies
`|∑_{U ∈ X} e_U| ≤ splitClusterBound e Cs X`. -/
theorem abs_sum_err_le_splitClusterBound {M : OrientedCombMap D} {S : Finset M.Vertex}
    (e : FaceGroup M S → ℤ) (Cs : Finset (Finset (FaceGroup M S)))
    (hdisj : (Cs : Set (Finset (FaceGroup M S))).PairwiseDisjoint id)
    (hcov : Cs.biUnion id = Finset.univ)
    (hneut : ∀ C ∈ Cs, ∑ U ∈ C, e U = 0)
    (X : Finset (FaceGroup M S)) :
    |∑ U ∈ X, e U| ≤ splitClusterBound e Cs X := by
  have hX_part : X = Cs.biUnion (fun C => C ∩ X) := by
    ext U
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hU
      have hU' : U ∈ Cs.biUnion id := hcov ▸ Finset.mem_univ U
      obtain ⟨C, hC, hUC⟩ := Finset.mem_biUnion.mp hU'
      exact ⟨C, hC, hUC, hU⟩
    · rintro ⟨_, _, _, hU⟩; exact hU
  have hdisj_inter : (Cs : Set (Finset (FaceGroup M S))).PairwiseDisjoint (fun C => C ∩ X) := by
    intro C₁ h1 C₂ h2 hne
    exact (hdisj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_X : ∑ U ∈ X, e U = ∑ C ∈ Cs, ∑ U ∈ C ∩ X, e U := by
    conv_lhs => rw [hX_part]
    exact Finset.sum_biUnion hdisj_inter
  have hcluster_bound : ∀ C ∈ Cs,
      |∑ U ∈ C ∩ X, e U| ≤
        if (C ∩ X).Nonempty ∧ (C \ X).Nonempty then ∑ U ∈ C, ((e U).toNat : ℤ) else 0 := by
    intro C hC
    have huCX : (C ∩ X) ∪ (C \ X) = C := by
      ext U; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    by_cases hsp : (C ∩ X).Nonempty ∧ (C \ X).Nonempty
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsp)]
      have hpos_ub : ∀ A : Finset (FaceGroup M S), A ⊆ C → ∑ U ∈ A, e U ≤ ∑ U ∈ C, ((e U).toNat : ℤ) := by
        intro A hAC
        calc ∑ U ∈ A, e U ≤ ∑ U ∈ A, ((e U).toNat : ℤ) :=
              Finset.sum_le_sum fun U _ => Int.self_le_toNat (e U)
          _ ≤ ∑ U ∈ C, ((e U).toNat : ℤ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hAC fun _ _ _ => Int.natCast_nonneg _
      have hhi : ∑ U ∈ C ∩ X, e U ≤ ∑ U ∈ C, ((e U).toNat : ℤ) :=
        hpos_ub (C ∩ X) Finset.inter_subset_left
      have hcompl : (∑ U ∈ C ∩ X, e U) + (∑ U ∈ C \ X, e U) = 0 := by
        have hd : Disjoint (C ∩ X) (C \ X) :=
          Finset.disjoint_left.mpr fun U h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        rw [← Finset.sum_union hd, huCX, hneut C hC]
      have hlo : -(∑ U ∈ C ∩ X, e U) ≤ ∑ U ∈ C, ((e U).toNat : ℤ) := by
        have := hpos_ub (C \ X) Finset.sdiff_subset
        omega
      exact abs_le.mpr ⟨by omega, hhi⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp)]
      by_cases h1 : (C ∩ X).Nonempty
      · have h2 : C \ X = ∅ := by
          by_contra hne
          exact hsp ⟨h1, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hCX : C ∩ X = C := by
          rw [h2, Finset.union_empty] at huCX; exact huCX
        rw [hCX, hneut C hC, abs_zero]
      · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.sum_empty, abs_zero]
  rw [hsum_X, splitClusterBound, Finset.sum_filter]
  calc |∑ C ∈ Cs, ∑ U ∈ C ∩ X, e U|
      ≤ ∑ C ∈ Cs, |∑ U ∈ C ∩ X, e U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C ∈ Cs, (if (C ∩ X).Nonempty ∧ (C \ X).Nonempty then ∑ U ∈ C, ((e U).toNat : ℤ) else 0) :=
        Finset.sum_le_sum hcluster_bound

/-- **Unbounded Neutral Cluster Partition Theorem `(9)` (`neutral_cluster_partition_orders_and_dicoloring`):**
Given ANY partition `Cs` of `FaceGroup M S` into neutral clusters (arbitrary unbounded multiplicity
of neutral pairs `(2, -2)`, triples `(2, 2, -4)`, or larger neutral blocks) and a two-gap set `P`:
if on every simple ordinary circuit `w` splitting at least one cluster (`0 < splitClusterBound e Cs X`),
we have `splitClusterBound e Cs X < walkK w` AND `splitClusterBound e Cs X ≤ walkQF M S (twoGapReservedSet M S P) w`,
then BOTH exact 2-of-3 linear orders (+ 3 dual strong flips) AND universal simultaneous 2-dicoloring hold! -/
theorem neutral_cluster_partition_orders_and_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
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
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS : M.IsSimpleMap,
          (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) := by
  have hev_sum : ∀ X : Finset (FaceGroup M S), Even (∑ U ∈ X, e U) := fun X => by
    induction X using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (he.2.1 a).add ih
  have h3_sum : ∀ X : Finset (FaceGroup M S), (3 : ℤ) ∣ ((shoreKL M S X : ℤ) + ∑ U ∈ X, e U) := by
    intro X
    have h1 : (3 : ℤ) ∣ ∑ U ∈ X, ((contractedLoad M S U : ℤ) + e U) :=
      Finset.dvd_sum fun U _ => he.1 U
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_contractedLoad_eq_three_internal_add_shoreKL M S X] at h1
    push_cast at h1
    obtain ⟨q, hq⟩ := h1
    refine ⟨q - (internalCount (dSrcL M S) (dDstL M S) X : ℤ), ?_⟩
    omega
  refine ordered_gaps_exact_orders_and_simultaneous_dicoloring M hconn hP hloop S hind he ?_
    (twoGapPos M) (twoGapAssign M P) (isAdmissibleGap_of_twoGap M hPG) ?_
  · intro u w hsc hord X hmf hmt
    obtain ⟨X', hX'ne, hX'nu, hmf', hmt', hK', _⟩ :=
      simple_ordinary_circuit_group_shore M hconn hP S hsc hord
    have hXeq := groupShore_eq_of_same_circuit_boundary M hconn S hsc.1 hmf hmt hmf' hmt'
    subst hXeq
    have hK_ge3 : 3 ≤ walkK w := by
      have hU := shore_k_ge_three M hconn hloop hnd (liftGroupShore M S X)
        ((liftGroupShore_nonempty_iff M S X).mpr hX'ne)
        (fun h => hX'nu ((liftGroupShore_eq_univ_iff M S X).mp h))
      have hsum := sum_faceLoad_eq_three_internal_add_cut M (liftGroupShore M S X)
      have hdl := liftGroupShore_dualOut_dualIn M S X
      have hK3 : 3 ≤ shoreKL M S X := by
        unfold shoreKL; rw [← hdl.2.2.1, ← hdl.2.2.2.1]; omega
      omega
    have hB_nn : 0 ≤ splitClusterBound e Cs X :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have habs := abs_sum_err_le_splitClusterBound e Cs hdisj hcov hneut X
    have hlt_K : |∑ U ∈ X, e U| < walkK w := by
      by_cases hpos : 0 < splitClusterBound e Cs X
      · exact lt_of_le_of_lt habs (h9 u w hsc hord X hmf hmt hpos).1
      · have hB0 : splitClusterBound e Cs X = 0 := by omega
        omega
    obtain ⟨q3, hq3⟩ := h3_sum X
    obtain ⟨q2, hq2⟩ := hev_sum X
    rw [← hK'] at hq3
    have hlo : 3 - walkK w ≤ ∑ U ∈ X, e U := by
      have : 0 < walkK w + ∑ U ∈ X, e U := by
        have := (abs_lt.mp hlt_K).1; omega
      omega
    have hhi : ∑ U ∈ X, e U ≤ 2 * walkK w - 6 := by
      have : 0 < 2 * walkK w - ∑ U ∈ X, e U := by
        have := (abs_lt.mp hlt_K).2; omega
      omega
    exact ⟨hlo, hhi⟩
  · exact (shore_QF_add_err_nonneg_iff_simple_ordinary_circuits M hconn hP S he.2.2
      (twoGapReservedSet M S P)).mpr fun u w hsc hord X hmf hmt => by
        have hB_nn : 0 ≤ splitClusterBound e Cs X :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
        have habs := abs_sum_err_le_splitClusterBound e Cs hdisj hcov hneut X
        by_cases hpos : 0 < splitClusterBound e Cs X
        · have hleQ := (h9 u w hsc hord X hmf hmt hpos).2
          have := (abs_le.mp habs).1
          omega
        · have hB0 : splitClusterBound e Cs X = 0 := by omega
          have he0 : ∑ U ∈ X, e U = 0 := by
            have := abs_le.mp (hB0 ▸ habs); omega
          have hqnn := walkQF_nonneg_of_twoGap M hPG hsc.2.1
          omega

/-! ### Hierarchical Cluster-Tree Routing (`ClusterTree`) -/

/-- All `(child.verts, parent.verts)` parent-link edges of a `ClusterTree`. -/
def clusterTreeEdges {V : Type*} [DecidableEq V] : ClusterTree V → List (Finset V × Finset V)
  | .leaf _ => []
  | .node cs =>
      cs.map (fun t => (t.verts, (ClusterTree.node cs).verts)) ++
      (cs.map clusterTreeEdges).flatten

private lemma disjoint_node_verts_local {V : Type*} [DecidableEq V] (s : Finset V) :
    ∀ {ts : List (ClusterTree V)},
      (∀ t ∈ ts, Disjoint s t.verts) → Disjoint s (ClusterTree.node ts).verts
  | [], _ => by simp [ClusterTree.verts]
  | a :: as, h => by
    have h1 : Disjoint s a.verts := h a (List.mem_cons_self ..)
    have h2 : Disjoint s (ClusterTree.node as).verts :=
      disjoint_node_verts_local s fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [ClusterTree.verts] using Finset.disjoint_union_right.mpr ⟨h1, h2⟩

/-- `ℤ`-valued additive conservation across children of a `ClusterTree` node. -/
lemma clusterTree_sum_verts_node_int {V : Type*} [DecidableEq V] (f : V → ℤ) :
    ∀ {cs : List (ClusterTree V)},
      cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) →
      ∑ x ∈ (ClusterTree.node cs).verts, f x =
        (cs.map fun t => ∑ x ∈ t.verts, f x).sum
  | [], _ => by simp [ClusterTree.verts]
  | t :: ts, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw'⟩
    have hdisj_fold : Disjoint t.verts (ClusterTree.node ts).verts :=
      disjoint_node_verts_local t.verts hdisj
    have hverts : (ClusterTree.node (t :: ts)).verts = t.verts ∪ (ClusterTree.node ts).verts := by
      simp [ClusterTree.verts]
    rw [hverts, Finset.sum_union hdisj_fold, List.map_cons, List.sum_cons,
      clusterTree_sum_verts_node_int f hpw']

private lemma clusterTree_ind {V : Type*} {P : ClusterTree V → Prop}
    (hleaf : ∀ v, P (.leaf v))
    (hnode : ∀ cs, (∀ t ∈ cs, P t) → P (.node cs)) :
    ∀ t, P t
  | .leaf v => hleaf v
  | .node cs => hnode cs (fun t ht =>
      have : sizeOf t < sizeOf (ClusterTree.node cs) := by
        have h := List.sizeOf_lt_of_mem ht; simp; omega
      clusterTree_ind hleaf hnode t)
termination_by t => sizeOf t

/-- **Hierarchical Cluster-Tree Routed Transshipment (`cluster_tree_routed_transshipment`):**
Given a valid `ClusterTree` partition `T` of `FaceGroup M S`, cluster representatives `rep`
(with `rep {U} = U`), and for each tree edge `(C, P) ∈ clusterTreeEdges T` a signed dual flow
`route (C, P)` transferring the subtree net supply `-(∑_{x ∈ C} e x)` from `rep C` to `rep P`:
if the aggregate net flow `F_net a := ∑_{ep ∈ clusterTreeEdges T} route ep a` satisfies the
cancelled-direction capacity bound `F_net a - F_net (dualArcRev a) ≤ dualArcCap M S P a` on every
dual arc `a`, then:
1. opposite-use cancellation yields a nonnegative integral transshipment `f ≤ dualArcCap` of exact
   divergence `-e`, AND
2. condition `(6)` (`0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U`) holds on EVERY
   contracted shore `X` at EVERY depth! -/
theorem cluster_tree_routed_transshipment (M : OrientedCombMap D)
    (hconn : M.numComps = 1) {S P : Finset M.Vertex} (hP : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (hsum0 : ∑ U : FaceGroup M S, e U = 0)
    (T : ClusterTree (FaceGroup M S)) (hT : T.IsPartition)
    (rep : Finset (FaceGroup M S) → FaceGroup M S)
    (hrep_sing : ∀ U : FaceGroup M S, rep {U} = U)
    (route : Finset (FaceGroup M S) × Finset (FaceGroup M S) → DualArc M S → ℤ)
    (hroute_div : ∀ ep ∈ clusterTreeEdges T, ∀ U : FaceGroup M S,
      CutFlow.div (dualTransDigraph M S) (route ep) U =
        (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
        (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0))
    (hcap_cancel : ∀ a : DualArc M S,
      ((clusterTreeEdges T).map fun ep => route ep a).sum -
      ((clusterTreeEdges T).map fun ep => route ep (dualArcRev a)).sum ≤
        (dualArcCap M S P a : ℤ)) :
    (∃ f : DualArc M S → ℕ,
      (∀ a : DualArc M S, f a ≤ dualArcCap M S P a) ∧
      (∀ U : FaceGroup M S,
        CutFlow.div (dualTransDigraph M S) (fun a => (f a : ℤ)) U = -e U)) ∧
    (∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U) := by
  let DG := dualTransDigraph M S
  have hdiv_list : ∀ (l : List (Finset (FaceGroup M S) × Finset (FaceGroup M S)))
      (U : FaceGroup M S),
      CutFlow.div DG (fun a => (l.map fun ep => route ep a).sum) U =
        (l.map fun ep => CutFlow.div DG (route ep) U).sum := by
    intro l U
    induction l with
    | nil => simp [CutFlow.div]
    | cons ep rest ih =>
      have hfn : (fun a => ((ep :: rest).map fun p => route p a).sum) =
          fun a => route ep a + (rest.map fun p => route p a).sum := by
        funext a; simp
      rw [hfn, CutFlow.div_add, ih, List.map_cons, List.sum_cons]
  have htree_div : ∀ (t : ClusterTree (FaceGroup M S)), t.Valid →
      (∀ ep ∈ clusterTreeEdges t, ∀ U : FaceGroup M S,
        CutFlow.div DG (route ep) U =
          (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
          (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0)) →
      ∀ U : FaceGroup M S,
        ((clusterTreeEdges t).map fun ep => CutFlow.div DG (route ep) U).sum =
          (if U ∈ t.verts then -e U else 0) +
          (if U = rep t.verts then ∑ x ∈ t.verts, e x else 0) := by
    refine clusterTree_ind (fun v _ _ U => ?_) (fun cs ih hval hloc U => ?_)
    · simp only [clusterTreeEdges, List.map_nil, List.sum_nil, ClusterTree.verts,
        Finset.mem_singleton, Finset.sum_singleton, hrep_sing v]
      by_cases h : U = v <;> simp [h]
    · unfold ClusterTree.Valid at hval
      rcases hval with ⟨hval_c, hpw⟩
      simp only [clusterTreeEdges, List.map_append, List.sum_append, List.map_flatten,
        List.sum_flatten, List.map_map, Function.comp_def]
      have hsub_eq : ∀ c ∈ cs,
          (CutFlow.div DG (route (c.verts, (ClusterTree.node cs).verts)) U) +
          ((clusterTreeEdges c).map fun ep => CutFlow.div DG (route ep) U).sum =
          (if U ∈ c.verts then -e U else 0) +
          (if U = rep (ClusterTree.node cs).verts then ∑ x ∈ c.verts, e x else 0) := by
        intro c hc
        have hep_mem : (c.verts, (ClusterTree.node cs).verts) ∈ clusterTreeEdges (.node cs) := by
          simp only [clusterTreeEdges, List.mem_append, List.mem_map]
          exact Or.inl ⟨c, hc, rfl⟩
        have h1 := hloc _ hep_mem U
        have h2 := ih c hc (hval_c c hc) (fun ep hep => hloc ep (by
          simp only [clusterTreeEdges, List.mem_append, List.mem_flatten, List.mem_map]
          exact Or.inr ⟨clusterTreeEdges c, ⟨c, hc, rfl⟩, hep⟩)) U
        rw [h1, h2]
        by_cases hU : U = rep c.verts
        · simp only [hU, ↓reduceIte]; ring
        · simp only [hU, ↓reduceIte, zero_add, add_zero]; ring
      have hpair : ∀ (l : List (ClusterTree (FaceGroup M S))),
          (l.map fun c => CutFlow.div DG (route (c.verts, (ClusterTree.node cs).verts)) U).sum +
          (l.map fun c => ((clusterTreeEdges c).map fun ep => CutFlow.div DG (route ep) U).sum).sum =
          (l.map fun c => CutFlow.div DG (route (c.verts, (ClusterTree.node cs).verts)) U +
            ((clusterTreeEdges c).map fun ep => CutFlow.div DG (route ep) U).sum).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ihl =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
            List.sum_cons, ← ihl]
          ring
      rw [hpair cs, List.map_congr_left hsub_eq]
      have hsplit_sum : ∀ (l : List (ClusterTree (FaceGroup M S))),
          (l.map fun c =>
            (if U ∈ c.verts then -e U else 0) +
            (if U = rep (ClusterTree.node cs).verts then ∑ x ∈ c.verts, e x else 0)).sum =
          (l.map fun c => if U ∈ c.verts then -e U else 0).sum +
          (if U = rep (ClusterTree.node cs).verts then (l.map fun c => ∑ x ∈ c.verts, e x).sum else 0) := by
        intro l; induction l with
        | nil => simp
        | cons a as ihl =>
          rw [List.map_cons, List.sum_cons, ihl, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons]
          by_cases hU : U = rep (ClusterTree.node cs).verts
          · simp only [hU, ↓reduceIte]; ring
          · simp only [hU, ↓reduceIte, add_zero]
      rw [hsplit_sum cs, ← clusterTree_sum_verts_node_int e hpw]
      congr 1
      have hind_cs : ∀ (l : List (ClusterTree (FaceGroup M S))),
          l.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) →
          (l.map fun c => if U ∈ c.verts then -e U else 0).sum =
            if U ∈ (ClusterTree.node l).verts then -e U else 0 := by
        intro l
        induction l with
        | nil => intro _; simp [ClusterTree.verts]
        | cons a as ihl =>
          intro hpwl
          rcases List.pairwise_cons.mp hpwl with ⟨hd, hpwl'⟩
          have hd_fold : Disjoint a.verts (ClusterTree.node as).verts :=
            disjoint_node_verts_local a.verts hd
          rw [List.map_cons, List.sum_cons, ihl hpwl']
          have hverts : (ClusterTree.node (a :: as)).verts = a.verts ∪ (ClusterTree.node as).verts := by
            simp [ClusterTree.verts]
          rw [hverts]
          by_cases h1 : U ∈ a.verts
          · have h2 : U ∉ (ClusterTree.node as).verts := Finset.disjoint_left.mp hd_fold h1
            simp [h1, h2]
          · by_cases h2 : U ∈ (ClusterTree.node as).verts <;> simp [h1, h2]
      exact hind_cs cs hpw
  let Fnet : DualArc M S → ℤ := fun a => ((clusterTreeEdges T).map fun ep => route ep a).sum
  have hFnet_div : ∀ U : FaceGroup M S, CutFlow.div DG Fnet U = -e U := fun U => by
    rw [hdiv_list (clusterTreeEdges T) U, htree_div T hT.1 hroute_div U, hT.2, hsum0]
    simp
  let net : DualArc M S → ℤ := fun a => Fnet a - Fnet (dualArcRev a)
  let f : DualArc M S → ℕ := fun a => (net a).toNat
  have hrev_equiv : DualArc M S ≃ DualArc M S :=
    { toFun := dualArcRev, invFun := dualArcRev,
      left_inv := dualArcRev_invol, right_inv := dualArcRev_invol }
  have hdiv_to_net : ∀ (g : DualArc M S → ℤ) (U : FaceGroup M S),
      CutFlow.div DG g U = ∑ a ∈ CutFlow.outArcs DG {U}, (g a - g (dualArcRev a)) := by
    intro g U
    rw [CutFlow.div, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_bij (fun a _ => dualArcRev a) (fun a ha => ?_)
      (fun a₁ _ a₂ _ h => by have := congrArg dualArcRev h; simpa [dualArcRev_invol] using this)
      (fun a ha => ?_) (fun a _ => by rw [dualArcRev_invol])
    · rcases CutFlow.mem_inArcs.mp ha with ⟨hs, ht⟩
      exact CutFlow.mem_outArcs.mpr ⟨by rwa [dualArcRev_src], by rwa [dualArcRev_tgt]⟩
    · rcases CutFlow.mem_outArcs.mp ha with ⟨hs, ht⟩
      exact ⟨dualArcRev a, CutFlow.mem_inArcs.mpr ⟨by rwa [dualArcRev_src], by rwa [dualArcRev_tgt]⟩,
        dualArcRev_invol a⟩
  have hf_cap : ∀ a : DualArc M S, f a ≤ dualArcCap M S P a := fun a => by
    have h := hcap_cancel a
    dsimp only [f, net, Fnet]
    omega
  have hf_div : ∀ U : FaceGroup M S, CutFlow.div DG (fun a => (f a : ℤ)) U = -e U := by
    intro U
    rw [hdiv_to_net (fun a => (f a : ℤ)) U, ← hFnet_div U, hdiv_to_net Fnet U]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hneg : net (dualArcRev a) = -net a := by
      dsimp only [net]; rw [dualArcRev_invol]; ring
    dsimp only [f]
    rw [hneg]
    by_cases h : 0 ≤ net a
    · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega)]; dsimp only [net]; omega
    · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; dsimp only [net]; omega
  exact ⟨⟨f, hf_cap, hf_div⟩,
    (exists_integral_dual_transshipment_iff M hconn hP hsum0).mp ⟨f, hf_cap, hf_div⟩⟩

/-! ### Three-Residue-One Exact Reduction `(10)` & Global Arc Reversal Transfer -/

/-- Canonical donor error vector for three distinct residue-1 groups (`donor ↦ -4`, other two `↦ +2`,
all other groups `↦ 0`). -/
noncomputable def threeDonorErr {M : OrientedCombMap D} {S : Finset M.Vertex}
    (G₀ G₁ G₂ : FaceGroup M S) (U : FaceGroup M S) : ℤ :=
  if U = G₀ then -4 else if U = G₁ ∨ U = G₂ then 2 else 0

/-- **Three-Residue-One Exact Reduction `(10)` (`three_residue_one_donor_reduction`):**
Suppose three distinct groups `G₀, G₁, G₂` have residue `1 (mod 3)` and all other groups have
residue `0 (mod 3)`, with donor `G₀` taking error `-4` and `G₁, G₂` taking `+2`. Then:
1. `IsValidErrorVector M S (threeDonorErr G₀ G₁ G₂)` holds unconditionally;
2. `(4)` holds on ALL simple ordinary circuits iff NO simple ordinary circuit has left shore
   containing `G₀` and avoiding `G₁, G₂` with `walkK w = 4`;
3. For any two-gap set `P`, `(6)` holds on ALL contracted shores `X` iff NO simple ordinary
   circuit has left shore containing `G₀` and avoiding `G₁, G₂` with
   `walkQF M S (twoGapReservedSet M S P) w = 1`! -/
theorem three_residue_one_donor_reduction (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (S P : Finset M.Vertex) (hPG : IsTwoGapSet M S P)
    (G₀ G₁ G₂ : FaceGroup M S) (h01 : G₀ ≠ G₁) (h02 : G₀ ≠ G₂) (h12 : G₁ ≠ G₂)
    (hres : (contractedLoad M S G₀ : ZMod 3) = 1 ∧
            (contractedLoad M S G₁ : ZMod 3) = 1 ∧
            (contractedLoad M S G₂ : ZMod 3) = 1 ∧
            ∀ U : FaceGroup M S, U ≠ G₀ → U ≠ G₁ → U ≠ G₂ → (contractedLoad M S U : ZMod 3) = 0) :
    let e := threeDonorErr G₀ G₁ G₂
    IsValidErrorVector M S e ∧
    ((∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
          3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6) ↔
     (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
          G₀ ∈ X → G₁ ∉ X → G₂ ∉ X → walkK w ≠ 4)) ∧
    ((∀ X : Finset (FaceGroup M S),
        0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U) ↔
     (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w →
        (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ X : Finset (FaceGroup M S),
          (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
            M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
          (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
            M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
          G₀ ∈ X → G₁ ∉ X → G₂ ∉ X → walkQF M S (twoGapReservedSet M S P) w ≠ 1)) := by
  dsimp only
  let e := threeDonorErr G₀ G₁ G₂
  have he_sum_X : ∀ X : Finset (FaceGroup M S),
      ∑ U ∈ X, e U =
        (if G₀ ∈ X then (-4 : ℤ) else 0) +
        (if G₁ ∈ X then (2 : ℤ) else 0) +
        (if G₂ ∈ X then (2 : ℤ) else 0) := by
    intro X
    have hsupp : ∀ U ∈ X, U ∉ ({G₀, G₁, G₂} : Finset (FaceGroup M S)) → e U = 0 := by
      intro U _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [e, threeDonorErr, hnot.1, hnot.2.1, hnot.2.2]
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := X) (s₂ := {G₀, G₁, G₂}))
      (fun U hUX hnot => hsupp U hUX (fun h => hnot (Finset.mem_inter.mpr ⟨hUX, h⟩)))]
    have hrew : ∑ U ∈ X ∩ {G₀, G₁, G₂}, e U =
        ∑ U ∈ ({G₀, G₁, G₂} : Finset (FaceGroup M S)), if U ∈ X then e U else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext U; simp [and_comm]) fun _ _ => rfl
    rw [hrew, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp [e, threeDonorErr, h01.symm, h02.symm, add_assoc]
  have hvalid : IsValidErrorVector M S e := by
    refine ⟨fun U => ?_, fun U => ?_, ?_⟩
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((contractedLoad M S U : ℤ) + e U) 3).mp ?_
      rw [Int.cast_add, Int.cast_natCast]
      by_cases h0 : U = G₀
      · subst h0
        simp only [e, threeDonorErr, ↓reduceIte, hres.1]; decide
      · by_cases h1 : U = G₁
        · subst h1
          simp only [e, threeDonorErr, h0, ↓reduceIte, true_or, hres.2.1]; decide
        · by_cases h2 : U = G₂
          · subst h2
            simp only [e, threeDonorErr, h0, ↓reduceIte, or_true, hres.2.2.1]; decide
          · simp only [e, threeDonorErr, h0, h1, h2, ↓reduceIte, or_self, Int.cast_zero, add_zero]
            exact hres.2.2.2 U h0 h1 h2
    · dsimp only [e, threeDonorErr]
      split_ifs
      · exact ⟨-2, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    · rw [he_sum_X Finset.univ]; simp
  have h3_dvd : ∀ X : Finset (FaceGroup M S), (3 : ℤ) ∣ ((shoreKL M S X : ℤ) + ∑ U ∈ X, e U) := by
    intro X
    have h1 : (3 : ℤ) ∣ ∑ U ∈ X, ((contractedLoad M S U : ℤ) + e U) :=
      Finset.dvd_sum fun U _ => hvalid.1 U
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_contractedLoad_eq_three_internal_add_shoreKL M S X] at h1
    push_cast at h1
    obtain ⟨q, hq⟩ := h1
    exact ⟨q - (internalCount (dSrcL M S) (dDstL M S) X : ℤ), by omega⟩
  refine ⟨hvalid, ?_, ?_⟩
  · constructor
    · intro h4 u w hsc hord X hmf hmt hG0 hG1 hG2 hK4
      have hlo := (h4 u w hsc hord X hmf hmt).1
      rw [he_sum_X X] at hlo
      simp only [hG0, hG1, hG2, ↓reduceIte] at hlo
      omega
    · intro hno4 u w hsc hord X hmf hmt
      obtain ⟨X', hX'ne, hX'nu, hmf', hmt', hK', _⟩ :=
        simple_ordinary_circuit_group_shore M hconn hP S hsc hord
      have hXeq := groupShore_eq_of_same_circuit_boundary M hconn S hsc.1 hmf hmt hmf' hmt'
      subst hXeq
      have hK_ge3 : 3 ≤ walkK w := by
        have hU := shore_k_ge_three M hconn hloop hnd (liftGroupShore M S X)
          ((liftGroupShore_nonempty_iff M S X).mpr hX'ne)
          (fun h => hX'nu ((liftGroupShore_eq_univ_iff M S X).mp h))
        have hsum := sum_faceLoad_eq_three_internal_add_cut M (liftGroupShore M S X)
        have hdl := liftGroupShore_dualOut_dualIn M S X
        have hK3 : 3 ≤ shoreKL M S X := by
          unfold shoreKL; rw [← hdl.2.2.1, ← hdl.2.2.2.1]; omega
        omega
      obtain ⟨q, hq⟩ := h3_dvd X
      rw [← hK'] at hq
      have hsumX := he_sum_X X
      dsimp only [e] at hq hsumX
      by_cases b0 : G₀ ∈ X <;> by_cases b1 : G₁ ∈ X <;> by_cases b2 : G₂ ∈ X
      all_goals
        simp only [b0, b1, b2, ↓reduceIte] at hsumX
        try (have hne4 := hno4 u w hsc hord X hmf hmt b0 b1 b2)
        omega
  · rw [shore_QF_add_err_nonneg_iff_simple_ordinary_circuits M hconn hP S hvalid.2.2
      (twoGapReservedSet M S P)]
    constructor
    · intro hall u w hsc hord X hmf hmt hG0 hG1 hG2 hQ1
      have h0 := hall u w hsc hord X hmf hmt
      rw [he_sum_X X] at h0
      simp only [hG0, hG1, hG2, ↓reduceIte] at h0
      omega
    · intro hno1 u w hsc hord X hmf hmt
      obtain ⟨X', _, _, hmf', hmt', hK', _⟩ :=
        simple_ordinary_circuit_group_shore M hconn hP S hsc hord
      have hXeq := groupShore_eq_of_same_circuit_boundary M hconn S hsc.1 hmf hmt hmf' hmt'
      subst hXeq
      have hqnn := walkQF_nonneg_of_twoGap M hPG hsc.2.1
      obtain ⟨q, hq⟩ := h3_dvd X
      rw [← hK'] at hq
      have h3Q : (3 : ℤ) ∣ (walkQF M S (twoGapReservedSet M S P) w + ∑ U ∈ X, e U) := by
        unfold walkQF
        exact ⟨q - (walkBF M S (twoGapReservedSet M S P) w : ℤ), by omega⟩
      obtain ⟨q', hq'⟩ := h3Q
      have hsumX := he_sum_X X
      by_cases b0 : G₀ ∈ X <;> by_cases b1 : G₁ ∈ X <;> by_cases b2 : G₂ ∈ X
      all_goals
        simp only [b0, b1, b2, ↓reduceIte] at hsumX
        try (have hne1 := hno1 u w hsc hord X hmf hmt b0 b1 b2)
        omega

/-! ### Global Arc Reversal Transfer (Residue 2 ↔ Residue 1) -/

/-- Reversing ALL arcs of `M` (`M' := reorientMap M (fun _ => true)`) replaces every face load
`d_f` by `3 * faceDeg f - d_f`, negating `(faceLoad M f : ZMod 3)`! -/
lemma faceLoad_reorientMap_all_true (M : OrientedCombMap D) (f : M.Face) :
    faceLoad (reorientMap M (fun _ => true)) f + faceLoad M f = 3 * M.faceDeg f := by
  let M' := reorientMap M (fun _ => true)
  let eqv := reorientFwdEquiv M (fun _ => true)
  have h0 : oriOutDeg (dSrc M') (dDst M') (fun _ => false) f =
      oriOutDeg (dSrc M) (dDst M) (fun _ => true) f := by
    unfold oriOutDeg
    refine Finset.card_bij (fun e' _ => eqv.symm e') (fun e' he' => ?_)
      (fun _ _ _ _ h => eqv.symm.injective h) (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      simp only [oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc] at he'
      have hf := reorientFwdEquiv_faceOf M (fun _ => true) (eqv.symm e')
      rw [eqv.apply_symm_apply] at hf
      simp only [↓reduceIte] at hf
      simp only [oriSrc, ↓reduceIte, dDst]
      exact hf.symm.trans he'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [oriSrc, ↓reduceIte, dDst] at he
      refine ⟨eqv e, ?_, eqv.symm_apply_apply e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc]
      have hf := reorientFwdEquiv_faceOf M (fun _ => true) e
      simp only [↓reduceIte] at hf
      exact hf.trans he
  have h1 : oriOutDeg (dSrc M') (dDst M') (fun _ => true) f =
      oriOutDeg (dSrc M) (dDst M) (fun _ => false) f := by
    unfold oriOutDeg
    refine Finset.card_bij (fun e' _ => eqv.symm e') (fun e' he' => ?_)
      (fun _ _ _ _ h => eqv.symm.injective h) (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      simp only [oriSrc, ↓reduceIte, dDst] at he'
      have hf := reorientFwdEquiv_faceOf_α M (fun _ => true) (eqv.symm e')
      rw [eqv.apply_symm_apply] at hf
      simp only [↓reduceIte] at hf
      simp only [oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc]
      exact hf.symm.trans he'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc] at he
      refine ⟨eqv e, ?_, eqv.symm_apply_apply e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, ↓reduceIte, dDst]
      have hf := reorientFwdEquiv_faceOf_α M (fun _ => true) e
      simp only [↓reduceIte] at hf
      exact hf.trans he
  have hdeg : oriOutDeg (dSrc M) (dDst M) (fun _ => false) f +
      oriOutDeg (dSrc M) (dDst M) (fun _ => true) f = M.faceDeg f := by
    unfold oriOutDeg CombMap.faceDeg orbitSize
    have hbij0 : (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (fun _ => false) e = f).card =
        (Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = true).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun d hd => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc] at he ⊢
        exact ⟨he, e.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        refine ⟨⟨d, hd.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, Bool.false_eq_true, ↓reduceIte, dSrc]
        exact hd.1
    have hbij1 : (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (fun _ => true) e = f).card =
        (Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = false).card := by
      refine Finset.card_bij (fun e _ => M.α e.1) (fun e he => ?_)
        (fun _ _ _ _ h => Subtype.ext (M.α.injective h)) (fun d hd => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, ↓reduceIte, dDst] at he ⊢
        exact ⟨he, by rw [M.dir_α, e.2]; rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hd.2]; rfl
        refine ⟨⟨M.α d, hαt⟩, ?_, M.α_invol d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, oriSrc, ↓reduceIte, dDst, M.α_invol]
        exact hd.1
    rw [hbij0, hbij1, ← Finset.card_union_of_disjoint]
    · congr 1; ext d
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases M.dir d <;> simp [CombMap.faceOf]
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact Bool.noConfusion h2.2
  rw [faceLoad_eq_oriOutDeg M' f, faceLoad_eq_oriOutDeg M f, h0, h1]
  omega

lemma faceLoad_reorientMap_all_true_zmod3 (M : OrientedCombMap D) (f : M.Face) :
    (faceLoad (reorientMap M (fun _ => true)) f : ZMod 3) = -(faceLoad M f : ZMod 3) := by
  have h := congrArg (Nat.cast (R := ZMod 3)) (faceLoad_reorientMap_all_true M f)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Reversing a `List.IsDirCycle` in the reversed digraph yields a `List.IsDirCycle` in the
original digraph. -/
private lemma isDirCycle_reverse_flip (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (flip : M.FwdDarts → Bool) {cyc : List M.Vertex}
    (hc : IsDirCycle (flipDigraph M.src M.tgt flip hloop) cyc) :
    IsDirCycle (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop) cyc.reverse := by
  have hadj_rev : ∀ x y : M.Vertex,
      (flipDigraph M.src M.tgt flip hloop).adj x y →
      (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop).adj y x := by
    rintro x y ⟨e, hs, ht⟩
    refine ⟨e, ?_, ?_⟩
    · cases hf : flip e <;> simp [hf] at hs ht ⊢ <;> exact ht
    · cases hf : flip e <;> simp [hf] at hs ht ⊢ <;> exact hs
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  have hne' : cyc.reverse ≠ [] := by simp [hne]
  have hnd' : cyc.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hw' : ∀ l : List M.Vertex,
      IsDirWalk (flipDigraph M.src M.tgt flip hloop) l →
      IsDirWalk (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop) l.reverse := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a rest ih =>
      intro hwl
      cases rest with
      | nil => simp [IsDirWalk]
      | cons b t =>
        have h1 : IsDirWalk (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop) (b :: t).reverse :=
          ih hwl.2
        have hlast_bt : (b :: t).reverse.getLast (by simp) = b := by
          rw [List.getLast_reverse]; rfl
        have hcat : ∀ {p : List M.Vertex} (hp : p ≠ []),
            IsDirWalk (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop) p →
            (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop).adj (p.getLast hp) a →
            IsDirWalk (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop) (p ++ [a]) := by
          intro p
          induction p with
          | nil => intro hp _ _; exact (hp rfl).elim
          | cons u r ihp =>
            intro _ hwp hadj
            cases r with
            | nil => exact ⟨hadj, trivial⟩
            | cons v r' =>
              exact ⟨hwp.1, ihp (List.cons_ne_nil v r') hwp.2
                (by simpa [List.getLast_cons (List.cons_ne_nil v r')] using hadj)⟩
        simpa [List.reverse_cons] using hcat (by simp) h1 (hlast_bt ▸ hadj_rev a b hwl.1)
  have hcl' : (flipDigraph M.src M.tgt (fun e => !(flip e)) hloop).adj
      (cyc.reverse.getLast hne') (cyc.reverse.head hne') := by
    rw [List.getLast_reverse, List.head_reverse]
    exact hadj_rev _ _ hcl
  exact ⟨hne', hnd', hw' cyc hw, hcl'⟩

/-- **Global Arc Reversal Transfer (`exact_orders_and_dicoloring_of_reverseAll`):**
Exact 2-of-3 linear orders, 3 dual strong flips, and universal simultaneous 2-dicoloring for
`M' := reorientMap M (fun _ => true)` transfer verbatim back to `M` (reversing each linear order
via `Fin.rev` and retaining the exact same ordinary coloring `p`)! -/
theorem exact_orders_and_dicoloring_of_reverseAll (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (S : Finset M.Vertex)
    (hrev :
      let M' := reorientMap M (fun _ => true)
      have hloop' : ∀ e : M'.FwdDarts, M'.src e ≠ M'.tgt e := fun e => by
        have h1 := reorientFwdEquiv_src M (fun _ => true) ((reorientFwdEquiv M (fun _ => true)).symm e)
        have h2 := reorientFwdEquiv_tgt M (fun _ => true) ((reorientFwdEquiv M (fun _ => true)).symm e)
        rw [(reorientFwdEquiv M (fun _ => true)).apply_symm_apply] at h1 h2
        simp only [↓reduceIte] at h1 h2
        rw [h1, h2]; exact Ne.symm (hloop _)
      (∃ (col : M'.FwdDarts → Fin 3) (ord : Fin 3 → M'.Vertex ≃ Fin (Fintype.card M'.Vertex)),
        (∀ i : Fin 3, ∀ cyc : List M'.Vertex,
          ¬ IsDirCycle (flipDigraph M'.src M'.tgt (fun ed => decide (col ed = i)) hloop') cyc) ∧
        (∀ i : Fin 3, ∀ U : Finset M'.Face,
          ¬ (reorientMap M' (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
        (∀ (i : Fin 3) (ed : M'.FwdDarts),
          if col ed = i then (ord i (M'.tgt ed)).1 < (ord i (M'.src ed)).1
          else (ord i (M'.src ed)).1 < (ord i (M'.tgt ed)).1) ∧
        (∀ ed : M'.FwdDarts,
          (Finset.univ.filter fun i : Fin 3 =>
            (ord i (M'.src ed)).1 < (ord i (M'.tgt ed)).1).card = 2)) ∧
      (∃ (p : M'.Vertex → Bool),
        let Dpr' := flipDigraph M'.src M'.tgt (fun _ => false) hloop'
        let U₀ : Finset M'.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
        let U₁ : Finset M'.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
        Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
        U₀ ∪ U₁ ∪ S = Finset.univ ∧
        (∀ cyc : List M'.Vertex, IsDirCycle Dpr' cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
        (∀ cyc : List M'.Vertex, IsDirCycle Dpr' cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
        (∀ q : M'.Vertex → Bool, (∀ v : M'.Vertex, v ∉ S → q v = p v) →
          ∀ (b : Bool) (cyc : List M'.Vertex), IsDirCycle Dpr' cyc → ¬ (∀ v ∈ cyc, q v = b)))) :
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS : M.IsSimpleMap,
          (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) := by
  let M' := reorientMap M (fun _ => true)
  let eqv := reorientFwdEquiv M (fun _ => true)
  have hsrc_eq : ∀ e : M.FwdDarts, M'.src (eqv e) = M.tgt e := fun e => by
    have h := reorientFwdEquiv_src M (fun _ => true) e; simpa using h
  have htgt_eq : ∀ e : M.FwdDarts, M'.tgt (eqv e) = M.src e := fun e => by
    have h := reorientFwdEquiv_tgt M (fun _ => true) e; simpa using h
  rcases hrev with ⟨⟨col', ord', _, hdicut', hdir', _⟩, ⟨p, _, _, _, _, hno0', hno1', hq'⟩⟩
  let col : M.FwdDarts → Fin 3 := fun e => col' (eqv e)
  have hcardV : Fintype.card M'.Vertex = Fintype.card M.Vertex := Fintype.card_congr (Equiv.refl _)
  let vEqv : M.Vertex ≃ M'.Vertex := Equiv.refl _
  let ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex) :=
    fun i => (vEqv.trans (ord' i)).trans ((finCongr hcardV).trans Fin.revPerm)
  have hord_dir : ∀ (i : Fin 3) (ed : M.FwdDarts),
      if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
      else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1 := by
    intro i ed
    have h := hdir' i (eqv ed)
    rw [hsrc_eq ed, htgt_eq ed] at h
    have hval : ∀ v : M.Vertex, (ord i v).1 = Fintype.card M.Vertex - ((ord' i v).1 + 1) := fun v => by
      dsimp only [ord, vEqv]
      simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
      rfl
    rw [hval (M.src ed), hval (M.tgt ed)]
    dsimp only [col]
    have h1 : (ord' i (M.src ed)).1 < Fintype.card M.Vertex :=
      lt_of_lt_of_eq (ord' i (M.src ed)).2 hcardV
    have h2 : (ord' i (M.tgt ed)).1 < Fintype.card M.Vertex :=
      lt_of_lt_of_eq (ord' i (M.tgt ed)).2 hcardV
    by_cases hc : col' (eqv ed) = i
    · simp only [hc, ↓reduceIte] at h ⊢; omega
    · simp only [hc, ↓reduceIte] at h ⊢; omega
  have hacyc : ∀ i : Fin 3, ∀ cyc : List M.Vertex,
      ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc := by
    intro i cyc hc
    have hinc : ∀ x y : M.Vertex,
        (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop).adj x y →
        (ord i x).1 < (ord i y).1 := by
      rintro x y ⟨ed, hs, ht⟩
      have hd := hord_dir i ed
      by_cases hci : col ed = i
      · simp only [hci, decide_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
      · simp only [hci, decide_false, Bool.false_eq_true, ↓reduceIte] at hs ht hd
        rw [← hs, ← ht]; exact hd
    have hwalk_lt : ∀ {l : List M.Vertex} (hl : l ≠ []),
        IsDirWalk (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) l →
        (ord i (l.head hl)).1 ≤ (ord i (l.getLast hl)).1 := by
      intro l
      induction l with
      | nil => intro hl _; exact (hl rfl).elim
      | cons a rest ih =>
        intro _ hw
        cases rest with
        | nil => exact le_rfl
        | cons b t =>
          have h1 := hinc a b hw.1
          have h2 := ih (List.cons_ne_nil b t) hw.2
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t)] at h2 ⊢
          omega
    have hle := hwalk_lt hc.1 hc.2.2.1
    have hlt := hinc _ _ hc.2.2.2
    omega
  have hdicut : ∀ i : Fin 3, ∀ U : Finset M.Face,
      ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U := by
    intro i U hU
    -- Note `reorientMap M flip` and `reorientMap M' flip'` have opposite dart directions (`dir = !dir'`),
    -- so `U` is a dual dicut shore in `reorientMap M flip` iff `Uᶜ` is a dual dicut shore in `reorientMap M' flip'`!
    let flip : M.FwdDarts → Bool := fun ed => decide (col ed = i)
    let flip' : M'.FwdDarts → Bool := fun ed => decide (col' ed = i)
    have hdir_opp : ∀ d : D,
        (reorientMap M flip).dir d = !((reorientMap M' flip').dir d) := by
      intro d
      cases hd : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
        have hM'd : M'.dir d = true := by simp [M', reorientMap, hd]
        have heqv : (⟨d, hM'd⟩ : M'.FwdDarts) = eqv ⟨M.α d, hαt⟩ := by
          apply Subtype.ext; simp [eqv, reorientFwdEquiv, M.α_invol]
        have hcol_eq : flip ⟨M.α d, hαt⟩ = flip' ⟨d, hM'd⟩ := by
          dsimp only [flip, flip', col]; rw [heqv]
        simp only [reorientMap, hd, hM'd, Bool.false_eq_true, ↓reduceDIte, hcol_eq]
        cases flip' ⟨d, hM'd⟩ <;> rfl
      · have hM'd : M'.dir d = false := by simp [M', reorientMap, hd]
        have hM'α : M'.dir (M.α d) = true := by simp [M', reorientMap, hd, M.dir_α]
        have heqv : (⟨M.α d, hM'α⟩ : M'.FwdDarts) = eqv ⟨d, hd⟩ := by
          apply Subtype.ext; simp [eqv, reorientFwdEquiv]
        have hcol_eq : flip ⟨d, hd⟩ = flip' ⟨M.α d, hM'α⟩ := by
          dsimp only [flip, flip', col]; rw [heqv]
        simp only [reorientMap, hd, hM'd, Bool.false_eq_true, ↓reduceDIte, hcol_eq]
        change (!flip' ⟨M.α d, hM'α⟩) = (!flip' ⟨M.α d, hM'α⟩)
        rfl
    refine hdicut' i Uᶜ ⟨?_, ?_, ?_⟩
    · obtain ⟨f, hf⟩ := CutFlow.exists_not_mem_of_ne_univ hU.2.1
      exact ⟨f, Finset.mem_compl.mpr hf⟩
    · intro hall
      obtain ⟨f, hf⟩ := hU.1
      have : f ∈ Uᶜ := hall ▸ Finset.mem_univ f
      exact (Finset.mem_compl.mp this) hf
    · ext e'
      simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      have h1' : M.faceOf e'.1 ∈ U := by
        have : M.faceOf e'.1 ∉ Uᶜ := h1
        exact not_not.mp (mt Finset.mem_compl.mpr this)
      have h2' : M.faceOf (M.α e'.1) ∉ U := Finset.mem_compl.mp h2
      have hdt : (reorientMap M flip).dir (M.α e'.1) = true := by
        rw [hdir_opp (M.α e'.1)]
        have hαeq : M.α e'.1 = (reorientMap M' flip').α e'.1 := rfl
        rw [hαeq, (reorientMap M' flip').dir_α, e'.2]; rfl
      have hmem : (⟨M.α e'.1, hdt⟩ : (reorientMap M flip).FwdDarts) ∈
          (reorientMap M flip).dualInDarts U := by
        simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h2', ?_⟩
        change M.faceOf (M.α (M.α e'.1)) ∈ U
        rwa [M.α_invol]
      rw [hU.2.2] at hmem
      exact Finset.notMem_empty _ hmem
  have hvote : ∀ ed : M.FwdDarts,
      (Finset.univ.filter fun i : Fin 3 =>
        (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2 := by
    intro ed
    have heq : (Finset.univ.filter fun i : Fin 3 => (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) =
        Finset.univ.erase (col ed) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      have hd := hord_dir i ed
      by_cases h : col ed = i
      · simp only [h, ↓reduceIte] at hd; exact ⟨fun hlt => by omega, fun hne => (hne h.symm).elim⟩
      · simp only [h, ↓reduceIte] at hd; exact ⟨fun _ => Ne.symm h, fun _ => hd⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  -- Transfer the universal simultaneous 2-dicoloring `p` by reversing directed cycles!
  have hcyc_transfer : ∀ cyc : List M.Vertex,
      IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
      IsDirCycle (flipDigraph M'.src M'.tgt (fun _ => false) (fun e => by
        have h1 := reorientFwdEquiv_src M (fun _ => true) (eqv.symm e)
        have h2 := reorientFwdEquiv_tgt M (fun _ => true) (eqv.symm e)
        rw [eqv.apply_symm_apply] at h1 h2; simp only [↓reduceIte] at h1 h2
        rw [h1, h2]; exact Ne.symm (hloop _))) cyc.reverse := by
    intro cyc hc
    have hrev1 := isDirCycle_reverse_flip M hloop (fun _ => false) hc
    have hadj_eq : ∀ x y : M.Vertex,
        (flipDigraph M.src M.tgt (fun _ => true) hloop).adj x y ↔
        (flipDigraph M'.src M'.tgt (fun _ => false) (fun e => by
          have h1 := reorientFwdEquiv_src M (fun _ => true) (eqv.symm e)
          have h2 := reorientFwdEquiv_tgt M (fun _ => true) (eqv.symm e)
          rw [eqv.apply_symm_apply] at h1 h2; simp only [↓reduceIte] at h1 h2
          rw [h1, h2]; exact Ne.symm (hloop _))).adj x y := by
      intro x y
      constructor
      · rintro ⟨e, hs, ht⟩
        exact ⟨eqv e, (hsrc_eq e).trans hs, (htgt_eq e).trans ht⟩
      · rintro ⟨e', hs, ht⟩
        refine ⟨eqv.symm e', ?_, ?_⟩
        · have h := hsrc_eq (eqv.symm e'); rw [eqv.apply_symm_apply] at h; exact h.symm.trans hs
        · have h := htgt_eq (eqv.symm e'); rw [eqv.apply_symm_apply] at h; exact h.symm.trans ht
    rcases hrev1 with ⟨hne, hnd, hw, hcl⟩
    exact ⟨hne, hnd, isDirWalk_mono (fun x y h => (hadj_eq x y).mp h) hw, (hadj_eq _ _).mp hcl⟩
  refine ⟨⟨col, ord, hacyc, hdicut, hord_dir, hvote⟩, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2; exact Bool.noConfusion h2.2
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact h1.1 h2
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact h1.1 h2
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · cases hp : p v
      · exact Or.inl (Or.inl ⟨hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨hv, rfl⟩)
  · intro cyc hc hall
    refine hno0' cyc.reverse (hcyc_transfer cyc hc) fun v hv => ?_
    let vM : M.Vertex := v
    have hmem := hall vM (List.mem_reverse.mp hv)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have h1' : vM ∉ S ∧ p vM = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact h1
      apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1'
    · exact Finset.mem_union_right _ h2
  · intro cyc hc hall
    refine hno1' cyc.reverse (hcyc_transfer cyc hc) fun v hv => ?_
    let vM : M.Vertex := v
    have hmem := hall vM (List.mem_reverse.mp hv)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have h1' : vM ∉ S ∧ p vM = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact h1
      apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1'
    · exact Finset.mem_union_right _ h2
  · intro q hq
    have hno_q : ∀ (b : Bool) (cyc : List M.Vertex),
        IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
        ¬ (∀ v ∈ cyc, q v = b) := fun b cyc hc hall =>
      hq' q hq b cyc.reverse (hcyc_transfer cyc hc) (fun v hv => hall v (List.mem_reverse.mp hv))
    exact ⟨hno_q, fun hS => isAcyclicColoring_toDigraph_of_no_mono_dicycle M hS q hno_q⟩

end TwoGapTransshipment

/-! ## Section 4: Sphere Triangulation Geometry, Euler Donor Selection & Empty-Side Polygons -/

section SphereTriangulationGeometry

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Undirected vertex adjacency in a combinatorial map `M`. -/
def UndirAdj (M : CombMap D) (u v : M.Vertex) : Prop :=
  ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v

lemma undirAdj_symm {M : CombMap D} {u v : M.Vertex} (h : UndirAdj M u v) : UndirAdj M v u := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨M.α d, h2, by simpa [M.α_invol] using h1⟩

lemma undirAdj_irrefl_of_simple {M : CombMap D} (hS : M.IsSimpleMap) (u : M.Vertex) :
    ¬ UndirAdj M u u := by
  rintro ⟨d, h1, h2⟩
  exact hS.1 d (h1.trans h2.symm)

lemma undirAdj_iff_fwdDarts (M : OrientedCombMap D) (u v : M.Vertex) :
    UndirAdj M.toCombMap u v ↔
      ∃ e : M.FwdDarts, (M.src e = u ∧ M.tgt e = v) ∨ (M.src e = v ∧ M.tgt e = u) := by
  constructor
  · rintro ⟨d, h1, h2⟩
    cases hd : M.dir d
    · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
      exact ⟨⟨M.α d, hαt⟩, Or.inr ⟨h2, by simpa [OrientedCombMap.tgt, M.α_invol] using h1⟩⟩
    · exact ⟨⟨d, hd⟩, Or.inl ⟨h1, h2⟩⟩
  · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e.1, h1, h2⟩
    · exact ⟨M.α e.1, h2, by simpa [OrientedCombMap.src, M.α_invol] using h1⟩

/-- Existence of an undirected walk of exact length `k` from `u` to `v` in `M`. -/
def HasUndirWalkLen (M : CombMap D) (k : ℕ) (u v : M.Vertex) : Prop :=
  ∃ f : ℕ → M.Vertex, f 0 = u ∧ f k = v ∧ ∀ j < k, UndirAdj M (f j) (f (j + 1))

/-- Pairwise undirected graph distance at least `d` among distinct vertices of `S`. -/
def PairwiseDistGe (M : CombMap D) (S : Finset M.Vertex) (d : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ k < d, ¬ HasUndirWalkLen M k x y

lemma pairwiseDistGe_mono {M : CombMap D} {S : Finset M.Vertex} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (h : PairwiseDistGe M S d₂) : PairwiseDistGe M S d₁ :=
  fun x hx y hy hxy k hk => h x hx y hy hxy k (lt_of_lt_of_le hk hle)

/-- Directed arc adjacency in an oriented map: `∃ e : M.FwdDarts, M.src e = u ∧ M.tgt e = v`. -/
def DirArc (M : OrientedCombMap D) (u v : M.Vertex) : Prop :=
  ∃ e : M.FwdDarts, M.src e = u ∧ M.tgt e = v

lemma dirArc_to_undirAdj {M : OrientedCombMap D} {u v : M.Vertex} (h : DirArc M u v) :
    UndirAdj M.toCombMap u v :=
  let ⟨e, h1, h2⟩ := h; ⟨e.1, h1, h2⟩

lemma dirArc_asym_of_simple {M : OrientedCombMap D} (hS : M.IsSimpleMap) {u v : M.Vertex}
    (h1 : DirArc M u v) (h2 : DirArc M v u) : False := by
  obtain ⟨e₁, hs1, ht1⟩ := h1
  obtain ⟨e₂, hs2, ht2⟩ := h2
  change M.vertOf e₁.1 = u at hs1
  change M.vertOf (M.α e₁.1) = v at ht1
  change M.vertOf e₂.1 = v at hs2
  change M.vertOf (M.α e₂.1) = u at ht2
  have heq : M.α e₁.1 = e₂.1 :=
    hS.2 (M.α e₁.1) e₂.1 (ht1.trans hs2.symm) (by simpa [M.α_invol] using hs1.trans ht2.symm)
  have hd : M.dir e₂.1 = false := by rw [← heq, M.dir_α, e₁.2]; rfl
  rw [e₂.2] at hd
  exact Bool.noConfusion hd

lemma dirArc_or_of_undirAdj {M : OrientedCombMap D} {u v : M.Vertex}
    (h : UndirAdj M.toCombMap u v) : DirArc M u v ∨ DirArc M v u := by
  obtain ⟨e, h1 | h2⟩ := (undirAdj_iff_fwdDarts M u v).mp h
  · exact Or.inl ⟨e, h1⟩
  · exact Or.inr ⟨e, h2⟩

/-- Undirected reachability avoiding a vertex separator `W`. -/
def UndirReachAvoiding (M : CombMap D) (W : Finset M.Vertex) (u v : M.Vertex) : Prop :=
  ∃ k : ℕ, ∃ f : ℕ → M.Vertex,
    f 0 = u ∧ f k = v ∧ (∀ j ≤ k, f j ∉ W) ∧ ∀ j < k, UndirAdj M (f j) (f (j + 1))

/-- Graph `k`-connectivity of the underlying undirected graph of `M`:
`k < |V(M)|` and removing any set `W` of fewer than `k` vertices leaves every remaining pair
connected by an undirected walk avoiding `W`. -/
def IsKConnected (M : CombMap D) (k : ℕ) : Prop :=
  k < M.numVertices ∧
  ∀ W : Finset M.Vertex, W.card < k → ∀ u v : M.Vertex, u ∉ W → v ∉ W → UndirReachAvoiding M W u v

/-- Graph `5`-connectivity (`IsKConnected M 5`). -/
abbrev IsFiveConnected (M : CombMap D) : Prop := IsKConnected M 5

/-- Every vertex of a simple `k`-connected map has degree at least `k`. -/
theorem min_vertexDeg_ge_of_isKConnected (M : CombMap D) (hS : M.IsSimpleMap) {k : ℕ}
    (hconn : IsKConnected M k) (v : M.Vertex) : k ≤ M.vertexDeg v := by
  let W : Finset M.Vertex := Finset.univ.filter fun u => UndirAdj M v u
  have hW_card : M.vertexDeg v = W.card := by
    unfold CombMap.vertexDeg orbitSize
    refine Finset.card_bij (fun d _ => M.vertOf (M.α d)) (fun d hd => ?_)
      (fun d₁ h1 d₂ h2 heq => ?_) (fun u hu => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, (Finset.mem_filter.mp hd).2, rfl⟩
    · exact hS.2 d₁ d₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
    · obtain ⟨d, h1, h2⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
  by_contra hlt
  have hWk : W.card < k := by omega
  have hv_notW : v ∉ W := fun hv => undirAdj_irrefl_of_simple hS v (Finset.mem_filter.mp hv).2
  have hins_lt : (insert v W).card < Fintype.card M.Vertex := by
    rw [Finset.card_insert_of_notMem hv_notW]
    have hV : k < Fintype.card M.Vertex := hconn.1
    omega
  have hne_univ : insert v W ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ] at hins_lt; exact lt_irrefl _ hins_lt
  obtain ⟨w, hw⟩ := CutFlow.exists_not_mem_of_ne_univ hne_univ
  simp only [Finset.mem_insert, not_or] at hw
  obtain ⟨len, f, hf0, hflen, hfav, hfstep⟩ := hconn.2 W hWk v w hv_notW hw.2
  have hlen_pos : 0 < len := by
    by_contra h0
    have hl0 : len = 0 := by omega
    rw [hl0, hf0] at hflen
    exact hw.1 hflen.symm
  have h1W : f 1 ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hfstep 0 hlen_pos⟩
  exact hfav 1 (by omega) h1W

/-- Darts leaving a face shore `U` (`faceOf d ∈ U ∧ faceOf (α d) ∉ U`). -/
noncomputable def undirCutDarts (M : CombMap D) (U : Finset M.Face) : Finset D :=
  Finset.univ.filter fun d => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U

/-- A face shore `U` whose dual boundary is supported on a vertex set `B`. -/
def IsCycleShore (M : CombMap D) (B : Finset M.Vertex) (U : Finset M.Face) : Prop :=
  ∀ d ∈ undirCutDarts M U, M.vertOf d ∈ B ∧ M.vertOf (M.α d) ∈ B

/-- Interior vertices of a face shore `U` relative to boundary set `B`:
vertices `v ∉ B` whose entire incident face star lies in `U`. -/
noncomputable def intVerts (M : CombMap D) (U : Finset M.Face) (B : Finset M.Vertex) :
    Finset M.Vertex :=
  Finset.univ.filter fun v => v ∉ B ∧ ∀ f : M.Face, FaceIncident M v f → f ∈ U

lemma isCycleShore_compl {M : CombMap D} {B : Finset M.Vertex} {U : Finset M.Face}
    (h : IsCycleShore M B U) : IsCycleShore M B Uᶜ := by
  intro d hd
  rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
  rw [Finset.mem_compl] at h1 h2
  have hα : M.α d ∈ undirCutDarts M U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp h2, by simpa [M.α_invol] using h1⟩
  have ⟨ha, hb⟩ := h (M.α d) hα
  exact ⟨by simpa [M.α_invol] using hb, ha⟩

/-- On any `IsCycleShore M B U`, at every vertex `v ∉ B` all incident faces agree on membership
in `U`! -/
lemma face_mem_shore_const_at_nonboundary_vert {M : CombMap D} {B : Finset M.Vertex}
    {U : Finset M.Face} (hU : IsCycleShore M B U) {v : M.Vertex} (hv : v ∉ B) :
    ∀ f₁ f₂ : M.Face, FaceIncident M v f₁ → FaceIncident M v f₂ → (f₁ ∈ U ↔ f₂ ∈ U) := by
  have hσ_step : ∀ d : D, M.vertOf d = v → (M.faceOf (M.σ d) ∈ U ↔ M.faceOf d ∈ U) := by
    intro d hdv
    have hφ_eq : M.faceOf (M.α (M.σ d)) = M.faceOf d := by
      have hφ_as : M.φ (M.α (M.σ d)) = d := by
        simp only [CombMap.φ_apply, M.α_invol, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [← M.faceOf_φ (M.α (M.σ d)), hφ_as]
    rw [← hφ_eq]
    constructor <;> intro hmem
    · by_contra hnot
      have hcut : M.σ d ∈ undirCutDarts M U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, hnot⟩
      exact hv (by simpa [M.vertOf_σ, hdv] using (hU _ hcut).1)
    · by_contra hnot
      have hcut : M.α (M.σ d) ∈ undirCutDarts M U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, by simpa [M.α_invol] using hnot⟩
      exact hv (by simpa [M.α_invol, M.vertOf_σ, hdv] using (hU _ hcut).2)
  have hσ_pow : ∀ (n : ℕ) (d : D), M.vertOf d = v →
      (M.faceOf ((M.σ ^ n) d) ∈ U ↔ M.faceOf d ∈ U) := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hdv
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hvn : M.vertOf ((M.σ ^ n) d) = v := by
        rw [← hdv]; exact (orbitOf_eq_iff.mpr ⟨(n : ℤ), by simp⟩).symm
      exact (hσ_step _ hvn).trans (ih d hdv)
  rintro f₁ f₂ ⟨d₁, hv1, rfl⟩ ⟨d₂, hv2, rfl⟩
  have hsc : M.σ.SameCycle d₁ d₂ := orbitOf_eq_iff.mp (hv1.trans hv2.symm)
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp hsc
  rw [← hn]
  exact (hσ_pow n d₁ hv1).symm

lemma exists_faceIncident_of_vert (M : CombMap D) (v : M.Vertex) :
    ∃ f : M.Face, FaceIncident M v f := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
  exact ⟨M.faceOf d, d, rfl, rfl⟩

lemma mem_intVerts_iff_exists_face {M : CombMap D} {B : Finset M.Vertex} {U : Finset M.Face}
    (hU : IsCycleShore M B U) {v : M.Vertex} (hv : v ∉ B) :
    v ∈ intVerts M U B ↔ ∃ f : M.Face, FaceIncident M v f ∧ f ∈ U := by
  simp only [intVerts, Finset.mem_filter, Finset.mem_univ, true_and, hv, not_false_eq_true]
  constructor
  · intro hall
    obtain ⟨f, hf⟩ := exists_faceIncident_of_vert M v
    exact ⟨f, hf, hall f hf⟩
  · rintro ⟨f₀, hf₀, hf₀U⟩ f hf
    exact (face_mem_shore_const_at_nonboundary_vert hU hv f f₀ hf hf₀).mpr hf₀U

lemma intVerts_compl_iff {M : CombMap D} {B : Finset M.Vertex} {U : Finset M.Face}
    (hU : IsCycleShore M B U) {v : M.Vertex} (hv : v ∉ B) :
    v ∈ intVerts M Uᶜ B ↔ v ∉ intVerts M U B := by
  rw [mem_intVerts_iff_exists_face (isCycleShore_compl hU) hv,
    mem_intVerts_iff_exists_face hU hv]
  constructor
  · rintro ⟨f₁, hf₁, hf₁c⟩ ⟨f₂, hf₂, hf₂U⟩
    exact (Finset.mem_compl.mp hf₁c)
      ((face_mem_shore_const_at_nonboundary_vert hU hv f₁ f₂ hf₁ hf₂).mpr hf₂U)
  · intro hnot
    obtain ⟨f, hf⟩ := exists_faceIncident_of_vert M v
    exact ⟨f, hf, Finset.mem_compl.mpr fun hfU => hnot ⟨f, hf, hfU⟩⟩

/-- No separating cycle/shore supported on `≤ 4` vertices. -/
def NoSeparatingShortCycle (M : CombMap D) : Prop :=
  ∀ (B : Finset M.Vertex) (U : Finset M.Face),
    B.card ≤ 4 → IsCycleShore M B U → intVerts M U B = ∅ ∨ intVerts M Uᶜ B = ∅

/-- Every `5`-connected combinatorial map has no separating shore supported on `≤ 4` vertices! -/
theorem noSeparatingShortCycle_of_isFiveConnected (M : CombMap D) (h5 : IsFiveConnected M) :
    NoSeparatingShortCycle M := by
  intro B U hB4 hU
  by_contra hboth
  push Not at hboth
  obtain ⟨u₁, hu₁⟩ := hboth.1
  obtain ⟨u₂, hu₂⟩ := hboth.2
  have hu₁_notB : u₁ ∉ B := (Finset.mem_filter.mp hu₁).2.1
  have hu₂_notB : u₂ ∉ B := (Finset.mem_filter.mp hu₂).2.1
  obtain ⟨len, f, hf0, hflen, hfav, hfstep⟩ := h5.2 B (by omega) u₁ u₂ hu₁_notB hu₂_notB
  have hstep_stay : ∀ j ≤ len, f j ∈ intVerts M U B := by
    intro j
    induction j with
    | zero => intro _; rw [hf0]; exact hu₁
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      obtain ⟨d, hd1, hd2⟩ := hfstep j (by omega)
      have hdj_notB : f j ∉ B := hfav j (by omega)
      have hdj1_notB : f (j + 1) ∉ B := hfav (j + 1) hj
      have hf1U : M.faceOf d ∈ U := (Finset.mem_filter.mp hprev).2.2 _ ⟨d, hd1, rfl⟩
      have hf2U : M.faceOf (M.α d) ∈ U := by
        by_contra hnot
        have hcut : d ∈ undirCutDarts M U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1U, hnot⟩
        exact hdj_notB (hd1 ▸ (hU d hcut).1)
      exact (mem_intVerts_iff_exists_face hU hdj1_notB).mpr ⟨M.faceOf (M.α d), ⟨M.α d, hd2, rfl⟩, hf2U⟩
  have hu₂U : u₂ ∈ intVerts M U B := hflen ▸ hstep_stay len le_rfl
  exact ((intVerts_compl_iff hU hu₂_notB).mp hu₂) hu₂U

/-! ### Triangulation Faces, Cyclic Parity & Euler-Formula Donor Selection -/

/-- A combinatorial map is a triangulation iff every face has degree `3`. -/
def IsTriangulation (M : CombMap D) : Prop :=
  ∀ f : M.Face, M.faceDeg f = 3

/-- The finset of vertices incident to a face `f`. -/
noncomputable def faceVerts (M : CombMap D) (f : M.Face) : Finset M.Vertex :=
  Finset.univ.filter fun v => FaceIncident M v f

lemma vertOf_φ (M : CombMap D) (d : D) : M.vertOf (M.φ d) = M.vertOf (M.α d) := by
  rw [CombMap.φ_apply]
  have h := M.vertOf_σ (M.σ⁻¹ (M.α d))
  simpa using h.symm

/-- On a simple triangulation with min-degree `≥ 2`, every face `f = faceOf d` consists of the
exact 3 distinct darts `{d, φ d, φ (φ d)}` with `φ (φ (φ d)) = d`. -/
lemma triFace_darts_eq {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M) (d : D) :
    (Finset.univ.filter fun x : D => M.faceOf x = M.faceOf d) = {d, M.φ d, M.φ (M.φ d)} ∧
    d ≠ M.φ d ∧ d ≠ M.φ (M.φ d) ∧ M.φ d ≠ M.φ (M.φ d) ∧ M.φ (M.φ (M.φ d)) = d := by
  have hne1 : M.φ d ≠ d := by
    intro h
    have hα : M.α d = M.σ d := by have := congrArg M.σ h; simpa [CombMap.φ_apply] using this
    exact hS.1 d (by rw [hα, M.vertOf_σ])
  have hne2 : M.φ (M.φ d) ≠ d := by
    intro h
    let d' := M.φ d
    have htail : M.vertOf d' = M.vertOf (M.α d) := vertOf_φ M d
    have hhead : M.vertOf (M.α d') = M.vertOf d := by
      have hα' : M.α d' = M.σ d := by have := congrArg M.σ h; simpa [CombMap.φ_apply, d'] using this
      rw [hα', M.vertOf_σ]
    have heq : d' = M.α d := hS.2 d' (M.α d) htail (by simpa [M.α_invol] using hhead)
    have hfix : M.σ (M.α d) = M.α d := by
      have := congrArg M.σ heq
      have hφ' : M.σ d' = M.α d := by simp [d', CombMap.φ_apply]
      rw [hφ'] at this; exact this.symm
    have hset : (Finset.univ.filter fun x => orbitOf M.σ x = M.vertOf (M.α d)) = {M.α d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, CombMap.vertOf,
        orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨n, hn⟩
        have hpow : ∀ k : ℕ, (M.σ ^ k) (M.α d) = M.α d := fun k => by
          induction k with | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow M.σ (M.α d) x).mp
          ((sameCycle_iff_exists_nat_pow M.σ x (M.α d)).mpr ⟨n, hn⟩).symm
        exact hm.symm.trans (hpow m)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg (M.vertOf (M.α d)) = 1 := by
      unfold CombMap.vertexDeg orbitSize; rw [hset]; simp
    have := hmin (M.vertOf (M.α d)); omega
  have hne12 : d ≠ M.φ d := hne1.symm
  have hne13 : d ≠ M.φ (M.φ d) := hne2.symm
  have hne23 : M.φ d ≠ M.φ (M.φ d) := fun h => hne1 (M.φ.injective h).symm
  have hsub : ({d, M.φ d, M.φ (M.φ d)} : Finset D) ⊆
      Finset.univ.filter fun x => M.faceOf x = M.faceOf d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact M.faceOf_φ d
    · exact (M.faceOf_φ (M.φ d)).trans (M.faceOf_φ d)
  have hcard3 : ({d, M.φ d, M.φ (M.φ d)} : Finset D).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩),
      Finset.card_pair hne23]
  have hcardF : (Finset.univ.filter fun x => M.faceOf x = M.faceOf d).card = 3 := htri (M.faceOf d)
  have hset_eq : (Finset.univ.filter fun x => M.faceOf x = M.faceOf d) = {d, M.φ d, M.φ (M.φ d)} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hφ3_mem : M.φ (M.φ (M.φ d)) ∈ ({d, M.φ d, M.φ (M.φ d)} : Finset D) := by
    rw [← hset_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (M.faceOf_φ _).trans ((M.faceOf_φ _).trans (M.faceOf_φ d))
  have hφ3 : M.φ (M.φ (M.φ d)) = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hφ3_mem
    rcases hφ3_mem with h | h | h
    · exact h
    · exact (hne2 (M.φ.injective h)).elim
    · exact (hne1 (M.φ.injective (M.φ.injective h))).elim
  exact ⟨hset_eq, hne12, hne13, hne23, hφ3⟩

/-- On a simple triangulation with min-degree `≥ 2`, `faceVerts M (faceOf d)` consists of the
3 pairwise distinct vertices `{vertOf d, vertOf (φ d), vertOf (φ (φ d))}`. -/
lemma triFace_verts_eq {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M) (d : D) :
    faceVerts M (M.faceOf d) = {M.vertOf d, M.vertOf (M.φ d), M.vertOf (M.φ (M.φ d))} ∧
    M.vertOf d ≠ M.vertOf (M.φ d) ∧
    M.vertOf d ≠ M.vertOf (M.φ (M.φ d)) ∧
    M.vertOf (M.φ d) ≠ M.vertOf (M.φ (M.φ d)) ∧
    (faceVerts M (M.faceOf d)).card = 3 := by
  obtain ⟨hdarts, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d
  have hfv : faceVerts M (M.faceOf d) = {M.vertOf d, M.vertOf (M.φ d), M.vertOf (M.φ (M.φ d))} := by
    ext v
    rw [faceVerts, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, FaceIncident, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl, hx⟩
      have hxm : x ∈ ({d, M.φ d, M.φ (M.φ d)} : Finset D) := by
        rw [← hdarts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨d, rfl, rfl⟩
      · exact ⟨M.φ d, rfl, M.faceOf_φ d⟩
      · exact ⟨M.φ (M.φ d), rfl, (M.faceOf_φ (M.φ d)).trans (M.faceOf_φ d)⟩
  have hne1 : M.vertOf d ≠ M.vertOf (M.φ d) := by
    rw [vertOf_φ]; exact hS.1 d
  have hne2 : M.vertOf (M.φ d) ≠ M.vertOf (M.φ (M.φ d)) := by
    conv_rhs => rw [vertOf_φ]
    exact hS.1 (M.φ d)
  have hne3 : M.vertOf (M.φ (M.φ d)) ≠ M.vertOf d := by
    have h1 := hS.1 (M.φ (M.φ d))
    rw [← vertOf_φ, hφ3] at h1; exact h1
  have hcard : (faceVerts M (M.faceOf d)).card = 3 := by
    rw [hfv, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne1, hne3.symm⟩),
      Finset.card_pair hne2]
  exact ⟨hfv, hne1, hne3.symm, hne2, hcard⟩

/-- On any simple triangulation with min-degree `≥ 2`, the two faces across every edge are
distinct (`faceOf d ≠ faceOf (α d)`). -/
lemma faceOf_ne_faceOf_α_of_tri {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M) (d : D) :
    M.faceOf d ≠ M.faceOf (M.α d) := by
  intro heq
  obtain ⟨hdarts, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d
  obtain ⟨_, hne12, hne13, hne23, _⟩ := triFace_verts_eq hS hmin htri d
  have hmem : M.α d ∈ ({d, M.φ d, M.φ (M.φ d)} : Finset D) := by
    rw [← hdarts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact M.α_ne d h
  · have := congrArg (fun x => M.vertOf (M.α x)) h
    rw [M.α_invol, ← vertOf_φ] at this
    exact hne13 this
  · have := congrArg M.vertOf h
    rw [← vertOf_φ] at this
    exact hne23 this

lemma faceOf_surjective (M : CombMap D) : Function.Surjective M.faceOf := orbitOf_surjective M.φ

/-- In a connected simple triangulation with at least `4` vertices, distinct faces have distinct
3-vertex sets (`faceVerts M` is injective). -/
theorem triFace_verts_inj {M : CombMap D} (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M)
    (hV4 : 4 ≤ M.numVertices) {f₁ f₂ : M.Face} (heq : faceVerts M f₁ = faceVerts M f₂) :
    f₁ = f₂ := by
  by_contra hne
  obtain ⟨d₁, rfl⟩ := faceOf_surjective M f₁
  obtain ⟨d₂, rfl⟩ := faceOf_surjective M f₂
  obtain ⟨hdarts1, _, _, _, hφ3_1⟩ := triFace_darts_eq hS hmin htri d₁
  obtain ⟨hdarts2, _, _, _, hφ3_2⟩ := triFace_darts_eq hS hmin htri d₂
  obtain ⟨hfv1, h1_12, h1_13, h1_23, _⟩ := triFace_verts_eq hS hmin htri d₁
  obtain ⟨hfv2, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d₂
  -- Every dart of `f₁` has its opposite `M.α x` in `f₂` (and conversely), so `{f₁, f₂}` is closed
  -- across every edge of `M`!
  have hα_to_other : ∀ {a b : D}, M.faceOf a ≠ M.faceOf b →
      faceVerts M (M.faceOf a) = faceVerts M (M.faceOf b) →
      ∀ x : D, M.faceOf x = M.faceOf a → M.faceOf (M.α x) = M.faceOf b := by
    intro a b hab hfv_eq x hxa
    obtain ⟨_, _, _, _, hφ3x⟩ := triFace_darts_eq hS hmin htri x
    obtain ⟨hdartsb, _, _, _, hφ3b⟩ := triFace_darts_eq hS hmin htri b
    obtain ⟨hfvx, hx12, _, _, _⟩ := triFace_verts_eq hS hmin htri x
    obtain ⟨hfvb, _, _, _, _⟩ := triFace_verts_eq hS hmin htri b
    have hmem_pair : ∀ y : D, M.faceOf y = M.faceOf a →
        M.vertOf y ∈ faceVerts M (M.faceOf b) ∧ M.vertOf (M.α y) ∈ faceVerts M (M.faceOf b) := by
      intro y hy
      rw [← hfv_eq]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl, hy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ y, vertOf_φ M y, (M.faceOf_φ y).trans hy⟩⟩
    obtain ⟨hu, hv⟩ := hmem_pair x hxa
    rw [hfvb] at hu hv
    -- Look up the two distinct vertices `vertOf x, vertOf (α x)` in `{vertOf b, vertOf (φ b), vertOf (φ (φ b))}`:
    -- they are joined by one of the 3 darts `b, φ b, φ (φ b)` (or its α)!
    have hv_ne : M.vertOf x ≠ M.vertOf (M.α x) := hS.1 x
    have hfind : ∃ z : D, M.faceOf z = M.faceOf b ∧
        ((M.vertOf z = M.vertOf x ∧ M.vertOf (M.α z) = M.vertOf (M.α x)) ∨
         (M.vertOf z = M.vertOf (M.α x) ∧ M.vertOf (M.α z) = M.vertOf x)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hαb0 : M.vertOf (M.α b) = M.vertOf (M.φ b) := (vertOf_φ M b).symm
      have hαb1 : M.vertOf (M.α (M.φ b)) = M.vertOf (M.φ (M.φ b)) := (vertOf_φ M (M.φ b)).symm
      have hαb2 : M.vertOf (M.α (M.φ (M.φ b))) = M.vertOf b := by rw [← vertOf_φ, hφ3b]
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
      · exact (hv_ne (hu.trans hv.symm)).elim
      · exact ⟨b, rfl, Or.inl ⟨hu.symm, hαb0.trans hv.symm⟩⟩
      · exact ⟨M.φ (M.φ b), (M.faceOf_φ _).trans (M.faceOf_φ b), Or.inr ⟨hv.symm, hαb2.trans hu.symm⟩⟩
      · exact ⟨b, rfl, Or.inr ⟨hv.symm, hαb0.trans hu.symm⟩⟩
      · exact (hv_ne (hu.trans hv.symm)).elim
      · exact ⟨M.φ b, M.faceOf_φ b, Or.inl ⟨hu.symm, hαb1.trans hv.symm⟩⟩
      · exact ⟨M.φ (M.φ b), (M.faceOf_φ _).trans (M.faceOf_φ b), Or.inl ⟨hu.symm, hαb2.trans hv.symm⟩⟩
      · exact ⟨M.φ b, M.faceOf_φ b, Or.inr ⟨hv.symm, hαb1.trans hu.symm⟩⟩
      · exact (hv_ne (hu.trans hv.symm)).elim
    obtain ⟨z, hzb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hfind
    · have hzx : z = x := hS.2 z x h1 h2
      exact (hab (hxa.symm.trans (hzx ▸ hzb))).elim
    · have hzα : z = M.α x := hS.2 z (M.α x) h1 (by simpa [M.α_invol] using h2)
      exact hzα ▸ hzb
  -- Now prove every face of `M` lies in `{faceOf d₁, faceOf d₂}` via connectedness of `M.dualMap`!
  let U2 : Finset M.Face := {M.faceOf d₁, M.faceOf d₂}
  have hα_inv : ∀ d : D, (M.faceOf (M.α d) ∈ U2) = (M.faceOf d ∈ U2) := by
    intro d
    apply propext
    constructor <;> intro hmem
    · simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h
      · right; simpa [M.α_invol] using hα_to_other hne heq (M.α d) h
      · left; simpa [M.α_invol] using hα_to_other (Ne.symm hne) heq.symm (M.α d) h
    · simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h
      · right; exact hα_to_other hne heq d h
      · left; exact hα_to_other (Ne.symm hne) heq.symm d h
  have hφ_inv : ∀ d : D, (M.faceOf (M.φ d) ∈ U2) = (M.faceOf d ∈ U2) := fun d =>
    congrArg (· ∈ U2) (M.faceOf_φ d)
  have hall_U2 : ∀ f : M.Face, f ∈ U2 := by
    intro f
    obtain ⟨d, rfl⟩ := faceOf_surjective M f
    have hcomp : M.dualMap.compRel d d₁ := by
      rw [M.dualMap_compRel_iff]
      have hsub : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
      exact M.compOf_eq_iff.mp (hsub.elim _ _)
    have h := CombMap.compRel_map_eq (M := M.dualMap) (f := fun x => M.faceOf x ∈ U2)
      hφ_inv hα_inv hcomp
    rw [h]; exact Finset.mem_insert_self _ _
  have hall_V : (Finset.univ : Finset M.Vertex) ⊆ faceVerts M (M.faceOf d₁) := by
    intro v _
    obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
    have hm := hall_U2 (M.faceOf d)
    simp only [U2, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, h⟩
    · rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, h⟩
  have hle3 : M.numVertices ≤ 3 := by
    have h1 := Finset.card_le_card hall_V
    have h2 : (faceVerts M (M.faceOf d₁)).card = 3 := (triFace_verts_eq hS hmin htri d₁).2.2.2.2
    simpa [CombMap.numVertices, numOrbits] using h1.trans (le_of_eq h2)
  omega

/-- Exact dart-sum formula for `faceLoad M f` on ANY oriented combinatorial map! -/
lemma faceLoad_eq_sum_faceDarts (M : OrientedCombMap D) (f : M.Face) :
    faceLoad M f = ∑ d ∈ Finset.univ.filter (fun x : D => M.faceOf x = f),
      if M.dir d then 1 else 2 := by
  have h1 : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f).card =
      (Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = true).card := by
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun d hd => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨he, e.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact ⟨⟨d, hd.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1⟩, rfl⟩
  have h2 : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f).card =
      (Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = false).card := by
    refine Finset.card_bij (fun e _ => M.α e.1) (fun e he => ?_)
      (fun _ _ _ _ h => Subtype.ext (M.α.injective h)) (fun d hd => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he, by rw [M.dir_α, e.2]; rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hd.2]; rfl
      refine ⟨⟨M.α d, hαt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, M.α_invol d⟩
      simpa [M.α_invol] using hd.1
  let A := Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = true
  let B := Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.dir d = false
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    rw [h1.2] at h2; exact Bool.noConfusion h2.2
  have hun : A ∪ B = Finset.univ.filter (fun x : D => M.faceOf x = f) := by
    ext d; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M.dir d <;> simp
  unfold faceLoad
  rw [h1, h2, ← hun, Finset.sum_union hdisj]
  have hA : ∑ d ∈ A, (if M.dir d then 1 else 2) = A.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun d hd => by simp [(Finset.mem_filter.mp hd).2.2]]
    simp
  have hB : ∑ d ∈ B, (if M.dir d then 1 else 2) = 2 * B.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 2) fun d hd => by simp [(Finset.mem_filter.mp hd).2.2]]
    simp [mul_comm]
  rw [hA, hB]

/-- On a triangular face `f = faceOf d` of a simple triangulation with min-degree `≥ 2`,
`3 ∣ faceLoad M f` iff all three darts `d, φ d, φ (φ d)` have the exact same orientation `M.dir`! -/
lemma triFace_cyclic_iff_same_dir {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap) (d : D) :
    3 ∣ faceLoad M (M.faceOf d) ↔
      (M.dir d = M.dir (M.φ d) ∧ M.dir (M.φ d) = M.dir (M.φ (M.φ d))) := by
  obtain ⟨hdarts, hne12, hne13, hne23, _⟩ := triFace_darts_eq hS hmin htri d
  rw [faceLoad_eq_sum_faceDarts, hdarts,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩),
    Finset.sum_pair hne23]
  cases M.dir d <;> cases M.dir (M.φ d) <;> cases M.dir (M.φ (M.φ d)) <;> decide

/-- At a cyclic triangular face `faceOf d`, the next dart `M.σ d` around the vertex has the
OPPOSITE orientation `M.dir (M.σ d) = !(M.dir d)`. -/
lemma triFace_cyclic_dir_σ {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap)
    {d : D} (hcyc : 3 ∣ faceLoad M (M.faceOf d)) :
    M.dir (M.σ d) = !(M.dir d) := by
  obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d
  obtain ⟨h1, h2⟩ := (triFace_cyclic_iff_same_dir hS hmin htri d).mp hcyc
  have hφ2_eq : M.φ (M.φ d) = M.α (M.σ d) := by
    apply M.φ.injective
    rw [hφ3]
    simp only [CombMap.φ_apply, M.α_invol, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hdir_α : M.dir (M.α (M.σ d)) = M.dir d := by
    rw [← hφ2_eq, ← h2, ← h1]
  rw [M.dir_α] at hdir_α
  cases h : M.dir (M.σ d) <;> simp [h] at hdir_α ⊢ <;> exact hdir_α

/-- On a cyclic triangular face `f` with 3 vertices `a, b, c`, no vertex can have two incoming arcs
nor two outgoing arcs of `f`, and `a → b, b → c` forces `c → a`! -/
lemma triFace_cyclic_arc_rules {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap)
    {f : M.Face} (hcyc : 3 ∣ faceLoad M f)
    {a b c : M.Vertex} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfv : faceVerts M.toCombMap f = {a, b, c}) :
    (¬ (DirArc M a c ∧ DirArc M b c)) ∧
    (¬ (DirArc M c a ∧ DirArc M c b)) ∧
    (DirArc M a b → DirArc M b c → DirArc M c a) := by
  obtain ⟨d, rfl⟩ := faceOf_surjective M.toCombMap f
  obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d
  obtain ⟨hfvd, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d
  obtain ⟨hd1, hd2⟩ := (triFace_cyclic_iff_same_dir hS hmin htri d).mp hcyc
  -- The 3 darts `d, φ d, φ (φ d)` form a directed cycle `v₀ → v₁ → v₂ → v₀` (if `dir d = true`)
  -- or `v₀ ← v₁ ← v₂ ← v₀` (if `dir d = false`)!
  let v0 := M.vertOf d
  let v1 := M.vertOf (M.φ d)
  let v2 := M.vertOf (M.φ (M.φ d))
  have hα0 : M.vertOf (M.α d) = v1 := (vertOf_φ M.toCombMap d).symm
  have hα1 : M.vertOf (M.α (M.φ d)) = v2 := (vertOf_φ M.toCombMap (M.φ d)).symm
  have hα2 : M.vertOf (M.α (M.φ (M.φ d))) = v0 := by
    change M.vertOf (M.α (M.φ (M.φ d))) = M.vertOf d
    rw [← vertOf_φ, hφ3]
  have htri_dir :
      (DirArc M v0 v1 ∧ DirArc M v1 v2 ∧ DirArc M v2 v0) ∨
      (DirArc M v1 v0 ∧ DirArc M v2 v1 ∧ DirArc M v0 v2) := by
    cases hd0 : M.dir d
    · right
      have hd1' : M.dir (M.φ d) = false := hd1.symm.trans hd0
      have hd2' : M.dir (M.φ (M.φ d)) = false := hd2.symm.trans hd1'
      refine ⟨⟨⟨M.α d, by rw [M.dir_α, hd0]; rfl⟩, hα0, by simp [OrientedCombMap.tgt, M.α_invol, v0]⟩,
        ⟨⟨M.α (M.φ d), by rw [M.dir_α, hd1']; rfl⟩, hα1, by simp [OrientedCombMap.tgt, M.α_invol, v1]⟩,
        ⟨⟨M.α (M.φ (M.φ d)), by rw [M.dir_α, hd2']; rfl⟩, hα2, by simp [OrientedCombMap.tgt, M.α_invol, v2]⟩⟩
    · left
      have hd1' : M.dir (M.φ d) = true := hd1.symm.trans hd0
      have hd2' : M.dir (M.φ (M.φ d)) = true := hd2.symm.trans hd1'
      exact ⟨⟨⟨d, hd0⟩, rfl, hα0⟩, ⟨⟨M.φ d, hd1'⟩, rfl, hα1⟩, ⟨⟨M.φ (M.φ d), hd2'⟩, rfl, hα2⟩⟩
  have hset : ({v0, v1, v2} : Finset M.Vertex) = {a, b, c} := hfvd.symm.trans hfv
  have hmem_a : a ∈ ({v0, v1, v2} : Finset M.Vertex) := hset ▸ by simp
  have hmem_b : b ∈ ({v0, v1, v2} : Finset M.Vertex) := hset ▸ by simp
  have hmem_c : c ∈ ({v0, v1, v2} : Finset M.Vertex) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_b hmem_c
  -- Every permutation of `{a, b, c} = {v0, v1, v2}` gives a directed 3-cycle on `(a, b, c)`!
  have hcyc_abc : (DirArc M a b ∧ DirArc M b c ∧ DirArc M c a) ∨
      (DirArc M b a ∧ DirArc M c b ∧ DirArc M a c) := by
    rcases hmem_a with rfl | rfl | rfl <;>
    rcases hmem_b with h1 | h1 | h1 <;>
    rcases hmem_c with h2 | h2 | h2
    all_goals
      try (exact (hab h1.symm).elim)
      try (exact (hac h2.symm).elim)
      try (exact (hbc (h1.trans h2.symm)).elim)
      try (subst h1; subst h2; rcases htri_dir with ⟨p, q, r⟩ | ⟨p, q, r⟩
           · first | exact Or.inl ⟨p, q, r⟩ | exact Or.inl ⟨q, r, p⟩ | exact Or.inl ⟨r, p, q⟩
                   | exact Or.inr ⟨p, r, q⟩ | exact Or.inr ⟨q, p, r⟩ | exact Or.inr ⟨r, q, p⟩
           · first | exact Or.inl ⟨p, r, q⟩ | exact Or.inl ⟨q, p, r⟩ | exact Or.inl ⟨r, q, p⟩
                   | exact Or.inr ⟨p, q, r⟩ | exact Or.inr ⟨q, r, p⟩ | exact Or.inr ⟨r, p, q⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hac', hbc'⟩
    rcases hcyc_abc with ⟨_, _, hca⟩ | ⟨_, hcb, _⟩
    · exact dirArc_asym_of_simple hS hac' hca
    · exact dirArc_asym_of_simple hS hbc' hcb
  · rintro ⟨hca', hcb'⟩
    rcases hcyc_abc with ⟨_, hbc', _⟩ | ⟨_, _, hac'⟩
    · exact dirArc_asym_of_simple hS hcb' hbc'
    · exact dirArc_asym_of_simple hS hca' hac'
  · intro hab' hbc'
    rcases hcyc_abc with ⟨_, _, hca⟩ | ⟨hba, _, _⟩
    · exact hca
    · exact (dirArc_asym_of_simple hS hab' hba).elim

/-- On a triangular face `f` with vertices `{a, b, c}`:
- if `c → a` and `c → b` (or `a → c` and `b → c`), then `¬ (3 ∣ faceLoad M f)` (transitive);
- if `a → b → c → a`, then `3 ∣ faceLoad M f` (cyclic)! -/
lemma triFace_defective_of_two_out_or_in {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap)
    {f : M.Face} {a b c : M.Vertex} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfv : faceVerts M.toCombMap f = {a, b, c})
    (h2 : (DirArc M a c ∧ DirArc M b c) ∨ (DirArc M c a ∧ DirArc M c b)) :
    ¬ (3 ∣ faceLoad M f) := by
  intro hcyc
  obtain ⟨hn1, hn2, _⟩ := triFace_cyclic_arc_rules hS hmin htri hcyc hab hac hbc hfv
  exact h2.elim hn1 hn2

lemma triFace_cyclic_of_dicycle {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap)
    {f : M.Face} {a b c : M.Vertex} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (hfv : faceVerts M.toCombMap f = {a, b, c})
    (h1 : DirArc M a b) (h2 : DirArc M b c) (h3 : DirArc M c a) :
    3 ∣ faceLoad M f := by
  obtain ⟨d, rfl⟩ := faceOf_surjective M.toCombMap f
  obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d
  obtain ⟨hfvd, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d
  rw [triFace_cyclic_iff_same_dir hS hmin htri d]
  -- Helper: if `DirArc M (vertOf x) (vertOf (φ x))` then `dir x = true`, else if reversed then `dir x = false`.
  have hdir_of_arc : ∀ x : D,
      (DirArc M (M.vertOf x) (M.vertOf (M.φ x)) → M.dir x = true) ∧
      (DirArc M (M.vertOf (M.φ x)) (M.vertOf x) → M.dir x = false) := by
    intro x
    constructor
    · intro harc
      cases hx : M.dir x
      · exfalso
        have hαt : M.dir (M.α x) = true := by rw [M.dir_α, hx]; rfl
        have hrev : DirArc M (M.vertOf (M.φ x)) (M.vertOf x) :=
          ⟨⟨M.α x, hαt⟩, (vertOf_φ M.toCombMap x).symm, by simp [OrientedCombMap.tgt, M.α_invol]⟩
        exact dirArc_asym_of_simple hS harc hrev
      · rfl
    · intro harc
      cases hx : M.dir x
      · rfl
      · exfalso
        have hfwd : DirArc M (M.vertOf x) (M.vertOf (M.φ x)) :=
          ⟨⟨x, hx⟩, rfl, (vertOf_φ M.toCombMap x).symm⟩
        exact dirArc_asym_of_simple hS hfwd harc
  have hset : ({M.vertOf d, M.vertOf (M.φ d), M.vertOf (M.φ (M.φ d))} : Finset M.Vertex) = {a, b, c} :=
    hfvd.symm.trans hfv
  have hm0 : M.vertOf d ∈ ({a, b, c} : Finset M.Vertex) := hset ▸ by simp
  have hm1 : M.vertOf (M.φ d) ∈ ({a, b, c} : Finset M.Vertex) := hset ▸ by simp
  have hm2 : M.vertOf (M.φ (M.φ d)) ∈ ({a, b, c} : Finset M.Vertex) := hset ▸ by simp
  have hne01 : M.vertOf d ≠ M.vertOf (M.φ d) := (triFace_verts_eq hS hmin htri d).2.1
  have hne02 : M.vertOf d ≠ M.vertOf (M.φ (M.φ d)) := (triFace_verts_eq hS hmin htri d).2.2.1
  have hne12 : M.vertOf (M.φ d) ≠ M.vertOf (M.φ (M.φ d)) := (triFace_verts_eq hS hmin htri d).2.2.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have h0_t := (hdir_of_arc d).1; have h0_f := (hdir_of_arc d).2
  have h1_t := (hdir_of_arc (M.φ d)).1; have h1_f := (hdir_of_arc (M.φ d)).2
  have h2_t := (hdir_of_arc (M.φ (M.φ d))).1; have h2_f := (hdir_of_arc (M.φ (M.φ d))).2
  rw [hφ3] at h2_t h2_f
  rcases hm0 with e0 | e0 | e0 <;> rcases hm1 with e1 | e1 | e1 <;> rcases hm2 with e2 | e2 | e2
  all_goals
    try (exact (hne01 (e0.trans e1.symm)).elim)
    try (exact (hne02 (e0.trans e2.symm)).elim)
    try (exact (hne12 (e1.trans e2.symm)).elim)
    try (rw [e0, e1] at h0_t h0_f; rw [e1, e2] at h1_t h1_f; rw [e2, e0] at h2_t h2_f;
         first | exact ⟨(h0_t h1).trans (h1_t h2).symm, (h1_t h2).trans (h2_t h3).symm⟩
               | exact ⟨(h0_t h2).trans (h1_t h3).symm, (h1_t h3).trans (h2_t h1).symm⟩
               | exact ⟨(h0_t h3).trans (h1_t h1).symm, (h1_t h1).trans (h2_t h2).symm⟩
               | exact ⟨(h0_f h3).trans (h1_f h2).symm, (h1_f h2).trans (h2_f h1).symm⟩
               | exact ⟨(h0_f h1).trans (h1_f h3).symm, (h1_f h3).trans (h2_f h2).symm⟩
               | exact ⟨(h0_f h2).trans (h1_f h1).symm, (h1_f h1).trans (h2_f h3).symm⟩)

/-- Every vertex in a simple triangulation whose incident faces are ALL cyclic has EVEN degree!
(Bijection via `M.σ` between outgoing and incoming darts at `v`.) -/
theorem even_vertexDeg_of_all_incident_cyclic {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M.toCombMap)
    {v : M.Vertex} (hall : ∀ f : M.Face, FaceIncident M.toCombMap v f → 3 ∣ faceLoad M f) :
    Even (M.vertexDeg v) := by
  let OutV := Finset.univ.filter fun d : D => M.vertOf d = v ∧ M.dir d = true
  let InV := Finset.univ.filter fun d : D => M.vertOf d = v ∧ M.dir d = false
  have hbij : OutV.card = InV.card := by
    refine Finset.card_bij (fun d _ => M.σ d) (fun d hd => ?_)
      (fun _ _ _ _ h => M.σ.injective h) (fun d hd => ?_)
    · rcases (Finset.mem_filter.mp hd).2 with ⟨hv, hdt⟩
      have hcyc := hall (M.faceOf d) ⟨d, hv, rfl⟩
      have hσd := triFace_cyclic_dir_σ hS hmin htri hcyc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.vertOf_σ d).trans hv, by rw [hσd, hdt]; rfl⟩
    · rcases (Finset.mem_filter.mp hd).2 with ⟨hv, hdf⟩
      have hv' : M.vertOf (M.σ⁻¹ d) = v := by
        have := M.vertOf_σ (M.σ⁻¹ d)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        exact this.symm.trans hv
      have hcyc := hall (M.faceOf (M.σ⁻¹ d)) ⟨M.σ⁻¹ d, hv', rfl⟩
      have hσd := triFace_cyclic_dir_σ hS hmin htri hcyc
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hdf] at hσd
      have hdt : M.dir (M.σ⁻¹ d) = true := by
        rw [Equiv.Perm.inv_def]
        cases h : M.dir (M.σ.symm d)
        · simp [h] at hσd
        · rfl
      exact ⟨M.σ⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv', hdt⟩, by simp⟩
  have hdisj : Disjoint OutV InV := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    rw [h1.2] at h2; exact Bool.noConfusion h2.2
  have hun : OutV ∪ InV = Finset.univ.filter fun d : D => M.vertOf d = v := by
    ext d; simp only [OutV, InV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M.dir d <;> simp
  have hdeg : M.vertexDeg v = OutV.card + InV.card := by
    unfold CombMap.vertexDeg orbitSize
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    rfl
  exact ⟨OutV.card, by omega⟩

/-- **Euler-Formula Donor Selection Lemma (`exists_mark_with_two_defective_faces`):**
In any connected simple planar triangulation with minimum vertex degree `≥ 5`, if a mark set `S`
of size `≤ 3` covers every defective (transitive) face, then at least one mark `m ∈ S` is incident
to **at least `2`** defective faces!
(Follows from `CombMap.euler_discharging_six` `∑_v (6 - deg v) = 12`, since every vertex seeing
no defective face has even degree `≥ 6`.) -/
theorem exists_mark_with_two_defective_faces (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f) :
    ∃ m ∈ S, 2 ≤ (Finset.univ.filter fun f : M.Face =>
      ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap m f).card := by
  by_contra hnone
  push Not at hnone
  have hmin2 : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := fun v => by have := hmin5 v; omega
  let Def : Finset M.Face := Finset.univ.filter fun f => ¬ (3 ∣ faceLoad M f)
  have hDef_sub : Def ⊆ S.biUnion fun m =>
      Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap m f := by
    intro f hf
    have hnd : ¬ (3 ∣ faceLoad M f) := (Finset.mem_filter.mp hf).2
    obtain ⟨m, hmS, hinc⟩ := hcov f hnd
    exact Finset.mem_biUnion.mpr ⟨m, hmS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd, hinc⟩⟩
  have hDef_le : Def.card ≤ 3 := by
    calc Def.card ≤ (S.biUnion fun m => Finset.univ.filter fun f : M.Face =>
            ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap m f).card := Finset.card_le_card hDef_sub
      _ ≤ ∑ m ∈ S, (Finset.univ.filter fun f : M.Face =>
            ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap m f).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ S, 1 := Finset.sum_le_sum fun m hm => Nat.le_of_lt_succ (hnone m hm)
      _ = S.card := by simp
      _ ≤ 3 := hScard
  let Touch : Finset M.Vertex := Def.biUnion (faceVerts M.toCombMap)
  have hTouch_le : Touch.card ≤ 9 := by
    calc Touch.card ≤ ∑ f ∈ Def, (faceVerts M.toCombMap f).card := Finset.card_biUnion_le
      _ = ∑ _f ∈ Def, 3 := Finset.sum_congr rfl fun f _ => by
            obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
            exact (triFace_verts_eq hS hmin2 htri d).2.2.2.2
      _ = 3 * Def.card := by simp [mul_comm]
      _ ≤ 9 := by omega
  have heul := M.toCombMap.euler_discharging_six hconn hP
  have hF0 : ∑ f : M.Face, (6 - 2 * (M.faceDeg f : ℤ)) = 0 :=
    Finset.sum_eq_zero fun f _ => by rw [htri f]; norm_num
  rw [hF0, add_zero] at heul
  have hsum_le : ∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ)) ≤ (Touch.card : ℤ) := by
    have hpt : ∀ v : M.Vertex,
        (6 - (M.vertexDeg v : ℤ)) ≤ if v ∈ Touch then 1 else 0 := by
      intro v
      by_cases hv : v ∈ Touch
      · simp only [hv, ↓reduceIte]; have := hmin5 v; omega
      · simp only [hv, ↓reduceIte]
        have hall_cyc : ∀ f : M.Face, FaceIncident M.toCombMap v f → 3 ∣ faceLoad M f := by
          intro f hinc
          by_contra hnd
          apply hv
          exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
        obtain ⟨k, hk⟩ := even_vertexDeg_of_all_incident_cyclic hS hmin2 htri hall_cyc
        have h5 := hmin5 v
        omega
    calc ∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ))
        ≤ ∑ v : M.Vertex, (if v ∈ Touch then (1 : ℤ) else 0) := Finset.sum_le_sum fun v _ => hpt v
      _ = (Touch.card : ℤ) := by simp
  omega

/-! ### Nonplanarity of `K_5`, Empty-Side Polygons (`k = 3, 4, 5`) & Chord Shore-Splitting -/

/-- **Nonplanarity of `K_5` (`planar_k5_free`):**
No simple planar combinatorial map contains a 5-vertex clique! -/
theorem planar_k5_free :
    ∀ {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      ∀ K : Finset M.Vertex, K.card = 5 →
        ¬ (∀ u ∈ K, ∀ v ∈ K, u ≠ v → UndirAdj M u v) := by
  suffices h : ∀ (n : ℕ) {D : Type _} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap →
      ∀ K : Finset M.Vertex, K.card = 5 →
        ¬ (∀ u ∈ K, ∀ v ∈ K, u ≠ v → UndirAdj M u v) from
    fun {D} _ _ M hP hS K hK => h (Fintype.card D) M rfl hP hS K hK
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS K hK hclq
    by_cases hex : ∃ d₀ : D, ¬ (M.vertOf d₀ ∈ K ∧ M.vertOf (M.α d₀) ∈ K)
    · obtain ⟨d₀, hd₀⟩ := hex
      let M' := M.deleteEdge d₀
      have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
        have := M.deleteEdge_card d₀; omega
      have hP' : M'.IsPlanarMap := M.isPlanarMap_deleteEdge hP d₀
      have hS' : M'.IsSimpleMap := M.isSimpleMap_deleteEdge hS d₀
      have hsurv : ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
          ∃ d : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.vertOf d.1 = u ∧ M.vertOf (M.α d.1) = v := by
        intro u hu v hv huv
        obtain ⟨d, h1, h2⟩ := hclq u hu v hv huv
        have hne0 : d ≠ d₀ := fun h => hd₀ (h ▸ ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩)
        have hne1 : d ≠ M.α d₀ := fun h => hd₀ (by
          have h' : d₀ = M.α d := by simpa [M.α_invol] using congrArg M.α h.symm
          rw [h', M.α_invol]; exact ⟨h2.symm ▸ hv, h1.symm ▸ hu⟩)
        exact ⟨⟨d, hne0, hne1⟩, h1, h2⟩
      -- Map each `u ∈ K` to its unique surviving vertex in `M'`.
      have hex_rep : ∀ u : {x : M.Vertex // x ∈ K},
          ∃ d : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.vertOf d.1 = u.1 := by
        intro ⟨u, hu⟩
        have h2 : 1 < K.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        by_cases hua : u = a
        · obtain ⟨d, h1, _⟩ := hsurv u hu b hb (hua.symm ▸ hab); exact ⟨d, h1⟩
        · obtain ⟨d, h1, _⟩ := hsurv u hu a ha hua; exact ⟨d, h1⟩
      let repD : {x : M.Vertex // x ∈ K} → {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} :=
        fun u => (hex_rep u).choose
      have hrepD : ∀ u : {x : M.Vertex // x ∈ K}, M.vertOf (repD u).1 = u.1 :=
        fun u => (hex_rep u).choose_spec
      let fK : {x : M.Vertex // x ∈ K} → M'.Vertex := fun u => M'.vertOf (repD u)
      have hfK_inj : Function.Injective fK := by
        intro u v h
        have h1 := (M.deleteEdge_vertOf_eq_iff d₀ (repD u) (repD v)).mp h
        exact Subtype.ext ((hrepD u).symm.trans (h1.trans (hrepD v)))
      let K' : Finset M'.Vertex := Finset.univ.image fK
      have hK'_card : K'.card = 5 := by
        rw [Finset.card_image_of_injective _ hfK_inj, Finset.card_univ, Fintype.card_coe, hK]
      refine ih _ hlt M' rfl hP' hS' K' hK'_card ?_
      intro x hx y hy hxy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      have huv : u.1 ≠ v.1 := fun h => hxy (congrArg fK (Subtype.ext h))
      obtain ⟨d, h1, h2⟩ := hsurv u.1 u.2 v.1 v.2 huv
      refine ⟨d, ?_, ?_⟩
      · exact (M.deleteEdge_vertOf_eq_iff d₀ d (repD u)).mpr (h1.trans (hrepD u).symm)
      · exact (M.deleteEdge_vertOf_eq_iff d₀ (M'.α d) (repD v)).mpr (h2.trans (hrepD v).symm)
    · push Not at hex
      -- Every dart of `M` has both endpoints in `K`, so `|V| ≤ 5`, `|E| ≥ 10`, and `∀ v, 2 ≤ deg v`!
      have hV_sub : (Finset.univ : Finset M.Vertex) ⊆ K := by
        intro v _
        obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
        exact (hex d).1
      have hV_le : M.numVertices ≤ 5 := by
        have := Finset.card_le_card hV_sub
        simpa [CombMap.numVertices, numOrbits, hK] using this
      -- Count ordered distinct pairs in `K`: `5 * 4 = 20 ≤ |D| = 2 * |E|`, so `10 ≤ |E|`!
      let Pairs : Finset (M.Vertex × M.Vertex) := (K ×ˢ K).filter fun p => p.1 ≠ p.2
      have hPairs_card : Pairs.card = 20 := by
        have hdiag : (K ×ˢ K).filter (fun p => p.1 = p.2) = K.image (fun v => (v, v)) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨c, hc, h⟩; cases Prod.mk.inj h with | intro h1 h2 => subst h1; subst h2; exact ⟨⟨hc, hc⟩, rfl⟩
        have hd_card : ((K ×ˢ K).filter (fun p => p.1 = p.2)).card = 5 := by
          rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hK]
        have hdisj : Disjoint Pairs ((K ×ˢ K).filter fun p => p.1 = p.2) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
        have hun : Pairs ∪ ((K ×ˢ K).filter fun p => p.1 = p.2) = K ×ˢ K := by
          ext p; simp only [Pairs, Finset.mem_union, Finset.mem_filter]; tauto
        have htot : (K ×ˢ K).card = 25 := by rw [Finset.card_product, hK]
        have := Finset.card_union_of_disjoint hdisj
        rw [hun, htot, hd_card] at this
        omega
      have hD_ge20 : 20 ≤ Fintype.card D := by
        have hsub : Pairs ⊆ Finset.univ.image (fun d : D => (M.vertOf d, M.vertOf (M.α d))) := by
          intro ⟨u, v⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
          rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
          obtain ⟨d, h1, h2⟩ := hclq u hu v hv hne
          exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, Prod.ext h1 h2⟩
        calc 20 = Pairs.card := hPairs_card.symm
          _ ≤ (Finset.univ.image (fun d : D => (M.vertOf d, M.vertOf (M.α d)))).card := Finset.card_le_card hsub
          _ ≤ Fintype.card D := Finset.card_image_le
      have hE_ge10 : 10 ≤ M.numEdges := by
        have := M.two_mul_numEdges_eq_card; omega
      have hmin2 : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := by
        intro v
        have hvK : v ∈ K := hV_sub (Finset.mem_univ v)
        have hsub_deg : (K.erase v) ⊆ (Finset.univ.filter fun d : D => M.vertOf d = v).image
            (fun d => M.vertOf (M.α d)) := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwne, hwK⟩
          obtain ⟨d, h1, h2⟩ := hclq v hvK w hwK hwne.symm
          exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
        have hc4 : (K.erase v).card = 4 := by rw [Finset.card_erase_of_mem hvK, hK]
        have hle := (Finset.card_le_card hsub_deg).trans Finset.card_image_le
        change 2 ≤ (Finset.univ.filter fun d : D => M.vertOf d = v).card
        omega
      have hface3 : ∀ f : M.Face, 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin2
      have hC_pos : 1 ≤ M.numComps := by
        have hne : Nonempty D := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨d₀⟩ := hne
        exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
      have hbd := M.planar_edge_bound_of_face_deg_ge_general hP hface3
      omega

/-- **Empty-Side Triangulation Dart Count Identity (`empty_side_tri_count`):**
If `U` is a face shore supported on `B` (`IsCycleShore M B U`) with NO interior vertices
(`intVerts M U B = ∅`) in a triangulation `M`, then:
1. every face `f ∈ U` has `faceVerts M f ⊆ B`;
2. every dart `d` with `M.faceOf d ∈ U` has both endpoints `M.vertOf d ∈ B` and `M.vertOf (M.α d) ∈ B`;
3. `3 * U.card = (undirCutDarts M U).card + (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U).card`! -/
lemma empty_side_tri_count {M : CombMap D} (htri : IsTriangulation M)
    {B : Finset M.Vertex} {U : Finset M.Face}
    (hU : IsCycleShore M B U) (hemp : intVerts M U B = ∅) :
    (∀ f ∈ U, faceVerts M f ⊆ B) ∧
    (∀ d : D, M.faceOf d ∈ U → M.vertOf d ∈ B ∧ M.vertOf (M.α d) ∈ B) ∧
    3 * U.card = (undirCutDarts M U).card +
      (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U).card := by
  have hv_mem : ∀ v : M.Vertex, (∃ f ∈ U, FaceIncident M v f) → v ∈ B := by
    rintro v ⟨f, hfU, hinc⟩
    by_contra hv
    have hv_int : v ∈ intVerts M U B := (mem_intVerts_iff_exists_face hU hv).mpr ⟨f, hinc, hfU⟩
    rw [hemp] at hv_int
    exact Finset.notMem_empty _ hv_int
  refine ⟨fun f hf v hv => hv_mem v ⟨f, hf, (Finset.mem_filter.mp hv).2⟩, fun d hd => ?_, ?_⟩
  · exact ⟨hv_mem _ ⟨M.faceOf d, hd, d, rfl, rfl⟩,
      hv_mem _ ⟨M.faceOf d, hd, M.φ d, vertOf_φ M d, M.faceOf_φ d⟩⟩
  · have htot : (Finset.univ.filter fun d : D => M.faceOf d ∈ U).card = 3 * U.card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun d : D => M.faceOf d ∈ U)
        (f := M.faceOf) (t := U) (fun d hd => (Finset.mem_filter.mp hd).2)]
      have hcongr : ∑ f ∈ U, ((Finset.univ.filter fun d : D => M.faceOf d ∈ U).filter fun d => M.faceOf d = f).card =
          ∑ _f ∈ U, 3 := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hflt : (Finset.univ.filter fun d : D => M.faceOf d ∈ U).filter (fun d => M.faceOf d = f) =
            Finset.univ.filter (fun d : D => M.faceOf d = f) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hf, h⟩⟩
        rw [hflt]; exact htri f
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdisj : Disjoint (undirCutDarts M U)
        (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
    have hun : undirCutDarts M U ∪
        (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U) =
        Finset.univ.filter fun d : D => M.faceOf d ∈ U := by
      ext d; simp only [undirCutDarts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← htot, ← hun, Finset.card_union_of_disjoint hdisj]

/-- Cleaner cyclic index helper `finSuccMod` for `k ≥ 3`. -/
def finSuccMod {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic boundary predicate on `v : Fin k → M.Vertex`: `v` is injective, every edge of the
`k`-gon is in `undirCutDarts M U`, and `undirCutDarts M U` has cardinality `k` (consisting solely
of boundary darts of the `k`-gon). -/
def IsCyclicPolygonShore (M : CombMap D) {k : ℕ} (hk : 0 < k)
    (v : Fin k → M.Vertex) (U : Finset M.Face) : Prop :=
  Function.Injective v ∧
  (undirCutDarts M U).card = k ∧
  (∀ d ∈ undirCutDarts M U, ∃ i : Fin k,
    (M.vertOf d = v i ∧ M.vertOf (M.α d) = v (finSuccMod hk i)) ∨
    (M.vertOf d = v (finSuccMod hk i) ∧ M.vertOf (M.α d) = v i)) ∧
  (∀ i : Fin k, ∃ d ∈ undirCutDarts M U,
    (M.vertOf d = v i ∧ M.vertOf (M.α d) = v (finSuccMod hk i)) ∨
    (M.vertOf d = v (finSuccMod hk i) ∧ M.vertOf (M.α d) = v i))

lemma isCycleShore_of_isCyclicPolygonShore {M : CombMap D} {k : ℕ} {hk : 0 < k}
    {v : Fin k → M.Vertex} {U : Finset M.Face} (hP : IsCyclicPolygonShore M hk v U) :
    IsCycleShore M (Finset.univ.image v) U := by
  intro d hd
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hP.2.2.1 d hd
  · exact ⟨h1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _),
      h2 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
  · exact ⟨h1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _),
      h2 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)⟩

/-- Every internal dart of an empty-side `k`-polygon shore (`faceOf d ∈ U ∧ faceOf (α d) ∈ U`)
joins two NON-CONSECUTIVE distinct vertices of `v`! -/
lemma empty_side_internal_is_chord {M : CombMap D} (hS : M.IsSimpleMap)
    (htri : IsTriangulation M) {k : ℕ} {hk : 0 < k} {v : Fin k → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M hk v U)
    (hemp : intVerts M U (Finset.univ.image v) = ∅)
    {d : D} (hd1 : M.faceOf d ∈ U) (hd2 : M.faceOf (M.α d) ∈ U) :
    ∃ i j : Fin k, M.vertOf d = v i ∧ M.vertOf (M.α d) = v j ∧
      i ≠ j ∧ finSuccMod hk i ≠ j ∧ finSuccMod hk j ≠ i := by
  have hCS := isCycleShore_of_isCyclicPolygonShore hPoly
  have ⟨hu, hv⟩ := (empty_side_tri_count htri hCS hemp).2.1 d hd1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
  have hij : i ≠ j := fun h => hS.1 d (hi.symm.trans ((congrArg v h).trans hj))
  have hnot_consec : ∀ (x : D), M.faceOf x ∈ U → M.faceOf (M.α x) ∈ U →
      ∀ a b : Fin k, M.vertOf x = v a → M.vertOf (M.α x) = v b →
      finSuccMod hk a ≠ b := by
    intro x hx1 hx2 a b ha hb hcon
    obtain ⟨d', hd'cut, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 a
    · have hdeq : x = d' := hS.2 x d' (ha.trans h1.symm) (hb.trans ((congrArg v hcon.symm).trans h2.symm))
      exact (Finset.mem_filter.mp hd'cut).2.2 (hdeq ▸ hx2)
    · have hdeq : M.α x = d' := hS.2 (M.α x) d' (hb.trans ((congrArg v hcon.symm).trans h1.symm))
        (by simpa [M.α_invol] using ha.trans h2.symm)
      exact (Finset.mem_filter.mp hd'cut).2.2 (hdeq ▸ (by simpa [M.α_invol] using hx1))
  refine ⟨i, j, hi.symm, hj.symm, hij, hnot_consec d hd1 hd2 i j hi.symm hj.symm, ?_⟩
  exact hnot_consec (M.α d) hd2 (by simpa [M.α_invol] using hd1) j i hj.symm (by simpa [M.α_invol] using hi.symm)

/-- Cardinality upper bound on internal darts of an empty-side `k`-gon:
each internal dart `(d, α d)` determines an ordered non-consecutive pair `(i, j) : Fin k × Fin k`
injectively (by `M.IsSimpleMap`), so `|IntDarts U| ≤ |ChordPairs k|`! -/
lemma empty_side_internal_darts_le_chords {M : CombMap D} (hS : M.IsSimpleMap)
    (htri : IsTriangulation M) {k : ℕ} {hk : 0 < k} {v : Fin k → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M hk v U)
    (hemp : intVerts M U (Finset.univ.image v) = ∅) :
    (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U).card ≤
      (Finset.univ.filter fun p : Fin k × Fin k =>
        p.1 ≠ p.2 ∧ finSuccMod hk p.1 ≠ p.2 ∧ finSuccMod hk p.2 ≠ p.1).card := by
  let IntD := Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U
  let ChP := Finset.univ.filter fun p : Fin k × Fin k =>
    p.1 ≠ p.2 ∧ finSuccMod hk p.1 ≠ p.2 ∧ finSuccMod hk p.2 ≠ p.1
  have hmap_ex : ∀ d ∈ IntD, ∃ p ∈ ChP, M.vertOf d = v p.1 ∧ M.vertOf (M.α d) = v p.2 := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    obtain ⟨i, j, hi, hj, hne, hc1, hc2⟩ := empty_side_internal_is_chord hS htri hPoly hemp h1 h2
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hc1, hc2⟩, hi, hj⟩
  refine Finset.card_le_card_of_injOn
    (fun d => if h : d ∈ IntD then (hmap_ex d h).choose else (⟨0, hk⟩, ⟨0, hk⟩))
    (fun d hd => by
      have hd' : d ∈ IntD := Finset.mem_coe.mp hd
      simp only [hd', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hmap_ex d hd').choose_spec.1)
    (fun d₁ h1 d₂ h2 heq => by
      have h1' : d₁ ∈ IntD := Finset.mem_coe.mp h1
      have h2' : d₂ ∈ IntD := Finset.mem_coe.mp h2
      simp only [h1', h2', ↓reduceDIte] at heq
      have hs1 := (hmap_ex d₁ h1').choose_spec.2
      have hs2 := (hmap_ex d₂ h2').choose_spec.2
      rw [heq] at hs1
      exact hS.2 d₁ d₂ (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm))

/-- Every face `f ∈ U` of an empty-side `k`-polygon shore has its 3 edges either on the polygon
boundary OR among internal darts of `U`! -/
lemma empty_side_face_edges_in_boundary_or_int {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M)
    {k : ℕ} {hk : 0 < k} {v : Fin k → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M hk v U)
    (_hemp : intVerts M U (Finset.univ.image v) = ∅)
    {f : M.Face} (hfU : f ∈ U) {i j : Fin k} (hij : i ≠ j)
    (hi : v i ∈ faceVerts M f) (hj : v j ∈ faceVerts M f) :
    finSuccMod hk i = j ∨ finSuccMod hk j = i ∨
    ∃ d : D, M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U ∧ M.vertOf d = v i ∧ M.vertOf (M.α d) = v j := by
  by_cases hc1 : finSuccMod hk i = j
  · exact Or.inl hc1
  · by_cases hc2 : finSuccMod hk j = i
    · exact Or.inr (Or.inl hc2)
    · right; right
      obtain ⟨d₀, rfl⟩ := faceOf_surjective M f
      obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d₀
      obtain ⟨hfv, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d₀
      rw [hfv] at hi hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M d₀).symm
      have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M (M.φ d₀)).symm
      have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
      have hvi_ne : v i ≠ v j := fun h => hij (hPoly.1 h)
      have hfind : ∃ x : D, M.faceOf x = M.faceOf d₀ ∧
          ((M.vertOf x = v i ∧ M.vertOf (M.α x) = v j) ∨
           (M.vertOf x = v j ∧ M.vertOf (M.α x) = v i)) := by
        rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
        · exact (hvi_ne (hi.trans hj.symm)).elim
        · exact ⟨d₀, rfl, Or.inl ⟨hi.symm, hα0.trans hj.symm⟩⟩
        · exact ⟨M.φ (M.φ d₀), (M.faceOf_φ _).trans (M.faceOf_φ d₀), Or.inr ⟨hj.symm, hα2.trans hi.symm⟩⟩
        · exact ⟨d₀, rfl, Or.inr ⟨hj.symm, hα0.trans hi.symm⟩⟩
        · exact (hvi_ne (hi.trans hj.symm)).elim
        · exact ⟨M.φ d₀, M.faceOf_φ d₀, Or.inl ⟨hi.symm, hα1.trans hj.symm⟩⟩
        · exact ⟨M.φ (M.φ d₀), (M.faceOf_φ _).trans (M.faceOf_φ d₀), Or.inl ⟨hi.symm, hα2.trans hj.symm⟩⟩
        · exact ⟨M.φ d₀, M.faceOf_φ d₀, Or.inr ⟨hj.symm, hα1.trans hi.symm⟩⟩
        · exact (hvi_ne (hi.trans hj.symm)).elim
      obtain ⟨x, hxf, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ := hfind
      · have hαU : M.faceOf (M.α x) ∈ U := by
          by_contra hnot
          have hcut : x ∈ undirCutDarts M U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf ▸ hfU, hnot⟩
          obtain ⟨r, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩ := hPoly.2.2.1 x hcut
          · have hri : i = r := hPoly.1 (hx1.symm.trans hr1)
            have hrj : j = finSuccMod hk r := hPoly.1 (hx2.symm.trans hr2)
            exact hc1 (by rw [hri, hrj])
          · have hri : i = finSuccMod hk r := hPoly.1 (hx1.symm.trans hr1)
            have hrj : j = r := hPoly.1 (hx2.symm.trans hr2)
            exact hc2 (by rw [hri, hrj])
        exact ⟨x, hxf ▸ hfU, hαU, hx1, hx2⟩
      · have hαU : M.faceOf (M.α x) ∈ U := by
          by_contra hnot
          have hcut : x ∈ undirCutDarts M U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf ▸ hfU, hnot⟩
          obtain ⟨r, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩ := hPoly.2.2.1 x hcut
          · have hrj : j = r := hPoly.1 (hx1.symm.trans hr1)
            have hri : i = finSuccMod hk r := hPoly.1 (hx2.symm.trans hr2)
            exact hc2 (by rw [hri, hrj])
          · have hrj : j = finSuccMod hk r := hPoly.1 (hx1.symm.trans hr1)
            have hri : i = r := hPoly.1 (hx2.symm.trans hr2)
            exact hc1 (by rw [hri, hrj])
        exact ⟨M.α x, hαU, by simpa [M.α_invol] using hxf ▸ hfU, hx2, by simpa [M.α_invol] using hx1⟩

/-- **Exact Empty-Side Triangle Classification (`k = 3`):**
An empty-side triangle shore `U` (`U.Nonempty`) consists of a SINGLE facial triangle `f` with
`faceVerts M f = {v 0, v 1, v 2}`! -/
theorem empty_side_tri_face {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M)
    {v : Fin 3 → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M (by decide : 0 < 3) v U)
    (hemp : intVerts M U (Finset.univ.image v) = ∅) :
    ∃ f : M.Face, U = {f} ∧ faceVerts M f = {v 0, v 1, v 2} := by
  have hCS := isCycleShore_of_isCyclicPolygonShore hPoly
  have hcnt := (empty_side_tri_count htri hCS hemp).2.2
  have hle := empty_side_internal_darts_le_chords hS htri hPoly hemp
  have hch0 : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 3) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 3) p.2 ≠ p.1).card = 0 := by decide
  rw [hPoly.2.1] at hcnt
  have hU1 : U.card = 1 := by omega
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hU1
  have hsub : faceVerts M f ⊆ {v 0, v 1, v 2} := by
    have h1 := (empty_side_tri_count htri hCS hemp).1 f (Finset.mem_singleton_self f)
    have himg : Finset.univ.image v = {v 0, v 1, v 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => by subst hi; fin_cases i <;> simp,
        fun h => by rcases h with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩⟩
    rwa [himg] at h1
  obtain ⟨d, hd⟩ := orbitOf_surjective M.φ f
  have hcardf : (faceVerts M f).card = 3 := hd ▸ (triFace_verts_eq hS hmin htri d).2.2.2.2
  have hcard3 : ({v 0, v 1, v 2} : Finset M.Vertex).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hPoly.1.ne (by decide : (0 : Fin 3) ≠ 1),
      hPoly.1.ne (by decide : (0 : Fin 3) ≠ 2)]),
      Finset.card_pair (hPoly.1.ne (by decide : (1 : Fin 3) ≠ 2))]
  exact ⟨f, rfl, Finset.eq_of_subset_of_card_le hsub (by omega)⟩

/-- Helper: `IntDarts U` always has EVEN cardinality (paired by the fixed-point-free involution `M.α`). -/
lemma even_card_internal_darts (M : CombMap D) (U : Finset M.Face) :
    Even (Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U).card := by
  let S := Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U
  have hαS : ∀ d ∈ S, M.α d ∈ S := fun d hd => by
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by simpa [M.α_invol] using h1⟩
  -- Induct on `S.card` by removing `{d, α d}` pairs!
  suffices ∀ (n : ℕ) (T : Finset D), T.card = n → (∀ d ∈ T, M.α d ∈ T) → Even T.card from
    this S.card S rfl hαS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hαT
    by_cases hemp : T = ∅
    · subst hemp; exact ⟨0, by simp⟩
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let T' := (T.erase d).erase (M.α d)
      have hαd : M.α d ∈ T.erase d := Finset.mem_erase.mpr ⟨M.α_ne d, hαT d hd⟩
      have hcard' : T'.card + 2 = T.card := by
        dsimp only [T']
        rw [Finset.card_erase_of_mem hαd, Finset.card_erase_of_mem hd]
        have hpos : 2 ≤ T.card := by
          calc 2 = ({d, M.α d} : Finset D).card := (Finset.card_pair (M.α_ne d).symm).symm
            _ ≤ T.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hd, Finset.singleton_subset_iff.mpr (hαT d hd)⟩)
        omega
      have hαT' : ∀ x ∈ T', M.α x ∈ T' := fun x hx => by
        rcases Finset.mem_erase.mp hx with ⟨hne1, hx1⟩
        rcases Finset.mem_erase.mp hx1 with ⟨hne0, hxT⟩
        exact Finset.mem_erase.mpr ⟨fun h => hne0 (M.α.injective h),
          Finset.mem_erase.mpr ⟨fun h => hne1 (by simpa [M.α_invol] using congrArg M.α h), hαT x hxT⟩⟩
      obtain ⟨k, hk⟩ := ih T'.card (by omega) T' rfl hαT'
      exact ⟨k + 1, by omega⟩

/-- **Exact Empty-Side Quadrilateral Classification (`k = 4`):**
An empty-side 4-gon shore `U` has `U.card = 2` and consists of EITHER:
- the 2 facial triangles `{v 0, v 1, v 2}, {v 0, v 2, v 3}` (with internal chord `{v 0, v 2}`), OR
- the 2 facial triangles `{v 1, v 2, v 3}, {v 1, v 3, v 0}` (with internal chord `{v 1, v 3}`)! -/
theorem empty_side_quad_faces {M : CombMap D} (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M)
    (hV4 : 4 ≤ M.numVertices)
    {v : Fin 4 → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M (by decide : 0 < 4) v U)
    (hemp : intVerts M U (Finset.univ.image v) = ∅) :
    (∃ f₁ f₂ : M.Face, U = {f₁, f₂} ∧ f₁ ≠ f₂ ∧ UndirAdj M (v 0) (v 2) ∧
      faceVerts M f₁ = {v 0, v 1, v 2} ∧ faceVerts M f₂ = {v 0, v 2, v 3}) ∨
    (∃ f₁ f₂ : M.Face, U = {f₁, f₂} ∧ f₁ ≠ f₂ ∧ UndirAdj M (v 1) (v 3) ∧
      faceVerts M f₁ = {v 1, v 2, v 3} ∧ faceVerts M f₂ = {v 1, v 3, v 0}) := by
  have hCS := isCycleShore_of_isCyclicPolygonShore hPoly
  have hcnt := (empty_side_tri_count htri hCS hemp).2.2
  have hle := empty_side_internal_darts_le_chords hS htri hPoly hemp
  have hch4 : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 4) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 4) p.2 ≠ p.1).card = 4 := by decide
  obtain ⟨I, hI⟩ := even_card_internal_darts M U
  rw [hPoly.2.1] at hcnt
  have hU2 : U.card = 2 ∧ I = 1 := by omega
  obtain ⟨f₁, f₂, hf12, rfl⟩ := Finset.card_eq_two.mp hU2.1
  -- There is a unique pair of internal darts `{d, α d}` (`I = 1`, card = 2)!
  have hint_pos : 0 < (Finset.univ.filter fun d : D => M.faceOf d ∈ ({f₁, f₂} : Finset M.Face) ∧
      M.faceOf (M.α d) ∈ ({f₁, f₂} : Finset M.Face)).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hint_pos
  rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hd2⟩
  obtain ⟨i, j, hi, hj, hij, hc1, hc2⟩ := empty_side_internal_is_chord hS htri hPoly hemp hd1 hd2
  -- The unique internal chord is either `{0, 2}` or `{1, 3}`!
  have hInt_eq : (Finset.univ.filter fun x : D => M.faceOf x ∈ ({f₁, f₂} : Finset M.Face) ∧
      M.faceOf (M.α x) ∈ ({f₁, f₂} : Finset M.Face)) = {d, M.α d} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · refine Finset.insert_subset_iff.mpr ⟨hd, Finset.singleton_subset_iff.mpr ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2, by simpa [M.α_invol] using hd1⟩
    · rw [Finset.card_pair (M.α_ne d).symm]; omega
  -- Helper: classify `faceVerts M f` for any `f ∈ {f₁, f₂}` once we know which diagonal is internal!
  have hface_in_B : ∀ f ∈ ({f₁, f₂} : Finset M.Face), faceVerts M f ⊆ {v 0, v 1, v 2, v 3} := by
    intro f hf
    have h1 := (empty_side_tri_count htri hCS hemp).1 f hf
    have himg : Finset.univ.image v = {v 0, v 1, v 2, v 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨r, hr⟩ => by subst hr; fin_cases r <;> simp,
        fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
    rwa [himg] at h1
  have hcard_f : ∀ f : M.Face, (faceVerts M f).card = 3 := fun f => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M.φ f
    exact (triFace_verts_eq hS hmin htri x).2.2.2.2
  have h4tri : ∀ f ∈ ({f₁, f₂} : Finset M.Face),
      faceVerts M f = {v 0, v 1, v 2} ∨ faceVerts M f = {v 0, v 2, v 3} ∨
      faceVerts M f = {v 1, v 2, v 3} ∨ faceVerts M f = {v 1, v 3, v 0} := by
    intro f hf
    have hsub := hface_in_B f hf
    have hcf := hcard_f f
    have hv_ne : ∀ a b : Fin 4, a ≠ b → v a ≠ v b := fun a b h => hPoly.1.ne h
    by_cases h0 : v 0 ∈ faceVerts M f <;> by_cases h1 : v 1 ∈ faceVerts M f <;>
    by_cases h2 : v 2 ∈ faceVerts M f <;> by_cases h3 : v 3 ∈ faceVerts M f
    · exfalso
      have h4sub : ({v 0, v 1, v 2, v 3} : Finset M.Vertex) ⊆ faceVerts M f := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({v 0, v 1, v 2, v 3} : Finset M.Vertex).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hv_ne 0 1 (by decide), hv_ne 0 2 (by decide), hv_ne 0 3 (by decide)]),
          Finset.card_insert_of_notMem (by simp [hv_ne 1 2 (by decide), hv_ne 1 3 (by decide)]),
          Finset.card_pair (hv_ne 2 3 (by decide))]
      have := Finset.card_le_card h4sub; omega
    · left; ext x; constructor
      · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (h3 hx).elim
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · right; right; right; ext x; constructor
      · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact (h2 hx).elim; exact Or.inr (Or.inl rfl)
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 0, v 1} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h2 hx).elim; exact (h3 hx).elim
      have := Finset.card_le_two (a := v 0) (b := v 1); omega
    · right; left; ext x; constructor
      · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (h1 hx).elim; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 0, v 2} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (h1 hx).elim; exact Or.inr rfl; exact (h3 hx).elim
      have := Finset.card_le_two (a := v 0) (b := v 2); omega
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 0, v 3} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (h1 hx).elim; exact (h2 hx).elim; exact Or.inr rfl
      have := Finset.card_le_two (a := v 0) (b := v 3); omega
    · exfalso; have hle1 : (faceVerts M f).card ≤ ({v 0} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact rfl; exact (h1 hx).elim; exact (h2 hx).elim; exact (h3 hx).elim
      simp at hle1; omega
    · right; right; left; ext x; constructor
      · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 1, v 2} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact Or.inl rfl; exact Or.inr rfl; exact (h3 hx).elim
      have := Finset.card_le_two (a := v 1) (b := v 2); omega
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 1, v 3} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact Or.inl rfl; exact (h2 hx).elim; exact Or.inr rfl
      have := Finset.card_le_two (a := v 1) (b := v 3); omega
    · exfalso; have hle1 : (faceVerts M f).card ≤ ({v 1} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact rfl; exact (h2 hx).elim; exact (h3 hx).elim
      simp at hle1; omega
    · exfalso; have hle2 : (faceVerts M f).card ≤ ({v 2, v 3} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact (h1 hx).elim; exact Or.inl rfl; exact Or.inr rfl
      have := Finset.card_le_two (a := v 2) (b := v 3); omega
    · exfalso; have hle1 : (faceVerts M f).card ≤ ({v 2} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact (h1 hx).elim; exact rfl; exact (h3 hx).elim
      simp at hle1; omega
    · exfalso; have hle1 : (faceVerts M f).card ≤ ({v 3} : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl; exact (h0 hx).elim; exact (h1 hx).elim; exact (h2 hx).elim; exact rfl
      simp at hle1; omega
    · exfalso; have hle0 : (faceVerts M f).card ≤ (∅ : Finset M.Vertex).card :=
        Finset.card_le_card fun x hx => by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl <;> contradiction
      rw [Finset.card_empty] at hle0; omega
  have hno_other_chord : ∀ f ∈ ({f₁, f₂} : Finset M.Face), ∀ a b : Fin 4,
      a ≠ b → finSuccMod (by decide : 0 < 4) a ≠ b → finSuccMod (by decide : 0 < 4) b ≠ a →
      v a ∈ faceVerts M f → v b ∈ faceVerts M f → (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro f hf a b hab ha1 ha2 ha hb
    rcases empty_side_face_edges_in_boundary_or_int hS hmin htri hPoly hemp hf hab ha hb with h | h | ⟨x, hx1, hx2, hxa, hxb⟩
    · exact (ha1 h).elim
    · exact (ha2 h).elim
    · have hxm : x ∈ ({d, M.α d} : Finset D) := by
        rw [← hInt_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm with rfl | rfl
      · exact Or.inl ⟨hPoly.1 (hxa.symm.trans hi), hPoly.1 (hxb.symm.trans hj)⟩
      · exact Or.inr ⟨hPoly.1 (hxa.symm.trans hj), hPoly.1 (hxb.symm.trans (by simpa [M.α_invol] using hi))⟩
  have hne_fv : faceVerts M f₁ ≠ faceVerts M f₂ := fun h => hf12 (triFace_verts_inj hconn hS hmin htri hV4 h)
  -- Split on the 4 non-consecutive `(i, j) : Fin 4 × Fin 4` cases (`(0,2), (2,0), (1,3), (3,1)`):
  have hij_cases : ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) ∨ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) := by
    fin_cases i <;> fin_cases j <;> simp [finSuccMod] at hij hc1 hc2 ⊢
  rcases hij_cases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · left
    have hadj02 : UndirAdj M (v 0) (v 2) := ⟨d, hi, hj⟩
    have hnot13 : ∀ f ∈ ({f₁, f₂} : Finset M.Face),
        faceVerts M f = {v 0, v 1, v 2} ∨ faceVerts M f = {v 0, v 2, v 3} := fun f hf => by
      rcases h4tri f hf with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have h' := hno_other_chord f hf 1 3 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exfalso
        have h' := hno_other_chord f hf 1 3 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
    rcases hnot13 f₁ (by simp) with h1 | h1 <;> rcases hnot13 f₂ (by simp) with h2 | h2
    · exact (hne_fv (h1.trans h2.symm)).elim
    · exact ⟨f₁, f₂, rfl, hf12, hadj02, h1, h2⟩
    · exact ⟨f₂, f₁, Finset.pair_comm f₁ f₂, hf12.symm, hadj02, h2, h1⟩
    · exact (hne_fv (h1.trans h2.symm)).elim
  · left
    have hadj02 : UndirAdj M (v 0) (v 2) := undirAdj_symm ⟨d, hi, hj⟩
    have hnot13 : ∀ f ∈ ({f₁, f₂} : Finset M.Face),
        faceVerts M f = {v 0, v 1, v 2} ∨ faceVerts M f = {v 0, v 2, v 3} := fun f hf => by
      rcases h4tri f hf with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have h' := hno_other_chord f hf 1 3 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exfalso
        have h' := hno_other_chord f hf 1 3 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
    rcases hnot13 f₁ (by simp) with h1 | h1 <;> rcases hnot13 f₂ (by simp) with h2 | h2
    · exact (hne_fv (h1.trans h2.symm)).elim
    · exact ⟨f₁, f₂, rfl, hf12, hadj02, h1, h2⟩
    · exact ⟨f₂, f₁, Finset.pair_comm f₁ f₂, hf12.symm, hadj02, h2, h1⟩
    · exact (hne_fv (h1.trans h2.symm)).elim
  · right
    have hadj13 : UndirAdj M (v 1) (v 3) := ⟨d, hi, hj⟩
    have hnot02 : ∀ f ∈ ({f₁, f₂} : Finset M.Face),
        faceVerts M f = {v 1, v 2, v 3} ∨ faceVerts M f = {v 1, v 3, v 0} := fun f hf => by
      rcases h4tri f hf with h | h | h | h
      · exfalso
        have h' := hno_other_chord f hf 0 2 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exfalso
        have h' := hno_other_chord f hf 0 2 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases hnot02 f₁ (by simp) with h1 | h1 <;> rcases hnot02 f₂ (by simp) with h2 | h2
    · exact (hne_fv (h1.trans h2.symm)).elim
    · exact ⟨f₁, f₂, rfl, hf12, hadj13, h1, h2⟩
    · exact ⟨f₂, f₁, Finset.pair_comm f₁ f₂, hf12.symm, hadj13, h2, h1⟩
    · exact (hne_fv (h1.trans h2.symm)).elim
  · right
    have hadj13 : UndirAdj M (v 1) (v 3) := undirAdj_symm ⟨d, hi, hj⟩
    have hnot02 : ∀ f ∈ ({f₁, f₂} : Finset M.Face),
        faceVerts M f = {v 1, v 2, v 3} ∨ faceVerts M f = {v 1, v 3, v 0} := fun f hf => by
      rcases h4tri f hf with h | h | h | h
      · exfalso
        have h' := hno_other_chord f hf 0 2 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exfalso
        have h' := hno_other_chord f hf 0 2 (by decide) (by decide) (by decide) (h ▸ by simp) (h ▸ by simp)
        rcases h' with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases hnot02 f₁ (by simp) with h1 | h1 <;> rcases hnot02 f₂ (by simp) with h2 | h2
    · exact (hne_fv (h1.trans h2.symm)).elim
    · exact ⟨f₁, f₂, rfl, hf12, hadj13, h1, h2⟩
    · exact ⟨f₂, f₁, Finset.pair_comm f₁ f₂, hf12.symm, hadj13, h2, h1⟩
    · exact (hne_fv (h1.trans h2.symm)).elim

/-- Pure finite combinatorial helper on `Fin 5`: given 2 distinct unordered chords of a 5-cycle
(represented by their symmetric pairs in `Fin 5 × Fin 5`, total card `4`), if there exist `3`
distinct 3-element subsets of `Fin 5` whose pairs are all cycle-edges or among the 2 chords, then
the 2 chords MUST share a unique apex `a : Fin 5` and the 3 subsets MUST be the exact 3 fan
triangles `{a, a+1, a+2}, {a, a+2, a+3}, {a, a+3, a+4}`! -/
private lemma pentagon_two_chords_three_triangles
    (E : Finset (Fin 5 × Fin 5))
    (hE_sub : ∀ p ∈ E, p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 5) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 5) p.2 ≠ p.1)
    (hE_symm : ∀ p ∈ E, (p.2, p.1) ∈ E)
    (hE_card : E.card = 4)
    (T : Finset (Finset (Fin 5))) (hT_card : T.card = 3)
    (hT_tri : ∀ t ∈ T, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      finSuccMod (by decide : 0 < 5) i = j ∨ finSuccMod (by decide : 0 < 5) j = i ∨ (i, j) ∈ E) :
    ∃ a : Fin 5,
      (a, ⟨(a.1 + 2) % 5, by omega⟩) ∈ E ∧
      (a, ⟨(a.1 + 3) % 5, by omega⟩) ∈ E ∧
      T = { {a, ⟨(a.1 + 1) % 5, by omega⟩, ⟨(a.1 + 2) % 5, by omega⟩},
            {a, ⟨(a.1 + 2) % 5, by omega⟩, ⟨(a.1 + 3) % 5, by omega⟩},
            {a, ⟨(a.1 + 3) % 5, by omega⟩, ⟨(a.1 + 4) % 5, by omega⟩} } := by
  -- Every unordered chord of a 5-cycle is uniquely `c(i) = {i, (i+2)%5}` for some `i : Fin 5`!
  let sh (k : ℕ) (i : Fin 5) : Fin 5 := ⟨(i.1 + k) % 5, Nat.mod_lt _ (by decide)⟩
  let chord : Fin 5 → Finset (Fin 5 × Fin 5) := fun i => {(i, sh 2 i), (sh 2 i, i)}
  let I : Finset (Fin 5) := Finset.univ.filter fun i => (i, sh 2 i) ∈ E
  have hE_eq : E = I.biUnion chord := by
    ext ⟨x, y⟩
    simp only [I, chord, sh, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hxy
      obtain ⟨h1, h2, h3⟩ := hE_sub (x, y) hxy
      fin_cases x <;> fin_cases y <;> simp [finSuccMod] at h1 h2 h3 ⊢
      all_goals
        first
        | exact ⟨_, hxy, Or.inl ⟨rfl, rfl⟩⟩
        | exact ⟨_, hE_symm _ hxy, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hi
      · exact hE_symm _ hi
  have hdisj_ch : (I : Set (Fin 5)).PairwiseDisjoint chord := by
    have h : ∀ i j : Fin 5, i ≠ j → Disjoint (chord i) (chord j) := by
      dsimp only [chord, sh]; decide
    exact fun i _ j _ hij => h i j hij
  have hI_card : I.card = 2 := by
    have h1 : E.card = ∑ i ∈ I, (chord i).card := by
      rw [hE_eq]; exact Finset.card_biUnion hdisj_ch
    have h2 : ∀ i : Fin 5, (chord i).card = 2 := by
      change ∀ i : Fin 5, ({(i, ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩),
        (⟨(i.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩, i)} : Finset (Fin 5 × Fin 5)).card = 2
      decide
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, smul_eq_mul] at h1
    omega
  obtain ⟨c₁, c₂, hc12, hI_eq⟩ := Finset.card_eq_two.mp hI_card
  have hE_pair : E = chord c₁ ∪ chord c₂ := by
    rw [hE_eq, hI_eq, Finset.biUnion_insert, Finset.singleton_biUnion]
  -- Define all valid triangles in `C_5 ∪ chord c₁ ∪ chord c₂`:
  let validTris (a b : Fin 5) : Finset (Finset (Fin 5)) :=
    Finset.univ.filter fun t => t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      finSuccMod (by decide : 0 < 5) i = j ∨ finSuccMod (by decide : 0 < 5) j = i ∨
      (i, j) ∈ chord a ∪ chord b
  have hT_sub : T ⊆ validTris c₁ c₂ := by
    intro t ht
    obtain ⟨hc, hall⟩ := hT_tri t ht
    simp only [validTris, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc, fun i hi j hj hij => by rw [← hE_pair]; exact hall i hi j hj hij⟩
  have hcard_ge3 : 3 ≤ (validTris c₁ c₂).card := hT_card ▸ Finset.card_le_card hT_sub
  -- Finite exhaustive check over all `5 * 4 = 20` ordered distinct pairs `(c₁, c₂) : Fin 5 × Fin 5`!
  have hcheck : ∀ a b : Fin 5, a ≠ b → 3 ≤ (validTris a b).card →
      ∃ apex : Fin 5,
        (apex, sh 2 apex) ∈ chord a ∪ chord b ∧
        (apex, sh 3 apex) ∈ chord a ∪ chord b ∧
        validTris a b =
          { {apex, sh 1 apex, sh 2 apex},
            {apex, sh 2 apex, sh 3 apex},
            {apex, sh 3 apex, sh 4 apex} } := by
    dsimp only [validTris, chord, sh]
    decide
  obtain ⟨apex, h1, h2, hvt⟩ := hcheck c₁ c₂ hc12 hcard_ge3
  have hvt_card : (validTris c₁ c₂).card = 3 := by
    rw [hvt]
    have h3 : ∀ x : Fin 5, ({ {x, sh 1 x, sh 2 x}, {x, sh 2 x, sh 3 x}, {x, sh 3 x, sh 4 x} } :
        Finset (Finset (Fin 5))).card = 3 := by
      dsimp only [sh]; decide
    exact h3 apex
  have hT_eq : T = validTris c₁ c₂ := Finset.eq_of_subset_of_card_le hT_sub (by omega)
  exact ⟨apex, hE_pair ▸ h1, hE_pair ▸ h2, hT_eq.trans hvt⟩

/-- **Exact Empty-Side Pentagon Classification (`k = 5`):**
In a connected simple planar triangulation with `4 ≤ |V|` and `∀ v, 2 ≤ deg v`, ANY empty-side
5-gon shore `U` has `U.card = 3` and is triangulated as a fan from a unique apex `a : Fin 5`
with internal chords `(v a, v (a+2))` and `(v a, v (a+3))` and the exact 3 facial triangles
`{v a, v (a+1), v (a+2)}`, `{v a, v (a+2), v (a+3)}`, `{v a, v (a+3), v (a+4)}`! -/
theorem empty_side_pentagon_faces {M : CombMap D} (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (htri : IsTriangulation M)
    (hV4 : 4 ≤ M.numVertices)
    {v : Fin 5 → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M (by decide : 0 < 5) v U)
    (hemp : intVerts M U (Finset.univ.image v) = ∅) :
    ∃ (a : Fin 5) (f₁ f₂ f₃ : M.Face),
      U = {f₁, f₂, f₃} ∧ f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
      UndirAdj M (v a) (v ⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      UndirAdj M (v a) (v ⟨(a.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      faceVerts M f₁ = {v a, v ⟨(a.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, v ⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩} ∧
      faceVerts M f₂ = {v a, v ⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩, v ⟨(a.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩} ∧
      faceVerts M f₃ = {v a, v ⟨(a.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩, v ⟨(a.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩} := by
  have hCS := isCycleShore_of_isCyclicPolygonShore hPoly
  have hcnt := (empty_side_tri_count htri hCS hemp).2.2
  have hle := empty_side_internal_darts_le_chords hS htri hPoly hemp
  have hch5 : (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
      p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 5) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 5) p.2 ≠ p.1).card = 10 := by decide
  obtain ⟨I, hI⟩ := even_card_internal_darts M U
  rw [hPoly.2.1] at hcnt
  -- Rule out `I = 5` via `planar_k5_free`!
  have hI_ne5 : I ≠ 5 := by
    intro h5
    let IntD := Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U
    let ChP := Finset.univ.filter fun p : Fin 5 × Fin 5 =>
      p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 5) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 5) p.2 ≠ p.1
    have hmap_ex : ∀ d ∈ IntD, ∃ p ∈ ChP, M.vertOf d = v p.1 ∧ M.vertOf (M.α d) = v p.2 := by
      intro d hd
      rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
      obtain ⟨i, j, hi, hj, hne, hc1, hc2⟩ := empty_side_internal_is_chord hS htri hPoly hemp h1 h2
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hc1, hc2⟩, hi, hj⟩
    let φ : D → Fin 5 × Fin 5 := fun d => if h : d ∈ IntD then (hmap_ex d h).choose else (0, 0)
    have hφ_sub : IntD.image φ ⊆ ChP := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      simp only [φ, hd, ↓reduceDIte]; exact (hmap_ex d hd).choose_spec.1
    have hφ_inj : Set.InjOn φ IntD := fun d₁ h1 d₂ h2 heq => by
      have h1' : d₁ ∈ IntD := Finset.mem_coe.mp h1
      have h2' : d₂ ∈ IntD := Finset.mem_coe.mp h2
      simp only [φ, h1', h2', ↓reduceDIte] at heq
      have hs1 := (hmap_ex d₁ h1').choose_spec.2
      have hs2 := (hmap_ex d₂ h2').choose_spec.2
      rw [heq] at hs1
      exact hS.2 d₁ d₂ (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm)
    have hφ_eq : IntD.image φ = ChP := Finset.eq_of_subset_of_card_le hφ_sub (by
      rw [Finset.card_image_of_injOn hφ_inj, hch5]
      dsimp only [IntD]
      omega)
    refine planar_k5_free M hP hS (Finset.univ.image v)
      (by rw [Finset.card_image_of_injective _ hPoly.1]; simp) ?_
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg v h)
    by_cases hc1 : finSuccMod (by decide : 0 < 5) i = j
    · obtain ⟨d, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 i
      · exact ⟨d, h1, h2.trans (congrArg v hc1)⟩
      · exact undirAdj_symm ⟨d, h1.trans (congrArg v hc1), h2⟩
    · by_cases hc2 : finSuccMod (by decide : 0 < 5) j = i
      · obtain ⟨d, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 j
        · exact undirAdj_symm ⟨d, h1, h2.trans (congrArg v hc2)⟩
        · exact ⟨d, h1.trans (congrArg v hc2), h2⟩
      · have hmem : (i, j) ∈ IntD.image φ := hφ_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hc1, hc2⟩
        obtain ⟨d, hd, hφd⟩ := Finset.mem_image.mp hmem
        simp only [φ, hd, ↓reduceDIte] at hφd
        have hs := (hmap_ex d hd).choose_spec.2
        rw [hφd] at hs
        exact ⟨d, hs.1, hs.2⟩
  have hU3 : U.card = 3 ∧ I = 2 := by omega
  -- Lift the internal darts `IntD` to `E : Finset (Fin 5 × Fin 5)` and faces `U` to `T : Finset (Finset (Fin 5))`!
  let IntD := Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U
  let E : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p =>
    ∃ d ∈ IntD, M.vertOf d = v p.1 ∧ M.vertOf (M.α d) = v p.2
  have hE_sub : ∀ p ∈ E, p.1 ≠ p.2 ∧ finSuccMod (by decide : 0 < 5) p.1 ≠ p.2 ∧
      finSuccMod (by decide : 0 < 5) p.2 ≠ p.1 := by
    intro ⟨a, b⟩ hp
    obtain ⟨d, hd, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hd2⟩
    obtain ⟨i, j, hi, hj, hne, hc1, hc2⟩ := empty_side_internal_is_chord hS htri hPoly hemp hd1 hd2
    have ha : a = i := hPoly.1 (h1.symm.trans hi)
    have hb : b = j := hPoly.1 (h2.symm.trans hj)
    subst ha; subst hb; exact ⟨hne, hc1, hc2⟩
  have hE_symm : ∀ p ∈ E, (p.2, p.1) ∈ E := by
    intro ⟨a, b⟩ hp
    obtain ⟨d, hd, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hd2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.α d,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2, by simpa [M.α_invol] using hd1⟩,
      h2, by simpa [M.α_invol] using h1⟩
  have hE_card : E.card = 4 := by
    have hbij : IntD.card = E.card := by
      have hex : ∀ d ∈ IntD, ∃ p ∈ E, M.vertOf d = v p.1 ∧ M.vertOf (M.α d) = v p.2 := by
        intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hd2⟩
        obtain ⟨i, j, hi, hj, _, _, _⟩ := empty_side_internal_is_chord hS htri hPoly hemp hd1 hd2
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, hi, hj⟩, hi, hj⟩
      refine Finset.card_bij (fun d hd => (hex d hd).choose)
        (fun d hd => (hex d hd).choose_spec.1)
        (fun d₁ h1 d₂ h2 heq => by
          have s1 := (hex d₁ h1).choose_spec.2
          have s2 := (hex d₂ h2).choose_spec.2
          rw [heq] at s1
          exact hS.2 d₁ d₂ (s1.1.trans s2.1.symm) (s1.2.trans s2.2.symm))
        (fun p hp => by
          obtain ⟨d, hd, h1, h2⟩ := (Finset.mem_filter.mp hp).2
          refine ⟨d, hd, ?_⟩
          have s := (hex d hd).choose_spec.2
          exact Prod.ext (hPoly.1 (s.1.symm.trans h1)) (hPoly.1 (s.2.symm.trans h2)))
    dsimp only [IntD] at hbij
    omega
  let toIdx : M.Face → Finset (Fin 5) := fun f => Finset.univ.filter fun i => v i ∈ faceVerts M f
  have htoIdx_img : ∀ f ∈ U, (toIdx f).image v = faceVerts M f := by
    intro f hf
    have hsub := (empty_side_tri_count htri hCS hemp).1 f hf
    ext x
    simp only [toIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact ⟨i, hx, rfl⟩
  have htoIdx_inj : Set.InjOn toIdx U := by
    intro f₁ h1 f₂ h2 heq
    apply triFace_verts_inj hconn hS hmin htri hV4
    rw [← htoIdx_img f₁ h1, ← htoIdx_img f₂ h2, heq]
  let T : Finset (Finset (Fin 5)) := U.image toIdx
  have hT_card : T.card = 3 := by
    rw [Finset.card_image_of_injOn htoIdx_inj, hU3.1]
  have hT_tri : ∀ t ∈ T, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      finSuccMod (by decide : 0 < 5) i = j ∨ finSuccMod (by decide : 0 < 5) j = i ∨ (i, j) ∈ E := by
    intro t ht
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp ht
    constructor
    · have hcard3 : (faceVerts M f).card = 3 := by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M.φ f
        exact (triFace_verts_eq hS hmin htri x).2.2.2.2
      rw [← htoIdx_img f hfU, Finset.card_image_of_injective _ hPoly.1] at hcard3
      exact hcard3
    · intro i hi j hj hij
      have hi' : v i ∈ faceVerts M f := (Finset.mem_filter.mp hi).2
      have hj' : v j ∈ faceVerts M f := (Finset.mem_filter.mp hj).2
      rcases empty_side_face_edges_in_boundary_or_int hS hmin htri hPoly hemp hfU hij hi' hj' with h | h | ⟨d, hd1, hd2, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩, h1, h2⟩))
  obtain ⟨a, ha2, ha3, hT_eq⟩ := pentagon_two_chords_three_triangles E hE_sub hE_symm hE_card T hT_card hT_tri
  obtain ⟨d2, _, h2a, h2b⟩ := (Finset.mem_filter.mp ha2).2
  obtain ⟨d3, _, h3a, h3b⟩ := (Finset.mem_filter.mp ha3).2
  let t₁ : Finset (Fin 5) := {a, ⟨(a.1 + 1) % 5, by omega⟩, ⟨(a.1 + 2) % 5, by omega⟩}
  let t₂ : Finset (Fin 5) := {a, ⟨(a.1 + 2) % 5, by omega⟩, ⟨(a.1 + 3) % 5, by omega⟩}
  let t₃ : Finset (Fin 5) := {a, ⟨(a.1 + 3) % 5, by omega⟩, ⟨(a.1 + 4) % 5, by omega⟩}
  obtain ⟨f₁, hf₁U, hf₁t⟩ := Finset.mem_image.mp (show t₁ ∈ T by rw [hT_eq]; simp [t₁])
  obtain ⟨f₂, hf₂U, hf₂t⟩ := Finset.mem_image.mp (show t₂ ∈ T by rw [hT_eq]; simp [t₂])
  obtain ⟨f₃, hf₃U, hf₃t⟩ := Finset.mem_image.mp (show t₃ ∈ T by rw [hT_eq]; simp [t₃])
  have ht_ne : ∀ x : Fin 5,
      ({x, ⟨(x.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) ≠
      ({x, ⟨(x.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) ∧
      ({x, ⟨(x.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) ≠
      ({x, ⟨(x.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) ∧
      ({x, ⟨(x.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) ≠
      ({x, ⟨(x.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(x.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 5)) := by decide
  have ht12 : t₁ ≠ t₂ := (ht_ne a).1
  have ht13 : t₁ ≠ t₃ := (ht_ne a).2.1
  have ht23 : t₂ ≠ t₃ := (ht_ne a).2.2
  have hf12 : f₁ ≠ f₂ := fun h => ht12 (hf₁t.symm.trans ((congrArg toIdx h).trans hf₂t))
  have hf13 : f₁ ≠ f₃ := fun h => ht13 (hf₁t.symm.trans ((congrArg toIdx h).trans hf₃t))
  have hf23 : f₂ ≠ f₃ := fun h => ht23 (hf₂t.symm.trans ((congrArg toIdx h).trans hf₃t))
  have hU_eq : U = {f₁, f₂, f₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.mpr ⟨hf₁U, Finset.insert_subset_iff.mpr ⟨hf₂U, Finset.singleton_subset_iff.mpr hf₃U⟩⟩
    · rw [Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23, hU3.1]
  have hfv1 : faceVerts M f₁ = {v a, v ⟨(a.1 + 1) % 5, by omega⟩, v ⟨(a.1 + 2) % 5, by omega⟩} := by
    rw [← htoIdx_img f₁ hf₁U, hf₁t]; simp [t₁]
  have hfv2 : faceVerts M f₂ = {v a, v ⟨(a.1 + 2) % 5, by omega⟩, v ⟨(a.1 + 3) % 5, by omega⟩} := by
    rw [← htoIdx_img f₂ hf₂U, hf₂t]; simp [t₂]
  have hfv3 : faceVerts M f₃ = {v a, v ⟨(a.1 + 3) % 5, by omega⟩, v ⟨(a.1 + 4) % 5, by omega⟩} := by
    rw [← htoIdx_img f₃ hf₃U, hf₃t]; simp [t₃]
  exact ⟨a, f₁, f₂, f₃, hU_eq, hf12, hf13, hf23, ⟨d2, h2a, h2b⟩, ⟨d3, h3a, h3b⟩, hfv1, hfv2, hfv3⟩

/-- **No One-Interior-Vertex Chordless Bad Pentagon (`no_one_interior_vert_bad_pentagon`):**
In a connected simple planar triangulation with minimum degree `≥ 5`, mark set `S` at pairwise
distance `≥ 5` covering all defective faces, a chordless pentagon `v, p, x, y, r` (`v ∈ S`,
`p, x, y, r ∉ S`, `v → p`, `p → x`, `x → y`, `r → y`, `v → r`) CANNOT have a side `U` containing
exactly ONE interior vertex `z`!
(By `3 |U| = 5 + 2 I_U` and `I_U = deg z ≥ 5`, `z` must be adjacent to all 5 boundary vertices,
forming the 5 wheel triangles including the two ordinary triangles `{z, p, x}` and `{z, x, y}`
which cannot both be cyclic!) -/
theorem no_one_interior_vert_bad_pentagon {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    {wV : Fin 5 → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 5) wV U)
    (hvS : wV 0 ∈ S) (hpO : wV 1 ∉ S) (hxO : wV 2 ∉ S) (hyO : wV 3 ∉ S)
    (hvp : DirArc M (wV 0) (wV 1)) (hpx : DirArc M (wV 1) (wV 2)) (hxy : DirArc M (wV 2) (wV 3))
    (hchordless : ∀ i j : Fin 5, i ≠ j → finSuccMod (by decide : 0 < 5) i ≠ j →
      finSuccMod (by decide : 0 < 5) j ≠ i → ¬ UndirAdj M.toCombMap (wV i) (wV j))
    {z : M.Vertex} (hint1 : intVerts M.toCombMap U (Finset.univ.image wV) = {z}) :
    False := by
  have hmin2 : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u := fun u => by have := hmin5 u; omega
  have hCS := isCycleShore_of_isCyclicPolygonShore hPoly
  have hz_int : z ∈ intVerts M.toCombMap U (Finset.univ.image wV) := hint1 ▸ Finset.mem_singleton_self z
  have hz_notB : z ∉ Finset.univ.image wV := (Finset.mem_filter.mp hz_int).2.1
  have hz_faces : ∀ f : M.Face, FaceIncident M.toCombMap z f → f ∈ U := (Finset.mem_filter.mp hz_int).2.2
  -- Every vertex incident to a face in `U` lies in `insert z (univ.image wV)`!
  have hU_verts : ∀ f ∈ U, faceVerts M.toCombMap f ⊆ insert z (Finset.univ.image wV) := by
    intro f hf u hu
    by_cases huB : u ∈ Finset.univ.image wV
    · exact Finset.mem_insert_of_mem huB
    · have hu_int : u ∈ intVerts M.toCombMap U (Finset.univ.image wV) :=
        (mem_intVerts_iff_exists_face hCS huB).mpr ⟨f, (Finset.mem_filter.mp hu).2, hf⟩
      rw [hint1, Finset.mem_singleton] at hu_int
      exact hu_int ▸ Finset.mem_insert_self _ _
  -- Every internal dart `d` of `U` must have one endpoint equal to `z` and the other in `univ.image wV`!
  let IntD := Finset.univ.filter fun d : D => M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∈ U
  have hInt_end : ∀ d ∈ IntD,
      (M.vertOf d = z ∧ M.vertOf (M.α d) ∈ Finset.univ.image wV) ∨
      (M.vertOf d ∈ Finset.univ.image wV ∧ M.vertOf (M.α d) = z) := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨hd1, hd2⟩
    have hu := hU_verts _ hd1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, rfl⟩)
    have hv := hU_verts _ hd1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ d, vertOf_φ M.toCombMap d, M.faceOf_φ d⟩)
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | huB <;> rcases hv with hvz | hvB
    · exact (hS.1 d hvz.symm).elim
    · exact Or.inl ⟨rfl, hvB⟩
    · exact Or.inr ⟨huB, hvz⟩
    · exfalso
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huB
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvB
      have hij : i ≠ j := fun h => hS.1 d (hi.symm.trans ((congrArg wV h).trans hj))
      by_cases hc1 : finSuccMod (by decide : 0 < 5) i = j
      · obtain ⟨d', hd'c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 i
        · have heq : d = d' := hS.2 d d' (hi.symm.trans h1.symm) (hj.symm.trans ((congrArg wV hc1.symm).trans h2.symm))
          exact (Finset.mem_filter.mp hd'c).2.2 (heq ▸ hd2)
        · have heq : M.α d = d' := hS.2 (M.α d) d' (hj.symm.trans ((congrArg wV hc1.symm).trans h1.symm))
            (by simpa [M.α_invol] using hi.symm.trans h2.symm)
          exact (Finset.mem_filter.mp hd'c).2.2 (heq ▸ (by simpa [M.α_invol] using hd1))
      · by_cases hc2 : finSuccMod (by decide : 0 < 5) j = i
        · obtain ⟨d', hd'c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 j
          · have heq : M.α d = d' := hS.2 (M.α d) d' (hj.symm.trans h1.symm)
              (by simpa [M.α_invol] using hi.symm.trans ((congrArg wV hc2.symm).trans h2.symm))
            exact (Finset.mem_filter.mp hd'c).2.2 (heq ▸ (by simpa [M.α_invol] using hd1))
          · have heq : d = d' := hS.2 d d' (hi.symm.trans ((congrArg wV hc2.symm).trans h1.symm))
              (hj.symm.trans h2.symm)
            exact (Finset.mem_filter.mp hd'c).2.2 (heq ▸ hd2)
        · exact hchordless i j hij hc1 hc2 ⟨d, hi.symm, hj.symm⟩
  -- Every dart at `z` is in `IntD` (both incident faces meet `z` so lie in `U`), hence `IntD.card = 2 * deg z`!
  let D_z := Finset.univ.filter fun d : D => M.vertOf d = z
  let D_zα := Finset.univ.filter fun d : D => M.vertOf (M.α d) = z
  have hDz_sub : D_z ⊆ IntD := by
    intro d hd
    have hvz : M.vertOf d = z := (Finset.mem_filter.mp hd).2
    have hf1 : M.faceOf d ∈ U := hz_faces _ ⟨d, hvz, rfl⟩
    have hf2 : M.faceOf (M.α d) ∈ U := hz_faces _ ⟨M.φ (M.α d),
      by rw [vertOf_φ, M.α_invol]; exact hvz, M.faceOf_φ (M.α d)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1, hf2⟩
  have hDzα_eq : D_zα = D_z.image M.α := by
    ext d; simp only [D_zα, D_z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨M.α d, h, M.α_invol d⟩, fun ⟨x, hx, hxd⟩ => by rw [← hxd, M.α_invol]; exact hx⟩
  have hDz_disj : Disjoint D_z D_zα := Finset.disjoint_filter.mpr fun d _ h1 h2 =>
    hS.1 d (h1.trans h2.symm)
  have hInt_eq : IntD = D_z ∪ D_zα := by
    ext d; constructor
    · intro hd
      rcases hInt_end d hd with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · intro hd
      rcases Finset.mem_union.mp hd with h | h
      · exact hDz_sub h
      · rw [hDzα_eq] at h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        rcases (Finset.mem_filter.mp (hDz_sub hx)).2 with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by simpa [M.α_invol] using h1⟩
  have hInt_card : IntD.card = 2 * M.vertexDeg z := by
    rw [hInt_eq, Finset.card_union_of_disjoint hDz_disj, hDzα_eq,
      Finset.card_image_of_injective _ M.α.injective]
    change M.vertexDeg z + M.vertexDeg z = 2 * M.vertexDeg z; omega
  -- Meanwhile `D_z` injects into `Finset.univ.image wV` via `d ↦ vertOf (α d)`, so `deg z ≤ 5`, forcing `deg z = 5`!
  have hDz_le5 : M.vertexDeg z ≤ 5 := by
    have hmap : ∀ d ∈ D_z, M.vertOf (M.α d) ∈ Finset.univ.image wV := fun d hd => by
      rcases hInt_end d (hDz_sub hd) with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hz_notB ((Finset.mem_filter.mp hd).2 ▸ h1)).elim
    have hinj : Set.InjOn (fun d => M.vertOf (M.α d)) D_z := fun d₁ h1 d₂ h2 heq =>
      hS.2 d₁ d₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
    calc M.vertexDeg z = D_z.card := rfl
      _ = (D_z.image fun d => M.vertOf (M.α d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.image wV).card := Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hmap d hd
      _ ≤ 5 := by rw [Finset.card_image_of_injective _ hPoly.1]; simp
  have hdeg5 : M.vertexDeg z = 5 := le_antisymm hDz_le5 (hmin5 z)
  -- Hence `|U| = 5` by dart counting `3 * U.card = 5 + 10 = 15`!
  have hU_card5 : U.card = 5 := by
    have htot : (Finset.univ.filter fun d : D => M.faceOf d ∈ U).card = 3 * U.card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun d : D => M.faceOf d ∈ U)
        (f := M.faceOf) (t := U) (fun d hd => (Finset.mem_filter.mp hd).2)]
      have hc : ∑ f ∈ U, ((Finset.univ.filter fun d : D => M.faceOf d ∈ U).filter fun d => M.faceOf d = f).card =
          ∑ _f ∈ U, 3 := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hflt : (Finset.univ.filter fun d : D => M.faceOf d ∈ U).filter (fun d => M.faceOf d = f) =
            Finset.univ.filter (fun d : D => M.faceOf d = f) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hf, h⟩⟩
        rw [hflt]; exact htri f
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdisj : Disjoint (undirCutDarts M.toCombMap U) IntD :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
    have hun : undirCutDarts M.toCombMap U ∪ IntD = Finset.univ.filter fun d : D => M.faceOf d ∈ U := by
      ext d; simp only [undirCutDarts, IntD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj, hPoly.2.1, hInt_card, hdeg5] at htot
    omega
  -- Every face `f ∈ U` has 3 distinct vertices in `insert z (image wV)` and no chords of `wV`,
  -- so `faceVerts M f` MUST be one of the 5 wheel triangles `{z, wV i, wV (i+1)}`!
  let Wheel : Finset (Finset M.Vertex) := Finset.univ.image fun i : Fin 5 =>
    ({z, wV i, wV (finSuccMod (by decide : 0 < 5) i)} : Finset M.Vertex)
  have hU_in_Wheel : U.image (faceVerts M.toCombMap) ⊆ Wheel := by
    intro fv hfv
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hfv
    obtain ⟨d₀, rfl⟩ := faceOf_surjective M.toCombMap f
    have hsub := hU_verts _ hfU
    have hc3 : (faceVerts M.toCombMap (M.faceOf d₀)).card = 3 := (triFace_verts_eq hS hmin2 htri d₀).2.2.2.2
    have hadj_in_f : ∀ a b : M.Vertex, a ∈ faceVerts M.toCombMap (M.faceOf d₀) →
        b ∈ faceVerts M.toCombMap (M.faceOf d₀) → a ≠ b → UndirAdj M.toCombMap a b := by
      intro a b ha hb hab
      obtain ⟨hfvd, _, _, _, _⟩ := triFace_verts_eq hS hmin2 htri d₀
      obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin2 htri d₀
      rw [hfvd] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M.toCombMap d₀).symm
      have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M.toCombMap (M.φ d₀)).symm
      have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
      rcases ha with rfl | rfl | rfl <;> rcases hb with hb | hb | hb
      · exact (hab hb.symm).elim
      · exact ⟨d₀, rfl, hα0.trans hb.symm⟩
      · exact undirAdj_symm ⟨M.φ (M.φ d₀), hb.symm, hα2⟩
      · exact undirAdj_symm ⟨d₀, hb.symm, hα0⟩
      · exact (hab hb.symm).elim
      · exact ⟨M.φ d₀, rfl, hα1.trans hb.symm⟩
      · exact ⟨M.φ (M.φ d₀), rfl, hα2.trans hb.symm⟩
      · exact undirAdj_symm ⟨M.φ d₀, hb.symm, hα1⟩
      · exact (hab hb.symm).elim
    -- Must contain `z` (a 3-element subset of `wV` would have a chord since `C_5` is triangle-free!).
    have hz_in : z ∈ faceVerts M.toCombMap (M.faceOf d₀) := by
      by_contra hnz
      have hsubB : faceVerts M.toCombMap (M.faceOf d₀) ⊆ Finset.univ.image wV := fun u hu => by
        rcases Finset.mem_insert.mp (hsub hu) with rfl | hB
        · exact (hnz hu).elim
        · exact hB
      let I3 := Finset.univ.filter fun i : Fin 5 => wV i ∈ faceVerts M.toCombMap (M.faceOf d₀)
      have hI3_img : I3.image wV = faceVerts M.toCombMap (M.faceOf d₀) := by
        ext u; simp only [I3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hiu⟩ => hiu ▸ hi, fun hu => let ⟨i, _, hi⟩ := Finset.mem_image.mp (hsubB hu); ⟨i, hi ▸ hu, hi⟩⟩
      have hI3_c : I3.card = 3 := by
        rw [← Finset.card_image_of_injective I3 hPoly.1, hI3_img]; exact hc3
      have hhas_ch : ∀ s : Finset (Fin 5), s.card = 3 →
          ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ finSuccMod (by decide : 0 < 5) i ≠ j ∧
            finSuccMod (by decide : 0 < 5) j ≠ i := by decide
      obtain ⟨i, hi, j, hj, hij, hc1, hc2⟩ := hhas_ch I3 hI3_c
      exact hchordless i j hij hc1 hc2 (hadj_in_f _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (hPoly.1.ne hij))
    let I2 := Finset.univ.filter fun i : Fin 5 => wV i ∈ faceVerts M.toCombMap (M.faceOf d₀)
    have hI2_img : insert z (I2.image wV) = faceVerts M.toCombMap (M.faceOf d₀) := by
      ext u; simp only [I2, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩); exact hz_in; exact hi
      · intro hu
        rcases Finset.mem_insert.mp (hsub hu) with rfl | hB
        · exact Or.inl rfl
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; exact Or.inr ⟨i, hu, rfl⟩
    have hz_not_img : z ∉ I2.image wV := fun h => hz_notB (Finset.image_subset_image (Finset.subset_univ _) h)
    have hI2_c : I2.card = 2 := by
      have := congrArg Finset.card hI2_img
      rw [Finset.card_insert_of_notMem hz_not_img, Finset.card_image_of_injective I2 hPoly.1, hc3] at this
      omega
    obtain ⟨i, j, hij, hI2_eq⟩ := Finset.card_eq_two.mp hI2_c
    have hi' : wV i ∈ faceVerts M.toCombMap (M.faceOf d₀) :=
      (Finset.mem_filter.mp (show i ∈ I2 by rw [hI2_eq]; simp)).2
    have hj' : wV j ∈ faceVerts M.toCombMap (M.faceOf d₀) :=
      (Finset.mem_filter.mp (show j ∈ I2 by rw [hI2_eq]; simp)).2
    have hadjij : UndirAdj M.toCombMap (wV i) (wV j) := hadj_in_f _ _ hi' hj' (hPoly.1.ne hij)
    have hconsec : finSuccMod (by decide : 0 < 5) i = j ∨ finSuccMod (by decide : 0 < 5) j = i := by
      by_contra hnot; push Not at hnot
      exact hchordless i j hij hnot.1 hnot.2 hadjij
    rcases hconsec with rfl | rfl
    · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      rw [← hI2_img, hI2_eq]; simp
    · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [← hI2_img, hI2_eq, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  -- Since `U.card = 5`, `faceVerts` is injective on `U`, and `Wheel.card ≤ 5`, we get `U.image faceVerts = Wheel`!
  have hImg_eq : U.image (faceVerts M.toCombMap) = Wheel := by
    refine Finset.eq_of_subset_of_card_le hU_in_Wheel ?_
    have hinj : Set.InjOn (faceVerts M.toCombMap) U := fun _ _ _ _ h =>
      triFace_verts_inj hconn hS hmin2 htri hV4 h
    rw [Finset.card_image_of_injOn hinj, hU_card5]
    exact Finset.card_image_le
  -- Extract the two wheel faces `f_px = {z, wV 1, wV 2}` and `f_xy = {z, wV 2, wV 3}` in `U`!
  have hfs1 : finSuccMod (by decide : 0 < 5) 1 = 2 := by decide
  have hfs2 : finSuccMod (by decide : 0 < 5) 2 = 3 := by decide
  have hmem_px : ({z, wV 1, wV 2} : Finset M.Vertex) ∈ U.image (faceVerts M.toCombMap) := by
    rw [hImg_eq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [hfs1]⟩
  have hmem_xy : ({z, wV 2, wV 3} : Finset M.Vertex) ∈ U.image (faceVerts M.toCombMap) := by
    rw [hImg_eq]; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by rw [hfs2]⟩
  obtain ⟨f_px, _, hf_px⟩ := Finset.mem_image.mp hmem_px
  obtain ⟨f_xy, _, hf_xy⟩ := Finset.mem_image.mp hmem_xy
  -- Show `z ∉ S` (since `z` is adjacent to `wV 1`, which is adjacent to `wV 0 ∈ S`, so `dist(wV 0, z) ≤ 2 < 5`)!
  have hz_adj_p : UndirAdj M.toCombMap z (wV 1) := by
    obtain ⟨d₀, rfl⟩ := faceOf_surjective M.toCombMap f_px
    obtain ⟨hfvd, _, _, _, _⟩ := triFace_verts_eq hS hmin2 htri d₀
    obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin2 htri d₀
    have hz_m : z ∈ ({M.vertOf d₀, M.vertOf (M.φ d₀), M.vertOf (M.φ (M.φ d₀))} : Finset M.Vertex) :=
      hfvd ▸ hf_px ▸ by simp
    have hp_m : wV 1 ∈ ({M.vertOf d₀, M.vertOf (M.φ d₀), M.vertOf (M.φ (M.φ d₀))} : Finset M.Vertex) :=
      hfvd ▸ hf_px ▸ by simp
    have hzp_ne : z ≠ wV 1 := fun h => hz_notB (h ▸ Finset.mem_image_of_mem wV (Finset.mem_univ 1))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_m hp_m
    have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M.toCombMap d₀).symm
    have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M.toCombMap (M.φ d₀)).symm
    have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
    rcases hz_m with h1 | h1 | h1 <;> rcases hp_m with h2 | h2 | h2
    · exact (hzp_ne (h1.trans h2.symm)).elim
    · exact ⟨d₀, h1.symm, hα0.trans h2.symm⟩
    · exact undirAdj_symm ⟨M.φ (M.φ d₀), h2.symm, hα2.trans h1.symm⟩
    · exact undirAdj_symm ⟨d₀, h2.symm, hα0.trans h1.symm⟩
    · exact (hzp_ne (h1.trans h2.symm)).elim
    · exact ⟨M.φ d₀, h1.symm, hα1.trans h2.symm⟩
    · exact ⟨M.φ (M.φ d₀), h1.symm, hα2.trans h2.symm⟩
    · exact undirAdj_symm ⟨M.φ d₀, h2.symm, hα1.trans h1.symm⟩
    · exact (hzp_ne (h1.trans h2.symm)).elim
  have hzO : z ∉ S := by
    intro hzS
    have hne : wV 0 ≠ z := fun h => hz_notB (h ▸ Finset.mem_image_of_mem wV (Finset.mem_univ 0))
    refine hdist5 (wV 0) hvS z hzS hne 2 (by decide) ⟨fun j => if j = 0 then wV 0 else if j = 1 then wV 1 else z, rfl, rfl, ?_⟩
    intro j hj
    interval_cases j
    · exact dirArc_to_undirAdj hvp
    · exact undirAdj_symm hz_adj_p
  -- Both `f_px` and `f_xy` avoid `S`, hence are cyclic!
  have hcyc_px : 3 ∣ faceLoad M f_px := by
    by_contra hnd
    obtain ⟨m, hmS, hinc⟩ := hcov f_px hnd
    have hm : m ∈ ({z, wV 1, wV 2} : Finset M.Vertex) := hf_px ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  have hcyc_xy : 3 ∣ faceLoad M f_xy := by
    by_contra hnd
    obtain ⟨m, hmS, hinc⟩ := hcov f_xy hnd
    have hm : m ∈ ({z, wV 2, wV 3} : Finset M.Vertex) := hf_xy ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  -- Shared edge `z-x`: `f_px` has `p → x` so cyclic forces `x → z` (Wait: `z` and `x` are adjacent in `f_px`,
  -- and `f_px` cyclic with `p → x` forces `x → z` and `z → p`! Meanwhile `f_xy` cyclic with `x → y` forces `z → x`!).
  have hz_ne1 : z ≠ wV 1 := fun h => hz_notB (h ▸ Finset.mem_image_of_mem wV (Finset.mem_univ 1))
  have hz_ne2 : z ≠ wV 2 := fun h => hz_notB (h ▸ Finset.mem_image_of_mem wV (Finset.mem_univ 2))
  have hz_ne3 : z ≠ wV 3 := fun h => hz_notB (h ▸ Finset.mem_image_of_mem wV (Finset.mem_univ 3))
  have h12 : wV 1 ≠ wV 2 := hPoly.1.ne (by decide)
  have h23 : wV 2 ≠ wV 3 := hPoly.1.ne (by decide)
  have hz_adj_x : UndirAdj M.toCombMap z (wV 2) := by
    obtain ⟨d₀, rfl⟩ := faceOf_surjective M.toCombMap f_px
    obtain ⟨hfvd, _, _, _, _⟩ := triFace_verts_eq hS hmin2 htri d₀
    obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin2 htri d₀
    have hz_m : z ∈ ({M.vertOf d₀, M.vertOf (M.φ d₀), M.vertOf (M.φ (M.φ d₀))} : Finset M.Vertex) :=
      hfvd ▸ hf_px ▸ by simp
    have hx_m : wV 2 ∈ ({M.vertOf d₀, M.vertOf (M.φ d₀), M.vertOf (M.φ (M.φ d₀))} : Finset M.Vertex) :=
      hfvd ▸ hf_px ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_m hx_m
    have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M.toCombMap d₀).symm
    have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M.toCombMap (M.φ d₀)).symm
    have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
    rcases hz_m with h1 | h1 | h1 <;> rcases hx_m with h2 | h2 | h2
    · exact (hz_ne2 (h1.trans h2.symm)).elim
    · exact ⟨d₀, h1.symm, hα0.trans h2.symm⟩
    · exact undirAdj_symm ⟨M.φ (M.φ d₀), h2.symm, hα2.trans h1.symm⟩
    · exact undirAdj_symm ⟨d₀, h2.symm, hα0.trans h1.symm⟩
    · exact (hz_ne2 (h1.trans h2.symm)).elim
    · exact ⟨M.φ d₀, h1.symm, hα1.trans h2.symm⟩
    · exact ⟨M.φ (M.φ d₀), h1.symm, hα2.trans h2.symm⟩
    · exact undirAdj_symm ⟨M.φ d₀, h2.symm, hα1.trans h1.symm⟩
    · exact (hz_ne2 (h1.trans h2.symm)).elim
  rcases dirArc_or_of_undirAdj hz_adj_x with hzx | hxz
  · exact (triFace_cyclic_arc_rules hS hmin2 htri hcyc_px hz_ne1.symm h12 hz_ne2
      (by rw [hf_px]; ext u; simp; tauto)).1 ⟨hpx, hzx⟩
  · exact (triFace_cyclic_arc_rules hS hmin2 htri hcyc_xy hz_ne3 hz_ne2 h23.symm
      (by rw [hf_xy]; ext u; simp; tauto)).2.1 ⟨hxz, hxy⟩

/-- **Chorded Pentagon Empty-Side Lemma (`chorded_pentagon_empty_side`):**
In a connected simple planar map with `NoSeparatingShortCycle M`, if a 5-cycle shore `U` has a
chord between two non-consecutive vertices of `wV` AND `Uᶜ` has at least one interior vertex, then
`U` has NO interior vertices (`intVerts M U (univ.image wV) = ∅`)!
(Proved cleanly by `ZMod 2` face constancy `g = 1_{U₃} + 1_{U₄} + 1_U`!) -/
theorem chorded_pentagon_empty_side {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hno4 : NoSeparatingShortCycle M.toCombMap)
    {wV : Fin 5 → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 5) wV U)
    {ci cj : Fin 5} (hcij : ci ≠ cj)
    (hc1 : finSuccMod (by decide : 0 < 5) ci ≠ cj)
    (hc2 : finSuccMod (by decide : 0 < 5) cj ≠ ci)
    (hchord : UndirAdj M.toCombMap (wV ci) (wV cj))
    (hout : (intVerts M.toCombMap Uᶜ (Finset.univ.image wV)).Nonempty) :
    intVerts M.toCombMap U (Finset.univ.image wV) = ∅ := by
  -- Helper: turn any `UndirAdj M u v` into a single signed step `(e, dir)` from `u` to `v`.
  have hstep_of_adj : ∀ {u v : M.Vertex}, UndirAdj M.toCombMap u v →
      ∃ s : M.FwdDarts × Bool, stepSrc M.src M.tgt s = u ∧ stepDst M.src M.tgt s = v := by
    intro u v h
    rcases (undirAdj_iff_fwdDarts M u v).mp h with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(e, false), h1, h2⟩
    · exact ⟨(e, true), h2, h1⟩
  -- Build a `Fin 5`-rotated index so the chord connects `0` to `2` (splitting into 3-cycle `0-1-2` and 4-cycle `0-2-3-4`)!
  have hrot : ∃ a : Fin 5, UndirAdj M.toCombMap (wV a) (wV ⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩) := by
    have hidx : ∀ u v : Fin 5, u ≠ v →
        finSuccMod (by decide : 0 < 5) u ≠ v →
        finSuccMod (by decide : 0 < 5) v ≠ u →
        ∃ a : Fin 5,
          (a = u ∧ (⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = v) ∨
          (a = v ∧ (⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = u) := by decide
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hidx ci cj hcij hc1 hc2
    · exact ⟨a, hchord⟩
    · exact ⟨a, undirAdj_symm hchord⟩
  obtain ⟨a, hadj02⟩ := hrot
  let q : Fin 5 → M.Vertex := fun k => wV ⟨(a.1 + k.1) % 5, Nat.mod_lt _ (by decide)⟩
  have hq_inj : Function.Injective q := fun i j h => by
    have h1 : (a.1 + i.1) % 5 = (a.1 + j.1) % 5 := congrArg Fin.val (hPoly.1 h)
    exact Fin.ext (by omega)
  have hq_img : Finset.univ.image q = Finset.univ.image wV := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨(k.1 + 5 - a.1) % 5, Nat.mod_lt _ (by decide)⟩,
        congrArg wV (Fin.ext (by dsimp only; omega))⟩
  have hq_edge : ∀ k : Fin 5, UndirAdj M.toCombMap (q k) (q (finSuccMod (by decide : 0 < 5) k)) := by
    intro k
    let idx : Fin 5 := ⟨(a.1 + k.1) % 5, Nat.mod_lt _ (by decide)⟩
    have hsucc : finSuccMod (by decide : 0 < 5) idx =
        ⟨(a.1 + (finSuccMod (by decide : 0 < 5) k).1) % 5, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext; simp only [idx, finSuccMod]; omega
    obtain ⟨d, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 idx
    · exact ⟨d, h1, h2.trans (congrArg wV hsucc)⟩
    · exact undirAdj_symm ⟨d, h1.trans (congrArg wV hsucc), h2⟩
  have hq_02 : UndirAdj M.toCombMap (q 0) (q 2) := by
    have ha0 : q 0 = wV a := congrArg wV (Fin.ext (by simp only [Fin.val_zero, add_zero, Nat.mod_eq_of_lt a.2]))
    have ha2 : q 2 = wV ⟨(a.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := rfl
    rw [ha0, ha2]; exact hadj02
  have hfs0 : finSuccMod (by decide : 0 < 5) 0 = 1 := by decide
  have hfs1 : finSuccMod (by decide : 0 < 5) 1 = 2 := by decide
  have hfs2 : finSuccMod (by decide : 0 < 5) 2 = 3 := by decide
  have hfs3 : finSuccMod (by decide : 0 < 5) 3 = 4 := by decide
  have hfs4 : finSuccMod (by decide : 0 < 5) 4 = 0 := by decide
  -- Obtain signed steps for the 5 boundary edges `s01, s12, s23, s34, s40` and chord `s20` (`q 2 → q 0`)!
  obtain ⟨s01, hs01_s, hs01_t⟩ := hstep_of_adj (hfs0 ▸ hq_edge 0)
  obtain ⟨s12, hs12_s, hs12_t⟩ := hstep_of_adj (hfs1 ▸ hq_edge 1)
  obtain ⟨s23, hs23_s, hs23_t⟩ := hstep_of_adj (hfs2 ▸ hq_edge 2)
  obtain ⟨s34, hs34_s, hs34_t⟩ := hstep_of_adj (hfs3 ▸ hq_edge 3)
  obtain ⟨s40, hs40_s, hs40_t⟩ := hstep_of_adj (hfs4 ▸ hq_edge 4)
  obtain ⟨s20, hs20_s, hs20_t⟩ := hstep_of_adj (undirAdj_symm hq_02)
  let s02 : M.FwdDarts × Bool := (s20.1, !s20.2)
  have hs02_s : stepSrc M.src M.tgt s02 = q 0 := by cases h : s20.2 <;> simp [s02, stepSrc, stepDst, h] at hs20_t ⊢ <;> exact hs20_t
  have hs02_t : stepDst M.src M.tgt s02 = q 2 := by cases h : s20.2 <;> simp [s02, stepSrc, stepDst, h] at hs20_s ⊢ <;> exact hs20_s
  -- Helper: distinct unordered vertex pairs give distinct `FwdDarts` (by simplicity)!
  have hedge_ne : ∀ {x y : M.FwdDarts × Bool} {u₁ v₁ u₂ v₂ : M.Vertex},
      stepSrc M.src M.tgt x = u₁ → stepDst M.src M.tgt x = v₁ →
      stepSrc M.src M.tgt y = u₂ → stepDst M.src M.tgt y = v₂ →
      ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) → x.1 ≠ y.1 := by
    intro x y u₁ v₁ u₂ v₂ h1 h2 h3 h4 hne heq
    apply hne
    cases hx : x.2 <;> cases hy : y.2 <;> simp only [stepSrc, stepDst, hx, hy, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
    · exact Or.inl ⟨h1.symm.trans (heq ▸ h3), h2.symm.trans (heq ▸ h4)⟩
    · exact Or.inr ⟨h1.symm.trans (heq ▸ h4), h2.symm.trans (heq ▸ h3)⟩
    · exact Or.inr ⟨h1.symm.trans (heq ▸ h4), h2.symm.trans (heq ▸ h3)⟩
    · exact Or.inl ⟨h1.symm.trans (heq ▸ h3), h2.symm.trans (heq ▸ h4)⟩
  have hq_pair_ne : ∀ i j k l : Fin 5, ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
      ¬ ((q i = q k ∧ q j = q l) ∨ (q i = q l ∧ q j = q k)) := fun i j k l h hq =>
    h (hq.imp (fun ⟨h1, h2⟩ => ⟨hq_inj h1, hq_inj h2⟩) (fun ⟨h1, h2⟩ => ⟨hq_inj h1, hq_inj h2⟩))
  -- Build simple 3-circuit `w₃ = [s01, s12, s20]` and simple 4-circuit `w₄ = [s02, s23, s34, s40]`!
  let w₃ : List (M.FwdDarts × Bool) := [s01, s12, s20]
  let w₄ : List (M.FwdDarts × Bool) := [s02, s23, s34, s40]
  have hsc₃ : IsSimpleCircuit M.src M.tgt (q 0) w₃ := by
    refine ⟨by simp [w₃], ⟨hs01_s, hs01_t ▸ ⟨hs12_s, hs12_t ▸ ⟨hs20_s, hs20_t⟩⟩⟩, ?_, ?_⟩
    · simp only [w₃, List.map_cons, List.map_nil, hs01_s, hs12_s, hs20_s, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hq_inj.ne (by decide), hq_inj.ne (by decide)⟩, hq_inj.ne (by decide)⟩
    · simp only [w₃, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hedge_ne hs01_s hs01_t hs12_s hs12_t (hq_pair_ne 0 1 1 2 (by decide)),
        hedge_ne hs01_s hs01_t hs20_s hs20_t (hq_pair_ne 0 1 2 0 (by decide))⟩,
        hedge_ne hs12_s hs12_t hs20_s hs20_t (hq_pair_ne 1 2 2 0 (by decide))⟩
  have hsc₄ : IsSimpleCircuit M.src M.tgt (q 0) w₄ := by
    refine ⟨by simp [w₄], ⟨hs02_s, hs02_t ▸ ⟨hs23_s, hs23_t ▸ ⟨hs34_s, hs34_t ▸ ⟨hs40_s, hs40_t⟩⟩⟩⟩, ?_, ?_⟩
    · simp only [w₄, List.map_cons, List.map_nil, hs02_s, hs23_s, hs34_s, hs40_s, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hq_inj.ne (by decide), hq_inj.ne (by decide), hq_inj.ne (by decide)⟩,
        ⟨hq_inj.ne (by decide), hq_inj.ne (by decide)⟩, hq_inj.ne (by decide)⟩
    · simp only [w₄, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hedge_ne hs02_s hs02_t hs23_s hs23_t (hq_pair_ne 0 2 2 3 (by decide)),
        hedge_ne hs02_s hs02_t hs34_s hs34_t (hq_pair_ne 0 2 3 4 (by decide)),
        hedge_ne hs02_s hs02_t hs40_s hs40_t (hq_pair_ne 0 2 4 0 (by decide))⟩,
        ⟨hedge_ne hs23_s hs23_t hs34_s hs34_t (hq_pair_ne 2 3 3 4 (by decide)),
         hedge_ne hs23_s hs23_t hs40_s hs40_t (hq_pair_ne 2 3 4 0 (by decide))⟩,
        hedge_ne hs34_s hs34_t hs40_s hs40_t (hq_pair_ne 3 4 4 0 (by decide))⟩
  obtain ⟨U₃, _, _, hmf₃, hmt₃, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc₃
  obtain ⟨U₄, _, _, hmf₄, hmt₄, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc₄
  -- Characterize `e` crossing `U₃`, `U₄`, and `U` in terms of `e ∈ {s01.1, s12.1, s23.1, s34.1, s40.1, s20.1}`!
  have hcross_U₃ : ∀ e : M.FwdDarts,
      (M.faceOf e.1 ∈ U₃ ↔ M.faceOf (M.α e.1) ∉ U₃) ↔ e ∈ ({s01.1, s12.1, s20.1} : Finset M.FwdDarts) := by
    intro e
    have h1 := hmf₃ e; have h2 := hmt₃ e
    simp only [w₃, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    constructor
    · intro hiff
      by_cases hf : M.faceOf e.1 ∈ U₃
      · rcases h1.mpr ⟨hf, hiff.mp hf⟩ with h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (Or.inl (congrArg Prod.fst h))
        · exact Or.inr (Or.inr (congrArg Prod.fst h))
      · rcases h2.mpr ⟨hf, not_not.mp (mt hiff.mpr hf)⟩ with h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (Or.inl (congrArg Prod.fst h))
        · exact Or.inr (Or.inr (congrArg Prod.fst h))
    · rintro (rfl | rfl | rfl)
      · cases hb : s01.2
        · have ⟨a, b⟩ := h1.mp (Or.inl (Prod.ext rfl hb.symm)); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inl (Prod.ext rfl hb.symm)); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
      · cases hb : s12.2
        · have ⟨a, b⟩ := h1.mp (Or.inr (Or.inl (Prod.ext rfl hb.symm))); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inr (Or.inl (Prod.ext rfl hb.symm))); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
      · cases hb : s20.2
        · have ⟨a, b⟩ := h1.mp (Or.inr (Or.inr (Prod.ext rfl hb.symm))); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inr (Or.inr (Prod.ext rfl hb.symm))); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
  have hcross_U₄ : ∀ e : M.FwdDarts,
      (M.faceOf e.1 ∈ U₄ ↔ M.faceOf (M.α e.1) ∉ U₄) ↔ e ∈ ({s20.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
    intro e
    have h1 := hmf₄ e; have h2 := hmt₄ e
    simp only [w₄, s02, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    constructor
    · intro hiff
      by_cases hf : M.faceOf e.1 ∈ U₄
      · rcases h1.mpr ⟨hf, hiff.mp hf⟩ with h | h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (Or.inl (congrArg Prod.fst h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))
      · rcases h2.mpr ⟨hf, not_not.mp (mt hiff.mpr hf)⟩ with h | h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (Or.inl (congrArg Prod.fst h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))
    · rintro (rfl | rfl | rfl | rfl)
      · cases hb : !s20.2
        · have ⟨a, b⟩ := h1.mp (Or.inl (Prod.ext rfl hb.symm)); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inl (Prod.ext rfl hb.symm)); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
      · cases hb : s23.2
        · have ⟨a, b⟩ := h1.mp (Or.inr (Or.inl (Prod.ext rfl hb.symm))); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inr (Or.inl (Prod.ext rfl hb.symm))); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
      · cases hb : s34.2
        · have ⟨a, b⟩ := h1.mp (Or.inr (Or.inr (Or.inl (Prod.ext rfl hb.symm)))); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inr (Or.inr (Or.inl (Prod.ext rfl hb.symm)))); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
      · cases hb : s40.2
        · have ⟨a, b⟩ := h1.mp (Or.inr (Or.inr (Or.inr (Prod.ext rfl hb.symm)))); exact ⟨fun _ => b, fun _ => a⟩
        · have ⟨a, b⟩ := h2.mp (Or.inr (Or.inr (Or.inr (Prod.ext rfl hb.symm)))); exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
  have hcross_U : ∀ e : M.FwdDarts,
      (M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∉ U) ↔ e ∈ ({s01.1, s12.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
    intro e
    -- Every `s_{k,k+1}.1` uniquely represents the boundary edge `{q k, q (k+1)}` of `U` by `M.IsSimpleMap`!
    have huniq_e : ∀ (x : M.FwdDarts) (k : Fin 5),
        ((M.src x = q k ∧ M.tgt x = q (finSuccMod (by decide : 0 < 5) k)) ∨
         (M.src x = q (finSuccMod (by decide : 0 < 5) k) ∧ M.tgt x = q k)) →
        (M.faceOf x.1 ∈ U ↔ M.faceOf (M.α x.1) ∉ U) := by
      intro x k hxk
      let idx : Fin 5 := ⟨(a.1 + k.1) % 5, by omega⟩
      have hsucc : finSuccMod (by decide : 0 < 5) idx = ⟨(a.1 + (finSuccMod (by decide : 0 < 5) k).1) % 5, by omega⟩ := by
        apply Fin.ext; simp only [idx, finSuccMod]; omega
      obtain ⟨d, hdcut, hdk⟩ := hPoly.2.2.2 idx
      have hdk' : (M.vertOf d = q k ∧ M.vertOf (M.α d) = q (finSuccMod (by decide : 0 < 5) k)) ∨
          (M.vertOf d = q (finSuccMod (by decide : 0 < 5) k) ∧ M.vertOf (M.α d) = q k) := by
        simpa [q, idx, hsucc] using hdk
      have heq_d : d = x.1 ∨ d = M.α x.1 := by
        rcases hdk' with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hxk with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact Or.inl (hS.2 d x.1 (p1.trans r1.symm) (p2.trans r2.symm))
        · exact Or.inr (hS.2 d (M.α x.1) (p1.trans r2.symm) (by simpa [OrientedCombMap.src, M.α_invol] using p2.trans r1.symm))
        · exact Or.inr (hS.2 d (M.α x.1) (p1.trans r2.symm) (by simpa [OrientedCombMap.src, M.α_invol] using p2.trans r1.symm))
        · exact Or.inl (hS.2 d x.1 (p1.trans r1.symm) (p2.trans r2.symm))
      rcases (Finset.mem_filter.mp hdcut).2 with ⟨h1, h2⟩
      rcases heq_d with rfl | hα
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [hα] at h1 h2; rw [M.α_invol] at h2
        exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
    have hstep_ends : ∀ (s : M.FwdDarts × Bool) (u v : M.Vertex),
        stepSrc M.src M.tgt s = u → stepDst M.src M.tgt s = v →
        (M.src s.1 = u ∧ M.tgt s.1 = v) ∨ (M.src s.1 = v ∧ M.tgt s.1 = u) := fun s u v h1 h2 => by
      cases hb : s.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    constructor
    · intro hiff
      have hcut_ex : ∃ d : D, (d = e.1 ∨ d = M.α e.1) ∧ d ∈ undirCutDarts M.toCombMap U := by
        by_cases hf : M.faceOf e.1 ∈ U
        · exact ⟨e.1, Or.inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hiff.mp hf⟩⟩
        · exact ⟨M.α e.1, Or.inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_not.mp (mt hiff.mpr hf), by simpa [M.α_invol] using hf⟩⟩
      obtain ⟨d, hd_or, hdcut⟩ := hcut_ex
      obtain ⟨idx, hidx⟩ := hPoly.2.2.1 d hdcut
      let k : Fin 5 := ⟨(idx.1 + 5 - a.1) % 5, by omega⟩
      have hq_k : q k = wV idx := congrArg wV (Fin.ext (by simp [k]; omega))
      have hq_k1 : q (finSuccMod (by decide : 0 < 5) k) = wV (finSuccMod (by decide : 0 < 5) idx) :=
        congrArg wV (Fin.ext (by simp [k, finSuccMod]; omega))
      have hde_match : ∀ s : M.FwdDarts × Bool,
          stepSrc M.src M.tgt s = q k → stepDst M.src M.tgt s = q (finSuccMod (by decide : 0 < 5) k) →
          e = s.1 := by
        intro s hs1 hs2
        have he_ends : (M.src e = q k ∧ M.tgt e = q (finSuccMod (by decide : 0 < 5) k)) ∨
            (M.src e = q (finSuccMod (by decide : 0 < 5) k) ∧ M.tgt e = q k) := by
          rcases hidx with ⟨p1, p2⟩ | ⟨p1, p2⟩
          · rw [← hq_k] at p1; rw [← hq_k1] at p2
            rcases hd_or with rfl | hα
            · exact Or.inl ⟨p1, p2⟩
            · rw [hα, M.α_invol] at p2; rw [hα] at p1; exact Or.inr ⟨p2, p1⟩
          · rw [← hq_k1] at p1; rw [← hq_k] at p2
            rcases hd_or with rfl | hα
            · exact Or.inr ⟨p1, p2⟩
            · rw [hα, M.α_invol] at p2; rw [hα] at p1; exact Or.inl ⟨p2, p1⟩
        have hs_ends := hstep_ends s _ _ hs1 hs2
        have hfwd_eq : ∀ (e₁ e₂ : M.FwdDarts),
            (M.src e₁ = M.src e₂ ∧ M.tgt e₁ = M.tgt e₂) ∨
            (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂) → e₁ = e₂ := by
          rintro e₁ e₂ (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Subtype.ext (hS.2 e₁.1 e₂.1 h1 h2)
          · exact (dirArc_asym_of_simple hS ⟨e₁, h1, h2⟩ ⟨e₂, rfl, rfl⟩).elim
        rcases he_ends with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hs_ends with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hfwd_eq e s.1 (Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩)
        · exact hfwd_eq e s.1 (Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩)
        · exact hfwd_eq e s.1 (Or.inr ⟨a1.trans b2.symm, a2.trans b1.symm⟩)
        · exact hfwd_eq e s.1 (Or.inl ⟨a1.trans b1.symm, a2.trans b2.symm⟩)
      have hk5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      rcases hk5 k with hk | hk | hk | hk | hk
      · have heq := hde_match s01 (by rw [hk]; exact hs01_s) (by rw [hk, hfs0]; exact hs01_t)
        rw [heq]; simp
      · have heq := hde_match s12 (by rw [hk]; exact hs12_s) (by rw [hk, hfs1]; exact hs12_t)
        rw [heq]; simp
      · have heq := hde_match s23 (by rw [hk]; exact hs23_s) (by rw [hk, hfs2]; exact hs23_t)
        rw [heq]; simp
      · have heq := hde_match s34 (by rw [hk]; exact hs34_s) (by rw [hk, hfs3]; exact hs34_t)
        rw [heq]; simp
      · have heq := hde_match s40 (by rw [hk]; exact hs40_s) (by rw [hk, hfs4]; exact hs40_t)
        rw [heq]; simp
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact huniq_e s01.1 0 (hstep_ends s01 _ _ hs01_s (hfs0 ▸ hs01_t))
      · exact huniq_e s12.1 1 (hstep_ends s12 _ _ hs12_s (hfs1 ▸ hs12_t))
      · exact huniq_e s23.1 2 (hstep_ends s23 _ _ hs23_s (hfs2 ▸ hs23_t))
      · exact huniq_e s34.1 3 (hstep_ends s34 _ _ hs34_s (hfs3 ▸ hs34_t))
      · exact huniq_e s40.1 4 (hstep_ends s40 _ _ hs40_s (hfs4 ▸ hs40_t))
  -- Key `ZMod 2` global constancy: `g(f) := 1_{U₃}(f) + 1_{U₄}(f) + 1_U(f)` is constant across EVERY edge!
  let g : M.Face → ZMod 2 := fun f =>
    (if f ∈ U₃ then 1 else 0) + (if f ∈ U₄ then 1 else 0) + (if f ∈ U then 1 else 0)
  have hne_s20_bd : s20.1 ∉ ({s01.1, s12.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hedge_ne hs20_s hs20_t hs01_s hs01_t (hq_pair_ne 2 0 0 1 (by decide)),
      hedge_ne hs20_s hs20_t hs12_s hs12_t (hq_pair_ne 2 0 1 2 (by decide)),
      hedge_ne hs20_s hs20_t hs23_s hs23_t (hq_pair_ne 2 0 2 3 (by decide)),
      hedge_ne hs20_s hs20_t hs34_s hs34_t (hq_pair_ne 2 0 3 4 (by decide)),
      hedge_ne hs20_s hs20_t hs40_s hs40_t (hq_pair_ne 2 0 4 0 (by decide))⟩
  have hdisj_34 : ∀ e : M.FwdDarts,
      ¬ (e ∈ ({s01.1, s12.1} : Finset M.FwdDarts) ∧ e ∈ ({s23.1, s34.1, s40.1} : Finset M.FwdDarts)) := by
    rintro e ⟨h1, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h
    · exact hedge_ne hs01_s hs01_t hs23_s hs23_t (hq_pair_ne 0 1 2 3 (by decide)) h
    · exact hedge_ne hs01_s hs01_t hs34_s hs34_t (hq_pair_ne 0 1 3 4 (by decide)) h
    · exact hedge_ne hs01_s hs01_t hs40_s hs40_t (hq_pair_ne 0 1 4 0 (by decide)) h
    · exact hedge_ne hs12_s hs12_t hs23_s hs23_t (hq_pair_ne 1 2 2 3 (by decide)) h
    · exact hedge_ne hs12_s hs12_t hs34_s hs34_t (hq_pair_ne 1 2 3 4 (by decide)) h
    · exact hedge_ne hs12_s hs12_t hs40_s hs40_t (hq_pair_ne 1 2 4 0 (by decide)) h
  have hg_edge : ∀ e : M.FwdDarts, g (M.faceOf e.1) = g (M.faceOf (M.α e.1)) := by
    intro e
    have hflip : ∀ (F : Finset M.Face),
        ((if M.faceOf e.1 ∈ F then (1 : ZMod 2) else 0) + (if M.faceOf (M.α e.1) ∈ F then (1 : ZMod 2) else 0)) =
        if (M.faceOf e.1 ∈ F ↔ M.faceOf (M.α e.1) ∉ F) then 1 else 0 := fun F => by
      by_cases a : M.faceOf e.1 ∈ F <;> by_cases b : M.faceOf (M.α e.1) ∈ F
      · simp [a, b]; decide
      · simp [a, b]
      · simp [a, b]
      · simp [a, b]
    have hdiff0 : g (M.faceOf e.1) + g (M.faceOf (M.α e.1)) = 0 := by
      dsimp only [g]
      have hrearr :
          ((if M.faceOf e.1 ∈ U₃ then (1 : ZMod 2) else 0) + (if M.faceOf e.1 ∈ U₄ then 1 else 0) + (if M.faceOf e.1 ∈ U then 1 else 0)) +
          ((if M.faceOf (M.α e.1) ∈ U₃ then 1 else 0) + (if M.faceOf (M.α e.1) ∈ U₄ then 1 else 0) + (if M.faceOf (M.α e.1) ∈ U then 1 else 0)) =
          ((if M.faceOf e.1 ∈ U₃ then 1 else 0) + (if M.faceOf (M.α e.1) ∈ U₃ then 1 else 0)) +
          ((if M.faceOf e.1 ∈ U₄ then 1 else 0) + (if M.faceOf (M.α e.1) ∈ U₄ then 1 else 0)) +
          ((if M.faceOf e.1 ∈ U then 1 else 0) + (if M.faceOf (M.α e.1) ∈ U then 1 else 0)) := by ring
      rw [hrearr, hflip U₃, hflip U₄, hflip U]
      by_cases h0 : e = s20.1
      · subst h0
        have c3 : M.faceOf s20.1.1 ∈ U₃ ↔ M.faceOf (M.α s20.1.1) ∉ U₃ := (hcross_U₃ s20.1).mpr (by simp)
        have c4 : M.faceOf s20.1.1 ∈ U₄ ↔ M.faceOf (M.α s20.1.1) ∉ U₄ := (hcross_U₄ s20.1).mpr (by simp)
        have cU : ¬ (M.faceOf s20.1.1 ∈ U ↔ M.faceOf (M.α s20.1.1) ∉ U) := mt (hcross_U s20.1).mp hne_s20_bd
        simp only [c3, c4, cU, ↓reduceIte]; decide
      · by_cases hA : e ∈ ({s01.1, s12.1} : Finset M.FwdDarts)
        · have hnotB : e ∉ ({s23.1, s34.1, s40.1} : Finset M.FwdDarts) := fun hB => hdisj_34 e ⟨hA, hB⟩
          have hmem3 : e ∈ ({s01.1, s12.1, s20.1} : Finset M.FwdDarts) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA ⊢; tauto
          have hnot4 : e ∉ ({s20.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotB ⊢; exact ⟨h0, hnotB⟩
          have hmemU : e ∈ ({s01.1, s12.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA ⊢; tauto
          have c3 : M.faceOf e.1 ∈ U₃ ↔ M.faceOf (M.α e.1) ∉ U₃ := (hcross_U₃ e).mpr hmem3
          have c4 : ¬ (M.faceOf e.1 ∈ U₄ ↔ M.faceOf (M.α e.1) ∉ U₄) := mt (hcross_U₄ e).mp hnot4
          have cU : M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∉ U := (hcross_U e).mpr hmemU
          simp only [c3, c4, cU, ↓reduceIte]; decide
        · by_cases hB : e ∈ ({s23.1, s34.1, s40.1} : Finset M.FwdDarts)
          · have hnot3 : e ∉ ({s01.1, s12.1, s20.1} : Finset M.FwdDarts) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA ⊢; exact ⟨hA.1, hA.2, h0⟩
            have hmem4 : e ∈ ({s20.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := Finset.mem_insert_of_mem hB
            have hmemU : e ∈ ({s01.1, s12.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB)
            have c3 : ¬ (M.faceOf e.1 ∈ U₃ ↔ M.faceOf (M.α e.1) ∉ U₃) := mt (hcross_U₃ e).mp hnot3
            have c4 : M.faceOf e.1 ∈ U₄ ↔ M.faceOf (M.α e.1) ∉ U₄ := (hcross_U₄ e).mpr hmem4
            have cU : M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∉ U := (hcross_U e).mpr hmemU
            simp only [c3, c4, cU, ↓reduceIte]; decide
          · have hnot3 : e ∉ ({s01.1, s12.1, s20.1} : Finset M.FwdDarts) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA ⊢; exact ⟨hA.1, hA.2, h0⟩
            have hnot4 : e ∉ ({s20.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB ⊢; exact ⟨h0, hB⟩
            have hnotU : e ∉ ({s01.1, s12.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA hB ⊢; exact ⟨hA.1, hA.2, hB⟩
            have c3 : ¬ (M.faceOf e.1 ∈ U₃ ↔ M.faceOf (M.α e.1) ∉ U₃) := mt (hcross_U₃ e).mp hnot3
            have c4 : ¬ (M.faceOf e.1 ∈ U₄ ↔ M.faceOf (M.α e.1) ∉ U₄) := mt (hcross_U₄ e).mp hnot4
            have cU : ¬ (M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∉ U) := mt (hcross_U e).mp hnotU
            simp only [c3, c4, cU, ↓reduceIte]; decide
    have hneg : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact hneg _ _ hdiff0
  have hg_const := face_fn_const_of_connected M hconn g hg_edge
  -- Now assume for contradiction `∃ z ∈ intVerts M U (univ.image wV)` and evaluate `g` at `z` vs `u_out`!
  by_contra hne_emp
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
  obtain ⟨u_out, hu_out⟩ := hout
  have hz_notB : z ∉ Finset.univ.image wV := (Finset.mem_filter.mp hz).2.1
  have hu_notB : u_out ∉ Finset.univ.image wV := (Finset.mem_filter.mp hu_out).2.1
  obtain ⟨fz, hfz_inc⟩ := exists_faceIncident_of_vert M.toCombMap z
  obtain ⟨fu, hfu_inc⟩ := exists_faceIncident_of_vert M.toCombMap u_out
  have hfzU : fz ∈ U := (Finset.mem_filter.mp hz).2.2 fz hfz_inc
  have hfuU : fu ∉ U := Finset.mem_compl.mp ((Finset.mem_filter.mp hu_out).2.2 fu hfu_inc)
  -- `U₃` is supported on `B₃ = {q 0, q 1, q 2}` (card ≤ 3 ≤ 4) and `U₄` on `B₄ = {q 0, q 2, q 3, q 4}` (card ≤ 4).
  let B₃ : Finset M.Vertex := {q 0, q 1, q 2}
  let B₄ : Finset M.Vertex := {q 0, q 2, q 3, q 4}
  have hCS₃ : IsCycleShore M.toCombMap B₃ U₃ := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    have hmem : (∃ e : M.FwdDarts, (e.1 = d ∨ M.α e.1 = d) ∧ e ∈ ({s01.1, s12.1, s20.1} : Finset M.FwdDarts)) := by
      cases hdir : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        have hcr : M.faceOf (M.α d) ∈ U₃ ↔ M.faceOf (M.α (M.α d)) ∉ U₃ := by
          rw [M.α_invol]; exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
        exact ⟨⟨M.α d, hαt⟩, Or.inr (M.α_invol d), (hcross_U₃ ⟨M.α d, hαt⟩).mp hcr⟩
      · exact ⟨⟨d, hdir⟩, Or.inl rfl, (hcross_U₃ ⟨d, hdir⟩).mp ⟨fun _ => h2, fun _ => h1⟩⟩
    obtain ⟨e, hor, he3⟩ := hmem
    have hboth : M.src e ∈ B₃ ∧ M.tgt e ∈ B₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he3
      rcases he3 with rfl | rfl | rfl
      · cases hb : s01.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs01_s hs01_t <;> simp [B₃, hs01_s, hs01_t]
      · cases hb : s12.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs12_s hs12_t <;> simp [B₃, hs12_s, hs12_t]
      · cases hb : s20.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs20_s hs20_t <;> simp [B₃, hs20_s, hs20_t]
    rcases hor with rfl | rfl
    · exact hboth
    · exact ⟨hboth.2, by simpa [OrientedCombMap.src, M.α_invol] using hboth.1⟩
  have hCS₄ : IsCycleShore M.toCombMap B₄ U₄ := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    have hmem : (∃ e : M.FwdDarts, (e.1 = d ∨ M.α e.1 = d) ∧ e ∈ ({s20.1, s23.1, s34.1, s40.1} : Finset M.FwdDarts)) := by
      cases hdir : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        have hcr : M.faceOf (M.α d) ∈ U₄ ↔ M.faceOf (M.α (M.α d)) ∉ U₄ := by
          rw [M.α_invol]; exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
        exact ⟨⟨M.α d, hαt⟩, Or.inr (M.α_invol d), (hcross_U₄ ⟨M.α d, hαt⟩).mp hcr⟩
      · exact ⟨⟨d, hdir⟩, Or.inl rfl, (hcross_U₄ ⟨d, hdir⟩).mp ⟨fun _ => h2, fun _ => h1⟩⟩
    obtain ⟨e, hor, he4⟩ := hmem
    have hboth : M.src e ∈ B₄ ∧ M.tgt e ∈ B₄ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he4
      rcases he4 with rfl | rfl | rfl | rfl
      · cases hb : s20.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs20_s hs20_t <;> simp [B₄, hs20_s, hs20_t]
      · cases hb : s23.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs23_s hs23_t <;> simp [B₄, hs23_s, hs23_t]
      · cases hb : s34.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs34_s hs34_t <;> simp [B₄, hs34_s, hs34_t]
      · cases hb : s40.2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs40_s hs40_t <;> simp [B₄, hs40_s, hs40_t]
    rcases hor with rfl | rfl
    · exact hboth
    · exact ⟨hboth.2, by simpa [OrientedCombMap.src, M.α_invol] using hboth.1⟩
  have hB3_sub : B₃ ⊆ Finset.univ.image wV := by
    rw [← hq_img]; intro x hx; simp only [B₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem q (Finset.mem_univ _)
  have hB4_sub : B₄ ⊆ Finset.univ.image wV := by
    rw [← hq_img]; intro x hx; simp only [B₄, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem q (Finset.mem_univ _)
  have hB3_le4 : B₃.card ≤ 4 := le_trans (Finset.card_le_three (a := q 0) (b := q 1) (c := q 2)) (by decide)
  have hB4_le4 : B₄.card ≤ 4 := by
    calc B₄.card ≤ ({q 2, q 3, q 4} : Finset M.Vertex).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      _ = 4 := rfl
  have hU3_eq : (fz ∈ U₃ ↔ fu ∈ U₃) := by
    rcases hno4 B₃ U₃ hB3_le4 hCS₃ with hemp3 | hemp3c
    · have h1 : fz ∉ U₃ := fun hf => by
        have := (mem_intVerts_iff_exists_face hCS₃ (fun h => hz_notB (hB3_sub h))).mpr ⟨fz, hfz_inc, hf⟩
        rw [hemp3] at this; exact Finset.notMem_empty _ this
      have h2 : fu ∉ U₃ := fun hf => by
        have := (mem_intVerts_iff_exists_face hCS₃ (fun h => hu_notB (hB3_sub h))).mpr ⟨fu, hfu_inc, hf⟩
        rw [hemp3] at this; exact Finset.notMem_empty _ this
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · have h1 : fz ∈ U₃ := by
        by_contra hf
        have := (mem_intVerts_iff_exists_face (isCycleShore_compl hCS₃) (fun h => hz_notB (hB3_sub h))).mpr
          ⟨fz, hfz_inc, Finset.mem_compl.mpr hf⟩
        rw [hemp3c] at this; exact Finset.notMem_empty _ this
      have h2 : fu ∈ U₃ := by
        by_contra hf
        have := (mem_intVerts_iff_exists_face (isCycleShore_compl hCS₃) (fun h => hu_notB (hB3_sub h))).mpr
          ⟨fu, hfu_inc, Finset.mem_compl.mpr hf⟩
        rw [hemp3c] at this; exact Finset.notMem_empty _ this
      exact ⟨fun _ => h2, fun _ => h1⟩
  have hU4_eq : (fz ∈ U₄ ↔ fu ∈ U₄) := by
    rcases hno4 B₄ U₄ hB4_le4 hCS₄ with hemp4 | hemp4c
    · have h1 : fz ∉ U₄ := fun hf => by
        have := (mem_intVerts_iff_exists_face hCS₄ (fun h => hz_notB (hB4_sub h))).mpr ⟨fz, hfz_inc, hf⟩
        rw [hemp4] at this; exact Finset.notMem_empty _ this
      have h2 : fu ∉ U₄ := fun hf => by
        have := (mem_intVerts_iff_exists_face hCS₄ (fun h => hu_notB (hB4_sub h))).mpr ⟨fu, hfu_inc, hf⟩
        rw [hemp4] at this; exact Finset.notMem_empty _ this
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · have h1 : fz ∈ U₄ := by
        by_contra hf
        have := (mem_intVerts_iff_exists_face (isCycleShore_compl hCS₄) (fun h => hz_notB (hB4_sub h))).mpr
          ⟨fz, hfz_inc, Finset.mem_compl.mpr hf⟩
        rw [hemp4c] at this; exact Finset.notMem_empty _ this
      have h2 : fu ∈ U₄ := by
        by_contra hf
        have := (mem_intVerts_iff_exists_face (isCycleShore_compl hCS₄) (fun h => hu_notB (hB4_sub h))).mpr
          ⟨fu, hfu_inc, Finset.mem_compl.mpr hf⟩
        rw [hemp4c] at this; exact Finset.notMem_empty _ this
      exact ⟨fun _ => h2, fun _ => h1⟩
  have hg_eq := hg_const fz fu
  dsimp only [g] at hg_eq
  by_cases a3 : fz ∈ U₃ <;> by_cases a4 : fz ∈ U₄
  all_goals
    have b3 : fu ∈ U₃ ↔ fz ∈ U₃ := hU3_eq.symm
    have b4 : fu ∈ U₄ ↔ fz ∈ U₄ := hU4_eq.symm
    simp only [a3, a4, b3, b4, hfzU, hfuU, ↓reduceIte] at hg_eq
    exact absurd hg_eq (by decide)

end SphereTriangulationGeometry

/-! ## Section 5: Unit-Cost Circuit Classification & Three Separated Marks in 5-Connected Sphere Triangulations -/

section ThreeSeparatedMarks

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ### Out-Neighbor Two-Gap Set & Pentagon Hypotheses -/

/-- Out-neighbors of the mark set `S`: vertices `u` with a directed arc `m → u` from some `m ∈ S`. -/
noncomputable def outNeighbors (M : OrientedCombMap D) (S : Finset M.Vertex) : Finset M.Vertex :=
  Finset.univ.filter fun u => ∃ m ∈ S, DirArc M m u

lemma mem_outNeighbors_iff (M : OrientedCombMap D) (S : Finset M.Vertex) (u : M.Vertex) :
    u ∈ outNeighbors M S ↔ ∃ m ∈ S, DirArc M m u := by
  simp [outNeighbors]

/-- Under `M.IsSimpleMap` and pairwise mark distance `≥ 5`, `outNeighbors M S` is a valid two-gap
set `IsTwoGapSet M S (outNeighbors M S)`. -/
lemma isTwoGapSet_outNeighbors_of_dist5 (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M.toCombMap S 5) :
    IsTwoGapSet M S (outNeighbors M S) := by
  refine ⟨fun v hv hvS => ?_, fun e hs => ?_, fun e ht hs => ?_⟩
  · obtain ⟨m, hmS, hmv⟩ := (mem_outNeighbors_iff M S v).mp hv
    by_cases heq : m = v
    · subst heq; exact undirAdj_irrefl_of_simple hS m (dirArc_to_undirAdj hmv)
    · exact hdist5 m hmS v hvS heq 1 (by decide)
        ⟨fun j => if j = 0 then m else v, rfl, rfl, fun j hj => by
          interval_cases j; exact dirArc_to_undirAdj hmv⟩
  · exact (mem_outNeighbors_iff M S (M.tgt e)).mpr ⟨M.src e, hs, e, rfl, rfl⟩
  · obtain ⟨m, hmS, hms⟩ := (mem_outNeighbors_iff M S (M.src e)).mp hs
    by_cases heq : m = M.tgt e
    · subst heq; exact dirArc_asym_of_simple hS hms ⟨e, rfl, rfl⟩
    · exact hdist5 m hmS (M.tgt e) ht heq 2 (by decide)
        ⟨fun j => if j = 0 then m else if j = 1 then M.src e else M.tgt e, rfl, rfl, fun j hj => by
          interval_cases j
          · exact dirArc_to_undirAdj hms
          · exact dirArc_to_undirAdj ⟨e, rfl, rfl⟩⟩

/-- Under pairwise mark distance `≥ 5`, two out-neighbors `p₁, p₂` sharing an undirected neighbor `x`
must come from the SAME mark `m₁ = m₂ ∈ S`. -/
lemma outNeighbor_mark_eq_of_shared_neighbor {M : OrientedCombMap D} {S : Finset M.Vertex}
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    {m₁ m₂ p₁ p₂ x : M.Vertex} (hm1 : m₁ ∈ S) (hm2 : m₂ ∈ S)
    (h1 : DirArc M m₁ p₁) (h2 : DirArc M m₂ p₂)
    (hx1 : UndirAdj M.toCombMap p₁ x) (hx2 : UndirAdj M.toCombMap x p₂) :
    m₁ = m₂ := by
  by_contra hne
  refine hdist5 m₁ hm1 m₂ hm2 hne 4 (by decide)
    ⟨fun j => if j = 0 then m₁ else if j = 1 then p₁ else if j = 2 then x else if j = 3 then p₂ else m₂,
      rfl, rfl, fun j hj => ?_⟩
  interval_cases j
  · exact dirArc_to_undirAdj h1
  · exact hx1
  · exact hx2
  · exact undirAdj_symm (dirArc_to_undirAdj h2)

/-- Any undirected neighbor `x ∉ outNeighbors M S` of a mark `m ∈ S` has directed arc `x → m`. -/
lemma dirArc_to_mark_of_not_mem_outNeighbors {M : OrientedCombMap D} {S : Finset M.Vertex}
    {m x : M.Vertex} (hm : m ∈ S) (hx : x ∉ outNeighbors M S)
    (hadj : UndirAdj M.toCombMap m x) : DirArc M x m := by
  rcases dirArc_or_of_undirAdj hadj with hmx | hxm
  · exact (hx ((mem_outNeighbors_iff M S x).mpr ⟨m, hm, hmx⟩)).elim
  · exact hxm

/-- Complement invariance of `IsCyclicPolygonShore`. -/
lemma isCyclicPolygonShore_compl {M : CombMap D} {k : ℕ} {hk : 0 < k}
    {v : Fin k → M.Vertex} {U : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M hk v U) :
    IsCyclicPolygonShore M hk v Uᶜ := by
  have hcut_eq : undirCutDarts M Uᶜ = (undirCutDarts M U).image M.α := by
    ext d
    simp only [undirCutDarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨M.α d, ⟨not_not.mp h2, by simpa [M.α_invol] using h1⟩, M.α_invol d⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx2, by simpa [M.α_invol] using hx1⟩
  refine ⟨hPoly.1, ?_, fun d hd => ?_, fun i => ?_⟩
  · rw [hcut_eq, Finset.card_image_of_injective _ M.α.injective, hPoly.2.1]
  · rw [hcut_eq] at hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.1 x hx
    · exact ⟨i, Or.inr ⟨h2, by simpa [M.α_invol] using h1⟩⟩
    · exact ⟨i, Or.inl ⟨h2, by simpa [M.α_invol] using h1⟩⟩
  · obtain ⟨x, hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hPoly.2.2.2 i
    · exact ⟨M.α x, hcut_eq ▸ Finset.mem_image_of_mem M.α hx,
        Or.inr ⟨h2, by simpa [M.α_invol] using h1⟩⟩
    · exact ⟨M.α x, hcut_eq ▸ Finset.mem_image_of_mem M.α hx,
        Or.inl ⟨h2, by simpa [M.α_invol] using h1⟩⟩

/-- Existence of a chordless directed pentagon `(v, p, x, y, r)` through a mark `v ∈ S` with
ordinary vertices `p, x, y, r ∉ S` and arcs `v → p → x → y ← r ← v`. -/
def HasBadChordlessPentagon (M : OrientedCombMap D) (S : Finset M.Vertex) : Prop :=
  ∃ (wV : Fin 5 → M.Vertex) (U : Finset M.Face),
    IsCyclicPolygonShore M.toCombMap (by decide : 0 < 5) wV U ∧
    wV 0 ∈ S ∧ wV 1 ∉ S ∧ wV 2 ∉ S ∧ wV 3 ∉ S ∧ wV 4 ∉ S ∧
    DirArc M (wV 0) (wV 1) ∧ DirArc M (wV 1) (wV 2) ∧ DirArc M (wV 2) (wV 3) ∧
    DirArc M (wV 4) (wV 3) ∧ DirArc M (wV 0) (wV 4) ∧
    (∀ i j : Fin 5, i ≠ j →
      finSuccMod (by decide : 0 < 5) i ≠ j →
      finSuccMod (by decide : 0 < 5) j ≠ i →
      ¬ UndirAdj M.toCombMap (wV i) (wV j))

/-- Undirected pentagon condition: every chordless 5-cycle shore passing through a mark `v ∈ S`
has a side containing exactly one interior vertex. (Depends only on `M.toCombMap`, hence
automatically preserved by global arc reversal.) -/
def EveryChordlessMarkPentagonHasOneInteriorSide (M : CombMap D) (S : Finset M.Vertex) : Prop :=
  ∀ (wV : Fin 5 → M.Vertex) (U : Finset M.Face),
    IsCyclicPolygonShore M (by decide : 0 < 5) wV U →
    wV 0 ∈ S →
    (∀ i j : Fin 5, i ≠ j →
      finSuccMod (by decide : 0 < 5) i ≠ j →
      finSuccMod (by decide : 0 < 5) j ≠ i →
      ¬ UndirAdj M (wV i) (wV j)) →
    (∃ z : M.Vertex, intVerts M U (Finset.univ.image wV) = {z}) ∨
    (∃ z : M.Vertex, intVerts M Uᶜ (Finset.univ.image wV) = {z})

/-- `EveryChordlessMarkPentagonHasOneInteriorSide` implies `¬ HasBadChordlessPentagon M S`. -/
theorem not_hasBadChordlessPentagon_of_oneInteriorSide {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hone : EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) :
    ¬ HasBadChordlessPentagon M S := by
  rintro ⟨wV, U, hPoly, hvS, hpO, hxO, hyO, _, hvp, hpx, hxy, _, _, hchordless⟩
  rcases hone wV U hPoly hvS hchordless with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact no_one_interior_vert_bad_pentagon hconn hS htri hmin5 hV4 hdist5 hcov
      hPoly hvS hpO hxO hyO hvp hpx hxy hchordless hz
  · exact no_one_interior_vert_bad_pentagon hconn hS htri hmin5 hV4 hdist5 hcov
      (isCyclicPolygonShore_compl hPoly) hvS hpO hxO hyO hvp hpx hxy hchordless hz

/-! ### Circuit Rotation, Edge-Face Uniqueness & Cyclic Fan Construction -/

/-- Splitting a signed walk at index `k < w.length`. -/
private lemma isSignedWalk_take_drop {V E : Type*} {src tgt : E → V}
    {a b : V} {w : List (E × Bool)} (hw : IsSignedWalk src tgt a b w)
    (k : ℕ) (hk : k < w.length) :
    IsSignedWalk src tgt a (stepSrc src tgt (w.get ⟨k, hk⟩)) (w.take k) ∧
    IsSignedWalk src tgt (stepSrc src tgt (w.get ⟨k, hk⟩)) b (w.drop k) := by
  induction w generalizing a k with
  | nil => exact (Nat.not_lt_zero k hk).elim
  | cons s ws ih =>
    cases k with
    | zero =>
      exact ⟨hw.1.symm, hw.1 ▸ hw⟩
    | succ k' =>
      have hk' : k' < ws.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨h1, h2⟩ := ih hw.2 k' hk'
      exact ⟨⟨hw.1, h1⟩, h2⟩

/-- Successor vertex linkage along a nonempty closed signed walk. -/
private lemma closed_walk_get_succ {V E : Type*} {src tgt : E → V} {u : V}
    {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src tgt u u w)
    (i : ℕ) (hi : i < w.length) :
    stepDst src tgt (w.get ⟨i, hi⟩) =
      stepSrc src tgt (w.get ⟨(i + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩) := by
  have hwalk_link : ∀ {a b : V} (l : List (E × Bool)), IsSignedWalk src tgt a b l →
      (∀ (j : ℕ) (hj : j + 1 < l.length),
        stepDst src tgt (l.get ⟨j, by omega⟩) = stepSrc src tgt (l.get ⟨j + 1, hj⟩)) ∧
      (∀ (hl : l ≠ []), stepDst src tgt (l.get ⟨l.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hl) (by decide)⟩) = b ∧
        stepSrc src tgt (l.get ⟨0, List.length_pos_of_ne_nil hl⟩) = a) := by
    intro a b l
    induction l generalizing a with
    | nil => intro _; exact ⟨fun _ hj => by simp at hj, fun hl => (hl rfl).elim⟩
    | cons s ws ih =>
      intro hwl
      obtain ⟨ih1, ih2⟩ := ih hwl.2
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · cases j with
        | zero =>
          cases ws with
          | nil => simp at hj
          | cons s' ws' => exact hwl.2.1.symm
        | succ j' => exact ih1 j' (Nat.lt_of_succ_lt_succ hj)
      · cases ws with
        | nil => exact ⟨hwl.2, hwl.1⟩
        | cons s' ws' => exact ⟨(ih2 (List.cons_ne_nil s' ws')).1, hwl.1⟩
  obtain ⟨hmid, hlast⟩ := hwalk_link w hw
  by_cases hlt : i + 1 < w.length
  · rw [hmid i hlt]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  · have hi_last : i = w.length - 1 := by omega
    have hmod0 : (i + 1) % w.length = 0 := by
      rw [show i + 1 = w.length by omega, Nat.mod_self]
    have h1 := (hlast hne).1
    have h2 := (hlast hne).2
    have hget1 : w.get ⟨i, hi⟩ = w.get ⟨w.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide)⟩ := by
      congr 1; exact Fin.ext hi_last
    have hget2 : w.get ⟨(i + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ =
        w.get ⟨0, List.length_pos_of_ne_nil hne⟩ := by
      congr 1; exact Fin.ext hmod0
    rw [hget1, hget2, h1, h2]

/-- Cyclic rotation of a simple signed circuit to start at index `idx`. -/
private lemma simpleCircuit_rotate (M : OrientedCombMap D)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w) (idx : Fin w.length) :
    let w' := w.drop idx.1 ++ w.take idx.1
    w'.length = w.length ∧
    IsSimpleCircuit M.src M.tgt (stepSrc M.src M.tgt (w.get idx)) w' ∧
    (∀ s, s ∈ w' ↔ s ∈ w) ∧
    (w'.map (stepSrc M.src M.tgt)).toFinset = (w.map (stepSrc M.src M.tgt)).toFinset ∧
    (∀ j : Fin w.length,
      w'.get ⟨j.1, by have := idx.2; have := j.2; simp only [w', List.length_append, List.length_drop, List.length_take]; omega⟩ =
      w.get ⟨(idx.1 + j.1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩) ∧
    (∀ f : M.FwdDarts × Bool → ℕ, (w'.map f).sum = (w.map f).sum) := by
  intro w'
  have hlen : w'.length = w.length := by
    simp only [w', List.length_append, List.length_drop, List.length_take]
    have := idx.2; omega
  have hperm : w'.Perm w := by
    have h1 : (w.drop idx.1 ++ w.take idx.1).Perm (w.take idx.1 ++ w.drop idx.1) :=
      List.perm_append_comm
    simpa [w', List.take_append_drop] using h1
  obtain ⟨htake, hdrop⟩ := isSignedWalk_take_drop hsc.2.1 idx.1 idx.2
  have hwalk' : IsSignedWalk M.src M.tgt (stepSrc M.src M.tgt (w.get idx))
      (stepSrc M.src M.tgt (w.get idx)) w' := isSignedWalk_append hdrop htake
  have hne' : w' ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hlen] at this
    exact hsc.1 (List.eq_nil_of_length_eq_zero this)
  have hndV' : (w'.map (stepSrc M.src M.tgt)).Nodup := (hperm.map _).nodup_iff.mpr hsc.2.2.1
  have hndE' : (w'.map Prod.fst).Nodup := (hperm.map _).nodup_iff.mpr hsc.2.2.2
  have hmem : ∀ s, s ∈ w' ↔ s ∈ w := fun s => hperm.mem_iff
  have hfin : (w'.map (stepSrc M.src M.tgt)).toFinset = (w.map (stepSrc M.src M.tgt)).toFinset := by
    ext x; simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, (hmem s).mp hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, (hmem s).mpr hs, h⟩⟩
  have hget : ∀ j : Fin w.length,
      w'.get ⟨j.1, by have := idx.2; have := j.2; simp only [w', List.length_append, List.length_drop, List.length_take]; omega⟩ =
      w.get ⟨(idx.1 + j.1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩ := by
    intro j
    simp only [w', List.get_eq_getElem]
    by_cases hlt : j.1 < (w.drop idx.1).length
    · rw [List.getElem_append_left hlt, List.getElem_drop]
      have hsum : idx.1 + j.1 < w.length := by rw [List.length_drop] at hlt; omega
      congr 1; exact (Nat.mod_eq_of_lt hsum).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
      rw [List.length_drop] at hlt
      have hge : w.length ≤ idx.1 + j.1 := by omega
      have hsub : (idx.1 + j.1) % w.length = j.1 - (w.length - idx.1) := by
        have h1 : idx.1 + j.1 = (j.1 - (w.length - idx.1)) + w.length := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := idx.2; have := j.2; omega)
      congr 1; rw [List.length_drop]; exact hsub.symm
  have hsum : ∀ f : M.FwdDarts × Bool → ℕ, (w'.map f).sum = (w.map f).sum := fun f =>
    (hperm.map f).sum_eq
  exact ⟨hlen, ⟨hne', hwalk', hndV', hndE'⟩, hmem, hfin, hget, hsum⟩

/-- On a simple triangulation with `∀ u, 2 ≤ deg u`, any face `f` containing two distinct vertices
`a ≠ b` must be one of the two faces `{M.faceOf d, M.faceOf (M.α d)}` across ANY dart `d` joining
`a` and `b`! -/
private lemma face_eq_faceOf_or_faceOf_α_of_edge {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M)
    {f : M.Face} {a b : M.Vertex} (hab : a ≠ b)
    (ha : a ∈ faceVerts M f) (hb : b ∈ faceVerts M f)
    {d : D} (hd : (M.vertOf d = a ∧ M.vertOf (M.α d) = b) ∨
                  (M.vertOf d = b ∧ M.vertOf (M.α d) = a)) :
    f = M.faceOf d ∨ f = M.faceOf (M.α d) := by
  obtain ⟨d₀, rfl⟩ := faceOf_surjective M f
  obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d₀
  obtain ⟨hfv, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d₀
  rw [hfv] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M d₀).symm
  have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M (M.φ d₀)).symm
  have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
  have hfind : ∃ x : D, M.faceOf x = M.faceOf d₀ ∧
      ((M.vertOf x = a ∧ M.vertOf (M.α x) = b) ∨ (M.vertOf x = b ∧ M.vertOf (M.α x) = a)) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact ⟨d₀, rfl, Or.inl ⟨ha.symm, hα0.trans hb.symm⟩⟩
    · exact ⟨M.φ (M.φ d₀), (M.faceOf_φ _).trans (M.faceOf_φ d₀), Or.inr ⟨hb.symm, hα2.trans ha.symm⟩⟩
    · exact ⟨d₀, rfl, Or.inr ⟨hb.symm, hα0.trans ha.symm⟩⟩
    · exact (hab (ha.trans hb.symm)).elim
    · exact ⟨M.φ d₀, M.faceOf_φ d₀, Or.inl ⟨ha.symm, hα1.trans hb.symm⟩⟩
    · exact ⟨M.φ (M.φ d₀), (M.faceOf_φ _).trans (M.faceOf_φ d₀), Or.inl ⟨ha.symm, hα2.trans hb.symm⟩⟩
    · exact ⟨M.φ d₀, M.faceOf_φ d₀, Or.inr ⟨hb.symm, hα1.trans ha.symm⟩⟩
    · exact (hab (ha.trans hb.symm)).elim
  obtain ⟨x, hxf, hx⟩ := hfind
  rw [← hxf]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · left; exact congrArg M.faceOf (hS.2 x d (h1.trans p1.symm) (h2.trans p2.symm))
  · right; exact congrArg M.faceOf (hS.2 x (M.α d) (h1.trans p2.symm) (by simpa [M.α_invol] using h2.trans p1.symm))
  · right; exact congrArg M.faceOf (hS.2 x (M.α d) (h1.trans p2.symm) (by simpa [M.α_invol] using h2.trans p1.symm))
  · left; exact congrArg M.faceOf (hS.2 x d (h1.trans p1.symm) (h2.trans p2.symm))

/-- Every face `f` containing two distinct vertices `a ≠ b` witnesses `UndirAdj M a b`. -/
private lemma undirAdj_of_mem_faceVerts {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M)
    {f : M.Face} {a b : M.Vertex} (hab : a ≠ b)
    (ha : a ∈ faceVerts M f) (hb : b ∈ faceVerts M f) : UndirAdj M a b := by
  obtain ⟨d₀, rfl⟩ := faceOf_surjective M f
  obtain ⟨_, _, _, _, hφ3⟩ := triFace_darts_eq hS hmin htri d₀
  obtain ⟨hfv, _, _, _, _⟩ := triFace_verts_eq hS hmin htri d₀
  rw [hfv] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hα0 : M.vertOf (M.α d₀) = M.vertOf (M.φ d₀) := (vertOf_φ M d₀).symm
  have hα1 : M.vertOf (M.α (M.φ d₀)) = M.vertOf (M.φ (M.φ d₀)) := (vertOf_φ M (M.φ d₀)).symm
  have hα2 : M.vertOf (M.α (M.φ (M.φ d₀))) = M.vertOf d₀ := by rw [← vertOf_φ, hφ3]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact ⟨d₀, ha.symm, hα0.trans hb.symm⟩
  · exact undirAdj_symm ⟨M.φ (M.φ d₀), hb.symm, hα2.trans ha.symm⟩
  · exact undirAdj_symm ⟨d₀, hb.symm, hα0.trans ha.symm⟩
  · exact (hab (ha.trans hb.symm)).elim
  · exact ⟨M.φ d₀, ha.symm, hα1.trans hb.symm⟩
  · exact ⟨M.φ (M.φ d₀), ha.symm, hα2.trans hb.symm⟩
  · exact undirAdj_symm ⟨M.φ d₀, hb.symm, hα1.trans ha.symm⟩
  · exact (hab (ha.trans hb.symm)).elim

/-- **Two-Step Cyclic Fan Forcing Lemma (`two_step_cyclic_fan_pair`):**
For a mark `v ∈ S` and three distinct ordinary vertices `a, b, c ∉ S` with `v → a`, `v → c`,
`a → b`, `c → b`, and `b ∉ outNeighbors M S`, the 4-cycle `(v, a, b, c)` MUST be triangulated on
its empty side by the spoke chord `b → v`, yielding two cyclic facial triangles `{v, a, b}` and
`{v, b, c}`! -/
private lemma two_step_cyclic_fan_pair {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M.toCombMap)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    {S : Finset M.Vertex}
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    {v a b c : M.Vertex} (hvS : v ∈ S) (haO : a ∉ S) (hbO : b ∉ S) (hcO : c ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : DirArc M v a) (hvc : DirArc M v c)
    (hab_arc : DirArc M a b) (hcb_arc : DirArc M c b)
    (hb_notP : b ∉ outNeighbors M S) :
    DirArc M b v ∧
    ∃ f₁ f₂ : M.Face, f₁ ≠ f₂ ∧
      faceVerts M.toCombMap f₁ = {v, a, b} ∧
      faceVerts M.toCombMap f₂ = {v, b, c} ∧
      3 ∣ faceLoad M f₁ ∧ 3 ∣ faceLoad M f₂ := by
  have hva_ne : v ≠ a := fun h => haO (h ▸ hvS)
  have hvb_ne : v ≠ b := fun h => hbO (h ▸ hvS)
  have hvc_ne : v ≠ c := fun h => hcO (h ▸ hvS)
  obtain ⟨e_va, hva1, hva2⟩ := hva
  obtain ⟨e_ab, hab1, hab2⟩ := hab_arc
  obtain ⟨e_cb, hcb1, hcb2⟩ := hcb_arc
  obtain ⟨e_vc, hvc1, hvc2⟩ := hvc
  -- Build the simple 4-circuit `v → a → b ← c ← v`.
  let w4 : List (M.FwdDarts × Bool) := [(e_va, false), (e_ab, false), (e_cb, true), (e_vc, true)]
  have hne_e : ∀ (x y : M.FwdDarts) (u₁ v₁ u₂ v₂ : M.Vertex),
      M.src x = u₁ → M.tgt x = v₁ → M.src y = u₂ → M.tgt y = v₂ →
      ¬ ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) → x ≠ y := by
    intro x y u₁ v₁ u₂ v₂ h1 h2 h3 h4 hnot heq
    subst heq; exact hnot (Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩)
  have hsc4 : IsSimpleCircuit M.src M.tgt v w4 := by
    refine ⟨by simp [w4], ?_, ?_, ?_⟩
    · refine ⟨hva1, ?_⟩
      change IsSignedWalk M.src M.tgt (M.tgt e_va) v [(e_ab, false), (e_cb, true), (e_vc, true)]
      rw [hva2]; refine ⟨hab1, ?_⟩
      change IsSignedWalk M.src M.tgt (M.tgt e_ab) v [(e_cb, true), (e_vc, true)]
      rw [hab2]; refine ⟨hcb2, ?_⟩
      change IsSignedWalk M.src M.tgt (M.src e_cb) v [(e_vc, true)]
      rw [hcb1]; exact ⟨hvc2, hvc1⟩
    · simp only [w4, List.map_cons, List.map_nil, stepSrc, Bool.false_eq_true, ↓reduceIte,
        hva1, hab1, hcb2, hvc2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hva_ne, hvb_ne, hvc_ne⟩, ⟨hab, hac⟩, hbc⟩
    · simp only [w4, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne_e _ _ _ _ _ _ hva1 hva2 hab1 hab2 (by tauto),
        hne_e _ _ _ _ _ _ hva1 hva2 hcb1 hcb2 (by tauto),
        hne_e _ _ _ _ _ _ hva1 hva2 hvc1 hvc2 (by tauto)⟩,
        ⟨hne_e _ _ _ _ _ _ hab1 hab2 hcb1 hcb2 (by tauto),
         hne_e _ _ _ _ _ _ hab1 hab2 hvc1 hvc2 (by tauto)⟩,
        hne_e _ _ _ _ _ _ hcb1 hcb2 hvc1 hvc2 (by tauto)⟩
  obtain ⟨U4, _, _, hmf4, hmt4, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc4
  let q4 : Fin 4 → M.Vertex := ![v, a, b, c]
  have hq4_inj : Function.Injective q4 := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [q4] at h ⊢
    all_goals
      first
      | exact (hva_ne h).elim | exact (hva_ne h.symm).elim
      | exact (hvb_ne h).elim | exact (hvb_ne h.symm).elim
      | exact (hvc_ne h).elim | exact (hvc_ne h.symm).elim
      | exact (hab h).elim | exact (hab h.symm).elim
      | exact (hac h).elim | exact (hac h.symm).elim
      | exact (hbc h).elim | exact (hbc h.symm).elim
  -- Exact dart set of `undirCutDarts M U4`: `{e_va.1, e_ab.1, M.α e_cb.1, M.α e_vc.1}`!
  have hcut4_eq : undirCutDarts M.toCombMap U4 = {e_va.1, e_ab.1, M.α e_cb.1, M.α e_vc.1} := by
    ext d
    simp only [undirCutDarts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      cases hd : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
        have hmem := (hmt4 ⟨M.α d, hαt⟩).mpr ⟨h2, by simpa [M.α_invol] using h1⟩
        simp only [w4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.true_eq_false, and_false, and_true, false_or] at hmem
        rcases hmem with h | h
        · right; right; left; exact (M.α_invol d).symm.trans (congrArg (fun x : M.FwdDarts => M.α x.1) h)
        · right; right; right; exact (M.α_invol d).symm.trans (congrArg (fun x : M.FwdDarts => M.α x.1) h)
      · have hmem := (hmf4 ⟨d, hd⟩).mpr ⟨h1, h2⟩
        simp only [w4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.false_eq_true, and_false, and_true, or_false] at hmem
        rcases hmem with h | h
        · left; exact congrArg Subtype.val h
        · right; left; exact congrArg Subtype.val h
    · rintro (rfl | rfl | rfl | rfl)
      · exact (hmf4 e_va).mp (by simp [w4])
      · exact (hmf4 e_ab).mp (by simp [w4])
      · have ⟨h1, h2⟩ := (hmt4 e_cb).mp (by simp [w4]); exact ⟨h2, by simpa [M.α_invol] using h1⟩
      · have ⟨h1, h2⟩ := (hmt4 e_vc).mp (by simp [w4]); exact ⟨h2, by simpa [M.α_invol] using h1⟩
  have hcut4_card : (undirCutDarts M.toCombMap U4).card = 4 := by
    rw [hcut4_eq]
    have h12 : e_va.1 ≠ e_ab.1 := fun h => hne_e _ _ _ _ _ _ hva1 hva2 hab1 hab2 (by tauto) (Subtype.ext h)
    have h13 : e_va.1 ≠ M.α e_cb.1 := fun h => by
      have := congrArg M.dir h; rw [e_va.2, M.dir_α, e_cb.2] at this; exact Bool.noConfusion this
    have h14 : e_va.1 ≠ M.α e_vc.1 := fun h => by
      have := congrArg M.dir h; rw [e_va.2, M.dir_α, e_vc.2] at this; exact Bool.noConfusion this
    have h23 : e_ab.1 ≠ M.α e_cb.1 := fun h => by
      have := congrArg M.dir h; rw [e_ab.2, M.dir_α, e_cb.2] at this; exact Bool.noConfusion this
    have h24 : e_ab.1 ≠ M.α e_vc.1 := fun h => by
      have := congrArg M.dir h; rw [e_ab.2, M.dir_α, e_vc.2] at this; exact Bool.noConfusion this
    have h34 : M.α e_cb.1 ≠ M.α e_vc.1 := fun h =>
      hne_e _ _ _ _ _ _ hcb1 hcb2 hvc1 hvc2 (by tauto) (Subtype.ext (M.α.injective h))
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hPoly4 : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 4) q4 U4 := by
    have hf4_2 : finSuccMod (by decide : 0 < 4) 2 = 3 := by decide
    have hf4_3 : finSuccMod (by decide : 0 < 4) 3 = 0 := by decide
    refine ⟨hq4_inj, hcut4_card, fun d hd => ?_, fun i => ?_⟩
    · rw [hcut4_eq] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl ⟨hva1, hva2⟩⟩
      · exact ⟨1, Or.inl ⟨hab1, hab2⟩⟩
      · exact ⟨2, Or.inl ⟨hcb2, by rw [hf4_2]; simpa [q4, OrientedCombMap.src, M.α_invol] using hcb1⟩⟩
      · exact ⟨3, Or.inl ⟨hvc2, by rw [hf4_3]; simpa [q4, OrientedCombMap.src, M.α_invol] using hvc1⟩⟩
    · have hi4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      rcases hi4 i with rfl | rfl | rfl | rfl
      · exact ⟨e_va.1, hcut4_eq ▸ by simp, Or.inl ⟨hva1, hva2⟩⟩
      · exact ⟨e_ab.1, hcut4_eq ▸ by simp, Or.inl ⟨hab1, hab2⟩⟩
      · exact ⟨M.α e_cb.1, hcut4_eq ▸ by simp, Or.inl ⟨hcb2, by rw [hf4_2]; simpa [q4, OrientedCombMap.src, M.α_invol] using hcb1⟩⟩
      · exact ⟨M.α e_vc.1, hcut4_eq ▸ by simp, Or.inl ⟨hvc2, by rw [hf4_3]; simpa [q4, OrientedCombMap.src, M.α_invol] using hvc1⟩⟩
  have hB4_card : (Finset.univ.image q4).card ≤ 4 := by
    rw [Finset.card_image_of_injective _ hq4_inj]; simp
  -- Pick the empty side `U4'` of `U4` via `NoSeparatingShortCycle`!
  have hex_emp : ∃ U4' : Finset M.Face,
      IsCyclicPolygonShore M.toCombMap (by decide : 0 < 4) q4 U4' ∧
      intVerts M.toCombMap U4' (Finset.univ.image q4) = ∅ := by
    rcases hno4 (Finset.univ.image q4) U4 hB4_card (isCycleShore_of_isCyclicPolygonShore hPoly4) with h | h
    · exact ⟨U4, hPoly4, h⟩
    · exact ⟨U4ᶜ, isCyclicPolygonShore_compl hPoly4, h⟩
  obtain ⟨U4', hPoly4', hemp4'⟩ := hex_emp
  rcases empty_side_quad_faces hconn hS hmin htri hV4 hPoly4' hemp4' with
    ⟨f₁, f₂, _, hf12, hadj_vb, hfv1, hfv2⟩ | ⟨f₁, _, _, _, _, hfv1, _⟩
  · -- Chord `v — b`: since `b ∉ outNeighbors M S`, we MUST have `DirArc M b v`!
    have hbv : DirArc M b v := dirArc_to_mark_of_not_mem_outNeighbors hvS hb_notP hadj_vb
    have hfv1_eq : faceVerts M.toCombMap f₁ = {v, a, b} := hfv1
    have hfv2_eq : faceVerts M.toCombMap f₂ = {v, b, c} := hfv2
    have hcyc1 : 3 ∣ faceLoad M f₁ :=
      triFace_cyclic_of_dicycle hS hmin htri hva_ne hvb_ne hab hfv1_eq
        ⟨e_va, hva1, hva2⟩ ⟨e_ab, hab1, hab2⟩ hbv
    have hcyc2 : 3 ∣ faceLoad M f₂ :=
      triFace_cyclic_of_dicycle hS hmin htri hvc_ne hvb_ne hbc.symm
        (hfv2_eq.trans (congrArg (insert v) (Finset.pair_comm b c)))
        ⟨e_vc, hvc1, hvc2⟩ ⟨e_cb, hcb1, hcb2⟩ hbv
    exact ⟨hbv, f₁, f₂, hf12, hfv1_eq, hfv2_eq, hcyc1, hcyc2⟩
  · -- Chord `a — c`: facial triangle `f₁ = {a, b, c}` avoids `S` so is cyclic, contradicting `a → b, c → b`!
    exfalso
    have hcyc1 : 3 ∣ faceLoad M f₁ := by
      by_contra hnd
      obtain ⟨m, hmS, hinc⟩ := hcov f₁ hnd
      have hm : m ∈ ({a, b, c} : Finset M.Vertex) := hfv1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> contradiction
    have hfv1_abc : faceVerts M.toCombMap f₁ = {a, b, c} := hfv1
    exact (triFace_cyclic_arc_rules hS hmin htri hcyc1 hac hab hbc.symm
      (hfv1_abc.trans (congrArg (insert a) (Finset.pair_comm b c)))).1 ⟨⟨e_ab, hab1, hab2⟩, ⟨e_cb, hcb1, hcb2⟩⟩

/-! ### Unified Fan Disk Subtraction & Empty-Window Defect Counting (`k = 3, 4, 5`) -/

/-- Given `v ∈ intVerts M U_v B`, a cyclic fan `F_fan ⊆ U_v`, and `U_W := U_v \ F_fan` containing
a unique defective face `f*` incident to `v`, the set of ALL defective faces incident to `v` in `M`
is `{f*}` (cardinality `1`). -/
private lemma defective_faces_at_mark_of_cyclic_fan_and_window {M : OrientedCombMap D}
    {B : Finset M.Vertex} {U_v F_fan : Finset M.Face} {v : M.Vertex}
    (hv_int : v ∈ intVerts M.toCombMap U_v B)
    (hfan_cyc : ∀ f ∈ F_fan, 3 ∣ faceLoad M f)
    {f_star : M.Face} (hf_mem : f_star ∈ U_v \ F_fan)
    (hf_def : ¬ (3 ∣ faceLoad M f_star)) (hf_inc : FaceIncident M.toCombMap v f_star)
    (hf_uniq : ∀ f ∈ U_v \ F_fan, ¬ (3 ∣ faceLoad M f) → FaceIncident M.toCombMap v f → f = f_star) :
    (Finset.univ.filter fun f : M.Face =>
      ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap v f).card = 1 := by
  have heq : (Finset.univ.filter fun f : M.Face =>
      ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap v f) = {f_star} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hnd, hinc⟩
      have hfUv : f ∈ U_v := (Finset.mem_filter.mp hv_int).2.2 f hinc
      have hfNotFan : f ∉ F_fan := fun h => hnd (hfan_cyc f h)
      exact hf_uniq f (Finset.mem_sdiff.mpr ⟨hfUv, hfNotFan⟩) hnd hinc
    · rintro rfl; exact ⟨hf_def, hf_inc⟩
  rw [heq, Finset.card_singleton]

/-- Empty window length `3` (`v, p, r` with `v → p, p → r, v → r`): exact unique defective face at `v`. -/
private lemma empty_window_three_unique_defect {M : OrientedCombMap D}
    (hS : M.IsSimpleMap) (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u)
    (htri : IsTriangulation M.toCombMap)
    {wV : Fin 3 → M.Vertex} {U_W : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 3) wV U_W)
    (hemp : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅)
    (hvp : DirArc M (wV 0) (wV 1)) (hvr : DirArc M (wV 0) (wV 2)) :
    ∃ f_star ∈ U_W, ¬ (3 ∣ faceLoad M f_star) ∧ FaceIncident M.toCombMap (wV 0) f_star ∧
      ∀ f ∈ U_W, ¬ (3 ∣ faceLoad M f) → FaceIncident M.toCombMap (wV 0) f → f = f_star := by
  obtain ⟨f, rfl, hfv⟩ := empty_side_tri_face hS hmin htri hPoly hemp
  have hdef : ¬ (3 ∣ faceLoad M f) :=
    triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
      (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
      (by rw [hfv]; ext u; simp; tauto) (Or.inr ⟨hvp, hvr⟩)
  have hinc : FaceIncident M.toCombMap (wV 0) f :=
    (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f by rw [hfv]; simp)).2
  exact ⟨f, Finset.mem_singleton_self f, hdef, hinc, fun _ hf _ _ => Finset.mem_singleton.mp hf⟩

/-- Empty window length `4` (`v, p, x, r` with `v → p, x → p, r → x, v → r`, `x ∉ outNeighbors M S`):
exact unique defective face at `v`. -/
private lemma empty_window_four_unique_defect {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M.toCombMap)
    (hV4 : 4 ≤ M.numVertices) {S : Finset M.Vertex}
    {wV : Fin 4 → M.Vertex} {U_W : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 4) wV U_W)
    (hemp : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅)
    (hvS : wV 0 ∈ S) (hx_notP : wV 2 ∉ outNeighbors M S)
    (hvp : DirArc M (wV 0) (wV 1)) (hxp : DirArc M (wV 2) (wV 1))
    (hrx : DirArc M (wV 3) (wV 2)) (hvr : DirArc M (wV 0) (wV 3)) :
    ∃ f_star ∈ U_W, ¬ (3 ∣ faceLoad M f_star) ∧ FaceIncident M.toCombMap (wV 0) f_star ∧
      ∀ f ∈ U_W, ¬ (3 ∣ faceLoad M f) → FaceIncident M.toCombMap (wV 0) f → f = f_star := by
  rcases empty_side_quad_faces hconn hS hmin htri hV4 hPoly hemp with
    ⟨f₁, f₂, rfl, _, hadj_vx, hfv1, hfv2⟩ | ⟨f₁, f₂, rfl, _, _, hfv1, hfv2⟩
  · -- Chord `v — x`: `x → v`, so `f₁ = {v, p, x}` is defective (`v → p, x → p`) and `f₂ = {v, x, r}` is cyclic (`v → r → x → v`)!
    have hxv : DirArc M (wV 2) (wV 0) := dirArc_to_mark_of_not_mem_outNeighbors hvS hx_notP hadj_vx
    have hdef1 : ¬ (3 ∣ faceLoad M f₁) :=
      triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv1]; ext u; simp; tauto) (Or.inl ⟨hvp, hxp⟩)
    have hcyc2 : 3 ∣ faceLoad M f₂ :=
      triFace_cyclic_of_dicycle hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv2]; ext u; simp; tauto) hvr hrx hxv
    have hinc1 : FaceIncident M.toCombMap (wV 0) f₁ :=
      (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f₁ by rw [hfv1]; simp)).2
    refine ⟨f₁, by simp, hdef1, hinc1, fun f hf hnd _ => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | h2
    · rfl
    · rw [Finset.mem_singleton.mp h2] at hnd; exact (hnd hcyc2).elim
  · -- Chord `p — r`: `f₁ = {p, x, r}` avoids `v`, while `f₂ = {p, r, v}` is defective (`v → p, v → r`)!
    have hdef2 : ¬ (3 ∣ faceLoad M f₂) :=
      triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide)) hfv2 (Or.inr ⟨hvp, hvr⟩)
    have hinc2 : FaceIncident M.toCombMap (wV 0) f₂ :=
      (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f₂ by rw [hfv2]; simp)).2
    refine ⟨f₂, by simp, hdef2, hinc2, fun f hf _ hinc => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | h2
    · exfalso
      have hm : wV 0 ∈ ({wV 1, wV 2, wV 3} : Finset M.Vertex) :=
        hfv1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact absurd (hPoly.1 h) (by decide)
    · exact Finset.mem_singleton.mp h2

/-- Empty window length `5` (`v, p, x, y, r` with `v → p → x → y ← r ← v`, `p, x, y, r ∉ S`,
`x, y ∉ outNeighbors M S`): exact unique defective face at `v` across all 5 triangulating apexes! -/
private lemma empty_window_five_unique_defect {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M.toCombMap)
    (hV4 : 4 ≤ M.numVertices) {S : Finset M.Vertex}
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    {wV : Fin 5 → M.Vertex} {U_W : Finset M.Face}
    (hPoly : IsCyclicPolygonShore M.toCombMap (by decide : 0 < 5) wV U_W)
    (hemp : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅)
    (hvS : wV 0 ∈ S) (hpO : wV 1 ∉ S) (hxO : wV 2 ∉ S) (hyO : wV 3 ∉ S) (hrO : wV 4 ∉ S)
    (hx_notP : wV 2 ∉ outNeighbors M S) (hy_notP : wV 3 ∉ outNeighbors M S)
    (hvp : DirArc M (wV 0) (wV 1)) (hpx : DirArc M (wV 1) (wV 2))
    (hxy : DirArc M (wV 2) (wV 3)) (hry : DirArc M (wV 4) (wV 3))
    (hvr : DirArc M (wV 0) (wV 4)) :
    ∃ f_star ∈ U_W, ¬ (3 ∣ faceLoad M f_star) ∧ FaceIncident M.toCombMap (wV 0) f_star ∧
      ∀ f ∈ U_W, ¬ (3 ∣ faceLoad M f) → FaceIncident M.toCombMap (wV 0) f → f = f_star := by
  obtain ⟨a, f₁, f₂, f₃, rfl, _, _, _, hadj2, hadj3, hfv1, hfv2, hfv3⟩ :=
    empty_side_pentagon_faces hconn hP hS hmin htri hV4 hPoly hemp
  have hord_cyc : ∀ {f : M.Face} {i j k : Fin 5},
      wV i ∉ S → wV j ∉ S → wV k ∉ S →
      faceVerts M.toCombMap f = {wV i, wV j, wV k} → 3 ∣ faceLoad M f := by
    intro f i j k hi hj hk hfv
    by_contra hnd
    obtain ⟨m, hmS, hinc⟩ := hcov f hnd
    have hm : m ∈ ({wV i, wV j, wV k} : Finset M.Vertex) :=
      hfv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  have hnot_inc0 : ∀ {f : M.Face} {i j k : Fin 5},
      i ≠ 0 → j ≠ 0 → k ≠ 0 → faceVerts M.toCombMap f = {wV i, wV j, wV k} →
      ¬ FaceIncident M.toCombMap (wV 0) f := by
    intro f i j k hi hj hk hfv hinc
    have hm : wV 0 ∈ ({wV i, wV j, wV k} : Finset M.Vertex) :=
      hfv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact hi (hPoly.1 h).symm
    · exact hj (hPoly.1 h).symm
    · exact hk (hPoly.1 h).symm
  have ha5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
    have := a.2; omega
  rcases ha5 with rfl | rfl | rfl | rfl | rfl
  · -- Apex `0 = v`: chords `v—x` (`x → v`) and `v—y` (`y → v`).
    -- `f₁ = {v,p,x}` cyclic, `f₂ = {v,x,y}` defective (`x→v, y→v`), `f₃ = {v,y,r}` cyclic!
    have hxv : DirArc M (wV 2) (wV 0) := dirArc_to_mark_of_not_mem_outNeighbors hvS hx_notP hadj2
    have hyv : DirArc M (wV 3) (wV 0) := dirArc_to_mark_of_not_mem_outNeighbors hvS hy_notP hadj3
    have hcyc1 : 3 ∣ faceLoad M f₁ :=
      triFace_cyclic_of_dicycle hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide)) hfv1 hvp hpx hxv
    have hdef2 : ¬ (3 ∣ faceLoad M f₂) :=
      triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv2]; ext u; simp; tauto) (Or.inl ⟨hxv, hyv⟩)
    have hcyc3 : 3 ∣ faceLoad M f₃ :=
      triFace_cyclic_of_dicycle hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv3]; ext u; simp; tauto) hvr hry hyv
    have hinc2 : FaceIncident M.toCombMap (wV 0) f₂ :=
      (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f₂ by rw [hfv2]; simp)).2
    refine ⟨f₂, by simp, hdef2, hinc2, fun f hf hnd _ => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hnd hcyc1).elim
    · rfl
    · exact (hnd hcyc3).elim
  · -- Apex `1 = p`: `f₁ = {p,x,y}`, `f₂ = {p,y,r}` avoid `v`; `f₃ = {p,r,v}` is defective (`v→p, v→r`)!
    have hdef3 : ¬ (3 ∣ faceLoad M f₃) :=
      triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide)) hfv3 (Or.inr ⟨hvp, hvr⟩)
    have hinc3 : FaceIncident M.toCombMap (wV 0) f₃ :=
      (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f₃ by rw [hfv3]; simp)).2
    refine ⟨f₃, by simp, hdef3, hinc3, fun f hf _ hinc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hnot_inc0 (by decide) (by decide) (by decide) hfv1 hinc).elim
    · exact (hnot_inc0 (by decide) (by decide) (by decide) hfv2 hinc).elim
    · rfl
  · -- Apex `2 = x`: `f₁ = {x,y,r}` is ordinary so cyclic, contradicting `x → y, r → y`!
    exfalso
    have hcyc1 : 3 ∣ faceLoad M f₁ := hord_cyc hxO hyO hrO hfv1
    exact (triFace_cyclic_arc_rules hS hmin htri hcyc1 (hPoly.1.ne (by decide))
      (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
      (by rw [hfv1]; ext u; simp; tauto)).1 ⟨hxy, hry⟩
  · -- Apex `3 = y`: chords `y—v` (`y → v`) and `y—p`.
    -- `f₁ = {y,r,v}` cyclic (`v→r→y→v`); `f₃ = {y,p,x}` ordinary cyclic (`p→x→y` ⇒ `y→p`);
    -- `f₂ = {y,v,p}` defective (`v→p, y→p`)!
    have hyv : DirArc M (wV 3) (wV 0) :=
      dirArc_to_mark_of_not_mem_outNeighbors hvS hy_notP (undirAdj_symm hadj2)
    have hcyc1 : 3 ∣ faceLoad M f₁ :=
      triFace_cyclic_of_dicycle hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv1]; ext u; simp; tauto) hvr hry hyv
    have hcyc3 : 3 ∣ faceLoad M f₃ := hord_cyc hyO hpO hxO hfv3
    have hyp : DirArc M (wV 3) (wV 1) :=
      (triFace_cyclic_arc_rules hS hmin htri hcyc3 (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv3]; ext u; simp; tauto)).2.2 hpx hxy
    have hdef2 : ¬ (3 ∣ faceLoad M f₂) :=
      triFace_defective_of_two_out_or_in hS hmin htri (hPoly.1.ne (by decide))
        (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
        (by rw [hfv2]; ext u; simp; tauto) (Or.inl ⟨hvp, hyp⟩)
    have hinc2 : FaceIncident M.toCombMap (wV 0) f₂ :=
      (Finset.mem_filter.mp (show wV 0 ∈ faceVerts M.toCombMap f₂ by rw [hfv2]; simp)).2
    refine ⟨f₂, by simp, hdef2, hinc2, fun f hf hnd hinc => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hnd hcyc1).elim
    · rfl
    · exact (hnot_inc0 (by decide) (by decide) (by decide) hfv3 hinc).elim
  · -- Apex `4 = r`: `f₃ = {r,x,y}` is ordinary so cyclic, contradicting `x → y, r → y`!
    exfalso
    have hcyc3 : 3 ∣ faceLoad M f₃ := hord_cyc hrO hxO hyO hfv3
    exact (triFace_cyclic_arc_rules hS hmin htri hcyc3 (hPoly.1.ne (by decide))
      (hPoly.1.ne (by decide)) (hPoly.1.ne (by decide))
      (by rw [hfv3]; ext u; simp; tauto)).1 ⟨hxy, hry⟩

/-- **Unified Fan Disk Subtraction Lemma (`fan_disk_subtraction_shore`):**
Given a simple circuit `w'` of length `L` with dual shore `U_v` (`v ∈ intVerts M U_v B`),
remainder length `k_rem ≥ 1` with `k_rem + 2 ≤ L` (`fanLen = L - k_rem ≥ 2`), and fan faces
`f_j = {v, ver ((k_rem + j) % L), ver ((k_rem + j + 1) % L)}` for `0 ≤ j < fanLen`:
setting `F_fan = {f_0, ..., f_{fanLen - 1}}` and `U_W = U_v \ F_fan` and
`wV i = if i = 0 then v else ver (i - 1)` on `Fin (k_rem + 2)`:
1. `F_fan ⊆ U_v`,
2. `IsCyclicPolygonShore M.toCombMap _ wV U_W`,
3. `ver ((k_rem + 1) % L) ∈ intVerts M.toCombMap U_Wᶜ (Finset.univ.image wV)`,
4. `intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅ → intVerts M.toCombMap U_v (w'.map (stepSrc M.src M.tgt)).toFinset = {v}`! -/
private lemma fan_disk_subtraction_shore {M : OrientedCombMap D}
    (hS : M.IsSimpleMap) (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u)
    (htri : IsTriangulation M.toCombMap)
    {u' : M.Vertex} {w' : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u' w')
    {U_v : Finset M.Face}
    (hU_cross : ∀ e : M.FwdDarts,
      (M.faceOf e.1 ∈ U_v ↔ M.faceOf (M.α e.1) ∉ U_v) ↔ e ∈ w'.map Prod.fst)
    {k_rem : ℕ} (hk_pos : 1 ≤ k_rem) (hfan_ge2 : k_rem + 2 ≤ w'.length)
    {v : M.Vertex} (hv_int : v ∈ intVerts M.toCombMap U_v (w'.map (stepSrc M.src M.tgt)).toFinset)
    (fanF : Fin (w'.length - k_rem) → M.Face)
    (hfan_verts : ∀ j : Fin (w'.length - k_rem),
      faceVerts M.toCombMap (fanF j) =
        {v,
         stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1) % w'.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩),
         stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1 + 1) % w'.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩)}) :
    let hLpos := List.length_pos_of_ne_nil hsc.1
    let ver : ℕ → M.Vertex := fun n => stepSrc M.src M.tgt (w'.get ⟨n % w'.length, Nat.mod_lt _ hLpos⟩)
    let F_fan : Finset M.Face := Finset.univ.image fanF
    let U_W : Finset M.Face := U_v \ F_fan
    let wV : Fin (k_rem + 2) → M.Vertex := fun i => if i.1 = 0 then v else ver (i.1 - 1)
    F_fan ⊆ U_v ∧
    IsCyclicPolygonShore M.toCombMap (by omega : 0 < k_rem + 2) wV U_W ∧
    ver (k_rem + 1) ∈ intVerts M.toCombMap U_Wᶜ (Finset.univ.image wV) ∧
    (intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅ →
      intVerts M.toCombMap U_v (w'.map (stepSrc M.src M.tgt)).toFinset = {v}) := by
  intro hLpos ver F_fan U_W wV
  let L := w'.length
  let fanLen := L - k_rem
  have hB_eq : (w'.map (stepSrc M.src M.tgt)).toFinset = Finset.univ.image (fun i : Fin L => ver i.1) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and, ver]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨i, congrArg (fun idx => stepSrc M.src M.tgt (w'.get idx)) (Fin.ext (Nat.mod_eq_of_lt i.2))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w'.get ⟨i.1 % L, Nat.mod_lt _ hLpos⟩, List.get_mem _ _, rfl⟩
  have hver_inj : ∀ i j : ℕ, i < L → j < L → ver i = ver j → i = j := by
    intro i j hi hj heq
    have hinj := List.nodup_iff_injective_get.mp hsc.2.2.1
    have h1 : (w'.map (stepSrc M.src M.tgt)).get ⟨i, by simp [L, hi]⟩ =
        (w'.map (stepSrc M.src M.tgt)).get ⟨j, by simp [L, hj]⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      have hi' : i % w'.length = i := Nat.mod_eq_of_lt hi
      have hj' : j % w'.length = j := Nat.mod_eq_of_lt hj
      simp only [ver, List.get_eq_getElem] at heq
      convert heq using 2 <;> [simp [hi']; simp [hj']]
    exact congrArg Fin.val (hinj h1)
  have hver_mod : ∀ n : ℕ, ver (n % L) = ver n := fun n => by
    dsimp only [ver, L]; congr 2; exact Fin.ext (Nat.mod_mod _ _)
  have hv_notB : v ∉ (w'.map (stepSrc M.src M.tgt)).toFinset := (Finset.mem_filter.mp hv_int).2.1
  have hv_ne_ver : ∀ n : ℕ, v ≠ ver n := fun n h => by
    apply hv_notB; rw [hB_eq]; refine Finset.mem_image.mpr ⟨⟨n % L, Nat.mod_lt _ hLpos⟩, Finset.mem_univ _, ?_⟩
    rw [hver_mod]; exact h.symm
  have hv_faces : ∀ f : M.Face, FaceIncident M.toCombMap v f → f ∈ U_v := (Finset.mem_filter.mp hv_int).2.2
  have hF_sub : F_fan ⊆ U_v := by
    intro f hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    have hv_in : v ∈ faceVerts M.toCombMap (fanF j) := by rw [hfan_verts j]; simp
    exact hv_faces _ (Finset.mem_filter.mp hv_in).2
  have hstep_ends : ∀ i : Fin L,
      stepSrc M.src M.tgt (w'.get i) = ver i.1 ∧
      stepDst M.src M.tgt (w'.get i) = ver (i.1 + 1) := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp only [ver]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
    · exact closed_walk_get_succ hsc.1 hsc.2.1 i.1 i.2
  -- Characterize `undirCutDarts M U_v` cleanly: exact `L` boundary darts of `w'`!
  have hcut_Uv_iff : ∀ d : D, d ∈ undirCutDarts M.toCombMap U_v ↔
      M.faceOf d ∈ U_v ∧ ∃ i : Fin L,
        (M.vertOf d = ver i.1 ∧ M.vertOf (M.α d) = ver (i.1 + 1)) ∨
        (M.vertOf d = ver (i.1 + 1) ∧ M.vertOf (M.α d) = ver i.1) := by
    intro d
    constructor
    · intro hd
      rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hex_e : ∃ e : M.FwdDarts, (d = e.1 ∨ d = M.α e.1) ∧ e ∈ w'.map Prod.fst := by
        cases hdir : M.dir d
        · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
          have hcr : M.faceOf (M.α d) ∈ U_v ↔ M.faceOf (M.α (M.α d)) ∉ U_v := by
            rw [M.α_invol]; exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
          exact ⟨⟨M.α d, hαt⟩, Or.inr (M.α_invol d).symm, (hU_cross ⟨M.α d, hαt⟩).mp hcr⟩
        · exact ⟨⟨d, hdir⟩, Or.inl rfl, (hU_cross ⟨d, hdir⟩).mp ⟨fun _ => h2, fun _ => h1⟩⟩
      obtain ⟨e, hor, he_mem⟩ := hex_e
      obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.mp he_mem
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs_mem
      have ⟨hs1, hs2⟩ := hstep_ends i
      refine ⟨i, ?_⟩
      cases hb : (w'.get i).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · rcases hor with rfl | rfl
        · exact Or.inl ⟨hs1, hs2⟩
        · exact Or.inr ⟨hs2, by simpa [OrientedCombMap.src, M.α_invol] using hs1⟩
      · rcases hor with rfl | rfl
        · exact Or.inr ⟨hs2, hs1⟩
        · exact Or.inl ⟨hs1, by simpa [OrientedCombMap.src, M.α_invol] using hs2⟩
    · rintro ⟨hfU, i, hpair⟩
      have ⟨hs1, hs2⟩ := hstep_ends i
      let e := (w'.get i).1
      have he_ends : (M.vertOf e.1 = ver i.1 ∧ M.vertOf (M.α e.1) = ver (i.1 + 1)) ∨
          (M.vertOf e.1 = ver (i.1 + 1) ∧ M.vertOf (M.α e.1) = ver i.1) := by
        cases hb : (w'.get i).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
        · exact Or.inl ⟨hs1, hs2⟩
        · exact Or.inr ⟨hs2, hs1⟩
      have hd_eq : d = e.1 ∨ d = M.α e.1 := by
        rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases he_ends with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact Or.inl (hS.2 d e.1 (a1.trans b1.symm) (a2.trans b2.symm))
        · exact Or.inr (hS.2 d (M.α e.1) (a1.trans b2.symm) (by simpa [M.α_invol] using a2.trans b1.symm))
        · exact Or.inr (hS.2 d (M.α e.1) (a1.trans b2.symm) (by simpa [M.α_invol] using a2.trans b1.symm))
        · exact Or.inl (hS.2 d e.1 (a1.trans b1.symm) (a2.trans b2.symm))
      have hcr := (hU_cross e).mpr (List.mem_map.mpr ⟨w'.get i, List.get_mem _ _, rfl⟩)
      rcases hd_eq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfU, hcr.mp hfU⟩
      · have hnot : M.faceOf e.1 ∉ U_v := fun h => (hcr.mp h) hfU
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfU, by simpa [M.α_invol] using hnot⟩
  -- For every `i : Fin L`, there is a unique dart `d ∈ undirCutDarts M U_v` across edge `i`!
  have hcut_Uv_exists : ∀ i : Fin L, ∃ d ∈ undirCutDarts M.toCombMap U_v,
      (M.vertOf d = ver i.1 ∧ M.vertOf (M.α d) = ver (i.1 + 1)) ∨
      (M.vertOf d = ver (i.1 + 1) ∧ M.vertOf (M.α d) = ver i.1) := by
    intro i
    let e := (w'.get i).1
    have hcr := (hU_cross e).mpr (List.mem_map.mpr ⟨w'.get i, List.get_mem _ _, rfl⟩)
    have ⟨hs1, hs2⟩ := hstep_ends i
    have he_ends : (M.vertOf e.1 = ver i.1 ∧ M.vertOf (M.α e.1) = ver (i.1 + 1)) ∨
        (M.vertOf e.1 = ver (i.1 + 1) ∧ M.vertOf (M.α e.1) = ver i.1) := by
      cases hb : (w'.get i).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · exact Or.inl ⟨hs1, hs2⟩
      · exact Or.inr ⟨hs2, hs1⟩
    by_cases hf : M.faceOf e.1 ∈ U_v
    · exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hcr.mp hf⟩, he_ends⟩
    · refine ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp (mt hcr.mpr hf),
        by simpa [M.α_invol] using hf⟩, ?_⟩
      rcases he_ends with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inr ⟨a2, by simpa [M.α_invol] using a1⟩
      · exact Or.inl ⟨a2, by simpa [M.α_invol] using a1⟩
  -- Distinct fan indices give distinct faces!
  have hfan_inj : Function.Injective fanF := by
    intro j₁ j₂ heq
    have hv_eq := congrArg (faceVerts M.toCombMap) heq
    rw [hfan_verts j₁, hfan_verts j₂] at hv_eq
    have hmem1 : ver (k_rem + j₁.1) ∈ ({v, ver (k_rem + j₂.1), ver (k_rem + j₂.1 + 1)} : Finset M.Vertex) :=
      hv_eq ▸ by simp [ver]
    have hmem2 : ver (k_rem + j₁.1 + 1) ∈ ({v, ver (k_rem + j₂.1), ver (k_rem + j₂.1 + 1)} : Finset M.Vertex) :=
      hv_eq ▸ by simp [ver]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hmod_eq : ∀ a b : ℕ, a < L → b < L → ver a = ver b → a = b := hver_inj
    have hlt1 : k_rem + j₁.1 < L := by omega
    have hlt2 : k_rem + j₂.1 < L := by omega
    have hne1 : ver (k_rem + j₁.1) ≠ v := (hv_ne_ver _).symm
    have hne2 : ver (k_rem + j₁.1 + 1) ≠ v := (hv_ne_ver _).symm
    rcases hmem1 with h1 | h1 | h1
    · exact (hne1 h1).elim
    · exact Fin.ext (by have := hmod_eq _ _ hlt1 hlt2 h1; omega)
    · -- `ver (k_rem + j₁) = ver (k_rem + j₂ + 1)`
      have hja : k_rem + j₁.1 = (k_rem + j₂.1 + 1) % L := by
        rw [← hver_mod (k_rem + j₂.1 + 1)] at h1
        exact hmod_eq _ _ hlt1 (Nat.mod_lt _ hLpos) h1
      have hj2_lt : k_rem + j₂.1 + 1 < L := by
        by_contra hge
        have heqL : k_rem + j₂.1 + 1 = L := by have := j₂.2; omega
        rw [heqL, Nat.mod_self] at hja; omega
      rw [Nat.mod_eq_of_lt hj2_lt] at hja
      rcases hmem2 with h2 | h2 | h2
      · exact (hne2 h2).elim
      · have hjb : (k_rem + j₁.1 + 1) % L = k_rem + j₂.1 := by
          rw [← hver_mod (k_rem + j₁.1 + 1)] at h2
          exact hmod_eq _ _ (Nat.mod_lt _ hLpos) hlt2 h2
        by_cases hj1_lt : k_rem + j₁.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hj1_lt] at hjb; omega
        · have heqL : k_rem + j₁.1 + 1 = L := by have := j₁.2; omega
          rw [heqL, Nat.mod_self] at hjb; omega
      · have hjb : (k_rem + j₁.1 + 1) % L = (k_rem + j₂.1 + 1) % L := by
          rw [← hver_mod (k_rem + j₁.1 + 1), ← hver_mod (k_rem + j₂.1 + 1)] at h2
          exact hmod_eq _ _ (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) h2
        rw [Nat.mod_eq_of_lt hj2_lt] at hjb
        by_cases hj1_lt : k_rem + j₁.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hj1_lt] at hjb; omega
        · have heqL : k_rem + j₁.1 + 1 = L := by have := j₁.2; omega
          rw [heqL, Nat.mod_self] at hjb; omega
  -- Exact characterization of `undirCutDarts M F_fan`:
  -- A dart `d` with `faceOf d ∈ F_fan` has `faceOf (α d) ∉ F_fan` IFF `{vertOf d, vertOf (α d)}` is:
  -- (a) a fan boundary edge `{ver (k_rem + j), ver (k_rem + j + 1)}` (which has `faceOf (α d) ∉ U_v`), OR
  -- (b) outer spoke `{v, ver k_rem}` (with `faceOf d = fanF 0` and `faceOf (α d) ∈ U_W`), OR
  -- (c) outer spoke `{v, ver 0}` (with `faceOf d = fanF (fanLen - 1)` and `faceOf (α d) ∈ U_W`)!
  have hfan_cut_char : ∀ d : D, M.faceOf d ∈ F_fan → M.faceOf (M.α d) ∈ U_v → M.faceOf (M.α d) ∉ F_fan →
      ((M.vertOf d = v ∧ M.vertOf (M.α d) = ver k_rem) ∨ (M.vertOf d = ver k_rem ∧ M.vertOf (M.α d) = v)) ∨
      ((M.vertOf d = v ∧ M.vertOf (M.α d) = ver 0) ∨ (M.vertOf d = ver 0 ∧ M.vertOf (M.α d) = v)) := by
    intro d hdF hdαU hdαnF
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hdF
    have hu : M.vertOf d ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
      rw [← hfan_verts j, hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, rfl⟩
    have hv' : M.vertOf (M.α d) ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
      rw [← hfan_verts j, hj]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ d, vertOf_φ M.toCombMap d, M.faceOf_φ d⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv'
    -- Rule out `{ver (k_rem + j), ver (k_rem + j + 1)}`: that edge is in `undirCutDarts M U_v`, contradicting `hdαU`!
    have hnot_bd : ¬ ((M.vertOf d = ver (k_rem + j.1) ∧ M.vertOf (M.α d) = ver (k_rem + j.1 + 1)) ∨
        (M.vertOf d = ver (k_rem + j.1 + 1) ∧ M.vertOf (M.α d) = ver (k_rem + j.1))) := by
      intro hpair
      have hcut := (hcut_Uv_iff d).mpr ⟨hF_sub hdF, ⟨k_rem + j.1, by omega⟩, hpair⟩
      exact (Finset.mem_filter.mp hcut).2.2 hdαU
    -- Helper: interior spoke `{v, ver (k_rem + r)}` (`1 ≤ r < fanLen`) has BOTH `fanF (r-1)` and `fanF r` across it!
    have hnot_int_spoke : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < fanLen),
        ¬ ((M.vertOf d = v ∧ M.vertOf (M.α d) = ver (k_rem + r)) ∨
           (M.vertOf d = ver (k_rem + r) ∧ M.vertOf (M.α d) = v)) := by
      intro r hr1 hr2 hpair
      let jL : Fin fanLen := ⟨r - 1, by omega⟩
      let jR : Fin fanLen := ⟨r, hr2⟩
      have hne_f : fanF jL ≠ fanF jR := fun h => by
        have := congrArg Fin.val (hfan_inj h); dsimp only [jL, jR] at this; omega
      have hL_in := face_eq_faceOf_or_faceOf_α_of_edge hS hmin htri (hv_ne_ver (k_rem + r))
        (by rw [hfan_verts jL]; simp) (by rw [hfan_verts jL]; simp [jL, show k_rem + (r - 1) + 1 = k_rem + r by omega, ver]) hpair
      have hR_in := face_eq_faceOf_or_faceOf_α_of_edge hS hmin htri (hv_ne_ver (k_rem + r))
        (by rw [hfan_verts jR]; simp) (by rw [hfan_verts jR]; simp [jR, ver]) hpair
      have hmemL : fanF jL ∈ F_fan := Finset.mem_image_of_mem fanF (Finset.mem_univ jL)
      have hmemR : fanF jR ∈ F_fan := Finset.mem_image_of_mem fanF (Finset.mem_univ jR)
      rcases hL_in with hL1 | hL2 <;> rcases hR_in with hR1 | hR2
      · exact hne_f (hL1.trans hR1.symm)
      · exact hdαnF (hR2 ▸ hmemR)
      · exact hdαnF (hL2 ▸ hmemL)
      · exact hne_f (hL2.trans hR2.symm)
    rcases hu with h1 | h1 | h1 <;> rcases hv' with h2 | h2 | h2
    · exact (hS.1 d (h1.trans h2.symm)).elim
    · by_cases hj0 : j.1 = 0
      · left; left; exact ⟨h1, by rw [hj0, add_zero] at h2; exact h2⟩
      · exact (hnot_int_spoke j.1 (by omega) j.2 (Or.inl ⟨h1, h2⟩)).elim
    · by_cases hjl : j.1 + 1 = fanLen
      · right; left; refine ⟨h1, ?_⟩
        rw [h2, show k_rem + j.1 + 1 = L by omega, ← hver_mod L, Nat.mod_self]
      · exact (hnot_int_spoke (j.1 + 1) (by omega) (by omega) (Or.inl ⟨h1, h2⟩)).elim
    · by_cases hj0 : j.1 = 0
      · left; right; exact ⟨by rw [hj0, add_zero] at h1; exact h1, h2⟩
      · exact (hnot_int_spoke j.1 (by omega) j.2 (Or.inr ⟨h1, h2⟩)).elim
    · exact (hS.1 d (h1.trans h2.symm)).elim
    · exact (hnot_bd (Or.inl ⟨h1, h2⟩)).elim
    · by_cases hjl : j.1 + 1 = fanLen
      · right; right; refine ⟨?_, h2⟩
        rw [h1, show k_rem + j.1 + 1 = L by omega, ← hver_mod L, Nat.mod_self]
      · exact (hnot_int_spoke (j.1 + 1) (by omega) (by omega) (Or.inr ⟨h1, h2⟩)).elim
    · exact (hnot_bd (Or.inr ⟨h1, h2⟩)).elim
    · exact (hS.1 d (h1.trans h2.symm)).elim
  -- Helper: injectivity of `wV` on `Fin (k_rem + 2)`.
  have hwV_inj : Function.Injective wV := by
    intro i j heq
    dsimp only [wV] at heq
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [hi, hj, ↓reduceIte] at heq; exact (hv_ne_ver _ heq).elim
    · simp only [hi, hj, ↓reduceIte] at heq; exact (hv_ne_ver _ heq.symm).elim
    · simp only [hi, hj, ↓reduceIte] at heq
      have h1 := hver_inj (i.1 - 1) (j.1 - 1) (by omega) (by omega) heq
      exact Fin.ext (by omega)
  -- Helper: any edge of `w'` with index `< k_rem` has its `U_v`-side face NOT in `F_fan`!
  have hrem_not_fan : ∀ (i : Fin L) (hi : i.1 < k_rem) (d : D),
      d ∈ undirCutDarts M.toCombMap U_v →
      ((M.vertOf d = ver i.1 ∧ M.vertOf (M.α d) = ver (i.1 + 1)) ∨
       (M.vertOf d = ver (i.1 + 1) ∧ M.vertOf (M.α d) = ver i.1)) →
      M.faceOf d ∉ F_fan := by
    intro i hi d _ hpair hdF
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hdF
    have hm1 : ver i.1 ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
      rw [← hfan_verts j, hj]
      rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, rfl⟩
      · exact h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ d, vertOf_φ M.toCombMap d, M.faceOf_φ d⟩
    have hm2 : ver (i.1 + 1) ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
      rw [← hfan_verts j, hj]
      rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ d, vertOf_φ M.toCombMap d, M.faceOf_φ d⟩
      · exact h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hlt_j : k_rem + j.1 < L := by omega
    rcases hm1 with h1 | h1 | h1
    · exact hv_ne_ver _ h1.symm
    · have := hver_inj i.1 (k_rem + j.1) i.2 hlt_j h1; omega
    · have h1' : i.1 = (k_rem + j.1 + 1) % L := by
        rw [← hver_mod (k_rem + j.1 + 1)] at h1
        exact hver_inj i.1 _ i.2 (Nat.mod_lt _ hLpos) h1
      -- Forces `k_rem + j.1 + 1 = L` and `i.1 = 0`!
      have hi0 : i.1 = 0 ∧ k_rem + j.1 + 1 = L := by
        by_cases hlt : k_rem + j.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at h1'; omega
        · have heqL : k_rem + j.1 + 1 = L := by omega
          rw [heqL, Nat.mod_self] at h1'; exact ⟨h1', heqL⟩
      -- Then `ver (i.1 + 1) = ver 1`, yet `1 < L`, `1 ≠ k_rem + j.1` (since `j.1 ≥ 1`!), and `1 ≠ 0`!
      rcases hm2 with h2 | h2 | h2
      · exact hv_ne_ver _ h2.symm
      · have := hver_inj (i.1 + 1) (k_rem + j.1) (by omega) hlt_j h2; omega
      · have h2' : i.1 + 1 = (k_rem + j.1 + 1) % L := by
          rw [← hver_mod (k_rem + j.1 + 1)] at h2
          exact hver_inj (i.1 + 1) _ (by omega) (Nat.mod_lt _ hLpos) h2
        rw [hi0.2, Nat.mod_self] at h2'; omega
  -- Helper: any fan boundary edge `k_rem ≤ i.1 < L` has its `U_v`-side face IN `F_fan`!
  have hfan_edge_in_fan : ∀ (i : Fin L) (hi : k_rem ≤ i.1) (d : D),
      d ∈ undirCutDarts M.toCombMap U_v →
      ((M.vertOf d = ver i.1 ∧ M.vertOf (M.α d) = ver (i.1 + 1)) ∨
       (M.vertOf d = ver (i.1 + 1) ∧ M.vertOf (M.α d) = ver i.1)) →
      M.faceOf d ∈ F_fan := by
    intro i hi d hd hpair
    rcases (Finset.mem_filter.mp hd).2 with ⟨_, hdα_notU⟩
    let j : Fin fanLen := ⟨i.1 - k_rem, by omega⟩
    have hj_eq : k_rem + j.1 = i.1 := by dsimp only [j]; omega
    have hne : ver i.1 ≠ ver (i.1 + 1) := by
      intro h; rw [← hver_mod (i.1 + 1)] at h
      have h1 := hver_inj i.1 ((i.1 + 1) % L) i.2 (Nat.mod_lt _ hLpos) h
      by_cases hlt : i.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : i.1 + 1 = L := by omega
        rw [this, Nat.mod_self] at h1; omega
    have hfa := face_eq_faceOf_or_faceOf_α_of_edge hS hmin htri hne
      (by rw [hfan_verts j, hj_eq]; simp [ver]) (by rw [hfan_verts j, hj_eq]; simp [ver]) hpair
    have hmemF : fanF j ∈ F_fan := Finset.mem_image_of_mem fanF (Finset.mem_univ j)
    rcases hfa with h1 | h2
    · exact h1 ▸ hmemF
    · exact (hdα_notU (h2 ▸ hF_sub hmemF)).elim
  -- Outer spoke darts exist in `undirCutDarts M U_W`!
  have houter_spoke_0 : ∃ d ∈ undirCutDarts M.toCombMap U_W,
      (M.vertOf d = v ∧ M.vertOf (M.α d) = ver k_rem) ∨
      (M.vertOf d = ver k_rem ∧ M.vertOf (M.α d) = v) := by
    let j0 : Fin fanLen := ⟨0, by omega⟩
    have hadj : UndirAdj M.toCombMap v (ver k_rem) :=
      undirAdj_of_mem_faceVerts hS hmin htri (hv_ne_ver k_rem)
        (by rw [hfan_verts j0]; simp) (by rw [hfan_verts j0]; simp [j0, ver])
    obtain ⟨x, hx1, hx2⟩ := hadj
    have hfa := face_eq_faceOf_or_faceOf_α_of_edge hS hmin htri (hv_ne_ver k_rem)
      (by rw [hfan_verts j0]; simp) (by rw [hfan_verts j0]; simp [j0, ver]) (Or.inl ⟨hx1, hx2⟩)
    -- Pick `d0` with `M.faceOf d0 = fanF j0` and endpoints `{v, ver k_rem}`!
    have hex_d0 : ∃ d0 : D, M.faceOf d0 = fanF j0 ∧
        ((M.vertOf d0 = v ∧ M.vertOf (M.α d0) = ver k_rem) ∨
         (M.vertOf d0 = ver k_rem ∧ M.vertOf (M.α d0) = v)) := by
      rcases hfa with h | h
      · exact ⟨x, h.symm, Or.inl ⟨hx1, hx2⟩⟩
      · exact ⟨M.α x, h.symm, Or.inr ⟨hx2, by simpa [M.α_invol] using hx1⟩⟩
    obtain ⟨d0, hd0f, hd0p⟩ := hex_d0
    -- `M.faceOf (M.α d0)` is incident to `v` (so `∈ U_v`), and NOT in `F_fan`!
    have hd0αU : M.faceOf (M.α d0) ∈ U_v := by
      rcases hd0p with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv_faces _ ⟨M.φ (M.α d0), by rw [vertOf_φ, M.α_invol]; exact h1, M.faceOf_φ _⟩
      · exact hv_faces _ ⟨M.α d0, h2, rfl⟩
    have hd0α_notF : M.faceOf (M.α d0) ∉ F_fan := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      by_cases hj0 : j.1 = 0
      · have : j = j0 := Fin.ext hj0
        rw [this, ← hd0f] at hj
        exact faceOf_ne_faceOf_α_of_tri hS hmin htri d0 hj
      · have hm : ver k_rem ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
          rw [← hfan_verts j, hj]
          rcases hd0p with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.α d0, rfl, rfl⟩
          · exact h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ (M.α d0),
              by rw [vertOf_φ, M.α_invol], M.faceOf_φ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv_ne_ver _ h.symm
        · have := hver_inj k_rem (k_rem + j.1) (by omega) (by omega) h; omega
        · have h1 : k_rem = (k_rem + j.1 + 1) % L := by
            rw [← hver_mod (k_rem + j.1 + 1)] at h
            exact hver_inj k_rem _ (by omega) (Nat.mod_lt _ hLpos) h
          by_cases hlt : k_rem + j.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · have : k_rem + j.1 + 1 = L := by omega
            rw [this, Nat.mod_self] at h1; omega
    refine ⟨M.α d0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨hd0αU, hd0α_notF⟩,
      fun h => (Finset.mem_sdiff.mp h).2 (by rw [M.α_invol, hd0f]; exact Finset.mem_image_of_mem fanF (Finset.mem_univ j0))⟩, ?_⟩
    rcases hd0p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, by simpa [M.α_invol] using h1⟩
    · exact Or.inl ⟨h2, by simpa [M.α_invol] using h1⟩
  have houter_spoke_last : ∃ d ∈ undirCutDarts M.toCombMap U_W,
      (M.vertOf d = v ∧ M.vertOf (M.α d) = ver 0) ∨
      (M.vertOf d = ver 0 ∧ M.vertOf (M.α d) = v) := by
    let jL : Fin fanLen := ⟨fanLen - 1, by omega⟩
    have hv0_eq : ver (k_rem + jL.1 + 1) = ver 0 := by
      rw [show k_rem + jL.1 + 1 = L by dsimp only [jL]; omega, ← hver_mod L, Nat.mod_self]
    have hadj : UndirAdj M.toCombMap v (ver 0) :=
      undirAdj_of_mem_faceVerts hS hmin htri (hv_ne_ver 0)
        (by rw [hfan_verts jL]; simp) (by rw [hfan_verts jL, ← hv0_eq]; simp [ver])
    obtain ⟨x, hx1, hx2⟩ := hadj
    have hfa := face_eq_faceOf_or_faceOf_α_of_edge hS hmin htri (hv_ne_ver 0)
      (by rw [hfan_verts jL]; simp) (by rw [hfan_verts jL, ← hv0_eq]; simp [ver]) (Or.inl ⟨hx1, hx2⟩)
    have hex_d0 : ∃ d0 : D, M.faceOf d0 = fanF jL ∧
        ((M.vertOf d0 = v ∧ M.vertOf (M.α d0) = ver 0) ∨
         (M.vertOf d0 = ver 0 ∧ M.vertOf (M.α d0) = v)) := by
      rcases hfa with h | h
      · exact ⟨x, h.symm, Or.inl ⟨hx1, hx2⟩⟩
      · exact ⟨M.α x, h.symm, Or.inr ⟨hx2, by simpa [M.α_invol] using hx1⟩⟩
    obtain ⟨d0, hd0f, hd0p⟩ := hex_d0
    have hd0αU : M.faceOf (M.α d0) ∈ U_v := by
      rcases hd0p with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv_faces _ ⟨M.φ (M.α d0), by rw [vertOf_φ, M.α_invol]; exact h1, M.faceOf_φ _⟩
      · exact hv_faces _ ⟨M.α d0, h2, rfl⟩
    have hd0α_notF : M.faceOf (M.α d0) ∉ F_fan := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      by_cases hjl : j.1 = fanLen - 1
      · have : j = jL := Fin.ext hjl
        rw [this, ← hd0f] at hj
        exact faceOf_ne_faceOf_α_of_tri hS hmin htri d0 hj
      · have hm : ver 0 ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) := by
          rw [← hfan_verts j, hj]
          rcases hd0p with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.α d0, rfl, rfl⟩
          · exact h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.φ (M.α d0),
              by rw [vertOf_φ, M.α_invol], M.faceOf_φ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hv_ne_ver _ h.symm
        · have := hver_inj 0 (k_rem + j.1) hLpos (by omega) h; omega
        · have := hver_inj 0 (k_rem + j.1 + 1) hLpos (by omega) h; omega
    refine ⟨M.α d0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨hd0αU, hd0α_notF⟩,
      fun h => (Finset.mem_sdiff.mp h).2 (by rw [M.α_invol, hd0f]; exact Finset.mem_image_of_mem fanF (Finset.mem_univ jL))⟩, ?_⟩
    rcases hd0p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, by simpa [M.α_invol] using h1⟩
    · exact Or.inl ⟨h2, by simpa [M.α_invol] using h1⟩
  -- Prove both directions of `IsCyclicPolygonShore M _ wV U_W`!
  have hcut_UW_in : ∀ d ∈ undirCutDarts M.toCombMap U_W, ∃ i : Fin (k_rem + 2),
      (M.vertOf d = wV i ∧ M.vertOf (M.α d) = wV (finSuccMod (by omega : 0 < k_rem + 2) i)) ∨
      (M.vertOf d = wV (finSuccMod (by omega : 0 < k_rem + 2) i) ∧ M.vertOf (M.α d) = wV i) := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨hdW, hdαnW⟩
    rcases Finset.mem_sdiff.mp hdW with ⟨hdU, hdnF⟩
    by_cases hdαU : M.faceOf (M.α d) ∈ U_v
    · have hdαF : M.faceOf (M.α d) ∈ F_fan := by
        by_contra hnot; exact hdαnW (Finset.mem_sdiff.mpr ⟨hdαU, hnot⟩)
      have hch := hfan_cut_char (M.α d) hdαF (by simpa [M.α_invol] using hdU)
        (by simpa [M.α_invol] using hdnF)
      rcases hch with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨k_rem + 1, by omega⟩, Or.inl ?_⟩
        have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨k_rem + 1, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by simp [finSuccMod])
        rw [hs]; simp only [wV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact ⟨by simpa [M.α_invol] using h2, h1⟩
      · refine ⟨⟨k_rem + 1, by omega⟩, Or.inr ?_⟩
        have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨k_rem + 1, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by simp [finSuccMod])
        rw [hs]; simp only [wV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact ⟨by simpa [M.α_invol] using h2, h1⟩
      · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
        have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
          Fin.ext (by simp only [finSuccMod, zero_add]; exact Nat.mod_eq_of_lt (by omega))
        rw [hs]; simp only [wV, ↓reduceIte, one_ne_zero, Nat.sub_self]
        exact ⟨by simpa [M.α_invol] using h2, h1⟩
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
          Fin.ext (by simp only [finSuccMod, zero_add]; exact Nat.mod_eq_of_lt (by omega))
        rw [hs]; simp only [wV, ↓reduceIte, one_ne_zero, Nat.sub_self]
        exact ⟨by simpa [M.α_invol] using h2, h1⟩
    · have hcutUv : d ∈ undirCutDarts M.toCombMap U_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdU, hdαU⟩
      obtain ⟨_, i, hpair⟩ := (hcut_Uv_iff d).mp hcutUv
      have hi_lt : i.1 < k_rem := by
        by_contra hge
        exact hdnF (hfan_edge_in_fan i (by omega) d hcutUv hpair)
      refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
      have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 2, by omega⟩ :=
        Fin.ext (by simp only [finSuccMod]; exact Nat.mod_eq_of_lt (by omega))
      rw [hs]; simp only [wV, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, show i.1 + 2 - 1 = i.1 + 1 by omega]
      exact hpair
  have hcut_UW_ex : ∀ i : Fin (k_rem + 2), ∃ d ∈ undirCutDarts M.toCombMap U_W,
      (M.vertOf d = wV i ∧ M.vertOf (M.α d) = wV (finSuccMod (by omega : 0 < k_rem + 2) i)) ∨
      (M.vertOf d = wV (finSuccMod (by omega : 0 < k_rem + 2) i) ∧ M.vertOf (M.α d) = wV i) := by
    intro i
    by_cases hi0 : i.1 = 0
    · obtain ⟨d, hd, hpair⟩ := houter_spoke_last
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (by simp only [finSuccMod, zero_add]; exact Nat.mod_eq_of_lt (by omega))
      rw [hs]; simp only [wV, ↓reduceIte, one_ne_zero, Nat.sub_self]
      exact ⟨d, hd, hpair⟩
    · by_cases hil : i.1 = k_rem + 1
      · obtain ⟨d, hd, hpair⟩ := houter_spoke_0
        have hi_eq : i = ⟨k_rem + 1, by omega⟩ := Fin.ext hil
        rw [hi_eq]
        have hs : finSuccMod (by omega : 0 < k_rem + 2) ⟨k_rem + 1, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by simp [finSuccMod])
        rw [hs]; simp only [wV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact ⟨d, hd, hpair.symm⟩
      · let j : Fin L := ⟨i.1 - 1, by omega⟩
        obtain ⟨d, hdUv, hpair⟩ := hcut_Uv_exists j
        have hdnF : M.faceOf d ∉ F_fan := hrem_not_fan j (by dsimp only [j]; omega) d hdUv hpair
        rcases (Finset.mem_filter.mp hdUv).2 with ⟨hdU, hdαnU⟩
        have hdUW : d ∈ undirCutDarts M.toCombMap U_W :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hdU, hdnF⟩,
            fun h => hdαnU (Finset.mem_sdiff.mp h).1⟩
        have hs : finSuccMod (by omega : 0 < k_rem + 2) i = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (by simp only [finSuccMod]; exact Nat.mod_eq_of_lt (by omega))
        rw [hs]; simp only [wV, hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        refine ⟨d, hdUW, ?_⟩
        simpa [j, show i.1 - 1 + 1 = i.1 by omega] using hpair
  -- Exact cardinality `(undirCutDarts M U_W).card = k_rem + 2` (bijection with `Fin (k_rem + 2)`)!
  have hcut_UW_card : (undirCutDarts M.toCombMap U_W).card = k_rem + 2 := by
    have hbij : (Finset.univ : Finset (Fin (k_rem + 2))).card = (undirCutDarts M.toCombMap U_W).card := by
      refine Finset.card_bij (fun i _ => (hcut_UW_ex i).choose)
        (fun i _ => (hcut_UW_ex i).choose_spec.1) (fun i₁ _ i₂ _ heq => ?_) (fun d hd => ?_)
      · have s1 := (hcut_UW_ex i₁).choose_spec.2
        have s2 := (hcut_UW_ex i₂).choose_spec.2
        rw [heq] at s1
        have hpair : (i₁ = i₂ ∧ finSuccMod (by omega : 0 < k_rem + 2) i₁ = finSuccMod (by omega : 0 < k_rem + 2) i₂) ∨
            (i₁ = finSuccMod (by omega : 0 < k_rem + 2) i₂ ∧ finSuccMod (by omega : 0 < k_rem + 2) i₁ = i₂) := by
          rcases s1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases s2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact Or.inl ⟨hwV_inj (a1.symm.trans b1), hwV_inj (a2.symm.trans b2)⟩
          · exact Or.inr ⟨hwV_inj (a1.symm.trans b1), hwV_inj (a2.symm.trans b2)⟩
          · exact Or.inr ⟨hwV_inj (a2.symm.trans b2), hwV_inj (a1.symm.trans b1)⟩
          · exact Or.inl ⟨hwV_inj (a2.symm.trans b2), hwV_inj (a1.symm.trans b1)⟩
        rcases hpair with ⟨h, _⟩ | ⟨h1, h2⟩
        · exact h
        · exfalso
          have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          simp only [finSuccMod] at hv1 hv2
          have hi1 := i₁.2; have hi2 := i₂.2
          by_cases c1 : i₁.1 + 1 < k_rem + 2 <;> by_cases c2 : i₂.1 + 1 < k_rem + 2
          · rw [Nat.mod_eq_of_lt c1] at hv2; rw [Nat.mod_eq_of_lt c2] at hv1; omega
          · rw [Nat.mod_eq_of_lt c1] at hv2; rw [show i₂.1 + 1 = k_rem + 2 by omega, Nat.mod_self] at hv1; omega
          · rw [show i₁.1 + 1 = k_rem + 2 by omega, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt c2] at hv1; omega
          · rw [show i₁.1 + 1 = k_rem + 2 by omega, Nat.mod_self] at hv2
            rw [show i₂.1 + 1 = k_rem + 2 by omega, Nat.mod_self] at hv1
            omega
      · obtain ⟨i, hpair⟩ := hcut_UW_in d hd
        refine ⟨i, Finset.mem_univ i, ?_⟩
        let d' := (hcut_UW_ex i).choose
        have hd' := (hcut_UW_ex i).choose_spec.1
        have hp' := (hcut_UW_ex i).choose_spec.2
        have hd_eq : d' = d ∨ d' = M.α d := by
          rcases hp' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hpair with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact Or.inl (hS.2 d' d (a1.trans b1.symm) (a2.trans b2.symm))
          · exact Or.inr (hS.2 d' (M.α d) (a1.trans b2.symm) (by simpa [M.α_invol] using a2.trans b1.symm))
          · exact Or.inr (hS.2 d' (M.α d) (a1.trans b2.symm) (by simpa [M.α_invol] using a2.trans b1.symm))
          · exact Or.inl (hS.2 d' d (a1.trans b1.symm) (a2.trans b2.symm))
        rcases hd_eq with h | hα
        · exact h
        · exfalso
          rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
          rcases (Finset.mem_filter.mp hd').2 with ⟨h1', _⟩
          exact h2 (hα ▸ h1')
    rw [← hbij]; simp
  have hPolyW : IsCyclicPolygonShore M.toCombMap (by omega : 0 < k_rem + 2) wV U_W :=
    ⟨hwV_inj, hcut_UW_card, hcut_UW_in, hcut_UW_ex⟩
  -- Witness `ver (k_rem + 1) ∈ intVerts M U_Wᶜ (Finset.univ.image wV)`!
  have hy1_notW : ver (k_rem + 1) ∉ Finset.univ.image wV := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    dsimp only [wV] at hi
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte] at hi; exact hv_ne_ver _ hi
    · simp only [hi0, ↓reduceIte] at hi
      have h1 := hver_inj (i.1 - 1) (k_rem + 1) (by omega) (by omega) hi
      omega
  have hy1_out : ver (k_rem + 1) ∈ intVerts M.toCombMap U_Wᶜ (Finset.univ.image wV) := by
    refine (mem_intVerts_iff_exists_face (isCycleShore_compl (isCycleShore_of_isCyclicPolygonShore hPolyW)) hy1_notW).mpr ?_
    let j0 : Fin fanLen := ⟨0, by omega⟩
    have hinc : FaceIncident M.toCombMap (ver (k_rem + 1)) (fanF j0) :=
      (Finset.mem_filter.mp (show ver (k_rem + 1) ∈ faceVerts M.toCombMap (fanF j0) by
        rw [hfan_verts j0]; simp [j0, ver])).2
    refine ⟨fanF j0, hinc, Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem fanF (Finset.mem_univ j0))⟩
  -- Deduce `intVerts M U_W (image wV) = ∅ → intVerts M U_v B = {v}`!
  refine ⟨hF_sub, hPolyW, hy1_out, fun hempW => ?_⟩
  ext z
  simp only [Finset.mem_singleton]
  constructor
  · intro hz
    by_contra hzv
    have hz_notB : z ∉ (w'.map (stepSrc M.src M.tgt)).toFinset := (Finset.mem_filter.mp hz).2.1
    have hz_notW : z ∉ Finset.univ.image wV := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      dsimp only [wV] at hi
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte] at hi; exact hzv hi.symm
      · simp only [hi0, ↓reduceIte] at hi
        apply hz_notB; rw [hB_eq, ← hi]
        exact Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨fz, hfz_inc⟩ := exists_faceIncident_of_vert M.toCombMap z
    have hfzU : fz ∈ U_v := (Finset.mem_filter.mp hz).2.2 fz hfz_inc
    have hfz_notF : fz ∉ F_fan := by
      intro hmem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      have hm : z ∈ ({v, ver (k_rem + j.1), ver (k_rem + j.1 + 1)} : Finset M.Vertex) :=
        hfan_verts j ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz_inc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hzv rfl
      · apply hz_notB; rw [hB_eq]; exact Finset.mem_image.mpr ⟨⟨(k_rem + j.1) % L, Nat.mod_lt _ hLpos⟩, Finset.mem_univ _, hver_mod _⟩
      · apply hz_notB; rw [hB_eq]; exact Finset.mem_image.mpr ⟨⟨(k_rem + j.1 + 1) % L, Nat.mod_lt _ hLpos⟩, Finset.mem_univ _, hver_mod _⟩
    have hzW : z ∈ intVerts M.toCombMap U_W (Finset.univ.image wV) :=
      (mem_intVerts_iff_exists_face (isCycleShore_of_isCyclicPolygonShore hPolyW) hz_notW).mpr
        ⟨fz, hfz_inc, Finset.mem_sdiff.mpr ⟨hfzU, hfz_notF⟩⟩
    rw [hempW] at hzW
    exact Finset.notMem_empty z hzW
  · rintro rfl; exact hv_int

/-- **Unit-Cost Circuit Classification Lemma (`unit_QF_circuit_isolates_single_defect_mark`):**
In a connected simple planar triangulation with minimum degree `≥ 5`, `4 ≤ |V|`,
`NoSeparatingShortCycle M`, pairwise mark distance `≥ 5`, all defective faces covered by `S`, and
`¬ HasBadChordlessPentagon M S`:
ANY splitting simple ordinary circuit `w` with `walkQF M S (twoGapReservedSet M S (outNeighbors M S)) w = 1`
isolates on one side `U_v ∈ {U, Uᶜ}` a **single mark `v ∈ S`** (`intVerts M U_v B = {v}`) that is
incident to **EXACTLY ONE** defective face! -/
theorem unit_QF_circuit_isolates_single_defect_mark {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hnoBadPent : ¬ HasBadChordlessPentagon M S)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w)
    (hord : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S)
    {U : Finset M.Face}
    (hmf : ∀ ed : M.FwdDarts, (ed, false) ∈ w ↔ M.faceOf ed.1 ∈ U ∧ M.faceOf (M.α ed.1) ∉ U)
    (hmt : ∀ ed : M.FwdDarts, (ed, true) ∈ w ↔ M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U)
    (hQ1 : walkQF M S (twoGapReservedSet M S (outNeighbors M S)) w = 1)
    (hsplit : (intVerts M.toCombMap U (w.map (stepSrc M.src M.tgt)).toFinset).Nonempty ∧
              (intVerts M.toCombMap Uᶜ (w.map (stepSrc M.src M.tgt)).toFinset).Nonempty) :
    ∃ (U_v : Finset M.Face) (v : M.Vertex),
      (U_v = U ∨ U_v = Uᶜ) ∧ v ∈ S ∧
      intVerts M.toCombMap U_v (w.map (stepSrc M.src M.tgt)).toFinset = {v} ∧
      (Finset.univ.filter fun f : M.Face =>
        ¬ (3 ∣ faceLoad M f) ∧ FaceIncident M.toCombMap v f).card = 1 := by
  have hmin2 : ∀ x : M.Vertex, 2 ≤ M.vertexDeg x := fun x => by have := hmin5 x; omega
  let P := outNeighbors M S
  have hPG : IsTwoGapSet M S P := isTwoGapSet_outNeighbors_of_dist5 M hS hdist5
  let B := (w.map (stepSrc M.src M.tgt)).toFinset
  -- `U` is a cycle shore supported on `B`, so `hsplit` + `hno4` forces `5 ≤ B.card = w.length`!
  have hU_cross : ∀ e : M.FwdDarts,
      (M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∉ U) ↔ e ∈ w.map Prod.fst := by
    intro e
    constructor
    · intro hiff
      by_cases hf : M.faceOf e.1 ∈ U
      · exact List.mem_map.mpr ⟨(e, false), (hmf e).mpr ⟨hf, hiff.mp hf⟩, rfl⟩
      · exact List.mem_map.mpr ⟨(e, true), (hmt e).mpr ⟨hf, not_not.mp (mt hiff.mpr hf)⟩, rfl⟩
    · intro hmem
      obtain ⟨⟨e', b⟩, hsb, rfl⟩ := List.mem_map.mp hmem
      cases b
      · have ⟨a, b⟩ := (hmf e').mp hsb; exact ⟨fun _ => b, fun _ => a⟩
      · have ⟨a, b⟩ := (hmt e').mp hsb; exact ⟨fun h => (a h).elim, fun h => (h b).elim⟩
  have hCS_U : IsCycleShore M.toCombMap B U := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    have hex_s : ∃ s ∈ w, (M.vertOf d = stepSrc M.src M.tgt s ∧ M.vertOf (M.α d) = stepDst M.src M.tgt s) ∨
        (M.vertOf d = stepDst M.src M.tgt s ∧ M.vertOf (M.α d) = stepSrc M.src M.tgt s) := by
      cases hdir : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        have hmem := (hmt ⟨M.α d, hαt⟩).mpr ⟨h2, by simpa [M.α_invol] using h1⟩
        exact ⟨(⟨M.α d, hαt⟩, true), hmem,
          Or.inl ⟨by simp [stepSrc, OrientedCombMap.tgt, M.α_invol],
            by simp [stepDst, OrientedCombMap.src]⟩⟩
      · have hmem := (hmf ⟨d, hdir⟩).mpr ⟨h1, h2⟩
        exact ⟨(⟨d, hdir⟩, false), hmem, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨s, hs, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hex_s
    · exact ⟨ha ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩),
        hb ▸ List.mem_toFinset.mpr (stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs)⟩
    · exact ⟨ha ▸ List.mem_toFinset.mpr (stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs),
        hb ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)⟩
  have hB_card : B.card = w.length := by
    rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map]
  have hL_ge5 : 5 ≤ w.length := by
    by_contra hlt
    rcases hno4 B U (by omega) hCS_U with h | h
    · exact Finset.nonempty_iff_ne_empty.mp hsplit.1 h
    · exact Finset.nonempty_iff_ne_empty.mp hsplit.2 h
  -- Extract the UNIQUE step `idx₁ : Fin w.length` with `twoGapStepCap M P (w.get idx₁) = 1`!
  have hsum1 : (w.map (twoGapStepCap M P)).sum = 1 := by
    have hZ := walk_sum_twoGapStepCap_eq_walkQF M hPG hsc.2.1
    rw [hQ1] at hZ; exact_mod_cast hZ
  have huniq_step : ∃ idx₁ : Fin w.length,
      twoGapStepCap M P (w.get idx₁) = 1 ∧
      ∀ j : Fin w.length, j ≠ idx₁ → twoGapStepCap M P (w.get j) = 0 := by
    have hsum_fin : ∑ i : Fin w.length, twoGapStepCap M P (w.get i) = 1 := by
      rw [← List.sum_ofFn]
      have hof : List.ofFn (fun i : Fin w.length => twoGapStepCap M P (w.get i)) =
          w.map (twoGapStepCap M P) := by
        apply List.ext_getElem (by simp) (fun n h1 h2 => by simp)
      rw [hof, hsum1]
    have hex : ∃ idx₁ : Fin w.length, 0 < twoGapStepCap M P (w.get idx₁) := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin w.length, twoGapStepCap M P (w.get i) = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨idx₁, hpos⟩ := hex
    have hsplit_sum := Finset.add_sum_erase Finset.univ (fun i : Fin w.length => twoGapStepCap M P (w.get i))
      (Finset.mem_univ idx₁)
    rw [hsum_fin] at hsplit_sum
    have h1 : twoGapStepCap M P (w.get idx₁) = 1 := by omega
    have hrest0 : ∑ i ∈ Finset.univ.erase idx₁, twoGapStepCap M P (w.get i) = 0 := by omega
    refine ⟨idx₁, h1, fun j hj => ?_⟩
    exact Finset.sum_eq_zero_iff.mp hrest0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  obtain ⟨idx₁, hcap1, hcap0⟩ := huniq_step
  -- Helper: given a rotated circuit `w'` with `k_rem ∈ {1, 2, 3}` whose steps `k_rem .. L - 1`
  -- all have `twoGapStepCap = 0`, `stepSrc (w'.get k_rem) ∈ P`, and `stepSrc (w'.get 0) ∈ P`,
  -- extract the unique mark `v ∈ S`, cyclic fan `fanF`, and `U_v ∈ {U, Uᶜ}`!
  have hbuild_fan : ∀ (rot : Fin w.length) (k_rem : ℕ) (hk_pos : 1 ≤ k_rem) (hfan_ge2 : k_rem + 2 ≤ w.length),
      let w' := w.drop rot.1 ++ w.take rot.1
      let hLpos := List.length_pos_of_ne_nil hsc.1
      let ver : ℕ → M.Vertex := fun n =>
        stepSrc M.src M.tgt (w'.get ⟨n % w'.length, Nat.mod_lt _ (by rw [(simpleCircuit_rotate M hsc rot).1]; exact hLpos)⟩)
      (∀ j : Fin w.length, k_rem ≤ j.1 →
        twoGapStepCap M P (w'.get ⟨j.1, by rw [(simpleCircuit_rotate M hsc rot).1]; exact j.2⟩) = 0) →
      ver k_rem ∈ P → ver 0 ∈ P →
      ∃ (v : M.Vertex) (U_v : Finset M.Face) (fanF : Fin (w'.length - k_rem) → M.Face),
        (U_v = U ∨ U_v = Uᶜ) ∧ v ∈ S ∧
        v ∈ intVerts M.toCombMap U_v (w'.map (stepSrc M.src M.tgt)).toFinset ∧
        DirArc M v (ver k_rem) ∧ DirArc M v (ver 0) ∧
        (∀ j : Fin (w'.length - k_rem),
          faceVerts M.toCombMap (fanF j) =
            {v,
             stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1) % w'.length, Nat.mod_lt _ (by rw [(simpleCircuit_rotate M hsc rot).1]; exact hLpos)⟩),
             stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1 + 1) % w'.length, Nat.mod_lt _ (by rw [(simpleCircuit_rotate M hsc rot).1]; exact hLpos)⟩)} ∧
          3 ∣ faceLoad M (fanF j)) := by
    intro rot k_rem hk_pos hfan_ge2 w' hLpos ver hzero hrP hpP
    obtain ⟨hlen', hsc', hmem', hfin', _, _⟩ := simpleCircuit_rotate M hsc rot
    change w'.length = w.length at hlen'
    have hLpos' : 0 < w'.length := hlen'.symm ▸ hLpos
    have hord' : ∀ x ∈ w'.map (stepSrc M.src M.tgt), x ∉ S := fun x hx =>
      hord x (List.mem_toFinset.mp (hfin' ▸ List.mem_toFinset.mpr hx))
    have hver_ord : ∀ n : ℕ, ver n ∉ S := fun n =>
      hord' (ver n) (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
    have hver_inj : ∀ a b : ℕ, a < w'.length → b < w'.length → ver a = ver b → a = b := by
      intro a b ha hb heq
      have hinj := List.nodup_iff_injective_get.mp hsc'.2.2.1
      have h1 : (w'.map (stepSrc M.src M.tgt)).get ⟨a, by simp [ha]⟩ =
          (w'.map (stepSrc M.src M.tgt)).get ⟨b, by simp [hb]⟩ := by
        simp only [List.get_eq_getElem, List.getElem_map]
        simpa [ver, List.get_eq_getElem, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using heq
      exact congrArg Fin.val (hinj h1)
    -- Step-by-step alternation on `k_rem .. w'.length - 1`:
    have hstep0 : ∀ j : ℕ, j < w'.length - k_rem →
        (ver (k_rem + j) ∈ P → ver (k_rem + j + 1) ∉ P ∧ DirArc M (ver (k_rem + j)) (ver (k_rem + j + 1))) ∧
        (ver (k_rem + j) ∉ P → ver (k_rem + j + 1) ∈ P ∧ DirArc M (ver (k_rem + j + 1)) (ver (k_rem + j))) := by
      intro j hj
      let idx : Fin w'.length := ⟨k_rem + j, by omega⟩
      have h0 : twoGapStepCap M P (w'.get idx) = 0 := hzero ⟨k_rem + j, by omega⟩ (by dsimp only; omega)
      obtain ⟨hsP, htP⟩ := (twoGapStepCap_eq_zero_iff M P (w'.get idx)).mp h0
      have hsrc : stepSrc M.src M.tgt (w'.get idx) = ver (k_rem + j) := by
        simp only [ver, idx, Nat.mod_eq_of_lt (show k_rem + j < w'.length by omega)]
      have hdst : stepDst M.src M.tgt (w'.get idx) = ver (k_rem + j + 1) :=
        closed_walk_get_succ hsc'.1 hsc'.2.1 idx.1 idx.2
      cases hb : (w'.get idx).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hsrc hdst
      · exact ⟨fun _ => ⟨hdst ▸ htP, ⟨(w'.get idx).1, hsrc, hdst⟩⟩, fun h => (h (hsrc ▸ hsP)).elim⟩
      · exact ⟨fun h => (htP (hsrc.symm ▸ h)).elim, fun _ => ⟨hdst ▸ hsP, ⟨(w'.get idx).1, hdst, hsrc⟩⟩⟩
    have halt : ∀ j : ℕ, j ≤ w'.length - k_rem →
        (Even j → ver (k_rem + j) ∈ P) ∧ (¬ Even j → ver (k_rem + j) ∉ P) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨fun _ => by simpa using hrP, fun h => (h ⟨0, rfl⟩).elim⟩
      | succ j ih =>
        intro hj
        obtain ⟨hihE, hihO⟩ := ih (by omega)
        obtain ⟨hP1, hP2⟩ := hstep0 j (by omega)
        refine ⟨fun hEv => ?_, fun hOdd => ?_⟩
        · have hjOdd : ¬ Even j := fun ⟨t, ht⟩ => by rcases hEv with ⟨t', ht'⟩; omega
          exact (hP2 (hihO hjOdd)).1
        · have hjEv : Even j := by rcases Nat.even_or_odd j with h | ⟨t, ht⟩; exact h; exact (hOdd ⟨t + 1, by omega⟩).elim
          exact (hP1 (hihE hjEv)).1
    -- `w'.length - k_rem` MUST be even because `ver (k_rem + (w'.length - k_rem)) = ver 0 ∈ P`!
    have hfan_even : Even (w'.length - k_rem) := by
      by_contra hodd
      have hnotP := (halt (w'.length - k_rem) le_rfl).2 hodd
      have heq0 : ver (k_rem + (w'.length - k_rem)) = ver 0 := by
        simp only [ver, show k_rem + (w'.length - k_rem) = w'.length by omega, Nat.mod_self, Nat.zero_mod]
      exact hnotP (heq0 ▸ hpP)
    obtain ⟨m, hm_eq⟩ := hfan_even
    have hm_pos : 1 ≤ m := by omega
    -- Extract the mark `v ∈ S` of `ver k_rem ∈ P`, and prove `DirArc M v (ver (k_rem + 2 * t))` for ALL `t ≤ m`!
    obtain ⟨v, hvS, hvr_arc⟩ := (mem_outNeighbors_iff M S (ver k_rem)).mp hrP
    have hall_v : ∀ t : ℕ, t ≤ m → DirArc M v (ver (k_rem + 2 * t)) := by
      intro t
      induction t with
      | zero => intro _; simpa using hvr_arc
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have h2tP : ver (k_rem + 2 * t) ∈ P := (halt (2 * t) (by omega)).1 ⟨t, by omega⟩
        have h2t1_nP := ((hstep0 (2 * t) (by omega)).1 h2tP).1
        have ha1 := ((hstep0 (2 * t) (by omega)).1 h2tP).2
        have h2t2P := ((hstep0 (2 * t + 1) (by omega)).2 h2t1_nP).1
        have ha2 := ((hstep0 (2 * t + 1) (by omega)).2 h2t1_nP).2
        obtain ⟨v', hv'S, hv'_arc⟩ := (mem_outNeighbors_iff M S _).mp h2t2P
        have heq_v : v = v' := outNeighbor_mark_eq_of_shared_neighbor hdist5 hvS hv'S hprev hv'_arc
          (dirArc_to_undirAdj ha1) (undirAdj_symm (dirArc_to_undirAdj ha2))
        subst heq_v
        simpa [show k_rem + 2 * (t + 1) = k_rem + (2 * t + 1) + 1 by omega] using hv'_arc
    have hvp_arc : DirArc M v (ver 0) := by
      have h := hall_v m le_rfl
      have heq0 : ver (k_rem + 2 * m) = ver 0 := by
        simp only [ver, show k_rem + 2 * m = w'.length by omega, Nat.mod_self, Nat.zero_mod]
      exact heq0 ▸ h
    -- For each `t < m`, apply `two_step_cyclic_fan_pair` to `(v, ver (k_rem + 2*t), ver (k_rem + 2*t + 1), ver (k_rem + 2*t + 2))`!
    have hpair_faces : ∀ t : Fin m,
        ∃ f₁ f₂ : M.Face,
          faceVerts M.toCombMap f₁ = {v, ver (k_rem + 2 * t.1), ver (k_rem + 2 * t.1 + 1)} ∧
          faceVerts M.toCombMap f₂ = {v, ver (k_rem + 2 * t.1 + 1), ver (k_rem + 2 * t.1 + 2)} ∧
          3 ∣ faceLoad M f₁ ∧ 3 ∣ faceLoad M f₂ := by
      intro t
      have h2tP : ver (k_rem + 2 * t.1) ∈ P := (halt (2 * t.1) (by omega)).1 ⟨t.1, by omega⟩
      have h2t1_nP := ((hstep0 (2 * t.1) (by omega)).1 h2tP).1
      have ha1 := ((hstep0 (2 * t.1) (by omega)).1 h2tP).2
      have ha2 := ((hstep0 (2 * t.1 + 1) (by omega)).2 h2t1_nP).2
      have hne_ab : ver (k_rem + 2 * t.1) ≠ ver (k_rem + 2 * t.1 + 1) := fun h => by
        have := hver_inj (k_rem + 2 * t.1) (k_rem + 2 * t.1 + 1) (by omega) (by omega) h; omega
      have hne_ac : ver (k_rem + 2 * t.1) ≠ ver (k_rem + 2 * t.1 + 2) := fun h => by
        by_cases hlt : k_rem + 2 * t.1 + 2 < w'.length
        · have := hver_inj _ _ (by omega) hlt h; omega
        · have hL : k_rem + 2 * t.1 + 2 = w'.length := by omega
          have heq0 : ver (k_rem + 2 * t.1 + 2) = ver 0 := by simp only [ver, hL, Nat.mod_self, Nat.zero_mod]
          rw [heq0] at h; have := hver_inj _ 0 (by omega) hLpos' h; omega
      have hne_bc : ver (k_rem + 2 * t.1 + 1) ≠ ver (k_rem + 2 * t.1 + 2) := fun h => by
        by_cases hlt : k_rem + 2 * t.1 + 2 < w'.length
        · have := hver_inj _ _ (by omega) hlt h; omega
        · have hL : k_rem + 2 * t.1 + 2 = w'.length := by omega
          have heq0 : ver (k_rem + 2 * t.1 + 2) = ver 0 := by simp only [ver, hL, Nat.mod_self, Nat.zero_mod]
          rw [heq0] at h; have := hver_inj _ 0 (by omega) hLpos' h; omega
      obtain ⟨_, f₁, f₂, _, hfv1, hfv2, hc1, hc2⟩ :=
        two_step_cyclic_fan_pair hconn hP hS hmin2 htri hV4 hno4 hcov hvS
          (hver_ord _) (hver_ord _) (hver_ord _) hne_ab hne_ac hne_bc
          (hall_v t.1 (by omega))
          (by simpa [show k_rem + 2 * (t.1 + 1) = k_rem + 2 * t.1 + 2 by omega] using hall_v (t.1 + 1) (by omega))
          ha1 (by simpa [show k_rem + (2 * t.1 + 1) + 1 = k_rem + 2 * t.1 + 2 by omega, add_assoc] using ha2)
          h2t1_nP
      exact ⟨f₁, f₂, hfv1, hfv2, hc1, hc2⟩
    let fanF : Fin (w'.length - k_rem) → M.Face := fun j =>
      let t : Fin m := ⟨j.1 / 2, by omega⟩
      if j.1 % 2 = 0 then (hpair_faces t).choose else (hpair_faces t).choose_spec.choose
    have hfan_spec : ∀ j : Fin (w'.length - k_rem),
        faceVerts M.toCombMap (fanF j) =
          {v,
           stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1) % w'.length, Nat.mod_lt _ hLpos'⟩),
           stepSrc M.src M.tgt (w'.get ⟨(k_rem + j.1 + 1) % w'.length, Nat.mod_lt _ hLpos'⟩)} ∧
        3 ∣ faceLoad M (fanF j) := by
      intro j
      let t : Fin m := ⟨j.1 / 2, by omega⟩
      dsimp only [fanF]
      by_cases hpar : j.1 % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hs := (hpair_faces t).choose_spec.choose_spec
        have h2t : 2 * (j.1 / 2) = j.1 := by omega
        exact ⟨by simpa [t, ver, h2t] using hs.1, hs.2.2.1⟩
      · simp only [hpar, ↓reduceIte]
        have hs := (hpair_faces t).choose_spec.choose_spec
        have h1 : k_rem + 2 * (j.1 / 2) + 1 = k_rem + j.1 := by omega
        have h2 : k_rem + 2 * (j.1 / 2) + 2 = k_rem + j.1 + 1 := by omega
        exact ⟨by simpa [t, ver, h1, h2] using hs.2.1, hs.2.2.2⟩
    have hv_notB' : v ∉ (w'.map (stepSrc M.src M.tgt)).toFinset := fun h =>
      hord' v (List.mem_toFinset.mp h) hvS
    by_cases hvU : v ∈ intVerts M.toCombMap U (w'.map (stepSrc M.src M.tgt)).toFinset
    · exact ⟨v, U, fanF, Or.inl rfl, hvS, hvU, hvr_arc, hvp_arc, hfan_spec⟩
    · have hvUc : v ∈ intVerts M.toCombMap Uᶜ (w'.map (stepSrc M.src M.tgt)).toFinset :=
        (intVerts_compl_iff (hfin'.symm ▸ hCS_U) hv_notB').mpr hvU
      exact ⟨v, Uᶜ, fanF, Or.inr rfl, hvS, hvUc, hvr_arc, hvp_arc, hfan_spec⟩
  -- Helper: crossing invariance for any rotated circuit `w'` and `U_v ∈ {U, Uᶜ}`.
  have hcross_rot : ∀ (rot : Fin w.length) (U_v : Finset M.Face), (U_v = U ∨ U_v = Uᶜ) →
      ∀ e : M.FwdDarts, (M.faceOf e.1 ∈ U_v ↔ M.faceOf (M.α e.1) ∉ U_v) ↔
        e ∈ (w.drop rot.1 ++ w.take rot.1).map Prod.fst := by
    intro rot U_v hUv e
    have hmem_rot : e ∈ (w.drop rot.1 ++ w.take rot.1).map Prod.fst ↔ e ∈ w.map Prod.fst := by
      simp only [List.mem_map]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, ((simpleCircuit_rotate M hsc rot).2.2.1 s).mp hs, h⟩,
        fun ⟨s, hs, h⟩ => ⟨s, ((simpleCircuit_rotate M hsc rot).2.2.1 s).mpr hs, h⟩⟩
    rw [hmem_rot, ← hU_cross e]
    rcases hUv with rfl | rfl
    · exact Iff.rfl
    · simp only [Finset.mem_compl]; tauto
  -- Now rotate `idx₁` to index `0` and split on the 3 possible unit-cost steps `twoGapStepCap = 1`!
  obtain ⟨hlen0, hsc0, _, hfin0, hget0, _⟩ := simpleCircuit_rotate M hsc idx₁
  let w0 := w.drop idx₁.1 ++ w.take idx₁.1
  have hlen0' : w0.length = w.length := hlen0
  have hLpos : 0 < w.length := List.length_pos_of_ne_nil hsc.1
  have hLpos0 : 0 < w0.length := hlen0'.symm ▸ hLpos
  have hstep0_cap1 : twoGapStepCap M P (w0.get ⟨0, hLpos0⟩) = 1 := by
    have hg := hget0 ⟨0, hLpos⟩
    have hmod : (idx₁.1 + 0) % w.length = idx₁.1 := by simp [Nat.mod_eq_of_lt idx₁.2]
    have h0eq : w0.get ⟨0, hLpos0⟩ = w.get idx₁ := by
      convert hg using 2; exact Fin.ext hmod.symm
    rw [h0eq]; exact hcap1
  have hrest0_cap0 : ∀ j : Fin w.length, 1 ≤ j.1 →
      twoGapStepCap M P (w0.get ⟨j.1, hlen0'.symm ▸ j.2⟩) = 0 := by
    intro j hj
    have hg := hget0 j
    have hne : (⟨(idx₁.1 + j.1) % w.length, Nat.mod_lt _ hLpos⟩ : Fin w.length) ≠ idx₁ := by
      intro h; have hv : (idx₁.1 + j.1) % w.length = idx₁.1 := congrArg Fin.val h
      by_cases hlt : idx₁.1 + j.1 < w.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsub : (idx₁.1 + j.1) % w.length = idx₁.1 + j.1 - w.length := by
          have h1 : idx₁.1 + j.1 = (idx₁.1 + j.1 - w.length) + w.length := by omega
          conv_lhs => rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by have := idx₁.2; have := j.2; omega)
        rw [hsub] at hv; have := j.2; omega
    have hjeq : w0.get ⟨j.1, hlen0'.symm ▸ j.2⟩ = w.get ⟨(idx₁.1 + j.1) % w.length, Nat.mod_lt _ hLpos⟩ := by
      convert hg
    rw [hjeq]; exact hcap0 _ hne
  let ver0 : ℕ → M.Vertex := fun n => stepSrc M.src M.tgt (w0.get ⟨n % w0.length, Nat.mod_lt _ hLpos0⟩)
  have hdst0 : stepDst M.src M.tgt (w0.get ⟨0, hLpos0⟩) = ver0 1 :=
    closed_walk_get_succ hsc0.1 hsc0.2.1 0 hLpos0
  rcases (twoGapStepCap_eq_one_iff M P (w0.get ⟨0, hLpos0⟩)).mp hstep0_cap1 with
    ⟨hsf, hiffP⟩ | ⟨hst, hs_nP, ht_P⟩
  · by_cases hpP : M.src (w0.get ⟨0, hLpos0⟩).1 ∈ P
    · -- **CASE 1:** `ver0 0 ∈ P`, `ver0 1 ∈ P`, forward `ver0 0 → ver0 1` (`k_rem = 1`, window length `3`)!
      have hrP : M.tgt (w0.get ⟨0, hLpos0⟩).1 ∈ P := hiffP.mp hpP
      have hv0_eq : ver0 0 = M.src (w0.get ⟨0, hLpos0⟩).1 := by
        simp only [ver0, Nat.zero_mod, stepSrc, hsf, Bool.false_eq_true, ↓reduceIte]
      have hv1_eq : ver0 1 = M.tgt (w0.get ⟨0, hLpos0⟩).1 := by
        rw [← hdst0]; simp only [stepDst, hsf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v, U_v, fanF, hUv, hvS, hv_int, hvr, hvp, hfan_spec⟩ :=
        hbuild_fan idx₁ 1 (by omega) (by omega) hrest0_cap0
          (by change ver0 1 ∈ P; rw [hv1_eq]; exact hrP)
          (by change ver0 0 ∈ P; rw [hv0_eq]; exact hpP)
      obtain ⟨hF_sub, hPolyW, hy1_out, hemp_imp⟩ :=
        fan_disk_subtraction_shore hS hmin2 htri hsc0 (hcross_rot idx₁ U_v hUv)
          (k_rem := 1) (by omega) (by omega) hv_int fanF (fun j => (hfan_spec j).1)
      set U_W := U_v \ Finset.univ.image fanF
      set wV : Fin 3 → M.Vertex := fun i => if i.1 = 0 then v else ver0 (i.1 - 1)
      have hempW : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅ := by
        have hB3 : (Finset.univ.image wV).card ≤ 4 := by
          rw [Finset.card_image_of_injective _ hPolyW.1]; simp
        rcases hno4 _ U_W hB3 (isCycleShore_of_isCyclicPolygonShore hPolyW) with h | h
        · exact h
        · rw [h] at hy1_out; exact (Finset.notMem_empty _ hy1_out).elim
      have hint_eq := hemp_imp hempW
      obtain ⟨f_star, hf_mem, hf_def, hf_inc, hf_uniq⟩ :=
        empty_window_three_unique_defect hS hmin2 htri hPolyW hempW hvp hvr
      refine ⟨U_v, v, hUv, hvS, hfin0 ▸ hint_eq,
        defective_faces_at_mark_of_cyclic_fan_and_window hv_int
          (fun f hf => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact (hfan_spec j).2)
          hf_mem hf_def hf_inc hf_uniq⟩
    · -- **CASE 3:** `ver0 0 ∉ P`, `ver0 1 ∉ P`, forward `ver0 0 → ver0 1` (`k_rem = 3`, window length `5`)!
      -- Rotate ONE step back to `rot3 := (idx₁ + L - 1) % L` so remainder is indices `0, 1, 2` (`p, x, y, r`)!
      have hy_nP : M.tgt (w0.get ⟨0, hLpos0⟩).1 ∉ P := fun h => hpP (hiffP.mpr h)
      let rot3 : Fin w.length := ⟨(idx₁.1 + w.length - 1) % w.length, Nat.mod_lt _ hLpos⟩
      obtain ⟨hlen3, hsc3, _, hfin3, hget3, _⟩ := simpleCircuit_rotate M hsc rot3
      let w3 := w.drop rot3.1 ++ w.take rot3.1
      have hlen3' : w3.length = w.length := hlen3
      have hLpos3 : 0 < w3.length := hlen3'.symm ▸ hLpos
      let ver3 : ℕ → M.Vertex := fun n => stepSrc M.src M.tgt (w3.get ⟨n % w3.length, Nat.mod_lt _ hLpos3⟩)
      have hrot3_shift : ∀ j : Fin w.length,
          w3.get ⟨j.1, hlen3'.symm ▸ j.2⟩ =
          w.get ⟨(idx₁.1 + w.length - 1 + j.1) % w.length, Nat.mod_lt _ hLpos⟩ := by
        intro j
        have hg := hget3 j
        have hmod : ((idx₁.1 + w.length - 1) % w.length + j.1) % w.length =
            (idx₁.1 + w.length - 1 + j.1) % w.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        convert hg using 2; exact Fin.ext hmod.symm
      have hcap0_w3 : ∀ j : Fin w.length, j.1 ≠ 1 →
          twoGapStepCap M P (w3.get ⟨j.1, hlen3'.symm ▸ j.2⟩) = 0 := by
        intro j hj1
        rw [hrot3_shift j]
        refine hcap0 _ ?_
        intro heq
        have hv : (idx₁.1 + w.length - 1 + j.1) % w.length = idx₁.1 := congrArg Fin.val heq
        have h1 : (idx₁.1 + w.length - 1 + j.1) % w.length = (idx₁.1 + (j.1 + w.length - 1)) % w.length := by
          congr 1; omega
        rw [h1] at hv
        have hjlt := j.2; have hilt := idx₁.2
        by_cases hj0 : j.1 = 0
        · rw [hj0] at hv
          have h2 : (idx₁.1 + (0 + w.length - 1)) % w.length =
              if idx₁.1 = 0 then w.length - 1 else idx₁.1 - 1 := by
            by_cases h0 : idx₁.1 = 0
            · simp [h0, Nat.mod_eq_of_lt (show w.length - 1 < w.length by omega)]
            · simp only [h0, ↓reduceIte]
              have : idx₁.1 + (0 + w.length - 1) = (idx₁.1 - 1) + w.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2] at hv; split_ifs at hv <;> omega
        · have hge : w.length ≤ j.1 + w.length - 1 := by omega
          have h2 : (idx₁.1 + (j.1 + w.length - 1)) % w.length = (idx₁.1 + (j.1 - 1)) % w.length := by
            have : idx₁.1 + (j.1 + w.length - 1) = (idx₁.1 + (j.1 - 1)) + w.length := by omega
            rw [this, Nat.add_mod_right]
          rw [h2] at hv
          by_cases hlt : idx₁.1 + (j.1 - 1) < w.length
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hsub : (idx₁.1 + (j.1 - 1)) % w.length = idx₁.1 + (j.1 - 1) - w.length := by
              have : idx₁.1 + (j.1 - 1) = (idx₁.1 + (j.1 - 1) - w.length) + w.length := by omega
              conv_lhs => rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
            rw [hsub] at hv; omega
      -- Step `1` of `w3` equals `w.get idx₁ = w0.get 0`!
      have hw3_1 : w3.get ⟨1, by omega⟩ = w0.get ⟨0, hLpos0⟩ := by
        have h1 := hrot3_shift ⟨1, by omega⟩
        have hmod1 : (idx₁.1 + w.length - 1 + 1) % w.length = idx₁.1 := by
          have : idx₁.1 + w.length - 1 + 1 = idx₁.1 + w.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt idx₁.2]
        have hg0 := hget0 ⟨0, hLpos⟩
        have hmod0 : (idx₁.1 + 0) % w.length = idx₁.1 := by simp [Nat.mod_eq_of_lt idx₁.2]
        have h0eq : w0.get ⟨0, hLpos0⟩ = w.get idx₁ := by convert hg0 using 2; exact Fin.ext hmod0.symm
        rw [h0eq]; convert h1 using 2; exact Fin.ext hmod1.symm
      -- Extract `x = ver3 1 ∉ P`, `y = ver3 2 ∉ P`, `x → y`, `p = ver3 0 ∈ P`, `p → x`, `r = ver3 3 ∈ P`, `r → y`!
      have hx_eq : ver3 1 = M.src (w0.get ⟨0, hLpos0⟩).1 := by
        simp only [ver3, Nat.mod_eq_of_lt (show 1 < w3.length by omega), hw3_1, stepSrc, hsf, Bool.false_eq_true, ↓reduceIte]
      have hy_eq : ver3 2 = M.tgt (w0.get ⟨0, hLpos0⟩).1 := by
        have hd1 := closed_walk_get_succ hsc3.1 hsc3.2.1 1 (by omega)
        simp only [ver3]
        rw [← hd1, hw3_1]; simp only [stepDst, hsf, Bool.false_eq_true, ↓reduceIte]
      have hx_nP : ver3 1 ∉ P := hx_eq ▸ hpP
      have hy_nP : ver3 2 ∉ P := hy_eq ▸ hy_nP
      have hxy_arc : DirArc M (ver3 1) (ver3 2) := ⟨(w0.get ⟨0, hLpos0⟩).1, hx_eq.symm, hy_eq.symm⟩
      -- Step `0` (`ver3 0` to `ver3 1 ∉ P`) has cost `0`: forces `ver3 0 ∈ P` and `ver3 0 → ver3 1`!
      have hpx_info : ver3 0 ∈ P ∧ DirArc M (ver3 0) (ver3 1) := by
        obtain ⟨hsP, htP⟩ := (twoGapStepCap_eq_zero_iff M P _).mp (hcap0_w3 ⟨0, hLpos⟩ (by simp))
        have hs0 : stepSrc M.src M.tgt (w3.get ⟨0, hLpos3⟩) = ver3 0 := by simp [ver3]
        have hd0 : stepDst M.src M.tgt (w3.get ⟨0, hLpos3⟩) = ver3 1 :=
          closed_walk_get_succ hsc3.1 hsc3.2.1 0 hLpos3
        cases hb : (w3.get ⟨0, hLpos3⟩).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs0 hd0
        · exact ⟨hs0 ▸ hsP, ⟨(w3.get ⟨0, hLpos3⟩).1, hs0, hd0⟩⟩
        · exact (hx_nP (hd0 ▸ hsP)).elim
      -- Step `2` (`ver3 2 ∉ P` to `ver3 3`) has cost `0`: forces `ver3 3 ∈ P` and `ver3 3 → ver3 2`!
      have hry_info : ver3 3 ∈ P ∧ DirArc M (ver3 3) (ver3 2) := by
        obtain ⟨hsP, htP⟩ := (twoGapStepCap_eq_zero_iff M P _).mp (hcap0_w3 ⟨2, by omega⟩ (by simp))
        have hs2 : stepSrc M.src M.tgt (w3.get ⟨2, by omega⟩) = ver3 2 := by
          dsimp only [ver3]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
        have hd2 : stepDst M.src M.tgt (w3.get ⟨2, by omega⟩) = ver3 3 :=
          closed_walk_get_succ hsc3.1 hsc3.2.1 2 (by omega)
        cases hb : (w3.get ⟨2, by omega⟩).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs2 hd2
        · exact (hy_nP (hs2 ▸ hsP)).elim
        · exact ⟨hd2 ▸ hsP, ⟨(w3.get ⟨2, by omega⟩).1, hd2, hs2⟩⟩
      obtain ⟨v, U_v, fanF, hUv, hvS, hv_int, hvr, hvp, hfan_spec⟩ :=
        hbuild_fan rot3 3 (by omega) (by omega) (fun j hj => hcap0_w3 j (by omega))
          hry_info.1 hpx_info.1
      obtain ⟨hF_sub, hPolyW, hy1_out, hemp_imp⟩ :=
        fan_disk_subtraction_shore hS hmin2 htri hsc3 (hcross_rot rot3 U_v hUv)
          (k_rem := 3) (by omega) (by omega) hv_int fanF (fun j => (hfan_spec j).1)
      set U_W := U_v \ Finset.univ.image fanF
      set wV : Fin 5 → M.Vertex := fun i => if i.1 = 0 then v else ver3 (i.1 - 1)
      have hord3 : ∀ n : ℕ, ver3 n ∉ S := fun n =>
        hord (ver3 n) (List.mem_toFinset.mp (hfin3 ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)))
      -- Since `¬ HasBadChordlessPentagon M S`, `wV` MUST have a chord!
      have hhas_chord : ∃ ci cj : Fin 5, ci ≠ cj ∧
          finSuccMod (by decide : 0 < 5) ci ≠ cj ∧
          finSuccMod (by decide : 0 < 5) cj ≠ ci ∧
          UndirAdj M.toCombMap (wV ci) (wV cj) := by
        by_contra hnone; push Not at hnone
        exact hnoBadPent ⟨wV, U_W, hPolyW, hvS, hord3 0, hord3 1, hord3 2, hord3 3,
          hvp, hpx_info.2, hxy_arc, hry_info.2, hvr, hnone⟩
      obtain ⟨ci, cj, hcij, hc1, hc2, hchord⟩ := hhas_chord
      have hempW : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅ :=
        chorded_pentagon_empty_side hconn hP hS hno4 hPolyW hcij hc1 hc2 hchord ⟨ver3 4, hy1_out⟩
      have hint_eq := hemp_imp hempW
      obtain ⟨f_star, hf_mem, hf_def, hf_inc, hf_uniq⟩ :=
        empty_window_five_unique_defect hconn hP hS hmin2 htri hV4 hcov hPolyW hempW
          hvS (hord3 0) (hord3 1) (hord3 2) (hord3 3) hx_nP hy_nP
          hvp hpx_info.2 hxy_arc hry_info.2 hvr
      refine ⟨U_v, v, hUv, hvS, hfin3 ▸ hint_eq,
        defective_faces_at_mark_of_cyclic_fan_and_window hv_int
          (fun f hf => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact (hfan_spec j).2)
          hf_mem hf_def hf_inc hf_uniq⟩
  · -- **CASE 2:** `ver0 0 ∈ P`, `ver0 1 ∉ P`, backward `ver0 1 → ver0 0` (`k_rem = 2`, window length `4`)!
    have hv0_eq : ver0 0 = M.tgt (w0.get ⟨0, hLpos0⟩).1 := by
      simp only [ver0, Nat.zero_mod, stepSrc, hst, ↓reduceIte]
    have hv1_eq : ver0 1 = M.src (w0.get ⟨0, hLpos0⟩).1 := by
      rw [← hdst0]; simp only [stepDst, hst, ↓reduceIte]
    have hpP : ver0 0 ∈ P := hv0_eq ▸ ht_P
    have hx_nP : ver0 1 ∉ P := hv1_eq ▸ hs_nP
    have hxp_arc : DirArc M (ver0 1) (ver0 0) := ⟨(w0.get ⟨0, hLpos0⟩).1, hv1_eq.symm, hv0_eq.symm⟩
    -- Step `1` (`ver0 1 ∉ P` to `ver0 2`) has cost `0`: forces `ver0 2 ∈ P` and `ver0 2 → ver0 1`!
    have hrx_info : ver0 2 ∈ P ∧ DirArc M (ver0 2) (ver0 1) := by
      obtain ⟨hsP, htP⟩ := (twoGapStepCap_eq_zero_iff M P _).mp (hrest0_cap0 ⟨1, by omega⟩ (by dsimp only; omega))
      have hs1 : stepSrc M.src M.tgt (w0.get ⟨1, by omega⟩) = ver0 1 := by
        dsimp only [ver0]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hd1 : stepDst M.src M.tgt (w0.get ⟨1, by omega⟩) = ver0 2 :=
        closed_walk_get_succ hsc0.1 hsc0.2.1 1 (by omega)
      cases hb : (w0.get ⟨1, by omega⟩).2 <;> simp only [stepSrc, stepDst, hb, Bool.false_eq_true, ↓reduceIte] at hs1 hd1
      · exact (hx_nP (hs1 ▸ hsP)).elim
      · exact ⟨hd1 ▸ hsP, ⟨(w0.get ⟨1, by omega⟩).1, hd1, hs1⟩⟩
    obtain ⟨v, U_v, fanF, hUv, hvS, hv_int, hvr, hvp, hfan_spec⟩ :=
      hbuild_fan idx₁ 2 (by omega) (by omega) (fun j hj => hrest0_cap0 j (by omega))
        hrx_info.1 hpP
    obtain ⟨hF_sub, hPolyW, hy1_out, hemp_imp⟩ :=
      fan_disk_subtraction_shore hS hmin2 htri hsc0 (hcross_rot idx₁ U_v hUv)
        (k_rem := 2) (by omega) (by omega) hv_int fanF (fun j => (hfan_spec j).1)
    set U_W := U_v \ Finset.univ.image fanF
    set wV : Fin 4 → M.Vertex := fun i => if i.1 = 0 then v else ver0 (i.1 - 1)
    have hempW : intVerts M.toCombMap U_W (Finset.univ.image wV) = ∅ := by
      have hB4 : (Finset.univ.image wV).card ≤ 4 := by
        rw [Finset.card_image_of_injective _ hPolyW.1]; simp
      rcases hno4 _ U_W hB4 (isCycleShore_of_isCyclicPolygonShore hPolyW) with h | h
      · exact h
      · rw [h] at hy1_out; exact (Finset.notMem_empty _ hy1_out).elim
    have hint_eq := hemp_imp hempW
    obtain ⟨f_star, hf_mem, hf_def, hf_inc, hf_uniq⟩ :=
      empty_window_four_unique_defect hconn hS hmin2 htri hV4 hPolyW hempW
        hvS hx_nP hvp hxp_arc hrx_info.2 hvr
    refine ⟨U_v, v, hUv, hvS, hfin0 ▸ hint_eq,
      defective_faces_at_mark_of_cyclic_fan_and_window hv_int
        (fun f hf => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf; exact (hfan_spec j).2)
        hf_mem hf_def hf_inc hf_uniq⟩

/-! ### Face-Group Structure under Distance `≥ 5` & Master Core Theorem 2 -/

/-- On a simple triangulation with `∀ u, 2 ≤ deg u` and pairwise mark distance `≥ 5`, every face
is incident to AT MOST ONE mark in `S`. -/
lemma face_at_most_one_mark_of_tri_dist5 {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M S 5)
    {f : M.Face} {m₁ m₂ : M.Vertex} (hm1 : m₁ ∈ S) (hm2 : m₂ ∈ S)
    (h1 : FaceIncident M m₁ f) (h2 : FaceIncident M m₂ f) : m₁ = m₂ := by
  by_contra hne
  have hadj : UndirAdj M m₁ m₂ :=
    undirAdj_of_mem_faceVerts hS hmin htri hne
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  exact hdist5 m₁ hm1 m₂ hm2 hne 1 (by decide)
    ⟨fun j => if j = 0 then m₁ else m₂, rfl, rfl, fun j hj => by interval_cases j; exact hadj⟩

/-- Canonical contracted face group containing all faces incident to vertex `m`. -/
noncomputable def markGroup (M : OrientedCombMap D) (S : Finset M.Vertex) (m : M.Vertex) :
    FaceGroup M S :=
  groupOf M S (exists_faceIncident_of_vert M.toCombMap m).choose

/-- Exact structure of `FaceGroup M S` on a simple triangulation with `∀ u, 2 ≤ deg u` and
pairwise mark distance `≥ 5`:
1. Every face incident to `m ∈ S` maps to `markGroup M S m`.
2. `groupFaces M S (markGroup M S m) = {f | FaceIncident M m f}`.
3. `markGroup M S` is injective on `S`.
4. Every non-mark group `G` is a singleton `{f}` whose face `f` avoids `S`.
5. Under `hcov`, every group with nonzero contracted load mod `3` is `markGroup M S m` for some `m ∈ S`! -/
lemma faceGroup_structure_of_dist5 {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u) (htri : IsTriangulation M.toCombMap)
    {S : Finset M.Vertex} (hdist5 : PairwiseDistGe M.toCombMap S 5) :
    (∀ m ∈ S, ∀ f : M.Face, FaceIncident M.toCombMap m f → groupOf M S f = markGroup M S m) ∧
    (∀ m ∈ S, groupFaces M S (markGroup M S m) = Finset.univ.filter (FaceIncident M.toCombMap m)) ∧
    (∀ m₁ ∈ S, ∀ m₂ ∈ S, markGroup M S m₁ = markGroup M S m₂ → m₁ = m₂) ∧
    (∀ G : FaceGroup M S, (∀ m ∈ S, G ≠ markGroup M S m) →
      ∃ f : M.Face, groupFaces M S G = {f} ∧ ∀ m ∈ S, ¬ FaceIncident M.toCombMap m f) := by
  have heqv_inc : ∀ f₁ f₂ : M.Face, Relation.EqvGen (spokeFaceRel M S) f₁ f₂ →
      ∀ m ∈ S, (FaceIncident M.toCombMap m f₁ ↔ FaceIncident M.toCombMap m f₂) := by
    intro f₁ f₂ hrel
    induction hrel with
    | rel a b hab =>
      obtain ⟨e, rfl, rfl⟩ := hab
      obtain ⟨m', hm'S, h1, h2⟩ := spoke_faces_incident_same_mark M S e
      intro m hmS
      constructor
      · intro hma
        have heq := face_at_most_one_mark_of_tri_dist5 hS hmin htri hdist5 hmS hm'S hma h1
        exact heq ▸ h2
      · intro hmb
        have heq := face_at_most_one_mark_of_tri_dist5 hS hmin htri hdist5 hmS hm'S hmb h2
        exact heq ▸ h1
    | refl _ => intro _ _; exact Iff.rfl
    | symm _ _ _ ih => intro m hm; exact (ih m hm).symm
    | trans _ _ _ _ _ ih1 ih2 => intro m hm; exact (ih1 m hm).trans (ih2 m hm)
  have heqv_nomark : ∀ f₁ f₂ : M.Face, Relation.EqvGen (spokeFaceRel M S) f₁ f₂ →
      (∀ m ∈ S, ¬ FaceIncident M.toCombMap m f₂) → f₁ = f₂ := by
    intro f₁ f₂ hrel
    induction hrel with
    | rel a b hab =>
      intro hno
      obtain ⟨e, rfl, rfl⟩ := hab
      obtain ⟨m', hm'S, _, h2⟩ := spoke_faces_incident_same_mark M S e
      exact (hno m' hm'S h2).elim
    | refl _ => intro _; rfl
    | symm a b hab ih =>
      intro hno
      have hno_b : ∀ m ∈ S, ¬ FaceIncident M.toCombMap m b := fun m hm hb =>
        hno m hm ((heqv_inc a b hab m hm).mpr hb)
      exact (ih hno_b).symm
    | trans a b c hab hbc ih1 ih2 =>
      intro hno
      have hbc_eq : b = c := ih2 hno
      subst hbc_eq
      exact ih1 hno
  have h1 : ∀ m ∈ S, ∀ f : M.Face, FaceIncident M.toCombMap m f → groupOf M S f = markGroup M S m :=
    fun m hm f hinc =>
      groupOf_eq_of_faceIncident_mark M S hm hinc (exists_faceIncident_of_vert M.toCombMap m).choose_spec
  have h2 : ∀ m ∈ S, groupFaces M S (markGroup M S m) = Finset.univ.filter (FaceIncident M.toCombMap m) := by
    intro m hm
    ext f
    simp only [mem_groupFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      have hrel := (groupOf_eq_iff M S).mp heq
      exact (heqv_inc _ _ hrel m hm).mpr (exists_faceIncident_of_vert M.toCombMap m).choose_spec
    · exact h1 m hm f
  have h3 : ∀ m₁ ∈ S, ∀ m₂ ∈ S, markGroup M S m₁ = markGroup M S m₂ → m₁ = m₂ := by
    intro m₁ hm1 m₂ hm2 heq
    let f₁ := (exists_faceIncident_of_vert M.toCombMap m₁).choose
    have hf1_inc : FaceIncident M.toCombMap m₁ f₁ := (exists_faceIncident_of_vert M.toCombMap m₁).choose_spec
    have hf1_mem : f₁ ∈ groupFaces M S (markGroup M S m₂) := by
      rw [← heq]; exact mem_groupFaces.mpr rfl
    rw [h2 m₂ hm2] at hf1_mem
    exact face_at_most_one_mark_of_tri_dist5 hS hmin htri hdist5 hm1 hm2 hf1_inc (Finset.mem_filter.mp hf1_mem).2
  have h4 : ∀ G : FaceGroup M S, (∀ m ∈ S, G ≠ markGroup M S m) →
      ∃ f : M.Face, groupFaces M S G = {f} ∧ ∀ m ∈ S, ¬ FaceIncident M.toCombMap m f := by
    intro G hG
    obtain ⟨f, rfl⟩ := groupOf_surjective M S G
    have hno : ∀ m ∈ S, ¬ FaceIncident M.toCombMap m f := fun m hm hinc =>
      hG m hm (h1 m hm f hinc)
    refine ⟨f, ?_, hno⟩
    ext f'
    simp only [mem_groupFaces, Finset.mem_singleton]
    exact ⟨fun h => heqv_nomark f' f ((groupOf_eq_iff M S).mp h) hno, fun h => h ▸ rfl⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: simple maps are loopless and digon-free. -/
lemma simple_hloop_hnd {M : OrientedCombMap D} (hS : M.IsSimpleMap) :
    (∀ e : M.FwdDarts, M.src e ≠ M.tgt e) ∧
    (∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂)) :=
  ⟨fun e => hS.1 e.1, fun e₁ e₂ ⟨h1, h2⟩ => dirArc_asym_of_simple hS ⟨e₁, rfl, rfl⟩ ⟨e₂, h2.symm, h1.symm⟩⟩

/-- Helper: `walkK w ≥ w.length` on any list of signed steps. -/
private lemma walkK_ge_length {M : OrientedCombMap D} (w : List (M.FwdDarts × Bool)) :
    (w.length : ℤ) ≤ walkK w := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, walkK_cons]
    cases s.2 <;> simp [stepK] <;> omega

/-- **All-Residue-One Core Case (`planar_three_marks_all_res_one`):**
When the 3 separated marks `m₀, m₁, m₂ ∈ S` each have contracted load `≡ 1 (mod 3)` (and all
other groups have load `≡ 0 (mod 3)`), Donor Selection + Reduction `(10)` + Unit-Cost
Classification + Theorem 1 yield BOTH exact 2-of-3 linear orders (and 3 dual strong flips) AND a
universal simultaneous 2-dicoloring! -/
private theorem planar_three_marks_all_res_one (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hnoBadPent : ¬ HasBadChordlessPentagon M S)
    {m₀ m₁ m₂ : M.Vertex} (hm0 : m₀ ∈ S) (hm1 : m₁ ∈ S) (hm2 : m₂ ∈ S)
    (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂)
    (hres : (contractedLoad M S (markGroup M S m₀) : ZMod 3) = 1 ∧
            (contractedLoad M S (markGroup M S m₁) : ZMod 3) = 1 ∧
            (contractedLoad M S (markGroup M S m₂) : ZMod 3) = 1 ∧
            ∀ U : FaceGroup M S, U ≠ markGroup M S m₀ → U ≠ markGroup M S m₁ →
              U ≠ markGroup M S m₂ → (contractedLoad M S U : ZMod 3) = 0) :
    let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := (simple_hloop_hnd hS).1
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS' : M.IsSimpleMap,
          (M.toDigraph hS').IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) := by
  have hmin2 : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u := fun u => by have := hmin5 u; omega
  obtain ⟨hloop, hnd⟩ := simple_hloop_hnd hS
  have hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S) := fun e ⟨h1, h2⟩ =>
    hdist5 (M.src e) h1 (M.tgt e) h2 (hloop e) 1 (by decide)
      ⟨fun j => if j = 0 then M.src e else M.tgt e, rfl, rfl, fun j hj => by
        interval_cases j; exact dirArc_to_undirAdj ⟨e, rfl, rfl⟩⟩
  obtain ⟨hgrp_inc, _, hgrp_inj, _⟩ := faceGroup_structure_of_dist5 hS hmin2 htri hdist5
  -- `S = {m₀, m₁, m₂}`!
  have hS_eq : S = {m₀, m₁, m₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset_iff.mpr ⟨hm0, Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩⟩
    · rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]; exact hScard
  -- Select a donor mark `d₀ ∈ S` incident to `≥ 2` defective faces via Euler's formula!
  obtain ⟨d₀, hd0S, hd0_ge2⟩ := exists_mark_with_two_defective_faces M hconn hP hS htri hmin5 S hScard hcov
  -- Permute `{m₀, m₁, m₂}` into `(d₀, d₁, d₂)`!
  have hperm : ∃ d₁ d₂ : M.Vertex, d₁ ∈ S ∧ d₂ ∈ S ∧ d₀ ≠ d₁ ∧ d₀ ≠ d₂ ∧ d₁ ≠ d₂ ∧
      (contractedLoad M S (markGroup M S d₀) : ZMod 3) = 1 ∧
      (contractedLoad M S (markGroup M S d₁) : ZMod 3) = 1 ∧
      (contractedLoad M S (markGroup M S d₂) : ZMod 3) = 1 ∧
      ∀ U : FaceGroup M S, U ≠ markGroup M S d₀ → U ≠ markGroup M S d₁ →
        U ≠ markGroup M S d₂ → (contractedLoad M S U : ZMod 3) = 0 := by
    have hd0_mem : d₀ ∈ ({m₀, m₁, m₂} : Finset M.Vertex) := hS_eq ▸ hd0S
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd0_mem
    rcases hd0_mem with rfl | rfl | rfl
    · exact ⟨m₁, m₂, hm1, hm2, h01, h02, h12, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩
    · exact ⟨m₀, m₂, hm0, hm2, h01.symm, h12, h02, hres.2.1, hres.1, hres.2.2.1,
        fun U a b c => hres.2.2.2 U b a c⟩
    · exact ⟨m₀, m₁, hm0, hm1, h02.symm, h12.symm, h01, hres.2.2.1, hres.1, hres.2.1,
        fun U a b c => hres.2.2.2 U b c a⟩
  obtain ⟨d₁, d₂, hd1S, hd2S, hd01, hd02, hd12, hres'⟩ := hperm
  let P := outNeighbors M S
  have hPG : IsTwoGapSet M S P := isTwoGapSet_outNeighbors_of_dist5 M hS hdist5
  let G₀ := markGroup M S d₀
  let G₁ := markGroup M S d₁
  let G₂ := markGroup M S d₂
  have hG01 : G₀ ≠ G₁ := fun h => hd01 (hgrp_inj d₀ hd0S d₁ hd1S h)
  have hG02 : G₀ ≠ G₂ := fun h => hd02 (hgrp_inj d₀ hd0S d₂ hd2S h)
  have hG12 : G₁ ≠ G₂ := fun h => hd12 (hgrp_inj d₁ hd1S d₂ hd2S h)
  obtain ⟨hvalid, h4_iff, h6_iff⟩ :=
    three_residue_one_donor_reduction M hconn hP hloop hnd S P hPG G₀ G₁ G₂ hG01 hG02 hG12 hres'
  -- Helper: for any ordinary simple circuit `w` with lifted shore `U = liftGroupShore M S X`,
  -- any mark `m ∈ S` has `m ∈ intVerts M U B` iff `markGroup M S m ∈ X`!
  have hmark_in_int : ∀ {w : List (M.FwdDarts × Bool)},
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ (X : Finset (FaceGroup M S)) (m : M.Vertex), m ∈ S →
        (markGroup M S m ∈ X → m ∈ intVerts M.toCombMap (liftGroupShore M S X) (w.map (stepSrc M.src M.tgt)).toFinset) ∧
        (markGroup M S m ∉ X → m ∈ intVerts M.toCombMap (liftGroupShore M S X)ᶜ (w.map (stepSrc M.src M.tgt)).toFinset) := by
    intro w hord X m hmS
    have hm_notB : m ∉ (w.map (stepSrc M.src M.tgt)).toFinset := fun h => hord m (List.mem_toFinset.mp h) hmS
    constructor
    · intro hX
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_notB, fun f hinc => ?_⟩
      exact mem_liftGroupShore.mpr (hgrp_inc m hmS f hinc ▸ hX)
    · intro hnotX
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_notB, fun f hinc => ?_⟩
      exact Finset.mem_compl.mpr fun h => hnotX (hgrp_inc m hmS f hinc ▸ mem_liftGroupShore.mp h)
  -- Helper: any simple circuit `w` with dual boundary `(hmf, hmt)` on `U` makes `U` a `IsCycleShore M B U`!
  have hCS_of_circuit : ∀ {u : M.Vertex} {w : List (M.FwdDarts × Bool)} {U : Finset M.Face},
      IsSimpleCircuit M.src M.tgt u w →
      (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔ M.faceOf ed.1 ∈ U ∧ M.faceOf (M.α ed.1) ∉ U) →
      (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔ M.faceOf ed.1 ∉ U ∧ M.faceOf (M.α ed.1) ∈ U) →
      IsCycleShore M.toCombMap (w.map (stepSrc M.src M.tgt)).toFinset U := by
    intro u w U hsc hmf hmt d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨h1, h2⟩
    have hex_s : ∃ s ∈ w, (M.vertOf d = stepSrc M.src M.tgt s ∧ M.vertOf (M.α d) = stepDst M.src M.tgt s) ∨
        (M.vertOf d = stepDst M.src M.tgt s ∧ M.vertOf (M.α d) = stepSrc M.src M.tgt s) := by
      cases hdir : M.dir d
      · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        have hmem := (hmt ⟨M.α d, hαt⟩).mpr ⟨h2, by simpa [M.α_invol] using h1⟩
        exact ⟨(⟨M.α d, hαt⟩, true), hmem,
          Or.inl ⟨by simp [stepSrc, OrientedCombMap.tgt, M.α_invol],
            by simp [stepDst, OrientedCombMap.src]⟩⟩
      · have hmem := (hmf ⟨d, hdir⟩).mpr ⟨h1, h2⟩
        exact ⟨(⟨d, hdir⟩, false), hmem, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨s, hs, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hex_s
    · exact ⟨ha ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩),
        hb ▸ List.mem_toFinset.mpr (stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs)⟩
    · exact ⟨ha ▸ List.mem_toFinset.mpr (stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs),
        hb ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)⟩
  -- Verify `(4)` via `NoSeparatingShortCycle`!
  have h4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        3 - walkK w ≤ ∑ U ∈ X, threeDonorErr G₀ G₁ G₂ U ∧
        ∑ U ∈ X, threeDonorErr G₀ G₁ G₂ U ≤ 2 * walkK w - 6 := by
    rw [h4_iff]
    intro u w hsc hord X hmf hmt hG0 hG1 _ hK4
    have hd0_in := (hmark_in_int hord X d₀ hd0S).1 hG0
    have hd1_out := (hmark_in_int hord X d₁ hd1S).2 hG1
    have hBcard : (w.map (stepSrc M.src M.tgt)).toFinset.card = w.length := by
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map]
    have hKge := walkK_ge_length w
    have hB_le4 : (w.map (stepSrc M.src M.tgt)).toFinset.card ≤ 4 := by omega
    rcases hno4 _ (liftGroupShore M S X) hB_le4 (hCS_of_circuit hsc hmf hmt) with h | h
    · rw [h] at hd0_in; exact Finset.notMem_empty _ hd0_in
    · rw [h] at hd1_out; exact Finset.notMem_empty _ hd1_out
  -- Verify `(6)` via `unit_QF_circuit_isolates_single_defect_mark`!
  have h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, threeDonorErr G₀ G₁ G₂ U := by
    rw [h6_iff]
    intro u w hsc hord X hmf hmt hG0 hG1 hG2 hQ1
    have hd0_in := (hmark_in_int hord X d₀ hd0S).1 hG0
    have hd1_out := (hmark_in_int hord X d₁ hd1S).2 hG1
    have hd2_out := (hmark_in_int hord X d₂ hd2S).2 hG2
    obtain ⟨U_v, v, hUv, _, hint_eq, hdef1⟩ :=
      unit_QF_circuit_isolates_single_defect_mark hconn hP hS htri hmin5 hV4 hno4 hdist5 hcov
        hnoBadPent hsc hord hmf hmt hQ1 ⟨⟨d₀, hd0_in⟩, ⟨d₁, hd1_out⟩⟩
    rcases hUv with rfl | rfl
    · have hv_eq : d₀ = v := Finset.mem_singleton.mp (hint_eq ▸ hd0_in)
      subst hv_eq; omega
    · have hv1 : d₁ = v := Finset.mem_singleton.mp (hint_eq ▸ hd1_out)
      have hv2 : d₂ = v := Finset.mem_singleton.mp (hint_eq ▸ hd2_out)
      exact hd12 (hv1.trans hv2.symm)
  exact ordered_gaps_exact_orders_and_simultaneous_dicoloring M hconn hP hloop S hind hvalid h4
    (twoGapPos M) (twoGapAssign M P) (isAdmissibleGap_of_twoGap M hPG) h6

/-- **Sharp Master Core Theorem 2 (`planar_sharp_three_separated_marks_exact_orders_and_dicoloring`):**
On any connected simple planar triangulation with minimum degree `≥ 5`, `4 ≤ |V|`,
`NoSeparatingShortCycle M`, at most `3` marks `S` at pairwise distance `≥ 5` covering all
defective faces, and no chordless bad pentagon in either `M` or its full arc reversal
`reorientMap M (fun _ => true)`:
BOTH exact 2-of-3 linear orders (plus 3 dual strong flips) AND a universal simultaneous
2-dicoloring (`IsAcyclicColoring (M.toDigraph hS) 2` for every precoloring of `S`) exist! -/
theorem planar_sharp_three_separated_marks_exact_orders_and_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hnoBadPent : ¬ HasBadChordlessPentagon M S)
    (hnoBadPentRev : ¬ HasBadChordlessPentagon (reorientMap M (fun _ => true)) S) :
    let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := (simple_hloop_hnd hS).1
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (∀ hS' : M.IsSimpleMap,
          (M.toDigraph hS').IsAcyclicColoring 2 (fun v => if q v then 1 else 0)))) := by
  have hmin2 : ∀ u : M.Vertex, 2 ≤ M.vertexDeg u := fun u => by have := hmin5 u; omega
  obtain ⟨hloop, hnd⟩ := simple_hloop_hnd hS
  obtain ⟨hgrp_inc, hgrp_faces, hgrp_inj, hgrp_other⟩ := faceGroup_structure_of_dist5 hS hmin2 htri hdist5
  -- Nonzero contracted groups: every `G` with `(contractedLoad M S G : ZMod 3) ≠ 0` is `markGroup M S m` for `m ∈ S`!
  have hnz_is_mark : ∀ G : FaceGroup M S, (contractedLoad M S G : ZMod 3) ≠ 0 →
      ∃ m ∈ S, G = markGroup M S m := by
    intro G hnz
    by_contra hnone; push Not at hnone
    obtain ⟨f, hgf, hno⟩ := hgrp_other G hnone
    have hdiv : 3 ∣ faceLoad M f := by
      by_contra hnd; obtain ⟨m, hmS, hinc⟩ := hcov f hnd; exact hno m hmS hinc
    have hmod := contractedLoad_mod_three M S G
    rw [hgf, Finset.sum_singleton] at hmod
    have h0 : (faceLoad M f : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (faceLoad M f) 3).mpr hdiv
    exact hnz (hmod.trans h0)
  let NZM : Finset M.Vertex := S.filter fun m => (contractedLoad M S (markGroup M S m) : ZMod 3) ≠ 0
  have hNZM_le : NZM.card ≤ 3 := (Finset.card_le_card (Finset.filter_subset _ S)).trans hScard
  by_cases hle2 : NZM.card ≤ 2
  · -- **Case `≤ 2` nonzero marks:** directly invoke `MapPeriods.planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring`!
    have hno_adj : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S) := fun e ⟨h1, h2⟩ =>
      hdist5 (M.src e) h1 (M.tgt e) h2 (hloop e) 1 (by decide)
        ⟨fun j => if j = 0 then M.src e else M.tgt e, rfl, rfl, fun j hj => by
          interval_cases j; exact dirArc_to_undirAdj ⟨e, rfl, rfl⟩⟩
    have hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
        m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
        ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
        ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)) := by
      intro e₁ e₂ m₁ m₂ v hm1 hm2 hne h1 h2
      have ha1 : UndirAdj M.toCombMap m₁ v := by
        rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨e₁.1, a, b⟩
        · exact undirAdj_symm ⟨e₁.1, a, b⟩
      have ha2 : UndirAdj M.toCombMap v m₂ := by
        rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
        · exact undirAdj_symm ⟨e₂.1, a, b⟩
        · exact ⟨e₂.1, a, b⟩
      exact hdist5 m₁ hm1 m₂ hm2 hne 2 (by decide)
        ⟨fun j => if j = 0 then m₁ else if j = 1 then v else m₂, rfl, rfl, fun j hj => by
          interval_cases j; exact ha1; exact ha2⟩
    let assign : M.Face → Option M.Vertex := fun f =>
      if h : ∃ m ∈ S, FaceIncident M.toCombMap m f then some h.choose else none
    have hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f := by
      intro f m heq
      dsimp only [assign] at heq
      split_ifs at heq with h
      cases Option.some.inj heq; exact h.choose_spec
    have hdef_asgn : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome := by
      intro f hnd
      have h : ∃ m ∈ S, FaceIncident M.toCombMap m f := hcov f hnd
      simp [assign, h]
    -- Pick two vertices `a₁, a₂` covering `NZM` (`NZM ⊆ {a₁, a₂}`)!
    have hex_pair : ∃ a₁ a₂ : M.Vertex, ∀ m ∈ NZM, m = a₁ ∨ m = a₂ := by
      by_cases h0 : NZM = ∅
      · obtain ⟨d₀⟩ : Nonempty D := by
          by_contra hnot
          have h0V : M.numVertices = 0 := by
            have : IsEmpty D := not_nonempty_iff.mp hnot
            exact Fintype.card_eq_zero_iff.mpr ⟨fun v => by obtain ⟨d, _⟩ := orbitOf_surjective M.σ v; exact IsEmpty.false d⟩
          omega
        exact ⟨M.vertOf d₀, M.vertOf d₀, fun m hm => by rw [h0] at hm; exact (Finset.notMem_empty m hm).elim⟩
      · obtain ⟨a₁, ha1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        by_cases h1 : NZM.erase a₁ = ∅
        · refine ⟨a₁, a₁, fun m hm => Or.inl ?_⟩
          by_contra hne
          have := Finset.mem_erase.mpr ⟨hne, hm⟩
          rw [h1] at this; exact Finset.notMem_empty m this
        · obtain ⟨a₂, ha2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
          have hne12 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha2).1
          have ha2' : a₂ ∈ NZM := (Finset.mem_erase.mp ha2).2
          have hsub : ({a₁, a₂} : Finset M.Vertex) ⊆ NZM :=
            Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr ha2'⟩
          have hcard2 : ({a₁, a₂} : Finset M.Vertex).card = 2 := Finset.card_pair hne12.symm
          have hEq : NZM = {a₁, a₂} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          exact ⟨a₁, a₂, fun m hm => by rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm⟩
    obtain ⟨a₁, a₂, hcov_pair⟩ := hex_pair
    have hmod3 : ∀ m : M.Vertex, m ≠ a₁ → m ≠ a₂ →
        3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f := by
      intro m hm1 hm2
      by_cases hmS : m ∈ S
      · have hnotNZ : m ∉ NZM := fun h => (hcov_pair m h).elim hm1 hm2
        have hzero : (contractedLoad M S (markGroup M S m) : ZMod 3) = 0 := by
          by_contra hnz; exact hnotNZ (Finset.mem_filter.mpr ⟨hmS, hnz⟩)
        have hflt_eq : (Finset.univ.filter fun f => assign f = some m) =
            groupFaces M S (markGroup M S m) := by
          rw [hgrp_faces m hmS]
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact (hassign_inc f m h).2
          · intro hinc
            have hex : ∃ m' ∈ S, FaceIncident M.toCombMap m' f := ⟨m, hmS, hinc⟩
            simp only [assign, hex, ↓reduceDIte, Option.some.injEq]
            exact face_at_most_one_mark_of_tri_dist5 hS hmin2 htri hdist5
              hex.choose_spec.1 hmS hex.choose_spec.2 hinc
        rw [hflt_eq]
        have hmod := contractedLoad_mod_three M S (markGroup M S m)
        rw [hzero] at hmod
        have hcast : ((∑ f ∈ groupFaces M S (markGroup M S m), faceLoad M f : ℕ) : ZMod 3) = 0 := by
          rw [Nat.cast_sum]; exact hmod.symm
        exact (ZMod.natCast_eq_zero_iff _ 3).mp hcast
      · have hemp : (Finset.univ.filter fun f => assign f = some m) = ∅ := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hmS (hassign_inc f m h).1
        rw [hemp]; simp
    obtain ⟨⟨col, ord, hacyc, hord_dir, hvote⟩, ⟨p, hd1, hd2, hd3, hun, hno0, hno1, hq⟩⟩ :=
      MapPeriods.planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring
        M hconn hP hloop hnd S hno_adj hno_common assign hassign_inc hdef_asgn a₁ a₂ hmod3
    refine ⟨⟨col, ord, hacyc, fun i U => no_dual_dicut_of_acyclic_flip M hconn hloop _ (hacyc i) U,
      hord_dir, hvote⟩,
      p, hd1, hd2, hd3, hun, hno0, hno1, fun q hqp =>
        ⟨hq q hqp, fun hS' => isAcyclicColoring_toDigraph_of_no_mono_dicycle M hS' q (hq q hqp)⟩⟩
  · -- **Case `NZM.card = 3`:** `S = NZM = {m₀, m₁, m₂}`, all 3 have residue `1` or all 3 have residue `2`!
    have hNZM3 : NZM.card = 3 := by omega
    have hNZM_eq_S : NZM = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
    obtain ⟨m₀, m₁, m₂, h01, h02, h12, hS_eq⟩ := Finset.card_eq_three.mp (hNZM_eq_S ▸ hNZM3)
    have hm0 : m₀ ∈ S := hS_eq ▸ by simp
    have hm1 : m₁ ∈ S := hS_eq ▸ by simp
    have hm2 : m₂ ∈ S := hS_eq ▸ by simp
    have hm0' : m₀ ∈ NZM := hNZM_eq_S.symm ▸ hm0
    have hm1' : m₁ ∈ NZM := hNZM_eq_S.symm ▸ hm1
    have hm2' : m₂ ∈ NZM := hNZM_eq_S.symm ▸ hm2
    have hnz0 : (contractedLoad M S (markGroup M S m₀) : ZMod 3) ≠ 0 := (Finset.mem_filter.mp hm0').2
    have hnz1 : (contractedLoad M S (markGroup M S m₁) : ZMod 3) ≠ 0 := (Finset.mem_filter.mp hm1').2
    have hnz2 : (contractedLoad M S (markGroup M S m₂) : ZMod 3) ≠ 0 := (Finset.mem_filter.mp hm2').2
    have hother0 : ∀ U : FaceGroup M S, U ≠ markGroup M S m₀ → U ≠ markGroup M S m₁ →
        U ≠ markGroup M S m₂ → (contractedLoad M S U : ZMod 3) = 0 := by
      intro U hU0 hU1 hU2
      by_contra hnz
      obtain ⟨m, hmS, rfl⟩ := hnz_is_mark U hnz
      rw [hS_eq] at hmS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
      rcases hmS with rfl | rfl | rfl
      · exact hU0 rfl
      · exact hU1 rfl
      · exact hU2 rfl
    -- Sum of contracted loads over all groups is `3 * |E(L)| ≡ 0 (mod 3)`!
    have hsum0 : (contractedLoad M S (markGroup M S m₀) : ZMod 3) +
        (contractedLoad M S (markGroup M S m₁) : ZMod 3) +
        (contractedLoad M S (markGroup M S m₂) : ZMod 3) = 0 := by
      have htot := congrArg (Nat.cast (R := ZMod 3)) (sum_contractedLoad M S)
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at htot
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul] at htot
      have hG01 : markGroup M S m₀ ≠ markGroup M S m₁ := fun h => h01 (hgrp_inj m₀ hm0 m₁ hm1 h)
      have hG02 : markGroup M S m₀ ≠ markGroup M S m₂ := fun h => h02 (hgrp_inj m₀ hm0 m₂ hm2 h)
      have hG12 : markGroup M S m₁ ≠ markGroup M S m₂ := fun h => h12 (hgrp_inj m₁ hm1 m₂ hm2 h)
      have hsub : ∑ U : FaceGroup M S, (contractedLoad M S U : ZMod 3) =
          ∑ U ∈ ({markGroup M S m₀, markGroup M S m₁, markGroup M S m₂} : Finset (FaceGroup M S)),
            (contractedLoad M S U : ZMod 3) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hnot => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother0 U hnot.1 hnot.2.1 hnot.2.2
      rw [hsub, Finset.sum_insert (by simp [hG01, hG02]), Finset.sum_insert (by simp [hG12]),
        Finset.sum_singleton] at htot
      simpa [add_assoc] using htot
    -- In `ZMod 3`, three nonzero elements summing to `0` are EITHER `(1, 1, 1)` OR `(2, 2, 2)`!
    have htri3 : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
        (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by decide
    rcases htri3 _ _ _ hnz0 hnz1 hnz2 hsum0 with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
    · exact planar_three_marks_all_res_one M hconn hP hS htri hmin5 hV4 hno4 S hScard hdist5 hcov
        hnoBadPent hm0 hm1 hm2 h01 h02 h12 ⟨r0, r1, r2, hother0⟩
    · -- All 3 have residue `2`: reverse ALL arcs `M' := reorientMap M (fun _ => true)` so all 3 become residue `1`!
      let M' := reorientMap M (fun _ => true)
      have hcov' : ∀ f : M'.Face, ¬ (3 ∣ faceLoad M' f) → ∃ m ∈ S, FaceIncident M'.toCombMap m f := by
        intro f hnd'
        refine hcov f fun hdvd => hnd' ?_
        have h0 : (faceLoad M f : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (faceLoad M f) 3).mpr hdvd
        have h0' : (faceLoad M' f : ZMod 3) = 0 := by
          rw [faceLoad_reorientMap_all_true_zmod3 M f, h0, neg_zero]
        exact (ZMod.natCast_eq_zero_iff (faceLoad M' f) 3).mp h0'
      obtain ⟨_, hgrp_faces', _, hgrp_other'⟩ := faceGroup_structure_of_dist5 (M := M') hS hmin2 htri hdist5
      have hres_flip : ∀ m ∈ S, (contractedLoad M' S (markGroup M' S m) : ZMod 3) =
          -(contractedLoad M S (markGroup M S m) : ZMod 3) := by
        intro m hmS
        rw [contractedLoad_mod_three M' S, contractedLoad_mod_three M S,
          hgrp_faces' m hmS, hgrp_faces m hmS, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun f _ => faceLoad_reorientMap_all_true_zmod3 M f
      have hr0' : (contractedLoad M' S (markGroup M' S m₀) : ZMod 3) = 1 := by
        rw [hres_flip m₀ hm0, r0]; decide
      have hr1' : (contractedLoad M' S (markGroup M' S m₁) : ZMod 3) = 1 := by
        rw [hres_flip m₁ hm1, r1]; decide
      have hr2' : (contractedLoad M' S (markGroup M' S m₂) : ZMod 3) = 1 := by
        rw [hres_flip m₂ hm2, r2]; decide
      have hother0' : ∀ U : FaceGroup M' S, U ≠ markGroup M' S m₀ → U ≠ markGroup M' S m₁ →
          U ≠ markGroup M' S m₂ → (contractedLoad M' S U : ZMod 3) = 0 := by
        intro U hU0 hU1 hU2
        have hnone : ∀ m ∈ S, U ≠ markGroup M' S m := fun m hmS => by
          rw [hS_eq] at hmS; simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
          rcases hmS with rfl | rfl | rfl; exact hU0; exact hU1; exact hU2
        obtain ⟨f, hgf, hno⟩ := hgrp_other' U hnone
        have hdiv : 3 ∣ faceLoad M' f := by
          by_contra hnd'; obtain ⟨m, hmS, hinc⟩ := hcov' f hnd'; exact hno m hmS hinc
        rw [contractedLoad_mod_three M' S U, hgf, Finset.sum_singleton]
        exact (ZMod.natCast_eq_zero_iff (faceLoad M' f) 3).mpr hdiv
      have hrev_res := planar_three_marks_all_res_one M' hconn hP hS htri hmin5 hV4 hno4 S hScard
        hdist5 hcov' hnoBadPentRev hm0 hm1 hm2 h01 h02 h12 ⟨hr0', hr1', hr2', hother0'⟩
      refine exact_orders_and_dicoloring_of_reverseAll M hloop S ?_
      rcases hrev_res with ⟨hord', ⟨p, _, _, _, _, hno0, hno1, hq⟩⟩
      refine ⟨hord', p, ?_, ?_, ?_, ?_, ?_, ?_, fun q hqp => (hq q hqp).1⟩
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1.2] at h2; exact Bool.noConfusion h2.2
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact h1.1 h2
      · exact Finset.disjoint_left.mpr fun v h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact h1.1 h2
      · ext v
        refine ⟨fun _ => Finset.mem_univ v, fun _ => ?_⟩
        by_cases hv : v ∈ S
        · exact Finset.mem_union_right _ hv
        · cases hp : p v
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hv, hp⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hv, hp⟩
      · intro cyc hc hall
        refine hno0 cyc hc fun v hv => ?_
        rcases Finset.mem_union.mp (hall v hv) with h1 | h2
        · refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
          exact h1
        · exact Finset.mem_union_right _ h2
      · intro cyc hc hall
        refine hno1 cyc hc fun v hv => ?_
        rcases Finset.mem_union.mp (hall v hv) with h1 | h2
        · refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
          exact h1
        · exact Finset.mem_union_right _ h2

/-- **Master Core Theorem 2 (`planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring`):**
On ANY connected simple `5`-connected planar sphere triangulation (`IsFiveConnected M.toCombMap`,
`IsTriangulation M.toCombMap`) with at most `3` marks `S` at pairwise undirected graph distance
`≥ 5` covering all defective (transitive) faces and satisfying the undirected pentagon condition
`EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S` (for arbitrary spoke orientations):
1. there exist a 3-way arc partition `col : M.FwdDarts → Fin 3` yielding three acyclic single-class
   reversals and three dual strong flips AND three linear orders `ord : Fin 3 → M.Vertex ≃ Fin |V|`
   giving every arc **exactly 2** forward votes, AND
2. there exists ONE fixed ordinary coloring `p : M.Vertex → Bool` whose extension to **EVERY**
   precoloring `q` of `S` has no monochromatic directed cycle and yields
   `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`! -/
theorem planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (h5 : IsFiveConnected M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hone : EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) :
    let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := (simple_hloop_hnd hS).1
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun ed => decide (col ed = i)) hloop) cyc) ∧
      (∀ i : Fin 3, ∀ U : Finset M.Face,
        ¬ (reorientMap M (fun ed => decide (col ed = i))).IsDualDicutShore U) ∧
      (∀ (i : Fin 3) (ed : M.FwdDarts),
        if col ed = i then (ord i (M.tgt ed)).1 < (ord i (M.src ed)).1
        else (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1) ∧
      (∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b)) ∧
        (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if q v then 1 else 0))) := by
  have hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u := min_vertexDeg_ge_of_isKConnected M.toCombMap hS h5
  have hV4 : 4 ≤ M.numVertices := by have := h5.1; omega
  have hno4 : NoSeparatingShortCycle M.toCombMap := noSeparatingShortCycle_of_isFiveConnected M.toCombMap h5
  have hnoBad : ¬ HasBadChordlessPentagon M S :=
    not_hasBadChordlessPentagon_of_oneInteriorSide hconn hS htri hmin5 hV4 hdist5 hcov hone
  let M' := reorientMap M (fun _ => true)
  have hcov' : ∀ f : M'.Face, ¬ (3 ∣ faceLoad M' f) → ∃ m ∈ S, FaceIncident M'.toCombMap m f := by
    intro f hnd'
    refine hcov f fun hdvd => hnd' ?_
    have h0 : (faceLoad M f : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (faceLoad M f) 3).mpr hdvd
    have h0' : (faceLoad M' f : ZMod 3) = 0 := by
      rw [faceLoad_reorientMap_all_true_zmod3 M f, h0, neg_zero]
    exact (ZMod.natCast_eq_zero_iff (faceLoad M' f) 3).mp h0'
  have hnoBadRev : ¬ HasBadChordlessPentagon M' S :=
    not_hasBadChordlessPentagon_of_oneInteriorSide (M := M') hconn hS htri hmin5 hV4 hdist5 hcov' hone
  obtain ⟨hord, p, hd1, hd2, hd3, hun, hno0, hno1, hq⟩ :=
    planar_sharp_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri hmin5 hV4 hno4 S hScard hdist5 hcov hnoBad hnoBadRev
  exact ⟨hord, p, hd1, hd2, hd3, hun, hno0, hno1, fun q hqp => ⟨(hq q hqp).1, (hq q hqp).2 hS⟩⟩

end ThreeSeparatedMarks

end DATG.Core.SignedTransshipment
