/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.SignedTraversal
import DATG.Core.OrientationBalance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.MapPeriods — Spherical Periods, Dual Shore Identities & Planar Exact-Order / Simultaneous-Coloring Engines

Pure, maximum-generality planar map period-integration, dual shore-cost algebra, and master
reorientation / exact-order / simultaneous-dicoloring engine built directly on
`DATG.Core.PlanarDuality.OrientedCombMap`, `DATG.Core.SignedTraversal`, and
`DATG.Core.OrientationBalance`:

1. **Section 1 — Dual Endpoints, Face Loads, Map Reorientation & Face–Vertex Incidence:**
   - `dSrc`, `dDst`, `faceLoad`, `sum_faceLoad`, `faceLoad_mod_three_eq_sub`.
   - `reorientMap` (reorienting an arbitrary edge subset while preserving `toCombMap`
     definitionally) and canonical bijection `reorientFwdEquiv`.
   - `FaceIncident`: dart-level face–vertex incidence.
2. **Section 2 — Exact Shore-Cost Identities & Avoided-Vertex Fiber Invariance:**
   - `exists_shore_of_simple_circuit`: in every connected planar `OrientedCombMap`, every simple
     signed circuit `w` corresponds to a proper nonempty dual shore `U : Finset M.Face` satisfying:
     - `walkK w = (∑ f ∈ U, faceLoad M f) - 3 * internalCount (dSrc M) (dDst M) U`,
     - `walkA c w = (∑ f ∈ U, oriOutDeg (dSrc M) (dDst M) c f) - internalCount (dSrc M) (dDst M) U`,
     - `walkR c w = (∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f)) - 2 * internalCount (dSrc M) (dDst M) U`,
     - avoided-vertex fiber invariance: if `v ∉ w.map stepSrc`, all faces incident to `v` agree on
       membership in `U` (via `CombMap.faceOf_α_σ`).
3. **Section 3 — Universal Shore Lower Bound & Zero- and One-Mark `ZMod 3` Dicoloring:**
   - `card_ge_three_of_isSimpleDicycle` and `shore_k_ge_three`: in any connected loopless
     digon-free oriented map (allowing parallel same-direction arcs), every proper nonempty dual
     shore satisfies `3 + 3 * i(U) ≤ ∑ f ∈ U, faceLoad M f`.
   - `planar_zero_or_one_mark_dicoloring`: when at most one vertex covers all defective faces
     (`¬ (3 ∣ faceLoad M f)`), integrates the `ZMod 3` period potential off `S` and constructs an
     explicit acyclic 2-coloring of the primal digraph.
4. **Section 4 — Master Core Theorem I (Two-Mark Exact 3-Way DAG Flips & Exact 2-of-3 Linear Orders):**
   - `planar_two_mark_exact_three_dag_flips` and `planar_two_mark_exact_three_orders`:
     on any connected loopless digon-free planar oriented map (same-direction parallels allowed)
     whose defective faces are all incident with a vertex set `S` of size `≤ 2`, produces a 3-way
     arc partition whose three single-class reversals are all acyclic AND three linear orders
     giving every arc **exactly 2** forward votes.
5. **Section 5 — Master Core Theorem II (Separated Marks: Exact Orders & Simultaneous Dicoloring):**
   - `marked_dual_balanced` (exact dual balance of marked-source edges via `M.σ⁻¹`),
   - `shore_k_ge_three_mul_marked_half_cut` (circulation decomposition into simple circuits yielding
     `3 * s_M(X) ≤ k(X)` on every shore `X`),
   - `planar_separated_marks_exact_orders_and_simultaneous_dicoloring`, and
   - `planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring` (graph-distance `≥ 3`
     corollary).
-/

namespace DATG.Core.MapPeriods

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.DirectedConnectivity
open DATG.Core.SignedTraversal
open DATG.Core.OrientationBalance

/-! ## Section 1: Dual Endpoints, Face Loads, Map Reorientation & Face Incidence -/

section MapPrimitives

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Left face (dual tail) of a forward dart `e`. -/
def dSrc (M : OrientedCombMap D) (e : M.FwdDarts) : M.Face := M.faceOf e.1

/-- Right face (dual head) of a forward dart `e`. -/
def dDst (M : OrientedCombMap D) (e : M.FwdDarts) : M.Face := M.faceOf (M.α e.1)

/-- Dual face load `d_f := |δ*⁺(f)| + 2 |δ*⁻(f)|` (counting dual loops as `1 + 2 = 3`). -/
noncomputable def faceLoad (M : OrientedCombMap D) (f : M.Face) : ℕ :=
  (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f).card +
  2 * (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f).card

/-- `faceLoad` in terms of `oriOutDeg` of the all-false and all-true dual orientations. -/
lemma faceLoad_eq_oriOutDeg (M : OrientedCombMap D) (f : M.Face) :
    faceLoad M f =
      oriOutDeg (dSrc M) (dDst M) (fun _ => false) f +
      2 * oriOutDeg (dSrc M) (dDst M) (fun _ => true) f := by
  rfl

/-- Total face load equals `3 * |E|`. -/
theorem sum_faceLoad (M : OrientedCombMap D) :
    ∑ f : M.Face, faceLoad M f = 3 * Fintype.card M.FwdDarts := by
  simp_rw [faceLoad_eq_oriOutDeg, Finset.sum_add_distrib, ← Finset.mul_sum, sum_oriOutDeg]
  omega

/-- Every dual orientation `c` has outdegree at most `faceLoad M f` at every face `f`. -/
lemma oriOutDeg_le_faceLoad (M : OrientedCombMap D) (c : M.FwdDarts → Bool) (f : M.Face) :
    oriOutDeg (dSrc M) (dDst M) c f ≤ faceLoad M f := by
  have hsub :
      (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) c e = f) ⊆
      (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f) ∪
      (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f) := by
    intro e he
    have hs := (Finset.mem_filter.mp he).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hc : c e
    · left; simpa [oriSrc, hc, dSrc] using hs
    · right; simpa [oriSrc, hc, dDst] using hs
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le
    (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f)
    (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f)
  unfold oriOutDeg faceLoad
  omega

/-- `faceLoad M f (mod 3)` equals dual outdegree minus dual indegree mod 3. -/
lemma faceLoad_mod_three_eq_sub (M : OrientedCombMap D) (f : M.Face) :
    (faceLoad M f : ZMod 3) =
      ((Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f).card : ZMod 3) -
      ((Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f).card : ZMod 3) := by
  unfold faceLoad
  push_cast
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]; ring

/-- Reorient an `OrientedCombMap` on the edges where `flip e = true`, keeping `toCombMap`
definitionally unchanged. -/
def reorientMap (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) : OrientedCombMap D where
  toCombMap := M.toCombMap
  dir d :=
    if h : M.dir d = true then !flip ⟨d, h⟩
    else flip ⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩
  dir_α d := by
    by_cases hd : M.dir d = true
    · have hα : M.dir (M.α d) = false := by rw [M.dir_α, hd]; rfl
      simp [hd, hα, M.α_invol]
    · have hα : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
      simp [hd, hα]

/-- Canonical forward-dart bijection between `M` and `M.reorientMap flip`. -/
def reorientFwdEquiv (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) :
    M.FwdDarts ≃ (reorientMap M flip).FwdDarts where
  toFun e :=
    if hf : flip e = true then
      ⟨M.α e.1, by
        have hα : M.dir (M.α e.1) = false := by rw [M.dir_α, e.2]; rfl
        simp [reorientMap, hα, M.α_invol, hf]⟩
    else
      ⟨e.1, by
        have hff : flip e = false := Bool.eq_false_iff.mpr hf
        simp [reorientMap, e.2, hff]⟩
  invFun e' :=
    if h : M.dir e'.1 = true then ⟨e'.1, h⟩
    else ⟨M.α e'.1, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩
  left_inv e := by
    by_cases hf : flip e = true
    · have hα : M.dir (M.α e.1) = false := by rw [M.dir_α, e.2]; rfl
      simp [hf, hα, M.α_invol]
    · simp [hf, e.2]
  right_inv e' := by
    by_cases hd : M.dir e'.1 = true
    · have hfl : flip ⟨e'.1, hd⟩ = false := by
        have he := e'.2
        simp only [reorientMap, hd, ↓reduceDIte, Bool.not_eq_true'] at he
        exact he
      simp [hd, hfl]
    · have hα : M.dir (M.α e'.1) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
      have hfl : flip ⟨M.α e'.1, hα⟩ = true := by
        have he := e'.2
        simp only [reorientMap, hd] at he
        exact he
      simp [hd, hfl, M.α_invol]

lemma reorientFwdEquiv_src (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) (e : M.FwdDarts) :
    (reorientMap M flip).src (reorientFwdEquiv M flip e) =
      if flip e then M.tgt e else M.src e := by
  dsimp only [reorientFwdEquiv, Equiv.coe_fn_mk]
  by_cases hf : flip e = true
  · simp only [hf, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [hf]; rfl

lemma reorientFwdEquiv_tgt (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) (e : M.FwdDarts) :
    (reorientMap M flip).tgt (reorientFwdEquiv M flip e) =
      if flip e then M.src e else M.tgt e := by
  dsimp only [reorientFwdEquiv, Equiv.coe_fn_mk]
  by_cases hf : flip e = true
  · simp only [hf, ↓reduceDIte, ↓reduceIte]
    change M.vertOf (M.α (M.α e.1)) = M.vertOf e.1; rw [M.α_invol]
  · simp only [hf]; rfl

lemma reorientFwdEquiv_faceOf (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) (e : M.FwdDarts) :
    M.faceOf (reorientFwdEquiv M flip e).1 =
      if flip e then M.faceOf (M.α e.1) else M.faceOf e.1 := by
  dsimp only [reorientFwdEquiv, Equiv.coe_fn_mk]
  by_cases hf : flip e = true <;> simp [hf]

lemma reorientFwdEquiv_faceOf_α (M : OrientedCombMap D) (flip : M.FwdDarts → Bool) (e : M.FwdDarts) :
    M.faceOf (M.α (reorientFwdEquiv M flip e).1) =
      if flip e then M.faceOf e.1 else M.faceOf (M.α e.1) := by
  dsimp only [reorientFwdEquiv, Equiv.coe_fn_mk]
  by_cases hf : flip e = true
  · simp [hf, M.α_invol]
  · simp [hf]

/-- Face–vertex incidence on a combinatorial map: vertex `v` and face `f` share a dart `d`. -/
def FaceIncident (M : CombMap D) (v : M.Vertex) (f : M.Face) : Prop :=
  ∃ d : D, M.vertOf d = v ∧ M.faceOf d = f

/-- Shore `k`-cost `k(U) := |δ*⁺(U)| + 2 |δ*⁻(U)| = ∑_{f ∈ U} d_f - 3 i(U)`. -/
lemma sum_faceLoad_eq_three_internal_add_cut (M : OrientedCombMap D) (U : Finset M.Face) :
    ∑ f ∈ U, faceLoad M f =
      3 * internalCount (dSrc M) (dDst M) U +
      (M.dualOutDarts U).card + 2 * (M.dualInDarts U).card := by
  have hL : ∑ f ∈ U, (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f).card =
      (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 ∈ U).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := dSrc M) (t := U)]
    · refine Finset.sum_congr rfl fun f hf => ?_
      apply congrArg Finset.card; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [dSrc]
      exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
    · intro e he; exact (Finset.mem_filter.mp he).2
  have hR : ∑ f ∈ U, (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f).card =
      (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) ∈ U).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := dDst M) (t := U)]
    · refine Finset.sum_congr rfl fun f hf => ?_
      apply congrArg Finset.card; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [dDst]
      exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
    · intro e he; exact (Finset.mem_filter.mp he).2
  have hL_split : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 ∈ U).card =
      internalCount (dSrc M) (dDst M) U + (M.dualOutDarts U).card := by
    unfold internalCount internalEdges OrientedCombMap.dualOutDarts dSrc dDst
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hR_split : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) ∈ U).card =
      internalCount (dSrc M) (dDst M) U + (M.dualInDarts U).card := by
    unfold internalCount internalEdges OrientedCombMap.dualInDarts dSrc dDst
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  unfold faceLoad
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hL, hR, hL_split, hR_split]
  omega

/-- For any dual orientation `c` and any face set `U`, `∑_{f ∈ U} a_f` decomposes into internal
edges plus outgoing `c`-arcs. -/
lemma sum_oriOutDeg_eq_internal_add_out (M : OrientedCombMap D) (c : M.FwdDarts → Bool)
    (U : Finset M.Face) :
    ∑ f ∈ U, oriOutDeg (dSrc M) (dDst M) c f =
      internalCount (dSrc M) (dDst M) U +
      (Finset.univ.filter fun e : M.FwdDarts =>
        oriSrc (dSrc M) (dDst M) c e ∈ U ∧ oriDst (dSrc M) (dDst M) c e ∉ U).card := by
  have htot : ∑ f ∈ U, oriOutDeg (dSrc M) (dDst M) c f =
      (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) c e ∈ U).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := oriSrc (dSrc M) (dDst M) c) (t := U)]
    · refine Finset.sum_congr rfl fun f hf => ?_
      unfold oriOutDeg; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
    · intro e he; exact (Finset.mem_filter.mp he).2
  rw [htot]
  unfold internalCount internalEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hc : c e <;> simp [oriSrc, oriDst, hc] <;> tauto
  · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
      cases hc : c e <;> simp [oriSrc, oriDst, hc] at h2 <;> tauto

end MapPrimitives

/-! ## Section 2: Exact Shore-Cost Identities & Avoided-Vertex Fiber Invariance -/

section ShoreCostIdentities

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper: cyclic index step in a closed signed walk `w`: the `k`-th step's head equals the
`((k + 1) % w.length)`-th step's tail. -/
private lemma closed_walk_get_succ {V E : Type*} {src dst : E → V}
    {u : V} {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src dst u u w)
    (k : ℕ) (hk : k < w.length) :
    stepDst src dst (w.get ⟨k, hk⟩) =
      stepSrc src dst (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩) := by
  have hchain : ∀ {a b : V} (l : List (E × Bool)),
      IsSignedWalk src dst a b l →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        stepDst src dst (l.get ⟨i, by omega⟩) = stepSrc src dst (l.get ⟨i + 1, hi⟩)) ∧
      (∀ (h0 : 0 < l.length), stepSrc src dst (l.get ⟨0, h0⟩) = a) ∧
      (∀ (hl : 0 < l.length), stepDst src dst (l.get ⟨l.length - 1, by omega⟩) = b) := by
    intro a b l
    induction l generalizing a with
    | nil => intro _; exact ⟨fun _ hi => by simp at hi, fun h0 => by simp at h0, fun h0 => by simp at h0⟩
    | cons s ws ih =>
      intro h
      obtain ⟨ih1, ih2, ih3⟩ := ih h.2
      refine ⟨fun i hi => ?_, fun _ => h.1, fun _ => ?_⟩
      · cases i with
        | zero =>
          have hpos : 0 < ws.length := by simp at hi; omega
          exact (ih2 hpos).symm
        | succ i' =>
          exact ih1 i' (by simp at hi; omega)
      · cases ws with
        | nil => exact h.2
        | cons s' ws' => exact ih3 (by simp)
  obtain ⟨h1, h2, h3⟩ := hchain w hw
  by_cases hlast : k + 1 < w.length
  · have hmod : (k + 1) % w.length = k + 1 := Nat.mod_eq_of_lt hlast
    have hget : w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ =
        w.get ⟨k + 1, hlast⟩ := by congr 1; exact Fin.ext hmod
    rw [hget]
    exact h1 k hlast
  · have hkeq : k = w.length - 1 := by omega
    have hmod : (k + 1) % w.length = 0 := by
      have : k + 1 = w.length := by omega
      rw [this, Nat.mod_self]
    have hget1 : w.get ⟨k, hk⟩ = w.get ⟨w.length - 1, by omega⟩ := by
      congr 1; exact Fin.ext hkeq
    have hget2 : w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ =
        w.get ⟨0, List.length_pos_of_ne_nil hne⟩ := by
      congr 1; exact Fin.ext hmod
    rw [hget1, hget2, h3 (List.length_pos_of_ne_nil hne), h2 (List.length_pos_of_ne_nil hne)]

/-- **Exact Genus-0 Shore-Cost & Avoided-Vertex Fiber Invariance Theorem:**
In every connected planar `OrientedCombMap`, every simple signed circuit `w` possesses a proper
nonempty dual shore `U : Finset M.Face` realizing:
1. exact boundary crossing classification (`(e, false) ∈ w ↔ fL ∈ U ∧ fR ∉ U` and
   `(e, true) ∈ w ↔ fL ∉ U ∧ fR ∈ U`),
2. exact `K`, `A`, `R`, and `ZMod 3` shore formulas for EVERY dual orientation `c`,
3. fiber invariance around every avoided vertex `v ∉ w.map stepSrc`. -/
theorem exists_shore_of_simple_circuit (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w) :
    ∃ U : Finset M.Face,
      U.Nonempty ∧ U ≠ Finset.univ ∧
      (∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U) ∧
      (∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U) ∧
      (walkK w = (∑ f ∈ U, (faceLoad M f : ℤ)) - 3 * (internalCount (dSrc M) (dDst M) U : ℤ)) ∧
      ((walkK w : ZMod 3) = ∑ f ∈ U, (faceLoad M f : ZMod 3)) ∧
      (∀ c : M.FwdDarts → Bool,
        walkA c w =
          (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) -
          (internalCount (dSrc M) (dDst M) U : ℤ) ∧
        walkR c w =
          (∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ)) -
          2 * (internalCount (dSrc M) (dDst M) U : ℤ)) ∧
      (∀ v : M.Vertex, v ∉ w.map (stepSrc M.src M.tgt) →
        ∀ f₁ f₂ : M.Face, FaceIncident M.toCombMap v f₁ → FaceIncident M.toCombMap v f₂ →
          (f₁ ∈ U ↔ f₂ ∈ U)) := by
  rcases hsc with ⟨hne, hwalk, hndV, hndE⟩
  let flipW : M.FwdDarts → Bool := fun e => decide ((e, true) ∈ w)
  let Mw : OrientedCombMap D := reorientMap M flipW
  let equivW : M.FwdDarts ≃ Mw.FwdDarts := reorientFwdEquiv M flipW
  have hno_both : ∀ e : M.FwdDarts, (e, false) ∈ w → (e, true) ∉ w := by
    intro e h1 h2
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp h1
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp h2
    have hne_i : i₁ ≠ i₂ := by
      intro heq; subst heq; rw [hi₁] at hi₂; exact Bool.noConfusion (congrArg Prod.snd hi₂)
    have hinj := List.nodup_iff_injective_get.mp hndE
    have hfeq : (w.map Prod.fst).get (i₁.cast (List.length_map _).symm) =
        (w.map Prod.fst).get (i₂.cast (List.length_map _).symm) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      have h1 : w[i₁.1] = (e, false) := by simpa [List.get_eq_getElem] using hi₁
      have h2 : w[i₂.1] = (e, true) := by simpa [List.get_eq_getElem] using hi₂
      rw [h1, h2]
    have hidx := hinj hfeq
    exact hne_i (Fin.ext (by simpa using congrArg Fin.val hidx))
  have hstep_src : ∀ s ∈ w, Mw.src (equivW s.1) = stepSrc M.src M.tgt s := by
    intro s hs
    rw [reorientFwdEquiv_src]
    cases s with | mk e b =>
    cases b
    · have hnt : (e, true) ∉ w := hno_both e hs
      simp [flipW, hnt, stepSrc]; rfl
    · simp [flipW, hs, stepSrc]; rfl
  have hstep_tgt : ∀ s ∈ w, Mw.tgt (equivW s.1) = stepDst M.src M.tgt s := by
    intro s hs
    rw [reorientFwdEquiv_tgt]
    cases s with | mk e b =>
    cases b
    · have hnt : (e, true) ∉ w := hno_both e hs
      simp [flipW, hnt, stepDst]; rfl
    · simp [flipW, hs, stepDst]; rfl
  let wArcs : List Mw.FwdDarts := w.map fun s => equivW s.1
  have hwArcs_nd : wArcs.Nodup := by
    have : wArcs = (w.map Prod.fst).map equivW := by simp [wArcs, List.map_map, Function.comp_def]
    rw [this]; exact hndE.map equivW.injective
  let Cw : Finset Mw.FwdDarts := wArcs.toFinset
  have hCw_ne : Cw.Nonempty := by
    cases w with
    | nil => exact (hne rfl).elim
    | cons s ws => exact ⟨equivW s.1, List.mem_toFinset.mpr (by simp [wArcs])⟩
  have hndDst : (w.map (stepDst M.src M.tgt)).Nodup :=
    (map_stepDst_perm_map_stepSrc hwalk).nodup_iff.mpr hndV
  have hCw_out : ∀ v : Mw.Vertex,
      Mw.outDegC Cw v = if v ∈ w.map (stepSrc M.src M.tgt) then 1 else 0 := by
    intro v
    unfold OrientedCombMap.outDegC
    have hfilt : (Cw.filter fun e' => Mw.src e' = v) =
        ((w.filter fun s => decide (stepSrc M.src M.tgt s = v)).map fun s => equivW s.1).toFinset := by
      ext e'
      simp only [Cw, wArcs, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hsv⟩
        exact ⟨s, ⟨hs, (hstep_src s hs).symm.trans hsv⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hsv⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, (hstep_src s hs).trans hsv⟩
    rw [hfilt]
    have hnd_sub : (((w.filter fun s => decide (stepSrc M.src M.tgt s = v)).map
        fun s => equivW s.1)).Nodup := by
      have h1 : ((w.filter fun s => decide (stepSrc M.src M.tgt s = v)).map Prod.fst).Nodup :=
        List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndE
      have h2 : ((w.filter fun s => decide (stepSrc M.src M.tgt s = v)).map fun s => equivW s.1) =
          ((w.filter fun s => decide (stepSrc M.src M.tgt s = v)).map Prod.fst).map equivW := by
        simp [List.map_map, Function.comp_def]
      rw [h2]; exact h1.map equivW.injective
    rw [List.toFinset_card_of_nodup hnd_sub, List.length_map]
    by_cases hv : v ∈ w.map (stepSrc M.src M.tgt)
    · simp only [hv, ↓reduceIte]
      let vM : M.Vertex := v
      have hcnt : (w.map (stepSrc M.src M.tgt)).count vM = 1 :=
        List.count_eq_one_of_mem hndV (show vM ∈ w.map (stepSrc M.src M.tgt) from hv)
      rw [← List.countP_eq_length_filter]
      have hcnt' :
          w.countP (fun s => decide (stepSrc M.src M.tgt s = v)) =
          (w.map (stepSrc M.src M.tgt)).count vM := by
        rw [List.count_eq_countP, List.countP_map]
        apply congrArg (fun p => List.countP p w)
        ext s
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Function.comp_apply, beq_iff_eq]; rfl)
      omega
    · simp only [hv, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs hdec
      exact hv (List.mem_map.mpr ⟨s, hs, of_decide_eq_true hdec⟩)
  have hCw_in : ∀ v : Mw.Vertex,
      Mw.inDegC Cw v = if v ∈ w.map (stepSrc M.src M.tgt) then 1 else 0 := by
    intro v
    unfold OrientedCombMap.inDegC
    have hfilt : (Cw.filter fun e' => Mw.tgt e' = v) =
        ((w.filter fun s => decide (stepDst M.src M.tgt s = v)).map fun s => equivW s.1).toFinset := by
      ext e'
      simp only [Cw, wArcs, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, htv⟩
        exact ⟨s, ⟨hs, (hstep_tgt s hs).symm.trans htv⟩, rfl⟩
      · rintro ⟨s, ⟨hs, htv⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, (hstep_tgt s hs).trans htv⟩
    rw [hfilt]
    have hnd_sub : (((w.filter fun s => decide (stepDst M.src M.tgt s = v)).map
        fun s => equivW s.1)).Nodup := by
      have h1 : ((w.filter fun s => decide (stepDst M.src M.tgt s = v)).map Prod.fst).Nodup :=
        List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndE
      have h2 : ((w.filter fun s => decide (stepDst M.src M.tgt s = v)).map fun s => equivW s.1) =
          ((w.filter fun s => decide (stepDst M.src M.tgt s = v)).map Prod.fst).map equivW := by
        simp [List.map_map, Function.comp_def]
      rw [h2]; exact h1.map equivW.injective
    rw [List.toFinset_card_of_nodup hnd_sub, List.length_map]
    have hiff_v : v ∈ w.map (stepDst M.src M.tgt) ↔ v ∈ w.map (stepSrc M.src M.tgt) :=
      (map_stepDst_perm_map_stepSrc hwalk).mem_iff
    by_cases hv : v ∈ w.map (stepSrc M.src M.tgt)
    · simp only [hv, ↓reduceIte]
      let vM : M.Vertex := v
      have hcnt : (w.map (stepDst M.src M.tgt)).count vM = 1 :=
        List.count_eq_one_of_mem hndDst (hiff_v.mpr (show vM ∈ w.map (stepSrc M.src M.tgt) from hv))
      rw [← List.countP_eq_length_filter]
      have hcnt' :
          w.countP (fun s => decide (stepDst M.src M.tgt s = v)) =
          (w.map (stepDst M.src M.tgt)).count vM := by
        rw [List.count_eq_countP, List.countP_map]
        apply congrArg (fun p => List.countP p w)
        ext s
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Function.comp_apply, beq_iff_eq]; rfl)
      omega
    · simp only [hv, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs hdec
      exact hv (hiff_v.mp (List.mem_map.mpr ⟨s, hs, of_decide_eq_true hdec⟩))
  have hCw_simple : Mw.IsSimpleDicycle Cw := by
    refine ⟨⟨hCw_ne, fun v => by rw [hCw_out v, hCw_in v]⟩,
      fun v => by rw [hCw_out v]; split_ifs <;> omega, fun C' hsub hC' => ?_⟩
    obtain ⟨a₀, ha₀⟩ := hC'.1
    have ha₀_w : a₀ ∈ wArcs := List.mem_toFinset.mp (hsub ha₀)
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp ha₀_w
    obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hs₀
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne
    have hstep_C' : ∀ (k : ℕ) (hk : k < w.length),
        equivW (w.get ⟨k, hk⟩).1 ∈ C' →
        equivW (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ hlen_pos⟩).1 ∈ C' := by
      intro k hk hmem
      let sk := w.get ⟨k, hk⟩
      let sn := w.get ⟨(k + 1) % w.length, Nat.mod_lt _ hlen_pos⟩
      let v := Mw.tgt (equivW sk.1)
      have hin : 0 < Mw.inDegC C' v :=
        Finset.card_pos.mpr ⟨equivW sk.1, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      have hout : 0 < Mw.outDegC C' v := by rw [hC'.2 v]; exact hin
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
      rcases Finset.mem_filter.mp he' with ⟨he'C', he'src⟩
      have hsrc_sn : Mw.src (equivW sn.1) = v := by
        rw [hstep_src sn (List.get_mem _ _), ← closed_walk_get_succ hne hwalk k hk]
        exact (hstep_tgt sk (List.get_mem _ _)).symm
      have he'_in_Cw : e' ∈ Cw.filter fun x => Mw.src x = v :=
        Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
      have hsn_in_Cw : equivW sn.1 ∈ Cw.filter fun x => Mw.src x = v :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨sn, List.get_mem _ _, rfl⟩),
          hsrc_sn⟩
      have hle1 : (Cw.filter fun x => Mw.src x = v).card ≤ 1 := by
        change Mw.outDegC Cw v ≤ 1; rw [hCw_out v]; split_ifs <;> omega
      have heq := Finset.card_le_one.mp hle1 _ hsn_in_Cw _ he'_in_Cw
      rwa [heq]
    have hall : ∀ m : ℕ, equivW (w.get ⟨(i₀.1 + m) % w.length, Nat.mod_lt _ hlen_pos⟩).1 ∈ C' := by
      intro m
      induction m with
      | zero =>
        have hmod : (i₀.1 + 0) % w.length = i₀.1 := by simp [Nat.mod_eq_of_lt i₀.2]
        have hget : w.get ⟨(i₀.1 + 0) % w.length, Nat.mod_lt _ hlen_pos⟩ = w.get i₀ := by
          congr 1; exact Fin.ext hmod
        rw [hget]; exact ha₀
      | succ m ih =>
        have h1 := hstep_C' ((i₀.1 + m) % w.length) (Nat.mod_lt _ hlen_pos) ih
        have hmod : ((i₀.1 + m) % w.length + 1) % w.length = (i₀.1 + (m + 1)) % w.length := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hget : w.get ⟨((i₀.1 + m) % w.length + 1) % w.length, Nat.mod_lt _ hlen_pos⟩ =
            w.get ⟨(i₀.1 + (m + 1)) % w.length, Nat.mod_lt _ hlen_pos⟩ := by
          congr 1; exact Fin.ext hmod
        rwa [hget] at h1
    refine Finset.Subset.antisymm hsub fun e' he' => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he')
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
    let m := (j.1 + w.length - i₀.1) % w.length
    have hidx : (i₀.1 + m) % w.length = j.1 := by
      have h1 : (i₀.1 + m) % w.length = (i₀.1 + (j.1 + w.length - i₀.1)) % w.length := by
        dsimp only [m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show i₀.1 + (j.1 + w.length - i₀.1) = j.1 + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hget : w.get ⟨(i₀.1 + m) % w.length, Nat.mod_lt _ hlen_pos⟩ = w.get j := by
      congr 1; exact Fin.ext hidx
    rw [← hget]; exact hall m
  -- Extract the exact dual dicut shore `U : Finset M.Face`!
  obtain ⟨U0, hU_shore, hU_out⟩ :=
    OrientedCombMap.exists_dual_dicut_of_simple_dicycle Mw hconn hP hCw_simple
  let U : Finset M.Face := U0
  have hmem_false : ∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U := by
    intro e
    by_cases ht : (e, true) ∈ w
    · have hfl : flipW e = true := decide_eq_true ht
      have he_in : equivW e ∈ Mw.dualOutDarts U := by
        rw [hU_out]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, true), ht, rfl⟩)
      have hcr := (Finset.mem_filter.mp he_in).2
      change M.faceOf (equivW e).1 ∈ U ∧ M.faceOf (M.α (equivW e).1) ∉ U at hcr
      rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α, hfl] at hcr
      simp only [↓reduceIte] at hcr
      exact ⟨fun hf => (hno_both e hf ht).elim, fun h => (hcr.2 h.1).elim⟩
    · have hfl : flipW e = false := decide_eq_false ht
      have hiff : equivW e ∈ Mw.dualOutDarts U ↔ equivW e ∈ Cw := by rw [hU_out]
      simp only [OrientedCombMap.dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      change (M.faceOf (equivW e).1 ∈ U ∧ M.faceOf (M.α (equivW e).1) ∉ U) ↔ equivW e ∈ Cw at hiff
      rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α, hfl] at hiff
      simp only [Bool.false_eq_true, ↓reduceIte] at hiff
      rw [hiff]
      simp only [Cw, wArcs, List.mem_toFinset, List.mem_map]
      constructor
      · intro hf; exact ⟨(e, false), hf, rfl⟩
      · rintro ⟨⟨e', b'⟩, hs', heq⟩
        have hee : e' = e := equivW.injective heq
        subst hee
        cases b'
        · exact hs'
        · exact (ht hs').elim
  have hmem_true : ∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U := by
    intro e
    constructor
    · intro ht
      have hfl : flipW e = true := decide_eq_true ht
      have he_in : equivW e ∈ Mw.dualOutDarts U := by
        rw [hU_out]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, true), ht, rfl⟩)
      have hcr := (Finset.mem_filter.mp he_in).2
      change M.faceOf (equivW e).1 ∈ U ∧ M.faceOf (M.α (equivW e).1) ∉ U at hcr
      rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α, hfl] at hcr
      simp only [↓reduceIte] at hcr
      exact ⟨hcr.2, hcr.1⟩
    · rintro ⟨h1, h2⟩
      by_contra ht
      have hfl : flipW e = false := decide_eq_false ht
      have hin : equivW e ∈ Mw.dualInDarts U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change M.faceOf (equivW e).1 ∉ U
          rw [reorientFwdEquiv_faceOf, hfl]; simpa using h1
        · change M.faceOf (M.α (equivW e).1) ∈ U
          rw [reorientFwdEquiv_faceOf_α, hfl]; simpa using h2
      rw [hU_shore.2.2] at hin
      exact Finset.notMem_empty _ hin
  have hcard_false : (w.filter fun s => !s.2).length = (M.dualOutDarts U).card := by
    have hnd_f : ((w.filter fun s => !s.2).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndE
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd_f]
    congr 1; ext e
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true',
      OrientedCombMap.dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e', b'⟩, ⟨hm, hb⟩, rfl⟩; subst hb; exact (hmem_false e').mp hm
    · intro h; exact ⟨(e, false), ⟨(hmem_false e).mpr h, rfl⟩, rfl⟩
  have hcard_true : (w.filter fun s => s.2).length = (M.dualInDarts U).card := by
    have hnd_t : ((w.filter fun s => s.2).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndE
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd_t]
    congr 1; ext e
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
      OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e', b'⟩, ⟨hm, hb⟩, rfl⟩; subst hb; exact (hmem_true e').mp hm
    · intro h; exact ⟨(e, true), ⟨(hmem_true e).mpr h, rfl⟩, rfl⟩
  have hwalkK_cnt : walkK w =
      ((w.filter fun s => !s.2).length : ℤ) + 2 * ((w.filter fun s => s.2).length : ℤ) := by
    have haux : ∀ l : List (M.FwdDarts × Bool),
        walkK l = ((l.filter fun s => !s.2).length : ℤ) + 2 * ((l.filter fun s => s.2).length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons s ws ih =>
        simp only [walkK_cons, List.filter_cons, ih]
        cases hs : s.2
        · simp [stepK, hs]; omega
        · simp [stepK, hs]; omega
    exact haux w
  have hwalkK_eq :
      walkK w = (∑ f ∈ U, (faceLoad M f : ℤ)) - 3 * (internalCount (dSrc M) (dDst M) U : ℤ) := by
    have hsum := sum_faceLoad_eq_three_internal_add_cut M U
    have hsumZ : (∑ f ∈ U, (faceLoad M f : ℤ)) =
        3 * (internalCount (dSrc M) (dDst M) U : ℤ) +
        ((M.dualOutDarts U).card : ℤ) + 2 * ((M.dualInDarts U).card : ℤ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum
    rw [hwalkK_cnt, hcard_false, hcard_true]; omega
  have hwalkK_z3 : (walkK w : ZMod 3) = ∑ f ∈ U, (faceLoad M f : ZMod 3) := by
    have hcast := congrArg (Int.cast (R := ZMod 3)) hwalkK_eq
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast] at hcast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, sub_zero] at hcast
    exact hcast
  have hwalkAR : ∀ c : M.FwdDarts → Bool,
      walkA c w =
        (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) -
        (internalCount (dSrc M) (dDst M) U : ℤ) ∧
      walkR c w =
        (∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ)) -
        2 * (internalCount (dSrc M) (dDst M) U : ℤ) := by
    intro c
    have hwalkA_cnt : walkA c w =
        ((w.filter fun s => decide (c s.1 = s.2)).length : ℤ) := by
      have haux : ∀ l : List (M.FwdDarts × Bool),
          walkA c l = ((l.filter fun s => decide (c s.1 = s.2)).length : ℤ) := by
        intro l
        induction l with
        | nil => simp
        | cons s ws ih =>
          simp only [walkA_cons, List.filter_cons, ih]
          cases hc : c s.1 <;> cases hb : s.2 <;> simp [stepA, hc, hb] <;> omega
      exact haux w
    have hcard_A : (w.filter fun s => decide (c s.1 = s.2)).length =
        (Finset.univ.filter fun e : M.FwdDarts =>
          oriSrc (dSrc M) (dDst M) c e ∈ U ∧ oriDst (dSrc M) (dDst M) c e ∉ U).card := by
      have hnd_a : ((w.filter fun s => decide (c s.1 = s.2)).map Prod.fst).Nodup :=
        List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndE
      rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd_a]
      congr 1; ext e
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', b'⟩, ⟨hm, hcb⟩, rfl⟩
        cases b'
        · have h1 := (hmem_false e').mp hm
          simpa [oriSrc, oriDst, hcb, dSrc, dDst] using h1
        · have h1 := (hmem_true e').mp hm
          simpa [oriSrc, oriDst, hcb, dSrc, dDst] using And.intro h1.2 h1.1
      · rintro ⟨h1, h2⟩
        cases hc : c e
        · simp only [oriSrc, oriDst, hc, Bool.false_eq_true, ↓reduceIte, dSrc, dDst] at h1 h2
          exact ⟨(e, false), ⟨(hmem_false e).mpr ⟨h1, h2⟩, hc⟩, rfl⟩
        · simp only [oriSrc, oriDst, hc, ↓reduceIte, dSrc, dDst] at h1 h2
          exact ⟨(e, true), ⟨(hmem_true e).mpr ⟨h2, h1⟩, hc⟩, rfl⟩
    have hA_eq : walkA c w =
        (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) -
        (internalCount (dSrc M) (dDst M) U : ℤ) := by
      have hsum := sum_oriOutDeg_eq_internal_add_out M c U
      have hsumZ : (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) =
          (internalCount (dSrc M) (dDst M) U : ℤ) +
          ((Finset.univ.filter fun e : M.FwdDarts =>
            oriSrc (dSrc M) (dDst M) c e ∈ U ∧ oriDst (dSrc M) (dDst M) c e ∉ U).card : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum
      rw [hwalkA_cnt, hcard_A]; omega
    have hKR := walkK_eq_add c w
    have hdiff_sum :
        (∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ)) =
        (∑ f ∈ U, (faceLoad M f : ℤ)) - (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact Nat.cast_sub (oriOutDeg_le_faceLoad M c f)
    refine ⟨hA_eq, ?_⟩
    omega
  have hfiber : ∀ v : M.Vertex, v ∉ w.map (stepSrc M.src M.tgt) →
      ∀ f₁ f₂ : M.Face, FaceIncident M.toCombMap v f₁ → FaceIncident M.toCombMap v f₂ →
        (f₁ ∈ U ↔ f₂ ∈ U) := by
    intro v hv f₁ f₂ ⟨d₁, hv₁, hf₁⟩ ⟨d₂, hv₂, hf₂⟩
    have hv_dst : v ∉ w.map (stepDst M.src M.tgt) :=
      fun h => hv ((map_stepDst_perm_map_stepSrc hwalk).subset h)
    have hstep_σ : ∀ d : D, M.vertOf d = v → (M.faceOf d ∈ U ↔ M.faceOf (M.σ d) ∈ U) := by
      intro d hd
      let d' := M.σ d
      have hd'v : M.vertOf d' = v := (M.vertOf_σ d).trans hd
      have hface_eq : M.faceOf (M.α d') = M.faceOf d := M.faceOf_α_σ d
      rw [← hface_eq]
      cases hdir : M.dir d'
      · have hαdir : M.dir (M.α d') = true := by rw [M.dir_α, hdir]; rfl
        let e : M.FwdDarts := ⟨M.α d', hαdir⟩
        have htgt : M.tgt e = v := by simp [OrientedCombMap.tgt, e, M.α_invol, hd'v]
        have hnf : (e, false) ∉ w := fun hm =>
          hv_dst (List.mem_map.mpr ⟨(e, false), hm, by simp [stepDst, htgt]⟩)
        have hnt : (e, true) ∉ w := fun hm =>
          hv (List.mem_map.mpr ⟨(e, true), hm, by simp [stepSrc, htgt]⟩)
        have h1 := mt (hmem_false e).mpr hnf
        have h2 := mt (hmem_true e).mpr hnt
        simp only [e, M.α_invol] at h1 h2
        tauto
      · let e : M.FwdDarts := ⟨d', hdir⟩
        have hsrc : M.src e = v := hd'v
        have hnf : (e, false) ∉ w := fun hm =>
          hv (List.mem_map.mpr ⟨(e, false), hm, by simp [stepSrc, hsrc]⟩)
        have hnt : (e, true) ∉ w := fun hm =>
          hv_dst (List.mem_map.mpr ⟨(e, true), hm, by simp [stepDst, hsrc]⟩)
        have h1 := mt (hmem_false e).mpr hnf
        have h2 := mt (hmem_true e).mpr hnt
        simp only [e] at h1 h2
        tauto
    have hsc_d : M.σ.SameCycle d₁ d₂ := orbitOf_eq_iff.mp (hv₁.trans hv₂.symm)
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp hsc_d
    rw [← hf₁, ← hf₂, ← hk]
    clear hf₁ hf₂ hk hsc_d hv₂ f₁ f₂ d₂
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hvk : M.vertOf ((M.σ ^ k) d₁) = v := by
        have : M.σ.SameCycle d₁ ((M.σ ^ k) d₁) := (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨k, rfl⟩
        exact (orbitOf_eq_iff.mpr this.symm).trans hv₁
      exact ih.trans (hstep_σ _ hvk)
  exact ⟨U, hU_shore.1, hU_shore.2.1, hmem_false, hmem_true, hwalkK_eq, hwalkK_z3, hwalkAR, hfiber⟩

end ShoreCostIdentities

/-! ## Section 3: Universal Shore Lower Bound & Zero- and One-Mark `ZMod 3` Dicoloring -/

section ShoreLowerBoundAndSmallMarks

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- In a loopless digon-free oriented map, every nonempty directed circulation has at least 3 arcs. -/
lemma card_ge_three_of_isDicycle (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    {C : Finset M.FwdDarts} (hC : M.IsDicycle C) :
    3 ≤ C.card := by
  have hnext : ∀ e ∈ C, ∃ e' ∈ C, M.src e' = M.tgt e := fun e he => by
    have hin : 0 < M.inDegC C (M.tgt e) :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hout : 0 < M.outDegC C (M.tgt e) := by rw [hC.2]; exact hin
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
    exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  obtain ⟨e₀, he₀⟩ := hC.1
  obtain ⟨e₁, he₁, h01⟩ := hnext e₀ he₀
  obtain ⟨e₂, he₂, h12⟩ := hnext e₁ he₁
  have hne01 : e₀ ≠ e₁ := fun h => hloop e₀ (h ▸ h01)
  have hne12 : e₁ ≠ e₂ := fun h => hloop e₁ (h ▸ h12)
  have hne02 : e₀ ≠ e₂ := fun h => hnd e₀ e₁ ⟨by rw [h, h12], h01.symm⟩
  have hsub : ({e₀, e₁, e₂} : Finset M.FwdDarts) ⊆ C := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hcard3 : ({e₀, e₁, e₂} : Finset M.FwdDarts).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  calc 3 = ({e₀, e₁, e₂} : Finset M.FwdDarts).card := hcard3.symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- **Universal Dual-Shore Lower Bound (`k(U) ≥ 3`, allowing parallel same-direction arcs!):**
On any connected loopless digon-free oriented map, every proper nonempty dual shore `U` satisfies
`3 + 3 * i(U) ≤ ∑ f ∈ U, faceLoad M f`. -/
theorem shore_k_ge_three (M : OrientedCombMap D)
    (hconn : M.numComps = 1)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (U : Finset M.Face) (hUne : U.Nonempty) (hUnu : U ≠ Finset.univ) :
    3 + 3 * internalCount (dSrc M) (dDst M) U ≤ ∑ f ∈ U, faceLoad M f := by
  rw [sum_faceLoad_eq_three_internal_add_cut]
  by_cases hin : M.dualInDarts U = ∅
  · have hdc := M.dual_dicut_is_dicycle hconn ⟨hUne, hUnu, hin⟩
    have h3 := card_ge_three_of_isDicycle M hloop hnd hdc
    omega
  · by_cases hout : M.dualOutDarts U = ∅
    · have hUc_ne : Uᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        exact hUnu h
      have hUc_nu : Uᶜ ≠ Finset.univ := fun h => by
        obtain ⟨f, hf⟩ := hUne
        exact Finset.mem_compl.mp (h ▸ Finset.mem_univ f) hf
      have hUc_in : M.dualInDarts Uᶜ = ∅ := by
        rw [← hout]; ext e; simp [OrientedCombMap.dualInDarts, OrientedCombMap.dualOutDarts]
      have hUc_out : M.dualOutDarts Uᶜ = M.dualInDarts U := by
        ext e; simp [OrientedCombMap.dualInDarts, OrientedCombMap.dualOutDarts]
      have hdc := M.dual_dicut_is_dicycle hconn ⟨hUc_ne, hUc_nu, hUc_in⟩
      have h3 := card_ge_three_of_isDicycle M hloop hnd hdc
      rw [hUc_out] at h3
      omega
    · have h1 : 1 ≤ (M.dualOutDarts U).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout)
      have h2 : 1 ≤ (M.dualInDarts U).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hin)
      omega

/-- **Zero-Mark & One-Mark `ZMod 3` Potential & Acyclic 2-Coloring Theorem:**
On any connected planar loopless digon-free oriented map whose defective faces (`¬ (3 ∣ faceLoad M f)`)
are all incident to a vertex set `S` of size `≤ 1`:
1. there exists a `ZMod 3` potential `pot : M.Vertex → ZMod 3` increasing by `+1` along every arc
   with both endpoints outside `S`, and
2. `col2 v := decide (v ∈ S ∨ pot v = 2)` is a valid 2-dicoloring of the primal digraph (no
   monochromatic directed cycle). -/
theorem planar_zero_or_one_mark_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (S : Finset M.Vertex) (hS : S.card ≤ 1)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ (pot : M.Vertex → ZMod 3) (col2 : M.Vertex → Bool),
      (∀ e : M.FwdDarts, M.src e ∉ S → M.tgt e ∉ S →
        pot (M.tgt e) - pot (M.src e) = 1) ∧
      (∀ (b : Bool) (cyc : List M.Vertex),
        IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
        ¬ (∀ v ∈ cyc, col2 v = b)) := by
  let wgt : M.FwdDarts × Bool → ZMod 3 := fun s => if s.2 then -1 else 1
  have hrev : ∀ s, wgt (stepRev s) = -wgt s := fun s => by
    cases s with | mk e b => cases b <;> simp [wgt, stepRev]
  have hsum_wgt : ∀ w : List (M.FwdDarts × Bool), (w.map wgt).sum = (walkK w : ZMod 3) := by
    intro w
    induction w with
    | nil => simp
    | cons s ws ih =>
      simp only [List.map_cons, List.sum_cons, walkK_cons, Int.cast_add, ih]
      congr 1
      cases s with
      | mk e b =>
        cases b
        · simp [wgt, stepK]
        · simp [wgt, stepK]; decide
  have hzero : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ (S : Set M.Vertex)) →
      (w.map wgt).sum = 0 := by
    intro u w hsc hav
    obtain ⟨U, _, _, _, _, _, hKz3, _, hfiber⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [hsum_wgt w, hKz3]
    by_cases hSemp : S = ∅
    · refine Finset.sum_eq_zero fun f _ => ?_
      have hdvd : 3 ∣ faceLoad M f := by
        by_contra hndvd
        obtain ⟨v, hv, _⟩ := hdef f hndvd
        rw [hSemp] at hv; exact Finset.notMem_empty _ hv
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]; push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul]
    · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
      have hS_eq : S = {s₀} := by
        have hsub : ({s₀} : Finset M.Vertex) ⊆ S := Finset.singleton_subset_iff.mpr hs₀
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hS)).symm
      have hs₀_av : s₀ ∉ w.map (stepSrc M.src M.tgt) := fun hm => hav s₀ hm hs₀
      by_cases hex : ∃ f₀ ∈ U, FaceIncident M.toCombMap s₀ f₀
      · obtain ⟨f₀, hf₀U, hinc₀⟩ := hex
        have hall_in : ∀ f : M.Face, FaceIncident M.toCombMap s₀ f → f ∈ U := fun f hinc =>
          (hfiber s₀ hs₀_av f₀ f hinc₀ hinc).mp hf₀U
        have htot0 : ∑ f : M.Face, (faceLoad M f : ZMod 3) = 0 := by
          have h1 : (∑ f : M.Face, (faceLoad M f : ZMod 3)) = ((∑ f : M.Face, faceLoad M f : ℕ) : ZMod 3) := by
            push_cast; rfl
          rw [h1, sum_faceLoad]; push_cast
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [h3, zero_mul]
        have hcompl0 : ∑ f ∈ Uᶜ, (faceLoad M f : ZMod 3) = 0 := by
          refine Finset.sum_eq_zero fun f hf => ?_
          have hfnotU : f ∉ U := Finset.mem_compl.mp hf
          have hdvd : 3 ∣ faceLoad M f := by
            by_contra hndvd
            obtain ⟨v, hv, hinc⟩ := hdef f hndvd
            rw [hS_eq, Finset.mem_singleton] at hv
            subst hv
            exact hfnotU (hall_in f hinc)
          obtain ⟨q, hq⟩ := hdvd
          rw [hq]; push_cast
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [h3, zero_mul]
        have hadd := Finset.sum_add_sum_compl U (fun f => (faceLoad M f : ZMod 3))
        rw [hcompl0, add_zero] at hadd
        exact hadd.trans htot0
      · push Not at hex
        refine Finset.sum_eq_zero fun f hfU => ?_
        have hdvd : 3 ∣ faceLoad M f := by
          by_contra hndvd
          obtain ⟨v, hv, hinc⟩ := hdef f hndvd
          rw [hS_eq, Finset.mem_singleton] at hv
          subst hv
          exact hex f hfU hinc
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]; push_cast
        have h3 : (3 : ZMod 3) = 0 := by decide
        rw [h3, zero_mul]
  obtain ⟨pot, hpot⟩ := potential_of_zero_periods (src := M.src) (dst := M.tgt)
    (S : Set M.Vertex) wgt hrev hzero
  have hpot_arc : ∀ e : M.FwdDarts, M.src e ∉ S → M.tgt e ∉ S →
      pot (M.tgt e) - pot (M.src e) = 1 := fun e hu hv => hpot e hu hv
  let col2 : M.Vertex → Bool := fun v => decide (v ∈ S ∨ pot v = 2)
  refine ⟨pot, col2, hpot_arc, fun b cyc hcyc hall => ?_⟩
  obtain ⟨u, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
  have hw_len : 1 ≤ w.length := by
    cases w with
    | nil => exact (hsc.1 rfl).elim
    | cons _ _ => simp
  have hstep_fwd : ∀ s ∈ w, ∃ e : M.FwdDarts, s = (e, false) := fun s hs => by
    cases s with | mk e d =>
    have hsf : d = false := hfwd (e, d) hs
    exact ⟨e, by simp [hsf]⟩
  cases b
  · -- Class `false`: every vertex on `cyc` has `v ∉ S` and `pot v ≠ 2`.
    have hcases3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hstep_val : ∀ s ∈ w,
        pot (stepSrc M.src M.tgt s) = 0 ∧ pot (stepDst M.src M.tgt s) = 1 := by
      intro s hs
      obtain ⟨e, rfl⟩ := hstep_fwd s hs
      have hu_mem : M.src e ∈ cyc := hmap ▸ List.mem_map.mpr ⟨(e, false), hs, rfl⟩
      have hv_mem : M.tgt e ∈ cyc := hmap ▸ stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs
      have hcu : col2 (M.src e) = false := hall (M.src e) hu_mem
      have hcv : col2 (M.tgt e) = false := hall (M.tgt e) hv_mem
      simp only [col2, decide_eq_false_iff_not, not_or] at hcu hcv
      have hdiff := hpot_arc e hcu.1 hcv.1
      rcases hcases3 (pot (M.src e)) with hu0 | hu1 | hu2
      · refine ⟨hu0, ?_⟩
        rw [hu0, sub_zero] at hdiff; exact hdiff
      · exfalso; apply hcv.2
        rw [hu1] at hdiff
        have : pot (M.tgt e) = 1 + 1 := eq_add_of_sub_eq hdiff
        rw [this]; decide
      · exact (hcu.2 hu2).elim
    have h0 := hstep_val (w.get ⟨0, hw_len⟩) (List.get_mem _ _)
    have h1 := hstep_val (w.get ⟨1 % w.length, Nat.mod_lt _ hw_len⟩) (List.get_mem _ _)
    have hlink := congrArg pot (closed_walk_get_succ hsc.1 hsc.2.1 0 hw_len)
    simp only [zero_add] at hlink
    rw [h0.2, h1.1] at hlink
    exact absurd hlink (by decide)
  · -- Class `true`: every vertex on `cyc` has `v ∈ S ∨ pot v = 2`.
    have hno_ord_edge : ∀ s ∈ w, stepSrc M.src M.tgt s ∈ S ∨ stepDst M.src M.tgt s ∈ S := by
      intro s hs
      obtain ⟨e, rfl⟩ := hstep_fwd s hs
      by_contra hnot; push Not at hnot
      have hu_mem : M.src e ∈ cyc := hmap ▸ List.mem_map.mpr ⟨(e, false), hs, rfl⟩
      have hv_mem : M.tgt e ∈ cyc := hmap ▸ stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs
      have hcu : col2 (M.src e) = true := hall (M.src e) hu_mem
      have hcv : col2 (M.tgt e) = true := hall (M.tgt e) hv_mem
      simp only [col2, decide_eq_true_eq] at hcu hcv
      have hpu : pot (M.src e) = 2 := hcu.resolve_left hnot.1
      have hpv : pot (M.tgt e) = 2 := hcv.resolve_left hnot.2
      have hdiff := hpot_arc e hnot.1 hnot.2
      rw [hpu, hpv, sub_self] at hdiff
      exact absurd hdiff (by decide)
    -- Every step has an endpoint in `S`; since `|S| ≤ 1` and `(w.map stepSrc).Nodup`, `w.length ≤ 2`,
    -- contradicting looplessness + no digons!
    have hex_S : ∃ s₀ ∈ w.map (stepSrc M.src M.tgt), s₀ ∈ S := by
      have h0 := hno_ord_edge (w.get ⟨0, hw_len⟩) (List.get_mem _ _)
      rcases h0 with h | h
      · exact ⟨_, List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, h⟩
      · exact ⟨_, stepDst_mem_map_stepSrc_of_closed hsc.2.1 (List.get_mem _ _), h⟩
    obtain ⟨s₀, hs₀_mem, hs₀_S⟩ := hex_S
    have hS_eq : S = {s₀} := by
      have hsub : ({s₀} : Finset M.Vertex) ⊆ S := Finset.singleton_subset_iff.mpr hs₀_S
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hS)).symm
    have hlen_ge3 : 3 ≤ w.length := by
      have hle2 : ¬ (w.length ≤ 2) := by
        intro hle
        cases w with
        | nil => exact hsc.1 rfl
        | cons st₀ rest =>
          obtain ⟨e₀, rfl⟩ := hstep_fwd st₀ (List.mem_cons_self ..)
          cases rest with
          | nil =>
            have h1 := hsc.2.1.1; have h2 := hsc.2.1.2
            exact hloop e₀ (h1.trans h2.symm)
          | cons st₁ rest' =>
            obtain ⟨e₁, rfl⟩ := hstep_fwd st₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            cases rest' with
            | cons _ _ => simp at hle
            | nil =>
              have h1 := hsc.2.1.1
              have h2 := hsc.2.1.2.1
              have h3 := hsc.2.1.2.2
              exact hnd e₀ e₁ ⟨h1.trans h3.symm, h2.symm⟩
      omega
    -- Among 3 consecutive indices `0, 1, 2`, at least one edge `(k, (k+1) % len)` avoids `s₀`!
    obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp hs₀_mem
    have hget_ne : ∀ i : Fin w.length, i.1 ≠ k₀.1 → stepSrc M.src M.tgt (w.get i) ≠ s₀ := by
      intro i hne heq
      have hinj := List.nodup_iff_injective_get.mp hsc.2.2.1
      have h1 : (w.map (stepSrc M.src M.tgt)).get (i.cast (List.length_map _).symm) =
          (w.map (stepSrc M.src M.tgt)).get k₀ := by
        rw [hk₀]
        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        simpa [List.get_eq_getElem] using heq
      have h2 := hinj h1
      exact hne (by simpa using congrArg Fin.val h2)
    let j : ℕ := (k₀.1 + 1) % w.length
    have hj_lt : j < w.length := Nat.mod_lt _ hw_len
    let j2 : ℕ := (j + 1) % w.length
    have hj2_lt : j2 < w.length := Nat.mod_lt _ hw_len
    have hj_ne : j ≠ k₀.1 := by
      dsimp only [j]
      by_cases hlt : k₀.1 + 1 < w.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hk1 : k₀.1 + 1 = w.length := by have := k₀.2; simp at this; omega
        rw [hk1, Nat.mod_self]; omega
    have hj2_ne : j2 ≠ k₀.1 := by
      have hk0_lt : k₀.1 < w.length := by simpa using k₀.2
      have hmod2 : j2 = (k₀.1 + 2) % w.length := by
        dsimp only [j2, j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod2]
      by_cases hlt : k₀.1 + 2 < w.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hsub : (k₀.1 + 2) % w.length = k₀.1 + 2 - w.length := by
          have h1 : k₀.1 + 2 = (k₀.1 + 2 - w.length) + w.length := by omega
          conv_lhs => rw [h1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsub]; omega
    have hor := hno_ord_edge (w.get ⟨j, hj_lt⟩) (List.get_mem _ _)
    rcases hor with hsrc_S | hdst_S
    · rw [hS_eq, Finset.mem_singleton] at hsrc_S
      exact hget_ne ⟨j, hj_lt⟩ hj_ne hsrc_S
    · rw [hS_eq, Finset.mem_singleton] at hdst_S
      rw [closed_walk_get_succ hsc.1 hsc.2.1 j hj_lt] at hdst_S
      exact hget_ne ⟨j2, hj2_lt⟩ hj2_ne hdst_S

end ShoreLowerBoundAndSmallMarks

/-! ## Section 4: Master Core Theorem I (Two-Mark Exact 3-Way DAG Flips & Exact 2-of-3 Linear Orders) -/

section MasterCoreTheoremI

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper: build two disjoint face sets `U₁, U₂` covering all faces incident to a vertex set `S`
of cardinality `≤ 2`, such that every simple circuit avoiding `S` either contains or avoids each
`Uᵢ` completely. -/
private lemma exists_two_disjoint_face_groups (M : OrientedCombMap D)
    (S : Finset M.Vertex) (hS : S.card ≤ 2) :
    ∃ U₁ U₂ : Finset M.Face,
      Disjoint U₁ U₂ ∧
      (∀ f : M.Face, f ∉ U₁ → f ∉ U₂ → ∀ v ∈ S, ¬ FaceIncident M.toCombMap v f) ∧
      (∀ X : Finset M.Face,
        (∀ v ∈ S, ∀ f₁ f₂ : M.Face,
          FaceIncident M.toCombMap v f₁ → FaceIncident M.toCombMap v f₂ → (f₁ ∈ X ↔ f₂ ∈ X)) →
        (U₁ ⊆ X ∨ Disjoint U₁ X) ∧ (U₂ ⊆ X ∨ Disjoint U₂ X)) := by
  by_cases h0 : S = ∅
  · subst h0
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, fun _ _ _ v hv => (Finset.notMem_empty v hv).elim,
      fun _ _ => ⟨Or.inl (Finset.empty_subset _), Or.inl (Finset.empty_subset _)⟩⟩
  · obtain ⟨s₁, hs₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    let F₁ : Finset M.Face := Finset.univ.filter fun f => FaceIncident M.toCombMap s₁ f
    by_cases h1 : S = {s₁}
    · refine ⟨F₁, ∅, Finset.disjoint_empty_right _, ?_, fun X hfib => ?_⟩
      · intro f hf1 _ v hv hinc
        rw [h1, Finset.mem_singleton] at hv; subst hv
        exact hf1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
      · refine ⟨?_, Or.inl (Finset.empty_subset _)⟩
        by_cases hne : (F₁ ∩ X).Nonempty
        · left; obtain ⟨f₀, hf₀⟩ := hne
          rcases Finset.mem_inter.mp hf₀ with ⟨hf₀F, hf₀X⟩
          intro f hf
          exact (hfib s₁ hs₁ f₀ f (Finset.mem_filter.mp hf₀F).2 (Finset.mem_filter.mp hf).2).mp hf₀X
        · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    · have hex2 : ∃ s₂ ∈ S, s₂ ≠ s₁ := by
        by_contra hall; push Not at hall
        apply h1; ext v; simp only [Finset.mem_singleton]
        exact ⟨fun hv => hall v hv, fun hv => hv ▸ hs₁⟩
      obtain ⟨s₂, hs₂, hne21⟩ := hex2
      have hS_eq : S = {s₁, s₂} := by
        have hsub : ({s₁, s₂} : Finset M.Vertex) ⊆ S := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
          · exact hs₁
          · rw [Finset.mem_singleton.mp h]; exact hs₂
        have hcard : ({s₁, s₂} : Finset M.Vertex).card = 2 := Finset.card_pair hne21.symm
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      let F₂ : Finset M.Face := (Finset.univ.filter fun f => FaceIncident M.toCombMap s₂ f) \ F₁
      refine ⟨F₁, F₂, Finset.disjoint_sdiff, ?_, fun X hfib => ?_⟩
      · intro f hf1 hf2 v hv hinc
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hf1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
        · exact hf2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, hf1⟩)
      · constructor
        · by_cases hne : (F₁ ∩ X).Nonempty
          · left; obtain ⟨f₀, hf₀⟩ := hne
            rcases Finset.mem_inter.mp hf₀ with ⟨hf₀F, hf₀X⟩
            intro f hf
            exact (hfib s₁ hs₁ f₀ f (Finset.mem_filter.mp hf₀F).2 (Finset.mem_filter.mp hf).2).mp hf₀X
          · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        · by_cases hne : (F₂ ∩ X).Nonempty
          · left; obtain ⟨f₀, hf₀⟩ := hne
            rcases Finset.mem_inter.mp hf₀ with ⟨hf₀F, hf₀X⟩
            intro f hf
            have hinc0 : FaceIncident M.toCombMap s₂ f₀ :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf₀F).1).2
            have hinc : FaceIncident M.toCombMap s₂ f :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2
            exact (hfib s₂ hs₂ f₀ f hinc0 hinc).mp hf₀X
          · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Helper: evenness of `∑ f ∈ X, g f` when `g` is even on `U₁`, `U₂`, and pointwise outside
`U₁ ∪ U₂`, and `X` is saturated with respect to disjoint `U₁, U₂`. -/
private lemma even_sum_of_two_groups {α : Type*} [DecidableEq α] (g : α → ℕ)
    (U₁ U₂ X : Finset α) (hdisj : Disjoint U₁ U₂)
    (he1 : Even (∑ x ∈ U₁, g x)) (he2 : Even (∑ x ∈ U₂, g x))
    (heout : ∀ x, x ∉ U₁ → x ∉ U₂ → Even (g x))
    (hsat1 : U₁ ⊆ X ∨ Disjoint U₁ X) (hsat2 : U₂ ⊆ X ∨ Disjoint U₂ X) :
    Even (∑ x ∈ X, g x) := by
  have hpart : X = (X ∩ U₁) ∪ ((X ∩ U₂) ∪ (X \ (U₁ ∪ U₂))) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd1 : Disjoint (X ∩ U₁) ((X ∩ U₂) ∪ (X \ (U₁ ∪ U₂))) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2,
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h1).2)⟩
  have hd2 : Disjoint (X ∩ U₂) (X \ (U₁ ∪ U₂)) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hE1 : Even (∑ x ∈ X ∩ U₁, g x) := by
    rcases hsat1 with hsub | hdj
    · rw [Finset.inter_eq_right.mpr hsub]; exact he1
    · rw [Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.mp hdj]; exact ⟨0, by simp⟩
  have hE2 : Even (∑ x ∈ X ∩ U₂, g x) := by
    rcases hsat2 with hsub | hdj
    · rw [Finset.inter_eq_right.mpr hsub]; exact he2
    · rw [Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.mp hdj]; exact ⟨0, by simp⟩
  have hE3 : Even (∑ x ∈ X \ (U₁ ∪ U₂), g x) := by
    have hsum_ev : ∀ s : Finset α, (∀ x ∈ s, Even (g x)) → Even (∑ x ∈ s, g x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert a s ha ih =>
        intro h; rw [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self ..)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact hsum_ev _ fun x hx => by
      have hnot := (Finset.mem_sdiff.mp hx).2
      simp only [Finset.mem_union, not_or] at hnot
      exact heout x hnot.1 hnot.2
  exact hE1.add (hE2.add hE3)

/-- **Master Core Theorem I (`planar_two_mark_exact_three_dag_flips`):**
On any connected planar loopless digon-free `OrientedCombMap` (allowing same-direction parallel
arcs) whose defective faces (`¬ (3 ∣ faceLoad M f)`) are all incident with a vertex set `S` of
size `≤ 2`, there exists a 3-way arc partition `col : M.FwdDarts → Fin 3` AND three linear orders
`ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)` such that:
1. reversing any single color class makes the primal digraph acyclic,
2. for every color `i` and arc `e`, `e` reverses in `ord i` iff `col e = i`,
3. every arc goes strictly forward in **exactly 2** of the 3 linear orders. -/
theorem planar_two_mark_exact_three_dag_flips (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (S : Finset M.Vertex) (hS : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) := by
  obtain ⟨U₁, U₂, hdisj, hcov, hsat⟩ := exists_two_disjoint_face_groups M S hS
  have hdiv : ∀ f : M.Face, f ∉ U₁ → f ∉ U₂ → 3 ∣ faceLoad M f := fun f hf1 hf2 => by
    by_contra hndvd
    obtain ⟨v, hv, hinc⟩ := hdef f hndvd
    exact hcov f hf1 hf2 v hv hinc
  obtain ⟨a, _, _, ha_sum, ha_cut, ha_sh, ha_res, hev1, hev2, hev_out⟩ :=
    exists_even_residual_row_two_groups (dSrc M) (dDst M) (faceLoad M) U₁ U₂ hdisj hdiv
      (sum_faceLoad M) (shore_k_ge_three M hconn hloop hnd)
  obtain ⟨c, hc⟩ := exists_orientation_of_outdeg_demands (dSrc M) (dDst M) a ha_sum ha_cut
  have hA : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 1 ≤ walkA c w := by
    intro u w hsc
    obtain ⟨U, hUne, hUnu, _, _, _, _, hAR, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [(hAR c).1]
    have hsum_eq : ∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ) = ((∑ f ∈ U, a f : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl fun f _ => congrArg Nat.cast (hc f)
    rw [hsum_eq]
    have h1 := ha_sh U hUne hUnu
    omega
  have hR : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 2 ≤ walkR c w := by
    intro u w hsc
    obtain ⟨U, hUne, hUnu, _, _, _, _, hAR, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [(hAR c).2]
    have hsum_eq :
        ∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ) =
        ((∑ f ∈ U, (faceLoad M f - a f) : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl fun f _ => by rw [hc f]
    rw [hsum_eq]
    have h2 := ha_res U hUne hUnu
    omega
  have heven_R : ∀ u w, IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → Even (walkR c w) := by
    intro u w hsc hav
    obtain ⟨U, _, _, _, _, _, _, hAR, hfib⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [(hAR c).2]
    have hsum_eq :
        ∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ) =
        ((∑ f ∈ U, (faceLoad M f - a f) : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl fun f _ => by rw [hc f]
    rw [hsum_eq]
    have hsatU := hsat U fun v hv f₁ f₂ h1 h2 =>
      hfib v (fun hm => hav v hm hv) f₁ f₂ h1 h2
    obtain ⟨k, hk⟩ := even_sum_of_two_groups (fun f => faceLoad M f - a f) U₁ U₂ U hdisj
      hev1 hev2 hev_out hsatU.1 hsatU.2
    refine ⟨(k : ℤ) - (internalCount (dSrc M) (dDst M) U : ℤ), ?_⟩
    rw [hk]; push_cast; omega
  obtain ⟨p, hp⟩ := exists_ordinary_bit_of_even_R S heven_R
  exact two_mark_switch_and_split hS hA hR hp

/-- **Master Core Theorem I (Exact 2-of-3 Linear Orders Form):**
Direct export extracting the three linear orders giving every arc strictly forward in **exactly 2**
of the 3 orders (plus the exact 3-way DAG-flip partition). -/
theorem planar_two_mark_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (S : Finset M.Vertex) (hS : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2 := by
  obtain ⟨_, ord, _, _, hvote⟩ :=
    planar_two_mark_exact_three_dag_flips M hconn hP hloop hnd S hS hdef
  exact ⟨ord, hvote⟩

end MasterCoreTheoremI

/-! ## Section 5: Master Core Theorem II (Separated Marks: Exact Orders & Simultaneous Dicoloring) -/

section MasterCoreTheoremII

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Forward darts incident with an independent mark set `S`. -/
abbrev MarkedDarts (M : OrientedCombMap D) (S : Finset M.Vertex) : Type _ :=
  {e : M.FwdDarts // M.src e ∈ S ∨ M.tgt e ∈ S}

/-- Forward darts disjoint from a mark set `S`. -/
abbrev UnmarkedDarts (M : OrientedCombMap D) (S : Finset M.Vertex) : Type _ :=
  {e : M.FwdDarts // M.src e ∉ S ∧ M.tgt e ∉ S}

/-- Prescribed marked-source dual bit on `MarkedDarts M S`: `false` when `src ∈ S`, `true` when
`tgt ∈ S` (making every mark a source of `H`). -/
noncomputable def markedSourceBit (M : OrientedCombMap D) (S : Finset M.Vertex)
    (e : MarkedDarts M S) : Bool :=
  decide (M.tgt e.1 ∈ S)

/-- Dual outdegree of the marked-source edges at face `f`. -/
noncomputable def markedDualOutDeg (M : OrientedCombMap D) (S : Finset M.Vertex)
    (f : M.Face) : ℕ :=
  oriOutDeg (fun e : MarkedDarts M S => dSrc M e.1)
    (fun e : MarkedDarts M S => dDst M e.1) (markedSourceBit M S) f

/-- Dual indegree of the marked-source edges at face `f`. -/
noncomputable def markedDualInDeg (M : OrientedCombMap D) (S : Finset M.Vertex)
    (f : M.Face) : ℕ :=
  (Finset.univ.filter fun e : MarkedDarts M S =>
    oriDst (fun x : MarkedDarts M S => dSrc M x.1)
      (fun x : MarkedDarts M S => dDst M x.1) (markedSourceBit M S) e = f).card

/-- Number of marked-source dual edges leaving a face shore `X`. -/
noncomputable def markedDualHalfCut (M : OrientedCombMap D) (S : Finset M.Vertex)
    (X : Finset M.Face) : ℕ :=
  (Finset.univ.filter fun e : MarkedDarts M S =>
    oriSrc (fun x : MarkedDarts M S => dSrc M x.1)
      (fun x : MarkedDarts M S => dDst M x.1) (markedSourceBit M S) e ∈ X ∧
    oriDst (fun x : MarkedDarts M S => dSrc M x.1)
      (fun x : MarkedDarts M S => dDst M x.1) (markedSourceBit M S) e ∉ X).card

/-- **Exact Dual Balance of Marked-Source Edges (`marked_dual_balanced`):**
When `S` is independent, orienting every edge incident with `S` away from `S` produces a dual
orientation that is balanced (`outDeg = inDeg`) at EVERY face `f` — proved in 6 lines via the
bijection `d ↦ M.σ⁻¹ d` and `M.faceOf_α_σ`! -/
theorem marked_dual_balanced (M : OrientedCombMap D) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S)) (f : M.Face) :
    markedDualOutDeg M S f = markedDualInDeg M S f := by
  let markDart : MarkedDarts M S → D := fun e => if M.src e.1 ∈ S then e.1.1 else M.α e.1.1
  have hmd_vert : ∀ e : MarkedDarts M S, M.vertOf (markDart e) ∈ S := fun e => by
    dsimp only [markDart]; split_ifs with h
    · exact h
    · exact e.2.resolve_left h
  have hmd_src : ∀ e : MarkedDarts M S,
      oriSrc (fun x : MarkedDarts M S => dSrc M x.1)
        (fun x : MarkedDarts M S => dDst M x.1) (markedSourceBit M S) e = M.faceOf (markDart e) := by
    intro e; dsimp only [markDart, oriSrc, markedSourceBit, dSrc, dDst]
    by_cases hs : M.src e.1 ∈ S
    · have hnt : M.tgt e.1 ∉ S := fun ht => hind e.1 ⟨hs, ht⟩
      simp [hs, hnt]
    · have ht : M.tgt e.1 ∈ S := e.2.resolve_left hs
      simp [hs, ht]
  have hmd_dst : ∀ e : MarkedDarts M S,
      oriDst (fun x : MarkedDarts M S => dSrc M x.1)
        (fun x : MarkedDarts M S => dDst M x.1) (markedSourceBit M S) e = M.faceOf (M.α (markDart e)) := by
    intro e; dsimp only [markDart, oriDst, markedSourceBit, dSrc, dDst]
    by_cases hs : M.src e.1 ∈ S
    · have hnt : M.tgt e.1 ∉ S := fun ht => hind e.1 ⟨hs, ht⟩
      simp [hs, hnt]
    · have ht : M.tgt e.1 ∈ S := e.2.resolve_left hs
      simp [hs, ht, M.α_invol]
  have hmd_inj : Function.Injective markDart := by
    intro e₁ e₂ heq
    have hdir_case : ∀ (e : MarkedDarts M S), M.dir (markDart e) = true ↔ M.src e.1 ∈ S := by
      intro e; dsimp only [markDart]; split_ifs with h
      · exact ⟨fun _ => h, fun _ => e.1.2⟩
      · have hα : M.dir (M.α e.1.1) = false := by rw [M.dir_α, e.1.2]; rfl
        simp [hα, h]
    by_cases h1 : M.src e₁.1 ∈ S
    · have h2 : M.src e₂.1 ∈ S := (hdir_case e₂).mp (heq ▸ (hdir_case e₁).mpr h1)
      simp only [markDart, h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Subtype.ext heq)
    · have h2 : M.src e₂.1 ∉ S := fun h2 => h1 ((hdir_case e₁).mp (heq.symm ▸ (hdir_case e₂).mpr h2))
      simp only [markDart, h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Subtype.ext (M.α.injective heq))
  have hmd_surj : ∀ d : D, M.vertOf d ∈ S → ∃ e : MarkedDarts M S, markDart e = d := by
    intro d hd
    cases hdir : M.dir d
    · have hα : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
      let e0 : M.FwdDarts := ⟨M.α d, hα⟩
      have ht0 : M.tgt e0 ∈ S := by simpa [OrientedCombMap.tgt, e0, M.α_invol] using hd
      have hns0 : M.src e0 ∉ S := fun hs0 => hind e0 ⟨hs0, ht0⟩
      refine ⟨⟨e0, Or.inr ht0⟩, ?_⟩
      simp [markDart, hns0, e0, M.α_invol]
    · let e0 : M.FwdDarts := ⟨d, hdir⟩
      refine ⟨⟨e0, Or.inl hd⟩, ?_⟩
      simp [markDart, OrientedCombMap.src, hd, e0]
  have hout_eq : markedDualOutDeg M S f =
      (Finset.univ.filter fun d : D => M.faceOf d = f ∧ M.vertOf d ∈ S).card := by
    unfold markedDualOutDeg oriOutDeg
    refine Finset.card_bij (fun e _ => markDart e)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmd_src e).symm.trans (Finset.mem_filter.mp he).2, hmd_vert e⟩)
      (fun _ _ _ _ h => hmd_inj h)
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨_, hfd, hvd⟩
        obtain ⟨e, rfl⟩ := hmd_surj d hvd
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmd_src e).trans hfd⟩, rfl⟩)
  have hin_eq : markedDualInDeg M S f =
      (Finset.univ.filter fun d : D => M.faceOf (M.α d) = f ∧ M.vertOf d ∈ S).card := by
    unfold markedDualInDeg
    refine Finset.card_bij (fun e _ => markDart e)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmd_dst e).symm.trans (Finset.mem_filter.mp he).2, hmd_vert e⟩)
      (fun _ _ _ _ h => hmd_inj h)
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨_, hfd, hvd⟩
        obtain ⟨e, rfl⟩ := hmd_surj d hvd
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmd_dst e).trans hfd⟩, rfl⟩)
  rw [hout_eq, hin_eq]
  refine Finset.card_bij (fun d _ => M.σ d)
    (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨_, hfd, hvd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.faceOf_α_σ d).trans hfd,
        (M.vertOf_σ d).symm ▸ hvd⟩)
    (fun _ _ _ _ h => M.σ.injective h)
    (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨_, hfd, hvd⟩
      refine ⟨M.σ⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · have h1 := M.faceOf_α_σ (M.σ⁻¹ d)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        exact h1.symm.trans hfd
      · have h1 := M.vertOf_σ (M.σ⁻¹ d)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        exact h1 ▸ hvd)

/-- Shore identities for the balanced marked-source dual edges:
1. `∑ f ∈ X, markedDualOutDeg M S f = i_M(X) + s_M(X)`, and
2. `2 * s_M(X)` equals the total number of marked edges crossing `X` in either direction. -/
lemma marked_dual_shore_identities (M : OrientedCombMap D) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S)) (X : Finset M.Face) :
    let uM : MarkedDarts M S → M.Face := fun e => dSrc M e.1
    let vM : MarkedDarts M S → M.Face := fun e => dDst M e.1
    (∑ f ∈ X, markedDualOutDeg M S f =
      internalCount uM vM X + markedDualHalfCut M S X) ∧
    (2 * markedDualHalfCut M S X =
      (Finset.univ.filter fun e : MarkedDarts M S =>
        (M.faceOf e.1.1 ∈ X ∧ M.faceOf (M.α e.1.1) ∉ X) ∨
        (M.faceOf e.1.1 ∉ X ∧ M.faceOf (M.α e.1.1) ∈ X)).card) := by
  intro uM vM
  let cM := markedSourceBit M S
  have hout_sum : ∑ f ∈ X, markedDualOutDeg M S f =
      internalCount uM vM X + markedDualHalfCut M S X := by
    have htot : ∑ f ∈ X, markedDualOutDeg M S f =
        (Finset.univ.filter fun e : MarkedDarts M S => oriSrc uM vM cM e ∈ X).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := oriSrc uM vM cM) (t := X)]
      · refine Finset.sum_congr rfl fun f hf => ?_
        unfold markedDualOutDeg oriOutDeg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
      · intro e he; exact (Finset.mem_filter.mp he).2
    rw [htot]
    unfold internalCount internalEdges markedDualHalfCut
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hc : markedSourceBit M S e <;> simp [oriSrc, oriDst, cM, uM, vM, dSrc, dDst, hc] <;> tauto
    · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
        cases hc : markedSourceBit M S e <;> simp [oriSrc, oriDst, dSrc, dDst, hc] at h2 <;> tauto
  let inCut := (Finset.univ.filter fun e : MarkedDarts M S =>
    oriSrc uM vM cM e ∉ X ∧ oriDst uM vM cM e ∈ X).card
  have hin_sum : ∑ f ∈ X, markedDualInDeg M S f = internalCount uM vM X + inCut := by
    have htot : ∑ f ∈ X, markedDualInDeg M S f =
        (Finset.univ.filter fun e : MarkedDarts M S => oriDst uM vM cM e ∈ X).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := oriDst uM vM cM) (t := X)]
      · refine Finset.sum_congr rfl fun f hf => ?_
        unfold markedDualInDeg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
      · intro e he; exact (Finset.mem_filter.mp he).2
    rw [htot]
    unfold internalCount internalEdges
    dsimp only [inCut]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hc : markedSourceBit M S e <;> simp [oriSrc, oriDst, cM, uM, vM, dSrc, dDst, hc] <;> tauto
    · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
        cases hc : markedSourceBit M S e <;> simp [oriSrc, oriDst, cM, uM, vM, dSrc, dDst, hc] at h2 <;> tauto
  have hbal_X : ∑ f ∈ X, markedDualOutDeg M S f = ∑ f ∈ X, markedDualInDeg M S f :=
    Finset.sum_congr rfl fun f _ => marked_dual_balanced M S hind f
  have hcut_eq : markedDualHalfCut M S X = inCut := by omega
  have htot_cut : markedDualHalfCut M S X + inCut =
      (Finset.univ.filter fun e : MarkedDarts M S =>
        (M.faceOf e.1.1 ∈ X ∧ M.faceOf (M.α e.1.1) ∉ X) ∨
        (M.faceOf e.1.1 ∉ X ∧ M.faceOf (M.α e.1.1) ∈ X)).card := by
    unfold markedDualHalfCut; dsimp only [inCut]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hc : markedSourceBit M S e
      · simp [oriSrc, oriDst, cM, uM, vM, dSrc, dDst, hc]
      · simp [oriSrc, oriDst, cM, uM, vM, dSrc, dDst, hc]; tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  exact ⟨hout_sum, by omega⟩

/-- Helper: trace any `IsSimpleDicycle C` of `M' := reorientMap M flip` into an explicit
`IsSimpleCircuit M.src M.tgt u w` whose steps match `C` bijectively. -/
private lemma simpleDicycle_to_simpleCircuit (M : OrientedCombMap D)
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
    have hin : 0 < M'.inDegC C v := by
      unfold OrientedCombMap.inDegC
      exact Finset.card_pos.mpr ⟨e, by simp [he, ht]⟩
    have hout : 0 < M'.outDegC C v := by rw [hC.1.2 v]; exact hin
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
    simp only [Finset.mem_filter] at he'
    exact ⟨e', he'.1, he'.2⟩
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
  -- Prove `eList.toFinset = C` by minimality of `C`!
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
      have hlen : 1 ≤ j₀ - i₀ := by omega
      have h1 : eList.map M'.src = M'.src (seq i₀) :: ((List.range (j₀ - i₀ - 1)).map fun k => M'.src (seq (i₀ + k + 1))) := by
        have hr : j₀ - i₀ = (j₀ - i₀ - 1) + 1 := by omega
        simp only [eList, idxList, List.map_map, Function.comp_def]
        rw [hr, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc]
      have h2 : eList.map M'.tgt = ((List.range (j₀ - i₀ - 1)).map fun k => M'.src (seq (i₀ + k + 1))) ++ [M'.src (seq i₀)] := by
        have hr : j₀ - i₀ = (j₀ - i₀ - 1) + 1 := by omega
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
    have hcnt_src : (eList.filter fun e => decide (M'.src e = v)).length = (eList.map M'.src).count v := by
      rw [← List.countP_eq_length_filter]
      conv_rhs => rw [List.count_eq_countP, List.countP_map]
      apply congrArg (fun p => List.countP p eList)
      ext e; exact Bool.eq_iff_iff.mpr (by simp)
    have hcnt_tgt : (eList.filter fun e => decide (M'.tgt e = v)).length = (eList.map M'.tgt).count v := by
      rw [← List.countP_eq_length_filter]
      conv_rhs => rw [List.count_eq_countP, List.countP_map]
      apply congrArg (fun p => List.countP p eList)
      ext e; exact Bool.eq_iff_iff.mpr (by simp)
    rw [hcnt_src, hcnt_tgt]
    exact hperm_tgt.symm.count_eq v
  have hCeq : eList.toFinset = C := hC.2.2 _ hCsub hCsub_dc
  -- Convert `eList` to signed walk `w` in `M`!
  let toStep : M'.FwdDarts → M.FwdDarts × Bool := fun e' => (inv e', flip (inv e'))
  let w : List (M.FwdDarts × Bool) := eList.map toStep
  have hstep_src : ∀ e' : M'.FwdDarts, stepSrc M.src M.tgt (toStep e') = M'.src e' := fun e' => by
    have h := reorientFwdEquiv_src M flip (inv e')
    have heq : reorientFwdEquiv M flip (inv e') = e' := (reorientFwdEquiv M flip).apply_symm_apply e'
    rw [heq] at h; exact h.symm
  have hstep_dst : ∀ e' : M'.FwdDarts, stepDst M.src M.tgt (toStep e') = M'.tgt e' := fun e' => by
    have h := reorientFwdEquiv_tgt M flip (inv e')
    have heq : reorientFwdEquiv M flip (inv e') = e' := (reorientFwdEquiv M flip).apply_symm_apply e'
    rw [heq] at h; exact h.symm
  have hw_ne : w ≠ [] := by
    simp only [w, eList, idxList, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have hw_walk : IsSignedWalk M.src M.tgt (M'.src (seq i₀)) (M'.src (seq i₀)) w := by
    have hbuild : ∀ (m : ℕ) (start : ℕ),
        IsSignedWalk M.src M.tgt (M'.src (seq start)) (M'.src (seq (start + m)))
          (((List.range m).map fun k => seq (start + k)).map toStep) := by
      intro m
      induction m with
      | zero => intro start; simp [IsSignedWalk]; rfl
      | succ m ih =>
        intro start
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
        refine ⟨by simp [hstep_src]; rfl, ?_⟩
        rw [hstep_dst]
        have hch : M'.tgt (seq (start + 0)) = M'.src (seq (start + 1)) := by
          simpa using (hseq_chain start).symm
        rw [hch]
        have h1 := ih (start + 1)
        have heq_list :
            List.map toStep (List.map (fun k => seq (start + 1 + k)) (List.range m)) =
            List.map (toStep ∘ fun k => seq (start + k)) (List.map Nat.succ (List.range m)) := by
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
      simp [w, List.map_map, Function.comp_def, hstep_src]; rfl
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

/-- **Master Shore Inequality (`shore_k_ge_three_mul_marked_half_cut`):**
If `S` is independent and every simple signed circuit `w` satisfies `3 * t(w) ≤ walkK w`, then
for EVERY face shore `X : Finset M.Face` (including empty, full, and disconnected shores!),
`3 * markedDualHalfCut M S X ≤ (M.dualOutDarts X).card + 2 * (M.dualInDarts X).card`. -/
theorem shore_k_ge_three_mul_marked_half_cut (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hK_ge : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w)
    (X : Finset M.Face) :
    3 * markedDualHalfCut M S X ≤
      (M.dualOutDarts X).card + 2 * (M.dualInDarts X).card := by
  by_cases hemp : X = ∅
  · subst hemp
    have h0 : markedDualHalfCut M S ∅ = 0 := by simp [markedDualHalfCut]
    omega
  · by_cases hfull : X = Finset.univ
    · subst hfull
      have h0 : markedDualHalfCut M S Finset.univ = 0 := by simp [markedDualHalfCut]
      omega
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let flipX : M.FwdDarts → Bool := fun e =>
        decide (M.faceOf e.1 ∉ X ∧ M.faceOf (M.α e.1) ∈ X)
      let MX := reorientMap M flipX
      let inv := (reorientFwdEquiv M flipX).symm
      have hMX_in : MX.dualInDarts X = ∅ := by
        ext e'
        simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have heq : e' = reorientFwdEquiv M flipX (inv e') := ((reorientFwdEquiv M flipX).apply_symm_apply e').symm
        rw [heq]
        change ¬ (M.faceOf (reorientFwdEquiv M flipX (inv e')).1 ∉ X ∧
          M.faceOf (M.α (reorientFwdEquiv M flipX (inv e')).1) ∈ X)
        rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
        by_cases h : M.faceOf (inv e').1 ∉ X ∧ M.faceOf (M.α (inv e').1) ∈ X
        · simp [flipX, h]
        · simp [flipX, h]
      have hCX_dc : MX.IsDicycle (MX.dualOutDarts X) :=
        MX.dual_dicut_is_dicycle hconn ⟨hXne, hfull, hMX_in⟩
      let wK : MX.FwdDarts → ℕ := fun e' => if flipX (inv e') then 2 else 1
      let isM : MX.FwdDarts → ℕ := fun e' => if M.src (inv e') ∈ S ∨ M.tgt (inv e') ∈ S then 1 else 0
      -- Prove `3 * ∑_{e' ∈ C} isM e' ≤ 2 * ∑_{e' ∈ C} wK e'` for every circulation `C` of `MX`!
      have hcirc_bound : ∀ (n : ℕ) (C : Finset MX.FwdDarts),
          C.card = n → (C = ∅ ∨ MX.IsDicycle C) →
          3 * ∑ e' ∈ C, isM e' ≤ 2 * ∑ e' ∈ C, wK e' := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro C hcard hC
          rcases hC with rfl | hCdc
          · simp
          · obtain ⟨C₀, hC₀_sub, hC₀_simp⟩ := MX.exists_simple_dicycle_subset hCdc
            have hC₀_bound : 3 * ∑ e' ∈ C₀, isM e' ≤ 2 * ∑ e' ∈ C₀, wK e' := by
              obtain ⟨u, w, hsc, hw_fin, hw_flip⟩ := simpleDicycle_to_simpleCircuit M flipX hC₀_simp
              have hw_nd' : (w.map fun s => reorientFwdEquiv M flipX s.1).Nodup := by
                have : (w.map fun s => reorientFwdEquiv M flipX s.1) =
                    (w.map Prod.fst).map (reorientFwdEquiv M flipX) := by
                  simp [List.map_map, Function.comp_def]
                rw [this]; exact hsc.2.2.2.map (reorientFwdEquiv M flipX).injective
              have hsum_wK : ((∑ e' ∈ C₀, wK e' : ℕ) : ℤ) = walkK w := by
                rw [← hw_fin]
                have haux : ∀ (l : List (M.FwdDarts × Bool)),
                    (l.map fun s => reorientFwdEquiv M flipX s.1).Nodup →
                    (∀ s ∈ l, s.2 = flipX s.1) →
                    ((∑ e' ∈ (l.map fun s => reorientFwdEquiv M flipX s.1).toFinset, wK e' : ℕ) : ℤ) =
                      walkK l := by
                  intro l
                  induction l with
                  | nil => intro _ _; simp
                  | cons s ws ihl =>
                    intro hnd hfl
                    rw [List.map_cons, List.nodup_cons] at hnd
                    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1),
                      Nat.cast_add, walkK_cons, ihl hnd.2 (fun x hx => hfl x (List.mem_cons_of_mem _ hx))]
                    congr 1
                    have hs2 := hfl s (List.mem_cons_self ..)
                    dsimp only [wK, inv]
                    rw [(reorientFwdEquiv M flipX).symm_apply_apply, ← hs2]
                    cases hs : s.2 <;> simp [stepK, hs]
                exact haux w hw_nd' hw_flip
              have hsum_isM : ∑ e' ∈ C₀, isM e' =
                  2 * ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
                rw [← hw_fin]
                have haux : ∀ (l : List (M.FwdDarts × Bool)),
                    (l.map fun s => reorientFwdEquiv M flipX s.1).Nodup →
                    ∑ e' ∈ (l.map fun s => reorientFwdEquiv M flipX s.1).toFinset, isM e' =
                      ((l.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length +
                      ((l.map (stepDst M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
                  intro l
                  induction l with
                  | nil => intro _; simp
                  | cons s ws ihl =>
                    intro hnd
                    rw [List.map_cons, List.nodup_cons] at hnd
                    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ihl hnd.2]
                    simp only [List.map_cons, List.filter_cons]
                    dsimp only [isM, inv]
                    rw [(reorientFwdEquiv M flipX).symm_apply_apply]
                    have hind_s := hind s.1
                    cases hb : s.2
                    · by_cases h1 : M.src s.1 ∈ S <;> by_cases h2 : M.tgt s.1 ∈ S
                      · exact (hind_s ⟨h1, h2⟩).elim
                      · simp [stepSrc, stepDst, hb, h1, h2]; omega
                      · simp [stepSrc, stepDst, hb, h1, h2]; omega
                      · simp [stepSrc, stepDst, hb, h1, h2]
                    · by_cases h1 : M.src s.1 ∈ S <;> by_cases h2 : M.tgt s.1 ∈ S
                      · exact (hind_s ⟨h1, h2⟩).elim
                      · simp [stepSrc, stepDst, hb, h1, h2]; omega
                      · simp [stepSrc, stepDst, hb, h1, h2]; omega
                      · simp [stepSrc, stepDst, hb, h1, h2]
                rw [haux w hw_nd', ((map_stepDst_perm_map_stepSrc hsc.2.1).filter _).length_eq]
                omega
              have hK := hK_ge u w hsc
              rw [← hsum_wK] at hK
              omega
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
            have hC₁_bound := ih C₁.card hC₁_lt C₁ rfl hC₁_or
            have hsum_isM : ∑ e' ∈ C, isM e' = ∑ e' ∈ C₁, isM e' + ∑ e' ∈ C₀, isM e' := by
              rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC₀_sub]
            have hsum_wK : ∑ e' ∈ C, wK e' = ∑ e' ∈ C₁, wK e' + ∑ e' ∈ C₀, wK e' := by
              rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC₀_sub]
            omega
      have hbound := hcirc_bound (MX.dualOutDarts X).card (MX.dualOutDarts X) rfl (Or.inr hCX_dc)
      have hCX_iff : ∀ e : M.FwdDarts,
          reorientFwdEquiv M flipX e ∈ MX.dualOutDarts X ↔
            (M.faceOf e.1 ∈ X ∧ M.faceOf (M.α e.1) ∉ X) ∨
            (M.faceOf e.1 ∉ X ∧ M.faceOf (M.α e.1) ∈ X) := by
        intro e
        simp only [OrientedCombMap.dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
        change (M.faceOf (reorientFwdEquiv M flipX e).1 ∈ X ∧
          M.faceOf (M.α (reorientFwdEquiv M flipX e).1) ∉ X) ↔ _
        rw [reorientFwdEquiv_faceOf, reorientFwdEquiv_faceOf_α]
        by_cases h1 : M.faceOf e.1 ∈ X <;> by_cases h2 : M.faceOf (M.α e.1) ∈ X <;>
          simp [flipX, h1, h2]
      have hsum_wK_eq : ∑ e' ∈ MX.dualOutDarts X, wK e' =
          (M.dualOutDarts X).card + 2 * (M.dualInDarts X).card := by
        have hdisj : Disjoint (M.dualOutDarts X) (M.dualInDarts X) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
        have hbij : ∑ e' ∈ MX.dualOutDarts X, wK e' =
            ∑ e ∈ M.dualOutDarts X ∪ M.dualInDarts X, (if flipX e then 2 else 1) := by
          refine Finset.sum_bij (fun e' _ => inv e') (fun e' he' => ?_)
            (fun _ _ _ _ h => inv.injective h) (fun e he => ?_) (fun _ _ => rfl)
          · have h1 := (hCX_iff (inv e')).mp (by simpa [inv] using he')
            simp only [Finset.mem_union, OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
              Finset.mem_filter, Finset.mem_univ, true_and]
            exact h1
          · refine ⟨reorientFwdEquiv M flipX e, (hCX_iff e).mpr ?_,
              (reorientFwdEquiv M flipX).symm_apply_apply e⟩
            simp only [Finset.mem_union, OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
              Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact he
        rw [hbij, Finset.sum_union hdisj]
        have h1 : ∑ e ∈ M.dualOutDarts X, (if flipX e then 2 else 1) = (M.dualOutDarts X).card := by
          have : ∀ e ∈ M.dualOutDarts X, (if flipX e then 2 else 1) = 1 := fun e he => by
            have h := (Finset.mem_filter.mp he).2
            simp [flipX, h.1]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have h2 : ∑ e ∈ M.dualInDarts X, (if flipX e then 2 else 1) = 2 * (M.dualInDarts X).card := by
          have : ∀ e ∈ M.dualInDarts X, (if flipX e then 2 else 1) = 2 := fun e he => by
            have h := (Finset.mem_filter.mp he).2
            simp [flipX, h.1, h.2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h1, h2]
      have hsum_isM_eq : ∑ e' ∈ MX.dualOutDarts X, isM e' = 2 * markedDualHalfCut M S X := by
        rw [(marked_dual_shore_identities M S hind X).2]
        rw [show (∑ e' ∈ MX.dualOutDarts X, isM e') =
            ((MX.dualOutDarts X).filter fun e' => M.src (inv e') ∈ S ∨ M.tgt (inv e') ∈ S).card by
          simp only [isM, Finset.sum_boole, Nat.cast_id]
          apply congrArg Finset.card; ext e'; simp]
        refine Finset.card_bij
          (fun e' he' => (⟨inv e', (Finset.mem_filter.mp he').2⟩ : MarkedDarts M S))
          (fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hCX_iff (inv e')).mp (by simpa [inv] using (Finset.mem_filter.mp he').1)⟩)
          (fun _ _ _ _ h => inv.injective (congrArg Subtype.val h))
          (fun e he => ⟨reorientFwdEquiv M flipX e.1, Finset.mem_filter.mpr
            ⟨(hCX_iff e.1).mpr (Finset.mem_filter.mp he).2, by
              simpa [inv] using e.2⟩, Subtype.ext ((reorientFwdEquiv M flipX).symm_apply_apply e.1)⟩)
      rw [hsum_isM_eq, hsum_wK_eq] at hbound
      omega

/-- **Master Core Theorem II (`planar_separated_marks_exact_orders_and_simultaneous_dicoloring`):**
On any connected planar loopless digon-free `OrientedCombMap` with:
- an independent mark set `S : Finset M.Vertex`,
- a face-to-mark assignment `assign : M.Face → Option M.Vertex` sending every assigned face to an
  incident mark in `S`, covering every defective face (`¬ (3 ∣ faceLoad M f)`), with at most two
  marks `m₁, m₂` having total assigned face load not divisible by `3`, and
- `3 * t(w) ≤ walkK w` for every simple signed circuit `w` (covering both cycle orientations),

simultaneously produces:
1. a 3-way arc partition `col : M.FwdDarts → Fin 3` whose three single-class reversals are all
   acyclic AND three linear orders `ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)` giving
   every arc **exactly 2** forward votes, AND
2. ONE fixed ordinary coloring `p : M.Vertex → Bool` partitioning `V \ S` into disjoint sets
   `U₀, U₁` such that `U₀ ∪ S` and `U₁ ∪ S` are **BOTH** induced DAGs — hence **EVERY**
   simultaneous precoloring `q : M.Vertex → Bool` agreeing with `p` off `S` is a valid 2-dicoloring! -/
theorem planar_separated_marks_exact_orders_and_simultaneous_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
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
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b))) := by
  let uM : MarkedDarts M S → M.Face := fun e => dSrc M e.1
  let vM : MarkedDarts M S → M.Face := fun e => dDst M e.1
  let uL : UnmarkedDarts M S → M.Face := fun e => dSrc M e.1
  let vL : UnmarkedDarts M S → M.Face := fun e => dDst M e.1
  -- Split `internalCount` into marked + unmarked parts.
  have hint_split : ∀ X : Finset M.Face,
      internalCount (dSrc M) (dDst M) X = internalCount uM vM X + internalCount uL vL X := by
    intro X
    unfold internalCount internalEdges
    have hdisj : Disjoint
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S)
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.elim h2.1 h2.2
    have hunion :
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S) ∪
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S) =
        (Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hM : (Finset.univ.filter fun e : MarkedDarts M S => uM e ∈ X ∧ vM e ∈ X).card =
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S).card :=
      Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he).2⟩, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩, rfl⟩)
    have hL : (Finset.univ.filter fun e : UnmarkedDarts M S => uL e ∈ X ∧ vL e ∈ X).card =
        ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ X ∧ dDst M e ∈ X).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S).card :=
      Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he).2⟩, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩, rfl⟩)
    rw [hM, hL, ← Finset.card_union_of_disjoint hdisj, hunion]
  -- Exact shore subtraction inequality: `3 * u_M(X) + 3 * i_L(X) ≤ d(X)` for ALL `X`!
  have hshore_sub : ∀ X : Finset M.Face,
      3 * (∑ f ∈ X, markedDualOutDeg M S f) + 3 * internalCount uL vL X ≤ ∑ f ∈ X, faceLoad M f := by
    intro X
    have h1 := sum_faceLoad_eq_three_internal_add_cut M X
    have h2 := (marked_dual_shore_identities M S hind X).1
    have h3 := shore_k_ge_three_mul_marked_half_cut M hconn S hind hK_ge X
    have h4 := hint_split X
    dsimp only [uM, vM] at h4
    omega
  -- In particular, `3 * markedDualOutDeg M S f ≤ faceLoad M f` at EVERY face `f` (singleton `X = {f}`)!
  have hle_face : ∀ f : M.Face, 3 * markedDualOutDeg M S f ≤ faceLoad M f := fun f => by
    have h := hshore_sub {f}
    simp only [Finset.sum_singleton] at h
    omega
  -- Define residual demand `b f := faceLoad M f - 3 * markedDualOutDeg M S f` on `UnmarkedDarts M S`.
  let b : M.Face → ℕ := fun f => faceLoad M f - 3 * markedDualOutDeg M S f
  have hcard_split : Fintype.card (MarkedDarts M S) + Fintype.card (UnmarkedDarts M S) =
      Fintype.card M.FwdDarts := by
    have h1 := Fintype.card_subtype_compl (p := fun e : M.FwdDarts => M.src e ∈ S ∨ M.tgt e ∈ S)
    have h2 : Fintype.card (MarkedDarts M S) ≤ Fintype.card M.FwdDarts := Fintype.card_subtype_le _
    have heq : Fintype.card (UnmarkedDarts M S) =
        Fintype.card {e : M.FwdDarts // ¬ (M.src e ∈ S ∨ M.tgt e ∈ S)} :=
      Fintype.card_congr
        { toFun := fun e => ⟨e.1, fun h => h.elim e.2.1 e.2.2⟩
          invFun := fun e => ⟨e.1, fun h => e.2 (Or.inl h), fun h => e.2 (Or.inr h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    change Fintype.card {e : M.FwdDarts // ¬ (M.src e ∈ S ∨ M.tgt e ∈ S)} =
        Fintype.card M.FwdDarts - Fintype.card (MarkedDarts M S) at h1
    omega
  have hb_sum : ∑ f : M.Face, b f = 3 * Fintype.card (UnmarkedDarts M S) := by
    have h1 : ∑ f : M.Face, b f + 3 * ∑ f : M.Face, markedDualOutDeg M S f =
        ∑ f : M.Face, faceLoad M f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => Nat.sub_add_cancel (hle_face f)
    have h2 : ∑ f : M.Face, markedDualOutDeg M S f = Fintype.card (MarkedDarts M S) :=
      sum_oriOutDeg uM vM (markedSourceBit M S)
    have h3 := sum_faceLoad M
    omega
  have hb_cut : ∀ X : Finset M.Face, 3 * internalCount uL vL X ≤ ∑ f ∈ X, b f := by
    intro X
    have h1 : ∑ f ∈ X, b f + 3 * ∑ f ∈ X, markedDualOutDeg M S f = ∑ f ∈ X, faceLoad M f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => Nat.sub_add_cancel (hle_face f)
    have h2 := hshore_sub X
    omega
  -- Define grouping `grp : M.Face → M.Vertex ⊕ M.Face`.
  let grp : M.Face → M.Vertex ⊕ M.Face := fun f =>
    match assign f with
    | some m => Sum.inl m
    | none => Sum.inr f
  have hgrp_div : ∀ g : M.Vertex ⊕ M.Face, g ≠ Sum.inl m₁ → g ≠ Sum.inl m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f : M.Face => grp f = g), b f := by
    intro g hg1 hg2
    let Ug := Finset.univ.filter fun f : M.Face => grp f = g
    have hmod_eq : 3 ∣ ∑ f ∈ Ug, b f ↔ 3 ∣ ∑ f ∈ Ug, faceLoad M f := by
      have h1 : ∑ f ∈ Ug, b f + 3 * ∑ f ∈ Ug, markedDualOutDeg M S f = ∑ f ∈ Ug, faceLoad M f := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => Nat.sub_add_cancel (hle_face f)
      rw [← h1]
      exact ⟨fun ⟨k, hk⟩ => ⟨k + ∑ f ∈ Ug, markedDualOutDeg M S f, by omega⟩,
        fun ⟨k, hk⟩ => ⟨k - ∑ f ∈ Ug, markedDualOutDeg M S f, by omega⟩⟩
    rw [hmod_eq]
    cases g with
    | inl m =>
      have hm1 : m ≠ m₁ := fun h => hg1 (congrArg Sum.inl h)
      have hm2 : m ≠ m₂ := fun h => hg2 (congrArg Sum.inl h)
      have hset : Ug = Finset.univ.filter fun f : M.Face => assign f = some m := by
        ext f; simp only [Ug, grp, Finset.mem_filter, Finset.mem_univ, true_and]
        cases assign f <;> simp
      rw [hset]; exact hmod3 m hm1 hm2
    | inr f₀ =>
      by_cases hnone : assign f₀ = none
      · have hset : Ug = {f₀} := by
          ext f; simp only [Ug, grp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases ha : assign f with
          | some m => simp [show f ≠ f₀ from fun heq => by rw [heq, hnone] at ha; cases ha]
          | none => simp
        rw [hset, Finset.sum_singleton]
        by_contra hndvd
        have hsome := hdef f₀ hndvd
        rw [hnone] at hsome; simp at hsome
      · have hset : Ug = ∅ := by
          ext f; simp only [Ug, grp, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          cases ha : assign f with
          | some m => simp
          | none => simp; rintro rfl; exact hnone ha
        rw [hset]; simp
  -- Invoke `exists_three_grouped_even_residual` on `UnmarkedDarts M S`!
  obtain ⟨dirL, i₀, hdirL_sum, hdirL_even, hdirL_bal⟩ :=
    exists_three_grouped_even_residual uL vL b hb_sum hb_cut grp (Sum.inl m₁) (Sum.inl m₂) hgrp_div
  -- Combine `markedSourceBit M S` and `dirL i` into 3 full dual orientations `cAll : Fin 3 → M.FwdDarts → Bool`.
  let cAll : Fin 3 → M.FwdDarts → Bool := fun i e =>
    if h : M.src e ∈ S ∨ M.tgt e ∈ S then markedSourceBit M S ⟨e, h⟩
    else dirL i ⟨e, fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩
  let c := cAll i₀
  -- Exact outdegree decomposition for each `cAll i`: `a_i f = u_M f + a_{L,i} f`.
  have ha_decomp : ∀ (i : Fin 3) (f : M.Face),
      oriOutDeg (dSrc M) (dDst M) (cAll i) f =
        markedDualOutDeg M S f + oriOutDeg uL vL (dirL i) f := by
    intro i f
    unfold markedDualOutDeg oriOutDeg
    have hdisj : Disjoint
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S)
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.elim h2.1 h2.2
    have hunion :
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S) ∪
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S) =
        (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hM :
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∈ S ∨ M.tgt e ∈ S).card =
        (Finset.univ.filter fun e : MarkedDarts M S =>
          oriSrc uM vM (markedSourceBit M S) e = f).card :=
      Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
          have hs := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa only [oriSrc, cAll, h2, ↓reduceDIte, uM, vM] using hs)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hs := (Finset.mem_filter.mp he).2
            simpa only [oriSrc, cAll, e.2, ↓reduceDIte, uM, vM] using hs⟩, e.2⟩, rfl⟩)
    have hL :
        ((Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) (cAll i) e = f).filter
          fun e => M.src e ∉ S ∧ M.tgt e ∉ S).card =
        (Finset.univ.filter fun e : UnmarkedDarts M S => oriSrc uL vL (dirL i) e = f).card :=
      Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
          have hnot : ¬ (M.src e ∈ S ∨ M.tgt e ∈ S) := fun hor => hor.elim h2.1 h2.2
          have hs := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa only [oriSrc, cAll, hnot, ↓reduceDIte, uL, vL] using hs)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          have hnot : ¬ (M.src e.1 ∈ S ∨ M.tgt e.1 ∈ S) := fun hor => hor.elim e.2.1 e.2.2
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hs := (Finset.mem_filter.mp he).2
            simpa only [oriSrc, cAll, hnot, ↓reduceDIte, uL, vL] using hs⟩, e.2⟩, rfl⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hM, hL]
  -- All 3 orientations sum to `faceLoad M f`!
  have ha_sum3 : ∀ f : M.Face,
      oriOutDeg (dSrc M) (dDst M) (cAll 0) f +
      oriOutDeg (dSrc M) (dDst M) (cAll 1) f +
      oriOutDeg (dSrc M) (dDst M) (cAll 2) f = faceLoad M f := fun f => by
    have hL := hdirL_sum f
    rw [Fin.sum_univ_three] at hL
    have h0 := ha_decomp 0 f; have h1 := ha_decomp 1 f; have h2 := ha_decomp 2 f
    have hle := hle_face f
    dsimp only [b] at hL
    omega
  -- On every simple circuit `w`, `s_M(U) = t(w)`, `walkA (cAll i) w ≥ t(w)`, and `walkR c w ≥ 2 * t(w)`!
  have hwalk_bounds : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      let t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
      (∀ i : Fin 3, (t : ℤ) ≤ walkA (cAll i) w) ∧
      (2 * (t : ℤ) ≤ walkR c w) ∧
      (1 ≤ walkA c w) ∧
      (2 ≤ walkR c w) ∧
      ((∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → Even (walkR c w)) := by
    intro u w hsc
    dsimp only
    set t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
    obtain ⟨U, hUne, hUnu, hmf, hmt, hK_eq, _, hAR, hfib⟩ :=
      exists_shore_of_simple_circuit M hconn hP hsc
    -- Prove `markedDualHalfCut M S U = t`!
    have hsM_eq_t : markedDualHalfCut M S U = t := by
      have h2s := (marked_dual_shore_identities M S hind U).2
      have hcard_eq :
          (Finset.univ.filter fun e : MarkedDarts M S =>
            (M.faceOf e.1.1 ∈ U ∧ M.faceOf (M.α e.1.1) ∉ U) ∨
            (M.faceOf e.1.1 ∉ U ∧ M.faceOf (M.α e.1.1) ∈ U)).card =
          (w.filter fun s => decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S)).length := by
        have hnd_sub : ((w.filter fun s => decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S)).map Prod.fst).Nodup :=
          List.Nodup.sublist (List.filter_sublist.map Prod.fst) hsc.2.2.2
        rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd_sub]
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => by
            rcases (Finset.mem_filter.mp he).2 with h1 | h2
            · exact List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨(e.1, false), List.mem_filter.mpr ⟨(hmf e.1).mpr h1, decide_eq_true e.2⟩, rfl⟩)
            · exact List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨(e.1, true), List.mem_filter.mpr ⟨(hmt e.1).mpr h2, decide_eq_true e.2⟩, rfl⟩))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => by
            obtain ⟨⟨e', b'⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            rcases List.mem_filter.mp hm with ⟨hwm, hdec⟩
            have hS_e : M.src e' ∈ S ∨ M.tgt e' ∈ S := of_decide_eq_true hdec
            refine ⟨⟨e', hS_e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            cases b'
            · exact Or.inl ((hmf e').mp hwm)
            · exact Or.inr ((hmt e').mp hwm))
      have hlen_2t : (w.filter fun s => decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S)).length = 2 * t := by
        have haux : ∀ l : List (M.FwdDarts × Bool),
            (l.filter fun s => decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S)).length =
              ((l.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length +
              ((l.map (stepDst M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
          intro l
          induction l with
          | nil => simp
          | cons s ws ih =>
            rw [List.filter_cons, List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
            have hind_s := hind s.1
            cases hb : s.2
            · by_cases h1 : M.src s.1 ∈ S <;> by_cases h2 : M.tgt s.1 ∈ S
              · exact (hind_s ⟨h1, h2⟩).elim
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = true := decide_eq_true (Or.inl h1)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = true := by simp [stepSrc, hb, h1]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = false := by simp [stepDst, hb, h2]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = true := decide_eq_true (Or.inr h2)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = false := by simp [stepSrc, hb, h1]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = true := by simp [stepDst, hb, h2]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = false :=
                  decide_eq_false (by tauto)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = false := by simp [stepSrc, hb, h1]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = false := by simp [stepDst, hb, h2]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true]; exact ih
            · by_cases h1 : M.src s.1 ∈ S <;> by_cases h2 : M.tgt s.1 ∈ S
              · exact (hind_s ⟨h1, h2⟩).elim
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = true := decide_eq_true (Or.inl h1)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = false := by simp [stepSrc, hb, h2]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = true := by simp [stepDst, hb, h1]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = true := decide_eq_true (Or.inr h2)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = true := by simp [stepSrc, hb, h2]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = false := by simp [stepDst, hb, h1]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · have hc0 : decide (M.src s.1 ∈ S ∨ M.tgt s.1 ∈ S) = false :=
                  decide_eq_false (by tauto)
                have hc1 : decide (stepSrc M.src M.tgt s ∈ S) = false := by simp [stepSrc, hb, h2]
                have hc2 : decide (stepDst M.src M.tgt s ∈ S) = false := by simp [stepDst, hb, h1]
                simp only [hc0, hc1, hc2, ↓reduceIte, Bool.false_eq_true]; exact ih
        rw [haux w, ((map_stepDst_perm_map_stepSrc hsc.2.1).filter _).length_eq]
        omega
      omega
    have hA_ge_t : ∀ i : Fin 3, (t : ℤ) ≤ walkA (cAll i) w := fun i => by
      rw [(hAR (cAll i)).1]
      have hsum_i : ∑ f ∈ U, oriOutDeg (dSrc M) (dDst M) (cAll i) f =
          (∑ f ∈ U, markedDualOutDeg M S f) + (∑ f ∈ U, oriOutDeg uL vL (dirL i) f) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => ha_decomp i f
      have hsum_iZ : ∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) (cAll i) f : ℤ) =
          ((∑ f ∈ U, markedDualOutDeg M S f : ℕ) : ℤ) +
          ((∑ f ∈ U, oriOutDeg uL vL (dirL i) f : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_i
      have hM_id := (marked_dual_shore_identities M S hind U).1
      have hL_le := internalCount_le_sum_oriOutDeg uL vL (dirL i) U
      have hL_leZ : (internalCount uL vL U : ℤ) ≤ ∑ f ∈ U, (oriOutDeg uL vL (dirL i) f : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hL_le
      have hsp := hint_split U
      dsimp only [uM, vM] at hsp
      rw [hsum_iZ, hM_id, hsM_eq_t, hsp]
      push_cast; omega
    have hwalkK_sum3 : walkK w = walkA (cAll 0) w + walkA (cAll 1) w + walkA (cAll 2) w := by
      rw [hK_eq, (hAR (cAll 0)).1, (hAR (cAll 1)).1, (hAR (cAll 2)).1]
      have hsum : ∑ f ∈ U, (faceLoad M f : ℤ) =
          (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) (cAll 0) f : ℤ)) +
          (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) (cAll 1) f : ℤ)) +
          (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) (cAll 2) f : ℤ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by exact_mod_cast (ha_sum3 f).symm
      omega
    have hR_ge_2t : 2 * (t : ℤ) ≤ walkR c w := by
      have hKR := walkK_eq_add c w
      have h0 := hA_ge_t 0; have h1 := hA_ge_t 1; have h2 := hA_ge_t 2
      have hcases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
      rcases hcases with hi | hi | hi <;> (dsimp only [c] at hKR ⊢; rw [hi] at hKR ⊢; omega)
    have hU_sat_of_t0 : (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
        ∀ f₁ f₂ : M.Face, grp f₁ = grp f₂ → (f₁ ∈ U ↔ f₂ ∈ U) := by
      intro hav f₁ f₂ hgeq
      dsimp only [grp] at hgeq
      cases ha1 : assign f₁ with
      | none =>
        cases ha2 : assign f₂ with
        | none =>
          rw [ha1, ha2] at hgeq
          have hf12 : f₁ = f₂ := Sum.inr.inj hgeq
          rw [hf12]
        | some m₂ => rw [ha1, ha2] at hgeq; exact nomatch hgeq
      | some m₁ =>
        cases ha2 : assign f₂ with
        | none => rw [ha1, ha2] at hgeq; exact nomatch hgeq
        | some m₂ =>
          rw [ha1, ha2] at hgeq
          have hm12 : m₁ = m₂ := Sum.inl.inj hgeq
          subst hm12
          obtain ⟨hmS, hinc1⟩ := hassign_inc f₁ m₁ ha1
          obtain ⟨_, hinc2⟩ := hassign_inc f₂ m₁ ha2
          exact hfib m₁ (fun hm => hav m₁ hm hmS) f₁ f₂ hinc1 hinc2
    have hAR_pos : 1 ≤ walkA c w ∧ 2 ≤ walkR c w := by
      by_cases ht0 : t = 0
      · have hav : ∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S := fun x hx hxS => by
          have hmem : x ∈ (w.map (stepSrc M.src M.tgt)).filter fun y => decide (y ∈ S) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true hxS⟩
          rw [List.eq_nil_of_length_eq_zero ht0] at hmem
          exact List.not_mem_nil hmem
        have hbal := hdirL_bal U (hU_sat_of_t0 hav)
        have h3a_sub_K : 3 * walkA c w - walkK w =
            3 * (∑ f ∈ U, (oriOutDeg uL vL (dirL i₀) f : ℤ)) - (∑ f ∈ U, (b f : ℤ)) := by
          rw [(hAR c).1, hK_eq]
          have h1 : ∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ) =
              (∑ f ∈ U, (markedDualOutDeg M S f : ℤ)) +
              (∑ f ∈ U, (oriOutDeg uL vL (dirL i₀) f : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun f _ => by exact_mod_cast ha_decomp i₀ f
          have h2 : ∑ f ∈ U, (faceLoad M f : ℤ) =
              3 * (∑ f ∈ U, (markedDualOutDeg M S f : ℤ)) + (∑ f ∈ U, (b f : ℤ)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => by
              have := Nat.sub_add_cancel (hle_face f)
              dsimp only [b]; omega
          rw [h1, h2]; ring
        have hK3 : 3 ≤ walkK w := by
          rw [hK_eq]
          have h := shore_k_ge_three M hconn hloop hnd U hUne hUnu
          have hZ : 3 + 3 * (internalCount (dSrc M) (dDst M) U : ℤ) ≤ ∑ f ∈ U, (faceLoad M f : ℤ) := by
            rw [← Nat.cast_sum]; exact_mod_cast h
          omega
        rw [← h3a_sub_K, abs_le] at hbal
        have hKR := walkK_eq_add c w
        omega
      · have hA1 : (t : ℤ) ≤ walkA c w := hA_ge_t i₀
        omega
    refine ⟨hA_ge_t, hR_ge_2t, hAR_pos.1, hAR_pos.2, fun hav => ?_⟩
    rw [(hAR c).2]
    have hsatU := hU_sat_of_t0 hav
    let GU : Finset (M.Vertex ⊕ M.Face) := U.image grp
    let Ug : M.Vertex ⊕ M.Face → Finset M.Face := fun g => Finset.univ.filter fun f => grp f = g
    have hU_eq : U = GU.biUnion Ug := by
      ext f; simp only [GU, Ug, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hf => ⟨grp f, ⟨f, hf, rfl⟩, rfl⟩,
        fun ⟨_, ⟨f', hf', rfl⟩, heq⟩ => (hsatU f f' heq).mpr hf'⟩
    have hdisj_g : Set.PairwiseDisjoint (GU : Set (M.Vertex ⊕ M.Face)) Ug :=
      fun g₁ _ g₂ _ hne => Finset.disjoint_filter.mpr fun f _ h1 h2 => hne (h1.symm.trans h2)
    have hsum_ev : Even (∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f)) := by
      rw [hU_eq, Finset.sum_biUnion hdisj_g]
      have hfin_ev : ∀ s : Finset (M.Vertex ⊕ M.Face),
          (∀ g ∈ s, Even (∑ f ∈ Ug g, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f))) →
          Even (∑ g ∈ s, ∑ f ∈ Ug g, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨0, by simp⟩
        | @insert a s ha ih =>
          intro h; rw [Finset.sum_insert ha]
          exact (h a (Finset.mem_insert_self ..)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
      refine hfin_ev GU fun g _ => ?_
      have hev_b := hdirL_even g
      have hsplit_g :
          ∑ f ∈ Ug g, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) =
          2 * (∑ f ∈ Ug g, markedDualOutDeg M S f) +
          (∑ f ∈ Ug g, b f - ∑ f ∈ Ug g, oriOutDeg uL vL (dirL i₀) f) := by
        have hle_b : ∑ f ∈ Ug g, oriOutDeg uL vL (dirL i₀) f ≤ ∑ f ∈ Ug g, b f :=
          Finset.sum_le_sum fun f _ => by
            have h1 := Finset.single_le_sum (f := fun j : Fin 3 => oriOutDeg uL vL (dirL j) f)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
            exact h1.trans (le_of_eq (hdirL_sum f))
        have hadd :
            ∑ f ∈ Ug g, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) +
            ∑ f ∈ Ug g, oriOutDeg (dSrc M) (dDst M) c f = ∑ f ∈ Ug g, faceLoad M f := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun f _ => Nat.sub_add_cancel (oriOutDeg_le_faceLoad M c f)
        have hadd_b : ∑ f ∈ Ug g, b f + 3 * ∑ f ∈ Ug g, markedDualOutDeg M S f =
            ∑ f ∈ Ug g, faceLoad M f := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun f _ => Nat.sub_add_cancel (hle_face f)
        have hadd_a : ∑ f ∈ Ug g, oriOutDeg (dSrc M) (dDst M) c f =
            ∑ f ∈ Ug g, markedDualOutDeg M S f + ∑ f ∈ Ug g, oriOutDeg uL vL (dirL i₀) f := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun f _ => ha_decomp i₀ f
        omega
      rw [hsplit_g]
      have hev_m : Even (2 * ∑ f ∈ Ug g, markedDualOutDeg M S f) :=
        ⟨∑ f ∈ Ug g, markedDualOutDeg M S f, by omega⟩
      exact hev_m.add hev_b
    obtain ⟨k, hk⟩ := hsum_ev
    have hcast :
        (∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ)) =
        ((∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, hk]; push_cast
    exact ⟨(k : ℤ) - (internalCount (dSrc M) (dDst M) U : ℤ), by omega⟩
  have hA : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 1 ≤ walkA c w :=
    fun u w hsc => (hwalk_bounds u w hsc).2.2.1
  have hR : ∀ u w, IsSimpleCircuit M.src M.tgt u w → 2 ≤ walkR c w :=
    fun u w hsc => (hwalk_bounds u w hsc).2.2.2.1
  have heven : ∀ u w, IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) → Even (walkR c w) :=
    fun u w hsc hav => (hwalk_bounds u w hsc).2.2.2.2 hav
  obtain ⟨p, hp⟩ := exists_ordinary_bit_of_even_R S heven
  have hsrc_mark : ∀ e : M.FwdDarts, (M.src e ∈ S → c e = false) ∧ (M.tgt e ∈ S → c e = true) := by
    intro e
    constructor
    · intro hs
      have hnt : M.tgt e ∉ S := fun ht => hind e ⟨hs, ht⟩
      dsimp only [c, cAll]
      split_ifs with h
      · simp [markedSourceBit, hnt]
      · exact (h (Or.inl hs)).elim
    · intro ht
      dsimp only [c, cAll]
      split_ifs with h
      · simp [markedSourceBit, ht]
      · exact (h (Or.inr ht)).elim
  refine ⟨split_of_marked_cost hA hR hp
    (fun u w hsc ht => by
      have h2t := (hwalk_bounds u w hsc).2.1
      have ht' : 2 ≤ ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
        convert ht
      have hlt : (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) < walkR c w := by
        omega
      convert hlt), p, ?_⟩
  exact simultaneous_dicoloring_of_marked_sources hloop hind hsrc_mark hp
    (fun u w hsc _ _ => by have := hR u w hsc; omega)
    (fun u w hsc _ ht => by have := (hwalk_bounds u w hsc).2.1; omega)

/-- **Graph-Distance `≥ 3` Corollary (`planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring`):**
If every pair of distinct marks in `S` is non-adjacent AND shares no common undirected neighbor
(pairwise undirected graph distance `≥ 3`), then `walkK w ≥ 3 * t(w)` holds automatically for every
simple signed circuit `w` — yielding BOTH exact 2-of-3 linear orders AND simultaneous 2-dicoloring! -/
theorem planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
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
    (∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2)) ∧
    (∃ (p : M.Vertex → Bool),
      let Dpr := flipDigraph M.src M.tgt (fun _ => false) hloop
      let U₀ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = false
      let U₁ : Finset M.Vertex := Finset.univ.filter fun v => v ∉ S ∧ p v = true
      Disjoint U₀ U₁ ∧ Disjoint U₀ S ∧ Disjoint U₁ S ∧
      U₀ ∪ U₁ ∪ S = Finset.univ ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₀ ∪ S)) ∧
      (∀ cyc : List M.Vertex, IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, v ∈ U₁ ∪ S)) ∧
      (∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex), IsDirCycle Dpr cyc → ¬ (∀ v ∈ cyc, q v = b))) := by
  refine planar_separated_marks_exact_orders_and_simultaneous_dicoloring
    M hconn hP hloop hnd S hno_adj assign hassign_inc hdef m₁ m₂ hmod3 ?_
  intro u w hsc
  set t := ((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length
  have hK_ge_len : (w.length : ℤ) ≤ walkK w := by
    have haux : ∀ l : List (M.FwdDarts × Bool), (l.length : ℤ) ≤ walkK l := by
      intro l; induction l with
      | nil => simp
      | cons s ws ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, walkK_cons]
        cases s.2 <;> simp [stepK] <;> omega
    exact haux w
  by_cases ht0 : t = 0
  · rw [ht0]; simp; omega
  · by_cases ht1 : t = 1
    · rw [ht1]
      obtain ⟨U, hUne, hUnu, _, _, hK_eq, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc
      rw [hK_eq]
      have h := shore_k_ge_three M hconn hloop hnd U hUne hUnu
      have hZ : 3 + 3 * (internalCount (dSrc M) (dDst M) U : ℤ) ≤ ∑ f ∈ U, (faceLoad M f : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h
      omega
    · -- `t ≥ 2`: every mark at index `k` is followed by 2 non-mark indices `(k+1)%n`, `(k+2)%n`,
      -- giving 3 disjoint indices per mark and hence `3 * t ≤ w.length ≤ walkK w`!
      have ht_ge2 : 2 ≤ t := by omega
      have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hsc.1
      let idxM : Finset (Fin w.length) :=
        Finset.univ.filter fun k => stepSrc M.src M.tgt (w.get k) ∈ S
      have hidxM_card : idxM.card = t := by
        have h1 : ∀ (l : List (M.FwdDarts × Bool)),
            (Finset.univ.filter fun k : Fin l.length => stepSrc M.src M.tgt (l.get k) ∈ S).card =
            ((l.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length := by
          intro l
          induction l with
          | nil => simp
          | cons s ws ih =>
            have hsplit :
                (Finset.univ.filter fun k : Fin (s :: ws).length =>
                  stepSrc M.src M.tgt ((s :: ws).get k) ∈ S).card =
                (if stepSrc M.src M.tgt s ∈ S then 1 else 0) +
                (Finset.univ.filter fun k : Fin ws.length =>
                  stepSrc M.src M.tgt (ws.get k) ∈ S).card := by
              rw [Finset.card_filter, Finset.card_filter]
              change (∑ k : Fin (ws.length + 1),
                if stepSrc M.src M.tgt ((s :: ws).get k) ∈ S then 1 else 0) = _
              rw [Fin.sum_univ_succ]; rfl
            rw [hsplit, ih, List.map_cons, List.filter_cons]
            by_cases hs : stepSrc M.src M.tgt s ∈ S
            · simp [hs]; omega
            · simp [hs]
        exact h1 w
      have hstep_adj : ∀ s : M.FwdDarts × Bool,
          (M.src s.1 = stepSrc M.src M.tgt s ∧ M.tgt s.1 = stepDst M.src M.tgt s) ∨
          (M.src s.1 = stepDst M.src M.tgt s ∧ M.tgt s.1 = stepSrc M.src M.tgt s) := fun s => by
        cases s with | mk e b => cases b <;> simp [stepSrc, stepDst]
      have hlen_ge3 : 3 ≤ w.length := by
        -- With `t ≥ 2`, there are 2 distinct marks on `w`, and no edge joins them, so `w.length ≥ 3`!
        by_contra hlt3
        obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < idxM.card)
        have hk12_val : k₁.1 ≠ k₂.1 := fun h => hk12 (Fin.ext h)
        have hk1_lt := k₁.2
        have hk2_lt := k₂.2
        have hlen2 : w.length = 2 := by omega
        have hm1 : stepSrc M.src M.tgt (w.get k₁) ∈ S := (Finset.mem_filter.mp hk₁).2
        have hm2 : stepSrc M.src M.tgt (w.get k₂) ∈ S := (Finset.mem_filter.mp hk₂).2
        have hsucc : (k₁.1 + 1) % w.length = k₂.1 := by
          have hmod : (k₁.1 + 1) % w.length = (k₁.1 + 1) % 2 := congrArg ((k₁.1 + 1) % ·) hlen2
          omega
        have hdst : stepDst M.src M.tgt (w.get k₁) = stepSrc M.src M.tgt (w.get k₂) := by
          rw [closed_walk_get_succ hsc.1 hsc.2.1 k₁.1 k₁.2]
          congr 2; exact Fin.ext hsucc
        have hadj := hstep_adj (w.get k₁)
        rw [hdst] at hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno_adj (w.get k₁).1 ⟨h1.symm ▸ hm1, h2.symm ▸ hm2⟩
        · exact hno_adj (w.get k₁).1 ⟨h1.symm ▸ hm2, h2.symm ▸ hm1⟩
      -- Shift maps `k ↦ (k + 1) % n` and `k ↦ (k + 2) % n` map `idxM` to two sets disjoint from `idxM`
      -- and disjoint from each other!
      let sh1 : Fin w.length → Fin w.length := fun k => ⟨(k.1 + 1) % w.length, Nat.mod_lt _ hlen_pos⟩
      let sh2 : Fin w.length → Fin w.length := fun k => ⟨(k.1 + 2) % w.length, Nat.mod_lt _ hlen_pos⟩
      have hsh1_inj : Function.Injective sh1 := by
        intro a b h
        have hv : (a.1 + 1) % w.length = (b.1 + 1) % w.length := congrArg Fin.val h
        apply Fin.ext
        by_cases ha : a.1 + 1 < w.length <;> by_cases hb : b.1 + 1 < w.length
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
        · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = w.length by omega, Nat.mod_self] at hv; omega
        · rw [show a.1 + 1 = w.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
        · omega
      have hsh2_inj : Function.Injective sh2 := by
        intro a b h
        have hv : (a.1 + 2) % w.length = (b.1 + 2) % w.length := congrArg Fin.val h
        have hsh2_eq : sh2 = sh1 ∘ sh1 := by
          ext k; simp only [Function.comp_def, sh2, sh1]
          symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hsh1_inj (hsh1_inj (by simpa [hsh2_eq] using h))
      have hno_dist1 : ∀ k ∈ idxM, sh1 k ∉ idxM := by
        intro k hk h1
        have hm1 : stepSrc M.src M.tgt (w.get k) ∈ S := (Finset.mem_filter.mp hk).2
        have hm2 : stepSrc M.src M.tgt (w.get (sh1 k)) ∈ S := (Finset.mem_filter.mp h1).2
        have hdst := closed_walk_get_succ hsc.1 hsc.2.1 k.1 k.2
        have hadj := hstep_adj (w.get k)
        rw [hdst] at hadj
        rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hno_adj (w.get k).1 ⟨ha.symm ▸ hm1, hb.symm ▸ hm2⟩
        · exact hno_adj (w.get k).1 ⟨ha.symm ▸ hm2, hb.symm ▸ hm1⟩
      have hno_dist2 : ∀ k ∈ idxM, sh2 k ∉ idxM := by
        intro k hk h2
        have hm1 : stepSrc M.src M.tgt (w.get k) ∈ S := (Finset.mem_filter.mp hk).2
        have hm2 : stepSrc M.src M.tgt (w.get (sh2 k)) ∈ S := (Finset.mem_filter.mp h2).2
        have hk_ne : k ≠ sh2 k := by
          intro heq
          have hv : k.1 = (k.1 + 2) % w.length := congrArg Fin.val heq
          by_cases hlt : k.1 + 2 < w.length
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have h1 : (k.1 + 2) % w.length = k.1 + 2 - w.length := by
              have hadd : k.1 + 2 = (k.1 + 2 - w.length) + w.length := by omega
              conv_lhs => rw [hadd, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1] at hv; omega
        have hm_ne : stepSrc M.src M.tgt (w.get k) ≠ stepSrc M.src M.tgt (w.get (sh2 k)) := by
          intro heq
          have hinj := List.nodup_iff_injective_get.mp hsc.2.2.1
          have h1 : (w.map (stepSrc M.src M.tgt)).get (k.cast (List.length_map _).symm) =
              (w.map (stepSrc M.src M.tgt)).get ((sh2 k).cast (List.length_map _).symm) := by
            simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
            simpa [List.get_eq_getElem] using heq
          exact hk_ne (Fin.ext (by simpa using congrArg Fin.val (hinj h1)))
        have hdst1 : stepDst M.src M.tgt (w.get k) = stepSrc M.src M.tgt (w.get (sh1 k)) :=
          closed_walk_get_succ hsc.1 hsc.2.1 k.1 k.2
        have hdst2 : stepDst M.src M.tgt (w.get (sh1 k)) = stepSrc M.src M.tgt (w.get (sh2 k)) := by
          have h := closed_walk_get_succ hsc.1 hsc.2.1 (sh1 k).1 (sh1 k).2
          have hmod : ((k.1 + 1) % w.length + 1) % w.length = (k.1 + 2) % w.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hget : w.get ⟨((k.1 + 1) % w.length + 1) % w.length, Nat.mod_lt _ hlen_pos⟩ =
              w.get (sh2 k) := by congr 1; exact Fin.ext hmod
          simpa [sh1, hget] using h
        have hadj1 := hstep_adj (w.get k)
        have hadj2 := hstep_adj (w.get (sh1 k))
        rw [hdst1] at hadj1
        rw [hdst2] at hadj2
        exact hno_common (w.get k).1 (w.get (sh1 k)).1
          (stepSrc M.src M.tgt (w.get k)) (stepSrc M.src M.tgt (w.get (sh2 k)))
          (stepSrc M.src M.tgt (w.get (sh1 k))) hm1 hm2 hm_ne hadj1 hadj2.symm
      have hd01 : Disjoint idxM (idxM.image sh1) :=
        Finset.disjoint_right.mpr fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hno_dist1 k hk
      have hd02 : Disjoint idxM (idxM.image sh2) :=
        Finset.disjoint_right.mpr fun x hx => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact hno_dist2 k hk
      have hd12 : Disjoint (idxM.image sh1) (idxM.image sh2) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨k₂, hk₂, h2eq⟩ := Finset.mem_image.mp h2
          have hsh2_eq : sh2 k₂ = sh1 (sh1 k₂) := Fin.ext (by
            simp only [sh2, sh1]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
          have hk1_eq : k₁ = sh1 k₂ := hsh1_inj (h2eq.symm.trans hsh2_eq)
          exact hno_dist1 k₂ hk₂ (hk1_eq ▸ hk₁)
      have hcard_union : (idxM ∪ (idxM.image sh1 ∪ idxM.image sh2)).card = 3 * t := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
          Finset.card_union_of_disjoint hd12,
          Finset.card_image_of_injective _ hsh1_inj,
          Finset.card_image_of_injective _ hsh2_inj, hidxM_card]
        omega
      have hle_w : 3 * t ≤ w.length := by
        calc 3 * t = (idxM ∪ (idxM.image sh1 ∪ idxM.image sh2)).card := hcard_union.symm
          _ ≤ (Finset.univ : Finset (Fin w.length)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = w.length := by simp
      omega

end MasterCoreTheoremII

end DATG.Core.MapPeriods
