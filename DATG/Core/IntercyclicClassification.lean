/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import DATG.Core.InCyclePacking
import Mathlib.Tactic

/-!
# DATG.Core.IntercyclicClassification — Unconditional `k = 2` In-Cycle Intercyclic Packing & Corollaries

Pure directed-graph theory engine establishing unconditional vertex-disjoint directed cycle packing
for finite digraphs with minimum out-degree at least `2` and cyclic in-neighborhoods at out-degree `2`:

1. **Section 1 — Pure-In-Cycle Predicates, Contraction Helpers, & Core Structural Reductions:**
   - `HasPureInCycle`, `PureInCycleAtDeg`, and `contractArcInPruned` (with cycle-lifting
     `hasDisjointDirCycles_of_contractArcInPruned` and step-contraction cycle preservation
     `exists_dirCycle_contractArcOutPruned_of_step`).
   - Sink-SCC reduction (`sink_scc_intercyclic_inCycle_reduction`), feedback-set lower bound
     `τ ≥ 3` (`no_fvs_card_le_two_of_inCycle_degTwo`), minimum in-degree reduction
     (`minInDeg_ge_two_of_min_intercyclic_inCycle`), `2`-strong-connectivity
     (`two_strong_of_min_intercyclic_inCycle`), and forbidden `K_{2, 2}` biclique bounds.
2. **Section 2 — Two-Exception Two-Cycle Packing Theorem:**
   - `hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions`: every finite nonempty
     loopless digraph (digons allowed) with minimum out-degree at least `2` and at most two
     vertices of out-degree `2` contains two pairwise vertex-disjoint directed cycles.
3. **Section 3 — Unconditional `k = 2` In-Cycle Intercyclic Packing Theorem:**
   - `two_disjoint_cycles_of_pureInCycle_minOutDeg_two` (digons allowed under `PureInCycleAtDeg 2`)
     and the flagship orientation theorem `two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle`.
4. **Section 4 — High-Leverage Packing & Stability Corollaries:**
   - Zero-digon equivalence for pure-in-cycle `δ⁺ ≥ 4` digraphs with `ν ≤ 2`
     (`isOriented_of_minOutDeg_four_pureInCycle_nu_le_two`).
   - Universal `2`-deletion stability for oriented `δ⁺ ≥ 4` digraphs with `InCycleAtDeg 4`
     (`hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour`).
   - Two-exception three-cycle packing theorem for general loopless digraphs
     (`three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions`).
-/

namespace DATG.Core.IntercyclicClassification

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking

/-! ## Section 1: Pure-In-Cycle Predicates, Contraction Helpers, & Core Structural Reductions -/

section CoreReductions

variable {V : Type*}

/-- Vertex `w` admits a directed cycle inside its pure in-neighborhood
`inNeighbors D w \ outNeighbors D w` (in-neighbors not forming a digon with `w`). -/
def HasPureInCycle [Fintype V] [DecidableEq V] (D : Digraph V) (w : V) : Prop :=
  ∃ c : List {v : V // v ∈ inNeighbors D w \ outNeighbors D w},
    IsDirCycle (D.induce (inNeighbors D w \ outNeighbors D w)) c

/-- Every vertex of out-degree `d` admits a directed cycle inside its pure in-neighborhood. -/
def PureInCycleAtDeg [Fintype V] [DecidableEq V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ w : V, outDeg D w = d → HasPureInCycle D w

lemma hasPureInCycle_iff_exists_dirCycle_in [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : V} :
    HasPureInCycle D w ↔ ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, D.adj v w ∧ ¬ D.adj w v := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc
    refine ⟨c.map Subtype.val, hcD, fun v hv => ?_⟩
    have hmem := Finset.mem_sdiff.mp (hcS v hv)
    exact ⟨mem_inNeighbors_iff.mp hmem.1, fun h => hmem.2 (mem_outNeighbors_iff.mpr h)⟩
  · rintro ⟨c, hc, hcin⟩
    obtain ⟨c', hc', _⟩ := restrict_dirCycle_to_induce (S := inNeighbors D w \ outNeighbors D w) hc
      fun v hv => Finset.mem_sdiff.mpr
        ⟨mem_inNeighbors_iff.mpr (hcin v hv).1, fun h => (hcin v hv).2 (mem_outNeighbors_iff.mp h)⟩
    exact ⟨c', hc'⟩

lemma pureInCycleAtDeg_of_isOriented_inCycleAtDeg [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) {d : ℕ} (hinc : InCycleAtDeg D d) :
    PureInCycleAtDeg D d := by
  intro w hw
  obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc w hw)
  exact hasPureInCycle_iff_exists_dirCycle_in.mpr
    ⟨c, hc, fun v hv => ⟨hcin v hv, fun h => hori v w (hcin v hv) h⟩⟩

lemma inCycleAtDeg_of_pureInCycleAtDeg [Fintype V] [DecidableEq V]
    {D : Digraph V} {d : ℕ} (hpure : PureInCycleAtDeg D d) :
    InCycleAtDeg D d := by
  intro w hw
  obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure w hw)
  exact hasInCycle_iff_exists_dirCycle_in.mpr ⟨c, hc, fun v hv => (hcin v hv).1⟩

/-- In-pruned arc contraction `D /_in (x → y)` onto `{v : V // v ≠ y}`: keeps `x`'s incoming arcs,
deletes `y`'s other incoming arcs, and redirects `y`'s outgoing arcs to leave `x`. -/
def contractArcInPruned (D : Digraph V) (x y : V) : Digraph {v : V // v ≠ y} :=
  reverseDigraph (contractArcOutPruned (reverseDigraph D) y x)

lemma contractArcInPruned_adj_iff (D : Digraph V) (x y : V) (a b : {v : V // v ≠ y}) :
    (contractArcInPruned D x y).adj a b ↔
      a ≠ b ∧
        if b.1 = x then D.adj a.1 x
        else if a.1 = x then D.adj x b.1 ∨ D.adj y b.1
        else D.adj a.1 b.1 := by
  change b ≠ a ∧ _ ↔ _
  simp only [ne_comm, reverseDigraph]

/-- In-pruned arc contraction lifts `k` pairwise vertex-disjoint directed cycles. -/
theorem hasDisjointDirCycles_of_contractArcInPruned {D : Digraph V} {x y : V}
    (hxy : D.adj x y) {k : ℕ}
    (h : HasDisjointDirCycles (contractArcInPruned D x y) k) :
    HasDisjointDirCycles D k := by
  have hrev : HasDisjointDirCycles (contractArcOutPruned (reverseDigraph D) y x) k := by
    have h1 := hasDisjointDirCycles_reverseDigraph h
    simpa [contractArcInPruned, reverseDigraph] using h1
  have hrevD : HasDisjointDirCycles (reverseDigraph D) k :=
    hasDisjointDirCycles_of_contractArcOutPruned (D := reverseDigraph D) (x := y) (y := x) hxy hrev
  have hD := hasDisjointDirCycles_reverseDigraph hrevD
  simpa [reverseDigraph] using hD

/-- Contracting an arc `x → y` that is traversed as a step of a simple directed cycle `c` of
length at least `3` leaves a simple directed cycle inside `contractArcOutPruned D x y` supported
strictly on `c \ {x}`. -/
lemma exists_dirCycle_contractArcOutPruned_of_step {D : Digraph V} {x y : V}
    {c : List V} (hc : IsDirCycle D c) (hlen3 : 3 ≤ c.length)
    (hx : x ∈ c) (hnext : ∀ z ∈ c, D.adj x z → z = y) :
    ∃ c' : List {v : V // v ≠ x},
      IsDirCycle (contractArcOutPruned D x y) c' ∧
      ∀ z ∈ c', z.1 ∈ c := by
  obtain ⟨r, hrot, hrot_len, hrot_mem⟩ := dicycle_rotate hc hx
  rcases hrot with ⟨hne, hnd, hwalk, hclose⟩
  cases r with
  | nil => simp at hrot_len; omega
  | cons y₁ rest =>
    have hy₁_mem : y₁ ∈ c := (hrot_mem y₁).mp (List.mem_cons_of_mem x List.mem_cons_self)
    have hxy₁ : D.adj x y₁ := hwalk.1
    have hy₁_eq : y₁ = y := hnext y₁ hy₁_mem hxy₁
    subst y₁
    cases rest with
    | nil => simp at hrot_len; omega
    | cons z₀ rest' =>
      have hnd_x : x ∉ y :: z₀ :: rest' := (List.nodup_cons.mp hnd).1
      have hnd_tail : (y :: z₀ :: rest').Nodup := (List.nodup_cons.mp hnd).2
      have hwalk_tail : IsDirWalk D (y :: z₀ :: rest') := hwalk.2
      let liftL : ∀ (l : List V), (∀ u ∈ l, u ≠ x) → List {v : V // v ≠ x} :=
        fun l hl => l.pmap Subtype.mk hl
      have hlift_map : ∀ (l : List V) (hl : ∀ u ∈ l, u ≠ x),
          (liftL l hl).map Subtype.val = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a t ih => intro hl; exact congrArg (a :: ·) (ih fun u hu => hl u (List.mem_cons_of_mem a hu))
      have hne_x : ∀ u ∈ y :: z₀ :: rest', u ≠ x := fun u hu h => hnd_x (h ▸ hu)
      let c' : List {v : V // v ≠ x} := liftL (y :: z₀ :: rest') hne_x
      have hc'_map : c'.map Subtype.val = y :: z₀ :: rest' := hlift_map _ hne_x
      have hc'_ne : c' ≠ [] := by
        intro h; rw [h, List.map_nil] at hc'_map; exact List.cons_ne_nil _ _ hc'_map.symm
      have hc'_nd : c'.Nodup := List.Nodup.of_map Subtype.val (hc'_map.symm ▸ hnd_tail)
      have hwalk_c' : ∀ (l : List V) (hl : ∀ u ∈ l, u ≠ x),
          l.Nodup → IsDirWalk D l → (∀ u ∈ l.tail, u ≠ y) →
          IsDirWalk (contractArcOutPruned D x y) (liftL l hl) := by
        intro l; induction l with
        | nil => intro _ _ _ _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _ _ _ _; trivial
          | cons b s =>
            intro hl hnd' hw' hnoty
            have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd').1 (h ▸ List.mem_cons_self)
            have hb_ney : b ≠ y := hnoty b List.mem_cons_self
            have hadj' : (contractArcOutPruned D x y).adj
                ⟨a, hl a List.mem_cons_self⟩ ⟨b, hl b (List.mem_cons_of_mem a List.mem_cons_self)⟩ := by
              refine ⟨fun h => hab_ne (congrArg Subtype.val h), ?_⟩
              by_cases hay : a = y
              · simp only [hay, ↓reduceIte]; exact hay ▸ hw'.1
              · simp only [hay, hb_ney, ↓reduceIte]; exact hw'.1
            exact ⟨hadj', ih (fun u hu => hl u (List.mem_cons_of_mem a hu))
              (List.nodup_cons.mp hnd').2 hw'.2
              (fun u hu => hnoty u (List.mem_cons_of_mem b hu))⟩
      have hnoty_tail : ∀ u ∈ (y :: z₀ :: rest').tail, u ≠ y := fun u hu h =>
        (List.nodup_cons.mp hnd_tail).1 (h ▸ hu)
      have hc'_walk : IsDirWalk (contractArcOutPruned D x y) c' :=
        hwalk_c' (y :: z₀ :: rest') hne_x hnd_tail hwalk_tail hnoty_tail
      have hhead_c' : (c'.head hc'_ne).1 = y := by
        have h1 := List.head_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact List.cons_ne_nil _ _)
        rw [← h1]; simp [hc'_map]
      have hlast_c' : (c'.getLast hc'_ne).1 = (x :: y :: z₀ :: rest').getLast hne := by
        have h1 := List.getLast_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact List.cons_ne_nil _ _)
        rw [← h1]
        have h2 : (c'.map Subtype.val).getLast (by rw [hc'_map]; exact List.cons_ne_nil _ _) =
            (y :: z₀ :: rest').getLast (List.cons_ne_nil _ _) := by congr 1
        rw [h2]
        exact (List.getLast_cons (List.cons_ne_nil y (z₀ :: rest'))).symm
      have hlast_mem_tail : (c'.getLast hc'_ne).1 ∈ z₀ :: rest' := by
        have h1 := List.getLast_mem (l := z₀ :: rest') (List.cons_ne_nil z₀ rest')
        have h2 : (y :: z₀ :: rest').getLast (List.cons_ne_nil _ _) =
            (z₀ :: rest').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil z₀ rest')
        have h3 : (x :: y :: z₀ :: rest').getLast hne =
            (y :: z₀ :: rest').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil y (z₀ :: rest'))
        rw [hlast_c', h3, h2]; exact h1
      have hlast_ney : (c'.getLast hc'_ne).1 ≠ y := fun h =>
        (List.nodup_cons.mp hnd_tail).1 (h ▸ hlast_mem_tail)
      have hclose' : (contractArcOutPruned D x y).adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
        refine ⟨fun h => hlast_ney (by rw [← hhead_c', ← h]), ?_⟩
        simp only [hlast_ney, hhead_c', ↓reduceIte]
        right
        rw [hlast_c']
        simpa [List.head_cons] using hclose
      refine ⟨c', ⟨hc'_ne, hc'_nd, hc'_walk, hclose'⟩, fun z hz => ?_⟩
      have hzm : z.1 ∈ y :: z₀ :: rest' := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
      exact (hrot_mem z.1).mp (List.mem_cons_of_mem x hzm)

/-- Helper: a simple directed cycle `c` has a predecessor for every member `v ∈ c`. -/
lemma dicycle_exists_pred {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    {v : V} (hv : v ∈ c) : ∃ u ∈ c, D.adj u v := by
  have hrev := isDirCycle_reverseDigraph hc
  obtain ⟨u, hu, huv⟩ := dicycle_exists_succ hrev (List.mem_reverse.mpr hv)
  exact ⟨u, List.mem_reverse.mp hu, huv⟩

/-- Helper: `IsDirCycle` of a digon `[a, b]`. -/
lemma isDirCycle_digon {D : Digraph V} {a b : V} (hab : D.adj a b) (hba : D.adj b a) :
    IsDirCycle D [a, b] :=
  have hne : a ≠ b := fun h => D.loopless a (h ▸ hab)
  ⟨List.cons_ne_nil _ _, by simp [hne], ⟨hab, trivial⟩, hba⟩

/-- Helper: any finite nonempty loopless digraph with `δ⁺ ≥ 2`, `PureInCycleAtDeg 2`, and
`¬ HasDisjointDirCycles D 2` is oriented (contains zero digons). -/
lemma isOriented_of_pureInCycle_degTwo_intercyclic [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdeg : ∀ v : V, 2 ≤ outDeg D v)
    (hpure : PureInCycleAtDeg D 2) (hnu : ¬ HasDisjointDirCycles D 2) :
    IsOriented D := by
  intro a b hab hba
  have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
  have hcard3 : 3 ≤ Fintype.card V := by
    have hsub : outNeighbors D a ⊆ Finset.univ.erase a := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hw), Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hc
    have := hdeg a; omega
  let W : Finset V := Finset.univ \ ({a, b} : Finset V)
  have hWcard : W.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hab_ne]
  have hWacyc : AcyclicOn D W := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcW
    refine hnu (hasDisjointDirCycles_two_of_pair (isDirCycle_digon hab hba) hc fun v hv1 hv2 => ?_)
    exact (Finset.mem_sdiff.mp (hcW v hv2)).2 (by simp at hv1; simp [hv1])
  obtain ⟨s, hsW, hssink⟩ := exists_sink_on hWacyc (Finset.card_pos.mp (by omega : 0 < W.card))
  have hsub : outNeighbors D s ⊆ {a, b} := by
    intro w hw
    by_contra hnot
    exact hssink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩) (mem_outNeighbors_iff.mp hw)
  have hle2 : outDeg D s ≤ 2 := by
    rw [← card_outNeighbors]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab_ne])
  have heq2 : outDeg D s = 2 := by have := hdeg s; omega
  have heq_out : outNeighbors D s = {a, b} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_ne, card_outNeighbors]; exact heq2.ge)
  obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure s heq2)
  refine acyclicOn_iff_no_dirCycle_in.mp hWacyc c hc fun v hv => ?_
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvab => ?_⟩
  have hsv : D.adj s v := mem_outNeighbors_iff.mp (by rw [heq_out]; exact hvab)
  exact (hcin v hv).2 hsv

/-- **Sink-SCC Strong Reduction for Intercyclic Pure-In-Cycle `δ⁺ ≥ 2` Digraphs:**
For any sink strong component `S = scc D u₀` (`D.IsOutClosed S`), `D.induce S` inherits strong
connectivity, `δ⁺ ≥ 2`, `PureInCycleAtDeg 2`, and `¬ HasDisjointDirCycles _ 2`, while `D - S`
is acyclic. -/
theorem sink_scc_intercyclic_pureInCycle_reduction [Fintype V] [DecidableEq V]
    {D : Digraph V} (hdeg : ∀ v : V, 2 ≤ outDeg D v)
    (hpure : PureInCycleAtDeg D 2) (hnu : ¬ HasDisjointDirCycles D 2)
    {u₀ : V} (hclosed : D.IsOutClosed (scc D u₀)) :
    let S := scc D u₀
    (D.induce S).IsStronglyConnected ∧
    (∀ v : {x : V // x ∈ S}, 2 ≤ outDeg (D.induce S) v) ∧
    PureInCycleAtDeg (D.induce S) 2 ∧
    ¬ HasDisjointDirCycles (D.induce S) 2 ∧
    AcyclicOn D (Finset.univ \ S) := by
  intro S
  have hsc : (D.induce S).IsStronglyConnected := scc_induce_isStronglyConnected D u₀
  have houtS_eq : ∀ v : {x : V // x ∈ S}, outDeg (D.induce S) v = outDeg D v.1 := fun v => by
    rw [outDeg_induce_eq_filter_card]
    unfold outDeg
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hvw => hclosed v.1 v.2 w hvw
  have hdegS : ∀ v : {x : V // x ∈ S}, 2 ≤ outDeg (D.induce S) v := fun v => by
    rw [houtS_eq v]; exact hdeg v.1
  have hnuS : ¬ HasDisjointDirCycles (D.induce S) 2 := fun h =>
    hnu (hasDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h => h) h)
  have : Nonempty {x : V // x ∈ S} := ⟨⟨u₀, mem_scc_self D u₀⟩⟩
  obtain ⟨cS', hcS'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce S) fun v => by
    have := hdegS v; omega
  obtain ⟨hcS, hcS_inS⟩ := lift_dirCycle_from_induce hcS'
  have hRestAcyc : AcyclicOn D (Finset.univ \ S) := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    refine hnu (hasDisjointDirCycles_two_of_pair hcS hc fun v hv1 hv2 => ?_)
    exact (Finset.mem_sdiff.mp (hcR v hv2)).2 (hcS_inS v hv1)
  have hpureS : PureInCycleAtDeg (D.induce S) 2 := by
    intro v hv2
    rw [houtS_eq v] at hv2
    obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure v.1 hv2)
    have hexS : ∃ x ∈ c, x ∈ S := by
      by_contra hnone; push Not at hnone
      exact acyclicOn_iff_no_dirCycle_in.mp hRestAcyc c hc fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnone x hx⟩
    obtain ⟨x₀, hx₀c, hx₀S⟩ := hexS
    have hallS : ∀ y ∈ c, y ∈ S := fun y hy =>
      reaches_mem_of_isOutClosed hclosed (dicycle_reaches_all hc hx₀c hy) hx₀S
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hc hallS
    refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun y hy => ?_⟩
    exact hcin y.1 (hmap ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact ⟨hsc, hdegS, hpureS, hnuS, hRestAcyc⟩

/-- **Sink-SCC Strong Reduction for Oriented Intercyclic `InCycleAtDeg 2` Digraphs:**
For any sink strong component `S = scc D u₀`, `D.induce S` inherits strong connectivity,
orientation, `δ⁺ ≥ 2`, `InCycleAtDeg 2`, and `¬ HasDisjointDirCycles _ 2`, while `D - S`
is acyclic. -/
theorem sink_scc_intercyclic_inCycle_reduction [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 2 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 2) (hnu : ¬ HasDisjointDirCycles D 2)
    {u₀ : V} (hclosed : D.IsOutClosed (scc D u₀)) :
    let S := scc D u₀
    (D.induce S).IsStronglyConnected ∧
    IsOriented (D.induce S) ∧
    (∀ v : {x : V // x ∈ S}, 2 ≤ outDeg (D.induce S) v) ∧
    InCycleAtDeg (D.induce S) 2 ∧
    ¬ HasDisjointDirCycles (D.induce S) 2 ∧
    AcyclicOn D (Finset.univ \ S) := by
  intro S
  have hpure := pureInCycleAtDeg_of_isOriented_inCycleAtDeg hori hinc
  obtain ⟨hsc, hdegS, hpureS, hnuS, hRestAcyc⟩ :=
    sink_scc_intercyclic_pureInCycle_reduction hdeg hpure hnu hclosed
  exact ⟨hsc, fun u v huv hvu => hori u.1 v.1 huv hvu, hdegS,
    inCycleAtDeg_of_pureInCycleAtDeg hpureS, hnuS, hRestAcyc⟩

/-- **Feedback-Set Lower Bound (`τ ≥ 3`):**
Every finite nonempty loopless digraph with `δ⁺ ≥ 2` and `PureInCycleAtDeg D 2` has no
feedback vertex set of size at most `2`. -/
theorem no_fvs_card_le_two_of_pureInCycle_degTwo [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdeg : ∀ v : V, 2 ≤ outDeg D v) (hpure : PureInCycleAtDeg D 2)
    {F : Finset V} (hF : F.card ≤ 2) :
    ¬ IsFeedbackVertexSet D F := by
  intro hfvs
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : outNeighbors D v₀ ⊆ Finset.univ.erase v₀ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hw), Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg v₀; omega
  let W : Finset V := Finset.univ \ F
  have hWcard : 0 < W.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hWacyc : AcyclicOn D W := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcW
    obtain ⟨v, hvc, hvF⟩ := hfvs c hc
    exact (Finset.mem_sdiff.mp (hcW v hvc)).2 hvF
  obtain ⟨s, hsW, hssink⟩ := exists_sink_on hWacyc (Finset.card_pos.mp hWcard)
  have hsub : outNeighbors D s ⊆ F := by
    intro w hw
    by_contra hnot
    exact hssink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩) (mem_outNeighbors_iff.mp hw)
  have hle2 : outDeg D s ≤ 2 := by
    rw [← card_outNeighbors]
    exact (Finset.card_le_card hsub).trans hF
  have heq2 : outDeg D s = 2 := by have := hdeg s; omega
  have heq_out : outNeighbors D s = F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_outNeighbors]; omega)
  obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure s heq2)
  refine acyclicOn_iff_no_dirCycle_in.mp hWacyc c hc fun v hv => ?_
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvF => ?_⟩
  exact (hcin v hv).2 (mem_outNeighbors_iff.mp (by rw [heq_out]; exact hvF))

/-- Oriented specialization of the feedback-set lower bound (`τ ≥ 3`). -/
theorem no_fvs_card_le_two_of_inCycle_degTwo [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 2 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 2) {F : Finset V} (hF : F.card ≤ 2) :
    ¬ IsFeedbackVertexSet D F :=
  no_fvs_card_le_two_of_pureInCycle_degTwo hdeg
    (pureInCycleAtDeg_of_isOriented_inCycleAtDeg hori hinc) hF

/-- **Minimum In-Degree Reduction (`δ⁻ ≥ 2`):**
In any vertex-minimal strongly connected oriented intercyclic digraph with `δ⁺ ≥ 2` and
`InCycleAtDeg D 2`, every vertex has in-degree at least `2` (proved via in-pruned arc contraction
along any `inDeg = 1` entrance). -/
theorem minInDeg_ge_two_of_min_intercyclic_inCycle [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hsc : D.IsStronglyConnected)
    (hdeg : ∀ v : V, 2 ≤ outDeg D v) (hinc : InCycleAtDeg D 2)
    (hnu : ¬ HasDisjointDirCycles D 2)
    (hmin : ∀ (x : V) (D' : Digraph {v : V // v ≠ x}),
      IsOriented D' → (∀ u, 2 ≤ outDeg D' u) → InCycleAtDeg D' 2 → HasDisjointDirCycles D' 2) :
    ∀ v : V, 2 ≤ inDeg D v := by
  have hcard5 : 5 ≤ Fintype.card V := oriented_card_ge_of_minOutDeg hori hdeg
  intro x
  -- Since `D` is strongly connected and `|V| ≥ 5`, `inDeg D x ≥ 1`.
  have hin1 : 1 ≤ inDeg D x := by
    have hex_ne : ∃ y : V, y ≠ x := by
      have hpos : 0 < (Finset.univ.erase x).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, (Finset.mem_erase.mp hy).1⟩
    obtain ⟨y, hyx⟩ := hex_ne
    have hreach : D.Reaches y x := hsc y x
    have hstep : ∃ p : V, D.adj p x := by
      cases hreach with
      | refl => exact (hyx rfl).elim
      | tail _ hab => exact ⟨_, hab⟩
    obtain ⟨p, hpx⟩ := hstep
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpx⟩⟩
  by_contra hlt2
  have hin_eq1 : inDeg D x = 1 := by omega
  obtain ⟨p, hp_in⟩ := Finset.card_pos.mp (by rw [card_inNeighbors]; omega : 0 < (inNeighbors D x).card)
  have hpx : D.adj p x := mem_inNeighbors_iff.mp hp_in
  have hpx_ne : p ≠ x := fun h => D.loopless x (h ▸ hpx)
  have hin_uniq : ∀ u : V, D.adj u x → u = p := by
    have heq : inNeighbors D x = {p} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp_in)
        (by rw [Finset.card_singleton, card_inNeighbors]; exact hin_eq1.le)).symm
    intro u hux
    have : u ∈ ({p} : Finset V) := by rw [← heq]; exact mem_inNeighbors_iff.mpr hux
    exact Finset.mem_singleton.mp this
  -- `x` cannot have `outDeg D x = 2`, since `inNeighbors D x = {p}` is acyclic.
  have hx_ge3 : 3 ≤ outDeg D x := by
    have hx2 := hdeg x
    have hx_ne2 : outDeg D x ≠ 2 := by
      intro h2
      obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc x h2)
      have hlen3 := oriented_dicycle_length_ge_three hori hc
      have hsub : c.toFinset ⊆ {p} := fun u hu =>
        Finset.mem_singleton.mpr (hin_uniq u (hcin u (List.mem_toFinset.mp hu)))
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hc.choose_spec.1, Finset.card_singleton] at hle
      omega
    omega
  -- `p → x` lies on no directed triangle `(p, x, q)`, else `{p, q}` would be a `2`-vertex FVS.
  have hno_tri : ∀ q : V, D.adj x q → ¬ D.adj q p := by
    intro q hxq hqp
    have htri : IsDirCycle D [p, x, q] := (isDirTriangle_of_adj hpx hxq hqp).isDirCycle
    refine no_fvs_card_le_two_of_inCycle_degTwo hori hdeg hinc
      (F := ({p, q} : Finset V)) Finset.card_le_two fun c hc => ?_
    by_contra hnone; push Not at hnone
    have hpx_not : p ∉ c := fun hp => hnone p hp (by simp)
    have hqx_not : q ∉ c := fun hq => hnone q hq (by simp)
    have hx_not : x ∉ c := by
      intro hxc
      obtain ⟨u, huc, hux⟩ := dicycle_exists_pred hc hxc
      exact hpx_not (hin_uniq u hux ▸ huc)
    refine hnu (hasDisjointDirCycles_two_of_pair htri hc fun v hv1 hv2 => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hv1 with rfl | rfl | rfl
    · exact hpx_not hv2
    · exact hx_not hv2
    · exact hqx_not hv2
  -- Form `D' := contractArcInPruned D p x` on `{v : V // v ≠ x}`.
  let D' := contractArcInPruned D p x
  have hori' : IsOriented D' := by
    intro a b hab hba
    rw [contractArcInPruned_adj_iff] at hab hba
    have hne : a ≠ b := hab.1
    have hab' := hab.2
    have hba' := hba.2
    by_cases hap : a.1 = p
    · have hbp : b.1 ≠ p := fun h => hne (Subtype.ext (hap.trans h.symm))
      simp only [hap, hbp, ↓reduceIte] at hab' hba'
      rcases hab' with hpb | hxb
      · exact hori p b.1 hpb hba'
      · exact hno_tri b.1 hxb hba'
    · by_cases hbp : b.1 = p
      · simp only [hap, hbp, ↓reduceIte] at hab' hba'
        rcases hba' with hpa | hxa
        · exact hori p a.1 hpa hab'
        · exact hno_tri a.1 hxa hab'
      · simp only [hap, hbp, ↓reduceIte] at hab' hba'
        exact hori a.1 b.1 hab' hba'
  have hout'_p : ∀ a : {v : V // v ≠ x}, a.1 = p → 3 ≤ outDeg D' a := by
    intro a hap
    have hle : outDeg D x ≤ outDeg D' a := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
      · intro w hw
        have hxw : D.adj x w := (Finset.mem_filter.mp hw).2
        have hwx : w ≠ x := fun h => D.loopless x (h ▸ hxw)
        have hwp : w ≠ p := fun h => hori p x hpx (h ▸ hxw)
        simp only [hwx, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [contractArcInPruned_adj_iff]
        refine ⟨fun h => hwp (hap ▸ congrArg Subtype.val h).symm, ?_⟩
        simp only [hwp, hap, ↓reduceIte]
        exact Or.inr hxw
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁x : w₁ ≠ x := fun h => D.loopless x (h ▸ (Finset.mem_filter.mp hw₁).2)
        have hw₂x : w₂ ≠ x := fun h => D.loopless x (h ▸ (Finset.mem_filter.mp hw₂).2)
        simp only [hw₁x, hw₂x, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    omega
  have hout'_other : ∀ a : {v : V // v ≠ x}, a.1 ≠ p → outDeg D' a = outDeg D a.1 := by
    intro a hap
    refine Finset.card_bij (fun b _ => b.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro b hb
      have hab : D'.adj a b := (Finset.mem_filter.mp hb).2
      rw [contractArcInPruned_adj_iff] at hab
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, ?_⟩
      by_cases hbp : b.1 = p
      · have h2 := hab.2; simp only [hbp, ↓reduceIte] at h2; exact hbp ▸ h2
      · have h2 := hab.2; simp only [hbp, hap, ↓reduceIte] at h2; exact h2
    · intro w hw
      have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
      have hwx : w ≠ x := fun h => hap (hin_uniq a.1 (h ▸ haw))
      have hwa : w ≠ a.1 := fun h => D.loopless a.1 (h ▸ haw)
      refine ⟨⟨w, hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [contractArcInPruned_adj_iff]
      refine ⟨fun h => hwa (congrArg Subtype.val h).symm, ?_⟩
      by_cases hwp : w = p
      · simp only [hwp, ↓reduceIte]; exact hwp ▸ haw
      · simp only [hwp, hap, ↓reduceIte]; exact haw
  have hdeg' : ∀ a : {v : V // v ≠ x}, 2 ≤ outDeg D' a := by
    intro a
    by_cases hap : a.1 = p
    · have := hout'_p a hap; omega
    · rw [hout'_other a hap]; exact hdeg a.1
  have hinc' : InCycleAtDeg D' 2 := by
    intro w hw2
    have hwp : w.1 ≠ p := fun h => by have := hout'_p w h; omega
    have hw2D : outDeg D w.1 = 2 := by rw [← hout'_other w hwp]; exact hw2
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc w.1 hw2D)
    by_cases hxc : x ∈ c
    · -- In `reverseDigraph D`, `x → p` is the unique step leaving `x` on `c.reverse`!
      have hcrev : IsDirCycle (reverseDigraph D) c.reverse := isDirCycle_reverseDigraph hc
      have hlen3 : 3 ≤ c.reverse.length := by
        rw [List.length_reverse]; exact oriented_dicycle_length_ge_three hori hc
      have hnext : ∀ z ∈ c.reverse, (reverseDigraph D).adj x z → z = p := fun z _ hxz =>
        hin_uniq z hxz
      obtain ⟨c', hc', hc'_sub⟩ :=
        exists_dirCycle_contractArcOutPruned_of_step hcrev hlen3 (List.mem_reverse.mpr hxc) hnext
      have hc'_D' : IsDirCycle D' c'.reverse := isDirCycle_reverseDigraph hc'
      refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c'.reverse, hc'_D', fun z hz => ?_⟩
      have hzc : z.1 ∈ c := List.mem_reverse.mp (hc'_sub z (List.mem_reverse.mp hz))
      have hzw : D.adj z.1 w.1 := hcin z.1 hzc
      rw [contractArcInPruned_adj_iff]
      refine ⟨fun h => D.loopless z.1 (congrArg Subtype.val h ▸ hzw), ?_⟩
      by_cases hzp : z.1 = p
      · simp only [hwp, hzp, ↓reduceIte]; exact Or.inl (hzp ▸ hzw)
      · simp only [hwp, hzp, ↓reduceIte]; exact hzw
    · -- `x ∉ c`: lift `c` directly into `D'`.
      let liftL : ∀ (l : List V), (∀ u ∈ l, u ≠ x) → List {v : V // v ≠ x} :=
        fun l hl => l.pmap Subtype.mk hl
      have hlift_map : ∀ (l : List V) (hl : ∀ u ∈ l, u ≠ x),
          (liftL l hl).map Subtype.val = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a t ih => intro hl; exact congrArg (a :: ·) (ih fun u hu => hl u (List.mem_cons_of_mem a hu))
      have hne_x : ∀ u ∈ c, u ≠ x := fun u hu h => hxc (h ▸ hu)
      let c' := liftL c hne_x
      have hc'_map : c'.map Subtype.val = c := hlift_map c hne_x
      have hadj_D' : ∀ a b : {v : V // v ≠ x}, D.adj a.1 b.1 → D'.adj a b := by
        intro a b hab
        rw [contractArcInPruned_adj_iff]
        refine ⟨fun h => D.loopless a.1 (congrArg Subtype.val h ▸ hab), ?_⟩
        by_cases hbp : b.1 = p
        · simp only [hbp, ↓reduceIte]; exact hbp ▸ hab
        · by_cases hap : a.1 = p
          · simp only [hbp, hap, ↓reduceIte]; exact Or.inl (hap ▸ hab)
          · simp only [hbp, hap, ↓reduceIte]; exact hab
      have hwalk' : ∀ (l : List V) (hl : ∀ u ∈ l, u ≠ x), IsDirWalk D l → IsDirWalk D' (liftL l hl) := by
        intro l; induction l with
        | nil => intro _ _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _ _; trivial
          | cons b s =>
            intro hl hw
            exact ⟨hadj_D' _ _ hw.1, ih (fun u hu => hl u (List.mem_cons_of_mem a hu)) hw.2⟩
      rcases hc with ⟨hne, hnd, hw, hcl⟩
      have hc'_ne : c' ≠ [] := by intro h; rw [h, List.map_nil] at hc'_map; exact hne hc'_map.symm
      have hc'_nd : c'.Nodup := List.Nodup.of_map Subtype.val (hc'_map.symm ▸ hnd)
      have hlast' : (c'.getLast hc'_ne).1 = c.getLast hne := by
        have h1 := List.getLast_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact hne)
        exact h1.symm.trans (by congr 1)
      have hhead' : (c'.head hc'_ne).1 = c.head hne := by
        have h1 := List.head_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact hne)
        exact h1.symm.trans (by congr 1)
      have hc'_cyc : IsDirCycle D' c' :=
        ⟨hc'_ne, hc'_nd, hwalk' c hne_x hw, hadj_D' _ _ (by rw [hlast', hhead']; exact hcl)⟩
      refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc'_cyc, fun z hz => ?_⟩
      have hzc : z.1 ∈ c := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
      exact hadj_D' z w (hcin z.1 hzc)
  exact hnu (hasDisjointDirCycles_of_contractArcInPruned hpx (hmin x D' hori' hdeg' hinc'))

/-- **2-Strong-Connectivity of Reduced Intercyclic Orientations:**
Every finite nonempty oriented digraph with `δ⁺ ≥ 2`, `δ⁻ ≥ 2`, and `¬ HasDisjointDirCycles D 2`
is `2`-strongly-connected (`IsKStrong D 2`). -/
theorem two_strong_of_min_intercyclic_inCycle [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D)
    (hdeg_out : ∀ v : V, 2 ≤ outDeg D v) (hdeg_in : ∀ v : V, 2 ≤ inDeg D v)
    (hnu : ¬ HasDisjointDirCycles D 2) :
    IsKStrong D 2 := by
  have hcard5 : 5 ≤ Fintype.card V := oriented_card_ge_of_minOutDeg hori hdeg_out
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by omega, fun S A B hS2 hAne hBne hAB hSA hSB huniv => ?_⟩
  by_contra hno_ba
  push Not at hno_ba
  have : Nonempty {v : V // v ∈ B} := by obtain ⟨b, hb⟩ := hBne; exact ⟨⟨b, hb⟩⟩
  have : Nonempty {v : V // v ∈ A} := by obtain ⟨a, ha⟩ := hAne; exact ⟨⟨a, ha⟩⟩
  -- Every `b ∈ B` has `O_D(b) ⊆ B ∪ S` (`|S| ≤ 1`), so `outDeg (D.induce B) b ≥ 1`.
  have hdegB : ∀ b : {v : V // v ∈ B}, 1 ≤ outDeg (D.induce B) b := by
    intro b
    rw [outDeg_induce_eq_filter_card]
    have hsub : outNeighbors D b.1 ⊆ (B.filter fun w => D.adj b.1 w) ∪ S := by
      intro w hw
      have hbw : D.adj b.1 w := mem_outNeighbors_iff.mp hw
      have hwu : w ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ w
      simp only [Finset.mem_union] at hwu
      rcases hwu with (hwS | hwA) | hwB
      · exact Finset.mem_union_right _ hwS
      · exact False.elim (hno_ba b.1 b.2 w hwA hbw)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwB, hbw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_outNeighbors] at hc
    have := hdeg_out b.1; omega
  obtain ⟨cB', hcB'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce B) hdegB
  obtain ⟨hcB, hcB_inB⟩ := lift_dirCycle_from_induce hcB'
  -- Every `a ∈ A` has `I_D(a) ⊆ A ∪ S` (`|S| ≤ 1`), so `inDeg (D.induce A) a ≥ 1`.
  have hdegA : ∀ a : {v : V // v ∈ A}, ∃ u : {v : V // v ∈ A}, (D.induce A).adj u a := by
    intro a
    have hsub : inNeighbors D a.1 ⊆ (A.filter fun u => D.adj u a.1) ∪ S := by
      intro u hu
      have hua : D.adj u a.1 := mem_inNeighbors_iff.mp hu
      have huu : u ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ u
      simp only [Finset.mem_union] at huu
      rcases huu with (huS | huA) | huB
      · exact Finset.mem_union_right _ huS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huA, hua⟩)
      · exact False.elim (hno_ba u huB a.1 a.2 hua)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_inNeighbors] at hc
    have hpos : 0 < (A.filter fun u => D.adj u a.1).card := by have := hdeg_in a.1; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨cA', hcA'⟩ := exists_dirCycle_of_minInDeg_pos (D.induce A) hdegA
  obtain ⟨hcA, hcA_inA⟩ := lift_dirCycle_from_induce hcA'
  refine hnu (hasDisjointDirCycles_two_of_pair hcA hcB fun v hvA hvB => ?_)
  exact Finset.disjoint_left.mp hAB (hcA_inA v hvA) (hcB_inB v hvB)

/-- **Forbidden `K_{2, 2}` Biclique in `2`-Strong Intercyclic Digraphs:**
Every `2`-strongly-connected intercyclic digraph forbids `K_{2, 2}`, hence distinct vertices share
at most one common in-neighbor and at most one common out-neighbor. -/
theorem no_dirBiclique_two_two_of_intercyclic [Fintype V] [DecidableEq V]
    {D : Digraph V} (hstrong : IsKStrong D 2) (hnu : ¬ HasDisjointDirCycles D 2) :
    ¬ HasDirBiclique D 2 2 :=
  fun hbic => hnu (hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique hstrong hbic)

lemma card_inter_inNeighbors_le_one_of_no_K22 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hnok22 : ¬ HasDirBiclique D 2 2) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    (inNeighbors D v₁ ∩ inNeighbors D v₂).card ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (inNeighbors D v₁ ∩ inNeighbors D v₂).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h2
  refine hnok22 ⟨U, {v₁, v₂}, ?_, hUcard, Finset.card_pair hne, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huU huW
    have hmem := Finset.mem_inter.mp (hUsub huU)
    simp only [Finset.mem_insert, Finset.mem_singleton] at huW
    rcases huW with rfl | rfl
    · exact D.loopless u (mem_inNeighbors_iff.mp hmem.1)
    · exact D.loopless u (mem_inNeighbors_iff.mp hmem.2)
  · intro u huU w hwW
    have hmem := Finset.mem_inter.mp (hUsub huU)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
    rcases hwW with rfl | rfl
    · exact mem_inNeighbors_iff.mp hmem.1
    · exact mem_inNeighbors_iff.mp hmem.2

lemma card_inter_outNeighbors_le_one_of_no_K22 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hnok22 : ¬ HasDirBiclique D 2 2) {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    (outNeighbors D u₁ ∩ outNeighbors D u₂).card ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (outNeighbors D u₁ ∩ outNeighbors D u₂).card := by omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h2
  refine hnok22 ⟨{u₁, u₂}, W, ?_, Finset.card_pair hne, hWcard, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huU huW
    have hmem := Finset.mem_inter.mp (hWsub huW)
    simp only [Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl
    · exact D.loopless u (mem_outNeighbors_iff.mp hmem.1)
    · exact D.loopless u (mem_outNeighbors_iff.mp hmem.2)
  · intro u huU w hwW
    have hmem := Finset.mem_inter.mp (hWsub hwW)
    simp only [Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with rfl | rfl
    · exact mem_outNeighbors_iff.mp hmem.1
    · exact mem_outNeighbors_iff.mp hmem.2

end CoreReductions

/-! ## Section 2: Two-Exception Two-Cycle Packing Theorem -/

section TwoExceptionTwoCycles

variable {V : Type*}

private lemma hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m →
      (∀ v : Fin n, 2 ≤ outDeg D v) →
      (Finset.univ.filter fun v : Fin n => outDeg D v = 2).card ≤ 2 →
      HasDisjointDirCycles D 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg2 hexc
      by_contra hno2
      let V₂ : Finset (Fin n) := Finset.univ.filter fun v => outDeg D v = 2
      -- Step 1: Arc-deletion minimality caps `outDeg D v ≤ 3`.
      have hout_le3 : ∀ v : Fin n, outDeg D v ≤ 3 := by
        intro v
        by_contra hgt
        have hge4 : 4 ≤ outDeg D v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v then outDeg D v - 1 else outDeg D u := by
          intro u
          by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]
            unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]
            unfold outDeg; rw [heq]
        have hdeg2' : ∀ u : Fin n, 2 ≤ outDeg D' u := by
          intro u; rw [hout' u]; split_ifs with huv
          · omega
          · exact hdeg2 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 2).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 2) ⊆ V₂ := by
            intro u hu
            have h2 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h2
            split_ifs at h2 with huv
            · omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩
          exact (Finset.card_le_card hsub).trans hexc
        exact hno2 (hasDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg2' hexc'))
      -- Step 2: `4 ≤ n`.
      have hn4 : 4 ≤ n := by
        have hout_lt_n : ∀ v : Fin n, outDeg D v ≤ n - 1 := fun v => by
          have hsub : outNeighbors D v ⊆ Finset.univ.erase v := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hu), Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            Fintype.card_fin] at hc
          exact hc
        have hn3 : 3 ≤ n := by have h1 := hdeg2 ⟨0, hn⟩; have h2 := hout_lt_n ⟨0, hn⟩; omega
        by_contra hlt4
        have hn_eq3 : n = 3 := by omega
        have hall2 : V₂ = Finset.univ := by
          ext v; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have h1 := hdeg2 v; have h2 := hout_lt_n v; omega
        have hc : V₂.card ≤ 2 := hexc
        rw [hall2, Finset.card_univ, Fintype.card_fin, hn_eq3] at hc
        omega
      -- Helper: apply `ih_n` to any digraph on `{v : Fin n // v ≠ x}`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 2 ≤ outDeg D' u) →
          (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 2).card ≤ 2 →
          HasDisjointDirCycles D' 2 := by
        intro x D' hdeg' hexc'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using
              (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hout_eq : ∀ i : Fin (n - 1), outDeg D'' i = outDeg D' (e i) := fun i => by
          refine Finset.card_bij (fun j _ => e j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => e.injective h) fun w hw => ?_
          refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
          simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
        have hdeg'' : ∀ i : Fin (n - 1), 2 ≤ outDeg D'' i := fun i => by
          rw [hout_eq i]; exact hdeg' (e i)
        have hexc'' : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 2).card ≤ 2 := by
          have hbij : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 2).card =
              (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 2).card := by
            refine Finset.card_bij (fun i _ => e i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩,
                e.apply_symm_apply u⟩)
          rw [hbij]; exact hexc'
        have h2'' := ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg'' hexc''
        exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h2''
      -- Step 3: `1 ≤ inDeg D v` everywhere.
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := by
        intro z
        by_contra h0
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
        have hout' : ∀ u : {v : Fin n // v ≠ z}, outDeg D' u = outDeg D u.1 := fun u => by
          refine Finset.card_bij (fun b _ => b.1)
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
          have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
          have hwz : w ≠ z := fun h => hno_in u.1 (h ▸ huw)
          exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
        have hdeg' : ∀ u, 2 ≤ outDeg D' u := fun u => by rw [hout' u]; exact hdeg2 u.1
        have hexc' : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 2).card ≤ 2 := by
          have hle : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 2).card ≤ V₂.card := by
            refine Finset.card_le_card_of_injOn Subtype.val
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout' u]; exact (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans hexc
        exact hno2 (hasDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective
          (fun _ _ h => h) (hrec_sub z D' hdeg' hexc'))
      -- Step 4: Every digon `{a, b}` has `D[V \ {a, b}]` acyclic with a sink `z ∈ V₂` dominating `{a, b}`.
      have hdigon : ∀ a b : Fin n, D.adj a b → D.adj b a →
          AcyclicOn D (Finset.univ \ ({a, b} : Finset (Fin n))) ∧
          ∃ z : Fin n, z ≠ a ∧ z ≠ b ∧ z ∈ V₂ ∧ (∀ w : Fin n, D.adj z w ↔ w = a ∨ w = b) := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let W : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hWacyc : AcyclicOn D W := by
          rw [acyclicOn_iff_no_dirCycle_in]
          intro c hc hcW
          refine hno2 (hasDisjointDirCycles_two_of_pair (isDirCycle_digon hab hba) hc fun v hv1 hv2 => ?_)
          exact (Finset.mem_sdiff.mp (hcW v hv2)).2 (by simp at hv1; simp [hv1])
        have hWcard : W.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        obtain ⟨z, hzW, hzsink⟩ := exists_sink_on hWacyc (Finset.card_pos.mp (by omega : 0 < W.card))
        have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hzW).2 (by simp [h])
        have hzb : z ≠ b := fun h => (Finset.mem_sdiff.mp hzW).2 (by simp [h])
        have hsub : outNeighbors D z ⊆ {a, b} := by
          intro w hw
          by_contra hnot
          exact hzsink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩) (mem_outNeighbors_iff.mp hw)
        have hle2 : outDeg D z ≤ 2 := by
          rw [← card_outNeighbors]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab_ne])
        have heq2 : outDeg D z = 2 := by have := hdeg2 z; omega
        have heqset : outNeighbors D z = {a, b} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_ne, card_outNeighbors]; exact heq2.ge)
        refine ⟨hWacyc, z, hza, hzb, Finset.mem_filter.mpr ⟨Finset.mem_univ z, heq2⟩, fun w => ?_⟩
        have hmem : w ∈ outNeighbors D z ↔ w ∈ ({a, b} : Finset (Fin n)) := by rw [heqset]
        simpa [mem_outNeighbors_iff] using hmem
      -- Step 5: `IsArcDominated D` via `contractArcOutPruned`.
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_cases hyx : D.adj y x
        · obtain ⟨_, z, _, _, _, hzw⟩ := hdigon x y hxy hyx
          exact ⟨z, (hzw x).mpr (Or.inl rfl), (hzw y).mpr (Or.inr rfl)⟩
        · by_contra hno_u
          push Not at hno_u
          have hout_ge : ∀ a : {v : Fin n // v ≠ x},
              outDeg D a.1 ≤ outDeg (contractArcOutPruned D x y) a := by
            intro a
            by_cases hay : a.1 = y
            · refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have hyw : D.adj y w := hay ▸ (Finset.mem_filter.mp hw).2
                have hwx : w ≠ x := fun h => hyx (h ▸ hyw)
                have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
                simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
                simp only [hay, ↓reduceIte]; exact hyw
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw₁x : w₁ ≠ x := fun h => hyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₁).2)
                have hw₂x : w₂ ≠ x := fun h => hyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₂).2)
                simp only [hw₁x, hw₂x, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
              let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
                by_cases hwx : w = x
                · subst hwx; simp only [↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => hay (congrArg Subtype.val h), ?_⟩
                  simp only [hay, y', ↓reduceIte]; exact Or.inr haw
                · simp only [hwx, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
                  by_cases hwy : w = y
                  · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
                  · simp only [hay, hwy, ↓reduceIte]; exact haw
              · intro w₁ hw₁ w₂ hw₂ heq
                have ha1 : D.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
                have ha2 : D.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
                by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
                  exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw1y : w₁ = y := congrArg Subtype.val heq
                  exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Subtype.val heq
          have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 2 ≤ outDeg (contractArcOutPruned D x y) a :=
            fun a => (hdeg2 a.1).trans (hout_ge a)
          have hexc_c : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
              outDeg (contractArcOutPruned D x y) a = 2).card ≤ 2 := by
            have hle : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
                outDeg (contractArcOutPruned D x y) a = 2).card ≤ V₂.card := by
              refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
                (fun _ _ _ _ h => Subtype.ext h)
              have h2 := (Finset.mem_filter.mp ha).2
              have hge := hout_ge a
              have h2a := hdeg2 a.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            exact hle.trans hexc
          exact hno2 (hasDisjointDirCycles_of_contractArcOutPruned hxy
            (hrec_sub x (contractArcOutPruned D x y) hdeg_c hexc_c))
      -- Step 6: `D` is oriented (`IsOriented D`).
      have hori : IsOriented D := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        obtain ⟨hWacyc, wr, hwr_a, hwr_b, hwr_V2, hwr_out⟩ := hdigon a b hab hba
        let W : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hWcard : W.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic W.card (D.induce W)
          (Fintype.card_coe W) hWacyc
        have hW2 : 2 ≤ W.card := by omega
        let f : Fin W.card ≃ {v : Fin n // v ∈ W} := ord.symm
        have hf : ∀ i j : Fin W.card, D.adj (f i).1 (f j).1 → i.val < j.val := fun i j hij => by
          have hlt := hord (f i) (f j) hij
          simpa [f] using hlt
        let w₁ : Fin n := (f ⟨0, by omega⟩).1
        have hw₁_W : w₁ ∈ W := (f ⟨0, by omega⟩).2
        have hw₁_ne_a : w₁ ≠ a := fun h => (Finset.mem_sdiff.mp hw₁_W).2 (by simp [h])
        have hw₁_ne_b : w₁ ≠ b := fun h => (Finset.mem_sdiff.mp hw₁_W).2 (by simp [h])
        have hw₁_no_W : ∀ u ∈ W, ¬ D.adj u w₁ := fun u hu huw => by
          let j := f.symm ⟨u, hu⟩
          have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)
          exact Nat.not_lt_zero j.val (hf j ⟨0, by omega⟩ (hfj.symm ▸ huw))
        have hw₁_in : ∀ u : Fin n, D.adj u w₁ → u = a ∨ u = b := fun u huw => by
          by_contra hnot; push Not at hnot
          exact hw₁_no_W u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hnot]⟩) huw
        have ha_w₁_and_b_w₁ : D.adj a w₁ ∧ D.adj b w₁ := by
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₁)
          obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
            ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
          have hlen2 := dicycle_length_ge_two hc_ind.1
          have hsub : c.toFinset ⊆ {a, b} := fun u hu => by
            rcases hw₁_in u (hc_in u (List.mem_toFinset.mp hu)) with rfl | rfl <;> simp
          have heq : c.toFinset = {a, b} := Finset.eq_of_subset_of_card_le hsub (by
            rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1, Finset.card_pair hab_ne]; exact hlen2)
          exact ⟨hc_in a (List.mem_toFinset.mp (by rw [heq]; simp)),
                 hc_in b (List.mem_toFinset.mp (by rw [heq]; simp))⟩
        have hcase1 : ∀ x y : Fin n, D.adj x y → D.adj y x →
            D.adj x w₁ → D.adj y w₁ → (∀ u : Fin n, D.adj u w₁ → u = x ∨ u = y) →
            D.adj w₁ x →
            (∀ w : Fin n, D.adj wr w ↔ w = x ∨ w = y) → wr ≠ x → wr ≠ y →
            W = Finset.univ \ ({x, y} : Finset (Fin n)) → False := by
          intro x y hxy hyx hxw₁ hyw₁ hw₁in' hw₁x hwrout hwrx hwry hWeq
          have hw₁x_ne : w₁ ≠ x := fun h => D.loopless x (h ▸ hxw₁)
          have hw₁y_ne : w₁ ≠ y := fun h => D.loopless y (h ▸ hyw₁)
          obtain ⟨_, z, hzx, hzw₁, hzV2, hzout⟩ := hdigon x w₁ hxw₁ hw₁x
          have hzy : z = y := by
            rcases hw₁in' z ((hzout w₁).mpr (Or.inr rfl)) with rfl | rfl
            · exact (hzx rfl).elim
            · rfl
          subst hzy
          have hV2_eq : V₂ = {z, wr} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hzV2; exact hwr_V2
            · rw [Finset.card_pair hwry.symm]; exact hexc
          have hw₁_not_V2 : w₁ ∉ V₂ := by
            rw [hV2_eq]; simp [hw₁y_ne, show w₁ ≠ wr by
              intro heq
              have h1 : D.adj w₁ z := heq.symm ▸ (hwrout z).mpr (Or.inr rfl)
              obtain ⟨_, z', hz'z, hz'w₁, hz'V2, _⟩ := hdigon z w₁ hyw₁ h1
              rw [hV2_eq] at hz'V2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz'V2
              rcases hz'V2 with hz'eq | hz'eq
              · exact hz'z hz'eq
              · exact hz'w₁ (hz'eq.trans heq.symm)]
          have hw₁_not_z : ¬ D.adj w₁ z := by
            intro hw₁z
            obtain ⟨_, z', hz'z, hz'w₁, hz'V2, hz'out⟩ := hdigon z w₁ hyw₁ hw₁z
            rw [hV2_eq] at hz'V2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'V2
            rcases hz'V2 with hz'eq | hz'eq
            · exact hz'z hz'eq
            · have hwr_w₁ : D.adj wr w₁ := hz'eq ▸ (hz'out w₁).mpr (Or.inr rfl)
              rcases (hwrout w₁).mp hwr_w₁ with h1 | h2
              · exact hw₁x_ne h1
              · exact hw₁y_ne h2
          have hw₁_deg3 : outDeg D w₁ = 3 := by
            have h1 := hdeg2 w₁; have h2 := hout_le3 w₁
            have h3 : outDeg D w₁ ≠ 2 := fun heq => hw₁_not_V2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            omega
          have hW3 : 3 ≤ W.card := by
            have hsub : outNeighbors D w₁ ⊆ (W.erase w₁) ∪ {x} := by
              intro u hu
              have hw₁u : D.adj w₁ u := mem_outNeighbors_iff.mp hu
              by_cases hux : u = x
              · simp [hux]
              · have huz : u ≠ z := fun h => hw₁_not_z (h ▸ hw₁u)
                have huw₁ : u ≠ w₁ := fun h => D.loopless w₁ (h ▸ hw₁u)
                refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huw₁, ?_⟩)
                rw [hWeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hux, huz]⟩
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [card_outNeighbors, Finset.card_erase_of_mem hw₁_W, Finset.card_singleton] at hc
            omega
          let w₂ : Fin n := (f ⟨1, by omega⟩).1
          have hw₂_W : w₂ ∈ W := (f ⟨1, by omega⟩).2
          have hw₂_ne_x : w₂ ≠ x := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₂_W)).2 (by simp [h])
          have hw₂_ne_z : w₂ ≠ z := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₂_W)).2 (by simp [h])
          have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          have hw₂_in : ∀ u : Fin n, D.adj u w₂ → u = x ∨ u = w₁ := by
            intro u huw₂
            by_cases huW : u ∈ W
            · right
              let j := f.symm ⟨u, huW⟩
              have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huW⟩)
              have hlt : j.val < 1 := hf j ⟨1, by omega⟩ (hfj.symm ▸ huw₂)
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
              rw [← hfj, hj0]
            · rw [hWeq] at huW
              have hxy_u : u = x ∨ u = z := by
                have := Finset.mem_sdiff.not.mp huW
                simp only [Finset.mem_univ, true_and, not_not, Finset.mem_insert,
                  Finset.mem_singleton] at this
                exact this
              rcases hxy_u with rfl | rfl
              · exact Or.inl rfl
              · rcases (hzout w₂).mp huw₂ with h1 | h2
                · exact (hw₂_ne_x h1).elim
                · exact (hw₂_ne_w₁ h2).elim
          have hx_w₂ : D.adj x w₂ := by
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₂)
            obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
              ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
            have hlen2 := dicycle_length_ge_two hc_ind.1
            have hsub : c.toFinset ⊆ {x, w₁} := fun u hu => by
              rcases hw₂_in u (hc_in u (List.mem_toFinset.mp hu)) with rfl | rfl <;> simp
            have heq : c.toFinset = {x, w₁} := Finset.eq_of_subset_of_card_le hsub (by
              rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1, Finset.card_pair hw₁x_ne.symm]; exact hlen2)
            exact hc_in x (List.mem_toFinset.mp (by rw [heq]; simp))
          have hx_out : ∀ u : Fin n, D.adj x u → u = z ∨ u = w₁ ∨ u = w₂ := by
            have hsub : ({z, w₁, w₂} : Finset (Fin n)) ⊆ outNeighbors D x := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              refine mem_outNeighbors_iff.mpr ?_
              rcases hu with rfl | rfl | rfl; exact hxy; exact hxw₁; exact hx_w₂
            have hcard3 : ({z, w₁, w₂} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hw₁y_ne.symm, hw₂_ne_z.symm]),
                  Finset.card_pair hw₂_ne_w₁.symm]
            have heq : ({z, w₁, w₂} : Finset (Fin n)) = outNeighbors D x :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, card_outNeighbors]; exact hout_le3 x)
            intro u hxu
            have hmem : u ∈ ({z, w₁, w₂} : Finset (Fin n)) := by
              rw [heq]; exact mem_outNeighbors_iff.mpr hxu
            simpa using hmem
          let w₃ : Fin n := (f ⟨2, by omega⟩).1
          have hw₃_W : w₃ ∈ W := (f ⟨2, by omega⟩).2
          have hw₃_ne_x : w₃ ≠ x := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₃_W)).2 (by simp [h])
          have hw₃_ne_z : w₃ ≠ z := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₃_W)).2 (by simp [h])
          have hw₃_ne_w₁ : w₃ ≠ w₁ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          have hw₃_ne_w₂ : w₃ ≠ w₂ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₃)
          obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
            ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
          refine acyclicOn_iff_no_dirCycle_in.mp hWacyc c hc_ind.1 fun u hu => ?_
          have huw₃ := hc_in u hu
          change u ∈ W; rw [hWeq]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huxz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at huxz
          rcases huxz with rfl | rfl
          · rcases hx_out w₃ huw₃ with h1 | h2 | h3
            · exact hw₃_ne_z h1
            · exact hw₃_ne_w₁ h2
            · exact hw₃_ne_w₂ h3
          · rcases (hzout w₃).mp huw₃ with h1 | h2
            · exact hw₃_ne_x h1
            · exact hw₃_ne_w₁ h2
        by_cases hw₁a : D.adj w₁ a
        · exact hcase1 a b hab hba ha_w₁_and_b_w₁.1 ha_w₁_and_b_w₁.2 hw₁_in hw₁a
            hwr_out hwr_a hwr_b rfl
        · by_cases hw₁b : D.adj w₁ b
          · exact hcase1 b a hba hab ha_w₁_and_b_w₁.2 ha_w₁_and_b_w₁.1
              (fun u hu => (hw₁_in u hu).symm) hw₁b
              (fun w => (hwr_out w).trans or_comm) hwr_b hwr_a
              (by simp only [W, Finset.pair_comm])
          · have hW3 : 3 ≤ W.card := by
              have hsub : outNeighbors D w₁ ⊆ W.erase w₁ := by
                intro u hu
                have hw₁u : D.adj w₁ u := mem_outNeighbors_iff.mp hu
                have hua : u ≠ a := fun h => hw₁a (h ▸ hw₁u)
                have hub : u ≠ b := fun h => hw₁b (h ▸ hw₁u)
                have huw₁ : u ≠ w₁ := fun h => D.loopless w₁ (h ▸ hw₁u)
                exact Finset.mem_erase.mpr ⟨huw₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hua, hub]⟩⟩
              have hc := Finset.card_le_card hsub
              rw [card_outNeighbors, Finset.card_erase_of_mem hw₁_W] at hc
              have := hdeg2 w₁; omega
            let w₂ : Fin n := (f ⟨1, by omega⟩).1
            have hw₂_W : w₂ ∈ W := (f ⟨1, by omega⟩).2
            have hw₂_ne_a : w₂ ≠ a := fun h => (Finset.mem_sdiff.mp hw₂_W).2 (by simp [h])
            have hw₂_ne_b : w₂ ≠ b := fun h => (Finset.mem_sdiff.mp hw₂_W).2 (by simp [h])
            have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            have hw₂_in : ∀ u : Fin n, D.adj u w₂ → u = a ∨ u = b ∨ u = w₁ := by
              intro u huw₂
              by_cases huW : u ∈ W
              · right; right
                let j := f.symm ⟨u, huW⟩
                have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huW⟩)
                have hlt : j.val < 1 := hf j ⟨1, by omega⟩ (hfj.symm ▸ huw₂)
                have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
                rw [← hfj, hj0]
              · have hab_u : u = a ∨ u = b := by
                  have := Finset.mem_sdiff.not.mp huW
                  simp only [Finset.mem_univ, true_and, not_not, Finset.mem_insert,
                    Finset.mem_singleton] at this
                  exact this
                rcases hab_u with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
            have hab_w₂ : D.adj a w₂ ∧ D.adj b w₂ := by
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₂)
              obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
                ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
              have hw₁_not_c : w₁ ∉ c := by
                intro hw₁c
                obtain ⟨v₁, hv₁c, hw₁v₁⟩ := dicycle_exists_succ hc_ind.1 hw₁c
                rcases hw₂_in v₁ (hc_in v₁ hv₁c) with rfl | rfl | rfl
                · exact hw₁a hw₁v₁
                · exact hw₁b hw₁v₁
                · exact D.loopless w₁ hw₁v₁
              have hlen2 := dicycle_length_ge_two hc_ind.1
              have hsub : c.toFinset ⊆ {a, b} := fun u hu => by
                have huc := List.mem_toFinset.mp hu
                rcases hw₂_in u (hc_in u huc) with rfl | rfl | rfl
                · simp
                · simp
                · exact (hw₁_not_c huc).elim
              have heq : c.toFinset = {a, b} := Finset.eq_of_subset_of_card_le hsub (by
                rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1, Finset.card_pair hab_ne]; exact hlen2)
              exact ⟨hc_in a (List.mem_toFinset.mp (by rw [heq]; simp)),
                     hc_in b (List.mem_toFinset.mp (by rw [heq]; simp))⟩
            have ha_out : ∀ u : Fin n, D.adj a u → u = b ∨ u = w₁ ∨ u = w₂ := by
              have hsub : ({b, w₁, w₂} : Finset (Fin n)) ⊆ outNeighbors D a := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                refine mem_outNeighbors_iff.mpr ?_
                rcases hu with rfl | rfl | rfl; exact hab; exact ha_w₁_and_b_w₁.1; exact hab_w₂.1
              have hcard3 : ({b, w₁, w₂} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hw₁_ne_b.symm, hw₂_ne_b.symm]),
                    Finset.card_pair hw₂_ne_w₁.symm]
              have heq : ({b, w₁, w₂} : Finset (Fin n)) = outNeighbors D a :=
                Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, card_outNeighbors]; exact hout_le3 a)
              intro u hau
              have : u ∈ ({b, w₁, w₂} : Finset (Fin n)) := by rw [heq]; exact mem_outNeighbors_iff.mpr hau
              simpa using this
            have hb_out : ∀ u : Fin n, D.adj b u → u = a ∨ u = w₁ ∨ u = w₂ := by
              have hsub : ({a, w₁, w₂} : Finset (Fin n)) ⊆ outNeighbors D b := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                refine mem_outNeighbors_iff.mpr ?_
                rcases hu with rfl | rfl | rfl; exact hba; exact ha_w₁_and_b_w₁.2; exact hab_w₂.2
              have hcard3 : ({a, w₁, w₂} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hw₁_ne_a.symm, hw₂_ne_a.symm]),
                    Finset.card_pair hw₂_ne_w₁.symm]
              have heq : ({a, w₁, w₂} : Finset (Fin n)) = outNeighbors D b :=
                Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, card_outNeighbors]; exact hout_le3 b)
              intro u hbu
              have : u ∈ ({a, w₁, w₂} : Finset (Fin n)) := by rw [heq]; exact mem_outNeighbors_iff.mpr hbu
              simpa using this
            let w₃ : Fin n := (f ⟨2, by omega⟩).1
            have hw₃_W : w₃ ∈ W := (f ⟨2, by omega⟩).2
            have hw₃_ne_a : w₃ ≠ a := fun h => (Finset.mem_sdiff.mp hw₃_W).2 (by simp [h])
            have hw₃_ne_b : w₃ ≠ b := fun h => (Finset.mem_sdiff.mp hw₃_W).2 (by simp [h])
            have hw₃_ne_w₁ : w₃ ≠ w₁ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            have hw₃_ne_w₂ : w₃ ≠ w₂ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₃)
            obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
              ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
            refine acyclicOn_iff_no_dirCycle_in.mp hWacyc c hc_ind.1 fun u hu => ?_
            have huw₃ := hc_in u hu
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huab => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at huab
            rcases huab with rfl | rfl
            · rcases ha_out w₃ huw₃ with h1 | h2 | h3
              · exact hw₃_ne_b h1
              · exact hw₃_ne_w₁ h2
              · exact hw₃_ne_w₂ h3
            · rcases hb_out w₃ huw₃ with h1 | h2 | h3
              · exact hw₃_ne_a h1
              · exact hw₃_ne_w₁ h2
              · exact hw₃_ne_w₂ h3
      -- Step 7: Orientation + arc domination force `inDeg D v ≥ 3` everywhere, hence `|V₂| = 0`.
      have hin3 : ∀ v : Fin n, 3 ≤ inDeg D v := by
        intro v
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 v)
        obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
          ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
        have hlen3 := oriented_dicycle_length_ge_three hori hc_ind.1
        have hsub : c.toFinset ⊆ inNeighbors D v := fun u hu =>
          mem_inNeighbors_iff.mpr (hc_in u (List.mem_toFinset.mp hu))
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1, card_inNeighbors] at hc
        omega
      have hall3 : ∀ v : Fin n, 3 ≤ outDeg D v := by
        have hsum_in : 3 * n ≤ ∑ v : Fin n, inDeg D v := by
          calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
            _ ≤ ∑ v : Fin n, inDeg D v := Finset.sum_le_sum fun v _ => hin3 v
        have hsum_out : ∑ v : Fin n, outDeg D v + V₂.card = 3 * n := by
          have h1 : ∀ v : Fin n, outDeg D v + (if v ∈ V₂ then 1 else 0) = 3 := fun v => by
            by_cases hv : v ∈ V₂
            · simp only [hv, ↓reduceIte]
              have h2 := (Finset.mem_filter.mp hv).2; omega
            · simp only [hv, ↓reduceIte]
              have h1 := hdeg2 v; have h2 := hout_le3 v
              have hne2 : outDeg D v ≠ 2 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
              omega
          have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => h1 v
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Nat.cast_id] at hsum
          simpa [mul_comm] using hsum
        have heq_sum : ∑ v : Fin n, inDeg D v = ∑ v : Fin n, outDeg D v := by
          rw [sum_inDeg_eq_arcFinset_card, sum_outDeg_eq_arcFinset_card]
        have hV2_zero : V₂.card = 0 := by omega
        intro v
        have hv_not : v ∉ V₂ := fun hv => by
          have hpos : 0 < V₂.card := Finset.card_pos.mpr ⟨v, hv⟩; omega
        have h1 := hdeg2 v
        have hne2 : outDeg D v ≠ 2 := fun h => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        omega
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact hno2 (hasDisjointDirCycles_two_of_minOutDeg_ge_three D hall3)

/-- **Two-Exception Two-Cycle Packing Theorem:**
Every finite nonempty loopless digraph (digons allowed) with minimum out-degree at least `2`
and at most two vertices of out-degree `2` contains two pairwise vertex-disjoint directed cycles. -/
theorem hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions
    [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg2 : ∀ v : V, 2 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 2).card ≤ 2) :
    HasDisjointDirCycles D 2 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i : Fin (Fintype.card V), outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun w hw => ?_
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
  have hdeg' : ∀ i : Fin (Fintype.card V), 2 ≤ outDeg D' i := fun i => by
    rw [hout_eq i]; exact hdeg2 (e i)
  have hexc' : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 2).card ≤ 2 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 2).card =
        (Finset.univ.filter fun v : V => outDeg D v = 2).card := by
      refine Finset.card_bij (fun i _ => e i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩,
          e.apply_symm_apply v⟩)
    rw [hbij]; exact hexc
  exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions_fin
      (Fintype.card V) Fintype.card_pos (arcFinset D').card D' rfl hdeg' hexc')

end TwoExceptionTwoCycles

/-! ## Section 3: Unconditional `k = 2` In-Cycle Intercyclic Packing Theorem -/

section MainTheorem

variable {V : Type*}

/-- **Exact In-Cycle & Source-Predecessor Identity in `K_{2, 2}`-Free Intercyclic Orientations:**
In a finite oriented intercyclic digraph with `δ⁻ ≥ 2` and no `K_{2, 2}`, if `w` has `outDeg D w ≥ 2`
and `HasInCycle D w`, then:
1. `inNeighbors D w` is the exact vertex set of an induced directed cycle `C_w` of length `≥ 3`
   (so `inDeg D w ≥ 3` and every `u ∈ inNeighbors D w` has a unique successor and predecessor in
   `inNeighbors D w`).
2. `R_w := Finset.univ \ inNeighbors D w` is acyclic with unique source `w`.
3. There exist `a ∈ outNeighbors D w` and `cStar ∈ inNeighbors D w` such that
   `inNeighbors D a = {w, cStar}` (hence `inDeg D a = 2`). -/
lemma inNeighbors_eq_induced_cycle_of_k22_free [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdeg_in : ∀ v : V, 2 ≤ inDeg D v)
    (hnu : ¬ HasDisjointDirCycles D 2) (hnok22 : ¬ HasDirBiclique D 2 2)
    {w : V} (hw_out : 1 ≤ outDeg D w) (hw_inc : HasInCycle D w) :
    (∃ C : List V, IsInducedDirCycle D C ∧ 3 ≤ C.length ∧ C.toFinset = inNeighbors D w) ∧
    AcyclicOn D (Finset.univ \ inNeighbors D w) ∧
    (∃ a cStar : V, D.adj w a ∧ D.adj cStar w ∧ D.adj cStar a ∧
      inNeighbors D a = {w, cStar} ∧ inDeg D a = 2) := by
  obtain ⟨c₀, hc₀, hc₀_in⟩ := hasInCycle_iff_exists_dirCycle_in.mp hw_inc
  obtain ⟨C, hC_ind, hC_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
  have hC_in : ∀ v ∈ C, D.adj v w := fun v hv => hc₀_in v (hC_sub v hv)
  have hC_len3 : 3 ≤ C.length := oriented_dicycle_length_ge_three hori hC_ind.1
  let R : Finset V := Finset.univ \ C.toFinset
  have hR_acyc : AcyclicOn D R := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    refine hnu (hasDisjointDirCycles_two_of_pair hC_ind.1 hc fun v hv1 hv2 => ?_)
    exact (Finset.mem_sdiff.mp (hcR v hv2)).2 (List.mem_toFinset.mpr hv1)
  have hw_R : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwC =>
    D.loopless w (hC_in w (List.mem_toFinset.mp hwC))⟩
  -- Every `x ∈ R \ {w}` has `|I(x) ∩ C| ≤ 1`, hence at least one in-neighbor in `R`.
  have hx_in_R : ∀ x ∈ R, x ≠ w → ∃ u ∈ R, D.adj u x := by
    intro x hxR hxw
    have hle1 : (inNeighbors D x ∩ C.toFinset).card ≤ 1 := by
      have hsub : inNeighbors D x ∩ C.toFinset ⊆ inNeighbors D x ∩ inNeighbors D w :=
        Finset.inter_subset_inter_left fun u hu =>
          mem_inNeighbors_iff.mpr (hC_in u (List.mem_toFinset.mp hu))
      exact (Finset.card_le_card hsub).trans (card_inter_inNeighbors_le_one_of_no_K22 hnok22 hxw)
    have hsub : inNeighbors D x ⊆ (R.filter fun u => D.adj u x) ∪ (inNeighbors D x ∩ C.toFinset) := by
      intro u hu
      have hux : D.adj u x := mem_inNeighbors_iff.mp hu
      by_cases huC : u ∈ C.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, huC⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huC⟩, hux⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_inNeighbors] at hc
    have hpos : 0 < (R.filter fun u => D.adj u x).card := by have := hdeg_in x; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  -- No vertex `u ∈ R` can point to `w` (else `D[R]` has a cycle since `w` is the unique source of `R`).
  have hno_R_to_w : ∀ u ∈ R, ¬ D.adj u w := by
    intro u huR huw
    -- Every `x ∈ R` has an in-neighbor in `R` (for `x = w` it is `u`, for `x ≠ w` it is `hx_in_R`).
    have hmin_in : ∀ x : {v : V // v ∈ R}, ∃ y : {v : V // v ∈ R}, (D.induce R).adj y x := by
      intro x
      by_cases hxw : x.1 = w
      · exact ⟨⟨u, huR⟩, by change D.adj u x.1; rw [hxw]; exact huw⟩
      · obtain ⟨y, hyR, hyx⟩ := hx_in_R x.1 x.2 hxw
        exact ⟨⟨y, hyR⟩, hyx⟩
    have : Nonempty {v : V // v ∈ R} := ⟨⟨w, hw_R⟩⟩
    obtain ⟨c, hc⟩ := exists_dirCycle_of_minInDeg_pos (D.induce R) hmin_in
    exact hR_acyc c hc
  have hC_eq_in : C.toFinset = inNeighbors D w := by
    ext u
    constructor
    · intro hu; exact mem_inNeighbors_iff.mpr (hC_in u (List.mem_toFinset.mp hu))
    · intro hu
      by_contra huC
      exact hno_R_to_w u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huC⟩) (mem_inNeighbors_iff.mp hu)
  -- `R \ {w}` is nonempty since `outNeighbors D w ⊆ R \ {w}` by orientation.
  let R' : Finset V := R.erase w
  have hR'_ne : R'.Nonempty := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hw_out
    have hwz : D.adj w z := (Finset.mem_filter.mp hz).2
    refine ⟨z, Finset.mem_erase.mpr ⟨fun h => D.loopless w (h ▸ hwz),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzC =>
        hori w z hwz (hC_in z (List.mem_toFinset.mp hzC))⟩⟩⟩
  have hR'_acyc : AcyclicOn D R' := acyclicOn_subset (Finset.erase_subset w R) hR_acyc
  obtain ⟨a, haR', hasrc⟩ := exists_source_on hR'_acyc hR'_ne
  have haR : a ∈ R := Finset.mem_of_mem_erase haR'
  have haw : a ≠ w := (Finset.mem_erase.mp haR').1
  obtain ⟨u, huR, hua⟩ := hx_in_R a haR haw
  have huw : u = w := by
    by_contra hne
    exact hasrc u (Finset.mem_erase.mpr ⟨hne, huR⟩) hua
  have hwa : D.adj w a := huw ▸ hua
  -- `inNeighbors D a ⊆ {w} ∪ C.toFinset`, and `|I(a) ∩ C| ≤ 1`, while `inDeg D a ≥ 2`.
  have hsub_a : inNeighbors D a ⊆ insert w (inNeighbors D a ∩ C.toFinset) := by
    intro z hz
    have hza : D.adj z a := mem_inNeighbors_iff.mp hz
    by_cases hzC : z ∈ C.toFinset
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzC⟩)
    · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩
      by_cases hzw : z = w
      · rw [hzw]; exact Finset.mem_insert_self w _
      · exact False.elim (hasrc z (Finset.mem_erase.mpr ⟨hzw, hzR⟩) hza)
  have hle1_a : (inNeighbors D a ∩ C.toFinset).card ≤ 1 := by
    rw [hC_eq_in]
    exact card_inter_inNeighbors_le_one_of_no_K22 hnok22 haw
  have hcard_inter : (inNeighbors D a ∩ C.toFinset).card = 1 := by
    have hc := (Finset.card_le_card hsub_a).trans (Finset.card_insert_le _ _)
    rw [card_inNeighbors] at hc
    have := hdeg_in a; omega
  obtain ⟨cStar, hcStar_eq⟩ := Finset.card_eq_one.mp hcard_inter
  have hcStar_mem : cStar ∈ inNeighbors D a ∩ C.toFinset := by rw [hcStar_eq]; exact Finset.mem_singleton_self _
  have hcStar_a : D.adj cStar a := mem_inNeighbors_iff.mp (Finset.mem_inter.mp hcStar_mem).1
  have hcStar_w : D.adj cStar w := hC_in cStar (List.mem_toFinset.mp (Finset.mem_inter.mp hcStar_mem).2)
  have hw_ne_cStar : w ≠ cStar := fun h => D.loopless w (h ▸ hcStar_w)
  have hIa_eq : inNeighbors D a = {w, cStar} := by
    refine Finset.eq_of_subset_of_card_le (by rw [← hcStar_eq]; exact hsub_a) ?_
    rw [Finset.card_pair hw_ne_cStar, card_inNeighbors]; exact hdeg_in a
  have hIa_deg : inDeg D a = 2 := by
    rw [← card_inNeighbors, hIa_eq, Finset.card_pair hw_ne_cStar]
  refine ⟨⟨C, hC_ind, hC_len3, hC_eq_in⟩, by rwa [← hC_eq_in],
    ⟨a, cStar, hwa, hcStar_w, hcStar_a, hIa_eq, hIa_deg⟩⟩

private lemma two_disjoint_cycles_of_pureInCycle_minOutDeg_two_fin :
    ∀ (n : ℕ), 0 < n → ∀ (D : Digraph (Fin n)),
      (∀ v : Fin n, 2 ≤ outDeg D v) → PureInCycleAtDeg D 2 → HasDisjointDirCycles D 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn D hdeg hpure
    by_contra hnu
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    -- Helper: invoke strong induction `ih` on any strictly smaller subtype `{v // v ∈ S}`.
    have hrec_card : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (D' : Digraph W),
        Fintype.card W < n → (∀ v : W, 2 ≤ outDeg D' v) → PureInCycleAtDeg D' 2 →
        HasDisjointDirCycles D' 2 := by
      intro W _ _ _ D' hlt hdeg' hpure'
      let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      let D'' := D'.comap e
      have hout_eq : ∀ i, outDeg D'' i = outDeg D' (e i) := fun i => by
        refine Finset.card_bij (fun j _ => e j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => e.injective h) fun w hw => ?_
        refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
        simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
      have hdeg'' : ∀ i, 2 ≤ outDeg D'' i := fun i => by rw [hout_eq i]; exact hdeg' (e i)
      have hpure'' : PureInCycleAtDeg D'' 2 := by
        intro i hi2
        rw [hout_eq i] at hi2
        obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure' (e i) hi2)
        have hwalk_map : ∀ l : List W, IsDirWalk D' l → IsDirWalk D'' (l.map e.symm) := by
          intro l; induction l with
          | nil => intro _; trivial
          | cons a t ih_l =>
            cases t with
            | nil => intro _; trivial
            | cons b s =>
              intro hw
              refine ⟨?_, ih_l hw.2⟩
              change D'.adj (e (e.symm a)) (e (e.symm b))
              simpa using hw.1
        rcases hc with ⟨hcne, hcnd, hcw, hccl⟩
        have hc'' : IsDirCycle D'' (c.map e.symm) := by
          refine ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hcnd.map e.symm.injective,
            hwalk_map c hcw, ?_⟩
          rw [List.getLast_map, List.head_map]
          change D'.adj (e (e.symm _)) (e (e.symm _))
          simpa using hccl
        refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c.map e.symm, hc'', fun j hj => ?_⟩
        rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩
        change D'.adj (e (e.symm u)) (e i) ∧ ¬ D'.adj (e i) (e (e.symm u))
        simpa using hcin u hu
      exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
        (ih (Fintype.card W) hlt Fintype.card_pos D'' hdeg'' hpure'')
    -- Step 1: Zero digons (`IsOriented D`).
    have hori : IsOriented D := isOriented_of_pureInCycle_degTwo_intercyclic hdeg hpure hnu
    have hinc : InCycleAtDeg D 2 := inCycleAtDeg_of_pureInCycleAtDeg hpure
    have hcard5 : 5 ≤ n := by
      have := oriented_card_ge_of_minOutDeg hori hdeg
      rwa [Fintype.card_fin] at this
    -- Step 2: Strongly connected (via sink-SCC reduction + minimality of `n`).
    have hsc : D.IsStronglyConnected := by
      obtain ⟨u₀, hclosed⟩ := exists_sink_scc D
      let S := scc D u₀
      obtain ⟨hscS, hdegS, hpureS, hnuS, _⟩ :=
        sink_scc_intercyclic_pureInCycle_reduction hdeg hpure hnu hclosed
      have hSne : Nonempty {v : Fin n // v ∈ S} := ⟨⟨u₀, mem_scc_self D u₀⟩⟩
      have hScard_ge : n ≤ S.card := by
        by_contra hlt
        have hcard_sub : Fintype.card {v : Fin n // v ∈ S} < n := by rw [Fintype.card_coe]; omega
        exact hnuS (hrec_card {v : Fin n // v ∈ S} (D.induce S) hcard_sub hdegS hpureS)
      have hSuniv : S = Finset.univ :=
        Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact le_antisymm (by
          simpa using Finset.card_le_univ S) hScard_ge)
      intro u v
      have hu : u ∈ S := hSuniv ▸ Finset.mem_univ u
      have hv : v ∈ S := hSuniv ▸ Finset.mem_univ v
      exact (mem_scc_iff.mp hu).2.trans (mem_scc_iff.mp hv).1
    -- Step 3 & 4: `δ⁻(D) ≥ 2` via `minInDeg_ge_two_of_min_intercyclic_inCycle`.
    have hdeg_in : ∀ v : Fin n, 2 ≤ inDeg D v := by
      refine minInDeg_ge_two_of_min_intercyclic_inCycle hori hsc hdeg hinc hnu
        fun x D' hori' hdeg' hinc' => ?_
      have hcard_sub : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
        have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
          simpa [Fintype.card_subtype_compl] using
            (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
        rw [Fintype.card_fin] at h1; omega
      have : Nonempty {v : Fin n // v ≠ x} :=
        Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {v : Fin n // v ≠ x})
      exact hrec_card {v : Fin n // v ≠ x} D' (by omega) hdeg'
        (pureInCycleAtDeg_of_isOriented_inCycleAtDeg hori' hinc')
    -- Step 5 & 6: `2`-strong and `K_{2, 2}`-free.
    have hstrong2 : IsKStrong D 2 := two_strong_of_min_intercyclic_inCycle hori hdeg hdeg_in hnu
    have hnok22 : ¬ HasDirBiclique D 2 2 := no_dirBiclique_two_two_of_intercyclic hstrong2 hnu
    -- Helper: invoke `ih` on `contractArcOutPruned D x y` to derive `False`.
    have hcontra_out : ∀ {x y : Fin n}, D.adj x y →
        (∀ u : {v : Fin n // v ≠ x}, 2 ≤ outDeg (contractArcOutPruned D x y) u) →
        PureInCycleAtDeg (contractArcOutPruned D x y) 2 → False := by
      intro x y hxy hdeg' hpure'
      have hcard_sub : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
        have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
          simpa [Fintype.card_subtype_compl] using
            (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
        rw [Fintype.card_fin] at h1; omega
      have : Nonempty {v : Fin n // v ≠ x} :=
        Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {v : Fin n // v ≠ x})
      exact hnu (hasDisjointDirCycles_of_contractArcOutPruned hxy
        (hrec_card {v : Fin n // v ≠ x} (contractArcOutPruned D x y) (by omega) hdeg' hpure'))
    -- Partition vertices into `V₂ = {w | outDeg D w = 2}` and `V₃ = {v | 3 ≤ outDeg D v}`.
    let V₂ : Finset (Fin n) := Finset.univ.filter fun v => outDeg D v = 2
    let V₃ : Finset (Fin n) := Finset.univ.filter fun v => 3 ≤ outDeg D v
    have hV2_card3 : 3 ≤ V₂.card := by
      by_contra hlt3
      exact hnu (hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions D hdeg
        (by change V₂.card ≤ 2; omega))
    have hV2_mem : ∀ v, v ∈ V₂ ↔ outDeg D v = 2 := fun v => by simp [V₂]
    have hV3_mem : ∀ v, v ∈ V₃ ↔ 3 ≤ outDeg D v := fun v => by simp [V₃]
    have hV2_or_V3 : ∀ v : Fin n, v ∈ V₂ ∨ v ∈ V₃ := fun v => by
      have := hdeg v; simp [V₂, V₃]; omega
    -- Step 7: Exact in-cycle structure for every `w ∈ V₂`.
    have hCw_struct : ∀ w ∈ V₂,
        (∃ C : List (Fin n), IsInducedDirCycle D C ∧ 3 ≤ C.length ∧ C.toFinset = inNeighbors D w) ∧
        AcyclicOn D (Finset.univ \ inNeighbors D w) ∧
        (∃ a cStar : Fin n, D.adj w a ∧ D.adj cStar w ∧ D.adj cStar a ∧
          inNeighbors D a = {w, cStar} ∧ inDeg D a = 2) := fun w hw =>
      inNeighbors_eq_induced_cycle_of_k22_free hori hdeg_in hnu hnok22
        (by have := (hV2_mem w).mp hw; omega) (hinc w ((hV2_mem w).mp hw))
    have hV2_inDeg3 : ∀ w ∈ V₂, 3 ≤ inDeg D w := fun w hw => by
      obtain ⟨⟨C, hC_ind, hlen3, hCeq⟩, _, _⟩ := hCw_struct w hw
      rw [← card_inNeighbors, ← hCeq, List.toFinset_card_of_nodup hC_ind.1.choose_spec.1]
      exact hlen3
    have hCw_succ : ∀ w ∈ V₂, ∀ u : Fin n, D.adj u w →
        ∃ v : Fin n, D.adj v w ∧ D.adj u v ∧ ∀ z : Fin n, D.adj z w → D.adj u z → z = v := by
      intro w hw u huw
      obtain ⟨⟨C, hC_ind, _, hCeq⟩, _, _⟩ := hCw_struct w hw
      have huC : u ∈ C := List.mem_toFinset.mp (hCeq.symm ▸ mem_inNeighbors_iff.mpr huw)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
      let v := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
      refine ⟨v, mem_inNeighbors_iff.mp (hCeq ▸ List.mem_toFinset.mpr (List.getElem_mem _)),
        dicycle_adj_succ hC_ind.1 i hi, fun z hzw huz => ?_⟩
      have hzC : z ∈ C := List.mem_toFinset.mp (hCeq.symm ▸ mem_inNeighbors_iff.mpr hzw)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzC
      have hj_eq := hC_ind.2 i j hi hj huz
      simp only [v, hj_eq]
    have hCw_pred : ∀ w ∈ V₂, ∀ u : Fin n, D.adj u w → ∃ p : Fin n, D.adj p w ∧ D.adj p u := by
      intro w hw u huw
      obtain ⟨⟨C, hC_ind, _, hCeq⟩, _, _⟩ := hCw_struct w hw
      have huC : u ∈ C := List.mem_toFinset.mp (hCeq.symm ▸ mem_inNeighbors_iff.mpr huw)
      obtain ⟨p, hpC, hpu⟩ := dicycle_exists_pred hC_ind.1 huC
      exact ⟨p, mem_inNeighbors_iff.mp (hCeq ▸ List.mem_toFinset.mpr hpC), hpu⟩
    have hCw_inter_nonempty : ∀ w₁ ∈ V₂, ∀ w₂ ∈ V₂, (inNeighbors D w₁ ∩ inNeighbors D w₂).Nonempty := by
      intro w₁ hw₁ w₂ hw₂
      obtain ⟨⟨C₁, hC₁, _, hC₁eq⟩, _, _⟩ := hCw_struct w₁ hw₁
      obtain ⟨⟨C₂, hC₂, _, hC₂eq⟩, _, _⟩ := hCw_struct w₂ hw₂
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hnu (hasDisjointDirCycles_two_of_pair hC₁.1 hC₂.1 fun v hv1 hv2 => ?_)
      have hv_int : v ∈ inNeighbors D w₁ ∩ inNeighbors D w₂ :=
        Finset.mem_inter.mpr ⟨hC₁eq ▸ List.mem_toFinset.mpr hv1, hC₂eq ▸ List.mem_toFinset.mpr hv2⟩
      rw [hempty] at hv_int; exact Finset.notMem_empty v hv_int
    -- Step 8 (Miracle 1): For `w ∈ V₂` with `outNeighbors D w = {a, b}`, if `b ∈ V₂` then `a → b`
    -- and `a ∈ V₃`; hence every `w ∈ V₂` has at most one out-neighbor in `V₂`.
    have hmiracle1 : ∀ w ∈ V₂, ∀ a b : Fin n, a ≠ b → outNeighbors D w = {a, b} →
        b ∈ V₂ → D.adj a b ∧ a ∈ V₃ := by
      intro w hw a b hab hout hbV2
      have hwb : D.adj w b := mem_outNeighbors_iff.mp (by rw [hout]; simp)
      obtain ⟨x, hxb, hwx, _⟩ := hCw_succ b hbV2 w hwb
      have hx_out : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hout]; exact mem_outNeighbors_iff.mpr hwx
      have hxb_ne : x ≠ b := fun h => D.loopless b (h ▸ hxb)
      have hxa : x = a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_out
        exact hx_out.resolve_right hxb_ne
      subst x
      have haV3 : a ∈ V₃ := by
        rcases hV2_or_V3 a with haV2 | haV3
        · have hwa : D.adj w a := mem_outNeighbors_iff.mp (by rw [hout]; simp)
          obtain ⟨y, hya, hwy, _⟩ := hCw_succ a haV2 w hwa
          have hy_out : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hout]; exact mem_outNeighbors_iff.mpr hwy
          have hya_ne : y ≠ a := fun h => D.loopless a (h ▸ hya)
          have hyb : y = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_out
            exact hy_out.resolve_left hya_ne
          exact False.elim (hori a b hxb (hyb ▸ hya))
        · exact haV3
      exact ⟨hxb, haV3⟩
    -- Helper: every `w ∈ V₂` has `outNeighbors D w = {a, b}` for some `a ≠ b`.
    have hout_pair_V2 : ∀ w ∈ V₂, ∀ a : Fin n, D.adj w a →
        ∃ b : Fin n, a ≠ b ∧ outNeighbors D w = {a, b} := by
      intro w hw a hwa
      have hcard2 : (outNeighbors D w).card = 2 := (hV2_mem w).mp hw
      have ha_mem : a ∈ outNeighbors D w := mem_outNeighbors_iff.mpr hwa
      have herase : ((outNeighbors D w).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem ha_mem, hcard2]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp herase
      have hb_mem : b ∈ (outNeighbors D w).erase a := by rw [hb_eq]; exact Finset.mem_singleton_self b
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      refine ⟨b, hba.symm, ?_⟩
      ext z
      by_cases hza : z = a
      · subst hza; simp [ha_mem]
      · have h1 : z ∈ (outNeighbors D w).erase a ↔ z ∈ ({b} : Finset (Fin n)) := by rw [hb_eq]
        simpa [Finset.mem_erase, hza] using h1
    -- Helper: `outDeg` computation in `contractArcOutPruned D x y` (assuming `IsOriented D`).
    have hout_contract : ∀ {x y : Fin n} (hxy : D.adj x y) (u : {v : Fin n // v ≠ x}),
        (¬ (D.adj u.1 x ∧ D.adj u.1 y) → outDeg (contractArcOutPruned D x y) u = outDeg D u.1) ∧
        (D.adj u.1 x ∧ D.adj u.1 y → outDeg (contractArcOutPruned D x y) u = outDeg D u.1 - 1) := by
      intro x y hxy u
      have hyx : ¬ D.adj y x := fun h => hori x y hxy h
      have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
      let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
      constructor
      · intro hnotboth
        by_cases huy : u.1 = y
        · refine Finset.card_bij (fun b _ => b.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro b hb
            have h1 := (Finset.mem_filter.mp hb).2.2
            simp only [huy, ↓reduceIte] at h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy.symm ▸ h1⟩
          · intro w hw
            have hyw : D.adj y w := huy ▸ (Finset.mem_filter.mp hw).2
            have hwx : w ≠ x := fun h => hyx (h ▸ hyw)
            have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
            refine ⟨⟨w, hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => hwy (huy ▸ congrArg Subtype.val h).symm, ?_⟩, rfl⟩
            simp only [huy, ↓reduceIte]; exact hyw
        · refine Finset.card_bij (fun b _ => if b.1 = y ∧ D.adj u.1 x then x else b.1) ?_ ?_ ?_
          · intro b hb
            have h2 := (Finset.mem_filter.mp hb).2.2
            by_cases hby : b.1 = y
            · simp only [huy, hby, ↓reduceIte] at h2 ⊢
              by_cases hux : D.adj u.1 x
              · simp only [hux, and_self, ↓reduceIte]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
              · simp only [hux, and_false, ↓reduceIte]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby ▸ h2.resolve_right hux⟩
            · simp only [huy, hby, false_and, ↓reduceIte] at h2 ⊢
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            split_ifs at heq with h1 h2
            · exact Subtype.ext (h1.1.trans h2.1.symm)
            · exact (b₂.2 heq.symm).elim
            · exact (b₁.2 heq).elim
            · exact Subtype.ext heq
          · intro w hw
            have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
            by_cases hwx : w = x
            · subst hwx
              refine ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => huy (congrArg Subtype.val h), ?_⟩, ?_⟩
              · simp only [huy, y', ↓reduceIte]; exact Or.inr huw
              · simp [y', huw]
            · refine ⟨⟨w, hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => D.loopless u.1 (congrArg Subtype.val h ▸ huw), ?_⟩, ?_⟩
              · by_cases hwy : w = y
                · simp only [huy, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ huw)
                · simp only [huy, hwy, ↓reduceIte]; exact huw
              · have hnot : ¬ (w = y ∧ D.adj u.1 x) := fun ⟨hwy, hux⟩ => hnotboth ⟨hux, hwy ▸ huw⟩
                simp [hnot]
      · rintro ⟨hux, huy_adj⟩
        have huy : u.1 ≠ y := fun h => D.loopless y (h ▸ huy_adj)
        have hbij : outDeg (contractArcOutPruned D x y) u = ((outNeighbors D u.1).erase x).card := by
          refine Finset.card_bij (fun b _ => b.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro b hb
            have h2 := (Finset.mem_filter.mp hb).2.2
            refine Finset.mem_erase.mpr ⟨b.2, mem_outNeighbors_iff.mpr ?_⟩
            by_cases hby : b.1 = y
            · exact hby.symm ▸ huy_adj
            · simp only [huy, hby, ↓reduceIte] at h2; exact h2
          · intro w hw
            have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
            have huw : D.adj u.1 w := mem_outNeighbors_iff.mp (Finset.mem_erase.mp hw).2
            refine ⟨⟨w, hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => D.loopless u.1 (congrArg Subtype.val h ▸ huw), ?_⟩, rfl⟩
            by_cases hwy : w = y
            · simp only [huy, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ huw)
            · simp only [huy, hwy, ↓reduceIte]; exact huw
        rw [hbij, Finset.card_erase_of_mem (mem_outNeighbors_iff.mpr hux), card_outNeighbors]
    -- Helper: lift a cycle `c` avoiding `x` into `contractArcOutPruned D x y`.
    have hlift_avoid_out : ∀ {x y : Fin n} (c : List (Fin n)), IsDirCycle D c → x ∉ c →
        ∃ c' : List {v : Fin n // v ≠ x},
          IsDirCycle (contractArcOutPruned D x y) c' ∧ c'.map Subtype.val = c := by
      intro x y c hc hxc
      let liftL : ∀ (l : List (Fin n)), (∀ u ∈ l, u ≠ x) → List {v : Fin n // v ≠ x} :=
        fun l hl => l.pmap Subtype.mk hl
      have hlift_map : ∀ (l : List (Fin n)) (hl : ∀ u ∈ l, u ≠ x),
          (liftL l hl).map Subtype.val = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a t ih_l => intro hl; exact congrArg (a :: ·) (ih_l fun u hu => hl u (List.mem_cons_of_mem a hu))
      have hadj' : ∀ a b : {v : Fin n // v ≠ x}, D.adj a.1 b.1 →
          (contractArcOutPruned D x y).adj a b := by
        intro a b hab
        refine ⟨fun h => D.loopless a.1 (congrArg Subtype.val h ▸ hab), ?_⟩
        by_cases hay : a.1 = y
        · simp only [hay, ↓reduceIte]; exact hay ▸ hab
        · by_cases hby : b.1 = y
          · simp only [hay, hby, ↓reduceIte]; exact Or.inl (hby ▸ hab)
          · simp only [hay, hby, ↓reduceIte]; exact hab
      have hwalk' : ∀ (l : List (Fin n)) (hl : ∀ u ∈ l, u ≠ x),
          IsDirWalk D l → IsDirWalk (contractArcOutPruned D x y) (liftL l hl) := by
        intro l; induction l with
        | nil => intro _ _; trivial
        | cons a t ih_l =>
          cases t with
          | nil => intro _ _; trivial
          | cons b s =>
            intro hl hw
            exact ⟨hadj' _ _ hw.1, ih_l (fun u hu => hl u (List.mem_cons_of_mem a hu)) hw.2⟩
      have hne_x : ∀ u ∈ c, u ≠ x := fun u hu h => hxc (h ▸ hu)
      let c' := liftL c hne_x
      have hc'_map : c'.map Subtype.val = c := hlift_map c hne_x
      rcases hc with ⟨hcne, hcnd, hcw, hccl⟩
      have hc'_ne : c' ≠ [] := by intro h; rw [h, List.map_nil] at hc'_map; exact hcne hc'_map.symm
      have hc'_nd : c'.Nodup := List.Nodup.of_map Subtype.val (hc'_map.symm ▸ hcnd)
      have hlast' : (c'.getLast hc'_ne).1 = c.getLast hcne := by
        have h1 := List.getLast_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact hcne)
        exact h1.symm.trans (by congr 1)
      have hhead' : (c'.head hc'_ne).1 = c.head hcne := by
        have h1 := List.head_map (f := Subtype.val) (l := c') (by rw [hc'_map]; exact hcne)
        exact h1.symm.trans (by congr 1)
      exact ⟨c', ⟨hc'_ne, hc'_nd, hwalk' c hne_x hcw, hadj' _ _ (by rw [hlast', hhead']; exact hccl)⟩,
        hc'_map⟩
    -- Dichotomy: since `¬ HasDisjointDirCycles D 2`, at least one of `V₃`, `V₂` is acyclic.
    have hdich : AcyclicOn D V₃ ∨ AcyclicOn D V₂ := by
      by_contra hboth; push Not at hboth
      simp only [acyclicOn_iff_no_dirCycle_in] at hboth
      push Not at hboth
      obtain ⟨⟨c₃, hc₃, hc₃V3⟩, ⟨c₂, hc₂, hc₂V2⟩⟩ := hboth
      refine hnu (hasDisjointDirCycles_two_of_pair hc₃ hc₂ fun v hv3 hv2 => ?_)
      have h3 := (hV3_mem v).mp (hc₃V3 v hv3)
      have h2 := (hV2_mem v).mp (hc₂V2 v hv2)
      omega
    rcases hdich with hV3_acyc | hV2_acyc
    · -- **CASE 1: `V₃` is acyclic.**
      have hV3_ne : V₃.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hallV2 : ∀ v : Fin n, v ∈ V₂ := fun v =>
          (hV2_or_V3 v).resolve_right (by rw [hempty]; exact Finset.notMem_empty v)
        have hsum_out : ∑ v : Fin n, outDeg D v = 2 * n := by
          calc ∑ v : Fin n, outDeg D v = ∑ _v : Fin n, 2 :=
                Finset.sum_congr rfl fun v _ => (hV2_mem v).mp (hallV2 v)
            _ = 2 * n := by simp [mul_comm]
        have hsum_in : 3 * n ≤ ∑ v : Fin n, inDeg D v := by
          calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
            _ ≤ ∑ v : Fin n, inDeg D v := Finset.sum_le_sum fun v _ => hV2_inDeg3 v (hallV2 v)
        have heq_sum : ∑ v : Fin n, inDeg D v = ∑ v : Fin n, outDeg D v := by
          rw [sum_inDeg_eq_arcFinset_card, sum_outDeg_eq_arcFinset_card]
        omega
      obtain ⟨sStar, hsStar_V3, hsStar_sink⟩ := exists_sink_on hV3_acyc hV3_ne
      have hsStar_out_V2 : ∀ w ∈ outNeighbors D sStar, w ∈ V₂ := fun w hw =>
        (hV2_or_V3 w).resolve_right fun hw3 => hsStar_sink w hw3 (mem_outNeighbors_iff.mp hw)
      have hOs_ne : (outNeighbors D sStar).Nonempty :=
        Finset.card_pos.mp (by rw [card_outNeighbors]; have := (hV3_mem sStar).mp hsStar_V3; omega)
      have : Nonempty {v : Fin n // v ∈ outNeighbors D sStar} := by
        obtain ⟨w, hw⟩ := hOs_ne; exact ⟨⟨w, hw⟩⟩
      have hOs_in : ∀ w : {v : Fin n // v ∈ outNeighbors D sStar},
          ∃ y : {v : Fin n // v ∈ outNeighbors D sStar}, (D.induce (outNeighbors D sStar)).adj y w := by
        intro w
        obtain ⟨y, hyw, hsStar_y, _⟩ := hCw_succ w.1 (hsStar_out_V2 w.1 w.2) sStar (mem_outNeighbors_iff.mp w.2)
        exact ⟨⟨y, mem_outNeighbors_iff.mpr hsStar_y⟩, hyw⟩
      obtain ⟨K', hK'⟩ := exists_dirCycle_of_minInDeg_pos (D.induce (outNeighbors D sStar)) hOs_in
      obtain ⟨hK_cyc, hK_in_Os⟩ := lift_dirCycle_from_induce hK'
      let K : List (Fin n) := K'.map Subtype.val
      -- No arc goes from `K` to `V₂ \ K`.
      have hno_K_to_V2 : ∀ x ∈ K, ∀ v ∈ V₂, v ∉ K → ¬ D.adj x v := by
        intro x hxK v hvV2 hvnotK hxv
        have hxV2 : x ∈ V₂ := hsStar_out_V2 x (hK_in_Os x hxK)
        obtain ⟨w, hwK, hxw⟩ := dicycle_exists_succ hK_cyc hxK
        have hwV2 : w ∈ V₂ := hsStar_out_V2 w (hK_in_Os w hwK)
        have hvw : v ≠ w := fun h => hvnotK (h ▸ hwK)
        have hout_x : outNeighbors D x = {v, w} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_outNeighbors_iff.mpr hxv
            · exact mem_outNeighbors_iff.mpr hxw
          · rw [Finset.card_pair hvw, card_outNeighbors, (hV2_mem x).mp hxV2]
        have ⟨_, hvV3⟩ := hmiracle1 x hxV2 v w hvw hout_x hwV2
        have h2 := (hV2_mem v).mp hvV2; have h3 := (hV3_mem v).mp hvV3; omega
      -- Therefore `V₂ ⊆ outNeighbors D sStar`.
      have hV2_sub_Os : V₂ ⊆ outNeighbors D sStar := by
        intro v hvV2
        by_cases hvK : v ∈ K
        · exact hK_in_Os v hvK
        · obtain ⟨⟨Cv, hCv, _, hCveq⟩, _, _⟩ := hCw_struct v hvV2
          refine False.elim (hnu (hasDisjointDirCycles_two_of_pair hK_cyc hCv.1 fun x hxK hxCv => ?_))
          exact hno_K_to_V2 x hxK v hvV2 hvK (mem_inNeighbors_iff.mp (hCveq ▸ List.mem_toFinset.mpr hxCv))
      -- `V₃ \ {sStar}` is nonempty (predecessor of `sStar` on `C_w` for `w ∈ O(sStar)`).
      have hV3_rest_ne : (V₃.erase sStar).Nonempty := by
        obtain ⟨w, hwOs⟩ := hOs_ne
        obtain ⟨p, hpw, hps⟩ := hCw_pred w (hsStar_out_V2 w hwOs) sStar (mem_outNeighbors_iff.mp hwOs)
        have hp_ne_s : p ≠ sStar := fun h => D.loopless sStar (h ▸ hps)
        have hp_not_V2 : p ∉ V₂ := fun hpV2 =>
          hori sStar p (mem_outNeighbors_iff.mp (hV2_sub_Os hpV2)) hps
        exact ⟨p, Finset.mem_erase.mpr ⟨hp_ne_s, (hV2_or_V3 p).resolve_left hp_not_V2⟩⟩
      obtain ⟨s₂, hs₂_mem, hs₂_sink⟩ :=
        exists_sink_on (acyclicOn_subset (Finset.erase_subset sStar V₃) hV3_acyc) hV3_rest_ne
      have hs₂_ne : s₂ ≠ sStar := (Finset.mem_erase.mp hs₂_mem).1
      have hs₂_V3 : s₂ ∈ V₃ := (Finset.mem_erase.mp hs₂_mem).2
      have hsub_s2 : outNeighbors D s₂ ⊆ insert sStar (outNeighbors D s₂ ∩ outNeighbors D sStar) := by
        intro u hu
        have hs2u : D.adj s₂ u := mem_outNeighbors_iff.mp hu
        by_cases hus : u = sStar
        · rw [hus]; exact Finset.mem_insert_self sStar _
        · rcases hV2_or_V3 u with huV2 | huV3
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hu, hV2_sub_Os huV2⟩)
          · exact False.elim (hs₂_sink u (Finset.mem_erase.mpr ⟨hus, huV3⟩) hs2u)
      have hc_s2 := (Finset.card_le_card hsub_s2).trans (Finset.card_insert_le _ _)
      have hle1 := card_inter_outNeighbors_le_one_of_no_K22 hnok22 hs₂_ne
      rw [card_outNeighbors] at hc_s2
      have h3 := (hV3_mem s₂).mp hs₂_V3
      omega
    · -- **CASE 2: `V₂` is acyclic.**
      have hV2_ne : V₂.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w₀, hw₀_V2, hw₀_src⟩ := exists_source_on hV2_acyc hV2_ne
      -- Every vertex in `C_{w₀} = inNeighbors D w₀` belongs to `V₃`.
      have hCw0_V3 : ∀ u : Fin n, D.adj u w₀ → u ∈ V₃ := fun u huw0 =>
        (hV2_or_V3 u).resolve_left fun huV2 => hw₀_src u huV2 huw0
      obtain ⟨⟨Cw0, hCw0_ind, hCw0_len3, hCw0_eq⟩, _, ⟨a, cStar, hw0_a, hcStar_w0, hcStar_a, hIa_eq, hIa_deg⟩⟩ :=
        hCw_struct w₀ hw₀_V2
      obtain ⟨b, hab_ne, hw0_out⟩ := hout_pair_V2 w₀ hw₀_V2 a hw0_a
      have hw0_b : D.adj w₀ b := mem_outNeighbors_iff.mp (by rw [hw0_out]; simp)
      have ha_V3 : a ∈ V₃ := (hV2_or_V3 a).resolve_left fun haV2 => by
        have := hV2_inDeg3 a haV2; omega
      obtain ⟨cSucc, hcSucc_w0, hcStar_cSucc, _⟩ := hCw_succ w₀ hw₀_V2 cStar hcStar_w0
      have hcSucc_V3 : cSucc ∈ V₃ := hCw0_V3 cSucc hcSucc_w0
      have hcStar_V3 : cStar ∈ V₃ := hCw0_V3 cStar hcStar_w0
      have hcSucc_ne_w0 : cSucc ≠ w₀ := fun h => D.loopless w₀ (h ▸ hcSucc_w0)
      have hcSucc_ne_a : cSucc ≠ a := fun h => hori w₀ a hw0_a (h ▸ hcSucc_w0)
      have hw0_ne_a : w₀ ≠ a := fun h => D.loopless w₀ (h ▸ hw0_a)
      -- **Substep 10.1:** `outDeg D cStar = 3`, hence `outNeighbors D cStar = {cSucc, w₀, a}`.
      have hcStar_out_eq : outNeighbors D cStar = {cSucc, w₀, a} := by
        have hsub3 : ({cSucc, w₀, a} : Finset (Fin n)) ⊆ outNeighbors D cStar := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          refine mem_outNeighbors_iff.mpr ?_
          rcases hu with rfl | rfl | rfl; exact hcStar_cSucc; exact hcStar_w0; exact hcStar_a
        have hcard3 : ({cSucc, w₀, a} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hcSucc_ne_w0, hcSucc_ne_a]),
              Finset.card_pair hw0_ne_a]
        have hcStar_ge3 : 3 ≤ outDeg D cStar := by
          rw [← card_outNeighbors, ← hcard3]; exact Finset.card_le_card hsub3
        have hcStar_le3 : outDeg D cStar ≤ 3 := by
          by_contra hgt3
          have hcStar_ge4 : 4 ≤ outDeg D cStar := by omega
          -- Contract `w₀ → a` (`contractArcOutPruned D w₀ a`)!
          let D' := contractArcOutPruned D w₀ a
          have hcommon : ∀ u : {v : Fin n // v ≠ w₀},
              (D.adj u.1 w₀ ∧ D.adj u.1 a) ↔ u.1 = cStar := fun u => by
            constructor
            · rintro ⟨huw0, hua⟩
              have huIa : u.1 ∈ ({w₀, cStar} : Finset (Fin n)) := by
                rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hua
              simp only [Finset.mem_insert, Finset.mem_singleton] at huIa
              exact huIa.resolve_left u.2
            · rintro rfl; exact ⟨hcStar_w0, hcStar_a⟩
          have hdeg' : ∀ u : {v : Fin n // v ≠ w₀}, 2 ≤ outDeg D' u := by
            intro u
            by_cases huc : u.1 = cStar
            · rw [(hout_contract hw0_a u).2 ((hcommon u).mpr huc), huc]; omega
            · rw [(hout_contract hw0_a u).1 (fun h => huc ((hcommon u).mp h))]; exact hdeg u.1
          have hpure' : PureInCycleAtDeg D' 2 := by
            intro u hu2
            have huc : u.1 ≠ cStar := fun h => by
              rw [(hout_contract hw0_a u).2 ((hcommon u).mpr h), h] at hu2; omega
            have hu2D : outDeg D u.1 = 2 := by
              rw [(hout_contract hw0_a u).1 (fun h => huc ((hcommon u).mp h))] at hu2; exact hu2
            have huV2 : u.1 ∈ V₂ := (hV2_mem u.1).mpr hu2D
            have hu_ne_a : u.1 ≠ a := fun h => by
              have := (hV3_mem a).mp ha_V3; rw [h] at hu2D; omega
            have hu_not_w0 : ¬ D.adj u.1 w₀ := fun h => hw₀_src u.1 huV2 h
            -- Notice `O_{D'}(u) = O_D(u)` and `I_{D'}(u) = I_D(u) \ {w₀}`!
            have hadj_u_D' : ∀ z : {v : Fin n // v ≠ w₀}, D'.adj u z → D.adj u.1 z.1 := by
              intro z huz
              have h2 := huz.2
              by_cases hza : z.1 = a
              · simp only [hu_ne_a, hza, ↓reduceIte] at h2
                exact hza ▸ h2.resolve_right hu_not_w0
              · simp only [hu_ne_a, hza, ↓reduceIte] at h2; exact h2
            have hadj_to_u_D' : ∀ z : {v : Fin n // v ≠ w₀}, D.adj z.1 u.1 → D'.adj z u := by
              intro z hzu
              refine ⟨fun h => D.loopless z.1 (congrArg Subtype.val h ▸ hzu), ?_⟩
              by_cases hza : z.1 = a
              · simp only [hza, ↓reduceIte]; exact hza ▸ hzu
              · simp only [hza, hu_ne_a, ↓reduceIte]; exact hzu
            obtain ⟨⟨Cu, hCu_ind, hCu_len3, hCu_eq⟩, _, _⟩ := hCw_struct u.1 huV2
            by_cases hw0_Cu : w₀ ∈ Cu
            · -- Then `w₀ → u.1`, so `u.1 = b`, and by Miracle 1 `a` is the unique successor of `w₀` on `Cu`!
              have hw0_u : D.adj w₀ u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hw0_Cu)
              have hu_eq_b : u.1 = b := by
                have hmem : u.1 ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0_u
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.resolve_left hu_ne_a
              have hnext_w0 : ∀ z ∈ Cu, D.adj w₀ z → z = a := by
                intro z hzCu hw0z
                have hmem : z ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0z
                have hz_neb : z ≠ b := fun h => D.loopless b (by
                  have hzu : D.adj z u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hzCu)
                  rw [h, hu_eq_b] at hzu; exact hzu)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.resolve_right hz_neb
              obtain ⟨c', hc', hc'_sub⟩ :=
                exists_dirCycle_contractArcOutPruned_of_step hCu_ind.1 hCu_len3 hw0_Cu hnext_w0
              refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
              have hzu : D.adj z.1 u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr (hc'_sub z hz))
              exact ⟨hadj_to_u_D' z hzu, fun huz => hori z.1 u.1 hzu (hadj_u_D' z huz)⟩
            · obtain ⟨c', hc', hc'_map⟩ := hlift_avoid_out (x := w₀) (y := a) Cu hCu_ind.1 hw0_Cu
              refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
              have hzCu : z.1 ∈ Cu := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
              have hzu : D.adj z.1 u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hzCu)
              exact ⟨hadj_to_u_D' z hzu, fun huz => hori z.1 u.1 hzu (hadj_u_D' z huz)⟩
          exact hcontra_out hw0_a hdeg' hpure'
        exact (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3, card_outNeighbors]; exact hcStar_le3)).symm
      -- **Substep 10.2:** Every `u ∈ O(a) ∩ V₂` equals `b`, AND `O(a) ∩ V₂ ≠ ∅`, so `b ∈ V₂`, `a → b`, `O(a) ∩ V₂ = {b}`.
      have ha_out_V2_sub : ∀ u ∈ V₂, D.adj a u → u = b := by
        intro u huV2 hau
        obtain ⟨p, hpu, hpa⟩ := hCw_pred u huV2 a hau
        have hp_mem : p ∈ ({w₀, cStar} : Finset (Fin n)) := by rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hpa
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
        rcases hp_mem with rfl | rfl
        · have hmem : u ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hpu
          have hua : u ≠ a := fun h => D.loopless a (h ▸ hau)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left hua
        · have hmem : u ∈ ({cSucc, w₀, a} : Finset (Fin n)) := by
            rw [← hcStar_out_eq]; exact mem_outNeighbors_iff.mpr hpu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · rw [h1] at huV2
            have h2' := (hV2_mem cSucc).mp huV2; have h3' := (hV3_mem cSucc).mp hcSucc_V3; omega
          · rw [h2] at hau; exact False.elim (hori w₀ a hw0_a hau)
          · rw [h3] at hau; exact False.elim (D.loopless a hau)
      have ha_to_b_V2 : b ∈ V₂ ∧ D.adj a b := by
        by_contra hnot
        have hOa_no_V2 : ∀ u ∈ V₂, ¬ D.adj a u := fun u huV2 hau => by
          have hub := ha_out_V2_sub u huV2 hau
          subst hub
          exact hnot ⟨huV2, hau⟩
        -- For every `y ∈ O(a) \ {b}`, contracting `a → y` forces `y → w₀`!
        have ha_out_in_Cw0 : ∀ y : Fin n, D.adj a y → y ≠ b → D.adj y w₀ := by
          intro y hay hyb
          by_contra hy_not_w0
          have hy_V3 : y ∈ V₃ := (hV2_or_V3 y).resolve_left fun hyV2 => hOa_no_V2 y hyV2 hay
          have hy_ne_w0 : y ≠ w₀ := fun h => hori w₀ a hw0_a (h ▸ hay)
          have hy_ne_a : y ≠ a := fun h => D.loopless a (h ▸ hay)
          have hno_common : ∀ u : Fin n, ¬ (D.adj u a ∧ D.adj u y) := by
            rintro u ⟨hua, huy⟩
            have huIa : u ∈ ({w₀, cStar} : Finset (Fin n)) := by rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hua
            simp only [Finset.mem_insert, Finset.mem_singleton] at huIa
            rcases huIa with rfl | rfl
            · have hmem : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr huy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2; exact hy_ne_a h1; exact hyb h2
            · have hmem : y ∈ ({cSucc, w₀, a} : Finset (Fin n)) := by
                rw [← hcStar_out_eq]; exact mem_outNeighbors_iff.mpr huy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact hy_not_w0 hcSucc_w0
              · exact hy_ne_w0 rfl
              · exact hy_ne_a rfl
          let D' := contractArcOutPruned D a y
          have hout' : ∀ u : {v : Fin n // v ≠ a}, outDeg D' u = outDeg D u.1 := fun u =>
            (hout_contract hay u).1 (hno_common u.1)
          have hdeg' : ∀ u, 2 ≤ outDeg D' u := fun u => by rw [hout' u]; exact hdeg u.1
          have hpure' : PureInCycleAtDeg D' 2 := by
            intro u hu2
            rw [hout' u] at hu2
            have huV2 : u.1 ∈ V₂ := (hV2_mem u.1).mpr hu2
            have hu_ney : u.1 ≠ y := fun h => by
              have := (hV3_mem y).mp hy_V3; rw [h] at hu2; omega
            obtain ⟨⟨Cu, hCu_ind, _, hCu_eq⟩, _, _⟩ := hCw_struct u.1 huV2
            have ha_not_Cu : a ∉ Cu := fun haCu =>
              hOa_no_V2 u.1 huV2 (mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr haCu))
            obtain ⟨c', hc', hc'_map⟩ := hlift_avoid_out (x := a) (y := y) Cu hCu_ind.1 ha_not_Cu
            refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
            have hzCu : z.1 ∈ Cu := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
            have hzu : D.adj z.1 u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hzCu)
            have hzu' : D'.adj z u := by
              refine ⟨fun h => D.loopless z.1 (congrArg Subtype.val h ▸ hzu), ?_⟩
              by_cases hzy : z.1 = y
              · simp only [hzy, ↓reduceIte]; exact hzy ▸ hzu
              · simp only [hzy, hu_ney, ↓reduceIte]; exact hzu
            refine ⟨hzu', fun huz' => ?_⟩
            have h2 := huz'.2
            by_cases hzy : z.1 = y
            · simp only [hu_ney, hzy, ↓reduceIte] at h2
              rcases h2 with huy_adj | hua_adj
              · exact hori z.1 u.1 hzu (hzy ▸ huy_adj)
              · have huIa : u.1 ∈ ({w₀, cStar} : Finset (Fin n)) := by
                  rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hua_adj
                simp only [Finset.mem_insert, Finset.mem_singleton] at huIa
                rcases huIa with huw0 | huc
                · exact hy_not_w0 (hzy ▸ huw0 ▸ hzu)
                · have := (hV3_mem cStar).mp hcStar_V3; rw [huc] at hu2; omega
            · simp only [hu_ney, hzy, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu h2
          exact hcontra_out hay hdeg' hpure'
        -- Since `d⁺(a) ≥ 3`, `O(a) \ {b}` has size `≥ 2`, giving two distinct `y₁, y₂ ∈ C_{w₀}`.
        have hOa_card : 2 ≤ ((outNeighbors D a).erase b).card := by
          have ha3 := (hV3_mem a).mp ha_V3
          rw [← card_outNeighbors] at ha3
          have := Finset.card_erase_le (s := outNeighbors D a) (a := b)
          by_cases hb_in : b ∈ outNeighbors D a
          · rw [Finset.card_erase_of_mem hb_in]; omega
          · rw [Finset.erase_eq_of_notMem hb_in]; omega
        obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hOa_card
        obtain ⟨y₁, y₂, hy₁₂, hYeq⟩ := Finset.card_eq_two.mp hYcard
        have hy₁_mem : y₁ ∈ (outNeighbors D a).erase b := hYsub (by rw [hYeq]; simp)
        have hy₂_mem : y₂ ∈ (outNeighbors D a).erase b := hYsub (by rw [hYeq]; simp)
        have hay₁ : D.adj a y₁ := mem_outNeighbors_iff.mp (Finset.mem_erase.mp hy₁_mem).2
        have hay₂ : D.adj a y₂ := mem_outNeighbors_iff.mp (Finset.mem_erase.mp hy₂_mem).2
        have hy₁_w0 : D.adj y₁ w₀ := ha_out_in_Cw0 y₁ hay₁ (Finset.mem_erase.mp hy₁_mem).1
        have hy₂_w0 : D.adj y₂ w₀ := ha_out_in_Cw0 y₂ hay₂ (Finset.mem_erase.mp hy₂_mem).1
        -- Pick `w ∈ V₂ \ {w₀, b}` (exists since `|V₂| ≥ 3`).
        have hV2_rem : 0 < ((V₂.erase w₀).erase b).card := by
          have h1 : (V₂.erase w₀).card = V₂.card - 1 := Finset.card_erase_of_mem hw₀_V2
          by_cases hb : b ∈ V₂.erase w₀
          · rw [Finset.card_erase_of_mem hb, h1]; omega
          · rw [Finset.erase_eq_of_notMem hb, h1]; omega
        obtain ⟨w, hw_rem⟩ := Finset.card_pos.mp hV2_rem
        have hwb_ne : w ≠ b := (Finset.mem_erase.mp hw_rem).1
        have hww0_ne : w ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).1
        have hwV2 : w ∈ V₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).2
        obtain ⟨⟨Cw, hCw_ind, _, hCw_eq⟩, _, _⟩ := hCw_struct w hwV2
        have hw0_not_Cw : w₀ ∉ Cw := fun h => by
          have hw0w : D.adj w₀ w := mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h)
          have hmem : w ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · rw [h1] at hwV2
            have h2' := (hV2_mem a).mp hwV2; have h3' := (hV3_mem a).mp ha_V3; omega
          · exact hwb_ne h2
        have ha_not_Cw : a ∉ Cw := fun h =>
          hOa_no_V2 w hwV2 (mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h))
        -- `Cw` must meet both triangles `(w₀, a, y₁)` and `(w₀, a, y₂)`, forcing `{y₁, y₂} ⊆ I(w₀) ∩ I(w)`!
        have hy₁_Cw : y₁ ∈ Cw := by
          by_contra hnot1
          refine hnu (hasDisjointDirCycles_two_of_pair (isDirTriangle_of_adj hw0_a hay₁ hy₁_w0).isDirCycle
            hCw_ind.1 fun v hv1 hv2 => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
          rcases hv1 with rfl | rfl | rfl
          · exact hw0_not_Cw hv2
          · exact ha_not_Cw hv2
          · exact hnot1 hv2
        have hy₂_Cw : y₂ ∈ Cw := by
          by_contra hnot2
          refine hnu (hasDisjointDirCycles_two_of_pair (isDirTriangle_of_adj hw0_a hay₂ hy₂_w0).isDirCycle
            hCw_ind.1 fun v hv1 hv2 => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
          rcases hv1 with rfl | rfl | rfl
          · exact hw0_not_Cw hv2
          · exact ha_not_Cw hv2
          · exact hnot2 hv2
        have hsub2 : ({y₁, y₂} : Finset (Fin n)) ⊆ inNeighbors D w₀ ∩ inNeighbors D w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hy₁_w0, hCw_eq ▸ List.mem_toFinset.mpr hy₁_Cw⟩
          · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hy₂_w0, hCw_eq ▸ List.mem_toFinset.mpr hy₂_Cw⟩
        have hle1 := card_inter_inNeighbors_le_one_of_no_K22 hnok22 hww0_ne.symm
        have hge2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hy₁₂] at hge2
        omega
      obtain ⟨hb_V2, hab_adj⟩ := ha_to_b_V2
      -- **Substep 10.3:** `C_b = (w₀ → a → aSucc → w₀)` is a 3-cycle with `aSucc ∈ C_{w₀}`.
      obtain ⟨⟨Cb, hCb_ind, hCb_len3, hCb_eq⟩, _, _⟩ := hCw_struct b hb_V2
      obtain ⟨aSucc, haSucc_b, ha_aSucc, ha_uniq_Cb⟩ := hCw_succ b hb_V2 a hab_adj
      have haSucc_ne_b : aSucc ≠ b := fun h => D.loopless b (h ▸ haSucc_b)
      have haSucc_ne_a : aSucc ≠ a := fun h => D.loopless a (h ▸ ha_aSucc)
      have haSucc_ne_w0 : aSucc ≠ w₀ := fun h => hori w₀ a hw0_a (h ▸ ha_aSucc)
      have haSucc_V3 : aSucc ∈ V₃ := (hV2_or_V3 aSucc).resolve_left fun hV2 =>
        haSucc_ne_b (ha_out_V2_sub aSucc hV2 ha_aSucc)
      have haSucc_w0 : D.adj aSucc w₀ := by
        by_contra haSucc_not_w0
        have hno_common : ∀ u : Fin n, ¬ (D.adj u a ∧ D.adj u aSucc) := by
          rintro u ⟨hua, huaS⟩
          have huIa : u ∈ ({w₀, cStar} : Finset (Fin n)) := by rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hua
          simp only [Finset.mem_insert, Finset.mem_singleton] at huIa
          rcases huIa with rfl | rfl
          · have hmem : aSucc ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr huaS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2; exact haSucc_ne_a h1; exact haSucc_ne_b h2
          · have hmem : aSucc ∈ ({cSucc, w₀, a} : Finset (Fin n)) := by
              rw [← hcStar_out_eq]; exact mem_outNeighbors_iff.mpr huaS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact haSucc_not_w0 hcSucc_w0
            · exact haSucc_ne_w0 rfl
            · exact haSucc_ne_a rfl
        let D' := contractArcOutPruned D a aSucc
        have hout' : ∀ u : {v : Fin n // v ≠ a}, outDeg D' u = outDeg D u.1 := fun u =>
          (hout_contract ha_aSucc u).1 (hno_common u.1)
        have hdeg' : ∀ u, 2 ≤ outDeg D' u := fun u => by rw [hout' u]; exact hdeg u.1
        have hpure' : PureInCycleAtDeg D' 2 := by
          intro u hu2
          rw [hout' u] at hu2
          have huV2 : u.1 ∈ V₂ := (hV2_mem u.1).mpr hu2
          have hu_ne_aS : u.1 ≠ aSucc := fun h => by
            have := (hV3_mem aSucc).mp haSucc_V3; rw [h] at hu2; omega
          have hadj_to_u' : ∀ z : {v : Fin n // v ≠ a}, D.adj z.1 u.1 → D'.adj z u := fun z hzu => by
            refine ⟨fun h => D.loopless z.1 (congrArg Subtype.val h ▸ hzu), ?_⟩
            by_cases hzaS : z.1 = aSucc
            · simp only [hzaS, ↓reduceIte]; exact hzaS ▸ hzu
            · simp only [hzaS, hu_ne_aS, ↓reduceIte]; exact hzu
          by_cases hub : u.1 = b
          · -- `u.1 = b`: `a → aSucc` is a step of `Cb`, so `Cb / (a → aSucc)` survives in `I_{D'}(b) \ O_{D'}(b)`!
            have ha_Cb : a ∈ Cb := List.mem_toFinset.mp (hCb_eq.symm ▸ mem_inNeighbors_iff.mpr hab_adj)
            have hnext_a : ∀ z ∈ Cb, D.adj a z → z = aSucc := fun z hzCb haz =>
              ha_uniq_Cb z (mem_inNeighbors_iff.mp (hCb_eq ▸ List.mem_toFinset.mpr hzCb)) haz
            obtain ⟨c', hc', hc'_sub⟩ :=
              exists_dirCycle_contractArcOutPruned_of_step hCb_ind.1 hCb_len3 ha_Cb hnext_a
            have hb_not_a : ¬ D.adj u.1 a := fun h => hori a b hab_adj (hub ▸ h)
            refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
            have hzu : D.adj z.1 u.1 := hub ▸ mem_inNeighbors_iff.mp (hCb_eq ▸ List.mem_toFinset.mpr (hc'_sub z hz))
            refine ⟨hadj_to_u' z hzu, fun huz' => ?_⟩
            have h2 := huz'.2
            by_cases hzaS : z.1 = aSucc
            · simp only [hu_ne_aS, hzaS, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu (hzaS ▸ h2.resolve_right hb_not_a)
            · simp only [hu_ne_aS, hzaS, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu h2
          · obtain ⟨⟨Cu, hCu_ind, _, hCu_eq⟩, _, _⟩ := hCw_struct u.1 huV2
            have ha_not_Cu : a ∉ Cu := fun haCu =>
              hub (ha_out_V2_sub u.1 huV2 (mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr haCu)))
            obtain ⟨c', hc', hc'_map⟩ := hlift_avoid_out (x := a) (y := aSucc) Cu hCu_ind.1 ha_not_Cu
            refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
            have hzCu : z.1 ∈ Cu := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
            have hzu : D.adj z.1 u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hzCu)
            refine ⟨hadj_to_u' z hzu, fun huz' => ?_⟩
            have h2 := huz'.2
            by_cases hzaS : z.1 = aSucc
            · simp only [hu_ne_aS, hzaS, ↓reduceIte] at h2
              rcases h2 with huaS | hua_adj
              · exact hori z.1 u.1 hzu (hzaS ▸ huaS)
              · have huIa : u.1 ∈ ({w₀, cStar} : Finset (Fin n)) := by
                  rw [← hIa_eq]; exact mem_inNeighbors_iff.mpr hua_adj
                simp only [Finset.mem_insert, Finset.mem_singleton] at huIa
                rcases huIa with huw0 | huc
                · exact haSucc_not_w0 (hzaS ▸ huw0 ▸ hzu)
                · have := (hV3_mem cStar).mp hcStar_V3; rw [huc] at hu2; omega
            · simp only [hu_ne_aS, hzaS, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu h2
        exact hcontra_out ha_aSucc hdeg' hpure'
      -- **Substep 10.4:** `aSucc` sends an arc to EVERY `w ∈ V₂`, so `outDeg D aSucc ≥ 4`.
      have hCb_tri : IsDirCycle D [w₀, a, aSucc] :=
        (isDirTriangle_of_adj hw0_a ha_aSucc haSucc_w0).isDirCycle
      have haSucc_all_V2 : ∀ w ∈ V₂, D.adj aSucc w := by
        intro w hwV2
        by_cases hww0 : w = w₀
        · exact hww0 ▸ haSucc_w0
        · by_cases hwb : w = b
          · exact hwb ▸ haSucc_b
          · obtain ⟨⟨Cw, hCw_ind, _, hCw_eq⟩, _, _⟩ := hCw_struct w hwV2
            have hw0_not_Cw : w₀ ∉ Cw := fun h => by
              have hw0w : D.adj w₀ w := mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h)
              have hmem : w ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0w
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · rw [h1] at hwV2
                have h2' := (hV2_mem a).mp hwV2; have h3' := (hV3_mem a).mp ha_V3; omega
              · exact hwb h2
            have ha_not_Cw : a ∉ Cw := fun h =>
              hwb (ha_out_V2_sub w hwV2 (mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h)))
            have haS_Cw : aSucc ∈ Cw := by
              by_contra hnot
              refine hnu (hasDisjointDirCycles_two_of_pair hCb_tri hCw_ind.1 fun v hv1 hv2 => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
              rcases hv1 with rfl | rfl | rfl
              · exact hw0_not_Cw hv2
              · exact ha_not_Cw hv2
              · exact hnot hv2
            exact mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr haS_Cw)
      have haSucc_ge4 : 4 ≤ outDeg D aSucc := by
        obtain ⟨y, hyw0, haS_y, _⟩ := hCw_succ w₀ hw₀_V2 aSucc haSucc_w0
        have hy_not_V2 : y ∉ V₂ := fun hyV2 => hw₀_src y hyV2 hyw0
        have hsub : insert y V₂ ⊆ outNeighbors D aSucc := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzV2
          · exact mem_outNeighbors_iff.mpr haS_y
          · exact mem_outNeighbors_iff.mpr (haSucc_all_V2 z hzV2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hy_not_V2, card_outNeighbors] at hc
        omega
      -- **Substep 10.5:** Contracting `w₀ → b` forces `∃ q ∈ O(b) ∩ C_{w₀}`, yielding the final contradiction!
      have hex_q : ∃ q : Fin n, D.adj b q ∧ D.adj q w₀ := by
        by_contra hno_q
        push Not at hno_q
        let D' := contractArcOutPruned D w₀ b
        have hcommon : ∀ u : {v : Fin n // v ≠ w₀},
            (D.adj u.1 w₀ ∧ D.adj u.1 b) ↔ u.1 = aSucc := fun u => by
          constructor
          · rintro ⟨huw0, hub⟩
            have hle1 := card_inter_inNeighbors_le_one_of_no_K22 hnok22 (show w₀ ≠ b from fun h =>
              D.loopless w₀ (h ▸ hw0_b))
            have h1 : u.1 ∈ inNeighbors D w₀ ∩ inNeighbors D b :=
              Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr huw0, mem_inNeighbors_iff.mpr hub⟩
            have h2 : aSucc ∈ inNeighbors D w₀ ∩ inNeighbors D b :=
              Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr haSucc_w0, mem_inNeighbors_iff.mpr haSucc_b⟩
            by_contra hne
            have hsub : ({u.1, aSucc} : Finset (Fin n)) ⊆ inNeighbors D w₀ ∩ inNeighbors D b := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact h1; exact h2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at hc; omega
          · rintro rfl; exact ⟨haSucc_w0, haSucc_b⟩
        have hdeg' : ∀ u : {v : Fin n // v ≠ w₀}, 2 ≤ outDeg D' u := by
          intro u
          by_cases huaS : u.1 = aSucc
          · rw [(hout_contract hw0_b u).2 ((hcommon u).mpr huaS), huaS]; omega
          · rw [(hout_contract hw0_b u).1 (fun h => huaS ((hcommon u).mp h))]; exact hdeg u.1
        have hpure' : PureInCycleAtDeg D' 2 := by
          intro u hu2
          have huaS : u.1 ≠ aSucc := fun h => by
            rw [(hout_contract hw0_b u).2 ((hcommon u).mpr h), h] at hu2; omega
          have hu2D : outDeg D u.1 = 2 := by
            rw [(hout_contract hw0_b u).1 (fun h => huaS ((hcommon u).mp h))] at hu2; exact hu2
          have huV2 : u.1 ∈ V₂ := (hV2_mem u.1).mpr hu2D
          by_cases hub : u.1 = b
          · -- `C_{w₀}` lies inside `I_{D'}(b) \ O_{D'}(b)`!
            have hw0_not_Cw0 : w₀ ∉ Cw0 := fun h =>
              D.loopless w₀ (mem_inNeighbors_iff.mp (hCw0_eq ▸ List.mem_toFinset.mpr h))
            obtain ⟨c', hc', hc'_map⟩ := hlift_avoid_out (x := w₀) (y := b) Cw0 hCw0_ind.1 hw0_not_Cw0
            refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
            have hzCw0 : z.1 ∈ Cw0 := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
            have hzw0 : D.adj z.1 w₀ := mem_inNeighbors_iff.mp (hCw0_eq ▸ List.mem_toFinset.mpr hzCw0)
            have hzb : z.1 ≠ b := fun h => by
              have h3 := (hV3_mem z.1).mp (hCw0_V3 z.1 hzw0)
              have h2 := (hV2_mem b).mp hb_V2; rw [h] at h3; omega
            have hzu' : D'.adj z u := by
              refine ⟨fun h => hzb (hub ▸ congrArg Subtype.val h), ?_⟩
              simp only [hzb, hub, ↓reduceIte]; exact Or.inr hzw0
            refine ⟨hzu', fun huz' => ?_⟩
            have h2 := huz'.2
            simp only [hub, ↓reduceIte] at h2
            exact hno_q z.1 h2 hzw0
          · -- `u.1 ∈ V₂ \ {w₀, b}`: `C_u` survives completely untouched!
            obtain ⟨⟨Cu, hCu_ind, _, hCu_eq⟩, _, _⟩ := hCw_struct u.1 huV2
            have hw0_not_Cu : w₀ ∉ Cu := fun h => by
              have hw0u : D.adj w₀ u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr h)
              have hmem : u.1 ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0u
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · have h3 := (hV3_mem a).mp ha_V3; rw [h1] at hu2D; omega
              · exact hub h2
            obtain ⟨c', hc', hc'_map⟩ := hlift_avoid_out (x := w₀) (y := b) Cu hCu_ind.1 hw0_not_Cu
            have hu_not_w0 : ¬ D.adj u.1 w₀ := fun h => hw₀_src u.1 huV2 h
            refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun z hz => ?_⟩
            have hzCu : z.1 ∈ Cu := hc'_map ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
            have hzu : D.adj z.1 u.1 := mem_inNeighbors_iff.mp (hCu_eq ▸ List.mem_toFinset.mpr hzCu)
            have hzu' : D'.adj z u := by
              refine ⟨fun h => D.loopless z.1 (congrArg Subtype.val h ▸ hzu), ?_⟩
              by_cases hzb : z.1 = b
              · simp only [hzb, ↓reduceIte]; exact hzb ▸ hzu
              · simp only [hzb, hub, ↓reduceIte]; exact hzu
            refine ⟨hzu', fun huz' => ?_⟩
            have h2 := huz'.2
            by_cases hzb : z.1 = b
            · simp only [hub, hzb, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu (hzb ▸ h2.resolve_right hu_not_w0)
            · simp only [hub, hzb, ↓reduceIte] at h2
              exact hori z.1 u.1 hzu h2
        exact hcontra_out hw0_b hdeg' hpure'
      obtain ⟨q, hbq, hqw0⟩ := hex_q
      have hq_ne_aS : q ≠ aSucc := fun h => hori aSucc b haSucc_b (h ▸ hbq)
      have hT'_cyc : IsDirCycle D [w₀, b, q] := (isDirTriangle_of_adj hw0_b hbq hqw0).isDirCycle
      -- Pick `w ∈ V₂ \ {w₀, b}` (exists since `|V₂| ≥ 3`).
      have hV2_rem : 0 < ((V₂.erase w₀).erase b).card := by
        have h1 : (V₂.erase w₀).card = V₂.card - 1 := Finset.card_erase_of_mem hw₀_V2
        have hb_in : b ∈ V₂.erase w₀ := Finset.mem_erase.mpr ⟨fun h => D.loopless w₀ (h ▸ hw0_b), hb_V2⟩
        rw [Finset.card_erase_of_mem hb_in, h1]; omega
      obtain ⟨w, hw_rem⟩ := Finset.card_pos.mp hV2_rem
      have hwb_ne : w ≠ b := (Finset.mem_erase.mp hw_rem).1
      have hww0_ne : w ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).1
      have hwV2 : w ∈ V₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).2
      obtain ⟨⟨Cw, hCw_ind, _, hCw_eq⟩, _, _⟩ := hCw_struct w hwV2
      have hq_not_w : ¬ D.adj q w := fun hqw => by
        have hsub2 : ({q, aSucc} : Finset (Fin n)) ⊆ inNeighbors D w₀ ∩ inNeighbors D w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hqw0, mem_inNeighbors_iff.mpr hqw⟩
          · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr haSucc_w0,
              mem_inNeighbors_iff.mpr (haSucc_all_V2 w hwV2)⟩
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hq_ne_aS] at hc
        have hle1 := card_inter_inNeighbors_le_one_of_no_K22 hnok22 hww0_ne.symm
        omega
      have hw0_not_Cw : w₀ ∉ Cw := fun h => by
        have hw0w : D.adj w₀ w := mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h)
        have hmem : w ∈ ({a, b} : Finset (Fin n)) := by rw [← hw0_out]; exact mem_outNeighbors_iff.mpr hw0w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · rw [h1] at hwV2
          have h2' := (hV2_mem a).mp hwV2; have h3' := (hV3_mem a).mp ha_V3; omega
        · exact hwb_ne h2
      have hq_not_Cw : q ∉ Cw := fun h =>
        hq_not_w (mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr h))
      have hb_Cw : b ∈ Cw := by
        by_contra hnot
        refine hnu (hasDisjointDirCycles_two_of_pair hT'_cyc hCw_ind.1 fun v hv1 hv2 => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
        rcases hv1 with rfl | rfl | rfl
        · exact hw0_not_Cw hv2
        · exact hnot hv2
        · exact hq_not_Cw hv2
      have hbw : D.adj b w := mem_inNeighbors_iff.mp (hCw_eq ▸ List.mem_toFinset.mpr hb_Cw)
      have hqw_ne : q ≠ w := fun h => by
        have h3 := (hV3_mem q).mp (hCw0_V3 q hqw0); have h2 := (hV2_mem w).mp hwV2; rw [h] at h3; omega
      have hb_out_eq : outNeighbors D b = {q, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_outNeighbors_iff.mpr hbq
          · exact mem_outNeighbors_iff.mpr hbw
        · rw [Finset.card_pair hqw_ne, card_outNeighbors, (hV2_mem b).mp hb_V2]
      exact hq_not_w (hmiracle1 b hb_V2 q w hqw_ne hb_out_eq hwV2).1

/-- **Unconditional `k = 2` Pure-In-Cycle Intercyclic Packing Theorem (Digons Allowed):**
Every finite nonempty loopless digraph with minimum out-degree at least `2` such that every
vertex of out-degree `2` has a directed cycle inside `inNeighbors D w \ outNeighbors D w`
contains two pairwise vertex-disjoint directed cycles. -/
theorem two_disjoint_cycles_of_pureInCycle_minOutDeg_two
    [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 2 ≤ outDeg D v) (hpure : PureInCycleAtDeg D 2) :
    HasDisjointDirCycles D 2 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i, outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun w hw => ?_
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
  have hdeg' : ∀ i, 2 ≤ outDeg D' i := fun i => by rw [hout_eq i]; exact hdeg (e i)
  have hpure' : PureInCycleAtDeg D' 2 := by
    intro i hi2
    rw [hout_eq i] at hi2
    obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure (e i) hi2)
    have hwalk_map : ∀ l : List V, IsDirWalk D l → IsDirWalk D' (l.map e.symm) := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a t ih_l =>
        cases t with
        | nil => intro _; trivial
        | cons b s =>
          intro hw
          refine ⟨?_, ih_l hw.2⟩
          change D.adj (e (e.symm a)) (e (e.symm b))
          simpa using hw.1
    rcases hc with ⟨hcne, hcnd, hcw, hccl⟩
    have hc' : IsDirCycle D' (c.map e.symm) := by
      refine ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hcnd.map e.symm.injective,
        hwalk_map c hcw, ?_⟩
      rw [List.getLast_map, List.head_map]
      change D.adj (e (e.symm _)) (e (e.symm _))
      simpa using hccl
    refine hasPureInCycle_iff_exists_dirCycle_in.mpr ⟨c.map e.symm, hc', fun j hj => ?_⟩
    rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩
    change D.adj (e (e.symm u)) (e i) ∧ ¬ D.adj (e i) (e (e.symm u))
    simpa using hcin u hu
  exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (two_disjoint_cycles_of_pureInCycle_minOutDeg_two_fin
      (Fintype.card V) Fintype.card_pos D' hdeg' hpure')

/-- **Flagship Unconditional `k = 2` In-Cycle Intercyclic Packing Theorem:**
Every finite nonempty oriented digraph `D` with minimum out-degree `δ⁺(D) ≥ 2` such that every
vertex of out-degree `2` admits a directed cycle in its open in-neighborhood (`InCycleAtDeg D 2`)
contains two pairwise vertex-disjoint directed cycles. -/
theorem two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle
    [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hori : IsOriented D) (hdeg : ∀ v : V, 2 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 2) :
    HasDisjointDirCycles D 2 :=
  two_disjoint_cycles_of_pureInCycle_minOutDeg_two D hdeg
    (pureInCycleAtDeg_of_isOriented_inCycleAtDeg hori hinc)

end MainTheorem

/-! ## Section 4: High-Leverage Packing & Stability Corollaries -/

section Corollaries

variable {V : Type*}

/-- **Zero-Digon Equivalence for Pure-In-Cycle `δ⁺ ≥ 4` Digraphs with `ν ≤ 2`:**
Every finite nonempty loopless digraph with minimum out-degree at least `4`,
`PureInCycleAtDeg D 4`, and no three pairwise vertex-disjoint directed cycles is oriented. -/
theorem isOriented_of_minOutDeg_four_pureInCycle_nu_le_two
    [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hpure : PureInCycleAtDeg D 4) (hnu : ¬ HasDisjointDirCycles D 3) :
    IsOriented D := by
  have hcard5 : 5 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : outNeighbors D v₀ ⊆ Finset.univ.erase v₀ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hw), Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg v₀; omega
  intro a b hab hba
  have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
  let S : Finset V := Finset.univ \ ({a, b} : Finset V)
  have hScard : S.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hab_ne]
  have : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
  -- Step 1: `D.induce S` is oriented (no digon disjoint from `{a, b}`).
  have horiS : IsOriented (D.induce S) := by
    intro c d hcd hdc
    have hcd_ne : c.1 ≠ d.1 := fun h => by
      have h' : D.adj c.1 d.1 := hcd
      rw [h] at h'; exact D.loopless d.1 h'
    have hc_ab : c.1 ≠ a ∧ c.1 ≠ b := by
      have h := (Finset.mem_sdiff.mp c.2).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have hd_ab : d.1 ≠ a ∧ d.1 ≠ b := by
      have h := (Finset.mem_sdiff.mp d.2).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    let P : Finset V := {a, b, c.1, d.1}
    have hPcard : P.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hc_ab.1.symm, hd_ab.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc_ab.2.symm, hd_ab.2.symm]),
          Finset.card_pair hcd_ne]
    let W : Finset V := Finset.univ \ P
    have hWcard : 0 < W.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hPcard]; omega
    have hWacyc : AcyclicOn D W := by
      rw [acyclicOn_iff_no_dirCycle_in]
      intro cyc hcyc hcycW
      refine hnu (hasDisjointDirCycles_three_of_triple
        (isDirCycle_digon hab hba) (isDirCycle_digon hcd hdc) hcyc
        (fun v hv1 hv2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
          rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
          · exact hc_ab.1 h.symm
          · exact hd_ab.1 h.symm
          · exact hc_ab.2 h.symm
          · exact hd_ab.2 h.symm)
        (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hcycW v hv2)).2 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
          simp only [P, Finset.mem_insert, Finset.mem_singleton]; tauto))
        (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hcycW v hv2)).2 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
          simp only [P, Finset.mem_insert, Finset.mem_singleton]; tauto)))
    obtain ⟨s, hsW, hssink⟩ := exists_sink_on hWacyc (Finset.card_pos.mp hWcard)
    have hsub : outNeighbors D s ⊆ P := by
      intro w hw
      by_contra hnot
      exact hssink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩) (mem_outNeighbors_iff.mp hw)
    have hle4 : outDeg D s ≤ 4 := by
      rw [← card_outNeighbors, ← hPcard]; exact Finset.card_le_card hsub
    have heq4 : outDeg D s = 4 := by have := hdeg s; omega
    have heq_out : outNeighbors D s = P :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hPcard, card_outNeighbors]; exact heq4.ge)
    obtain ⟨cyc, hcyc, hcycin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure s heq4)
    refine acyclicOn_iff_no_dirCycle_in.mp hWacyc cyc hcyc fun v hv => ?_
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvP => ?_⟩
    exact (hcycin v hv).2 (mem_outNeighbors_iff.mp (by rw [heq_out]; exact hvP))
  -- Step 2: `D.induce S` satisfies `δ⁺ ≥ 2` and `InCycleAtDeg 2`.
  have hdegS : ∀ u : {v : V // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    rw [outDeg_induce_eq_filter_card]
    have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ {a, b} := by
      intro w hw
      by_cases hwab : w ∈ ({a, b} : Finset V)
      · exact Finset.mem_union_right _ hwab
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwab⟩, mem_outNeighbors_iff.mp hw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_outNeighbors, Finset.card_pair hab_ne] at hc
    have := hdeg u.1; omega
  have hincS : InCycleAtDeg (D.induce S) 2 := by
    intro u hu2
    rw [outDeg_induce_eq_filter_card] at hu2
    have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ {a, b} := by
      intro w hw
      by_cases hwab : w ∈ ({a, b} : Finset V)
      · exact Finset.mem_union_right _ hwab
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwab⟩, mem_outNeighbors_iff.mp hw⟩)
    have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) {a, b} := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 hw2
    have hle4 : outDeg D u.1 ≤ 4 := by
      rw [← card_outNeighbors]
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_union_of_disjoint hdisj, hu2, Finset.card_pair hab_ne])
    have heq4 : outDeg D u.1 = 4 := by have := hdeg u.1; omega
    have heq_union : outNeighbors D u.1 = (S.filter fun w => D.adj u.1 w) ∪ {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_union_of_disjoint hdisj, hu2, Finset.card_pair hab_ne, card_outNeighbors]
        exact heq4.ge)
    obtain ⟨c, hc, hcin⟩ := hasPureInCycle_iff_exists_dirCycle_in.mp (hpure u.1 heq4)
    have hcS : ∀ v ∈ c, v ∈ S := fun v hv => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvab => ?_⟩
      have huv : D.adj u.1 v := mem_outNeighbors_iff.mp (by rw [heq_union]; exact Finset.mem_union_right _ hvab)
      exact (hcin v hv).2 huv
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hc hcS
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
    exact (hcin v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)).1
  have hS2 : HasDisjointDirCycles (D.induce S) 2 :=
    two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
  obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
  refine hnu (hasDisjointDirCycles_three_of_triple (isDirCycle_digon hab hba) (hC₂_cyc 0) (hC₂_cyc 1)
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [hv1]))
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [hv1]))
    (hC₂_disj 0 1 (by decide)))

/-- **Universal `2`-Deletion Stability for Oriented `δ⁺ ≥ 4` In-Cycle Digraphs:**
For any finite nonempty oriented digraph `D` with `δ⁺(D) ≥ 4` and `InCycleAtDeg D 4`, deleting
any subset `A` of size at most `2` leaves two pairwise vertex-disjoint directed cycles in
`D.induce (Finset.univ \ A)`. -/
theorem hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour
    [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) {A : Finset V} (hA : A.card ≤ 2) :
    HasDisjointDirCycles (D.induce (Finset.univ \ A)) 2 := by
  have hcard9 : 9 ≤ Fintype.card V := oriented_card_ge_of_minOutDeg hori hdeg
  let S : Finset V := Finset.univ \ A
  have hScard : 0 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
  have horiS : IsOriented (D.induce S) := fun u v huv hvu => hori u.1 v.1 huv hvu
  have hdegS : ∀ u : {v : V // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    rw [outDeg_induce_eq_filter_card]
    have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ A := by
      intro w hw
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_right _ hwA
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩, mem_outNeighbors_iff.mp hw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_outNeighbors] at hc
    have := hdeg u.1; omega
  have hincS : InCycleAtDeg (D.induce S) 2 := by
    intro u hu2
    rw [outDeg_induce_eq_filter_card] at hu2
    have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ A := by
      intro w hw
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_right _ hwA
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩, mem_outNeighbors_iff.mp hw⟩)
    have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) A := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 hw2
    have hle4 : outDeg D u.1 ≤ 4 := by
      rw [← card_outNeighbors]
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_union_of_disjoint hdisj, hu2]; omega)
    have heq4 : outDeg D u.1 = 4 := by have := hdeg u.1; omega
    have hA_eq2 : A.card = 2 := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hu2, card_outNeighbors, heq4] at hc
      omega
    have heq_union : outNeighbors D u.1 = (S.filter fun w => D.adj u.1 w) ∪ A :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_union_of_disjoint hdisj, hu2, hA_eq2, card_outNeighbors, heq4])
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc u.1 heq4)
    have hcS : ∀ v ∈ c, v ∈ S := fun v hv => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvA => ?_⟩
      have huv : D.adj u.1 v := mem_outNeighbors_iff.mp (by rw [heq_union]; exact Finset.mem_union_right _ hvA)
      exact hori v u.1 (hcin v hv) huv
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hc hcS
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
    exact hcin v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
  exact two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS

private lemma three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m →
      (∀ v : Fin n, 4 ≤ outDeg D v) →
      (Finset.univ.filter fun v : Fin n => outDeg D v = 4).card ≤ 2 →
      HasDisjointDirCycles D 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg4 hexc
      by_contra hno3
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let L : Finset (Fin n) := Finset.univ.filter fun v => outDeg D v = 4
      -- Step 1: Every vertex has `outDeg D v ≤ 5`, and `1 ≤ L.card ≤ 2`.
      have hout_le5 : ∀ v : Fin n, outDeg D v ≤ 5 := by
        intro v
        by_contra hgt
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v then outDeg D v - 1 else outDeg D u := by
          intro u
          by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]; unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]; unfold outDeg; rw [heq]
        have hdeg4' : ∀ u : Fin n, 4 ≤ outDeg D' u := fun u => by
          rw [hout' u]; split_ifs with huv; omega; exact hdeg4 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4) ⊆ L := by
            intro u hu
            have h4 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h4
            split_ifs at h4 with huv
            · omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h4⟩
          exact (Finset.card_le_card hsub).trans hexc
        exact hno3 (hasDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg4' hexc'))
      have hL_pos : 1 ≤ L.card := by
        by_contra h0
        have hall5 : ∀ v : Fin n, 5 ≤ outDeg D v := fun v => by
          have h4 := hdeg4 v
          have hne4 : outDeg D v ≠ 4 := fun h => by
            have : 0 < L.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩
            omega
          omega
        let v₀ : Fin n := ⟨0, hn⟩
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hall5 v₀; omega : 0 < outDeg D v₀)
        have hvw : D.adj v₀ w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v₀ w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v₀, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v₀, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v₀, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v₀ then outDeg D v₀ - 1 else outDeg D u := by
          intro u
          by_cases huv : u = v₀
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj v₀ x) =
                (Finset.univ.filter fun x => D.adj v₀ x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]; unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]; unfold outDeg; rw [heq]
        have hdeg4' : ∀ u : Fin n, 4 ≤ outDeg D' u := fun u => by
          rw [hout' u]; split_ifs with huv
          · have := hall5 v₀; omega
          · exact hdeg4 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4) ⊆ {v₀} := by
            intro u hu
            have h4 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h4
            split_ifs at h4 with huv
            · exact Finset.mem_singleton.mpr huv
            · have := hall5 u; omega
          exact (Finset.card_le_card hsub).trans (by simp)
        exact hno3 (hasDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg4' hexc'))
      -- Step 2: `6 ≤ n`.
      have hn6 : 6 ≤ n := by
        have hout_lt_n : ∀ v : Fin n, outDeg D v ≤ n - 1 := fun v => by
          have hsub : outNeighbors D v ⊆ Finset.univ.erase v := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hu), Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            Fintype.card_fin] at hc
          exact hc
        have hn5 : 5 ≤ n := by have h1 := hdeg4 ⟨0, hn⟩; have h2 := hout_lt_n ⟨0, hn⟩; omega
        by_contra hlt6
        have hn_eq5 : n = 5 := by omega
        have hall4 : L = Finset.univ := by
          ext v; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have h1 := hdeg4 v; have h2 := hout_lt_n v; omega
        have hc : L.card ≤ 2 := hexc
        rw [hall4, Finset.card_univ, Fintype.card_fin, hn_eq5] at hc
        omega
      -- Helper: apply `ih_n` on `{v : Fin n // v ≠ x}`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 4 ≤ outDeg D' u) →
          (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card ≤ 2 →
          HasDisjointDirCycles D' 3 := by
        intro x D' hdeg' hexc'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using
              (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hout_eq : ∀ i, outDeg D'' i = outDeg D' (e i) := fun i => by
          refine Finset.card_bij (fun j _ => e j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => e.injective h) fun w hw => ?_
          refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
          simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
        have hdeg'' : ∀ i, 4 ≤ outDeg D'' i := fun i => by rw [hout_eq i]; exact hdeg' (e i)
        have hexc'' : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card ≤ 2 := by
          have hbij : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card =
              (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card := by
            refine Finset.card_bij (fun i _ => e i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩,
                e.apply_symm_apply u⟩)
          rw [hbij]; exact hexc'
        exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
          (ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg'' hexc'')
      -- Step 3: `IsOriented D` (deleting a digon leaves `δ⁺ ≥ 2` with `≤ 2` twos!).
      have hori : IsOriented D := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let S : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        have : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
          intro u
          rw [outDeg_induce_eq_filter_card]
          have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ {a, b} := by
            intro w hw
            by_cases hwab : w ∈ ({a, b} : Finset (Fin n))
            · exact Finset.mem_union_right _ hwab
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwab⟩, mem_outNeighbors_iff.mp hw⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [card_outNeighbors, Finset.card_pair hab_ne] at hc
          have := hdeg4 u.1; omega
        have hexcS : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
          have hle : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} =>
              outDeg (D.induce S) u = 2).card ≤ L.card := by
            refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
              (fun _ _ _ _ h => Subtype.ext h)
            have hu2 := (Finset.mem_filter.mp hu).2
            rw [outDeg_induce_eq_filter_card] at hu2
            have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ {a, b} := by
              intro w hw
              by_cases hwab : w ∈ ({a, b} : Finset (Fin n))
              · exact Finset.mem_union_right _ hwab
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwab⟩, mem_outNeighbors_iff.mp hw⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [card_outNeighbors, hu2, Finset.card_pair hab_ne] at hc
            have := hdeg4 u.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact hle.trans hexc
        have hS2 := hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions (D.induce S) hdegS hexcS
        obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
        refine hno3 (hasDisjointDirCycles_three_of_triple (isDirCycle_digon hab hba) (hC₂_cyc 0) (hC₂_cyc 1)
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [hv1]))
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [hv1]))
          (hC₂_disj 0 1 (by decide)))
      -- Step 4: `IsArcDominated D` via `contractArcOutPruned`.
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_contra hno_u; push Not at hno_u
        have hout_ge : ∀ a : {v : Fin n // v ≠ x},
            outDeg D a.1 ≤ outDeg (contractArcOutPruned D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · refine Finset.card_le_card_of_injOn (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
            · intro w hw
              have hyw : D.adj y w := hay ▸ (Finset.mem_filter.mp hw).2
              have hwx : w ≠ x := fun h => hori x y hxy (h ▸ hyw)
              have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
              simp only [hwx, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
              simp only [hay, ↓reduceIte]; exact hyw
            · intro w₁ hw₁ w₂ hw₂ heq
              have hw₁x : w₁ ≠ x := fun h => hori x y hxy (h ▸ hay ▸ (Finset.mem_filter.mp hw₁).2)
              have hw₂x : w₂ ≠ x := fun h => hori x y hxy (h ▸ hay ▸ (Finset.mem_filter.mp hw₂).2)
              simp only [hw₁x, hw₂x, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            refine Finset.card_le_card_of_injOn (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
            · intro w hw
              have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
              by_cases hwx : w = x
              · subst hwx; simp only [↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hay (congrArg Subtype.val h), ?_⟩
                simp only [hay, y', ↓reduceIte]; exact Or.inr haw
              · simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
                by_cases hwy : w = y
                · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
                · simp only [hay, hwy, ↓reduceIte]; exact haw
            · intro w₁ hw₁ w₂ hw₂ heq
              have ha1 : D.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
              have ha2 : D.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
              by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
              · exact h1.trans h2.symm
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
                exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hw1y : w₁ = y := congrArg Subtype.val heq
                exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
              · simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
        have hdeg_c : ∀ a, 4 ≤ outDeg (contractArcOutPruned D x y) a := fun a => (hdeg4 a.1).trans (hout_ge a)
        have hexc_c : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
            outDeg (contractArcOutPruned D x y) a = 4).card ≤ 2 := by
          have hle : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
              outDeg (contractArcOutPruned D x y) a = 4).card ≤ L.card := by
            refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
              (fun _ _ _ _ h => Subtype.ext h)
            have h4 := (Finset.mem_filter.mp ha).2; have hge := hout_ge a; have h4a := hdeg4 a.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact hle.trans hexc
        exact hno3 (hasDisjointDirCycles_of_contractArcOutPruned hxy
          (hrec_sub x (contractArcOutPruned D x y) hdeg_c hexc_c))
      -- Step 5: Triangle-support property (via our flagship `two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle`!).
      have hn9 : 9 ≤ n := by
        have := oriented_card_ge_of_minOutDeg hori hdeg4; rwa [Fintype.card_fin] at this
      have htri_supp : ∀ a b c : Fin n, IsDirTriangle D a b c →
          ∃ w ∈ L, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧
            ((D.adj w a ∧ D.adj w b ∧ D.adj w c) ∨
             (D.adj a w ∧ D.adj w b ∧ D.adj w c) ∨
             (D.adj b w ∧ D.adj w a ∧ D.adj w c) ∨
             (D.adj c w ∧ D.adj w a ∧ D.adj w b)) := by
        intro a b c htri
        by_contra hno_sup
        push Not at hno_sup
        let T : Finset (Fin n) := {a, b, c}
        have hTcard : T.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]),
              Finset.card_pair htri.2.1]
        let S : Finset (Fin n) := Finset.univ \ T
        have hScard : 0 < S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
          omega
        have : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
        have horiS : IsOriented (D.induce S) := fun u v huv hvu => hori u.1 v.1 huv hvu
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
          intro u
          rw [outDeg_induce_eq_filter_card]
          have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ T := by
            intro w hw
            by_cases hwT : w ∈ T
            · exact Finset.mem_union_right _ hwT
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩, mem_outNeighbors_iff.mp hw⟩)
          have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) T := by
            rw [Finset.disjoint_left]; intro w hw1 hw2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 hw2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, card_outNeighbors, hTcard] at hc
          by_cases huL : u.1 ∈ L
          · have hu_ne : u.1 ≠ a ∧ u.1 ≠ b ∧ u.1 ≠ c := by
              have h := (Finset.mem_sdiff.mp u.2).2
              simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
            have hnot_all : ¬ (D.adj u.1 a ∧ D.adj u.1 b ∧ D.adj u.1 c) :=
              fun ⟨h1, h2, h3⟩ => (hno_sup u.1 huL hu_ne.1 hu_ne.2.1 hu_ne.2.2).1 h1 h2 h3
            have hstrict : (outNeighbors D u.1 ∩ T).card ≤ 2 := by
              by_contra hgt2
              have heqT : outNeighbors D u.1 ∩ T = T :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hTcard]; omega)
              refine hnot_all ⟨?_, ?_, ?_⟩
              · exact mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heqT]; simp [T])).1
              · exact mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heqT]; simp [T])).1
              · exact mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heqT]; simp [T])).1
            have hsub2 : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ (outNeighbors D u.1 ∩ T) := by
              intro w hw
              by_cases hwT : w ∈ T
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwT⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩, mem_outNeighbors_iff.mp hw⟩)
            have hc2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
            rw [card_outNeighbors] at hc2
            have := hdeg4 u.1; omega
          · have h4 := hdeg4 u.1
            have hne4 : outDeg D u.1 ≠ 4 := fun h => huL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            omega
        have hincS : InCycleAtDeg (D.induce S) 2 := by
          intro u hu2
          rw [outDeg_induce_eq_filter_card] at hu2
          obtain ⟨cy, hcy_ind, hcy_in⟩ :=
            arcDominated_inNeighbors_has_induced_dirCycle hdom
              (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg4 v; omega) u.1)
          have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ (outNeighbors D u.1 ∩ T) := by
            intro w hw
            by_cases hwT : w ∈ T
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwT⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩, mem_outNeighbors_iff.mp hw⟩)
          have hc_int : outDeg D u.1 ≤ 2 + (outNeighbors D u.1 ∩ T).card := by
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [card_outNeighbors, hu2] at hc; exact hc
          have hcy_inS : ∀ v ∈ cy, v ∈ S := by
            intro v hv
            have hvu : D.adj v u.1 := hcy_in v hv
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT => ?_⟩
            by_cases huL : u.1 ∈ L
            · have hu_ne : u.1 ≠ a ∧ u.1 ≠ b ∧ u.1 ≠ c := by
                have h := (Finset.mem_sdiff.mp u.2).2
                simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
              have h4 : outDeg D u.1 = 4 := (Finset.mem_filter.mp huL).2
              have hge2 : 2 ≤ (outNeighbors D u.1 ∩ T).card := by omega
              have hsub_t : outNeighbors D u.1 ∩ T ⊆ T.erase v := fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => hori v u.1 hvu (h ▸ mem_outNeighbors_iff.mp (Finset.mem_inter.mp hx).1),
                  (Finset.mem_inter.mp hx).2⟩
              have heq_erase : outNeighbors D u.1 ∩ T = T.erase v :=
                Finset.eq_of_subset_of_card_le hsub_t (by rw [Finset.card_erase_of_mem hvT, hTcard]; omega)
              have hnos := hno_sup u.1 huL hu_ne.1 hu_ne.2.1 hu_ne.2.2
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
              rcases hvT with rfl | rfl | rfl
              · exact hnos.2.1 hvu
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.1.symm])).1)
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.2.2.1])).1)
              · exact hnos.2.2.1 hvu
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.1])).1)
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.2.1.symm])).1)
              · exact hnos.2.2.2 hvu
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.2.2.1.symm])).1)
                  (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heq_erase]; simp [T, htri.2.1])).1)
            · have h4 := hdeg4 u.1
              have hne4 : outDeg D u.1 ≠ 4 := fun h => huL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hge3 : 3 ≤ (outNeighbors D u.1 ∩ T).card := by omega
              have heqT : outNeighbors D u.1 ∩ T = T :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hTcard]; omega)
              have huv : D.adj u.1 v := mem_outNeighbors_iff.mp (Finset.mem_inter.mp (by rw [heqT]; exact hvT)).1
              exact hori v u.1 hvu huv
          obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hcy_ind.1 hcy_inS
          refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
          exact hcy_in v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hS2 := two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
        obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
        refine hno3 (hasDisjointDirCycles_three_of_triple htri.isDirCycle (hC₂_cyc 0) (hC₂_cyc 1)
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [T, hv1]))
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [T, hv1]))
          (hC₂_disj 0 1 (by decide)))
      -- Helper: every triangle supporter lies on a directed triangle!
      have hsupp_on_tri : ∀ a b c w : Fin n, IsDirTriangle D a b c →
          ((D.adj w a ∧ D.adj w b ∧ D.adj w c) ∨
           (D.adj a w ∧ D.adj w b ∧ D.adj w c) ∨
           (D.adj b w ∧ D.adj w a ∧ D.adj w c) ∨
           (D.adj c w ∧ D.adj w a ∧ D.adj w b)) →
          ∃ x y : Fin n, IsDirTriangle D w x y := by
        intro a b c w htri hcase
        rcases hcase with ⟨hwa, hwb, hwc⟩ | ⟨haw, hwb, hwc⟩ | ⟨hbw, hwa, hwc⟩ | ⟨hcw, hwa, hwb⟩
        · obtain ⟨cy, hcy_ind, hcy_in⟩ :=
            arcDominated_inNeighbors_has_induced_dirCycle hdom
              (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg4 v; omega) w)
          have hT_ind : IsInducedDirCycle D [a, b, c] := by
            refine ⟨htri.isDirCycle, fun i j hi hj hadj => ?_⟩
            simp only [List.length_cons, List.length_nil] at hi hj ⊢
            interval_cases i <;> interval_cases j <;> simp at hadj ⊢
            · exact False.elim (D.loopless a hadj)
            · exact False.elim (hori c a htri.2.2.2.2.2 hadj)
            · exact False.elim (hori a b htri.2.2.2.1 hadj)
            · exact False.elim (D.loopless b hadj)
            · exact False.elim (hori b c htri.2.2.2.2.1 hadj)
            · exact False.elim (D.loopless c hadj)
          have hdisj : ∀ v, v ∈ [a, b, c] → v ∉ cy := fun v hv1 hv2 => by
            have hvw := hcy_in v hv2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1
            rcases hv1 with h | h | h
            · rw [h] at hvw; exact hori w a hwa hvw
            · rw [h] at hvw; exact hori w b hwb hvw
            · rw [h] at hvw; exact hori w c hwc hvw
          obtain ⟨⟨u, huT, p, hpcy, hup⟩, _⟩ :=
            mutual_arcs_of_disjoint_induced_of_nu_le_two hori hdom hno3 hT_ind hcy_ind hdisj
          have hwu : D.adj w u := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
            rcases huT with rfl | rfl | rfl; exact hwa; exact hwb; exact hwc
          exact ⟨u, p, isDirTriangle_of_adj hwu hup (hcy_in p hpcy)⟩
        · exact ⟨c, a, isDirTriangle_of_adj hwc htri.2.2.2.2.2 haw⟩
        · exact ⟨a, b, isDirTriangle_of_adj hwa htri.2.2.2.1 hbw⟩
        · exact ⟨b, c, isDirTriangle_of_adj hwb htri.2.2.2.2.1 hcw⟩
      -- Step 6: No triangle contains two distinct lows (since `|L| ≤ 2` would leave `L \ T = ∅`).
      have hno_two_lows_tri : ∀ a b c : Fin n, IsDirTriangle D a b c → a ∈ L → b ∈ L → False := by
        intro a b c htri haL hbL
        obtain ⟨w, hwL, hwa, hwb, _, _⟩ := htri_supp a b c htri
        have hsub : ({w, a, b} : Finset (Fin n)) ⊆ L := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact hwL; exact haL; exact hbL
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hwa, hwb]), Finset.card_pair htri.1] at hc
        have hL2 : L.card ≤ 2 := hexc
        omega
      -- Step 7: A directed triangle exists by `three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card`.
      have hex_tri : ∃ a b c : Fin n, IsDirTriangle D a b c := by
        by_contra hnotri
        have htf : IsTriangleFree D := isTriangleFree_iff_no_isDirTriangle.mpr (by
          intro a b c ht; exact hnotri ⟨a, b, c, ht⟩)
        have hsum : ∑ v : Fin n, outDeg D v < 5 * Fintype.card (Fin n) := by
          have h1 : ∀ v : Fin n, outDeg D v + (if v ∈ L then 1 else 0) = 5 := fun v => by
            by_cases hv : v ∈ L
            · simp only [hv, ↓reduceIte]; have := (Finset.mem_filter.mp hv).2; omega
            · simp only [hv, ↓reduceIte]
              have h4 := hdeg4 v; have h5 := hout_le5 v
              have hne4 : outDeg D v ≠ 4 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
          have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => h1 v
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Nat.cast_id] at htot
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin] at htot ⊢
          omega
        exact hno3 (three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card
          hori hdom htf (fun v => by have := hdeg4 v; omega) hsum)
      -- Step 8: The set `L'` of lows on triangles is nonempty (`|L'| ≤ 2`) with internal `δ⁻ ≥ 1`, impossible!
      let L' : Finset (Fin n) := L.filter fun s => ∃ x y : Fin n, IsDirTriangle D s x y
      have hL'_ne : L'.Nonempty := by
        obtain ⟨a, b, c, htri⟩ := hex_tri
        obtain ⟨w, hwL, _, _, _, hcase⟩ := htri_supp a b c htri
        exact ⟨w, Finset.mem_filter.mpr ⟨hwL, hsupp_on_tri a b c w htri hcase⟩⟩
      have hL'_le2 : L'.card ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ L)).trans hexc
      have : Nonempty {v : Fin n // v ∈ L'} := by obtain ⟨s, hs⟩ := hL'_ne; exact ⟨⟨s, hs⟩⟩
      have hL'_in : ∀ s : {v : Fin n // v ∈ L'}, ∃ w : {v : Fin n // v ∈ L'}, (D.induce L').adj w s := by
        intro s
        have hsL : s.1 ∈ L := (Finset.mem_filter.mp s.2).1
        obtain ⟨x, y, htri⟩ := (Finset.mem_filter.mp s.2).2
        obtain ⟨w, hwL, hws, hwx, hwy, hcase⟩ := htri_supp s.1 x y htri
        have hwL' : w ∈ L' := Finset.mem_filter.mpr ⟨hwL, hsupp_on_tri s.1 x y w htri hcase⟩
        have hws_adj : D.adj w s.1 := by
          rcases hcase with ⟨h1, _, _⟩ | ⟨hsw, hwx', hwy'⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
          · exact h1
          · exact False.elim (hno_two_lows_tri s.1 w y
              (isDirTriangle_of_adj hsw hwy' htri.2.2.2.2.2) hsL hwL)
          · exact h1
          · exact h1
        exact ⟨⟨w, hwL'⟩, hws_adj⟩
      obtain ⟨c', hc'⟩ := exists_dirCycle_of_minInDeg_pos (D.induce L') hL'_in
      have horiL' : IsOriented (D.induce L') := fun u v huv hvu => hori u.1 v.1 huv hvu
      have hlen3 := oriented_dicycle_length_ge_three horiL' hc'
      have hle_card : c'.length ≤ L'.card := by
        have h1 : c'.toFinset.card ≤ Fintype.card {v : Fin n // v ∈ L'} := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hc'.choose_spec.1, Fintype.card_coe] at h1
        exact h1
      omega

/-- **Two-Exception Three-Cycle Packing Theorem (General Loopless Digraphs):**
Every finite nonempty loopless digraph (digons allowed) with minimum out-degree at least `4`
and at most two vertices of out-degree `4` contains three pairwise vertex-disjoint directed cycles. -/
theorem three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions
    [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg4 : ∀ v : V, 4 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 4).card ≤ 2) :
    HasDisjointDirCycles D 3 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i, outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun w hw => ?_
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
  have hdeg' : ∀ i, 4 ≤ outDeg D' i := fun i => by rw [hout_eq i]; exact hdeg4 (e i)
  have hexc' : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card ≤ 2 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card =
        (Finset.univ.filter fun v : V => outDeg D v = 4).card := by
      refine Finset.card_bij (fun i _ => e i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩,
          e.apply_symm_apply v⟩)
    rw [hbij]; exact hexc
  exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions_fin
      (Fintype.card V) Fintype.card_pos (arcFinset D').card D' rfl hdeg' hexc')

end Corollaries

end DATG.Core.IntercyclicClassification
