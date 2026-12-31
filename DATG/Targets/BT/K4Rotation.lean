/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FeedbackEntrances
import DATG.Core.SelectedCycleRotation
import DATG.Core.LayeredGirth
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4InCycleStructure
import DATG.Targets.BT.K4TriangleExchange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4Rotation — `(3, 3, 1)` Sink-Type Gate Separation & Exact All-`N` Girth-6 Perpetual Rotation Classification (`C₁₁(1, 2)`)

Unconditional Lean 4 formalization of:
1. **Section 1 — Separation of `(3, 3, 1)` Sink Types (`minCEK4_sink_gates`):**
   - For any labeled triple `s` of three pairwise vertex-disjoint directed triangles in a
     `MinCEK4 N H` whose complementary DAG `R = V \ tripleVerts s` has only `(3, 3, 1)` sinks,
     `FeedbackEntrances.return_paths_separator` supplies three gate separators `Z 0, Z 1, Z 2`
     of size at most `1` (`Q = Z 0 ∪ Z 1 ∪ Z 2`, `|Q| ≤ 3`).
   - Either the set `M ⊆ R \ Q` of vertices reaching surviving `(3, 3, 1)` sinks of two distinct
     types inside `H[R \ Q]` is empty, OR `Q` is a directed triangle of size `3` forming a `3`-cut
     `H - Q = M ⊔ B` with `Q → M` complete, `M` acyclic and disjoint from all triangles, every
     `B`-target of `M` missing `Q`, and `H.induce B` a `k = 3` In-Cycle counterexample.
2. **Section 2 — Pure-GMP Kernel Certificates for Girth-6 Rotation (`RotationKernelCertificates`):**
   - Zero-search / pure-`Nat` arithmetic kernel certificates covering the complete 1-orbit
     enumeration (`|S_sel| ≤ 3`, 5 partition shapes), the complete 2-orbit quotient and lift
     enumerations (`XXXXY`, `XXXYY`, `XXYXY`), and the five source-test eliminations (`12, 16, 17,
     19`, and `11 + 11`).
3. **Section 3 — Soundness Bridges & Orbit Reductions (`KernelSoundnessAndOrbitReductions`).**
4. **Section 4 — Main Girth-6 Perpetual Rotation Classification (`minCEK4_girth6_rotation_ring`,
   `minCEK4_girth6_rotation_trichotomy`):**
   - Under `MinCEK4 N H`, girth `≥ 6`, and acyclic open out-neighborhoods `O_H(x)`, failure of
     Alternatives 1 and 2 of `minimum_unselected_rotation` forces an induced embedding
     `u : ZMod 11 ↪ Fin N` with `f (u i) = u (i + 1)` and `H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2`.
-/

namespace DATG.Targets.BT.K4Rotation

open Finset

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.FeedbackEntrances
open DATG.Core.SelectedCycleRotation
open DATG.Core.LayeredGirth (outBall mem_outBall outBall_zero outBall_mono
  HasDirWalk hasDirWalk_succ_iff hasDirWalk_succ_iff_snoc dirDist_le_coe_iff)
open DATG.Targets.BT (HasKDisjointDirCycles bermond_thomassen_k2)
open DATG.Targets.BT.ExactK3 (bermond_thomassen_k3)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4)
open DATG.Targets.BT.K4InCycleStructure (OnTriangle minCEK4_three_strong
  minCEK4_three_cut_is_triangle_inCycle hasKDisjointDirCycles_iff_hasDisjointDirCycles)
open DATG.Targets.BT.K4TriangleExchange (LabTriTriple IsLabDisjTriple triVerts tripleVerts
  triHitCount IsSink331 mem_triVerts_iff mem_tripleVerts_iff
  isLabDisjTriple_tri_isDirTriangle isLabDisjTriple_triVerts_card
  isLabDisjTriple_tripleVerts_card isLabDisjTriple_complement_nonempty_and_acyclic
  minCEK4_three_cut_complete_and_disjoint_Y)

/-! ## Section 1: Separation of `(3, 3, 1)` Sink Types (`minCEK4_sink_gates`) -/

section SinkGates

open scoped Classical

/-- Existence of a simple directed path from `u` to `v` staying entirely inside `S`. -/
def ReachesInSet {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ p : List V, ∃ hne : p ≠ [],
    p.Nodup ∧ IsDirWalk D p ∧ p.head hne = u ∧ p.getLast hne = v ∧ ∀ x ∈ p, x ∈ S

/-- A vertex `v ∈ R \ Q` that is a sink of `R = V \ tripleVerts s` with `(3, 3, 1)` hit-profile
whose `1`-hit triangle is `i` (hence `v` dominates every vertex of the other two triangles). -/
def IsSurvivingSinkType {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N)
    (Q : Finset (Fin N)) (i : Fin 3) (v : Fin N) : Prop :=
  v ∈ (Finset.univ \ tripleVerts s) \ Q ∧
  (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) ∧
  triHitCount H s v i = 1 ∧
  ∀ j : Fin 3, j ≠ i → triHitCount H s v j = 3

/-- Helper: prepend an arc `b → m` inside an acyclic set `R` to a simple directed path in `S ⊆ R`. -/
private lemma reachesInSet_cons_of_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {R S : Finset V} (hA : AcyclicOn D R) (hSR : S ⊆ R)
    {b m t : V} (hbS : b ∈ S) (hbm : D.adj b m) (hmt : ReachesInSet D S m t) :
    ReachesInSet D S b t := by
  obtain ⟨p, hne, hnd, hw, hhd, hlast, hpS⟩ := hmt
  have hb_not_p : b ∉ p := by
    intro hbp
    -- Split `p = l₁ ++ b :: l₂`; then `b :: l₁` is a closed walk in `R`, contradicting acyclicity!
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hbp
    let cyc : List V := b :: l₁
    have hcyc_ne : cyc ≠ [] := List.cons_ne_nil b l₁
    have hcyc_w : IsDirWalk D cyc := by
      cases l₁ with
      | nil => trivial
      | cons a rest =>
        have hhd' : a = m := by simpa using hhd
        have hw1 : IsDirWalk D (a :: rest) := by
          have : (a :: rest) ++ b :: l₂ = (a :: rest) ++ (b :: l₂) := rfl
          -- Prefix of a walk is a walk.
          have hpref : ∀ {x y : List V}, IsDirWalk D (x ++ y) → IsDirWalk D x := by
            intro x
            induction x with
            | nil => intro _ _; trivial
            | cons u t ih =>
              intro y hxy
              cases t with
              | nil => trivial
              | cons v r => exact ⟨hxy.1, ih hxy.2⟩
          exact hpref hw
        exact ⟨hhd' ▸ hbm, hw1⟩
    have hcyc_cl : D.adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
      cases l₁ with
      | nil =>
        have hbm' : b = m := by simpa using hhd
        exact False.elim (D.loopless b (hbm' ▸ hbm))
      | cons a rest =>
        have hwalk_pair : ∀ {x y : List V} (hx : x ≠ []) (hy : y ≠ []),
            IsDirWalk D (x ++ y) → D.adj (x.getLast hx) (y.head hy) := by
          intro x
          induction x with
          | nil => intro _ hx; exact (hx rfl).elim
          | cons u t ih =>
            intro y _ hy hxy
            cases t with
            | nil =>
              cases y with
              | nil => exact (hy rfl).elim
              | cons v r => exact hxy.1
            | cons v r =>
              simpa using ih (List.cons_ne_nil v r) hy hxy.2
        have hadj := hwalk_pair (List.cons_ne_nil a rest) (List.cons_ne_nil b l₂) hw
        simpa [cyc] using hadj
    obtain ⟨c, hc, _⟩ := exists_dirCycle_of_closed_walk hcyc_ne hcyc_w hcyc_cl
    -- Wait: `exists_dirCycle_of_closed_walk` doesn't state `c ⊆ cyc`, so extract directly via `Nodup`!
    have hcyc_nd : cyc.Nodup := by
      rw [List.nodup_cons]
      have hnd_app := List.nodup_append.mp hnd
      refine ⟨fun hb1 => hnd_app.2.2 b hb1 b List.mem_cons_self rfl, hnd_app.1⟩
    have hcyc_dir : IsDirCycle D cyc := ⟨hcyc_ne, hcyc_nd, hcyc_w, hcyc_cl⟩
    refine acyclicOn_iff_no_dirCycle_in.mp hA cyc hcyc_dir fun x hx => hSR ?_
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact hbS
    · exact hpS x (List.mem_append_left _ hx1)
  refine ⟨b :: p, List.cons_ne_nil b p, List.nodup_cons.mpr ⟨hb_not_p, hnd⟩, ?_, rfl, ?_, ?_⟩
  · cases p with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      have ha : a = m := by simpa using hhd
      exact ⟨ha ▸ hbm, hw⟩
  · simpa [List.getLast_cons hne] using hlast
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxp
    · exact hbS
    · exact hpS x hxp

/-- **Separation of `(3, 3, 1)` Sink Types:**
Let `s` be a labeled triple of three pairwise vertex-disjoint directed triangles in a `MinCEK4 N H`
such that every sink of `R = V \ tripleVerts s` has hit-profile `(3, 3, 1)`. Then there exist
three gate separators `Z 0, Z 1, Z 2` (`Z i ⊆ triVerts s i ∪ R`, `(Z i).card ≤ 1`) hitting all
return paths `triVerts s i → R → R ∩ univPreds H (triVerts s i)` such that, setting
`Q := Z 0 ∪ Z 1 ∪ Z 2`, `M := {v ∈ R \ Q | v reaches surviving sinks of two distinct types in R \ Q}`,
and `B := univ \ (M ∪ Q)`:
- Either `M = ∅`,
- Or `Q` is a `3`-vertex directed triangle (`∀ i, (Z i).card = 1`, pairwise disjoint),
  `M.Nonempty`, `B.Nonempty`, `Q → M` is complete, `AcyclicOn H M`, `∀ m ∈ M, ¬ OnTriangle H m`,
  `∀ m ∈ M, ∀ b ∈ B, H.adj m b → ∀ q ∈ Q, ¬ H.adj b q`, zero arcs `B → M`, and `H.induce B`
  is a `k = 3` In-Cycle counterexample (`IsOriented`, `δ⁺ ≥ 4`, `InCycleAtDeg 4`,
  `¬ HasKDisjointDirCycles 3`). -/
theorem minCEK4_sink_gates {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s)
    (h331_only : ∀ v : Fin N, v ∉ tripleVerts s →
      (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) → IsSink331 H s v) :
    let R : Finset (Fin N) := Finset.univ \ tripleVerts s
    ∃ Z : Fin 3 → Finset (Fin N),
      (∀ i : Fin 3, Z i ⊆ triVerts s i ∪ R ∧ (Z i).card ≤ 1 ∧
        ∀ p : List (Fin N), ∀ hne : p ≠ [],
          p.Nodup → IsDirWalk H p → p.head hne ∈ triVerts s i →
          (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ R ∩ univPreds H (triVerts s i) →
          ∃ z ∈ p, z ∈ Z i) ∧
      let Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
      let M : Finset (Fin N) := (R \ Q).filter fun v =>
        ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
          (∃ t₁ : Fin N, IsSurvivingSinkType H s Q i₁ t₁ ∧ ReachesInSet H (R \ Q) v t₁) ∧
          (∃ t₂ : Fin N, IsSurvivingSinkType H s Q i₂ t₂ ∧ ReachesInSet H (R \ Q) v t₂)
      let B : Finset (Fin N) := Finset.univ \ (M ∪ Q)
      M = ∅ ∨
      (Q.card = 3 ∧
        (∀ i : Fin 3, (Z i).card = 1) ∧
        (∀ i j : Fin 3, i ≠ j → Disjoint (Z i) (Z j)) ∧
        (∃ q₁ q₂ q₃ : Fin N, IsDirTriangle H q₁ q₂ q₃ ∧ Q = {q₁, q₂, q₃}) ∧
        M.Nonempty ∧ B.Nonempty ∧
        AcyclicOn H M ∧
        (∀ b ∈ B, ∀ m ∈ M, ¬ H.adj b m) ∧
        (∀ q ∈ Q, ∀ m ∈ M, H.adj q m) ∧
        (∀ m ∈ M, ¬ OnTriangle H m) ∧
        (∀ m ∈ M, ∀ b ∈ B, H.adj m b → ∀ q ∈ Q, ¬ H.adj b q) ∧
        IsOriented (H.induce B) ∧
        (∀ b : {v : Fin N // v ∈ B}, 4 ≤ outDeg (H.induce B) b) ∧
        InCycleAtDeg (H.induce B) 4 ∧
        ¬ HasKDisjointDirCycles (H.induce B) 3) := by
  intro R
  have _ := h331_only
  have hR_acyc : AcyclicOn H R := (isLabDisjTriple_complement_nonempty_and_acyclic hCE hs).2
  -- Build the 3 disjoint triangle lists `C : Fin 3 → List (Fin N)`.
  let C : Fin 3 → List (Fin N) := fun i => [s i 0, s i 1, s i 2]
  have hC_cyc : ∀ i : Fin 3, IsDirCycle H (C i) := fun i =>
    (isLabDisjTriple_tri_isDirTriangle hs i 0).isDirCycle
  have hC_toFinset : ∀ i : Fin 3, (C i).toFinset = triVerts s i := fun i => by
    ext x
    simp only [C, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, mem_triVerts_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
  have hC_disj : ∀ i j : Fin 3, i ≠ j → ∀ v : Fin N, v ∈ C i → v ∉ C j := by
    intro i j hij v hvi hvj
    have h1 : v ∈ triVerts s i := hC_toFinset i ▸ List.mem_toFinset.mpr hvi
    have h2 : v ∈ triVerts s j := hC_toFinset j ▸ List.mem_toFinset.mpr hvj
    obtain ⟨a, ha⟩ := mem_triVerts_iff.mp h1
    obtain ⟨b, hb⟩ := mem_triVerts_iff.mp h2
    exact hij (Prod.mk.inj (hs.1 (ha.trans hb.symm))).1
  have hX_eq : (Finset.univ.biUnion fun i : Fin 3 => (C i).toFinset) = tripleVerts s := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hC_toFinset, mem_triVerts_iff,
      mem_tripleVerts_iff]
  -- Apply `return_paths_separator` to each triangle `i : Fin 3`.
  have hex_Z : ∀ i : Fin 3, ∃ Zi : Finset (Fin N),
      Zi ⊆ triVerts s i ∪ R ∧ Zi.card ≤ 1 ∧
      ∀ p : List (Fin N), ∀ hne : p ≠ [],
        p.Nodup → IsDirWalk H p → p.head hne ∈ triVerts s i →
        (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ R ∩ univPreds H (triVerts s i) →
        ∃ z ∈ p, z ∈ Zi := by
    intro i
    have hsep := return_paths_separator (D := H) (k := 3) (C := C) hC_cyc hC_disj
      (fun h4 => hCE.no_four_cycles ((hasKDisjointDirCycles_iff_hasDisjointDirCycles H 4).mpr h4))
      i (Q := triVerts s i) (by rw [hC_toFinset i])
    dsimp only at hsep
    rw [hX_eq] at hsep
    exact hsep
  choose Z hZ using hex_Z
  refine ⟨Z, hZ, ?_⟩
  intro Q M B
  by_cases hMempty : M = ∅
  · exact Or.inl hMempty
  right
  have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMempty
  have hQ_le3 : Q.card ≤ 3 := by
    calc Q.card = (Z 0 ∪ Z 1 ∪ Z 2).card := rfl
      _ ≤ (Z 0 ∪ Z 1).card + (Z 2).card := Finset.card_union_le _ _
      _ ≤ (Z 0).card + (Z 1).card + (Z 2).card := by
        have := Finset.card_union_le (Z 0) (Z 1); omega
      _ ≤ 1 + 1 + 1 := by
        have h0 := (hZ 0).2.1; have h1 := (hZ 1).2.1; have h2 := (hZ 2).2.1; omega
  have hdisj_QM : Disjoint Q M := by
    rw [Finset.disjoint_left]
    intro v hvQ hvM
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvM).1).2 hvQ
  have hdisj_QB : Disjoint Q B := by
    rw [Finset.disjoint_left]
    intro v hvQ hvB
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_right M hvQ)
  have hdisj_MB : Disjoint M B := by
    rw [Finset.disjoint_left]
    intro v hvM hvB
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_left Q hvM)
  have huniv : Q ∪ M ∪ B = Finset.univ := by
    ext v
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  have hBne : B.Nonempty := by
    have hsub : tripleVerts s \ Q ⊆ B := by
      intro v hv
      obtain ⟨hvT, hv_notQ⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvMQ => ?_⟩
      rcases Finset.mem_union.mp hvMQ with hvM | hvQ
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvM).1).1).2 hvT
      · exact hv_notQ hvQ
    rw [← Finset.card_pos]
    have hcard_sdiff := Finset.card_sdiff_add_card_inter (tripleVerts s) Q
    have hinter : (tripleVerts s ∩ Q).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_right
    have h9 := isLabDisjTriple_tripleVerts_card hs
    have hle := Finset.card_le_card hsub
    omega
  -- Zero arcs `B → M`.
  have hnoBM : ∀ b ∈ B, ∀ m ∈ M, ¬ H.adj b m := by
    intro b hbB m hmM hbm
    have hb_notMQ : b ∉ M ∪ Q := (Finset.mem_sdiff.mp hbB).2
    have hb_notM : b ∉ M := fun h => hb_notMQ (Finset.mem_union_left Q h)
    have hb_notQ : b ∉ Q := fun h => hb_notMQ (Finset.mem_union_right M h)
    obtain ⟨hmRQ, i₁, i₂, hi12, ⟨t₁, ht₁, hm_t₁⟩, ⟨t₂, ht₂, hm_t₂⟩⟩ := Finset.mem_filter.mp hmM
    by_cases hbT : b ∈ tripleVerts s
    · -- `b ∈ triVerts s j` for some `j`; pick `i ∈ {i₁, i₂}` with `i ≠ j` to get a return path!
      obtain ⟨j, k, rfl⟩ := mem_tripleVerts_iff.mp hbT
      have hb_tj : s j k ∈ triVerts s j := mem_triVerts_iff.mpr ⟨k, rfl⟩
      have hchoose : ∃ i : Fin 3, i ≠ j ∧
          ∃ t : Fin N, IsSurvivingSinkType H s Q i t ∧ ReachesInSet H (R \ Q) m t := by
        by_cases h1 : i₁ ≠ j
        · exact ⟨i₁, h1, t₁, ht₁, hm_t₁⟩
        · push Not at h1
          exact ⟨i₂, fun h2 => hi12 (h1.trans h2.symm), t₂, ht₂, hm_t₂⟩
      obtain ⟨i, hij, t, ht_surv, ⟨p, hne, hnd, hw, hhd, hlast, hpRQ⟩⟩ := hchoose
      have hb_not_p : s j k ∉ p := fun hbp =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hpRQ _ hbp)).1).2 hbT
      have ht_univ : t ∈ R ∩ univPreds H (triVerts s j) := by
        refine Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ht_surv.1).1, mem_univPreds_iff.mpr ?_⟩
        have hhit3 : triHitCount H s t j = 3 := ht_surv.2.2.2 j hij.symm
        have heq : (triVerts s j).filter (fun x => H.adj t x) = triVerts s j :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j]; exact hhit3.ge)
        intro x hx
        have hxf : x ∈ (triVerts s j).filter fun y => H.adj t y := heq.symm ▸ hx
        exact (Finset.mem_filter.mp hxf).2
      have hwalk_bp : IsDirWalk H (s j k :: p) := by
        cases p with
        | nil => exact (hne rfl).elim
        | cons a rest =>
          have ha : a = m := by simpa using hhd
          exact ⟨ha ▸ hbm, hw⟩
      have htail_R : ∀ u ∈ (s j k :: p).tail, u ∈ R := fun u hu =>
        (Finset.mem_sdiff.mp (hpRQ u (by simpa using hu))).1
      have hlast_bp : (s j k :: p).getLast (List.cons_ne_nil _ _) ∈ R ∩ univPreds H (triVerts s j) := by
        simpa [List.getLast_cons hne, hlast] using ht_univ
      obtain ⟨z, hzp, hzZj⟩ := (hZ j).2.2 (s j k :: p) (List.cons_ne_nil _ _)
        (List.nodup_cons.mpr ⟨hb_not_p, hnd⟩) hwalk_bp hb_tj htail_R hlast_bp
      have hzQ : z ∈ Q := by
        dsimp only [Q]
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzZj)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzZj)
        · exact Finset.mem_union_right _ hzZj
      rcases List.mem_cons.mp hzp with rfl | hzp'
      · exact hb_notQ hzQ
      · exact (Finset.mem_sdiff.mp (hpRQ z hzp')).2 hzQ
    · -- `b ∈ R \ Q`: `b` inherits reachability to `t₁` and `t₂`, so `b ∈ M`!
      have hbRQ : b ∈ R \ Q :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbT⟩, hb_notQ⟩
      have hRQ_sub : R \ Q ⊆ R := Finset.sdiff_subset
      have hb_t₁ := reachesInSet_cons_of_acyclic hR_acyc hRQ_sub hbRQ hbm hm_t₁
      have hb_t₂ := reachesInSet_cons_of_acyclic hR_acyc hRQ_sub hbRQ hbm hm_t₂
      exact hb_notM (Finset.mem_filter.mpr ⟨hbRQ, i₁, i₂, hi12, ⟨t₁, ht₁, hb_t₁⟩, ⟨t₂, ht₂, hb_t₂⟩⟩)
  -- Since `H` is `3`-strongly-connected, `Q.card` cannot be `< 3`, hence `Q.card = 3`!
  have hQ3 : Q.card = 3 := by
    by_contra hne3
    have hlt3 : Q.card < 3 := by omega
    have h3s := (isKStrong_iff_no_small_cut H 3).mp (minCEK4_three_strong hCE)
    obtain ⟨b, hbB, m, hmM, hbm⟩ := h3s.2 Q M B hlt3 hMne hBne hdisj_MB hdisj_QM hdisj_QB huniv
    exact hnoBM b hbB m hmM hbm
  -- Consequently `(Z i).card = 1` for all `i` and `Z 0, Z 1, Z 2` are pairwise disjoint.
  have hQ3' : (Z 0 ∪ Z 1 ∪ Z 2).card = 3 := hQ3
  have hZ_card1 : ∀ i : Fin 3, (Z i).card = 1 := by
    have h0 := (hZ 0).2.1; have h1 := (hZ 1).2.1; have h2 := (hZ 2).2.1
    have hu1 := Finset.card_union_le (Z 0 ∪ Z 1) (Z 2)
    have hu2 := Finset.card_union_le (Z 0) (Z 1)
    have hZ0 : (Z 0).card = 1 := by omega
    have hZ1 : (Z 1).card = 1 := by omega
    have hZ2 : (Z 2).card = 1 := by omega
    intro i; fin_cases i
    · exact hZ0
    · exact hZ1
    · exact hZ2
  have hZ_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (Z i) (Z j) := by
    have h01_disj : Disjoint (Z 0) (Z 1) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hu := Finset.card_union_add_card_inter (Z 0) (Z 1)
      have hu2 := Finset.card_union_le (Z 0 ∪ Z 1) (Z 2)
      have h0 := hZ_card1 0; have h1 := hZ_card1 1; have h2 := hZ_card1 2
      omega
    have h01_2_disj : Disjoint (Z 0 ∪ Z 1) (Z 2) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hu := Finset.card_union_add_card_inter (Z 0 ∪ Z 1) (Z 2)
      have h01 : (Z 0 ∪ Z 1).card = 2 := by
        rw [Finset.card_union_of_disjoint h01_disj, hZ_card1 0, hZ_card1 1]
      have h2 := hZ_card1 2
      omega
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01_disj
    · exact Finset.disjoint_of_subset_left Finset.subset_union_left h01_2_disj
    · exact h01_disj.symm
    · exact (hij rfl).elim
    · exact Finset.disjoint_of_subset_left Finset.subset_union_right h01_2_disj
    · exact (Finset.disjoint_of_subset_left Finset.subset_union_left h01_2_disj).symm
    · exact (Finset.disjoint_of_subset_left Finset.subset_union_right h01_2_disj).symm
    · exact (hij rfl).elim
  have hcut := minCEK4_three_cut_is_triangle_inCycle hCE hQ3 hMne hBne
    hdisj_MB hdisj_QM hdisj_QB huniv hnoBM
  have hcomp := minCEK4_three_cut_complete_and_disjoint_Y hCE hQ3 hMne hBne
    hdisj_MB hdisj_QM hdisj_QB huniv hnoBM
  exact ⟨hQ3, hZ_card1, hZ_disj, hcut.1, hMne, hBne, hcut.2.1, hnoBM,
    hcomp.1, hcomp.2.2, hcomp.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1,
    hcut.2.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2⟩

end SinkGates

/-! ## Section 2: Pure-GMP Kernel Certificates for Girth-6 Rotation -/

section RotationKernelCertificates

/-- Structurally recursive bounded universal quantifier on `0..n-1` (zero list allocation). -/
private def forallNat (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && forallNat f n

/-- Structurally recursive fuel-bounded Euclidean `gcd` (avoids `WellFounded.fix` in the kernel). -/
private def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

/-! ### 2.1: 1-Orbit Pure-GMP Abelian Arithmetic & Permuted 3-Shift Certificate -/

/-- True iff `∃ k₀ ≤ r, (s + k₀) % n = 0` (for `s < n`, `r < n`, equivalent to `s = 0 ∨ n - r ≤ s`). -/
private def hitRange (n r s : Nat) : Bool :=
  s == 0 || n - r ≤ s

/-- Zero-loop 1-step short return check (`6 ≤ n`, `1 ≤ k₁ ≤ 5`, `k₀ + k₁ ≤ 5`). -/
private def ret5One (n a : Nat) : Bool :=
  let s1 := a % n
  let s2 := (2 * a) % n
  let s3 := (3 * a) % n
  let s4 := (4 * a) % n
  let s5 := (5 * a) % n
  hitRange n 4 s1 || hitRange n 3 s2 || hitRange n 2 s3 || hitRange n 1 s4 || s5 == 0

/-- Zero-loop 2-step mixed short return check (`k₁, k₂ ≥ 1`, `k₀ + k₁ + k₂ ≤ 5`). -/
private def ret5TwoMix (n a b : Nat) : Bool :=
  let s11 := (a + b) % n
  let s21 := (2 * a + b) % n
  let s12 := (a + 2 * b) % n
  let s31 := (3 * a + b) % n
  let s22 := (2 * a + 2 * b) % n
  let s13 := (a + 3 * b) % n
  let s41 := (4 * a + b) % n
  let s32 := (3 * a + 2 * b) % n
  let s23 := (2 * a + 3 * b) % n
  let s14 := (a + 4 * b) % n
  hitRange n 3 s11 ||
  hitRange n 2 s21 || hitRange n 2 s12 ||
  hitRange n 1 s31 || hitRange n 1 s22 || hitRange n 1 s13 ||
  s41 == 0 || s32 == 0 || s23 == 0 || s14 == 0

/-- Zero-loop 3-step mixed short return check (`k₁, k₂, k₃ ≥ 1`, `k₀ + k₁ + k₂ + k₃ ≤ 5`). -/
private def ret5ThreeMix (n a b c : Nat) : Bool :=
  let s111 := (a + b + c) % n
  let s211 := (2 * a + b + c) % n
  let s121 := (a + 2 * b + c) % n
  let s112 := (a + b + 2 * c) % n
  let s311 := (3 * a + b + c) % n
  let s131 := (a + 3 * b + c) % n
  let s113 := (a + b + 3 * c) % n
  let s221 := (2 * a + 2 * b + c) % n
  let s212 := (2 * a + b + 2 * c) % n
  let s122 := (a + 2 * b + 2 * c) % n
  hitRange n 2 s111 ||
  hitRange n 1 s211 || hitRange n 1 s121 || hitRange n 1 s112 ||
  s311 == 0 || s131 == 0 || s113 == 0 || s221 == 0 || s212 == 0 || s122 == 0

/-- Zero-loop 2-step mixed selected 6-walk check (`k₁, k₂ ≥ 1`, `k₁ + k₂ = 6`). -/
private def sel6TwoMix (n a b : Nat) : Bool :=
  (5 * a + b) % n == 0 || (4 * a + 2 * b) % n == 0 || (3 * a + 3 * b) % n == 0 ||
  (2 * a + 4 * b) % n == 0 || (a + 5 * b) % n == 0

/-- Zero-loop 3-step mixed selected 6-walk check (`k₁, k₂, k₃ ≥ 1`, `k₁ + k₂ + k₃ = 6`). -/
private def sel6ThreeMix (n a b c : Nat) : Bool :=
  (4 * a + b + c) % n == 0 || (a + 4 * b + c) % n == 0 || (a + b + 4 * c) % n == 0 ||
  (3 * a + 2 * b + c) % n == 0 || (3 * a + b + 2 * c) % n == 0 ||
  (2 * a + 3 * b + c) % n == 0 || (a + 3 * b + 2 * c) % n == 0 ||
  (2 * a + b + 3 * c) % n == 0 || (a + 2 * b + 3 * c) % n == 0 ||
  (2 * a + 2 * b + 2 * c) % n == 0

/-- Zero-allocation unrolled 2-parent check for 1, 2, or 3 distinct selected steps modulo `n`. -/
private def in2 (x v0 v1 : Nat) : Nat := if x == v0 || x == v1 then 1 else 0
private def in3 (x v0 v1 v2 : Nat) : Nat := if x == v0 || x == v1 || x == v2 then 1 else 0
private def in4 (x v0 v1 v2 v3 : Nat) : Nat :=
  if x == v0 || x == v1 || x == v2 || x == v3 then 1 else 0

private def twoPar1 (n a : Nat) : Bool :=
  1 < in2 ((1 + a) % n) 1 a + in2 ((a + a) % n) 1 a

private def twoPar2 (n a b : Nat) : Bool :=
  1 < in3 ((1 + a) % n) 1 a b + in3 ((a + a) % n) 1 a b + in3 ((b + a) % n) 1 a b ||
  1 < in3 ((1 + b) % n) 1 a b + in3 ((a + b) % n) 1 a b + in3 ((b + b) % n) 1 a b

private def twoPar3 (n a b c : Nat) : Bool :=
  1 < in4 ((1 + a) % n) 1 a b c + in4 ((a + a) % n) 1 a b c +
      in4 ((b + a) % n) 1 a b c + in4 ((c + a) % n) 1 a b c ||
  1 < in4 ((1 + b) % n) 1 a b c + in4 ((a + b) % n) 1 a b c +
      in4 ((b + b) % n) 1 a b c + in4 ((c + b) % n) 1 a b c ||
  1 < in4 ((1 + c) % n) 1 a b c + in4 ((a + c) % n) 1 a b c +
      in4 ((b + c) % n) 1 a b c + in4 ((c + c) % n) 1 a b c

/-- Fast 1-step pre-filter for 1-orbit steps (`s ∈ 2..n-1`). -/
private def step1Ok (n a : Nat) : Bool :=
  2 ≤ a && a < n && !ret5One n a && (6 * a) % n != 0 && (2 * a) % n != 1

/-- Fast 2-step pre-filter for 1-orbit pairs (`a ≠ b`). -/
private def step2Ok (n a b : Nat) : Bool :=
  !ret5TwoMix n a b && !sel6TwoMix n a b && (a + b) % n != 1

/-- Zero-allocation disjoint-shift check for 6 points modulo `n`. -/
private def notIn6 (x p0 p1 p2 p3 p4 p5 : Nat) : Bool :=
  x != p0 && x != p1 && x != p2 && x != p3 && x != p4 && x != p5

private def disj6 (n p0 p1 p2 p3 p4 p5 d : Nat) : Bool :=
  notIn6 ((p0 + d) % n) p0 p1 p2 p3 p4 p5 &&
  notIn6 ((p1 + d) % n) p0 p1 p2 p3 p4 p5 &&
  notIn6 ((p2 + d) % n) p0 p1 p2 p3 p4 p5 &&
  notIn6 ((p3 + d) % n) p0 p1 p2 p3 p4 p5 &&
  notIn6 ((p4 + d) % n) p0 p1 p2 p3 p4 p5 &&
  notIn6 ((p5 + d) % n) p0 p1 p2 p3 p4 p5

private def findD2Up6 (n p0 p1 p2 p3 p4 p5 d1 d2 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj6 n p0 p1 p2 p3 p4 p5 d2 && disj6 n p0 p1 p2 p3 p4 p5 (d2 - d1) then true
    else findD2Up6 n p0 p1 p2 p3 p4 p5 d1 (d2 + 1) fuel

private def findD1Up6 (n p0 p1 p2 p3 p4 p5 d1 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj6 n p0 p1 p2 p3 p4 p5 d1 && findD2Up6 n p0 p1 p2 p3 p4 p5 d1 (d1 + 1) fuel then true
    else findD1Up6 n p0 p1 p2 p3 p4 p5 (d1 + 1) fuel

/-- Fast zero-allocation check whether the 6 prefix sums of `(s0, s1, s2, s3, s4)` mod `n`
have 3 pairwise disjoint translates `(0, d1, d2)`. -/
private def threeShiftsSeq (n s0 s1 s2 s3 s4 : Nat) : Bool :=
  let p1 := s0 % n
  let p2 := (p1 + s1) % n
  let p3 := (p2 + s2) % n
  let p4 := (p3 + s3) % n
  let p5 := (p4 + s4) % n
  findD1Up6 n 0 p1 p2 p3 p4 p5 1 (n - 1)

/-- Fast permutation 3-shift checks for each of the 5 shapes (canonical ordering tested FIRST). -/
private def anyPermThreeShifts0 (n a : Nat) : Bool :=
  threeShiftsSeq n a a a a a

private def anyPermThreeShifts1 (n a b : Nat) : Bool :=
  threeShiftsSeq n a a a a b || threeShiftsSeq n a a a b a ||
  threeShiftsSeq n a a b a a || threeShiftsSeq n a b a a a ||
  threeShiftsSeq n b a a a a

private def anyPermThreeShifts2 (n a b : Nat) : Bool :=
  threeShiftsSeq n a a a b b || threeShiftsSeq n a a b a b ||
  threeShiftsSeq n a a b b a || threeShiftsSeq n a b a a b ||
  threeShiftsSeq n a b a b a || threeShiftsSeq n a b b a a ||
  threeShiftsSeq n b a a a b || threeShiftsSeq n b a a b a ||
  threeShiftsSeq n b a b a a || threeShiftsSeq n b b a a a

private def anyPermThreeShifts3 (n a b c : Nat) : Bool :=
  threeShiftsSeq n a a a b c || threeShiftsSeq n a a a c b ||
  threeShiftsSeq n a a b a c || threeShiftsSeq n a a c a b ||
  threeShiftsSeq n a a b c a || threeShiftsSeq n a a c b a ||
  threeShiftsSeq n a b a a c || threeShiftsSeq n a c a a b ||
  threeShiftsSeq n a b a c a || threeShiftsSeq n a c a b a ||
  threeShiftsSeq n a b c a a || threeShiftsSeq n a c b a a ||
  threeShiftsSeq n b a a a c || threeShiftsSeq n c a a a b ||
  threeShiftsSeq n b a a c a || threeShiftsSeq n c a a b a ||
  threeShiftsSeq n b a c a a || threeShiftsSeq n c a b a a ||
  threeShiftsSeq n b c a a a || threeShiftsSeq n c b a a a

private def anyPermThreeShifts4 (n a b c : Nat) : Bool :=
  threeShiftsSeq n a a b b c || threeShiftsSeq n a a b c b ||
  threeShiftsSeq n a a c b b || threeShiftsSeq n a b a b c ||
  threeShiftsSeq n a b a c b || threeShiftsSeq n a b b a c ||
  threeShiftsSeq n a b b c a || threeShiftsSeq n a b c a b ||
  threeShiftsSeq n a b c b a || threeShiftsSeq n a c a b b ||
  threeShiftsSeq n a c b a b || threeShiftsSeq n a c b b a ||
  threeShiftsSeq n b a a b c || threeShiftsSeq n b a a c b ||
  threeShiftsSeq n b a b a c || threeShiftsSeq n b a b c a ||
  threeShiftsSeq n b a c a b || threeShiftsSeq n b a c b a ||
  threeShiftsSeq n b b a a c || threeShiftsSeq n b b a c a ||
  threeShiftsSeq n b b c a a || threeShiftsSeq n b c a a b ||
  threeShiftsSeq n b c a b a || threeShiftsSeq n b c b a a ||
  threeShiftsSeq n c a a b b || threeShiftsSeq n c a b a b ||
  threeShiftsSeq n c a b b a || threeShiftsSeq n c b a a b ||
  threeShiftsSeq n c b a b a || threeShiftsSeq n c b b a a

/-- True iff `(sh, n, a, b)` is one of the 5 surviving 1-orbit records. -/
private def isOneOrbitSurvivor (sh n a b : Nat) : Bool :=
  (sh == 0 && n == 11 && a == 2) ||
  (sh == 0 && n == 12 && a == 7) ||
  (sh == 0 && n == 16 && a == 3) ||
  (sh == 0 && n == 17 && a == 10) ||
  (sh == 1 && n == 19 && a == 4 && b == 2)

/-- Complete pure-GMP check of ALL 5 shapes for 1-orbit (`n ≤ 22, 38, 46, 50, 54`). -/
private def checkOneOrbitShape0 : Bool :=
  forallNat (fun dn =>
    let n := dn + 6
    forallNat (fun a =>
      if !step1Ok n a || (5 * a + 1) % n != 0 then true
      else twoPar1 n a || anyPermThreeShifts0 n a || isOneOrbitSurvivor 0 n a a) n) 17

private def checkOneOrbitShape1 : Bool :=
  forallNat (fun dn =>
    let n := dn + 6
    forallNat (fun a =>
      if !step1Ok n a then true
      else
        let b := (n + n - 1 - (4 * a) % n) % n
        if !step1Ok n b || b == a then true
        else !step2Ok n a b || twoPar2 n a b ||
          anyPermThreeShifts1 n a b || isOneOrbitSurvivor 1 n a b) n) 33

private def checkOneOrbitShape2 : Bool :=
  forallNat (fun dn =>
    let n := dn + 6
    let opts := (List.range n).filter (step1Ok n)
    opts.all fun a =>
      opts.all fun b =>
        if b == a || (3 * a + 2 * b + 1) % n != 0 then true
        else !step2Ok n a b || twoPar2 n a b || anyPermThreeShifts2 n a b) 41

private def checkOneOrbitShape3 : Bool :=
  forallNat (fun dn =>
    let n := dn + 6
    let opts := (List.range n).filter (step1Ok n)
    opts.all fun a =>
      opts.all fun b =>
        if b == a || !step2Ok n a b then true
        else
          let c := (n + n - 1 - (3 * a + b) % n) % n
          if c ≤ b || c == a || !step1Ok n c then true
          else !step2Ok n a c || !step2Ok n b c ||
            ret5ThreeMix n a b c || sel6ThreeMix n a b c ||
            twoPar3 n a b c || anyPermThreeShifts3 n a b c) 45

private def checkOneOrbitShape4 : Bool :=
  forallNat (fun dn =>
    let n := dn + 6
    let opts := (List.range n).filter (step1Ok n)
    opts.all fun a =>
      opts.all fun b =>
        if b ≤ a || !step2Ok n a b then true
        else
          let c := (n + n - 1 - (2 * a + 2 * b) % n) % n
          if c == a || c == b || !step1Ok n c then true
          else !step2Ok n a c || !step2Ok n b c ||
            ret5ThreeMix n a b c || sel6ThreeMix n a b c ||
            twoPar3 n a b c || anyPermThreeShifts4 n a b c) 49

private theorem oneOrbit_shape0_cert : checkOneOrbitShape0 = true := by decide +kernel
private theorem oneOrbit_shape1_cert : checkOneOrbitShape1 = true := by decide +kernel
private theorem oneOrbit_shape2_cert : checkOneOrbitShape2 = true := by decide +kernel
private theorem oneOrbit_shape3_cert : checkOneOrbitShape3 = true := by decide +kernel
private theorem oneOrbit_shape4_cert : checkOneOrbitShape4 = true := by decide +kernel

/-! ### 2.2: 2-Orbit Quotient & Lifted Pure-GMP Certificates -/

/-- Zero-loop abelian mixed return of length `≤ 5` using `t ∈ {1, 2}` crossing pairs and internal
steps `{1, c, d2}` modulo `h`. -/
private def crossRet5One (h c d2 p : Nat) : Bool :=
  hitRange h 3 (p % h) ||
  hitRange h 2 ((p + c) % h) || hitRange h 2 ((p + d2) % h) ||
  hitRange h 1 ((p + 2 * c) % h) || hitRange h 1 ((p + c + d2) % h) ||
  hitRange h 1 ((p + 2 * d2) % h) ||
  (p + 3 * c) % h == 0 || (p + 2 * c + d2) % h == 0 ||
  (p + c + 2 * d2) % h == 0 || (p + 3 * d2) % h == 0

private def crossRet5Pair (h c d2 p1 p2 : Nat) : Bool :=
  let s := (p1 + p2) % h
  hitRange h 1 s || (s + c) % h == 0 || (s + d2) % h == 0

private def crossRet6One (h c d2 p : Nat) : Bool :=
  p % h == 0 ||
  (p + c) % h == 0 || (p + d2) % h == 0 ||
  (p + 2 * c) % h == 0 || (p + c + d2) % h == 0 || (p + 2 * d2) % h == 0 ||
  (p + 3 * c) % h == 0 || (p + 2 * c + d2) % h == 0 ||
  (p + c + 2 * d2) % h == 0 || (p + 3 * d2) % h == 0 ||
  (p + 4 * c) % h == 0 || (p + 3 * c + d2) % h == 0 ||
  (p + 2 * c + 2 * d2) % h == 0 || (p + c + 3 * d2) % h == 0 || (p + 4 * d2) % h == 0

private def crossRet6Pair (h c d2 p1 p2 : Nat) : Bool :=
  let s := (p1 + p2) % h
  s == 0 || (s + c) % h == 0 || (s + d2) % h == 0 ||
  (s + 2 * c) % h == 0 || (s + c + d2) % h == 0 || (s + 2 * d2) % h == 0

/-- Single-pair `crossRet` (for `XXXXY` and `XXXYY`, `pairs = [p]`). -/
private def crossRetSingle (h c d p : Nat) : Bool :=
  let d2 := if d == 0 then c else d
  p == 1 || crossRet5One h c d2 p || crossRet5Pair h c d2 p p ||
  crossRet6One h c d2 p || crossRet6Pair h c d2 p p || (3 * p) % h == 0

/-- Two-pair `crossRet` (for `XXYXY` `b`-prefilter, `d = 0`, `pairs = [p1, p2]`). -/
private def crossRetTwo (h c p1 p2 : Nat) : Bool :=
  p1 == 1 || p2 == 1 ||
  crossRet5One h c c p1 || crossRet5One h c c p2 ||
  crossRet5Pair h c c p1 p1 || crossRet5Pair h c c p1 p2 || crossRet5Pair h c c p2 p2 ||
  crossRet6One h c c p1 || crossRet6One h c c p2 ||
  crossRet6Pair h c c p1 p1 || crossRet6Pair h c c p1 p2 || crossRet6Pair h c c p2 p2 ||
  (3 * p1) % h == 0 || (2 * p1 + p2) % h == 0 || (p1 + 2 * p2) % h == 0 || (3 * p2) % h == 0

/-- Four-pair incremental `crossRet` (for `XXYXY` `e`-loop, where `[p0, p3]` already passed
`crossRetTwo`, testing new pairs `p1, p2` and all cross-sums!). -/
private def crossRetFourInc (h c p0 p1 p2 p3 : Nat) : Bool :=
  p1 == 1 || p2 == 1 ||
  crossRet5One h c c p1 || crossRet5One h c c p2 ||
  crossRet5Pair h c c p1 p1 || crossRet5Pair h c c p2 p2 || crossRet5Pair h c c p1 p2 ||
  crossRet5Pair h c c p0 p1 || crossRet5Pair h c c p0 p2 ||
  crossRet5Pair h c c p3 p1 || crossRet5Pair h c c p3 p2 ||
  crossRet6One h c c p1 || crossRet6One h c c p2 ||
  crossRet6Pair h c c p1 p1 || crossRet6Pair h c c p2 p2 || crossRet6Pair h c c p1 p2 ||
  crossRet6Pair h c c p0 p1 || crossRet6Pair h c c p0 p2 ||
  crossRet6Pair h c c p3 p1 || crossRet6Pair h c c p3 p2 ||
  (3 * p1) % h == 0 || (3 * p2) % h == 0 ||
  (2 * p1 + p2) % h == 0 || (p1 + 2 * p2) % h == 0 ||
  (2 * p0 + p1) % h == 0 || (2 * p0 + p2) % h == 0 ||
  (2 * p3 + p1) % h == 0 || (2 * p3 + p2) % h == 0 ||
  (p0 + 2 * p1) % h == 0 || (p0 + 2 * p2) % h == 0 ||
  (p3 + 2 * p1) % h == 0 || (p3 + 2 * p2) % h == 0 ||
  (p0 + p1 + p2) % h == 0 || (p3 + p1 + p2) % h == 0 ||
  (p0 + p3 + p1) % h == 0 || (p0 + p3 + p2) % h == 0

/-- Check whether a list of `Nat`s is nodup. -/
private def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupNat xs

/-- Zero-allocation 3-shift check for `(4, 2)` and `(3, 3)` 2-orbit residue sets modulo `h`. -/
private def notIn2 (x a b : Nat) : Bool := x != a && x != b
private def notIn3 (x a b c : Nat) : Bool := x != a && x != b && x != c
private def notIn4 (x a b c d : Nat) : Bool := x != a && x != b && x != c && x != d

private def disj42 (h x0 x1 x2 x3 y0 y1 d : Nat) : Bool :=
  notIn4 ((x0 + d) % h) x0 x1 x2 x3 && notIn4 ((x1 + d) % h) x0 x1 x2 x3 &&
  notIn4 ((x2 + d) % h) x0 x1 x2 x3 && notIn4 ((x3 + d) % h) x0 x1 x2 x3 &&
  notIn2 ((y0 + d) % h) y0 y1 && notIn2 ((y1 + d) % h) y0 y1

private def findD2Up42 (h x0 x1 x2 x3 y0 y1 d1 d2 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj42 h x0 x1 x2 x3 y0 y1 d2 && disj42 h x0 x1 x2 x3 y0 y1 (d2 - d1) then true
    else findD2Up42 h x0 x1 x2 x3 y0 y1 d1 (d2 + 1) fuel

private def findD1Up42 (h x0 x1 x2 x3 y0 y1 d1 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj42 h x0 x1 x2 x3 y0 y1 d1 && findD2Up42 h x0 x1 x2 x3 y0 y1 d1 (d1 + 1) fuel then true
    else findD1Up42 h x0 x1 x2 x3 y0 y1 (d1 + 1) fuel

private def fastThreeShifts42 (h x0 x1 x2 x3 y0 y1 : Nat) : Bool :=
  x0 != x1 && x0 != x2 && x0 != x3 && x1 != x2 && x1 != x3 && x2 != x3 && y0 != y1 &&
  findD1Up42 h x0 x1 x2 x3 y0 y1 1 (h - 1)

private def disj33 (h x0 x1 x2 y0 y1 y2 d : Nat) : Bool :=
  notIn3 ((x0 + d) % h) x0 x1 x2 && notIn3 ((x1 + d) % h) x0 x1 x2 &&
  notIn3 ((x2 + d) % h) x0 x1 x2 &&
  notIn3 ((y0 + d) % h) y0 y1 y2 && notIn3 ((y1 + d) % h) y0 y1 y2 &&
  notIn3 ((y2 + d) % h) y0 y1 y2

private def findD2Up33 (h x0 x1 x2 y0 y1 y2 d1 d2 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj33 h x0 x1 x2 y0 y1 y2 d2 && disj33 h x0 x1 x2 y0 y1 y2 (d2 - d1) then true
    else findD2Up33 h x0 x1 x2 y0 y1 y2 d1 (d2 + 1) fuel

private def findD1Up33 (h x0 x1 x2 y0 y1 y2 d1 : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if disj33 h x0 x1 x2 y0 y1 y2 d1 && findD2Up33 h x0 x1 x2 y0 y1 y2 d1 (d1 + 1) fuel then true
    else findD1Up33 h x0 x1 x2 y0 y1 y2 (d1 + 1) fuel

private def fastThreeShifts33 (h x0 x1 x2 y0 y1 y2 : Nat) : Bool :=
  x0 != x1 && x0 != x2 && x1 != x2 && y0 != y1 && y0 != y2 && y1 != y2 &&
  findD1Up33 h x0 x1 x2 y0 y1 y2 1 (h - 1)

/-- Quotient adjacency on `0..2h-1` (`0..h-1` is `X`, `h..2h-1` is `Y`). -/
private def quotAdj (h c d : Nat) (xy yx : List Nat) (u v : Nat) : Bool :=
  if u < h then
    if v < h then v == (u + 1) % h || v == (u + c) % h
    else
      let j := v - h
      j < h && xy.contains ((j + h - u) % h)
  else
    let j := u - h
    if j < h then
      if v < h then yx.contains ((v + h - j) % h)
      else
        let j2 := v - h
        j2 < h && (j2 == (j + 1) % h || (d != 0 && j2 == (j + d) % h))
    else false

/-- Check a single directed 6-cycle list in adjacency `adj` on `0..bound-1`. -/
private def isSixCycleIn (bound : Nat) (adj : Nat → Nat → Bool) (cy : List Nat) : Bool :=
  match cy with
  | [v0, v1, v2, v3, v4, v5] =>
    v0 < bound && v1 < bound && v2 < bound && v3 < bound && v4 < bound && v5 < bound &&
    listNodupNat [v0, v1, v2, v3, v4, v5] &&
    adj v0 v1 && adj v1 v2 && adj v2 v3 && adj v3 v4 && adj v4 v5 && adj v5 v0
  | _ => false

/-- Check that `cs` consists of 3 pairwise vertex-disjoint 6-cycles in `adj` on `0..bound-1`. -/
private def isThreeDisjSixCycles (bound : Nat) (adj : Nat → Nat → Bool)
    (cs : List (List Nat)) : Bool :=
  match cs with
  | [c1, c2, c3] =>
    isSixCycleIn bound adj c1 && isSixCycleIn bound adj c2 && isSixCycleIn bound adj c3 &&
    listNodupNat (c1 ++ c2 ++ c3)
  | _ => false

/-- Check that `cs` consists of 3 pairwise disjoint mixed quotient 6-cycles each starting in `X`
(`< h`) and ending in `Y` (`≥ h`). -/
private def isThreeDisjMixedQuot (h c d : Nat) (xy yx : List Nat)
    (cs : List (List Nat)) : Bool :=
  isThreeDisjSixCycles (2 * h) (quotAdj h c d xy yx) cs &&
  cs.all fun cy =>
    match cy with
    | [v0, _, _, _, _, v5] => v0 < h && h ≤ v5
    | _ => false

/-- The 34 quotient 3-cycle witnesses covering all non-surviving 2-orbit quotient templates. -/
private def qWits2 : List (Nat × Nat × Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 9, 7, 0, 0, 5, [[0, 1, 2, 11, 12, 13], [3, 4, 5, 14, 15, 16], [6, 7, 8, 17, 9, 10]]),
  (2, 9, 7, 0, 0, 5, [[0, 1, 2, 11, 12, 13], [3, 4, 5, 14, 15, 16], [6, 7, 8, 17, 9, 10]]),
  (1, 11, 2, 2, 0, 4, [[0, 1, 3, 5, 7, 18], [2, 4, 6, 8, 9, 20], [10, 21, 11, 13, 15, 17]]),
  (2, 11, 6, 0, 0, 2, [[0, 1, 7, 18, 9, 20], [2, 13, 4, 10, 21, 11], [5, 6, 17, 8, 3, 14]]),
  (2, 12, 5, 0, 0, 3, [[0, 1, 6, 18, 9, 21], [2, 7, 19, 10, 22, 23], [8, 20, 11, 4, 5, 17]]),
  (1, 13, 3, 3, 0, 3, [[0, 1, 4, 7, 10, 23], [2, 3, 6, 9, 12, 25], [5, 8, 11, 24, 14, 15]]),
  (1, 13, 4, 2, 0, 2, [[0, 1, 5, 9, 22, 24], [7, 11, 2, 3, 16, 18], [4, 8, 12, 25, 13, 15]]),
  (1, 13, 11, 7, 0, 9, [[0, 1, 2, 3, 4, 17], [5, 6, 7, 8, 9, 22], [10, 11, 12, 25, 13, 14]]),
  (2, 13, 6, 0, 0, 3, [[0, 1, 7, 20, 10, 23], [2, 3, 9, 22, 12, 25], [8, 21, 11, 4, 5, 18]]),
  (2, 13, 7, 0, 0, 9, [[0, 1, 2, 3, 4, 17], [5, 6, 7, 8, 9, 22], [10, 11, 12, 25, 13, 14]]),
  (2, 13, 11, 0, 0, 5, [[0, 1, 2, 3, 4, 17], [5, 6, 7, 8, 9, 22], [10, 11, 12, 25, 13, 14]]),
  (2, 13, 11, 0, 4, 5, [[0, 1, 2, 3, 4, 21], [5, 6, 7, 8, 9, 13], [10, 11, 12, 16, 17, 18]]),
  (2, 13, 11, 0, 0, 7, [[0, 1, 12, 25, 6, 19], [2, 3, 16, 10, 8, 21], [4, 17, 11, 9, 22, 23]]),
  (2, 13, 11, 0, 0, 9, [[0, 1, 2, 3, 4, 17], [5, 6, 7, 8, 9, 22], [10, 11, 12, 25, 13, 14]]),
  (2, 13, 11, 0, 9, 9, [[0, 1, 2, 3, 4, 17], [5, 6, 7, 8, 9, 22], [10, 11, 12, 25, 13, 14]]),
  (2, 15, 2, 0, 0, 4, [[0, 1, 3, 5, 7, 22], [2, 4, 19, 8, 9, 24], [6, 21, 10, 11, 13, 28]]),
  (2, 15, 2, 0, 0, 8, [[0, 1, 3, 5, 7, 22], [2, 4, 19, 8, 9, 24], [6, 21, 10, 11, 13, 28]]),
  (2, 15, 8, 0, 0, 2, [[0, 1, 2, 3, 11, 26], [4, 5, 13, 28, 29, 15], [14, 7, 8, 9, 10, 25]]),
  (2, 15, 8, 0, 0, 4, [[0, 1, 2, 3, 11, 26], [4, 5, 13, 28, 29, 15], [14, 7, 8, 9, 10, 25]]),
  (2, 15, 11, 0, 0, 9, [[0, 1, 12, 27, 6, 21], [2, 3, 14, 29, 8, 23], [4, 19, 13, 9, 10, 25]]),
  (2, 16, 7, 0, 0, 3, [[0, 1, 8, 24, 11, 27], [2, 3, 10, 26, 13, 29], [4, 5, 12, 28, 15, 31]]),
  (2, 16, 7, 0, 0, 5, [[0, 1, 8, 24, 11, 27], [2, 3, 10, 26, 13, 29], [4, 5, 12, 28, 15, 31]]),
  (2, 17, 4, 0, 0, 10, [[0, 1, 2, 3, 7, 24], [4, 5, 6, 10, 11, 28], [8, 9, 13, 14, 15, 32]]),
  (2, 17, 8, 0, 15, 5, [[0, 1, 9, 24, 12, 29], [2, 3, 11, 26, 14, 31], [4, 5, 13, 28, 16, 33]]),
  (2, 17, 9, 0, 0, 13, [[0, 1, 2, 3, 4, 21], [5, 6, 7, 8, 9, 26], [10, 11, 12, 13, 14, 31]]),
  (2, 17, 11, 0, 0, 13, [[0, 1, 2, 3, 4, 21], [5, 6, 7, 8, 9, 26], [10, 11, 12, 13, 14, 31]]),
  (2, 17, 13, 0, 0, 11, [[0, 1, 14, 10, 6, 23], [2, 3, 16, 12, 8, 25], [4, 21, 13, 9, 26, 27]]),
  (2, 17, 15, 0, 4, 5, [[0, 1, 2, 3, 4, 25], [5, 6, 7, 8, 9, 30], [10, 11, 12, 13, 14, 18]]),
  (2, 17, 15, 0, 8, 5, [[0, 1, 2, 3, 4, 29], [5, 6, 7, 8, 9, 17], [10, 11, 12, 13, 14, 22]]),
  (2, 17, 15, 0, 13, 9, [[0, 1, 2, 3, 4, 21], [5, 6, 7, 8, 9, 26], [10, 11, 12, 13, 14, 31]]),
  (2, 17, 15, 0, 13, 11, [[0, 1, 16, 29, 6, 23], [2, 3, 20, 14, 12, 25], [4, 17, 11, 9, 10, 27]]),
  (2, 17, 15, 0, 13, 13, [[0, 1, 2, 3, 4, 21], [5, 6, 7, 8, 9, 26], [10, 11, 12, 13, 14, 31]]),
  (2, 19, 2, 0, 4, 8, [[0, 1, 3, 5, 7, 30], [2, 4, 6, 8, 9, 32], [10, 11, 13, 15, 17, 21]]),
  (2, 19, 10, 0, 17, 6, [[0, 1, 2, 3, 13, 32], [4, 5, 6, 7, 17, 36], [8, 18, 37, 19, 20, 21]])
]

private def hasQWit (w h c d e b : Nat) (xy yx : List Nat) : Bool :=
  qWits2.any fun r =>
    r.1 == w && r.2.1 == h && r.2.2.1 == c && r.2.2.2.1 == d &&
    r.2.2.2.2.1 == e && r.2.2.2.2.2.1 == b &&
    isThreeDisjMixedQuot h c d xy yx r.2.2.2.2.2.2

/-- The 3 surviving quotient templates `(h, c, yx)`: `(9, 2, 2)`, `(11, 2, 4)`, `(13, 3, 3)`. -/
private def isQuotSurvivor (h c yx0 : Nat) : Bool :=
  (h == 9 && c == 2 && yx0 == 2) ||
  (h == 11 && c == 2 && yx0 == 4) ||
  (h == 13 && c == 3 && yx0 == 3)

private def checkTwoOrbitQuotWord0 : Bool :=
  forallNat (fun dh =>
    let h := dh + 5
    forallNat (fun c =>
      if c == 0 || gcdFuel 32 c h != 1 then true
      else
        let b1 := (h + h - 1 - (3 * c) % h) % h
        crossRetSingle h c 0 b1 ||
        fastThreeShifts42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 ||
        hasQWit 0 h c 0 0 b1 [0] [b1] ||
        isQuotSurvivor h c b1) h) 14

private def checkTwoOrbitQuotWord1 : Bool :=
  forallNat (fun dh =>
    let h := dh + 5
    forallNat (fun c =>
      if c == 0 || gcdFuel 32 c h != 1 then true
      else
        forallNat (fun d =>
          if d == 0 || gcdFuel 32 d h != 1 then true
          else
            let b1 := (h + h - 1 - (2 * c + d) % h) % h
            crossRetSingle h c d b1 ||
            fastThreeShifts33 h 0 c ((2 * c) % h) 0 d ((d + 1) % h) ||
            hasQWit 1 h c d 0 b1 [0] [b1] ||
            isQuotSurvivor h c b1) h) h) 18

private def checkTwoOrbitQuotWord2 : Bool :=
  forallNat (fun dh =>
    let h := dh + 5
    forallNat (fun c =>
      if c == 0 || gcdFuel 32 c h != 1 then true
      else
        forallNat (fun b =>
          let b2 := (h + h - 1 - (c + b) % h) % h
          if crossRetTwo h c b b2 then true
          else
            forallNat (fun e =>
              let b1 := (h + h - 1 - (c + b + e) % h) % h
              let eb := (e + b) % h
              crossRetFourInc h c b b1 eb b2 ||
              fastThreeShifts33 h 0 c ((c + b) % h) 0 eb ((eb + 1) % h) ||
              hasQWit 2 h c 0 e b [0, e] [b, b1] ||
              isQuotSurvivor h c b) h) h) h) 22

private theorem twoOrbit_quot0_cert : checkTwoOrbitQuotWord0 = true := by decide +kernel
private theorem twoOrbit_quot1_cert : checkTwoOrbitQuotWord1 = true := by decide +kernel
private theorem twoOrbit_quot2_cert : checkTwoOrbitQuotWord2 = true := by decide +kernel

/-- Lifted 2-orbit adjacency on `0..m+n-1` (`X = 0..m-1` with internal step `u`, `Y = m..m+n-1`,
`X → Y` offset `0 mod h`, `Y → X` offset `yx mod h`). -/
private def liftAdj (h u yx m n : Nat) (x y : Nat) : Bool :=
  if x < m then
    if y < m then y == (x + 1) % m || y == (x + u) % m
    else
      let j := y - m
      j < n && (j + m - x) % h == 0
  else
    let j := x - m
    if j < n then
      if y < m then (y + n - j) % h == yx
      else
        let j2 := y - m
        j2 < n && j2 == (j + 1) % n
    else false

/-- The 32 lifted 3-cycle witnesses covering ALL `(h, a, b, u) ≠ (11, 1, 1, 2)`. -/
private def lWits2 : List (Nat × Nat × Nat × List (List Nat)) := [
  (9, 2, 11, [[0, 1, 2, 3, 14, 7], [4, 5, 16, 9, 18, 11], [6, 17, 10, 19, 12, 13]]),
  (9, 3, 2, [[0, 1, 3, 5, 7, 34], [2, 4, 6, 8, 9, 27], [10, 11, 13, 15, 17, 35]]),
  (9, 3, 11, [[0, 1, 12, 23, 7, 34], [2, 3, 14, 25, 9, 27], [4, 15, 26, 10, 11, 29]]),
  (9, 4, 11, [[0, 1, 2, 3, 14, 25], [4, 5, 6, 7, 18, 29], [8, 9, 10, 11, 22, 33]]),
  (9, 4, 29, [[0, 1, 30, 23, 16, 43], [2, 3, 32, 25, 18, 36], [4, 5, 34, 27, 20, 38]]),
  (9, 5, 2, [[0, 1, 3, 5, 7, 52], [2, 4, 6, 8, 9, 45], [10, 11, 13, 15, 17, 53]]),
  (9, 5, 29, [[0, 1, 2, 3, 32, 16], [4, 5, 6, 7, 36, 20], [8, 9, 10, 11, 40, 24]]),
  (9, 5, 38, [[0, 1, 39, 32, 25, 52], [2, 3, 41, 34, 27, 45], [4, 5, 43, 36, 29, 47]]),
  (9, 6, 11, [[0, 1, 12, 23, 34, 61], [2, 3, 14, 25, 36, 54], [4, 5, 16, 27, 38, 56]]),
  (9, 6, 29, [[0, 1, 30, 5, 34, 61], [2, 3, 32, 7, 36, 54], [4, 33, 8, 9, 38, 56]]),
  (9, 6, 47, [[0, 1, 48, 41, 34, 61], [2, 3, 50, 43, 36, 54], [4, 5, 52, 45, 38, 56]]),
  (11, 1, 2, [[0, 1, 12, 5, 7, 18], [2, 4, 15, 16, 9, 20], [3, 25, 26, 8, 10, 21]]),
  (11, 2, 13, [[0, 1, 14, 5, 18, 9], [2, 3, 16, 7, 20, 11], [4, 17, 8, 21, 12, 13]]),
  (11, 3, 2, [[0, 1, 3, 5, 7, 40], [2, 4, 6, 8, 9, 42], [10, 11, 13, 15, 17, 39]]),
  (11, 3, 13, [[0, 1, 14, 27, 7, 20], [2, 3, 16, 29, 9, 22], [4, 5, 18, 31, 11, 24]]),
  (11, 4, 13, [[0, 1, 14, 27, 40, 51], [2, 3, 16, 29, 42, 53], [4, 5, 49, 9, 22, 35]]),
  (11, 4, 35, [[0, 1, 36, 27, 18, 9], [2, 3, 38, 29, 20, 11], [4, 5, 40, 31, 22, 13]]),
  (11, 5, 2, [[0, 1, 3, 5, 7, 62], [2, 4, 6, 8, 9, 64], [10, 11, 13, 15, 17, 61]]),
  (11, 5, 13, [[0, 1, 14, 27, 40, 62], [2, 3, 16, 29, 42, 64], [4, 5, 18, 31, 44, 55]]),
  (11, 5, 24, [[0, 1, 25, 49, 18, 62], [2, 3, 27, 51, 20, 64], [4, 5, 29, 53, 22, 55]]),
  (11, 5, 46, [[0, 1, 47, 38, 29, 62], [2, 3, 49, 40, 31, 64], [4, 5, 51, 42, 33, 55]]),
  (11, 6, 13, [[0, 1, 14, 27, 40, 53], [2, 3, 16, 29, 42, 55], [4, 5, 18, 31, 44, 57]]),
  (11, 6, 35, [[0, 1, 36, 5, 40, 73], [2, 3, 38, 7, 42, 75], [4, 39, 8, 9, 44, 66]]),
  (13, 2, 3, [[0, 1, 4, 7, 10, 36], [2, 3, 6, 9, 12, 38], [5, 8, 11, 14, 15, 28]]),
  (13, 3, 16, [[0, 1, 17, 33, 10, 49], [2, 3, 19, 35, 12, 51], [4, 5, 21, 37, 14, 40]]),
  (13, 4, 3, [[0, 1, 4, 7, 10, 62], [2, 3, 6, 9, 12, 64], [5, 8, 11, 14, 15, 54]]),
  (13, 4, 29, [[0, 1, 30, 7, 36, 62], [2, 3, 32, 9, 38, 64], [4, 5, 34, 11, 40, 53]]),
  (13, 5, 3, [[0, 1, 4, 7, 10, 75], [2, 3, 6, 9, 12, 77], [5, 8, 11, 14, 15, 67]]),
  (13, 5, 29, [[0, 1, 30, 59, 23, 75], [2, 3, 32, 61, 25, 77], [4, 5, 34, 63, 27, 66]]),
  (13, 5, 42, [[0, 1, 43, 20, 62, 75], [2, 3, 45, 22, 64, 77], [4, 5, 47, 24, 76, 27]]),
  (13, 6, 29, [[0, 1, 30, 59, 10, 88], [2, 3, 32, 61, 12, 90], [4, 5, 34, 63, 14, 79]]),
  (13, 6, 55, [[0, 1, 56, 33, 10, 88], [2, 3, 58, 35, 12, 90], [4, 5, 60, 37, 14, 79]])
]

private def hasLWit (h a b u yx : Nat) : Bool :=
  let m := a * h
  let n := b * h
  lWits2.any fun r =>
    r.1 == h && r.2.1 == a && r.2.2.1 == u &&
    isThreeDisjSixCycles (m + n) (liftAdj h u yx m n) r.2.2.2

private def checkTwoOrbitLiftAll : Bool :=
  [(9, 2, 2), (11, 2, 4), (13, 3, 3)].all fun (h, c, yx) =>
    forallNat (fun da =>
      let a := da + 1
      let m := a * h
      forallNat (fun db =>
        let b := db + 1
        if gcdFuel 10 a b != 1 then true
        else
          forallNat (fun k =>
            let u := k * h + c
            if u < 2 || gcdFuel 80 u m != 1 || (6 * u) % m == 0 || ret5One m u then true
            else if h == 11 && a == 1 && b == 1 && u == 2 then true
            else hasLWit h a b u yx) a) 5) 6

private theorem twoOrbit_lift_cert : checkTwoOrbitLiftAll = true := by decide +kernel

/-! ### 2.3: Pure-GMP Source-Test Certificate for the 5 Non-`C₁₁` Survivors -/

/-- Reachability within `k` steps using explicit out-neighbor lists `outL`. -/
private def reachInList (outL : Nat → List Nat) : Nat → Nat → Nat → Bool
  | 0, x, y => x == y
  | k + 1, x, y => x == y || (outL x).any fun z => reachInList outL k z y

/-- Allowed edge test on `0..N-1` from skeleton out-lists `outL` and omitted map `fN`. -/
private def allowOfOut (N : Nat) (outL : Nat → List Nat) (fN : Nat → Nat) (x y : Nat) : Bool :=
  x != y &&
  !(reachInList outL 4 y x) &&
  !((outL y).contains (fN x)) &&
  forallNat (fun z => !((outL z).contains x && y == fN z)) N

/-- Precomputed adjacency lookup on `far` so `allowOfOut` is evaluated at most `|far|² ≤ 100` times. -/
private def lookupAdj (tbl : List (Nat × List Nat)) (x : Nat) : List Nat :=
  match tbl with
  | [] => []
  | (k, vs) :: rest => if k == x then vs else lookupAdj rest x

/-- Check that the precomputed `far`-adjacency table `tbl` has no simple 6-cycle `[v0, ..., v5]`
with `v0` minimal. -/
private def noSixCycleTbl (far : List Nat) (tbl : List (Nat × List Nat)) : Bool :=
  far.all fun v0 =>
    (lookupAdj tbl v0).all fun v1 => !(v0 < v1) ||
      (lookupAdj tbl v1).all fun v2 => !(v0 < v2 && v2 != v1) ||
        (lookupAdj tbl v2).all fun v3 => !(v0 < v3 && v3 != v1 && v3 != v2) ||
          (lookupAdj tbl v3).all fun v4 => !(v0 < v4 && v4 != v1 && v4 != v2 && v4 != v3) ||
            (lookupAdj tbl v4).all fun v5 => !(v0 < v5 && v5 != v1 && v5 != v2 &&
              v5 != v3 && v5 != v4 && (lookupAdj tbl v5).contains v0)

private def sourceCheckGraph (N : Nat) (outL : Nat → List Nat) (fN : Nat → Nat) (w : Nat) : Bool :=
  let far := (List.range N).filter fun v => !(reachInList outL 3 w v)
  let tbl := far.map fun x => (x, far.filter fun y => allowOfOut N outL fN x y)
  noSixCycleTbl far tbl

private def circOut (n : Nat) (steps : List Nat) (x : Nat) : List Nat :=
  steps.map fun s => (x + s) % n

private def ring22Out (x : Nat) : List Nat :=
  if x < 11 then [(x + 1) % 11, (x + 2) % 11, 11 + x]
  else
    let j := x - 11
    [11 + (j + 1) % 11, (j + 4) % 11]

private def ring22F (x : Nat) : Nat :=
  if x < 11 then (x + 1) % 11 else 11 + (x - 11 + 1) % 11

private def checkAllSourceTests : Bool :=
  sourceCheckGraph 12 (circOut 12 [1, 7]) (fun x => (x + 1) % 12) 0 &&
  sourceCheckGraph 16 (circOut 16 [1, 3]) (fun x => (x + 1) % 16) 0 &&
  sourceCheckGraph 17 (circOut 17 [1, 10]) (fun x => (x + 1) % 17) 0 &&
  sourceCheckGraph 19 (circOut 19 [1, 2, 4]) (fun x => (x + 1) % 19) 0 &&
  sourceCheckGraph 22 ring22Out ring22F 0 &&
  sourceCheckGraph 22 ring22Out ring22F 11

private theorem source_tests_cert : checkAllSourceTests = true := by decide +kernel

end RotationKernelCertificates

/-! ## Section 3: Kernel Soundness Bridges, Greedy Bounds, & Orbit Lifting -/

section KernelSoundnessAndOrbitReductions

open scoped Classical

/-! ### 3.1: Basic Pure-`Nat` Soundness Lemmas -/

private lemma forallNat_eq_true {f : Nat → Bool} {n : Nat} :
    forallNat f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [forallNat]
  | succ n ih =>
    simp only [forallNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ k hk
      by_cases hk' : k = n
      · subst hk'; exact hn
      · exact hlt k (by omega)
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

private lemma gcdFuel_eq_gcd : ∀ (fuel a b : Nat), b ≤ fuel → gcdFuel fuel a b = Nat.gcd a b
  | 0, a, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdFuel]
  | fuel + 1, a, 0, _ => by simp [gcdFuel]
  | fuel + 1, a, b + 1, hb => by
    simp only [gcdFuel]
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    rw [gcdFuel_eq_gcd fuel (b + 1) (a % (b + 1)) (by omega)]
    rw [Nat.gcd_comm a (b + 1), Nat.gcd_rec (b + 1) a, Nat.gcd_comm]

private lemma listNodupNat_sound : ∀ {l : List Nat}, listNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, listNodupNat_sound h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hc] at h; exact Bool.noConfusion h.1

private lemma listNodupNat_of_nodup : ∀ {l : List Nat}, l.Nodup → listNodupNat l = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, listNodupNat_of_nodup h.2⟩
    cases hc : xs.contains x
    · rfl
    · exact (h.1 (List.contains_iff_mem.mp hc)).elim

private lemma notIn2_iff (x a b : Nat) :
    notIn2 x a b = true ↔ ∀ y ∈ [a, b], x ≠ y := by
  simp only [notIn2, Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨h1, h2⟩ y hy => by rcases hy with rfl | rfl; exact h1; exact h2,
    fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩⟩

private lemma notIn3_iff (x a b c : Nat) :
    notIn3 x a b c = true ↔ ∀ y ∈ [a, b, c], x ≠ y := by
  simp only [notIn3, Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ y hy => by rcases hy with rfl | rfl | rfl; exact h1; exact h2; exact h3,
    fun h => ⟨⟨h a (Or.inl rfl), h b (Or.inr (Or.inl rfl))⟩, h c (Or.inr (Or.inr rfl))⟩⟩

private lemma notIn4_iff (x a b c d : Nat) :
    notIn4 x a b c d = true ↔ ∀ y ∈ [a, b, c, d], x ≠ y := by
  simp only [notIn4, Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ y hy => by
      rcases hy with rfl | rfl | rfl | rfl; exact h1; exact h2; exact h3; exact h4,
    fun h => ⟨⟨⟨h a (Or.inl rfl), h b (Or.inr (Or.inl rfl))⟩,
      h c (Or.inr (Or.inr (Or.inl rfl)))⟩, h d (Or.inr (Or.inr (Or.inr rfl)))⟩⟩

private lemma disj42_iff (h x0 x1 x2 x3 y0 y1 d : Nat) :
    disj42 h x0 x1 x2 x3 y0 y1 d = true ↔
      (∀ x ∈ [x0, x1, x2, x3], ∀ y ∈ [x0, x1, x2, x3], (x + d) % h ≠ y) ∧
      (∀ x ∈ [y0, y1], ∀ y ∈ [y0, y1], (x + d) % h ≠ y) := by
  simp only [disj42, Bool.and_eq_true, notIn4_iff, notIn2_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hy0⟩, hy1⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact h0; exact h1; exact h2; exact h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact hy0; exact hy1
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨⟨⟨hx x0 (by simp), hx x1 (by simp)⟩, hx x2 (by simp)⟩, hx x3 (by simp)⟩,
      hy y0 (by simp)⟩, hy y1 (by simp)⟩

private lemma disj33_iff (h x0 x1 x2 y0 y1 y2 d : Nat) :
    disj33 h x0 x1 x2 y0 y1 y2 d = true ↔
      (∀ x ∈ [x0, x1, x2], ∀ y ∈ [x0, x1, x2], (x + d) % h ≠ y) ∧
      (∀ x ∈ [y0, y1, y2], ∀ y ∈ [y0, y1, y2], (x + d) % h ≠ y) := by
  simp only [disj33, Bool.and_eq_true, notIn3_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hy0⟩, hy1⟩, hy2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact h0; exact h1; exact h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hy0; exact hy1; exact hy2
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨⟨⟨hx x0 (by simp), hx x1 (by simp)⟩, hx x2 (by simp)⟩,
      hy y0 (by simp)⟩, hy y1 (by simp)⟩, hy y2 (by simp)⟩

private lemma isSixCycleIn_mk {bound : Nat} {adj : Nat → Nat → Bool} {v0 v1 v2 v3 v4 v5 : Nat}
    (hb0 : v0 < bound) (hb1 : v1 < bound) (hb2 : v2 < bound)
    (hb3 : v3 < bound) (hb4 : v4 < bound) (hb5 : v5 < bound)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : adj v0 v1 = true) (h12 : adj v1 v2 = true) (h23 : adj v2 v3 = true)
    (h34 : adj v3 v4 = true) (h45 : adj v4 v5 = true) (h50 : adj v5 v0 = true) :
    isSixCycleIn bound adj [v0, v1, v2, v3, v4, v5] = true := by
  simp [isSixCycleIn, hb0, hb1, hb2, hb3, hb4, hb5, listNodupNat_of_nodup hnd,
    h01, h12, h23, h34, h45, h50]

private lemma hitRange_sound {n r s : Nat} (_hn : 0 < n) (hr : r < n) (hs : s < n)
    (h : hitRange n r s = true) : ∃ k₀ ≤ r, (s + k₀) % n = 0 := by
  simp only [hitRange, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | hge
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · refine ⟨n - s, by omega, ?_⟩
    have hsum : s + (n - s) = n := by omega
    rw [hsum, Nat.mod_self]

/-- Elementary `ZMod n` addition helper from `Nat` modulo. -/
private lemma zmod_natCast_eq_zero_of_mod {n : ℕ} [NeZero n] {x : ℕ} (h : x % n = 0) :
    (x : ZMod n) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero h

private lemma zmod_val_add_mod {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a + b).val = (a.val + b.val) % n :=
  ZMod.val_add a b

/-! ### 3.2: Generic Cycle & Closed-Walk Helpers -/

/-- Any vertex on a directed cycle has a predecessor on the cycle. -/
private lemma dicycle_has_pred {V : Type*} {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    {v : V} (hv : v ∈ c) : ∃ u ∈ c, D.adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpos : 0 < c.length := by omega
  let p := (i + c.length - 1) % c.length
  have hp : p < c.length := Nat.mod_lt _ hpos
  refine ⟨c[p]'hp, List.getElem_mem hp, ?_⟩
  have hstep := dicycle_adj_succ hc p hp
  have hmod : (p + 1) % c.length = i := by
    dsimp only [p]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hs : i + c.length - 1 + 1 = i + c.length := by omega
    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hget : c[(p + 1) % c.length]'(Nat.mod_lt _ hpos) = c[i]'hi := by congr 1
  rwa [hget] at hstep

/-- Build a directed walk from `getElem` adjacencies. -/
private lemma isDirWalk_of_getElem_kr {V : Type*} {D : Digraph V} :
    ∀ {l : List V},
      (∀ (i : ℕ) (hi : i + 1 < l.length), D.adj (l[i]'(by omega)) (l[i + 1]'hi)) →
      IsDirWalk D l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: r, h =>
    ⟨h 0 (by simp), isDirWalk_of_getElem_kr (l := b :: r) fun i hi => h (i + 1) (by simpa using hi)⟩

/-- Any nonempty closed walk of length `≤ 5` contradicts girth `≥ 6`. -/
private lemma no_closed_walk_le_five {V : Type*} {D : Digraph V}
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    {l : List V} (hne : l ≠ []) (hlen : l.length ≤ 5)
    (hw : IsDirWalk D l) (hcl : D.adj (l.getLast hne) (l.head hne)) : False := by
  obtain ⟨c, hc, hcle⟩ := exists_dirCycle_of_closed_walk hne hw hcl
  have h6 := hg6 c hc
  omega

/-- Any closed walk of length `6` in a girth-`≥ 6` digraph is automatically a simple `6`-cycle. -/
private lemma isDirCycle_of_closed_walk_len6 {V : Type*} {D : Digraph V}
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    {l : List V} (hlen : l.length = 6)
    (hw : IsDirWalk D l) (hcl : D.adj (l.getLast (by intro h; rw [h] at hlen; simp at hlen))
      (l.head (by intro h; rw [h] at hlen; simp at hlen))) :
    IsDirCycle D l := by
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hne, ?_, hw, hcl⟩
  by_contra hnd
  -- A repeated vertex splits out a strictly shorter closed walk of length `≤ 5`, contradicting `hg6`!
  obtain ⟨i, j, hij, heq⟩ : ∃ (i j : Fin l.length), i.1 < j.1 ∧ l[i.1]'i.2 = l[j.1]'j.2 := by
    by_contra hno
    push Not at hno
    apply hnd
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne_ab
    rcases Nat.lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
    · exact hno a b hlt hab
    · exact hno b a hgt hab.symm
  let sub : List V := List.ofFn fun t : Fin (j.1 - i.1) => l[i.1 + t.1]'(by omega)
  have hsub_len : sub.length = j.1 - i.1 := by simp [sub]
  have hsub_ne : sub ≠ [] := by intro h; rw [h] at hsub_len; simp at hsub_len; omega
  have hsub_w : IsDirWalk D sub := by
    refine isDirWalk_of_getElem_kr fun t ht => ?_
    have ht' : t + 1 < j.1 - i.1 := by simpa [sub] using ht
    simp only [sub, List.getElem_ofFn]
    have hstep := isDirWalk_adj_getElem hw (i.1 + t) (by omega)
    simpa [Nat.add_assoc] using hstep
  have hsub_cl : D.adj (sub.getLast hsub_ne) (sub.head hsub_ne) := by
    have hlast_eq : sub.getLast hsub_ne = l[j.1 - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [sub, List.length_ofFn, List.getElem_ofFn]
      congr 1; omega
    have hhd_eq : sub.head hsub_ne = l[i.1]'i.2 := by
      rw [List.head_eq_getElem]
      simp [sub]
    rw [hlast_eq, hhd_eq, heq]
    have hstep := isDirWalk_adj_getElem hw (j.1 - 1) (by omega)
    have h1 : j.1 - 1 + 1 = j.1 := by omega
    simpa [h1] using hstep
  exact no_closed_walk_le_five hg6 hsub_ne (by omega) hsub_w hsub_cl

/-- Any cycle in `H` of length `6` inside `W` (with zero arcs `A → W`) whose every consecutive arc
is selected contradicts `hno1`. -/
private lemma selected_closed_walk_len6_false {V : Type*} [DecidableEq V]
    {D : Digraph V} (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (f : V → V) {A : List V} {W : Finset V}
    (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    (hno1 : ¬ ∃ B : List V, IsAdmissibleCycle D 6 A B ∧ unselectedCount f B = 0)
    {l : List V} (hlen : l.length = 6)
    (hlW : ∀ x ∈ l, x ∈ W)
    (hsteps : ∀ (i : ℕ) (hi : i < 6),
      D.adj (l[i]'(by omega)) (l[(i + 1) % 6]'(by omega)) ∧
      l[(i + 1) % 6]'(by omega) ≠ f (l[i]'(by omega))) : False := by
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hw : IsDirWalk D l := isDirWalk_of_getElem_kr fun i hi => by
    have hmod : (i + 1) % 6 = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hst := (hsteps i (by omega)).1
    have hget : l[(i + 1) % 6]'(by omega) = l[i + 1]'hi := by congr 1
    rwa [hget] at hst
  have hcl : D.adj (l.getLast hne) (l.head hne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    have hst := (hsteps 5 (by omega)).1
    have h1 : l[l.length - 1]'(by omega) = l[5]'(by omega) := by congr 1; omega
    have h2 : l[0]'(by omega) = l[(5 + 1) % 6]'(by omega) := by congr 1
    rw [h1, h2]; exact hst
  have hcyc : IsDirCycle D l := isDirCycle_of_closed_walk_len6 hg6 hlen hw hcl
  have hadm : IsAdmissibleCycle D 6 A l :=
    ⟨hcyc, hlen, fun a ha b hb => hnoAW a ha b (hlW b hb)⟩
  have hunsel : unselectedCount f l = 0 := by
    rw [unselectedCount_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi6 : i.1 < 6 := by omega
    have hne_f := (hsteps i.1 hi6).2
    have hget1 : l[i.1]'i.2 = l[i.1]'(by omega) := rfl
    have hget2 : l[(i.1 + 1) % l.length]'(Nat.mod_lt _ (by omega)) =
        l[(i.1 + 1) % 6]'(by omega) := by
      congr 1; exact congrArg (fun m => (i.1 + 1) % m) hlen
    rw [hget1, hget2]; exact hne_f
  exact hno1 ⟨l, hadm, hunsel⟩

/-- Lifting 3 pairwise vertex-disjoint cycles in `W` (disjoint from `A`) yields `HasKDisjointDirCycles D 4`. -/
private lemma four_cycles_of_three_in_W {V : Type*} [DecidableEq V]
    {D : Digraph V} {A : List V} (hA : IsDirCycle D A)
    {W : Finset V} (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    {c₁ c₂ c₃ : List V} (hc₁ : IsDirCycle D c₁) (hc₂ : IsDirCycle D c₂) (hc₃ : IsDirCycle D c₃)
    (h1W : ∀ v ∈ c₁, v ∈ W) (h2W : ∀ v ∈ c₂, v ∈ W) (h3W : ∀ v ∈ c₃, v ∈ W)
    (hd12 : ∀ v, v ∈ c₁ → v ∉ c₂) (hd13 : ∀ v, v ∈ c₁ → v ∉ c₃) (hd23 : ∀ v, v ∈ c₂ → v ∉ c₃) :
    HasKDisjointDirCycles D 4 := by
  have hAW : ∀ a ∈ A, a ∉ W := fun a ha haW => by
    obtain ⟨p, hpA, hpa⟩ := dicycle_has_pred hA ha
    exact hnoAW p hpA a haW hpa
  exact (hasKDisjointDirCycles_iff_hasDisjointDirCycles D 4).mpr
    (hasDisjointDirCycles_four_of_quad hA hc₁ hc₂ hc₃
      (fun v hvA hv1 => hAW v hvA (h1W v hv1))
      (fun v hvA hv2 => hAW v hvA (h2W v hv2))
      (fun v hvA hv3 => hAW v hvA (h3W v hv3))
      hd12 hd13 hd23)

/-! ### 3.3: Greedy 3-Shift Cardinality Bound on `ZMod m` -/

/-- If a difference set `D ⊆ ZMod m` satisfies `2 * D.card < m` (`0 < m`), then there exist
`d₁, d₂ : ZMod m` such that `d₁ ∉ D`, `d₂ ∉ D`, and `d₂ - d₁ ∉ D`. -/
private lemma exists_three_disj_shifts_of_card_lt {m : ℕ} [NeZero m]
    (D : Finset (ZMod m)) (hlt : 2 * D.card < m) :
    ∃ d₁ d₂ : ZMod m, d₁ ∉ D ∧ d₂ ∉ D ∧ d₂ - d₁ ∉ D := by
  have hcardU : (Finset.univ : Finset (ZMod m)).card = m := by
    rw [Finset.card_univ, ZMod.card]
  have hne1 : (Finset.univ \ D).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardU]
    omega
  obtain ⟨d₁, hd₁⟩ := hne1
  have hd₁_notD : d₁ ∉ D := (Finset.mem_sdiff.mp hd₁).2
  let Dshift : Finset (ZMod m) := D.image (fun x => x + d₁)
  have hDshift_card : Dshift.card ≤ D.card := Finset.card_image_le
  have hbad_lt : (D ∪ Dshift).card < m := by
    have hu := Finset.card_union_le D Dshift
    omega
  have hne2 : (Finset.univ \ (D ∪ Dshift)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardU]
    omega
  obtain ⟨d₂, hd₂⟩ := hne2
  have hd₂_not : d₂ ∉ D ∪ Dshift := (Finset.mem_sdiff.mp hd₂).2
  refine ⟨d₁, d₂, hd₁_notD, fun h => hd₂_not (Finset.mem_union_left _ h), fun h => ?_⟩
  apply hd₂_not
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d₂ - d₁, h, sub_add_cancel d₂ d₁⟩)

/-- From `d₁, d₂ ∉ S - S` and `d₂ - d₁ ∉ S - S`, the three translates `S, S + d₁, S + d₂` are
pairwise disjoint. -/
private lemma translates_disj_of_diff {m : ℕ} [NeZero m] {S : Finset (ZMod m)}
    {d : ZMod m} (hd : d ∉ (S ×ˢ S).image (fun p => p.1 - p.2)) :
    ∀ x ∈ S, ∀ y ∈ S, x + d ≠ y := by
  intro x hx y hy hxy
  apply hd
  refine Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, ?_⟩
  rw [← hxy]; ring

/-! ### 3.4: 1-Orbit Soundness Lemmas -/

/-- Build a closed walk of length `steps.length` in `D` from a list of steps in `ZMod n` summing
to `0`. -/
private def walkFromSteps {V : Type*} {n : ℕ} [NeZero n] (e : ZMod n ↪ V) (start : ZMod n)
    (steps : List (ZMod n)) : List V :=
  (List.range steps.length).map fun k => e (start + (steps.take k).sum)

private lemma walkFromSteps_closed {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n]
    (e : ZMod n ↪ V) (start : ZMod n) (steps : List (ZMod n))
    (hne : steps ≠ [])
    (hsteps : ∀ s ∈ steps, ∀ i : ZMod n, D.adj (e i) (e (i + s)))
    (hsum : steps.sum = 0) :
    let l := walkFromSteps e start steps
    ∃ hneL : l ≠ [], l.length = steps.length ∧ IsDirWalk D l ∧
      D.adj (l.getLast hneL) (l.head hneL) ∧
      ∀ (i : ℕ) (hi : i < steps.length),
        l[i]'(by simp [l, walkFromSteps]; exact hi) = e (start + (steps.take i).sum) := by
  intro l
  have hlen : l.length = steps.length := by simp [l, walkFromSteps]
  have hpos : 0 < steps.length := List.length_pos_of_ne_nil hne
  have hneL : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hget : ∀ (i : ℕ) (hi : i < steps.length),
      l[i]'(by rw [hlen]; exact hi) = e (start + (steps.take i).sum) := fun i hi => by
    simp [l, walkFromSteps]
  have hw : IsDirWalk D l := isDirWalk_of_getElem_kr fun i hi => by
    have hi' : i + 1 < steps.length := by omega
    rw [hget i (by omega), hget (i + 1) hi']
    have htake : steps.take (i + 1) = steps.take i ++ [steps[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.sum_append, List.sum_singleton, ← add_assoc]
    exact hsteps (steps[i]'(by omega)) (List.getElem_mem _) _
  have hcl : D.adj (l.getLast hneL) (l.head hneL) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    have h1 : l[l.length - 1]'(by omega) = l[steps.length - 1]'(by rw [hlen]; omega) := by
      congr 1; omega
    have h2 : l[0]'(by omega) = l[0]'(by rw [hlen]; omega) := rfl
    rw [h1, h2, hget (steps.length - 1) (by omega), hget 0 hpos]
    simp only [List.take_zero, List.sum_nil, add_zero]
    have htake : steps.take (steps.length - 1) ++ [steps[steps.length - 1]'(by omega)] = steps := by
      have := List.take_succ_eq_append_getElem (l := steps) (i := steps.length - 1) (by omega)
      have hlen1 : steps.length - 1 + 1 = steps.length := by omega
      rw [hlen1, List.take_length] at this
      exact this.symm
    have hsum_eq : (steps.take (steps.length - 1)).sum + steps[steps.length - 1]'(by omega) = 0 := by
      rw [← List.sum_singleton (x := steps[steps.length - 1]'(by omega)), ← List.sum_append,
        htake, hsum]
    have hadj := hsteps (steps[steps.length - 1]'(by omega)) (List.getElem_mem _)
      (start + (steps.take (steps.length - 1)).sum)
    rwa [add_assoc, hsum_eq, add_zero] at hadj
  exact ⟨hneL, hlen, hw, hcl, hget⟩

/-- Soundness of nonnegative linear combination return of length `1 ≤ L ≤ 5` on a circulant. -/
private lemma no_circ_comb_le5 {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n]
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (e : ZMod n ↪ V) {a b c : ℕ}
    (h1 : ∀ i : ZMod n, D.adj (e i) (e (i + 1)))
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n))))
    (hc : ∀ i : ZMod n, D.adj (e i) (e (i + (c : ZMod n))))
    {k0 k1 k2 k3 : ℕ} (hpos : 1 ≤ k0 + k1 + k2 + k3) (hle : k0 + k1 + k2 + k3 ≤ 5)
    (hmod : (k0 + k1 * a + k2 * b + k3 * c) % n = 0) : False := by
  let steps : List (ZMod n) :=
    List.replicate k0 (1 : ZMod n) ++ List.replicate k1 (a : ZMod n) ++
    List.replicate k2 (b : ZMod n) ++ List.replicate k3 (c : ZMod n)
  have hlen : steps.length = k0 + k1 + k2 + k3 := by simp [steps]; omega
  have hne : steps ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hst : ∀ s ∈ steps, ∀ i : ZMod n, D.adj (e i) (e (i + s)) := by
    intro s hs i
    simp only [steps, List.mem_append, List.mem_replicate] at hs
    rcases hs with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact h1 i
    · exact ha i
    · exact hb i
    · exact hc i
  have hsum : steps.sum = 0 := by
    simp only [steps, List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one]
    have hcast : ((k0 : ZMod n) + (k1 : ZMod n) * (a : ZMod n) +
        (k2 : ZMod n) * (b : ZMod n) + (k3 : ZMod n) * (c : ZMod n)) =
        ((k0 + k1 * a + k2 * b + k3 * c : ℕ) : ZMod n) := by push_cast; ring
    rw [hcast]
    exact zmod_natCast_eq_zero_of_mod hmod
  obtain ⟨hneL, hlenL, hw, hcl, _⟩ := walkFromSteps_closed e 0 steps hne hst hsum
  exact no_closed_walk_le_five hg6 hneL (by omega) hw hcl

/-- Soundness of selected `6`-step linear combination on a circulant. -/
private lemma no_circ_sel6_comb {V : Type*} [DecidableEq V] {D : Digraph V} {n : ℕ} [NeZero n]
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (f : V → V) {A : List V} {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno1 : ¬ ∃ B : List V, IsAdmissibleCycle D 6 A B ∧ unselectedCount f B = 0)
    (e : ZMod n ↪ V) (heW : ∀ i : ZMod n, e i ∈ W)
    {a b c : ℕ}
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))) ∧ e (i + (a : ZMod n)) ≠ f (e i))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n))) ∧ e (i + (b : ZMod n)) ≠ f (e i))
    (hc : ∀ i : ZMod n, D.adj (e i) (e (i + (c : ZMod n))) ∧ e (i + (c : ZMod n)) ≠ f (e i))
    {k1 k2 k3 : ℕ} (h6 : k1 + k2 + k3 = 6)
    (hmod : (k1 * a + k2 * b + k3 * c) % n = 0) : False := by
  let steps : List (ZMod n) :=
    List.replicate k1 (a : ZMod n) ++ List.replicate k2 (b : ZMod n) ++
    List.replicate k3 (c : ZMod n)
  have hlen : steps.length = 6 := by simp [steps]; omega
  have hne : steps ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hst : ∀ s ∈ steps, ∀ i : ZMod n, D.adj (e i) (e (i + s)) ∧ e (i + s) ≠ f (e i) := by
    intro s hs i
    simp only [steps, List.mem_append, List.mem_replicate] at hs
    rcases hs with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact ha i
    · exact hb i
    · exact hc i
  have hsum : steps.sum = 0 := by
    simp only [steps, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    have hcast : ((k1 : ZMod n) * (a : ZMod n) + (k2 : ZMod n) * (b : ZMod n) +
        (k3 : ZMod n) * (c : ZMod n)) = ((k1 * a + k2 * b + k3 * c : ℕ) : ZMod n) := by
      push_cast; ring
    rw [hcast]
    exact zmod_natCast_eq_zero_of_mod hmod
  obtain ⟨_, hlenL, _, _, hget⟩ := walkFromSteps_closed e 0 steps hne (fun s hs i => (hst s hs i).1) hsum
  refine selected_closed_walk_len6_false hg6 f hnoAW hno1 (l := walkFromSteps e 0 steps)
    (by rw [hlenL, hlen]) (fun x hx => by
      simp only [walkFromSteps, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx; exact heW _) ?_
  intro i hi
  have hiL : i < steps.length := by omega
  have h1 : (walkFromSteps e 0 steps)[i]'(by rw [hlenL]; exact hiL) = e (0 + (steps.take i).sum) :=
    hget i hiL
  by_cases hi5 : i < 5
  · have hmod_eq : (i + 1) % 6 = i + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (walkFromSteps e 0 steps)[(i + 1) % 6]'(by rw [hlenL, hlen]; exact Nat.mod_lt _ (by omega)) =
        e (0 + (steps.take (i + 1)).sum) := by
      have hg : (walkFromSteps e 0 steps)[(i + 1) % 6]'(by rw [hlenL, hlen]; exact Nat.mod_lt _ (by omega)) =
          (walkFromSteps e 0 steps)[i + 1]'(by rw [hlenL]; omega) := by congr 1
      rw [hg]; exact hget (i + 1) (by omega)
    rw [h1, h2]
    have htake : steps.take (i + 1) = steps.take i ++ [steps[i]'hiL] :=
      List.take_succ_eq_append_getElem hiL
    rw [htake, List.sum_append, List.sum_singleton, ← add_assoc]
    exact hst (steps[i]'hiL) (List.getElem_mem hiL) _
  · have hi_eq : i = 5 := by omega
    subst hi_eq
    have h2 : (walkFromSteps e 0 steps)[(5 + 1) % 6]'(by rw [hlenL, hlen]; omega) = e 0 := by
      have hg := hget 0 (by omega)
      simpa using hg
    rw [h1, h2]
    have htake : steps.take 5 ++ [steps[5]'hiL] = steps := by
      have := List.take_succ_eq_append_getElem (l := steps) (i := 5) hiL
      have h6' : 5 + 1 = steps.length := by omega
      rw [h6', List.take_length] at this
      exact this.symm
    have hsum_eq : (steps.take 5).sum + steps[5]'hiL = 0 := by
      rw [← List.sum_singleton (x := steps[5]'hiL), ← List.sum_append, htake, hsum]
    have hres := hst (steps[5]'hiL) (List.getElem_mem hiL) (0 + (steps.take 5).sum)
    rwa [add_assoc, hsum_eq, add_zero] at hres

/-- Helper: extract `(k0 + s) % n = 0` from `hitRange n r (s % n) = true`. -/
private lemma hitRange_mod_sound {n r s : ℕ} (hn : 0 < n) (hr : r < n)
    (h : hitRange n r (s % n) = true) : ∃ k0 ≤ r, (k0 + s) % n = 0 := by
  obtain ⟨k0, hk0, hmod⟩ := hitRange_sound hn hr (Nat.mod_lt s hn) h
  refine ⟨k0, hk0, ?_⟩
  rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at *
  simpa [Nat.add_comm] using hmod

/-- Soundness of `ret5One n a = false` on a girth-`≥ 6` circulant (`6 ≤ n`). -/
private lemma ret5One_false_of_circ {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n] (hn6 : 6 ≤ n)
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (e : ZMod n ↪ V) {a : ℕ}
    (h1 : ∀ i : ZMod n, D.adj (e i) (e (i + 1)))
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n)))) :
    ret5One n a = false := by
  by_contra h
  have ht : ret5One n a = true := by cases hv : ret5One n a <;> simp_all
  simp only [ret5One, Bool.or_eq_true, beq_iff_eq] at ht
  have hn0 : 0 < n := by omega
  rcases ht with (((h1' | h2') | h3') | h4') | h5'
  · obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) h1'
    exact no_circ_comb_le5 hg6 e h1 ha ha ha (k0 := k0) (k1 := 1) (k2 := 0) (k3 := 0)
      (by omega) (by omega) (by simpa using hm)
  · obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) h2'
    exact no_circ_comb_le5 hg6 e h1 ha ha ha (k0 := k0) (k1 := 2) (k2 := 0) (k3 := 0)
      (by omega) (by omega) (by simpa using hm)
  · obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) h3'
    exact no_circ_comb_le5 hg6 e h1 ha ha ha (k0 := k0) (k1 := 3) (k2 := 0) (k3 := 0)
      (by omega) (by omega) (by simpa using hm)
  · obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) h4'
    exact no_circ_comb_le5 hg6 e h1 ha ha ha (k0 := k0) (k1 := 4) (k2 := 0) (k3 := 0)
      (by omega) (by omega) (by simpa using hm)
  · exact no_circ_comb_le5 hg6 e h1 ha ha ha (k0 := 0) (k1 := 5) (k2 := 0) (k3 := 0)
      (by omega) (by omega) (by simpa using h5')

/-- Soundness of `ret5TwoMix n a b = false` on a girth-`≥ 6` circulant (`6 ≤ n`). -/
private lemma ret5TwoMix_false_of_circ {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n] (hn6 : 6 ≤ n)
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (e : ZMod n ↪ V) {a b : ℕ}
    (h1 : ∀ i : ZMod n, D.adj (e i) (e (i + 1)))
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n)))) :
    ret5TwoMix n a b = false := by
  by_contra h
  have ht : ret5TwoMix n a b = true := by cases hv : ret5TwoMix n a b <;> simp_all
  simp only [ret5TwoMix, Bool.or_eq_true, beq_iff_eq] at ht
  have hn0 : 0 < n := by omega
  have hgo : ∀ (k1 k2 r : ℕ), 1 ≤ k1 + k2 → k1 + k2 + r ≤ 5 →
      hitRange n r ((k1 * a + k2 * b) % n) = true → False := fun k1 k2 r hp hl hr => by
    obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) hr
    exact no_circ_comb_le5 hg6 e h1 ha hb hb (k0 := k0) (k1 := k1) (k2 := k2) (k3 := 0)
      (by omega) (by omega) (by simpa [Nat.add_assoc] using hm)
  rcases ht with ((((((((h11 | h21) | h12) | h31) | h22) | h13) | h41) | h32) | h23) | h14
  · exact hgo 1 1 3 (by omega) (by omega) (by simpa using h11)
  · exact hgo 2 1 2 (by omega) (by omega) (by simpa using h21)
  · exact hgo 1 2 2 (by omega) (by omega) (by simpa using h12)
  · exact hgo 3 1 1 (by omega) (by omega) (by simpa using h31)
  · exact hgo 2 2 1 (by omega) (by omega) (by simpa using h22)
  · exact hgo 1 3 1 (by omega) (by omega) (by simpa using h13)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hb (k0 := 0) (k1 := 4) (k2 := 1) (k3 := 0)
      (by omega) (by omega) (by simpa using h41)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hb (k0 := 0) (k1 := 3) (k2 := 2) (k3 := 0)
      (by omega) (by omega) (by simpa using h32)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hb (k0 := 0) (k1 := 2) (k2 := 3) (k3 := 0)
      (by omega) (by omega) (by simpa using h23)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hb (k0 := 0) (k1 := 1) (k2 := 4) (k3 := 0)
      (by omega) (by omega) (by simpa using h14)

/-- Soundness of `ret5ThreeMix n a b c = false` on a girth-`≥ 6` circulant (`6 ≤ n`). -/
private lemma ret5ThreeMix_false_of_circ {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n] (hn6 : 6 ≤ n)
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (e : ZMod n ↪ V) {a b c : ℕ}
    (h1 : ∀ i : ZMod n, D.adj (e i) (e (i + 1)))
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n))))
    (hc : ∀ i : ZMod n, D.adj (e i) (e (i + (c : ZMod n)))) :
    ret5ThreeMix n a b c = false := by
  by_contra h
  have ht : ret5ThreeMix n a b c = true := by cases hv : ret5ThreeMix n a b c <;> simp_all
  simp only [ret5ThreeMix, Bool.or_eq_true, beq_iff_eq] at ht
  have hn0 : 0 < n := by omega
  have hgo : ∀ (k1 k2 k3 r : ℕ), 1 ≤ k1 + k2 + k3 → k1 + k2 + k3 + r ≤ 5 →
      hitRange n r ((k1 * a + k2 * b + k3 * c) % n) = true → False := fun k1 k2 k3 r hp hl hr => by
    obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hn0 (by omega) hr
    exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3)
      (by omega) (by omega) (by simpa [Nat.add_assoc] using hm)
  rcases ht with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · exact hgo 1 1 1 2 (by omega) (by omega) (by simpa using h1)
  · exact hgo 2 1 1 1 (by omega) (by omega) (by simpa using h2)
  · exact hgo 1 2 1 1 (by omega) (by omega) (by simpa using h3)
  · exact hgo 1 1 2 1 (by omega) (by omega) (by simpa using h4)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 3) (k2 := 1) (k3 := 1)
      (by omega) (by omega) (by simpa using h5)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 1) (k2 := 3) (k3 := 1)
      (by omega) (by omega) (by simpa using h6)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 1) (k2 := 1) (k3 := 3)
      (by omega) (by omega) (by simpa using h7)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 2) (k2 := 2) (k3 := 1)
      (by omega) (by omega) (by simpa using h8)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 2) (k2 := 1) (k3 := 2)
      (by omega) (by omega) (by simpa using h9)
  · exact no_circ_comb_le5 hg6 e h1 ha hb hc (k0 := 0) (k1 := 1) (k2 := 2) (k3 := 2)
      (by omega) (by omega) (by simpa using h10)

/-- Soundness of `sel6TwoMix` and `sel6ThreeMix` under `hg6` and `hno1`. -/
private lemma sel6TwoMix_false_of_circ {V : Type*} [DecidableEq V] {D : Digraph V} {n : ℕ}
    [NeZero n] (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (f : V → V) {A : List V} {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno1 : ¬ ∃ B : List V, IsAdmissibleCycle D 6 A B ∧ unselectedCount f B = 0)
    (e : ZMod n ↪ V) (heW : ∀ i : ZMod n, e i ∈ W) {a b : ℕ}
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))) ∧ e (i + (a : ZMod n)) ≠ f (e i))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n))) ∧ e (i + (b : ZMod n)) ≠ f (e i)) :
    sel6TwoMix n a b = false := by
  by_contra h
  have ht : sel6TwoMix n a b = true := by cases hv : sel6TwoMix n a b <;> simp_all
  simp only [sel6TwoMix, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with (((h51 | h42) | h33) | h24) | h15
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hb (k1 := 5) (k2 := 1) (k3 := 0)
      (by omega) (by simpa using h51)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hb (k1 := 4) (k2 := 2) (k3 := 0)
      (by omega) (by simpa using h42)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hb (k1 := 3) (k2 := 3) (k3 := 0)
      (by omega) (by simpa using h33)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hb (k1 := 2) (k2 := 4) (k3 := 0)
      (by omega) (by simpa using h24)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hb (k1 := 1) (k2 := 5) (k3 := 0)
      (by omega) (by simpa using h15)

private lemma sel6ThreeMix_false_of_circ {V : Type*} [DecidableEq V] {D : Digraph V} {n : ℕ}
    [NeZero n] (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (f : V → V) {A : List V} {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno1 : ¬ ∃ B : List V, IsAdmissibleCycle D 6 A B ∧ unselectedCount f B = 0)
    (e : ZMod n ↪ V) (heW : ∀ i : ZMod n, e i ∈ W) {a b c : ℕ}
    (ha : ∀ i : ZMod n, D.adj (e i) (e (i + (a : ZMod n))) ∧ e (i + (a : ZMod n)) ≠ f (e i))
    (hb : ∀ i : ZMod n, D.adj (e i) (e (i + (b : ZMod n))) ∧ e (i + (b : ZMod n)) ≠ f (e i))
    (hc : ∀ i : ZMod n, D.adj (e i) (e (i + (c : ZMod n))) ∧ e (i + (c : ZMod n)) ≠ f (e i)) :
    sel6ThreeMix n a b c = false := by
  by_contra h
  have ht : sel6ThreeMix n a b c = true := by cases hv : sel6ThreeMix n a b c <;> simp_all
  simp only [sel6ThreeMix, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 4) (k2 := 1) (k3 := 1) (by omega) (by simpa using h1)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 1) (k2 := 4) (k3 := 1) (by omega) (by simpa using h2)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 1) (k2 := 1) (k3 := 4) (by omega) (by simpa using h3)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 3) (k2 := 2) (k3 := 1) (by omega) (by simpa using h4)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 3) (k2 := 1) (k3 := 2) (by omega) (by simpa using h5)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 2) (k2 := 3) (k3 := 1) (by omega) (by simpa using h6)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 1) (k2 := 3) (k3 := 2) (by omega) (by simpa using h7)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 2) (k2 := 1) (k3 := 3) (by omega) (by simpa using h8)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 1) (k2 := 2) (k3 := 3) (by omega) (by simpa using h9)
  · exact no_circ_sel6_comb hg6 f hnoAW hno1 e heW ha hb hc (k1 := 2) (k2 := 2) (k3 := 2) (by omega) (by simpa using h10)

/-- Soundness of `twoPar1/2/3 = false` from unique common predecessor of selected arcs. -/
private lemma no_two_circ_parents {V : Type*} {D : Digraph V} {n : ℕ} [NeZero n]
    (f : V → V) (e : ZMod n ↪ V)
    (hpred_uniq : ∀ x y : V, D.adj x y → y ≠ f x →
      ∀ p₁ p₂ : V, D.adj p₁ x → D.adj p₁ y → D.adj p₂ x → D.adj p₂ y → p₁ = p₂)
    {s : ℕ} (hs : ∀ i : ZMod n, D.adj (e i) (e (i + (s : ZMod n))) ∧ e (i + (s : ZMod n)) ≠ f (e i))
    {x₁ x₂ : ℕ} (hx1 : x₁ < n) (hx2 : x₂ < n) (hne : x₁ ≠ x₂)
    (hax1 : ∀ i : ZMod n, D.adj (e i) (e (i + (x₁ : ZMod n))))
    (hax2 : ∀ i : ZMod n, D.adj (e i) (e (i + (x₂ : ZMod n))))
    (hax1s : ∀ i : ZMod n, D.adj (e i) (e (i + (((x₁ + s) % n : ℕ) : ZMod n))))
    (hax2s : ∀ i : ZMod n, D.adj (e i) (e (i + (((x₂ + s) % n : ℕ) : ZMod n)))) : False := by
  have hmod_cast : ∀ t : ℕ, (((t % n : ℕ) : ZMod n)) = (t : ZMod n) := fun t => by
    rw [ZMod.natCast_mod]
  have hp1_0 : D.adj (e (-(x₁ : ZMod n))) (e 0) := by
    have := hax1 (-(x₁ : ZMod n)); rwa [neg_add_cancel] at this
  have hp1_s : D.adj (e (-(x₁ : ZMod n))) (e (s : ZMod n)) := by
    have := hax1s (-(x₁ : ZMod n))
    rw [hmod_cast] at this; push_cast at this
    rwa [← add_assoc, neg_add_cancel, zero_add] at this
  have hp2_0 : D.adj (e (-(x₂ : ZMod n))) (e 0) := by
    have := hax2 (-(x₂ : ZMod n)); rwa [neg_add_cancel] at this
  have hp2_s : D.adj (e (-(x₂ : ZMod n))) (e (s : ZMod n)) := by
    have := hax2s (-(x₂ : ZMod n))
    rw [hmod_cast] at this; push_cast at this
    rwa [← add_assoc, neg_add_cancel, zero_add] at this
  have h0s := hs 0
  rw [zero_add] at h0s
  have heq := hpred_uniq (e 0) (e (s : ZMod n)) h0s.1 h0s.2 _ _ hp1_0 hp1_s hp2_0 hp2_s
  have hzeq : (x₁ : ZMod n) = (x₂ : ZMod n) := neg_inj.mp (e.injective heq)
  have hval := congrArg ZMod.val hzeq
  rw [ZMod.val_natCast_of_lt hx1, ZMod.val_natCast_of_lt hx2] at hval
  exact hne hval

/-- Soundness of `findD1Up6` → 3 pairwise vertex-disjoint 6-cycles in `W` → `HasKDisjointDirCycles D 4`. -/
private lemma disj6_sound {n p0 p1 p2 p3 p4 p5 d : ℕ}
    (hp0 : p0 < n) (hp1 : p1 < n) (hp2 : p2 < n) (hp3 : p3 < n) (hp4 : p4 < n) (hp5 : p5 < n)
    (hd : disj6 n p0 p1 p2 p3 p4 p5 d = true) :
    ∀ x ∈ [p0, p1, p2, p3, p4, p5], ∀ y ∈ [p0, p1, p2, p3, p4, p5], (x + d) % n ≠ y := by
  have hnot : ∀ x, notIn6 x p0 p1 p2 p3 p4 p5 = true → ∀ y ∈ [p0, p1, p2, p3, p4, p5], x ≠ y := by
    intro x hx y hy
    simp only [notIn6, Bool.and_eq_true, bne_iff_ne] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hx.1.1.1.1.1 | exact hx.1.1.1.1.2 | exact hx.1.1.1.2 |
              exact hx.1.1.2 | exact hx.1.2 | exact hx.2
  simp only [disj6, Bool.and_eq_true] at hd
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnot _ hd.1.1.1.1.1 y hy
  · exact hnot _ hd.1.1.1.1.2 y hy
  · exact hnot _ hd.1.1.1.2 y hy
  · exact hnot _ hd.1.1.2 y hy
  · exact hnot _ hd.1.2 y hy
  · exact hnot _ hd.2 y hy

private lemma findD2Up6_sound {n p0 p1 p2 p3 p4 p5 d1 : ℕ} :
    ∀ (d2 fuel : ℕ), findD2Up6 n p0 p1 p2 p3 p4 p5 d1 d2 fuel = true →
      ∃ d2', d2 ≤ d2' ∧ disj6 n p0 p1 p2 p3 p4 p5 d2' = true ∧
        disj6 n p0 p1 p2 p3 p4 p5 (d2' - d1) = true
  | _, 0, h => by simp [findD2Up6] at h
  | d2, fuel + 1, h => by
    simp only [findD2Up6] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨d2, le_refl _, hc.1, hc.2⟩
    · obtain ⟨d2', hle, h1, h2⟩ := findD2Up6_sound (d2 + 1) fuel h
      exact ⟨d2', by omega, h1, h2⟩

private lemma findD1Up6_sound {n p0 p1 p2 p3 p4 p5 : ℕ} :
    ∀ (d1 fuel : ℕ), findD1Up6 n p0 p1 p2 p3 p4 p5 d1 fuel = true →
      ∃ d1' d2', d1' < d2' ∧ disj6 n p0 p1 p2 p3 p4 p5 d1' = true ∧
        disj6 n p0 p1 p2 p3 p4 p5 d2' = true ∧
        disj6 n p0 p1 p2 p3 p4 p5 (d2' - d1') = true
  | _, 0, h => by simp [findD1Up6] at h
  | d1, fuel + 1, h => by
    simp only [findD1Up6] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨d2', hle, h2, h12⟩ := findD2Up6_sound (d1 + 1) fuel hc.2
      exact ⟨d1, d2', by omega, hc.1, h2, h12⟩
    · exact findD1Up6_sound (d1 + 1) fuel h

/-- Soundness of `threeShiftsSeq`: produces 4 disjoint cycles (`A` + 3 shifted 6-windows in `W`). -/
private lemma threeShiftsSeq_false {V : Type*} [DecidableEq V] {D : Digraph V} {n : ℕ} [NeZero n]
    (hn6 : 6 ≤ n) (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    {A : List V} (hA : IsDirCycle D A) {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno4 : ¬ HasKDisjointDirCycles D 4)
    (e : ZMod n ↪ V) (heW : ∀ i : ZMod n, e i ∈ W)
    (h1 : ∀ i : ZMod n, D.adj (e i) (e (i + 1)))
    {s0 s1 s2 s3 s4 : ℕ}
    (hs0 : ∀ i : ZMod n, D.adj (e i) (e (i + (s0 : ZMod n))))
    (hs1 : ∀ i : ZMod n, D.adj (e i) (e (i + (s1 : ZMod n))))
    (hs2 : ∀ i : ZMod n, D.adj (e i) (e (i + (s2 : ZMod n))))
    (hs3 : ∀ i : ZMod n, D.adj (e i) (e (i + (s3 : ZMod n))))
    (hs4 : ∀ i : ZMod n, D.adj (e i) (e (i + (s4 : ZMod n))))
    (hsum : (s0 + s1 + s2 + s3 + s4 + 1) % n = 0)
    (ht : threeShiftsSeq n s0 s1 s2 s3 s4 = true) : False := by
  have hn0 : 0 < n := by omega
  set p1 := s0 % n
  set p2 := (p1 + s1) % n
  set p3 := (p2 + s2) % n
  set p4 := (p3 + s3) % n
  set p5 := (p4 + s4) % n
  obtain ⟨d1, d2, hlt12, hd1, hd2, hd12⟩ := findD1Up6_sound 1 (n - 1) ht
  have hpts_lt : ∀ p ∈ [0, p1, p2, p3, p4, p5], p < n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0
    · exact Nat.mod_lt _ hn0
    · exact Nat.mod_lt _ hn0
    · exact Nat.mod_lt _ hn0
    · exact Nat.mod_lt _ hn0
    · exact Nat.mod_lt _ hn0
  have hp_cast : ∀ t : ℕ, ((t % n : ℕ) : ZMod n) = (t : ZMod n) := fun t => ZMod.natCast_mod t n
  have hwin_cyc : ∀ d : ℕ,
      let cy : List V := [0, p1, p2, p3, p4, p5].map fun p => e (((d + p : ℕ) : ZMod n))
      IsDirCycle D cy ∧ ∀ v ∈ cy, v ∈ W := by
    intro d cy
    have hlen : cy.length = 6 := rfl
    have hw : IsDirWalk D cy := by
      dsimp only [cy, List.map, IsDirWalk]
      refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
      · have := hs0 (d : ZMod n); simpa [p1, hp_cast, add_zero, add_assoc] using this
      · have := hs1 ((d + p1 : ℕ) : ZMod n); simpa [p2, hp_cast, Nat.cast_add, add_assoc] using this
      · have := hs2 ((d + p2 : ℕ) : ZMod n); simpa [p3, hp_cast, Nat.cast_add, add_assoc] using this
      · have := hs3 ((d + p3 : ℕ) : ZMod n); simpa [p4, hp_cast, Nat.cast_add, add_assoc] using this
      · have := hs4 ((d + p4 : ℕ) : ZMod n); simpa [p5, hp_cast, Nat.cast_add, add_assoc] using this
    have hcl : D.adj (cy.getLast (by simp [cy])) (cy.head (by simp [cy])) := by
      simp only [cy, List.map, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
      have h1d := h1 ((d + p5 : ℕ) : ZMod n)
      have hp5_eq : (p5 : ZMod n) + 1 = 0 := by
        have hp5z : (p5 : ZMod n) = (s0 : ZMod n) + (s1 : ZMod n) + (s2 : ZMod n) +
            (s3 : ZMod n) + (s4 : ZMod n) := by
          simp only [p5, p4, p3, p2, p1, hp_cast, Nat.cast_add]
        rw [hp5z]
        have hcast : (s0 : ZMod n) + (s1 : ZMod n) + (s2 : ZMod n) + (s3 : ZMod n) +
            (s4 : ZMod n) + 1 = ((s0 + s1 + s2 + s3 + s4 + 1 : ℕ) : ZMod n) := by push_cast; ring
        rw [hcast]; exact zmod_natCast_eq_zero_of_mod hsum
      have htarget : ((d + p5 : ℕ) : ZMod n) + 1 = ((d + 0 : ℕ) : ZMod n) := by
        push_cast; rw [add_assoc, hp5_eq, add_zero]
      rwa [htarget] at h1d
    refine ⟨isDirCycle_of_closed_walk_len6 hg6 hlen hw hcl, fun v hv => ?_⟩
    simp only [cy, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact heW _
  have hdisj_shift : ∀ (a b : ℕ), a < b → disj6 n 0 p1 p2 p3 p4 p5 (b - a) = true →
      ∀ v, v ∈ ([0, p1, p2, p3, p4, p5].map fun p => e (((a + p : ℕ) : ZMod n))) →
        v ∉ ([0, p1, p2, p3, p4, p5].map fun p => e (((b + p : ℕ) : ZMod n))) := by
    intro a b hab hdj v hv1 hv2
    simp only [List.mem_map] at hv1 hv2
    obtain ⟨x, hx, rfl⟩ := hv1
    obtain ⟨y, hy, hyEq⟩ := hv2
    have hzeq := e.injective hyEq
    have hba : (b : ZMod n) + (y : ZMod n) = (a : ZMod n) + (x : ZMod n) := by
      simpa [Nat.cast_add] using hzeq
    have hsub : ((y + (b - a) : ℕ) : ZMod n) = (x : ZMod n) := by
      have hba_nat : a + (b - a) = b := by omega
      have hba_z : (a : ZMod n) + ((b - a : ℕ) : ZMod n) = (b : ZMod n) := by
        rw [← Nat.cast_add, hba_nat]
      rw [← hba_z] at hba
      push_cast; linear_combination hba
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (hpts_lt x hx)] at hval
    exact disj6_sound hn0 (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0)
      (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) hdj y hy x hx hval
  have hc0 := hwin_cyc 0
  have hc1 := hwin_cyc d1
  have hc2 := hwin_cyc d2
  have hd1_pos : 0 < d1 := by
    by_contra h0; have hd10 : d1 = 0 := by omega
    subst hd10
    have hself := disj6_sound hn0 (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0)
      (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) hd1 0 (by simp) 0 (by simp)
    simp at hself
  exact hno4 (four_cycles_of_three_in_W hA hnoAW hc0.1 hc1.1 hc2.1 hc0.2 hc1.2 hc2.2
    (hdisj_shift 0 d1 hd1_pos (by rw [Nat.sub_zero]; exact hd1))
    (hdisj_shift 0 d2 (by omega) (by rw [Nat.sub_zero]; exact hd2))
    (hdisj_shift d1 d2 hlt12 hd12))

/-! ### 3.5: 2-Orbit Congruence Lifting & Kernel Soundness Lemmas -/

/-- **Two-Modulus Congruence Lift:** if `h = gcd(m, n)` divides `(y - y₀) - (x - x₀)` in `ℤ`,
then there exists `t : ℕ` shifting `x₀ ↦ x` in `ZMod m` and `y₀ ↦ y` in `ZMod n` simultaneously. -/
private lemma two_mod_lift {m n : ℕ} [NeZero m] [NeZero n]
    (x₀ x : ZMod m) (y₀ y : ZMod n)
    (hcong : ((Nat.gcd m n : ℕ) : ℤ) ∣ (((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)))) :
    ∃ t : ℕ, x₀ + (t : ZMod m) = x ∧ y₀ + (t : ZMod n) = y := by
  obtain ⟨q, hq⟩ := hcong
  have hbez : ((Nat.gcd m n : ℕ) : ℤ) = (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n :=
    Int.gcd_eq_gcd_ab m n
  let tInt : ℤ := ((x.val : ℤ) - (x₀.val : ℤ)) + q * (m : ℤ) * Int.gcdA m n
  have hmn_pos : (0 : ℤ) < (m * n : ℕ) := by
    have hm : 0 < m := NeZero.pos m
    have hn : 0 < n := NeZero.pos n
    exact_mod_cast Nat.mul_pos hm hn
  let k : ℤ := max 0 (-tInt + 1)
  let tPos : ℤ := tInt + k * ((m * n : ℕ) : ℤ)
  have ht_nonneg : 0 ≤ tPos := by
    have hk1 : 0 ≤ k := le_max_left _ _
    have hk2 : -tInt + 1 ≤ k := le_max_right _ _
    have hmn1 : (1 : ℤ) ≤ ((m * n : ℕ) : ℤ) := by omega
    nlinarith
  refine ⟨tPos.toNat, ?_, ?_⟩
  · have hcast : ((tPos.toNat : ℕ) : ZMod m) = (tPos : ZMod m) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht_nonneg]
    rw [hcast]
    have htz : (tPos : ZMod m) = (x : ZMod m) - (x₀ : ZMod m) := by
      simp only [tPos, tInt, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, ZMod.natCast_self, ZMod.natCast_zmod_val, mul_zero, zero_mul, add_zero]
    rw [htz, add_sub_cancel]
  · have hcast : ((tPos.toNat : ℕ) : ZMod n) = (tPos : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht_nonneg]
    rw [hcast]
    have ht_eq_y : tInt = ((y.val : ℤ) - (y₀.val : ℤ)) - q * (n : ℤ) * Int.gcdB m n := by
      have h1 : ((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)) =
          q * (m : ℤ) * Int.gcdA m n + q * (n : ℤ) * Int.gcdB m n := by
        rw [hq, hbez]; ring
      dsimp only [tInt]; linarith
    have htz : (tPos : ZMod n) = (y : ZMod n) - (y₀ : ZMod n) := by
      rw [show tPos = tInt + k * ((m * n : ℕ) : ℤ) from rfl, ht_eq_y]
      simp only [Nat.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, ZMod.natCast_zmod_val, mul_zero, zero_mul,
        sub_zero, add_zero]
    rw [htz, add_sub_cancel]

/-- Helper building the alternating `Y → X → Y` tail of a mixed 2-orbit walk. -/
private def buildMixedTail (curY prevJ : ℕ) : List (ℕ × ℕ) → List (Bool × ℕ)
  | [] => []
  | (i, j) :: rest =>
    let nx := curY + prevJ
    let ny := nx + i
    (false, nx) :: (true, ny) :: buildMixedTail ny j rest

/-- Build a closed mixed walk in `ZMod m ⊔ ZMod n` from `k0` unit steps on `X`, `k1` `u`-steps on
`X`, `k2` `v`-steps on `Y` (or `u`-steps on `X` if `d = 0`), and a nonempty list of crossing pairs
`pairs : List (ℕ × ℕ)` (`(i, j) ∈ xy × yx`), closing directly back to `eX 0` when the total shift
vanishes modulo `h`. -/
private lemma two_orbit_mixed_closed_walk {V : Type*} {D : Digraph V}
    {h a b : ℕ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (eX : ZMod (a * h) ↪ V) (eY : ZMod (b * h) ↪ V)
    {u v c d : ℕ} (hu_mod : u % h = c) (hv_mod : d ≠ 0 → v % h = d)
    (hX1 : ∀ x, D.adj (eX x) (eX (x + 1)))
    (hXu : ∀ x, D.adj (eX x) (eX (x + (u : ZMod (a * h)))))
    (hYv : d ≠ 0 → ∀ y, D.adj (eY y) (eY (y + (v : ZMod (b * h)))))
    {xy yx : List Nat}
    (hXY : ∀ r ∈ xy, ∀ x y, (y.val + a * h - x.val) % h = r % h → D.adj (eX x) (eY y))
    (hYX : ∀ r ∈ yx, ∀ y x, (x.val + b * h - y.val) % h = r % h → D.adj (eY y) (eX x))
    (k0 k1 k2 : ℕ) (ps : List (ℕ × ℕ)) (hps_ne : ps ≠ [])
    (hps_mem : ∀ p ∈ ps, p.1 ∈ xy ∧ p.2 ∈ yx)
    (hsum : (k0 + k1 * c + k2 * (if d = 0 then c else d) + (ps.map fun p => p.1 + p.2).sum) % h = 0) :
    ∃ l : List V, ∃ hne : l ≠ [], l.length = k0 + k1 + k2 + 2 * ps.length ∧
      IsDirWalk D l ∧ D.adj (l.getLast hne) (l.head hne) ∧
      (∀ x ∈ l, (∃ i, eX i = x) ∨ (∃ j, eY j = x)) ∧
      (k0 = 0 → ∀ (idx : ℕ) (hidx : idx < l.length),
        let u₀ := l[idx]'hidx
        let v₀ := l[(idx + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
        (∃ i, u₀ = eX i ∧ v₀ = eX (i + (u : ZMod (a * h)))) ∨
        (d ≠ 0 ∧ ∃ j, u₀ = eY j ∧ v₀ = eY (j + (v : ZMod (b * h)))) ∨
        (∃ i j, u₀ = eX i ∧ v₀ = eY j) ∨ (∃ j i, u₀ = eY j ∧ v₀ = eX i)) := by
  have : NeZero (a * h) := ⟨Nat.ne_of_gt (Nat.mul_pos ha hh)⟩
  have : NeZero (b * h) := ⟨Nat.ne_of_gt (Nat.mul_pos hb hh)⟩
  have : NeZero h := ⟨Nat.ne_of_gt hh⟩
  -- Helper: modulo `h` of `(x : ZMod (a * h)).val` for a `Nat` cast.
  have hval_cast_X : ∀ t : ℕ, ((t : ZMod (a * h)).val) % h = t % h := fun t => by
    rw [ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd t ⟨a, by ring⟩
  have hval_cast_Y : ∀ t : ℕ, ((t : ZMod (b * h)).val) % h = t % h := fun t => by
    rw [ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd t ⟨b, by ring⟩
  have hXY_nat : ∀ r ∈ xy, ∀ t₁ t₂ : ℕ, (t₂ % h) = (t₁ + r) % h →
      D.adj (eX (t₁ : ZMod (a * h))) (eY (t₂ : ZMod (b * h))) := by
    intro r hr t₁ t₂ heq
    apply hXY r hr
    have hx := hval_cast_X t₁
    have hy := hval_cast_Y t₂
    have hge : (t₁ : ZMod (a * h)).val < a * h := ZMod.val_lt _
    have h1 : (((t₂ : ZMod (b * h)).val + a * h - (t₁ : ZMod (a * h)).val : ℕ) : ZMod h) = (r : ZMod h) := by
      have hadd : (((t₂ : ZMod (b * h)).val + a * h - (t₁ : ZMod (a * h)).val : ℕ) : ZMod h) +
          ((t₁ : ZMod (a * h)).val : ZMod h) = ((t₂ : ZMod (b * h)).val : ZMod h) := by
        have hs : (t₂ : ZMod (b * h)).val + a * h - (t₁ : ZMod (a * h)).val +
            (t₁ : ZMod (a * h)).val = (t₂ : ZMod (b * h)).val + a * h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have h2 : ((t₂ : ZMod (b * h)).val : ZMod h) = ((t₁ : ZMod (a * h)).val : ZMod h) + (r : ZMod h) := by
        rw [← ZMod.natCast_mod _ h, hy, heq, ZMod.natCast_mod, Nat.cast_add,
          ← ZMod.natCast_mod t₁ h, ← hx, ZMod.natCast_mod]
      rw [h2, add_comm ((t₁ : ZMod (a * h)).val : ZMod h)] at hadd
      exact add_right_cancel hadd
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast (n := h), ZMod.val_natCast (n := h)] at hv
    exact hv
  have hYX_nat : ∀ r ∈ yx, ∀ t₁ t₂ : ℕ, (t₂ % h) = (t₁ + r) % h →
      D.adj (eY (t₁ : ZMod (b * h))) (eX (t₂ : ZMod (a * h))) := by
    intro r hr t₁ t₂ heq
    apply hYX r hr
    have hy := hval_cast_Y t₁
    have hx := hval_cast_X t₂
    have hge : (t₁ : ZMod (b * h)).val < b * h := ZMod.val_lt _
    have h1 : (((t₂ : ZMod (a * h)).val + b * h - (t₁ : ZMod (b * h)).val : ℕ) : ZMod h) = (r : ZMod h) := by
      have hadd : (((t₂ : ZMod (a * h)).val + b * h - (t₁ : ZMod (b * h)).val : ℕ) : ZMod h) +
          ((t₁ : ZMod (b * h)).val : ZMod h) = ((t₂ : ZMod (a * h)).val : ZMod h) := by
        have hs : (t₂ : ZMod (a * h)).val + b * h - (t₁ : ZMod (b * h)).val +
            (t₁ : ZMod (b * h)).val = (t₂ : ZMod (a * h)).val + b * h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have h2 : ((t₂ : ZMod (a * h)).val : ZMod h) = ((t₁ : ZMod (b * h)).val : ZMod h) + (r : ZMod h) := by
        rw [← ZMod.natCast_mod _ h, hx, heq, ZMod.natCast_mod, Nat.cast_add,
          ← ZMod.natCast_mod t₁ h, ← hy, ZMod.natCast_mod]
      rw [h2, add_comm ((t₁ : ZMod (b * h)).val : ZMod h)] at hadd
      exact add_right_cancel hadd
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast (n := h), ZMod.val_natCast (n := h)] at hv
    exact hv
  -- Build the walk cleanly as a list of `(Bool × ℕ)` (`false` = `X`, `true` = `Y`):
  let kX := k1 + if d = 0 then k2 else 0
  let kY := if d = 0 then 0 else k2
  let xEnd := k0 + kX * u
  let seg1 : List (Bool × ℕ) :=
    (List.range k0).map (fun t => (false, t)) ++
    (List.range kX).map (fun t => (false, k0 + t * u)) ++
    [(false, xEnd)]
  let p0 := ps.head hps_ne
  let yStart := xEnd + p0.1
  let yEnd := yStart + kY * v
  let seg2 : List (Bool × ℕ) :=
    (List.range kY).map (fun t => (true, yStart + t * v)) ++ [(true, yEnd)]
  let seg3 := buildMixedTail yEnd p0.2 ps.tail
  let raw : List (Bool × ℕ) := seg1 ++ seg2 ++ seg3
  let decode : Bool × ℕ → V := fun s =>
    if s.1 then eY (s.2 : ZMod (b * h)) else eX (s.2 : ZMod (a * h))
  let l : List V := raw.map decode
  -- Length calculation
  have hbuild_len : ∀ (curY prevJ : ℕ) (qs : List (ℕ × ℕ)),
      (buildMixedTail curY prevJ qs).length = 2 * qs.length := by
    intro curY prevJ qs
    induction qs generalizing curY prevJ with
    | nil => simp [buildMixedTail]
    | cons q rest ih =>
      simp only [buildMixedTail, List.length_cons, ih]
      omega
  have hraw_len : raw.length = k0 + k1 + k2 + 2 * ps.length := by
    simp only [raw, seg1, seg2, seg3, List.length_append, List.length_map, List.length_range,
      List.length_singleton, hbuild_len, List.length_tail]
    have hps_pos : 1 ≤ ps.length := List.length_pos_of_ne_nil hps_ne
    dsimp only [kX, kY]
    split_ifs <;> omega
  have hlen_l : l.length = k0 + k1 + k2 + 2 * ps.length := by simp [l, hraw_len]
  have hne_l : l ≠ [] := by intro h; rw [h] at hlen_l; simp at hlen_l; have := List.length_pos_of_ne_nil hps_ne; omega
  -- Clean additive invariant `lastY + lastJ = curY + prevJ + ∑ (q.1 + q.2)`!
  have hbt_inv : ∀ (qs : List (ℕ × ℕ)) (curY prevJ : ℕ),
      prevJ ∈ yx → (∀ q ∈ qs, q.1 ∈ xy ∧ q.2 ∈ yx) →
      let bt := (true, curY) :: buildMixedTail curY prevJ qs
      (∀ (idx : ℕ) (hi : idx + 1 < bt.length),
        let a₀ := bt[idx]'(by omega); let b₀ := bt[idx + 1]'hi
        D.adj (decode a₀) (decode b₀) ∧
        ((a₀.1 = false ∧ b₀.1 = true) ∨ (a₀.1 = true ∧ b₀.1 = false))) ∧
      ∃ lastY lastJ, lastJ ∈ yx ∧
        bt.getLast (List.cons_ne_nil _ _) = (true, lastY) ∧
        lastY + lastJ = curY + prevJ + (qs.map fun q => q.1 + q.2).sum := by
    intro qs
    induction qs with
    | nil =>
      intro curY prevJ hprev _
      refine ⟨fun idx hi => by simp [buildMixedTail] at hi, curY, prevJ, hprev, by simp [buildMixedTail], by simp⟩
    | cons q rest ih =>
      intro curY prevJ hprev hqs
      obtain ⟨hq1, hq2⟩ := hqs q List.mem_cons_self
      have hrest : ∀ r ∈ rest, r.1 ∈ xy ∧ r.2 ∈ yx := fun r hr => hqs r (List.mem_cons_of_mem q hr)
      obtain ⟨hih_adj, lastY, lastJ, hlastJ, hlastEq, hlastSum⟩ :=
        ih (curY + prevJ + q.1) q.2 hq2 hrest
      refine ⟨?_, lastY, lastJ, hlastJ, ?_, ?_⟩
      · intro idx hi
        cases idx with
        | zero =>
          simp only [buildMixedTail, List.getElem_cons_zero, List.getElem_cons_succ, decode,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨hYX_nat prevJ hprev curY (curY + prevJ) rfl, Or.inr ⟨trivial, trivial⟩⟩
        | succ idx =>
          cases idx with
          | zero =>
            simp only [buildMixedTail, List.getElem_cons_succ, List.getElem_cons_zero, decode,
              Bool.false_eq_true, ↓reduceIte]
            exact ⟨hXY_nat q.1 hq1 (curY + prevJ) (curY + prevJ + q.1) rfl, Or.inl ⟨trivial, trivial⟩⟩
          | succ idx =>
            exact hih_adj idx (by simpa [buildMixedTail] using hi)
      · simpa [buildMixedTail] using hlastEq
      · simp only [List.map_cons, List.sum_cons]
        omega
  obtain ⟨hp0_1, hp0_2⟩ := hps_mem p0 (List.head_mem hps_ne)
  have hps_tail_mem : ∀ q ∈ ps.tail, q.1 ∈ xy ∧ q.2 ∈ yx := fun q hq =>
    hps_mem q (List.mem_of_mem_tail hq)
  obtain ⟨hseg3_adj, lastY, lastJ, hlastJ, hlastEq, hlastSum⟩ :=
    hbt_inv ps.tail yEnd p0.2 hp0_2 hps_tail_mem
  -- Compute `lastY + lastJ` modulo `h`!
  have hps_sum : p0.1 + p0.2 + (ps.tail.map fun q => q.1 + q.2).sum =
      (ps.map fun p => p.1 + p.2).sum := by
    cases hps_eq : ps with
    | nil => exact (hps_ne hps_eq).elim
    | cons a t => simp [p0, hps_eq]
  have hlast_mod : (lastY + lastJ) % h = 0 := by
    have hfull : lastY + lastJ = k0 + kX * u + kY * v + (ps.map fun p => p.1 + p.2).sum := by
      dsimp only [yEnd, yStart, xEnd] at hlastSum
      omega
    rw [hfull]
    have hmod_step : (k0 + kX * u + kY * v + (ps.map fun p => p.1 + p.2).sum) % h =
        (k0 + k1 * c + k2 * (if d = 0 then c else d) + (ps.map fun p => p.1 + p.2).sum) % h := by
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte, kX, kY, zero_mul, add_zero]
        have hz : ((k0 + (k1 + k2) * u + (ps.map fun p => p.1 + p.2).sum : ℕ) : ZMod h) =
            ((k0 + k1 * c + k2 * c + (ps.map fun p => p.1 + p.2).sum : ℕ) : ZMod h) := by
          have huz : (u : ZMod h) = (c : ZMod h) := by
            rw [← ZMod.natCast_mod u h, hu_mod]
          push_cast; rw [huz]; ring
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      · simp only [hd0, ↓reduceIte, kX, kY, add_zero]
        have hz : ((k0 + k1 * u + k2 * v + (ps.map fun p => p.1 + p.2).sum : ℕ) : ZMod h) =
            ((k0 + k1 * c + k2 * d + (ps.map fun p => p.1 + p.2).sum : ℕ) : ZMod h) := by
          have huz : (u : ZMod h) = (c : ZMod h) := by rw [← ZMod.natCast_mod u h, hu_mod]
          have hvz : (v : ZMod h) = (d : ZMod h) := by rw [← ZMod.natCast_mod v h, hv_mod hd0]
          push_cast; rw [huz, hvz]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
    rw [hmod_step, hsum]
  -- Now verify every consecutive arc of `raw` (including wrap-around `last → head`)!
  have hraw_step : ∀ (idx : ℕ) (hi : idx + 1 < raw.length),
      let a₀ := raw[idx]'(by omega); let b₀ := raw[idx + 1]'hi
      D.adj (decode a₀) (decode b₀) ∧
      (k0 = 0 →
        (∃ i, decode a₀ = eX i ∧ decode b₀ = eX (i + (u : ZMod (a * h)))) ∨
        (d ≠ 0 ∧ ∃ j, decode a₀ = eY j ∧ decode b₀ = eY (j + (v : ZMod (b * h)))) ∨
        (∃ i j, decode a₀ = eX i ∧ decode b₀ = eY j) ∨
        (∃ j i, decode a₀ = eY j ∧ decode b₀ = eX i)) := by
    intro idx hi
    have hseg1_len : seg1.length = k0 + kX + 1 := by simp [seg1]; omega
    have hseg2_len : seg2.length = kY + 1 := by simp [seg2]
    have hraw_eq : raw = (seg1 ++ seg2) ++ seg3 := rfl
    by_cases h1 : idx + 1 < seg1.length
    · -- Both inside `seg1`
      have ha_eq : raw[idx]'(by omega) = seg1[idx]'(by omega) := by
        simp only [raw, List.append_assoc]; exact List.getElem_append_left (by omega)
      have hb_eq : raw[idx + 1]'hi = seg1[idx + 1]'h1 := by
        simp only [raw, List.append_assoc]; exact List.getElem_append_left h1
      rw [ha_eq, hb_eq]
      by_cases hk : idx < k0
      · have hseg1_a : seg1[idx]'(by omega) = (false, idx) := by
          simp only [seg1, List.append_assoc]
          rw [List.getElem_append_left (by simp; omega)]; simp
        have hseg1_b : seg1[idx + 1]'h1 = (false, idx + 1) := by
          by_cases hk1 : idx + 1 < k0
          · simp only [seg1, List.append_assoc]
            rw [List.getElem_append_left (by simp; omega)]; simp
          · have heq_k0 : idx + 1 = k0 := by omega
            simp only [seg1, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega)]
            by_cases hkX : 0 < kX
            · rw [List.getElem_append_left (by simp; omega)]
              simp [heq_k0]
            · rw [List.getElem_append_right (by simp; omega)]
              have hkX0 : kX = 0 := by omega
              simp [heq_k0, xEnd, hkX0]
        rw [hseg1_a, hseg1_b]
        refine ⟨by simpa [decode, Nat.cast_add] using hX1 (idx : ZMod (a * h)),
          fun hk0 => by omega⟩
      · -- `k0 ≤ idx < k0 + kX`: `u`-step on `X`!
        let t := idx - k0
        have ht_lt : t < kX := by omega
        have hseg1_a : seg1[idx]'(by omega) = (false, k0 + t * u) := by
          simp only [seg1, List.append_assoc]
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp [t]
        have hseg1_b : seg1[idx + 1]'h1 = (false, k0 + (t + 1) * u) := by
          by_cases ht1 : t + 1 < kX
          · simp only [seg1, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
            congr 2; dsimp only [t]; congr 1; omega
          · have ht_eq : t + 1 = kX := by omega
            simp only [seg1, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [xEnd, ht_eq]
        rw [hseg1_a, hseg1_b]
        have hadj := hXu ((k0 + t * u : ℕ) : ZMod (a * h))
        have hcast : ((k0 + (t + 1) * u : ℕ) : ZMod (a * h)) =
            ((k0 + t * u : ℕ) : ZMod (a * h)) + (u : ZMod (a * h)) := by
          push_cast; ring
        refine ⟨by simpa [decode, hcast] using hadj,
          fun _ => Or.inl ⟨((k0 + t * u : ℕ) : ZMod (a * h)), rfl, by simp [decode, hcast]⟩⟩
    · by_cases h12 : idx + 1 = seg1.length
      · -- Crossing `seg1.last = (false, xEnd) → seg2.head = (true, yStart)`!
        have ha_eq : raw[idx]'(by omega) = (false, xEnd) := by
          simp only [raw, List.append_assoc]
          rw [List.getElem_append_left (by omega)]
          simp only [seg1]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        have hb_eq : raw[idx + 1]'hi = (true, yStart) := by
          simp only [raw, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [seg2]; omega)]
          have h0 : idx + 1 - seg1.length = 0 := by omega
          simp only [h0, seg2]
          by_cases hkY : 0 < kY
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hkY0 : kY = 0 := by omega
            simp [yEnd, hkY0]
        rw [ha_eq, hb_eq]
        refine ⟨hXY_nat p0.1 hp0_1 xEnd yStart rfl,
          fun _ => Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩
      · by_cases h2 : idx + 1 < seg1.length + seg2.length
        · -- Both inside `seg2`: `v`-step on `Y` (only possible when `kY > 0`, hence `d ≠ 0`)!
          let t := idx - seg1.length
          have ht_lt : t < kY := by omega
          have hd_ne : d ≠ 0 := by intro hd0; simp [kY, hd0] at ht_lt
          have ha_eq : raw[idx]'(by omega) = (true, yStart + t * v) := by
            simp only [raw, List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            simp only [seg2]
            rw [List.getElem_append_left (by simp; omega)]; simp [t]
          have hb_eq : raw[idx + 1]'hi = (true, yStart + (t + 1) * v) := by
            simp only [raw, List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            simp only [seg2]
            by_cases ht1 : t + 1 < kY
            · rw [List.getElem_append_left (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range]
              congr 2; dsimp only [t]; congr 1; omega
            · have hteq : t + 1 = kY := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp [yEnd, hteq]
          rw [ha_eq, hb_eq]
          have hadj := hYv hd_ne ((yStart + t * v : ℕ) : ZMod (b * h))
          have hcast : ((yStart + (t + 1) * v : ℕ) : ZMod (b * h)) =
              ((yStart + t * v : ℕ) : ZMod (b * h)) + (v : ZMod (b * h)) := by push_cast; ring
          refine ⟨by simpa [decode, hcast] using hadj,
            fun _ => Or.inr (Or.inl ⟨hd_ne, _, rfl, by simp [decode, hcast]⟩)⟩
        · -- Crossing from `seg2.last = (true, yEnd)` into `seg3` or inside `seg3`!
          let j := idx - (seg1.length + seg2.length - 1)
          have hbt_eq : ∀ (r : ℕ) (hr : r < ((true, yEnd) :: seg3).length),
              raw[seg1.length + seg2.length - 1 + r]'(by
                simp only [raw, List.length_append, List.length_cons] at hr ⊢; omega) =
              ((true, yEnd) :: seg3)[r]'hr := by
            intro r hr
            cases r with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              simp only [raw, List.append_assoc]
              rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              simp only [seg2]
              rw [List.getElem_append_right (by simp)]
              simp
            | succ r =>
              simp only [List.getElem_cons_succ, raw]
              rw [List.getElem_append_right (by simp [List.length_append]; omega)]
              congr 1; simp only [List.length_append]; omega
          have hj_lt : j + 1 < ((true, yEnd) :: seg3).length := by
            simp only [List.length_cons, raw, List.length_append] at hi ⊢; omega
          have ha_eq : raw[idx]'(by omega) = ((true, yEnd) :: seg3)[j]'(by omega) := by
            have := hbt_eq j (by simpa using Nat.lt_of_succ_lt hj_lt)
            have hi_eq : seg1.length + seg2.length - 1 + j = idx := by omega
            simpa [hi_eq] using this
          have hb_eq : raw[idx + 1]'hi = ((true, yEnd) :: seg3)[j + 1]'hj_lt := by
            have := hbt_eq (j + 1) (by simpa using hj_lt)
            have hi_eq : seg1.length + seg2.length - 1 + (j + 1) = idx + 1 := by omega
            simpa [hi_eq] using this
          rw [ha_eq, hb_eq]
          obtain ⟨hadj, hcross⟩ := hseg3_adj j hj_lt
          refine ⟨hadj, fun _ => ?_⟩
          rcases hcross with ⟨h1f, h2t⟩ | ⟨h1t, h2f⟩
          · exact Or.inr (Or.inr (Or.inl ⟨(((true, yEnd) :: seg3)[j]'(by omega)).2,
              (((true, yEnd) :: seg3)[j + 1]'hj_lt).2,
              by dsimp only [decode, seg3]; rw [h1f]; rfl,
              by dsimp only [decode, seg3]; rw [h2t]; rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨(((true, yEnd) :: seg3)[j]'(by omega)).2,
              (((true, yEnd) :: seg3)[j + 1]'hj_lt).2,
              by dsimp only [decode, seg3]; rw [h1t]; rfl,
              by dsimp only [decode, seg3]; rw [h2f]; rfl⟩))
  -- Head of `raw` is `(false, 0)` and last of `raw` is `(true, lastY)`!
  have hraw_ne : raw ≠ [] := by intro h; simp [l, h] at hne_l
  have hraw_hd : raw.head hraw_ne = (false, 0) := by
    rw [List.head_eq_getElem]
    simp only [raw, List.append_assoc]
    rw [List.getElem_append_left (by simp [seg1])]
    simp only [seg1, List.append_assoc]
    by_cases hk0 : 0 < k0
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      have hk0' : k0 = 0 := by omega
      by_cases hkX : 0 < kX
      · rw [List.getElem_append_left (by simp; omega)]; simp [hk0']
      · rw [List.getElem_append_right (by simp; omega)]
        have hkX' : kX = 0 := by omega
        simp [xEnd, hk0', hkX']
  have hraw_last : raw.getLast hraw_ne = (true, lastY) := by
    have hsplit : raw = (seg1 ++ (List.range kY).map (fun t => (true, yStart + t * v))) ++
        ((true, yEnd) :: seg3) := by
      simp only [raw, seg2, List.append_assoc, List.cons_append, List.nil_append]
    have hne_rhs : (seg1 ++ (List.range kY).map (fun t => (true, yStart + t * v))) ++
        ((true, yEnd) :: seg3) ≠ [] := by rw [← hsplit]; exact hraw_ne
    have hl1 : raw.getLast hraw_ne =
        ((seg1 ++ (List.range kY).map (fun t => (true, yStart + t * v))) ++
          ((true, yEnd) :: seg3)).getLast hne_rhs := by
      simp only [hsplit]
    rw [hl1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hlastEq
  have hcl : D.adj (l.getLast hne_l) (l.head hne_l) := by
    have h1 : l.getLast hne_l = decode (raw.getLast hraw_ne) := List.getLast_map hne_l
    have h2 : l.head hne_l = decode (raw.head hraw_ne) := List.head_map hne_l
    rw [h1, h2, hraw_last, hraw_hd]
    exact hYX_nat lastJ hlastJ lastY 0 (by simpa using hlast_mod.symm)
  have hw : IsDirWalk D l := isDirWalk_of_getElem_kr fun idx hi => by
    simp only [l, List.getElem_map]
    exact (hraw_step idx (by simpa [l] using hi)).1
  refine ⟨l, hne_l, hlen_l, hw, hcl, ?_, ?_⟩
  · intro x hx
    simp only [l, List.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    cases hs : s.1 <;> simp [decode, hs]
  · intro hk0 idx hidx
    by_cases hlt : idx + 1 < l.length
    · have hmod : (idx + 1) % l.length = idx + 1 := Nat.mod_eq_of_lt hlt
      have hget2 : l[(idx + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne_l)) =
          l[idx + 1]'hlt := by congr 1
      dsimp only
      rw [hget2]
      simp only [l, List.getElem_map]
      exact (hraw_step idx (by simpa [l] using hlt)).2 hk0
    · have heq_last : idx = l.length - 1 := by omega
      have hmod0 : (idx + 1) % l.length = 0 := by
        rw [heq_last, show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
      dsimp only
      have hget1 : l[idx]'hidx = l.getLast hne_l := by
        rw [List.getLast_eq_getElem]; congr 1
      have hget2 : l[(idx + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne_l)) =
          l.head hne_l := by
        rw [List.head_eq_getElem]; congr 1
      rw [hget1, hget2, List.getLast_map hne_l, List.head_map hne_l, hraw_last, hraw_hd]
      exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))

/-- Soundness of `isThreeDisjMixedQuot = true`: lifts 3 disjoint mixed quotient 6-cycles from
`ZMod h ⊔ ZMod h` to 3 pairwise vertex-disjoint 6-cycles in `W` (`ZMod (a * h) ⊔ ZMod (b * h)`). -/
private lemma isThreeDisjMixedQuot_false {V : Type*} [DecidableEq V] {D : Digraph V}
    {h a b : ℕ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    {A : List V} (hA : IsDirCycle D A) {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno4 : ¬ HasKDisjointDirCycles D 4)
    (eX : ZMod (a * h) ↪ V) (eY : ZMod (b * h) ↪ V)
    (heXW : ∀ x, eX x ∈ W) (heYW : ∀ y, eY y ∈ W)
    (hXY_disj : ∀ x y, eX x ≠ eY y)
    {u v c d : ℕ} (hu_mod : u % h = c) (hv_mod : d ≠ 0 → v % h = d)
    (hX1 : ∀ x, D.adj (eX x) (eX (x + 1)))
    (hXu : ∀ x, D.adj (eX x) (eX (x + (u : ZMod (a * h)))))
    (hY1 : ∀ y, D.adj (eY y) (eY (y + 1)))
    (hYv : d ≠ 0 → ∀ y, D.adj (eY y) (eY (y + (v : ZMod (b * h)))))
    {xy yx : List Nat}
    (hXY : ∀ r ∈ xy, ∀ x y, (y.val + a * h - x.val) % h = r % h → D.adj (eX x) (eY y))
    (hYX : ∀ r ∈ yx, ∀ y x, (x.val + b * h - y.val) % h = r % h → D.adj (eY y) (eX x))
    {cs : List (List Nat)} (hcs : isThreeDisjMixedQuot h c d xy yx cs = true) : False := by
  have : NeZero (a * h) := ⟨Nat.ne_of_gt (Nat.mul_pos ha hh)⟩
  have : NeZero (b * h) := ⟨Nat.ne_of_gt (Nat.mul_pos hb hh)⟩
  have : NeZero h := ⟨Nat.ne_of_gt hh⟩
  -- Projection `proj : (Bool × ℕ)` (representing `eX (t : ZMod (a*h))` or `eY (t : ZMod (b*h))`) to `0..2h-1`.
  have hval_X : ∀ t : ℕ, ((t : ZMod (a * h)).val) % h = t % h := fun t => by
    rw [ZMod.val_natCast]; exact Nat.mod_mod_of_dvd t ⟨a, by ring⟩
  have hval_Y : ∀ t : ℕ, ((t : ZMod (b * h)).val) % h = t % h := fun t => by
    rw [ZMod.val_natCast]; exact Nat.mod_mod_of_dvd t ⟨b, by ring⟩
  -- Lift a single quotient arc `w → w'` from a lift `(b₀, t₀)` of `w` (`proj = w`) to a lift of `w'`!
  have hstep_lift : ∀ (w w' : ℕ) (b₀ : Bool) (t₀ : ℕ),
      w < 2 * h → w' < 2 * h →
      (if b₀ then h + t₀ % h else t₀ % h) = w →
      quotAdj h c d xy yx w w' = true →
      ∃ (b₁ : Bool) (t₁ : ℕ),
        (if b₁ then h + t₁ % h else t₁ % h) = w' ∧
        D.adj (if b₀ then eY (t₀ : ZMod (b * h)) else eX (t₀ : ZMod (a * h)))
              (if b₁ then eY (t₁ : ZMod (b * h)) else eX (t₁ : ZMod (a * h))) := by
    intro w w' b₀ t₀ hw hw' hproj hadj
    simp only [quotAdj] at hadj
    cases b₀ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hproj ⊢
      have hwh : w < h := by rw [← hproj]; exact Nat.mod_lt t₀ hh
      simp only [hwh, ↓reduceIte] at hadj
      by_cases hw'h : w' < h
      · simp only [hw'h, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | hc
        · refine ⟨false, t₀ + 1, ?_, by simpa [Nat.cast_add] using hX1 (t₀ : ZMod (a * h))⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.add_mod, hproj, Nat.add_mod_mod]; exact h1.symm
        · refine ⟨false, t₀ + u, ?_, by simpa [Nat.cast_add] using hXu (t₀ : ZMod (a * h))⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.add_mod, hproj, hu_mod]; exact hc.symm
      · simp only [hw'h, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hadj
        obtain ⟨hj_lt, hmem⟩ := hadj
        have hr_mem : (w' - h + h - w) % h ∈ xy := List.contains_iff_mem.mp hmem
        refine ⟨true, w' - h, ?_, ?_⟩
        · simp only [↓reduceIte, Nat.mod_eq_of_lt hj_lt]; omega
        · simp only [↓reduceIte]
          apply hXY ((w' - h + h - w) % h) hr_mem
          rw [Nat.mod_mod]
          have h1 : (((w' - h : ℕ) : ZMod (b * h)).val + a * h - ((t₀ : ZMod (a * h)).val)) % h =
              ((w' - h + h - w) % h) := by
            have hx := hval_X t₀
            have hy := hval_Y (w' - h)
            have hle_x : (t₀ : ZMod (a * h)).val < a * h := ZMod.val_lt _
            have hz1 : ((((w' - h : ℕ) : ZMod (b * h)).val + a * h - (t₀ : ZMod (a * h)).val : ℕ) : ZMod h) +
                ((t₀ : ZMod (a * h)).val : ZMod h) = (((w' - h : ℕ) : ZMod (b * h)).val : ZMod h) := by
              have hs : ((w' - h : ℕ) : ZMod (b * h)).val + a * h - (t₀ : ZMod (a * h)).val +
                  (t₀ : ZMod (a * h)).val = ((w' - h : ℕ) : ZMod (b * h)).val + a * h := by omega
              rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
            have hz2 : (((w' - h + h - w : ℕ) : ZMod h)) + (w : ZMod h) = ((w' - h : ℕ) : ZMod h) := by
              have hs : w' - h + h - w + w = w' - h + h := by omega
              rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
            have hx_z : ((t₀ : ZMod (a * h)).val : ZMod h) = (w : ZMod h) := by
              rw [← ZMod.natCast_mod _ h, hx, hproj]
            have hy_z : (((w' - h : ℕ) : ZMod (b * h)).val : ZMod h) = ((w' - h : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod _ h, hy, ZMod.natCast_mod]
            rw [hx_z, hy_z, ← hz2] at hz1
            have hzeq := add_right_cancel hz1
            simpa [ZMod.val_natCast] using congrArg ZMod.val hzeq
          exact h1
    | true =>
      simp only [↓reduceIte] at hproj ⊢
      have hwh : ¬ w < h := by omega
      have hwm : w - h < h := by omega
      have htm : t₀ % h = w - h := by omega
      simp only [hwh, hwm, ↓reduceIte] at hadj
      by_cases hw'h : w' < h
      · simp only [hw'h, ↓reduceIte] at hadj
        have hr_mem : (w' + h - (w - h)) % h ∈ yx := List.contains_iff_mem.mp hadj
        refine ⟨false, w', ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hw'h]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply hYX ((w' + h - (w - h)) % h) hr_mem
          rw [Nat.mod_mod]
          have hy := hval_Y t₀
          have hx := hval_X w'
          have hle_y : (t₀ : ZMod (b * h)).val < b * h := ZMod.val_lt _
          have hz1 : (((w' : ZMod (a * h)).val + b * h - (t₀ : ZMod (b * h)).val : ℕ) : ZMod h) +
              ((t₀ : ZMod (b * h)).val : ZMod h) = ((w' : ZMod (a * h)).val : ZMod h) := by
            have hs : (w' : ZMod (a * h)).val + b * h - (t₀ : ZMod (b * h)).val +
                (t₀ : ZMod (b * h)).val = (w' : ZMod (a * h)).val + b * h := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          have hz2 : (((w' + h - (w - h) : ℕ) : ZMod h)) + ((w - h : ℕ) : ZMod h) = (w' : ZMod h) := by
            have hs : w' + h - (w - h) + (w - h) = w' + h := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          have hy_z : ((t₀ : ZMod (b * h)).val : ZMod h) = ((w - h : ℕ) : ZMod h) := by
            rw [← ZMod.natCast_mod _ h, hy, htm]
          have hx_z : ((w' : ZMod (a * h)).val : ZMod h) = (w' : ZMod h) := by
            rw [← ZMod.natCast_mod _ h, hx, ZMod.natCast_mod]
          rw [hy_z, hx_z, ← hz2] at hz1
          have hzeq := add_right_cancel hz1
          simpa [ZMod.val_natCast] using congrArg ZMod.val hzeq
      · simp only [hw'h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          bne_iff_ne, decide_eq_true_eq] at hadj
        obtain ⟨hj2, h1 | ⟨hd_ne, hd_eq⟩⟩ := hadj
        · refine ⟨true, t₀ + 1, ?_, by simpa [Nat.cast_add] using hY1 (t₀ : ZMod (b * h))⟩
          simp only [↓reduceIte]
          rw [Nat.add_mod, htm, Nat.add_mod_mod, ← h1]; omega
        · refine ⟨true, t₀ + v, ?_, by simpa [Nat.cast_add] using hYv hd_ne (t₀ : ZMod (b * h))⟩
          simp only [↓reduceIte]
          rw [Nat.add_mod, htm, hv_mod hd_ne, ← hd_eq]; omega
  -- Lift a single mixed 6-cycle `[w0, w1, w2, w3, w4, w5]` (`w0 < h`, `h ≤ w5`)!
  have hlift_cyc : ∀ cy : List Nat,
      isSixCycleIn (2 * h) (quotAdj h c d xy yx) cy = true →
      (match cy with | [w0, _, _, _, _, w5] => w0 < h && h ≤ w5 | _ => false) = true →
      ∃ l : List V, IsDirCycle D l ∧ (∀ z ∈ l, z ∈ W) ∧
        ∀ z ∈ l, ∃ w ∈ cy, ∃ (b' : Bool) (t' : ℕ),
          z = (if b' then eY (t' : ZMod (b * h)) else eX (t' : ZMod (a * h))) ∧
          (if b' then h + t' % h else t' % h) = w := by
    intro cy hcy hmix
    rcases cy with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try (simp only [isSixCycleIn] at hcy; exact Bool.noConfusion hcy)
    simp only [isSixCycleIn, Bool.and_eq_true, decide_eq_true_eq] at hcy
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hnd_w⟩, ha01⟩, ha12⟩, ha23⟩, ha34⟩, ha45⟩, ha50⟩ := hcy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmix
    obtain ⟨hw0_h, hw5_h⟩ := hmix
    let s0 : Bool × ℕ := (false, w0)
    have hp0 : (if s0.1 then h + s0.2 % h else s0.2 % h) = w0 := by
      simp [s0, Nat.mod_eq_of_lt hw0_h]
    obtain ⟨b1, t1, hp1, hd01⟩ := hstep_lift w0 w1 false w0 hw0 hw1 hp0 ha01
    obtain ⟨b2, t2, hp2, hd12⟩ := hstep_lift w1 w2 b1 t1 hw1 hw2 hp1 ha12
    obtain ⟨b3, t3, hp3, hd23⟩ := hstep_lift w2 w3 b2 t2 hw2 hw3 hp2 ha23
    obtain ⟨b4, t4, hp4, hd34⟩ := hstep_lift w3 w4 b3 t3 hw3 hw4 hp3 ha34
    obtain ⟨b5, t5, hp5, hd45⟩ := hstep_lift w4 w5 b4 t4 hw4 hw5 hp4 ha45
    have hb5 : b5 = true := by
      cases hb5' : b5
      · rw [hb5'] at hp5; simp only [Bool.false_eq_true, ↓reduceIte] at hp5
        have := Nat.mod_lt t5 hh; omega
      · rfl
    subst hb5
    -- Closing arc `(true, t5) → (false, w0)` directly from `ha50`!
    obtain ⟨b0', t0', hp0', hd50⟩ := hstep_lift w5 w0 true t5 hw5 hw0 hp5 ha50
    have hb0' : b0' = false := by
      cases hb0'' : b0'
      · rfl
      · rw [hb0''] at hp0'; simp only [↓reduceIte] at hp0'; omega
    subst hb0'
    -- Wait: `hstep_lift` jumped to `t0' = w0`! Let's check directly: `hd50` has target `eX (t0' : ZMod (a*h))`
    -- with `t0' % h = w0`, and `hYX` ONLY depends on `x.val % h`, so `(false, w0)` ALSO receives the arc!
    have hd50_w0 : D.adj (eY (t5 : ZMod (b * h))) (eX (w0 : ZMod (a * h))) := by
      simp only [quotAdj, show ¬ w5 < h by omega, show w5 - h < h by omega, hw0_h, ↓reduceIte] at ha50
      have hr_mem : (w0 + h - (w5 - h)) % h ∈ yx := List.contains_iff_mem.mp ha50
      apply hYX ((w0 + h - (w5 - h)) % h) hr_mem
      rw [Nat.mod_mod]
      have htm : t5 % h = w5 - h := by simp only [↓reduceIte] at hp5; omega
      have hy := hval_Y t5
      have hx := hval_X w0
      have hle_y : (t5 : ZMod (b * h)).val < b * h := ZMod.val_lt _
      have hz1 : (((w0 : ZMod (a * h)).val + b * h - (t5 : ZMod (b * h)).val : ℕ) : ZMod h) +
          ((t5 : ZMod (b * h)).val : ZMod h) = ((w0 : ZMod (a * h)).val : ZMod h) := by
        have hs : (w0 : ZMod (a * h)).val + b * h - (t5 : ZMod (b * h)).val +
            (t5 : ZMod (b * h)).val = (w0 : ZMod (a * h)).val + b * h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have hz2 : (((w0 + h - (w5 - h) : ℕ) : ZMod h)) + ((w5 - h : ℕ) : ZMod h) = (w0 : ZMod h) := by
        have hs : w0 + h - (w5 - h) + (w5 - h) = w0 + h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hy_z : ((t5 : ZMod (b * h)).val : ZMod h) = ((w5 - h : ℕ) : ZMod h) := by
        rw [← ZMod.natCast_mod _ h, hy, htm]
      have hx_z : ((w0 : ZMod (a * h)).val : ZMod h) = (w0 : ZMod h) := by
        rw [← ZMod.natCast_mod _ h, hx, ZMod.natCast_mod]
      rw [hy_z, hx_z, ← hz2] at hz1
      simpa [ZMod.val_natCast] using congrArg ZMod.val (add_right_cancel hz1)
    let dec : Bool × ℕ → V := fun s =>
      if s.1 then eY (s.2 : ZMod (b * h)) else eX (s.2 : ZMod (a * h))
    let l : List V := [dec (false, w0), dec (b1, t1), dec (b2, t2), dec (b3, t3), dec (b4, t4), dec (true, t5)]
    -- Uniqueness of projection from `dec`:
    have hproj_det : ∀ s s' : Bool × ℕ, dec s = dec s' →
        (if s.1 then h + s.2 % h else s.2 % h) = (if s'.1 then h + s'.2 % h else s'.2 % h) := by
      rintro ⟨bs, ts⟩ ⟨bs', ts'⟩ heq
      cases bs <;> cases bs' <;> simp only [dec, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · have hv := congrArg (fun z => ZMod.val z % h) (eX.injective heq)
        simpa [hval_X] using hv
      · exact False.elim (hXY_disj _ _ heq)
      · exact False.elim (hXY_disj _ _ heq.symm)
      · have hv := congrArg (fun z => ZMod.val z % h) (eY.injective heq)
        simp only [hval_Y] at hv; rw [hv]
    have hnd_list := listNodupNat_sound hnd_w
    have hl_nd : l.Nodup := by
      have hne_dec : ∀ s₁ s₂ : Bool × ℕ,
          (if s₁.1 then h + s₁.2 % h else s₁.2 % h) ≠ (if s₂.1 then h + s₂.2 % h else s₂.2 % h) →
          dec s₁ ≠ dec s₂ := fun s₁ s₂ hne heq => hne (hproj_det s₁ s₂ heq)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_list
      simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨hne_dec _ _ (by rw [hp0, hp1]; exact hnd_list.1.1),
               hne_dec _ _ (by rw [hp0, hp2]; exact hnd_list.1.2.1),
               hne_dec _ _ (by rw [hp0, hp3]; exact hnd_list.1.2.2.1),
               hne_dec _ _ (by rw [hp0, hp4]; exact hnd_list.1.2.2.2.1),
               hne_dec _ _ (by rw [hp0, hp5]; exact hnd_list.1.2.2.2.2)⟩,
              ⟨hne_dec _ _ (by rw [hp1, hp2]; exact hnd_list.2.1.1),
               hne_dec _ _ (by rw [hp1, hp3]; exact hnd_list.2.1.2.1),
               hne_dec _ _ (by rw [hp1, hp4]; exact hnd_list.2.1.2.2.1),
               hne_dec _ _ (by rw [hp1, hp5]; exact hnd_list.2.1.2.2.2)⟩,
              ⟨hne_dec _ _ (by rw [hp2, hp3]; exact hnd_list.2.2.1.1),
               hne_dec _ _ (by rw [hp2, hp4]; exact hnd_list.2.2.1.2.1),
               hne_dec _ _ (by rw [hp2, hp5]; exact hnd_list.2.2.1.2.2)⟩,
              ⟨hne_dec _ _ (by rw [hp3, hp4]; exact hnd_list.2.2.2.1.1),
               hne_dec _ _ (by rw [hp3, hp5]; exact hnd_list.2.2.2.1.2)⟩,
              hne_dec _ _ (by rw [hp4, hp5]; exact hnd_list.2.2.2.2.1), not_false, List.nodup_nil⟩
    have hl_cyc : IsDirCycle D l :=
      ⟨List.cons_ne_nil _ _, hl_nd, ⟨hd01, hd12, hd23, hd34, hd45, trivial⟩, hd50_w0⟩
    have hl_W : ∀ z ∈ l, z ∈ W := by
      intro z hz
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [dec]; split_ifs <;> first | exact heXW _ | exact heYW _)
    refine ⟨l, hl_cyc, hl_W, fun z hz => ?_⟩
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨w0, by simp, false, w0, rfl, hp0⟩
    · exact ⟨w1, by simp, b1, t1, rfl, hp1⟩
    · exact ⟨w2, by simp, b2, t2, rfl, hp2⟩
    · exact ⟨w3, by simp, b3, t3, rfl, hp3⟩
    · exact ⟨w4, by simp, b4, t4, rfl, hp4⟩
    · exact ⟨w5, by simp, true, t5, rfl, hp5⟩
  -- Apply `hlift_cyc` to `[c1, c2, c3]`!
  rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩ <;>
    try (simp only [isThreeDisjMixedQuot, isThreeDisjSixCycles] at hcs; exact Bool.noConfusion hcs)
  simp only [isThreeDisjMixedQuot, isThreeDisjSixCycles, Bool.and_eq_true, List.all_cons,
    List.all_nil, Bool.and_true] at hcs
  obtain ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hnd123⟩, ⟨hm1, hm2, hm3⟩⟩ := hcs
  obtain ⟨l1, hl1_c, hl1_W, hl1_p⟩ := hlift_cyc c1 hc1 hm1
  obtain ⟨l2, hl2_c, hl2_W, hl2_p⟩ := hlift_cyc c2 hc2 hm2
  obtain ⟨l3, hl3_c, hl3_W, hl3_p⟩ := hlift_cyc c3 hc3 hm3
  have hnd_all := listNodupNat_sound hnd123
  have hproj_eq : ∀ (b₁ b₂ : Bool) (t₁ t₂ : ℕ),
      (if b₁ then eY (t₁ : ZMod (b * h)) else eX (t₁ : ZMod (a * h))) =
      (if b₂ then eY (t₂ : ZMod (b * h)) else eX (t₂ : ZMod (a * h))) →
      (if b₁ then h + t₁ % h else t₁ % h) = (if b₂ then h + t₂ % h else t₂ % h) := by
    intro b₁ b₂ t₁ t₂ heq
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
    · have hv := congrArg (fun z => ZMod.val z % h) (eX.injective heq)
      simpa [hval_X] using hv
    · exact False.elim (hXY_disj _ _ heq)
    · exact False.elim (hXY_disj _ _ heq.symm)
    · have hv := congrArg (fun z => ZMod.val z % h) (eY.injective heq)
      simp only [hval_Y] at hv; rw [hv]
  have hdisj_of_proj : ∀ {la lb : List V} {ca cb : List Nat},
      (∀ z ∈ la, ∃ w ∈ ca, ∃ (b' : Bool) (t' : ℕ),
        z = (if b' then eY (t' : ZMod (b * h)) else eX (t' : ZMod (a * h))) ∧
        (if b' then h + t' % h else t' % h) = w) →
      (∀ z ∈ lb, ∃ w ∈ cb, ∃ (b' : Bool) (t' : ℕ),
        z = (if b' then eY (t' : ZMod (b * h)) else eX (t' : ZMod (a * h))) ∧
        (if b' then h + t' % h else t' % h) = w) →
      (∀ w ∈ ca, w ∉ cb) → ∀ z, z ∈ la → z ∉ lb := by
    intro la lb ca cb hpa hpb hcd z hza hzb
    obtain ⟨wa, hwa, ba, ta, hzaEq, hpaEq⟩ := hpa z hza
    obtain ⟨wb, hwb, bb, tb, hzbEq, hpbEq⟩ := hpb z hzb
    have hweq : wa = wb := by
      rw [← hpaEq, ← hpbEq]
      exact hproj_eq ba bb ta tb (hzaEq.symm.trans hzbEq)
    exact hcd wa hwa (hweq ▸ hwb)
  have hnd12_3 := List.nodup_append.mp hnd_all
  have hnd1_2 := List.nodup_append.mp hnd12_3.1
  have hcd12 : ∀ w ∈ c1, w ∉ c2 := fun w h1 h2 => hnd1_2.2.2 w h1 w h2 rfl
  have hcd13 : ∀ w ∈ c1, w ∉ c3 := fun w h1 h3 => hnd12_3.2.2 w (List.mem_append_left c2 h1) w h3 rfl
  have hcd23 : ∀ w ∈ c2, w ∉ c3 := fun w h2 h3 => hnd12_3.2.2 w (List.mem_append_right c1 h2) w h3 rfl
  exact hno4 (four_cycles_of_three_in_W hA hnoAW hl1_c hl2_c hl3_c hl1_W hl2_W hl3_W
    (hdisj_of_proj hl1_p hl2_p hcd12)
    (hdisj_of_proj hl1_p hl3_p hcd13)
    (hdisj_of_proj hl2_p hl3_p hcd23))

/-- Soundness of `crossRet5One`, `crossRet5Pair`, `crossRet6One`, `crossRet6Pair`, and 3-pair
selected returns on a 2-orbit skeleton (`5 ≤ h`). -/
private lemma two_orbit_no_crossRet {V : Type*} [DecidableEq V] {D : Digraph V}
    {h a b : ℕ} (hh5 : 5 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hg6 : ∀ cy : List V, IsDirCycle D cy → 6 ≤ cy.length)
    (f : V → V) (hf_nobypass : ∀ x w : V, D.adj x w → ¬ D.adj w (f x))
    {A : List V} {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno1 : ¬ ∃ B : List V, IsAdmissibleCycle D 6 A B ∧ unselectedCount f B = 0)
    (eX : ZMod (a * h) ↪ V) (eY : ZMod (b * h) ↪ V)
    (heXW : ∀ x, eX x ∈ W) (heYW : ∀ y, eY y ∈ W)
    (hXY_disj : ∀ x y, eX x ≠ eY y)
    (hfX : ∀ x, f (eX x) = eX (x + 1)) (hfY : ∀ y, f (eY y) = eY (y + 1))
    {u v c d : ℕ} (hu_mod : u % h = c) (hv_mod : d ≠ 0 → v % h = d)
    (hX1 : ∀ x, D.adj (eX x) (eX (x + 1)))
    (hXu : ∀ x, D.adj (eX x) (eX (x + (u : ZMod (a * h)))) ∧ eX (x + (u : ZMod (a * h))) ≠ f (eX x))
    (hYv : d ≠ 0 → ∀ y, D.adj (eY y) (eY (y + (v : ZMod (b * h)))) ∧ eY (y + (v : ZMod (b * h))) ≠ f (eY y))
    {xy yx : List Nat}
    (hXY : ∀ r ∈ xy, ∀ x y, (y.val + a * h - x.val) % h = r % h → D.adj (eX x) (eY y))
    (hYX : ∀ r ∈ yx, ∀ y x, (x.val + b * h - y.val) % h = r % h → D.adj (eY y) (eX x)) :
    let d2 := if d == 0 then c else d
    (∀ i ∈ xy, ∀ j ∈ yx, (i + j) % h ≠ 1) ∧
    (∀ i ∈ xy, ∀ j ∈ yx, crossRet5One h c d2 ((i + j) % h) = false) ∧
    (∀ i₁ ∈ xy, ∀ j₁ ∈ yx, ∀ i₂ ∈ xy, ∀ j₂ ∈ yx,
      crossRet5Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) = false) ∧
    (∀ i ∈ xy, ∀ j ∈ yx, crossRet6One h c d2 ((i + j) % h) = false) ∧
    (∀ i₁ ∈ xy, ∀ j₁ ∈ yx, ∀ i₂ ∈ xy, ∀ j₂ ∈ yx,
      crossRet6Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) = false) ∧
    (∀ i₁ ∈ xy, ∀ j₁ ∈ yx, ∀ i₂ ∈ xy, ∀ j₂ ∈ yx, ∀ i₃ ∈ xy, ∀ j₃ ∈ yx,
      (((i₁ + j₁) % h) + ((i₂ + j₂) % h) + ((i₃ + j₃) % h)) % h ≠ 0) := by
  intro d2
  have hh0 : 0 < h := by omega
  have : NeZero (a * h) := ⟨Nat.ne_of_gt (Nat.mul_pos ha hh0)⟩
  have : NeZero (b * h) := ⟨Nat.ne_of_gt (Nat.mul_pos hb hh0)⟩
  have : NeZero h := ⟨Nat.ne_of_gt hh0⟩
  have hd2_eq : d2 = if d = 0 then c else d := by
    dsimp only [d2]; by_cases hd : d = 0 <;> simp [hd]
  -- Helper: reject any mixed closed walk of length `≤ 5` (`k0 + k1 + k2 + 2*ps.length ≤ 5`).
  have hno5 : ∀ (k0 k1 k2 : ℕ) (ps : List (ℕ × ℕ)), ps ≠ [] →
      (∀ p ∈ ps, p.1 ∈ xy ∧ p.2 ∈ yx) → k0 + k1 + k2 + 2 * ps.length ≤ 5 →
      (k0 + k1 * c + k2 * d2 + (ps.map fun p => p.1 + p.2).sum) % h = 0 → False := by
    intro k0 k1 k2 ps hne hpm hle hsum
    rw [hd2_eq] at hsum
    obtain ⟨l, hneL, hlenL, hw, hcl, _, _⟩ :=
      two_orbit_mixed_closed_walk hh0 ha hb eX eY hu_mod hv_mod hX1 (fun x => (hXu x).1)
        (fun hd y => (hYv hd y).1) hXY hYX k0 k1 k2 ps hne hpm hsum
    exact no_closed_walk_le_five hg6 hneL (by omega) hw hcl
  -- Helper: reject any selected mixed closed walk of length `≤ 6` (`k1 + k2 + 2*ps.length ≤ 6`).
  have hno6 : ∀ (k1 k2 : ℕ) (ps : List (ℕ × ℕ)), ps ≠ [] →
      (∀ p ∈ ps, p.1 ∈ xy ∧ p.2 ∈ yx) → k1 + k2 + 2 * ps.length ≤ 6 →
      (k1 * c + k2 * d2 + (ps.map fun p => p.1 + p.2).sum) % h = 0 → False := by
    intro k1 k2 ps hne hpm hle hsum
    rw [hd2_eq] at hsum
    obtain ⟨l, hneL, hlenL, hw, hcl, hXYl, hsel⟩ :=
      two_orbit_mixed_closed_walk hh0 ha hb eX eY hu_mod hv_mod hX1 (fun x => (hXu x).1)
        (fun hd y => (hYv hd y).1) hXY hYX 0 k1 k2 ps hne hpm (by simpa using hsum)
    by_cases hlt6 : l.length ≤ 5
    · exact no_closed_walk_le_five hg6 hneL hlt6 hw hcl
    · have hlen6 : l.length = 6 := by omega
      refine selected_closed_walk_len6_false hg6 f hnoAW hno1 hlen6
        (fun x hx => by rcases hXYl x hx with ⟨i, rfl⟩ | ⟨j, rfl⟩; exact heXW i; exact heYW j) ?_
      intro idx hidx
      have hidxL : idx < l.length := by omega
      have hget2 : l[(idx + 1) % 6]'(by omega) =
          l[(idx + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by congr 1; rw [hlen6]
      rw [hget2]
      have hadj : D.adj (l[idx]'hidxL) (l[(idx + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
        by_cases hlt : idx + 1 < l.length
        · have hm : (idx + 1) % l.length = idx + 1 := Nat.mod_eq_of_lt hlt
          have hg : l[(idx + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[idx + 1]'hlt := by congr 1
          rw [hg]; exact isDirWalk_adj_getElem hw idx hlt
        · have heq : idx = l.length - 1 := by omega
          have hm : (idx + 1) % l.length = 0 := by
            rw [heq, show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
          have g1 : l[idx]'hidxL = l.getLast hneL := by rw [List.getLast_eq_getElem]; congr 1
          have g2 : l[(idx + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l.head hneL := by
            rw [List.head_eq_getElem]; congr 1
          rw [g1, g2]; exact hcl
      refine ⟨hadj, ?_⟩
      rcases hsel rfl idx hidxL with ⟨i, h1, h2⟩ | ⟨hd, j, h1, h2⟩ | ⟨i, j, h1, h2⟩ | ⟨j, i, h1, h2⟩
      · rw [h1, h2]; exact (hXu i).2
      · rw [h1, h2]; exact (hYv hd j).2
      · rw [h1, h2, hfX i]; exact fun heq => hXY_disj _ _ heq.symm
      · rw [h1, h2, hfY j]; exact fun heq => hXY_disj _ _ heq
  -- Simplify modular sums with `(i + j) % h`:
  have hmod_add1 : ∀ (k0 k1 k2 i j : ℕ),
      (k0 + k1 * c + k2 * d2 + (i + j)) % h =
      (k0 + ((i + j) % h + k1 * c + k2 * d2)) % h := fun k0 k1 k2 i j => by
    have hz : ((k0 + k1 * c + k2 * d2 + (i + j) : ℕ) : ZMod h) =
        ((k0 + ((i + j) % h + k1 * c + k2 * d2) : ℕ) : ZMod h) := by
      push_cast; rw [ZMod.natCast_mod, Nat.cast_add]; ring
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hmod_add2 : ∀ (k0 k1 k2 i₁ j₁ i₂ j₂ : ℕ),
      (k0 + k1 * c + k2 * d2 + (i₁ + j₁ + (i₂ + j₂))) % h =
      (k0 + ((((i₁ + j₁) % h) + ((i₂ + j₂) % h)) % h + k1 * c + k2 * d2)) % h := fun k0 k1 k2 i₁ j₁ i₂ j₂ => by
    have hz : ((k0 + k1 * c + k2 * d2 + (i₁ + j₁ + (i₂ + j₂)) : ℕ) : ZMod h) =
        ((k0 + ((((i₁ + j₁) % h) + ((i₂ + j₂) % h)) % h + k1 * c + k2 * d2) : ℕ) : ZMod h) := by
      push_cast; rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_add]; ring
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1) `1 ∉ pairs` (2-step bypass of `f (eX 0) = eX 1`)!
    intro i hi j hj h1
    have hval_X : ∀ t : ℕ, ((t : ZMod (a * h)).val) % h = t % h := fun t => by
      rw [ZMod.val_natCast]; exact Nat.mod_mod_of_dvd t ⟨a, by ring⟩
    have hval_Y : ∀ t : ℕ, ((t : ZMod (b * h)).val) % h = t % h := fun t => by
      rw [ZMod.val_natCast]; exact Nat.mod_mod_of_dvd t ⟨b, by ring⟩
    have hadj1 : D.adj (eX 0) (eY (i : ZMod (b * h))) := by
      apply hXY i hi
      simp only [ZMod.val_zero, Nat.sub_zero, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
      exact hval_Y i
    have hadj2 : D.adj (eY (i : ZMod (b * h))) (eX 1) := by
      apply hYX j hj
      have h1lt : 1 < a * h := by nlinarith
      have h1v : (1 : ZMod (a * h)).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (n := a * h) h1lt
      have hle_y : (i : ZMod (b * h)).val < b * h := ZMod.val_lt _
      have hz1 : (((1 : ZMod (a * h)).val + b * h - (i : ZMod (b * h)).val : ℕ) : ZMod h) +
          ((i : ZMod (b * h)).val : ZMod h) = ((1 : ZMod (a * h)).val : ZMod h) := by
        have hs : (1 : ZMod (a * h)).val + b * h - (i : ZMod (b * h)).val +
            (i : ZMod (b * h)).val = (1 : ZMod (a * h)).val + b * h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have hy_z : ((i : ZMod (b * h)).val : ZMod h) = (i : ZMod h) := by
        rw [← ZMod.natCast_mod _ h, hval_Y i, ZMod.natCast_mod]
      have h1_z : ((1 : ZMod (a * h)).val : ZMod h) = (1 : ZMod h) := by rw [h1v]; simp
      have hij_z : (i : ZMod h) + (j : ZMod h) = 1 := by
        have : ((i + j : ℕ) : ZMod h) = ((1 : ℕ) : ZMod h) := by
          rw [← ZMod.natCast_mod (i + j) h, h1]
        simpa using this
      rw [hy_z, h1_z, ← hij_z, add_comm (i : ZMod h)] at hz1
      have hzeq := add_right_cancel hz1
      have hv := congrArg ZMod.val hzeq
      rw [ZMod.val_natCast (n := h), ZMod.val_natCast (n := h)] at hv
      exact hv
    have hf0 : f (eX 0) = eX 1 := by simpa using hfX 0
    exact hf_nobypass (eX 0) (eY (i : ZMod (b * h))) hadj1 (hf0.symm ▸ hadj2)
  · -- 2) `crossRet5One = false`
    intro i hi j hj
    by_contra hne; have ht : crossRet5One h c d2 ((i + j) % h) = true := by
      cases hv : crossRet5One h c d2 ((i + j) % h) <;> simp_all
    simp only [crossRet5One, Bool.or_eq_true, beq_iff_eq] at ht
    have hgo : ∀ (k1 k2 r : ℕ), k1 + k2 + r ≤ 3 →
        hitRange h r ((((i + j) % h) + k1 * c + k2 * d2) % h) = true → False := fun k1 k2 r hl hr => by
      obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hh0 (by omega) hr
      refine hno5 k0 k1 k2 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp; omega) ?_
      rw [List.map_singleton, List.sum_singleton, hmod_add1]; exact hm
    rcases ht with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
    · exact hgo 0 0 3 (by omega) (by simpa using h0)
    · exact hgo 1 0 2 (by omega) (by simpa using h1)
    · exact hgo 0 1 2 (by omega) (by simpa using h2)
    · exact hgo 2 0 1 (by omega) (by simpa using h3)
    · exact hgo 1 1 1 (by omega) (by simpa [Nat.add_assoc] using h4)
    · exact hgo 0 2 1 (by omega) (by simpa using h5)
    · exact hno5 0 3 0 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp)
        (by rw [List.map_singleton, List.sum_singleton, hmod_add1]; simpa using h6)
    · exact hno5 0 2 1 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp)
        (by rw [List.map_singleton, List.sum_singleton, hmod_add1]; simpa [Nat.add_assoc] using h7)
    · exact hno5 0 1 2 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp)
        (by rw [List.map_singleton, List.sum_singleton, hmod_add1]; simpa [Nat.add_assoc] using h8)
    · exact hno5 0 0 3 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp)
        (by rw [List.map_singleton, List.sum_singleton, hmod_add1]; simpa using h9)
  · -- 3) `crossRet5Pair = false`
    intro i₁ hi1 j₁ hj1 i₂ hi2 j₂ hj2
    by_contra hne
    have ht : crossRet5Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) = true := by
      cases hv : crossRet5Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) <;> simp_all
    simp only [crossRet5Pair, Bool.or_eq_true, beq_iff_eq] at ht
    have hpm : ∀ p ∈ [(i₁, j₁), (i₂, j₂)], p.1 ∈ xy ∧ p.2 ∈ yx := by simp [hi1, hj1, hi2, hj2]
    rcases ht with (h0 | hc) | hd
    · obtain ⟨k0, hk0, hm⟩ := hitRange_mod_sound hh0 (by omega) h0
      refine hno5 k0 0 0 [(i₁, j₁), (i₂, j₂)] (List.cons_ne_nil _ _) hpm (by simp; omega) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hmod_add2, zero_mul, zero_mul, add_zero, add_zero, Nat.add_mod_mod]; exact hm
    · refine hno5 0 1 0 [(i₁, j₁), (i₂, j₂)] (List.cons_ne_nil _ _) hpm (by simp) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hmod_add2]; simpa only [zero_add, one_mul, zero_mul, add_zero] using hc
    · refine hno5 0 0 1 [(i₁, j₁), (i₂, j₂)] (List.cons_ne_nil _ _) hpm (by simp) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hmod_add2]; simpa only [zero_add, zero_mul, add_zero, one_mul] using hd
  · -- 4) `crossRet6One = false`
    intro i hi j hj
    by_contra hne
    have ht : crossRet6One h c d2 ((i + j) % h) = true := by
      cases hv : crossRet6One h c d2 ((i + j) % h) <;> simp_all
    simp only [crossRet6One, Bool.or_eq_true, beq_iff_eq] at ht
    have hgo : ∀ (k1 k2 : ℕ), k1 + k2 ≤ 4 → (((i + j) % h) + k1 * c + k2 * d2) % h = 0 → False := by
      intro k1 k2 hl hm
      refine hno6 k1 k2 [(i, j)] (List.cons_ne_nil _ _) (by simp [hi, hj]) (by simp; omega) ?_
      have h1 := hmod_add1 0 k1 k2 i j
      simp only [zero_add] at h1
      rw [List.map_singleton, List.sum_singleton, h1]; exact hm
    rcases ht with (((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14
    · exact hgo 0 0 (by omega) (by simpa using h0)
    · exact hgo 1 0 (by omega) (by simpa using h1)
    · exact hgo 0 1 (by omega) (by simpa using h2)
    · exact hgo 2 0 (by omega) (by simpa using h3)
    · exact hgo 1 1 (by omega) (by simpa [Nat.add_assoc] using h4)
    · exact hgo 0 2 (by omega) (by simpa using h5)
    · exact hgo 3 0 (by omega) (by simpa using h6)
    · exact hgo 2 1 (by omega) (by simpa [Nat.add_assoc] using h7)
    · exact hgo 1 2 (by omega) (by simpa [Nat.add_assoc] using h8)
    · exact hgo 0 3 (by omega) (by simpa using h9)
    · exact hgo 4 0 (by omega) (by simpa using h10)
    · exact hgo 3 1 (by omega) (by simpa [Nat.add_assoc] using h11)
    · exact hgo 2 2 (by omega) (by simpa [Nat.add_assoc] using h12)
    · exact hgo 1 3 (by omega) (by simpa [Nat.add_assoc] using h13)
    · exact hgo 0 4 (by omega) (by simpa using h14)
  · -- 5) `crossRet6Pair = false`
    intro i₁ hi1 j₁ hj1 i₂ hi2 j₂ hj2
    by_contra hne
    have ht : crossRet6Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) = true := by
      cases hv : crossRet6Pair h c d2 ((i₁ + j₁) % h) ((i₂ + j₂) % h) <;> simp_all
    simp only [crossRet6Pair, Bool.or_eq_true, beq_iff_eq] at ht
    have hpm : ∀ p ∈ [(i₁, j₁), (i₂, j₂)], p.1 ∈ xy ∧ p.2 ∈ yx := by simp [hi1, hj1, hi2, hj2]
    have hgo : ∀ (k1 k2 : ℕ), k1 + k2 ≤ 2 →
        ((((i₁ + j₁) % h + (i₂ + j₂) % h) % h) + k1 * c + k2 * d2) % h = 0 → False := by
      intro k1 k2 hl hm
      refine hno6 k1 k2 [(i₁, j₁), (i₂, j₂)] (List.cons_ne_nil _ _) hpm (by simp; omega) ?_
      have h1 := hmod_add2 0 k1 k2 i₁ j₁ i₂ j₂
      simp only [zero_add] at h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1]; exact hm
    rcases ht with ((((h0 | h1) | h2) | h3) | h4) | h5
    · exact hgo 0 0 (by omega) (by simpa using h0)
    · exact hgo 1 0 (by omega) (by simpa using h1)
    · exact hgo 0 1 (by omega) (by simpa using h2)
    · exact hgo 2 0 (by omega) (by simpa using h3)
    · exact hgo 1 1 (by omega) (by simpa [Nat.add_assoc] using h4)
    · exact hgo 0 2 (by omega) (by simpa using h5)
  · -- 6) 3-pair sum ≠ 0 mod `h`
    intro i₁ hi1 j₁ hj1 i₂ hi2 j₂ hj2 i₃ hi3 j₃ hj3 hm
    have hpm : ∀ p ∈ [(i₁, j₁), (i₂, j₂), (i₃, j₃)], p.1 ∈ xy ∧ p.2 ∈ yx := by
      simp [hi1, hj1, hi2, hj2, hi3, hj3]
    refine hno6 0 0 [(i₁, j₁), (i₂, j₂), (i₃, j₃)] (List.cons_ne_nil _ _) hpm (by simp) ?_
    simp only [zero_mul, add_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hz : ((i₁ + j₁ + (i₂ + j₂ + (i₃ + j₃)) : ℕ) : ZMod h) =
        ((((i₁ + j₁) % h) + ((i₂ + j₂) % h) + ((i₃ + j₃) % h) : ℕ) : ZMod h) := by
      push_cast; rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_add, Nat.cast_add]; ring
    have hveq : (i₁ + j₁ + (i₂ + j₂ + (i₃ + j₃))) % h =
        (((i₁ + j₁) % h) + ((i₂ + j₂) % h) + ((i₃ + j₃) % h)) % h := by
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    rw [hveq]; exact hm

/-- Soundness of `fastThreeShifts42` and `fastThreeShifts33`: 3 disjoint translates of the
mixed quotient 6-window yield `isThreeDisjMixedQuot = true`, hence 4 disjoint cycles! -/
private lemma findD2Up42_sound {h x0 x1 x2 x3 y0 y1 d1 : ℕ} :
    ∀ (d2 fuel : ℕ), findD2Up42 h x0 x1 x2 x3 y0 y1 d1 d2 fuel = true →
      ∃ d2', d2 ≤ d2' ∧ disj42 h x0 x1 x2 x3 y0 y1 d2' = true ∧
        disj42 h x0 x1 x2 x3 y0 y1 (d2' - d1) = true
  | _, 0, hh => by simp [findD2Up42] at hh
  | d2, fuel + 1, hh => by
    simp only [findD2Up42] at hh
    split at hh
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨d2, le_refl _, hc.1, hc.2⟩
    · obtain ⟨d2', hle, h1, h2⟩ := findD2Up42_sound (d2 + 1) fuel hh
      exact ⟨d2', by omega, h1, h2⟩

private lemma findD1Up42_sound {h x0 x1 x2 x3 y0 y1 : ℕ} :
    ∀ (d1 fuel : ℕ), findD1Up42 h x0 x1 x2 x3 y0 y1 d1 fuel = true →
      ∃ d1' d2', d1' < d2' ∧ disj42 h x0 x1 x2 x3 y0 y1 d1' = true ∧
        disj42 h x0 x1 x2 x3 y0 y1 d2' = true ∧
        disj42 h x0 x1 x2 x3 y0 y1 (d2' - d1') = true
  | _, 0, hh => by simp [findD1Up42] at hh
  | d1, fuel + 1, hh => by
    simp only [findD1Up42] at hh
    split at hh
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨d2', hle, h2, h12⟩ := findD2Up42_sound (d1 + 1) fuel hc.2
      exact ⟨d1, d2', by omega, hc.1, h2, h12⟩
    · exact findD1Up42_sound (d1 + 1) fuel hh

private lemma findD2Up33_sound {h x0 x1 x2 y0 y1 y2 d1 : ℕ} :
    ∀ (d2 fuel : ℕ), findD2Up33 h x0 x1 x2 y0 y1 y2 d1 d2 fuel = true →
      ∃ d2', d2 ≤ d2' ∧ disj33 h x0 x1 x2 y0 y1 y2 d2' = true ∧
        disj33 h x0 x1 x2 y0 y1 y2 (d2' - d1) = true
  | _, 0, hh => by simp [findD2Up33] at hh
  | d2, fuel + 1, hh => by
    simp only [findD2Up33] at hh
    split at hh
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨d2, le_refl _, hc.1, hc.2⟩
    · obtain ⟨d2', hle, h1, h2⟩ := findD2Up33_sound (d2 + 1) fuel hh
      exact ⟨d2', by omega, h1, h2⟩

private lemma findD1Up33_sound {h x0 x1 x2 y0 y1 y2 : ℕ} :
    ∀ (d1 fuel : ℕ), findD1Up33 h x0 x1 x2 y0 y1 y2 d1 fuel = true →
      ∃ d1' d2', d1' < d2' ∧ disj33 h x0 x1 x2 y0 y1 y2 d1' = true ∧
        disj33 h x0 x1 x2 y0 y1 y2 d2' = true ∧
        disj33 h x0 x1 x2 y0 y1 y2 (d2' - d1') = true
  | _, 0, hh => by simp [findD1Up33] at hh
  | d1, fuel + 1, hh => by
    simp only [findD1Up33] at hh
    split at hh
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨d2', hle, h2, h12⟩ := findD2Up33_sound (d1 + 1) fuel hc.2
      exact ⟨d1, d2', by omega, hc.1, h2, h12⟩
    · exact findD1Up33_sound (d1 + 1) fuel hh

/-- Helper: given a single mixed quotient 6-cycle `w = [w0..w5]` (`w0 < h`, `h ≤ w5`) in
`quotAdj h c d xy yx` whose `X`-parts and `Y`-parts have two shifts `d1, d2` making the 3
simultaneous shifts pairwise disjoint, `isThreeDisjMixedQuot` holds for the 3 shifted cycles! -/
private lemma shift_mixed_quot_three_disj {h c d : ℕ} {xy yx : List Nat} (hh : 0 < h)
    {w0 w1 w2 w3 w4 w5 : ℕ}
    (hcy0 : isSixCycleIn (2 * h) (quotAdj h c d xy yx) [w0, w1, w2, w3, w4, w5] = true)
    (hw0 : w0 < h) (hw5 : h ≤ w5)
    {d1 d2 : ℕ}
    (hdisj_pair : ∀ (s t : ℕ), (s = 0 ∧ t = d1) ∨ (s = 0 ∧ t = d2) ∨ (s = d1 ∧ t = d2) →
      ∀ u ∈ [w0, w1, w2, w3, w4, w5], ∀ v ∈ [w0, w1, w2, w3, w4, w5],
        (if u < h then (u + s) % h else h + (u - h + s) % h) ≠
        (if v < h then (v + t) % h else h + (v - h + t) % h)) :
    let sh := fun (s u : ℕ) => if u < h then (u + s) % h else h + (u - h + s) % h
    isThreeDisjMixedQuot h c d xy yx
      [[w0, w1, w2, w3, w4, w5].map (sh 0),
       [w0, w1, w2, w3, w4, w5].map (sh d1),
       [w0, w1, w2, w3, w4, w5].map (sh d2)] = true := by
  intro sh
  have : NeZero h := ⟨Nat.ne_of_gt hh⟩
  -- `sh s` is injective on `0..2h-1` and preserves `quotAdj h c d xy yx`!
  have hsh_lt : ∀ s u, u < 2 * h → sh s u < 2 * h := by
    intro s u hu; dsimp only [sh]; split_ifs
    · exact lt_of_lt_of_le (Nat.mod_lt _ hh) (by omega)
    · have := Nat.mod_lt (u - h + s) hh; omega
  have hsh_inj : ∀ s u v, u < 2 * h → v < 2 * h → sh s u = sh s v → u = v := by
    intro s u v hu hv heq
    dsimp only [sh] at heq
    split_ifs at heq with hu' hv'
    · have hz : ((u + s : ℕ) : ZMod h) = ((v + s : ℕ) : ZMod h) := by
        rw [← ZMod.natCast_mod (u + s) h, ← ZMod.natCast_mod (v + s) h, heq]
      have huz : (u : ZMod h) = (v : ZMod h) := by push_cast at hz; exact add_right_cancel hz
      have hval := congrArg ZMod.val huz
      rwa [ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv'] at hval
    · have := Nat.mod_lt (u + s) hh; omega
    · have := Nat.mod_lt (v + s) hh; omega
    · have hmod : (u - h + s) % h = (v - h + s) % h := by omega
      have hz : ((u - h + s : ℕ) : ZMod h) = ((v - h + s : ℕ) : ZMod h) := by
        rw [← ZMod.natCast_mod (u - h + s) h, ← ZMod.natCast_mod (v - h + s) h, hmod]
      have huz : ((u - h : ℕ) : ZMod h) = ((v - h : ℕ) : ZMod h) := by
        push_cast at hz; exact add_right_cancel hz
      have hval := congrArg ZMod.val huz
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  have hsh_adj : ∀ s u v, u < 2 * h → v < 2 * h →
      quotAdj h c d xy yx u v = true → quotAdj h c d xy yx (sh s u) (sh s v) = true := by
    intro s u v hu hv hadj
    have hdiff_inv : ∀ x y : ℕ, x < h → y < h →
        ((y + s) % h + h - (x + s) % h) % h = (y + h - x) % h := fun x y hx hy => by
      have h1 : ((((y + s) % h + h - (x + s) % h : ℕ) : ZMod h)) + (((x + s) % h : ℕ) : ZMod h) =
          (((y + s) % h : ℕ) : ZMod h) := by
        have hlt := Nat.mod_lt (x + s) hh
        have hs : (y + s) % h + h - (x + s) % h + (x + s) % h = (y + s) % h + h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
      have h2 : (((y + h - x : ℕ) : ZMod h)) + (x : ZMod h) = (y : ZMod h) := by
        have hs : y + h - x + x = y + h := by omega
        rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at h1
      have h3 : (((y + s) % h + h - (x + s) % h : ℕ) : ZMod h) = (((y + h - x : ℕ) : ZMod h)) := by
        push_cast at h1; linear_combination h1 - h2
      simpa [ZMod.val_natCast] using congrArg ZMod.val h3
    have hadd_inv : ∀ x t : ℕ, ((x + s) % h + t) % h = ((x + t) % h + s) % h := fun x t => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    dsimp only [sh, quotAdj] at hadj ⊢
    by_cases huh : u < h <;> by_cases hvh : v < h
    · simp only [huh, hvh, ↓reduceIte, Nat.mod_lt _ hh, Bool.or_eq_true, beq_iff_eq] at hadj ⊢
      rcases hadj with rfl | rfl
      · left; exact (hadd_inv u 1).symm
      · right; exact (hadd_inv u c).symm
    · have hvm : v - h < h := by omega
      simp only [huh, hvh, ↓reduceIte, Nat.mod_lt _ hh,
        show ¬ (h + (v - h + s) % h < h) by omega,
        show h + (v - h + s) % h - h = (v - h + s) % h by omega,
        Bool.and_eq_true, decide_eq_true_eq, true_and] at hadj ⊢
      rw [hdiff_inv u (v - h) huh hvm]; exact hadj.2
    · have hum : u - h < h := by omega
      simp only [huh, hvh, hum, ↓reduceIte, Nat.mod_lt _ hh,
        show ¬ (h + (u - h + s) % h < h) by omega,
        show h + (u - h + s) % h - h = (u - h + s) % h by omega] at hadj ⊢
      rw [hdiff_inv (u - h) v hum hvh]; exact hadj
    · have hum : u - h < h := by omega
      have hvm : v - h < h := by omega
      simp only [huh, hvh, hum, hvm, ↓reduceIte,
        show ¬ (h + (u - h + s) % h < h) by omega,
        show ¬ (h + (v - h + s) % h < h) by omega,
        show h + (u - h + s) % h - h = (u - h + s) % h by omega,
        show h + (v - h + s) % h - h = (v - h + s) % h by omega,
        Nat.mod_lt _ hh, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne, decide_eq_true_eq, true_and] at hadj ⊢
      rcases hadj with h1 | ⟨hdne, hd_eq⟩
      · left; rw [h1]; exact (hadd_inv (u - h) 1).symm
      · right; exact ⟨hdne, by rw [hd_eq]; exact (hadd_inv (u - h) d).symm⟩
  -- Helper: `listNodupNat l = true ↔ l.Nodup`
  have hnd_iff : ∀ l : List Nat, listNodupNat l = true ↔ l.Nodup := by
    intro l
    induction l with
    | nil => simp [listNodupNat]
    | cons x xs ih =>
      simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at h1; exact Bool.noConfusion h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        cases hc : xs.contains x
        · rfl
        · exact (h1 (List.contains_iff_mem.mp hc)).elim
  simp only [isSixCycleIn, Bool.and_eq_true, decide_eq_true_eq] at hcy0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0b, hw1b⟩, hw2b⟩, hw3b⟩, hw4b⟩, hw5b⟩, hnd0⟩,
    ha01⟩, ha12⟩, ha23⟩, ha34⟩, ha45⟩, ha50⟩ := hcy0
  have hnd0' := (hnd_iff _).mp hnd0
  have hcyc_sh : ∀ s : ℕ,
      isSixCycleIn (2 * h) (quotAdj h c d xy yx) ([w0, w1, w2, w3, w4, w5].map (sh s)) = true := by
    intro s
    simp only [List.map, isSixCycleIn, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh_lt s w0 hw0b, hsh_lt s w1 hw1b⟩, hsh_lt s w2 hw2b⟩,
      hsh_lt s w3 hw3b⟩, hsh_lt s w4 hw4b⟩, hsh_lt s w5 hw5b⟩, ?_⟩,
      hsh_adj s w0 w1 hw0b hw1b ha01⟩, hsh_adj s w1 w2 hw1b hw2b ha12⟩,
      hsh_adj s w2 w3 hw2b hw3b ha23⟩, hsh_adj s w3 w4 hw3b hw4b ha34⟩,
      hsh_adj s w4 w5 hw4b hw5b ha45⟩, hsh_adj s w5 w0 hw5b hw0b ha50⟩
    rw [hnd_iff]
    have hlt_mem : ∀ u ∈ [w0, w1, w2, w3, w4, w5], u < 2 * h := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact List.Nodup.map_on (fun u hu v hv heq => hsh_inj s u v (hlt_mem u hu) (hlt_mem v hv) heq) hnd0'
  have hsh_mix : ∀ s : ℕ, sh s w0 < h ∧ h ≤ sh s w5 := fun s => by
    dsimp only [sh]
    simp only [hw0, show ¬ w5 < h by omega, ↓reduceIte]
    exact ⟨Nat.mod_lt _ hh, Nat.le_add_right _ _⟩
  simp only [isThreeDisjMixedQuot, isThreeDisjSixCycles, Bool.and_eq_true, List.all_cons,
    List.all_nil, Bool.and_true, List.map, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hcyc_sh 0, hcyc_sh d1⟩, hcyc_sh d2⟩, ?_⟩, hsh_mix 0, hsh_mix d1, hsh_mix d2⟩
  rw [hnd_iff]
  have hnd_each : ∀ s, ([w0, w1, w2, w3, w4, w5].map (sh s)).Nodup := fun s => by
    have hlt_mem : ∀ u ∈ [w0, w1, w2, w3, w4, w5], u < 2 * h := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact List.Nodup.map_on (fun u hu v hv heq => hsh_inj s u v (hlt_mem u hu) (hlt_mem v hv) heq) hnd0'
  have hdisj_list : ∀ s t, ((s = 0 ∧ t = d1) ∨ (s = 0 ∧ t = d2) ∨ (s = d1 ∧ t = d2)) →
      ∀ x ∈ [w0, w1, w2, w3, w4, w5].map (sh s),
      ∀ y ∈ [w0, w1, w2, w3, w4, w5].map (sh t), x ≠ y := by
    intro s t hst x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact hdisj_pair s t hst u hu v hv
  have h12 : ([w0, w1, w2, w3, w4, w5].map (sh 0) ++ [w0, w1, w2, w3, w4, w5].map (sh d1)).Nodup :=
    List.nodup_append.mpr ⟨hnd_each 0, hnd_each d1, hdisj_list 0 d1 (Or.inl ⟨rfl, rfl⟩)⟩
  refine List.nodup_append.mpr ⟨h12, hnd_each d2, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hx with h0 | h1
  · exact hdisj_list 0 d2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) x h0 y hy
  · exact hdisj_list d1 d2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) x h1 y hy

/-- Soundness of `isThreeDisjSixCycles (m + n) (liftAdj h u yx m n) cs = true`: yields 3 disjoint
6-cycles directly in `W` (`ZMod m ⊔ ZMod n`) + `A` = 4 disjoint cycles! -/
private lemma isThreeDisjSixCycles_liftAdj_false {V : Type*} [DecidableEq V] {D : Digraph V}
    {h a b : ℕ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    {A : List V} (hA : IsDirCycle D A) {W : Finset V}
    (hnoAW : ∀ x ∈ A, ∀ w ∈ W, ¬ D.adj x w)
    (hno4 : ¬ HasKDisjointDirCycles D 4)
    (eX : ZMod (a * h) ↪ V) (eY : ZMod (b * h) ↪ V)
    (heXW : ∀ x, eX x ∈ W) (heYW : ∀ y, eY y ∈ W)
    (hXY_disj : ∀ x y, eX x ≠ eY y)
    {u yx : ℕ}
    (hX1 : ∀ x, D.adj (eX x) (eX (x + 1)))
    (hXu : ∀ x, D.adj (eX x) (eX (x + (u : ZMod (a * h)))))
    (hY1 : ∀ y, D.adj (eY y) (eY (y + 1)))
    (hXY : ∀ x y, (y.val + a * h - x.val) % h = 0 → D.adj (eX x) (eY y))
    (hYX : ∀ y x, (x.val + b * h - y.val) % h = yx % h → D.adj (eY y) (eX x))
    (hyx_lt : yx < h)
    {cs : List (List Nat)}
    (hcs : isThreeDisjSixCycles (a * h + b * h) (liftAdj h u yx (a * h) (b * h)) cs = true) : False := by
  let m := a * h
  let n := b * h
  have hm : 0 < m := Nat.mul_pos ha hh
  have hn : 0 < n := Nat.mul_pos hb hh
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let dec : ℕ → V := fun x => if x < m then eX (x : ZMod m) else eY ((x - m : ℕ) : ZMod n)
  have hdec_W : ∀ x, dec x ∈ W := fun x => by
    dsimp only [dec]; split_ifs; exact heXW _; exact heYW _
  have hdec_inj : ∀ x y, x < m + n → y < m + n → dec x = dec y → x = y := by
    intro x y hx hy heq
    dsimp only [dec] at heq
    split_ifs at heq with hxm hym
    · have hv := congrArg ZMod.val (eX.injective heq)
      rwa [ZMod.val_natCast_of_lt hxm, ZMod.val_natCast_of_lt hym] at hv
    · exact False.elim (hXY_disj _ _ heq)
    · exact False.elim (hXY_disj _ _ heq.symm)
    · have hv := congrArg ZMod.val (eY.injective heq)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
  have hdec_adj : ∀ x y, x < m + n → y < m + n →
      liftAdj h u yx m n x y = true → D.adj (dec x) (dec y) := by
    intro x y hx hy hadj
    simp only [liftAdj] at hadj
    dsimp only [dec]
    by_cases hxm : x < m <;> by_cases hym : y < m
    · simp only [hxm, hym, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj ⊢
      rcases hadj with rfl | rfl
      · simpa [ZMod.natCast_mod, Nat.cast_add] using hX1 (x : ZMod m)
      · simpa [ZMod.natCast_mod, Nat.cast_add] using hXu (x : ZMod m)
    · simp only [hxm, hym, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj ⊢
      apply hXY
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hxm]
      exact hadj.2
    · simp only [hxm, hym, ↓reduceIte, show x - m < n by omega, beq_iff_eq] at hadj ⊢
      apply hYX
      rw [ZMod.val_natCast_of_lt hym, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hyx_lt]
      exact hadj
    · simp only [hxm, hym, ↓reduceIte, show x - m < n by omega, show y - m < n by omega,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, true_and] at hadj ⊢
      rw [hadj]
      simpa [ZMod.natCast_mod, Nat.cast_add] using hY1 ((x - m : ℕ) : ZMod n)
  rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩ <;>
    try (simp only [isThreeDisjSixCycles] at hcs; exact Bool.noConfusion hcs)
  simp only [isThreeDisjSixCycles, Bool.and_eq_true] at hcs
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hnd123⟩ := hcs
  have hcyc : ∀ c : List Nat, isSixCycleIn (m + n) (liftAdj h u yx m n) c = true →
      IsDirCycle D (c.map dec) ∧ (∀ z ∈ c.map dec, z ∈ W) ∧ ∀ x ∈ c, x < m + n := by
    intro c hc
    rcases c with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try (simp only [isSixCycleIn] at hc; exact Bool.noConfusion hc)
    simp only [isSixCycleIn, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hnd⟩, a01⟩, a12⟩, a23⟩, a34⟩, a45⟩, a50⟩ := hc
    have hlt_all : ∀ x ∈ [v0, v1, v2, v3, v4, v5], x < m + n := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnd_dec : ([v0, v1, v2, v3, v4, v5].map dec).Nodup :=
      List.Nodup.map_on (fun x hx y hy heq => hdec_inj x y (hlt_all x hx) (hlt_all y hy) heq)
        (listNodupNat_sound hnd)
    refine ⟨⟨List.cons_ne_nil _ _, hnd_dec,
      ⟨hdec_adj v0 v1 h0 h1 a01, hdec_adj v1 v2 h1 h2 a12, hdec_adj v2 v3 h2 h3 a23,
       hdec_adj v3 v4 h3 h4 a34, hdec_adj v4 v5 h4 h5 a45, trivial⟩,
      hdec_adj v5 v0 h5 h0 a50⟩,
      fun z hz => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz; exact hdec_W x, hlt_all⟩
  obtain ⟨hl1, hw1, hlt1⟩ := hcyc c1 hc1
  obtain ⟨hl2, hw2, hlt2⟩ := hcyc c2 hc2
  obtain ⟨hl3, hw3, hlt3⟩ := hcyc c3 hc3
  have hnd_all := listNodupNat_sound hnd123
  have hnd12_3 := List.nodup_append.mp hnd_all
  have hnd1_2 := List.nodup_append.mp hnd12_3.1
  have hdisj_map : ∀ {ca cb : List Nat},
      (∀ x ∈ ca, x < m + n) → (∀ y ∈ cb, y < m + n) → (∀ x ∈ ca, x ∉ cb) →
      ∀ z, z ∈ ca.map dec → z ∉ cb.map dec := by
    intro ca cb hta htb hcd z hza hzb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hza
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hzb
    exact hcd x hx (hdec_inj y x (htb y hy) (hta x hx) hyEq ▸ hy)
  exact hno4 (four_cycles_of_three_in_W hA hnoAW hl1 hl2 hl3 hw1 hw2 hw3
    (hdisj_map hlt1 hlt2 fun x h1 h2 => hnd1_2.2.2 x h1 x h2 rfl)
    (hdisj_map hlt1 hlt3 fun x h1 h3 => hnd12_3.2.2 x (List.mem_append_left c2 h1) x h3 rfl)
    (hdisj_map hlt2 hlt3 fun x h2 h3 => hnd12_3.2.2 x (List.mem_append_right c1 h2) x h3 rfl))

/-! ### 3.6: Soundness of `sourceCheckGraph` (Eliminating the 5 Non-`C₁₁` Survivors) -/

private lemma lookupAdj_of_map {far : List Nat} {f : Nat → List Nat} {x : Nat}
    (hnd : far.Nodup) (hx : x ∈ far) :
    lookupAdj (far.map fun k => (k, f k)) x = f x := by
  induction far with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, lookupAdj]
    rcases List.mem_cons.mp hx with rfl | hrest
    · simp
    · have hne : (a == x) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hrest))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

/-- Convert `HasDirWalk D u v k` to an explicit `IsDirWalk D p` of length `k + 1`. -/
private lemma exists_dirWalk_of_hasDirWalk {V : Type*} {D : Digraph V} :
    ∀ {k : ℕ} {u v : V}, HasDirWalk D u v k →
      ∃ p : List V, ∃ hne : p ≠ [],
        p.length = k + 1 ∧ IsDirWalk D p ∧ p.head hne = u ∧ p.getLast hne = v
  | 0, u, v, h => by
    change u = v at h; subst h
    exact ⟨[u], List.cons_ne_nil _ _, rfl, trivial, rfl, rfl⟩
  | k + 1, u, v, ⟨w, huw, hwv⟩ => by
    obtain ⟨p, hpne, hplen, hpw, hphd, hplt⟩ := exists_dirWalk_of_hasDirWalk hwv
    refine ⟨u :: p, List.cons_ne_nil u p, by simp [hplen], ?_, rfl, by rw [List.getLast_cons hpne, hplt]⟩
    cases p with
    | nil => exact (hpne rfl).elim
    | cons b r => simp only [List.head_cons] at hphd; subst hphd; exact ⟨huw, hpw⟩

/-- Reachability witness from `reachInList outL k x y = true` to `outBall D`. -/
private lemma reachInList_mem_outBall {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : ℕ} (φ : Fin M → V) (outL : Nat → List Nat)
    (hout_lt : ∀ x < M, ∀ z ∈ outL x, z < M)
    (hout_adj : ∀ (x : Fin M) (z : Fin M), z.1 ∈ outL x.1 → D.adj (φ x) (φ z)) :
    ∀ (k : ℕ) (x y : Fin M), reachInList outL k x.1 y.1 = true →
      φ y ∈ outBall D (φ x) k := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [reachInList, beq_iff_eq] at h
    have hxy : x = y := Fin.ext h
    subst hxy
    rw [outBall_zero]; exact Finset.mem_singleton_self _
  | succ k ih =>
    intro x y h
    simp only [reachInList, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with heq | ⟨z, hz_mem, hzk⟩
    · have hxy : x = y := Fin.ext heq; subst hxy
      exact outBall_mono (G := D) (φ x) (Nat.zero_le (k + 1))
        (by rw [outBall_zero]; exact Finset.mem_singleton_self _)
    · have hzM : z < M := hout_lt x.1 x.2 z hz_mem
      have hadj : D.adj (φ x) (φ ⟨z, hzM⟩) := hout_adj x ⟨z, hzM⟩ hz_mem
      have hball := ih ⟨z, hzM⟩ y hzk
      rw [mem_outBall, dirDist_le_coe_iff] at hball ⊢
      obtain ⟨j, hjle, hw⟩ := hball
      exact ⟨j + 1, by omega, (hasDirWalk_succ_iff (G := D) (φ x) (φ y) j).mpr ⟨φ ⟨z, hzM⟩, hadj, hw⟩⟩

/-- Rotate a 6-element list of distinct `Nat`s so its minimum element is at index `0`. -/
private lemma exists_rot_min_six {a0 a1 a2 a3 a4 a5 : ℕ}
    (hnd : ([a0, a1, a2, a3, a4, a5] : List ℕ).Nodup) :
    ∃ r : Fin 6,
      let v : Fin 6 → ℕ := ![a0, a1, a2, a3, a4, a5]
      ∀ i : Fin 6, i ≠ 0 → v r < v (r + i) := by
  let v : Fin 6 → ℕ := ![a0, a1, a2, a3, a4, a5]
  obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6)) v Finset.univ_nonempty
  have hv_inj : Function.Injective v := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
      first | exact (hnd.1.1 hij).elim | exact (hnd.1.2.1 hij).elim | exact (hnd.1.2.2.1 hij).elim |
              exact (hnd.1.2.2.2.1 hij).elim | exact (hnd.1.2.2.2.2 hij).elim |
              exact (hnd.2.1.1 hij).elim | exact (hnd.2.1.2.1 hij).elim |
              exact (hnd.2.1.2.2.1 hij).elim | exact (hnd.2.1.2.2.2 hij).elim |
              exact (hnd.2.2.1.1 hij).elim | exact (hnd.2.2.1.2.1 hij).elim |
              exact (hnd.2.2.1.2.2 hij).elim | exact (hnd.2.2.2.1.1 hij).elim |
              exact (hnd.2.2.2.1.2 hij).elim | exact (hnd.2.2.2.2.1 hij).elim |
              exact (hnd.1.1 hij.symm).elim | exact (hnd.1.2.1 hij.symm).elim |
              exact (hnd.1.2.2.1 hij.symm).elim | exact (hnd.1.2.2.2.1 hij.symm).elim |
              exact (hnd.1.2.2.2.2 hij.symm).elim | exact (hnd.2.1.1 hij.symm).elim |
              exact (hnd.2.1.2.1 hij.symm).elim | exact (hnd.2.1.2.2.1 hij.symm).elim |
              exact (hnd.2.1.2.2.2 hij.symm).elim | exact (hnd.2.2.1.1 hij.symm).elim |
              exact (hnd.2.2.1.2.1 hij.symm).elim | exact (hnd.2.2.1.2.2 hij.symm).elim |
              exact (hnd.2.2.2.1.1 hij.symm).elim | exact (hnd.2.2.2.1.2 hij.symm).elim |
              exact (hnd.2.2.2.2.1 hij.symm).elim
  refine ⟨r, fun i hi => ?_⟩
  have hle := hr_min (r + i) (Finset.mem_univ _)
  have hne : v r ≠ v (r + i) := fun h => hi (by have := hv_inj h; simpa using this.symm)
  dsimp only [v] at hle hne ⊢
  omega

/-- **Universal Source-Test Elimination Lemma:**
Given `sourceCheckGraph M outL fN w₀ = true`, an embedding `φ : Fin M ↪ V` onto `W` whose skeleton
is dominated by `(outL, fN)`, a `2`-cycle packing in `H.induce W`, and a shift automorphism `ψ`
of `(outL, fN)` carrying ANY `w ∈ W` to one of the checked representatives `w₀`, derive `False`! -/
private lemma sourceCheckGraph_elim {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hsc : D.IsStronglyConnected) (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (hnu3 : ¬ HasDisjointDirCycles D 4)
    (f : V → V) (C : V → List V)
    (hC_len : ∀ y : V, (C y).length = 6)
    (hC_ind : ∀ y : V, IsInducedDirCycle D (C y))
    (hC_uniq : ∀ y : V, ∀ c : List V, IsDirCycle D c → (∀ x ∈ c, D.adj x y) →
      c.toFinset = (C y).toFinset)
    (hf_nobypass : ∀ x w : V, D.adj x w → ¬ D.adj w (f x))
    {A : List V} (hA : IsDirCycle D A)
    {W : Finset V} (hW_ne : W.Nonempty) (hW_prop : W ≠ Finset.univ)
    (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    (hW_two : HasDisjointDirCycles (D.induce W) 2)
    {M : ℕ} (φ : Fin M ≃ {v : V // v ∈ W})
    (outL : Nat → List Nat) (fN : Nat → Nat)
    (hout_lt : ∀ x < M, ∀ z ∈ outL x, z < M)
    (hfN_lt : ∀ x < M, fN x < M)
    (hout_adj : ∀ (x z : Fin M), z.1 ∈ outL x.1 → D.adj (φ x).1 (φ z).1)
    (hfN_eq : ∀ x : Fin M, f (φ x).1 = (φ ⟨fN x.1, hfN_lt x.1 x.2⟩).1)
    (hsym : ∀ w : Fin M, ∃ (w₀ : Fin M) (ψ : Equiv.Perm (Fin M)),
      ψ w = w₀ ∧
      (∀ x z : Fin M, z.1 ∈ outL x.1 ↔ (ψ z).1 ∈ outL (ψ x).1) ∧
      (∀ x : Fin M, fN (ψ x).1 = (ψ ⟨fN x.1, hfN_lt x.1 x.2⟩).1) ∧
      sourceCheckGraph M outL fN w₀.1 = true) : False := by
  obtain ⟨u, _, w, hwW, _, hCu_sub⟩ :=
    source_far_inCycle hori hdom hsc hg6 hnu3 C hC_uniq hA hW_ne hW_prop hnoAW hW_two
  let wIdx : Fin M := φ.symm ⟨w, hwW⟩
  obtain ⟨w₀, ψ, hψw, hψ_out, hψ_fN, hchk⟩ := hsym wIdx
  have hCu_len : (C u).length = 6 := hC_len u
  have hCu_cyc : IsDirCycle D (C u) := (hC_ind u).1
  have hCu_W : ∀ v ∈ C u, v ∈ W := fun v hv =>
    (Finset.mem_sdiff.mp (hCu_sub (List.mem_toFinset.mpr hv))).1
  have hCu_far : ∀ v ∈ C u, v ∉ outBall D w 3 := fun v hv =>
    (Finset.mem_sdiff.mp (hCu_sub (List.mem_toFinset.mpr hv))).2
  -- Shifted embedding `φ' y := (φ (ψ.symm y)).1`!
  let φ' : Fin M → V := fun y => (φ (ψ.symm y)).1
  have hφ'_inj : Function.Injective φ' := fun a b hab =>
    ψ.symm.injective (φ.injective (Subtype.ext hab))
  have hφ'_w₀ : φ' w₀ = w := by
    dsimp only [φ', wIdx]; rw [← hψw, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hφ'_out : ∀ (x z : Fin M), z.1 ∈ outL x.1 → D.adj (φ' x) (φ' z) := by
    intro x z hzx
    have h1 : (ψ (ψ.symm z)).1 ∈ outL (ψ (ψ.symm x)).1 := by simpa using hzx
    exact hout_adj (ψ.symm x) (ψ.symm z) ((hψ_out (ψ.symm x) (ψ.symm z)).mpr h1)
  have hφ'_fN : ∀ x : Fin M, f (φ' x) = φ' ⟨fN x.1, hfN_lt x.1 x.2⟩ := by
    intro x
    dsimp only [φ']
    rw [hfN_eq (ψ.symm x)]
    congr 1; apply φ.injective.eq_iff.mpr; apply ψ.injective
    have h1 := hψ_fN (ψ.symm x)
    simp only [Equiv.apply_symm_apply] at h1 ⊢
    exact Fin.ext h1.symm
  -- Every `x, y : Fin M` with `D.adj (φ' x) (φ' y)` satisfies `allowOfOut M outL fN x.1 y.1 = true`!
  have hallow : ∀ (x y : Fin M), D.adj (φ' x) (φ' y) → allowOfOut M outL fN x.1 y.1 = true := by
    intro x y hadj
    simp only [allowOfOut, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    refine ⟨⟨⟨fun hxy => D.loopless (φ' y) (by rw [Fin.ext hxy] at hadj; exact hadj), ?_⟩, ?_⟩, ?_⟩
    · -- `reachInList outL 4 y.1 x.1 = false` (else `y →≤4 x → y` closes a walk of length `≤ 5`!)
      cases hr : reachInList outL 4 y.1 x.1
      · rfl
      · exfalso
        have hball := reachInList_mem_outBall φ' outL hout_lt hφ'_out 4 y x hr
        rw [mem_outBall, dirDist_le_coe_iff] at hball
        obtain ⟨k, hk4, hwalk⟩ := hball
        obtain ⟨p, hne, hplen, hpw, hphd, hplast⟩ := exists_dirWalk_of_hasDirWalk hwalk
        have hcl : D.adj (p.getLast hne) (p.head hne) := by rw [hplast, hphd]; exact hadj
        exact no_closed_walk_le_five hg6 hne (by omega) hpw hcl
    · -- `(outL y.1).contains (fN x.1) = false` (else `φ' x → φ' y → f (φ' x)` bypasses `f`!)
      cases hc : (outL y.1).contains (fN x.1)
      · rfl
      · exfalso
        have hmem : fN x.1 ∈ outL y.1 := List.contains_iff_mem.mp hc
        have hyf : D.adj (φ' y) (f (φ' x)) := by
          rw [hφ'_fN x]; exact hφ'_out y ⟨fN x.1, hfN_lt x.1 x.2⟩ hmem
        exact hf_nobypass (φ' x) (φ' y) hadj hyf
    · -- `forallNat (fun z => !((outL z).contains x.1 && y.1 == fN z)) M = true`
      rw [forallNat_eq_true]
      intro z hz
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hzx : (outL z).contains x.1 = false
      · exact Or.inl hzx
      · right
        intro hyf
        have hmem : x.1 ∈ outL z := List.contains_iff_mem.mp (by
          cases hc : (outL z).contains x.1
          · exact (hzx hc).elim
          · rfl)
        have hdzx : D.adj (φ' ⟨z, hz⟩) (φ' x) := hφ'_out ⟨z, hz⟩ x hmem
        have hxyf : D.adj (φ' x) (f (φ' ⟨z, hz⟩)) := by
          rw [hφ'_fN ⟨z, hz⟩]
          have hy_eq : y = ⟨fN z, hfN_lt z hz⟩ := Fin.ext hyf
          rwa [← hy_eq]
        exact hf_nobypass (φ' ⟨z, hz⟩) (φ' x) hdzx hxyf
  -- Extract the 6 vertices of `C u` and map them to `Fin M` via `idx v := ψ (φ.symm ⟨v, _⟩)`.
  rcases hCu_eq : C u with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (rw [hCu_eq] at hCu_len; simp at hCu_len)
  have hx_mem : ∀ x ∈ [x0, x1, x2, x3, x4, x5], x ∈ C u := fun x hx => hCu_eq.symm ▸ hx
  let i0 : Fin M := ψ (φ.symm ⟨x0, hCu_W x0 (hx_mem x0 (by simp))⟩)
  let i1 : Fin M := ψ (φ.symm ⟨x1, hCu_W x1 (hx_mem x1 (by simp))⟩)
  let i2 : Fin M := ψ (φ.symm ⟨x2, hCu_W x2 (hx_mem x2 (by simp))⟩)
  let i3 : Fin M := ψ (φ.symm ⟨x3, hCu_W x3 (hx_mem x3 (by simp))⟩)
  let i4 : Fin M := ψ (φ.symm ⟨x4, hCu_W x4 (hx_mem x4 (by simp))⟩)
  let i5 : Fin M := ψ (φ.symm ⟨x5, hCu_W x5 (hx_mem x5 (by simp))⟩)
  have hφ'_i : φ' i0 = x0 ∧ φ' i1 = x1 ∧ φ' i2 = x2 ∧ φ' i3 = x3 ∧ φ' i4 = x4 ∧ φ' i5 = x5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [φ', i0, i1, i2, i3, i4, i5]
  -- Each `i_k.1` lies in `far`!
  let far := (List.range M).filter fun v => !(reachInList outL 3 w₀.1 v)
  let tbl := far.map fun x => (x, far.filter fun y => allowOfOut M outL fN x y)
  have hfar_nd : far.Nodup := List.nodup_range.filter _
  have hmem_far : ∀ idx : Fin M, φ' idx ∈ C u → idx.1 ∈ far := by
    intro idx hmem
    refine List.mem_filter.mpr ⟨List.mem_range.mpr idx.2, ?_⟩
    simp only [Bool.not_eq_true']
    cases hr : reachInList outL 3 w₀.1 idx.1
    · rfl
    · exfalso
      have hball := reachInList_mem_outBall φ' outL hout_lt hφ'_out 3 w₀ idx hr
      rw [hφ'_w₀] at hball
      exact hCu_far (φ' idx) hmem hball
  -- `Nodup` of `[i0.1, i1.1, i2.1, i3.1, i4.1, i5.1]`
  have hi_nd : ([i0.1, i1.1, i2.1, i3.1, i4.1, i5.1] : List ℕ).Nodup := by
    have hnd_x : ([x0, x1, x2, x3, x4, x5] : List V).Nodup := hCu_eq ▸ hCu_cyc.choose_spec.1
    have hmap : [x0, x1, x2, x3, x4, x5] = [i0, i1, i2, i3, i4, i5].map φ' := by
      simp [hφ'_i.1, hφ'_i.2.1, hφ'_i.2.2.1, hφ'_i.2.2.2.1, hφ'_i.2.2.2.2.1, hφ'_i.2.2.2.2.2]
    have hnd_fin : ([i0, i1, i2, i3, i4, i5] : List (Fin M)).Nodup := by
      rw [hmap] at hnd_x; exact List.Nodup.of_map φ' hnd_x
    exact hnd_fin.map Fin.val_injective
  -- Rotate `[i0..i5]` by `r : Fin 6` so `v r` is strictly minimal!
  obtain ⟨r, hr_min⟩ := exists_rot_min_six hi_nd
  let iv : Fin 6 → Fin M := ![i0, i1, i2, i3, i4, i5]
  have hiv_val : ∀ k : Fin 6, (iv k).1 = (![i0.1, i1.1, i2.1, i3.1, i4.1, i5.1] : Fin 6 → ℕ) k := by
    intro k; fin_cases k <;> rfl
  have hiv_far : ∀ k : Fin 6, (iv k).1 ∈ far := by
    intro k; apply hmem_far
    fin_cases k <;>
      first | exact hφ'_i.1.symm ▸ hx_mem x0 (by simp) | exact hφ'_i.2.1.symm ▸ hx_mem x1 (by simp) |
              exact hφ'_i.2.2.1.symm ▸ hx_mem x2 (by simp) | exact hφ'_i.2.2.2.1.symm ▸ hx_mem x3 (by simp) |
              exact hφ'_i.2.2.2.2.1.symm ▸ hx_mem x4 (by simp) | exact hφ'_i.2.2.2.2.2.symm ▸ hx_mem x5 (by simp)
  have hiv_adj : ∀ k : Fin 6, D.adj (φ' (iv k)) (φ' (iv (k + 1))) := by
    have hcyc6 : IsDirCycle D [x0, x1, x2, x3, x4, x5] := hCu_eq ▸ hCu_cyc
    obtain ⟨_, _, hw, hcl⟩ := hcyc6
    simp only [IsDirWalk, List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at hw hcl
    intro k; fin_cases k <;>
      simp [iv, hφ'_i.1, hφ'_i.2.1, hφ'_i.2.2.1, hφ'_i.2.2.2.1, hφ'_i.2.2.2.2.1, hφ'_i.2.2.2.2.2]
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2.1
    · exact hw.2.2.2.2.1
    · exact hcl
  have hiv_tbl : ∀ k : Fin 6, (iv (k + 1)).1 ∈ lookupAdj tbl (iv k).1 := by
    intro k
    rw [lookupAdj_of_map hfar_nd (hiv_far k)]
    exact List.mem_filter.mpr ⟨hiv_far (k + 1), hallow (iv k) (iv (k + 1)) (hiv_adj k)⟩
  have hiv_ne : ∀ a b : Fin 6, a ≠ b → (iv a).1 ≠ (iv b).1 := by
    intro a b hab heq
    have hnd_f : Function.Injective (fun k : Fin 6 => (iv k).1) := by
      have : ∀ k, (iv k).1 = [i0.1, i1.1, i2.1, i3.1, i4.1, i5.1][k.1]'(by simp) := by
        intro k; fin_cases k <;> rfl
      intro x y hxy
      dsimp only at hxy
      rw [this x, this y] at hxy
      exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hi_nd (a₁ := ⟨x.1, by simp⟩) (a₂ := ⟨y.1, by simp⟩) hxy))
    exact hab (hnd_f heq)
  -- Plug `v0 = iv r, v1 = iv (r+1), ..., v5 = iv (r+5)` directly into `noSixCycleTbl far tbl = true`!
  have hno6 : noSixCycleTbl far tbl = true := hchk
  have hlt : ∀ k : Fin 6, k ≠ 0 → (iv r).1 < (iv (r + k)).1 := fun k hk => by
    rw [hiv_val r, hiv_val (r + k)]; exact hr_min k hk
  have h0 := List.all_eq_true.mp hno6 (iv r).1 (hiv_far r)
  have h1 := List.all_eq_true.mp h0 (iv (r + 1)).1 (hiv_tbl r)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h1
  have hlt1 : (iv r).1 < (iv (r + 1)).1 := hlt 1 (by decide)
  have h1' := h1.resolve_left (by omega)
  have h2 := List.all_eq_true.mp h1' (iv (r + 2)).1 (by simpa [add_assoc] using hiv_tbl (r + 1))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_eq_false_iff_eq, not_lt] at h2
  have hadd_ne : ∀ a b : Fin 6, a ≠ b → r + a ≠ r + b := fun _ _ hab h => hab (add_left_cancel h)
  have hlt2 : (iv r).1 < (iv (r + 2)).1 := hlt 2 (by decide)
  have hne21 : (iv (r + 2)).1 ≠ (iv (r + 1)).1 := hiv_ne (r + 2) (r + 1) (hadd_ne 2 1 (by decide))
  have h2' := h2.resolve_left (by rintro (h | h); omega; exact hne21 h)
  have h3 := List.all_eq_true.mp h2' (iv (r + 3)).1 (by simpa [add_assoc] using hiv_tbl (r + 2))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_eq_false_iff_eq, not_lt] at h3
  have hlt3 : (iv r).1 < (iv (r + 3)).1 := hlt 3 (by decide)
  have hne31 : (iv (r + 3)).1 ≠ (iv (r + 1)).1 := hiv_ne (r + 3) (r + 1) (hadd_ne 3 1 (by decide))
  have hne32 : (iv (r + 3)).1 ≠ (iv (r + 2)).1 := hiv_ne (r + 3) (r + 2) (hadd_ne 3 2 (by decide))
  have h3' := h3.resolve_left (by rintro ((h | h) | h); omega; exact hne31 h; exact hne32 h)
  have h4 := List.all_eq_true.mp h3' (iv (r + 4)).1 (by simpa [add_assoc] using hiv_tbl (r + 3))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_eq_false_iff_eq, not_lt] at h4
  have hlt4 : (iv r).1 < (iv (r + 4)).1 := hlt 4 (by decide)
  have hne41 : (iv (r + 4)).1 ≠ (iv (r + 1)).1 := hiv_ne (r + 4) (r + 1) (hadd_ne 4 1 (by decide))
  have hne42 : (iv (r + 4)).1 ≠ (iv (r + 2)).1 := hiv_ne (r + 4) (r + 2) (hadd_ne 4 2 (by decide))
  have hne43 : (iv (r + 4)).1 ≠ (iv (r + 3)).1 := hiv_ne (r + 4) (r + 3) (hadd_ne 4 3 (by decide))
  have h4' := h4.resolve_left (by rintro (((h | h) | h) | h); omega; exact hne41 h; exact hne42 h; exact hne43 h)
  have h5 := List.all_eq_true.mp h4' (iv (r + 5)).1 (by simpa [add_assoc] using hiv_tbl (r + 4))
  have hlt5 : (iv r).1 < (iv (r + 5)).1 := hlt 5 (by decide)
  have hne51 : (iv (r + 5)).1 ≠ (iv (r + 1)).1 := hiv_ne (r + 5) (r + 1) (hadd_ne 5 1 (by decide))
  have hne52 : (iv (r + 5)).1 ≠ (iv (r + 2)).1 := hiv_ne (r + 5) (r + 2) (hadd_ne 5 2 (by decide))
  have hne53 : (iv (r + 5)).1 ≠ (iv (r + 3)).1 := hiv_ne (r + 5) (r + 3) (hadd_ne 5 3 (by decide))
  have hne54 : (iv (r + 5)).1 ≠ (iv (r + 4)).1 := hiv_ne (r + 5) (r + 4) (hadd_ne 5 4 (by decide))
  have hclose : (lookupAdj tbl (iv (r + 5)).1).contains (iv r).1 = true := by
    rw [List.contains_iff_mem]
    have h51 : r + 5 + 1 = r := by fin_cases r <;> decide
    simpa [h51] using hiv_tbl (r + 5)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    bne_eq_false_iff_eq, not_lt, hclose, Bool.and_true] at h5
  rcases h5 with ((((h | h) | h) | h) | h)
  · omega
  · exact hne51 h
  · exact hne52 h
  · exact hne53 h
  · exact hne54 h

end KernelSoundnessAndOrbitReductions

/-! ## Section 4: Orbit Decomposition & Main Girth-6 Rotation Classification (`C₁₁(1, 2)`) -/

section PreClassicalCombinatorics

/-- Every 5-element boolean word taking both `true` and `false` values can be rotated (possibly
after swapping `true` and `false`) so that `(w(k₀+4), w(k₀+3), w(k₀+2), w(k₀+1), w(k₀))` is one
of `(T, T, T, T, F)` (`XXXXY`), `(T, T, T, F, F)` (`XXXYY`), or `(T, T, F, T, F)` (`XXYXY`). -/
private lemma five_bool_word_norm (w : Fin 5 → Bool)
    (ht : ∃ k : Fin 5, w k = true) (hf : ∃ k : Fin 5, w k = false) :
    ∃ (flip : Bool) (k₀ : Fin 5),
      let w' : Fin 5 → Bool := fun k => xor (w k) flip
      (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = true ∧ w' (k₀ + 1) = true ∧ w' k₀ = false) ∨
      (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = true ∧ w' (k₀ + 1) = false ∧ w' k₀ = false) ∨
      (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = false ∧ w' (k₀ + 1) = true ∧ w' k₀ = false) := by
  have hdec : ∀ (b0 b1 b2 b3 b4 : Bool),
      (b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) →
      (b0 = false ∨ b1 = false ∨ b2 = false ∨ b3 = false ∨ b4 = false) →
      ∃ (flip : Bool) (k₀ : Fin 5),
        let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
        let w' : Fin 5 → Bool := fun k => xor (f k) flip
        (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = true ∧ w' (k₀ + 1) = true ∧ w' k₀ = false) ∨
        (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = true ∧ w' (k₀ + 1) = false ∧ w' k₀ = false) ∨
        (w' (k₀ + 4) = true ∧ w' (k₀ + 3) = true ∧ w' (k₀ + 2) = false ∧ w' (k₀ + 1) = true ∧ w' k₀ = false) := by
    intro b0 b1 b2 b3 b4 h1 h2
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      first
      | (simp at h1; done) | (simp at h2; done)
      | exact ⟨false, 0, by decide⟩ | exact ⟨false, 1, by decide⟩ | exact ⟨false, 2, by decide⟩
      | exact ⟨false, 3, by decide⟩ | exact ⟨false, 4, by decide⟩
      | exact ⟨true, 0, by decide⟩ | exact ⟨true, 1, by decide⟩ | exact ⟨true, 2, by decide⟩
      | exact ⟨true, 3, by decide⟩ | exact ⟨true, 4, by decide⟩
  have h1 : w 0 = true ∨ w 1 = true ∨ w 2 = true ∨ w 3 = true ∨ w 4 = true := by
    obtain ⟨k, hk⟩ := ht
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))
  have h2 : w 0 = false ∨ w 1 = false ∨ w 2 = false ∨ w 3 = false ∨ w 4 = false := by
    obtain ⟨k, hk⟩ := hf
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))
  obtain ⟨flip, k₀, hres⟩ := hdec (w 0) (w 1) (w 2) (w 3) (w 4) h1 h2
  have hweq : (![w 0, w 1, w 2, w 3, w 4] : Fin 5 → Bool) = w := by
    funext k; fin_cases k <;> rfl
  refine ⟨flip, k₀, ?_⟩
  simpa [hweq] using hres

/-- Fast computable difference-set cardinality bound via integer linear-combination coordinates. -/
private lemma diff_card_le_of_int3 {n : ℕ} [NeZero n] (a b c : ZMod n)
    (T L : List (ℤ × ℤ × ℤ)) (k : ℕ) (hlen : L.length = k)
    (hall : (T.all fun x => T.all fun y => L.contains (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)) = true) :
    let φ : ℤ × ℤ × ℤ → ZMod n := fun t => (t.1 : ZMod n) * a + (t.2.1 : ZMod n) * b + (t.2.2 : ZMod n) * c
    (((T.map φ).toFinset ×ˢ (T.map φ).toFinset).image (fun p => p.1 - p.2)).card ≤ k := by
  intro φ
  have hsub : (((T.map φ).toFinset ×ˢ (T.map φ).toFinset).image (fun p => p.1 - p.2)) ⊆ (L.map φ).toFinset := by
    intro z hz
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hmem : (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2) ∈ L :=
      List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hall x hx) y hy)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, ?_⟩)
    dsimp only [φ]; push_cast; ring
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact hlen.le))

/-- Cardinality upper bound on `S - S` for a 6-point prefix-sum set of each of the 5 shapes! -/
private lemma diff_card_le_shape {n : ℕ} [NeZero n] (a b c : ZMod n) :
    let diff := fun (S : Finset (ZMod n)) => (S ×ˢ S).image (fun p => p.1 - p.2)
    (diff {0, a, 2 * a, 3 * a, 4 * a, 5 * a}).card ≤ 11 ∧
    (diff {0, a, 2 * a, 3 * a, 4 * a, 4 * a + b}).card ≤ 19 ∧
    (diff {0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + 2 * b}).card ≤ 23 ∧
    (diff {0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + b + c}).card ≤ 25 ∧
    (diff {0, a, 2 * a, 2 * a + b, 2 * a + 2 * b, 2 * a + 2 * b + c}).card ≤ 27 := by
  intro diff
  let φ : ℤ × ℤ × ℤ → ZMod n := fun t => (t.1 : ZMod n) * a + (t.2.1 : ZMod n) * b + (t.2.2 : ZMod n) * c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hS : ({0, a, 2 * a, 3 * a, 4 * a, 5 * a} : Finset (ZMod n)) =
        ([(0,0,0), (1,0,0), (2,0,0), (3,0,0), (4,0,0), (5,0,0)].map φ).toFinset := by
      simp only [List.map, φ, List.toFinset_cons, List.toFinset_nil]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    rw [hS]
    exact diff_card_le_of_int3 a b c
      [(0,0,0), (1,0,0), (2,0,0), (3,0,0), (4,0,0), (5,0,0)]
      [(0,0,0), (1,0,0), (-1,0,0), (2,0,0), (-2,0,0), (3,0,0), (-3,0,0), (4,0,0), (-4,0,0), (5,0,0), (-5,0,0)]
      11 rfl (by decide)
  · have hS : ({0, a, 2 * a, 3 * a, 4 * a, 4 * a + b} : Finset (ZMod n)) =
        ([(0,0,0), (1,0,0), (2,0,0), (3,0,0), (4,0,0), (4,1,0)].map φ).toFinset := by
      simp only [List.map, φ, List.toFinset_cons, List.toFinset_nil]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    rw [hS]
    exact diff_card_le_of_int3 a b c
      [(0,0,0), (1,0,0), (2,0,0), (3,0,0), (4,0,0), (4,1,0)]
      [(0,0,0), (1,0,0), (-1,0,0), (2,0,0), (-2,0,0), (3,0,0), (-3,0,0), (4,0,0), (-4,0,0),
       (0,1,0), (0,-1,0), (1,1,0), (-1,-1,0), (2,1,0), (-2,-1,0), (3,1,0), (-3,-1,0), (4,1,0), (-4,-1,0)]
      19 rfl (by decide)
  · have hS : ({0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + 2 * b} : Finset (ZMod n)) =
        ([(0,0,0), (1,0,0), (2,0,0), (3,0,0), (3,1,0), (3,2,0)].map φ).toFinset := by
      simp only [List.map, φ, List.toFinset_cons, List.toFinset_nil]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    rw [hS]
    exact diff_card_le_of_int3 a b c
      [(0,0,0), (1,0,0), (2,0,0), (3,0,0), (3,1,0), (3,2,0)]
      [(0,0,0), (1,0,0), (-1,0,0), (2,0,0), (-2,0,0), (3,0,0), (-3,0,0),
       (0,1,0), (0,-1,0), (1,1,0), (-1,-1,0), (2,1,0), (-2,-1,0), (3,1,0), (-3,-1,0),
       (0,2,0), (0,-2,0), (1,2,0), (-1,-2,0), (2,2,0), (-2,-2,0), (3,2,0), (-3,-2,0)]
      23 rfl (by decide)
  · have hS : ({0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + b + c} : Finset (ZMod n)) =
        ([(0,0,0), (1,0,0), (2,0,0), (3,0,0), (3,1,0), (3,1,1)].map φ).toFinset := by
      simp only [List.map, φ, List.toFinset_cons, List.toFinset_nil]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    rw [hS]
    exact diff_card_le_of_int3 a b c
      [(0,0,0), (1,0,0), (2,0,0), (3,0,0), (3,1,0), (3,1,1)]
      [(0,0,0), (1,0,0), (-1,0,0), (2,0,0), (-2,0,0), (3,0,0), (-3,0,0),
       (0,1,0), (0,-1,0), (1,1,0), (-1,-1,0), (2,1,0), (-2,-1,0), (3,1,0), (-3,-1,0),
       (0,0,1), (0,0,-1), (0,1,1), (0,-1,-1), (1,1,1), (-1,-1,-1), (2,1,1), (-2,-1,-1), (3,1,1), (-3,-1,-1)]
      25 rfl (by decide)
  · have hS : ({0, a, 2 * a, 2 * a + b, 2 * a + 2 * b, 2 * a + 2 * b + c} : Finset (ZMod n)) =
        ([(0,0,0), (1,0,0), (2,0,0), (2,1,0), (2,2,0), (2,2,1)].map φ).toFinset := by
      simp only [List.map, φ, List.toFinset_cons, List.toFinset_nil]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    rw [hS]
    exact diff_card_le_of_int3 a b c
      [(0,0,0), (1,0,0), (2,0,0), (2,1,0), (2,2,0), (2,2,1)]
      [(0,0,0), (1,0,0), (-1,0,0), (2,0,0), (-2,0,0),
       (0,1,0), (0,-1,0), (1,1,0), (-1,-1,0), (2,1,0), (-2,-1,0),
       (0,2,0), (0,-2,0), (1,2,0), (-1,-2,0), (2,2,0), (-2,-2,0),
       (0,0,1), (0,0,-1), (0,1,1), (0,-1,-1), (0,2,1), (0,-2,-1), (1,2,1), (-1,-2,-1), (2,2,1), (-2,-2,-1)]
      27 rfl (by decide)

/-- Cardinality upper bounds on `(P_X - P_X) ∪ (P_Y - P_Y)` in `ZMod h` for the 3 orbit words! -/
private lemma diff_card_le_two_orbit {h : ℕ} [NeZero h] (c d b e : ZMod h) :
    let diff := fun (S : Finset (ZMod h)) => (S ×ˢ S).image (fun p => p.1 - p.2)
    (diff {0, c, 2 * c, 3 * c} ∪ diff {0, 1}).card ≤ 9 ∧
    (diff {0, c, 2 * c} ∪ diff {0, d, d + 1}).card ≤ 11 ∧
    (diff {0, c, c + b} ∪ diff {0, b + e, b + e + 1}).card ≤ 13 := by
  intro diff
  have hcover : ∀ (S₁ S₂ : Finset (ZMod h)) (L : List (ZMod h)) (k : ℕ),
      L.length = k → (∀ x ∈ S₁, ∀ y ∈ S₁, x - y ∈ L) → (∀ x ∈ S₂, ∀ y ∈ S₂, x - y ∈ L) →
      (diff S₁ ∪ diff S₂).card ≤ k := by
    intro S₁ S₂ L k hlen h1 h2
    have hsub : diff S₁ ∪ diff S₂ ⊆ L.toFinset := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact List.mem_toFinset.mpr (h1 x hx y hy)
      · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact List.mem_toFinset.mpr (h2 x hx y hy)
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le L).trans hlen.le)
  refine ⟨?_, ?_, ?_⟩
  · refine hcover _ _ [0, c, -c, 2*c, -2*c, 3*c, -3*c, 1, -1] 9 rfl ?_ ?_
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right))
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right); try ring1)
  · refine hcover _ _ [0, c, -c, 2*c, -2*c, 1, -1, d, -d, d+1, -(d+1)] 11 rfl ?_ ?_
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right))
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right); try ring1)
  · refine hcover _ _ [0, c, -c, b, -b, c+b, -(c+b), 1, -1, b+e, -(b+e), b+e+1, -(b+e+1)] 13 rfl ?_ ?_
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right))
    · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | (left; ring1) | right); try ring1)

end PreClassicalCombinatorics

section MainRotationClassification

open scoped Classical

/-! ### 4.1: Permutation Orbit Decomposition of `W = image b` (`1` or `2` Orbits) -/

/-- Extract a single periodic `f`-orbit cycle starting at `x₀ ∈ W` of length `m ≥ 6` inside `W`. -/
private lemma extract_f_orbit {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    {W : Finset V} {f : V → V} (hfW : ∀ w ∈ W, f w ∈ W)
    (hf_adj : ∀ x : V, D.adj x (f x)) (hf_inj : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y)
    {x₀ : V} (hx₀ : x₀ ∈ W) :
    ∃ (m : ℕ) (_ : 6 ≤ m) (e : ZMod m ↪ V) (O : Finset V) (C : List V),
      O ⊆ W ∧ x₀ ∈ O ∧
      (∀ i : ZMod m, e i ∈ O) ∧
      (∀ w ∈ O, ∃ i : ZMod m, e i = w) ∧
      (∀ i : ZMod m, f (e i) = e (i + 1)) ∧
      (∀ w ∈ O, f w ∈ O) ∧
      IsDirCycle D C ∧ (∀ v ∈ C, v ∈ O) ∧ C.toFinset = O := by
  -- Show `f^[k] x₀ ∈ W` for all `k : ℕ`.
  have hiterW : ∀ k : ℕ, f^[k] x₀ ∈ W := fun k => by
    induction k with
    | zero => exact hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hfW _ ih
  -- By pigeonhole on `Fin (W.card + 1)`, `∃ k > 0, f^[k] x₀ = x₀`.
  have hex_ret : ∃ k : ℕ, 0 < k ∧ f^[k] x₀ = x₀ := by
    let g : Fin (W.card + 1) → {v : V // v ∈ W} := fun k => ⟨f^[k.1] x₀, hiterW k.1⟩
    have hnot : ¬ Function.Injective g := fun hinj => by
      have hc := Fintype.card_le_of_injective g hinj
      rw [Fintype.card_fin, Fintype.card_coe] at hc; omega
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    have hval : f^[i.1] x₀ = f^[j.1] x₀ := congrArg Subtype.val hij
    have hcancel : ∀ a b : ℕ, a < b → f^[a] x₀ = f^[b] x₀ → f^[b - a] x₀ = x₀ := by
      intro a
      induction a with
      | zero => intro b _ h; simpa using h.symm
      | succ a ih =>
        intro b hab h
        have h1 : f (f^[a] x₀) = f (f^[b - 1] x₀) := by
          rw [← Function.iterate_succ_apply' f a, ← Function.iterate_succ_apply' f (b - 1)]
          simp only [Nat.succ_eq_add_one, show b - 1 + 1 = b by omega]
          exact h
        have h2 := hf_inj _ (hiterW a) _ (hiterW (b - 1)) h1
        have h3 := ih (b - 1) (by omega) h2
        rwa [show b - 1 - a = b - (a + 1) by omega] at h3
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, hcancel i.1 j.1 hlt hval⟩
    · exact ⟨i.1 - j.1, by omega, hcancel j.1 i.1 hgt hval.symm⟩
  let m : ℕ := Nat.find hex_ret
  obtain ⟨hm_pos, hm_ret⟩ := Nat.find_spec hex_ret
  have hm_min : ∀ k : ℕ, 0 < k → k < m → f^[k] x₀ ≠ x₀ := fun k hpos hlt hret =>
    Nat.find_min hex_ret hlt ⟨hpos, hret⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hiter_inj : ∀ a b : ℕ, a < m → b < m → f^[a] x₀ = f^[b] x₀ → a = b := by
    intro a b ha hb heq
    by_contra hne
    have hcancel : ∀ u v : ℕ, u < v → f^[u] x₀ = f^[v] x₀ → f^[v - u] x₀ = x₀ := by
      intro u
      induction u with
      | zero => intro v _ h; simpa using h.symm
      | succ u ih =>
        intro v huv h
        have h1 : f (f^[u] x₀) = f (f^[v - 1] x₀) := by
          rw [← Function.iterate_succ_apply' f u, ← Function.iterate_succ_apply' f (v - 1)]
          simp only [Nat.succ_eq_add_one, show v - 1 + 1 = v by omega]
          exact h
        have h2 := hf_inj _ (hiterW u) _ (hiterW (v - 1)) h1
        have h3 := ih (v - 1) (by omega) h2
        rwa [show v - 1 - u = v - (u + 1) by omega] at h3
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min (b - a) (by omega) (by omega) (hcancel a b hlt heq)
    · exact hm_min (a - b) (by omega) (by omega) (hcancel b a hgt heq.symm)
  let e : ZMod m ↪ V :=
    ⟨fun i => f^[i.val] x₀, fun i j hij => by
      have hv := hiter_inj i.val j.val (ZMod.val_lt i) (ZMod.val_lt j) hij
      exact ZMod.val_injective m hv⟩
  have hf_e : ∀ i : ZMod m, f (e i) = e (i + 1) := by
    intro i
    change f (f^[i.val] x₀) = f^[(i + 1).val] x₀
    rw [← Function.iterate_succ_apply' f i.val]
    by_cases hlt : i.val + 1 < m
    · have hv : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add]
        have h1 : (1 : ZMod m).val = 1 := by
          by_cases hm1 : m = 1
          · omega
          · exact ZMod.val_one_eq_one_mod m ▸ Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt hlt]
      rw [hv]
    · have heqm : i.val + 1 = m := by have := ZMod.val_lt i; omega
      have hv : (i + 1).val = 0 := by
        have hz : i + 1 = 0 := by
          have : i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by simp
          rw [this, heqm, ZMod.natCast_self]
        rw [hz, ZMod.val_zero]
      rw [Nat.succ_eq_add_one, heqm, hm_ret, hv, Function.iterate_zero_apply]
  let C : List V := (List.range m).map fun k => f^[k] x₀
  have hC_len : C.length = m := by simp [C]
  have hC_ne : C ≠ [] := by intro h; rw [h] at hC_len; simp at hC_len; omega
  have hC_nd : C.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    exact hiter_inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) heq
  have hC_w : IsDirWalk D C := isDirWalk_of_getElem_kr fun i hi => by
    have hi' : i + 1 < m := by simpa [C] using hi
    simp only [C, List.getElem_map, List.getElem_range]
    rw [Function.iterate_succ_apply']
    exact hf_adj _
  have hC_cl : D.adj (C.getLast hC_ne) (C.head hC_ne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [C, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      Function.iterate_zero_apply]
    have hlast : f (f^[m - 1] x₀) = x₀ := by
      rw [← Function.iterate_succ_apply' f (m - 1) x₀, Nat.succ_eq_add_one,
        show m - 1 + 1 = m by omega, hm_ret]
    conv_rhs => rw [← hlast]
    exact hf_adj _
  have hC_cyc : IsDirCycle D C := ⟨hC_ne, hC_nd, hC_w, hC_cl⟩
  have hm6 : 6 ≤ m := by rw [← hC_len]; exact hg6 C hC_cyc
  let O : Finset V := C.toFinset
  have hO_mem : ∀ w : V, w ∈ O ↔ ∃ i : ZMod m, e i = w := by
    intro w
    simp only [O, C, List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(k : ZMod m), by change f^[((k : ZMod m).val)] x₀ = f^[k] x₀; rw [ZMod.val_natCast_of_lt hk]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, ZMod.val_lt i, rfl⟩
  refine ⟨m, hm6, e, O, C, fun w hw => ?_, (hO_mem x₀).mpr ⟨0, by change f^[(0 : ZMod m).val] x₀ = x₀; simp⟩,
    fun i => (hO_mem _).mpr ⟨i, rfl⟩, fun w hw => (hO_mem w).mp hw, hf_e,
    fun w hw => by obtain ⟨i, rfl⟩ := (hO_mem w).mp hw; rw [hf_e i]; exact (hO_mem _).mpr ⟨i + 1, rfl⟩,
    hC_cyc, fun v hv => List.mem_toFinset.mpr hv, rfl⟩
  obtain ⟨i, rfl⟩ := (hO_mem w).mp hw
  exact hiterW i.val

/-- Any two `f`-orbits generated by `x₀` and `x₁ ∉ O₀` are disjoint. -/
private lemma f_orbits_disjoint_of_notMem {V : Type*} [DecidableEq V]
    {W O₁ O₂ : Finset V} {f : V → V} (hO₁W : O₁ ⊆ W) (hO₂W : O₂ ⊆ W)
    (hf_inj : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (e₁ : ZMod m₁ ↪ V) (e₂ : ZMod m₂ ↪ V)
    (he₁ : ∀ i, e₁ i ∈ O₁) (he₂ : ∀ j, e₂ j ∈ O₂)
    (hsurj₁ : ∀ w ∈ O₁, ∃ i, e₁ i = w) (hsurj₂ : ∀ w ∈ O₂, ∃ j, e₂ j = w)
    (hf₁ : ∀ i, f (e₁ i) = e₁ (i + 1)) (hf₂ : ∀ j, f (e₂ j) = e₂ (j + 1))
    (hx₂_not : e₂ 0 ∉ O₁) : Disjoint O₁ O₂ := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨i, rfl⟩ := hsurj₁ w hw₁
  obtain ⟨j, hj⟩ := hsurj₂ (e₁ i) hw₂
  -- Step backwards `j.val` times from `e₂ j = e₁ i` using injectivity of `f` on `W`!
  have hback : ∀ t : ℕ, ∀ (a : ZMod m₁) (b : ZMod m₂),
      e₁ a = e₂ b → e₁ (a - (t : ZMod m₁)) = e₂ (b - (t : ZMod m₂)) := by
    intro t
    induction t with
    | zero => intro a b h; simpa using h
    | succ t ih =>
      intro a b h
      have hprev := ih a b h
      have hfeq : f (e₁ (a - ((t + 1 : ℕ) : ZMod m₁))) = f (e₂ (b - ((t + 1 : ℕ) : ZMod m₂))) := by
        rw [hf₁, hf₂]
        have h1 : a - ((t + 1 : ℕ) : ZMod m₁) + 1 = a - (t : ZMod m₁) := by push_cast; ring
        have h2 : b - ((t + 1 : ℕ) : ZMod m₂) + 1 = b - (t : ZMod m₂) := by push_cast; ring
        rw [h1, h2]; exact hprev
      exact hf_inj _ (hO₁W (he₁ _)) _ (hO₂W (he₂ _)) hfeq
  have h0 := hback j.val i j hj.symm
  have hj0 : j - (j.val : ZMod m₂) = 0 := by simp
  rw [hj0] at h0
  exact hx₂_not (h0 ▸ he₁ _)

/-- **Orbit Decomposition Theorem:** `W` decomposes into either `1` or `2` `f`-orbits! -/
private lemma f_orbit_one_or_two {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    {A : List V} (hA : IsDirCycle D A)
    {W : Finset V} (hW_ne : W.Nonempty) (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    (hno4 : ¬ HasKDisjointDirCycles D 4)
    {f : V → V} (hfW : ∀ w ∈ W, f w ∈ W) (hf_adj : ∀ x : V, D.adj x (f x))
    (hf_inj : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y) :
    (∃ (n : ℕ) (_ : 6 ≤ n) (e : ZMod n ≃ {v : V // v ∈ W}),
      ∀ i : ZMod n, f (e i).1 = (e (i + 1)).1) ∨
    (∃ (m n : ℕ) (_ : 6 ≤ m) (_ : 6 ≤ n) (eX : ZMod m ↪ V) (eY : ZMod n ↪ V),
      (∀ x, eX x ∈ W) ∧ (∀ y, eY y ∈ W) ∧ (∀ x y, eX x ≠ eY y) ∧
      (∀ w ∈ W, (∃ x, eX x = w) ∨ (∃ y, eY y = w)) ∧
      (∀ x, f (eX x) = eX (x + 1)) ∧ (∀ y, f (eY y) = eY (y + 1))) := by
  obtain ⟨x₀, hx₀⟩ := hW_ne
  obtain ⟨m₁, hm₁, e₁, O₁, C₁, hO₁W, _, he₁O, hsurj₁, hf₁, _, hC₁, hC₁O, _⟩ :=
    extract_f_orbit hg6 hfW hf_adj hf_inj hx₀
  have : NeZero m₁ := ⟨by omega⟩
  by_cases h1 : O₁ = W
  · left
    let e' : ZMod m₁ ≃ {v : V // v ∈ W} :=
      Equiv.ofBijective (fun i : ZMod m₁ => ⟨e₁ i, hO₁W (he₁O i)⟩)
        ⟨fun a b hab => e₁.injective (congrArg Subtype.val hab), fun ⟨w, hwW⟩ => by
          obtain ⟨i, hi⟩ := hsurj₁ w (h1.symm ▸ hwW)
          exact ⟨i, Subtype.ext hi⟩⟩
    exact ⟨m₁, hm₁, e', fun i => hf₁ i⟩
  · have hrem1 : (W \ O₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hW_sub : W ⊆ O₁ := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact h1 (Finset.Subset.antisymm hO₁W hW_sub)
    obtain ⟨x₁, hx₁⟩ := hrem1
    obtain ⟨hx₁W, hx₁_notO₁⟩ := Finset.mem_sdiff.mp hx₁
    obtain ⟨m₂, hm₂, e₂, O₂, C₂, hO₂W, hx₁O₂, he₂O, hsurj₂, hf₂, _, hC₂, hC₂O, _⟩ :=
      extract_f_orbit hg6 hfW hf_adj hf_inj hx₁W
    have : NeZero m₂ := ⟨by omega⟩
    -- Notice `e₂ 0` might not literally be `x₁`? Actually in `extract_f_orbit`, `x₁ ∈ O₂`,
    -- so shift `e₂` if needed or simply note `O₂ ∩ O₁ = ∅` because `e₂ 0 ∈ O₁ → x₁ ∈ O₁`!
    have hdisj12 : Disjoint O₁ O₂ := by
      have he20_not : e₂ 0 ∉ O₁ := by
        intro hmem
        obtain ⟨k, hk⟩ := hsurj₂ x₁ hx₁O₂
        have hiter : ∀ t : ℕ, e₂ (t : ZMod m₂) ∈ O₁ := by
          intro t; induction t with
          | zero => simpa using hmem
          | succ t ih =>
            have : e₂ ((t + 1 : ℕ) : ZMod m₂) = f (e₂ (t : ZMod m₂)) := by
              rw [hf₂]; push_cast; rfl
            rw [this]
            obtain ⟨i, hi⟩ := hsurj₁ _ ih
            rw [← hi, hf₁]; exact he₁O _
        have hx₁_in : x₁ ∈ O₁ := by
          have := hiter k.val; simpa [hk] using this
        exact hx₁_notO₁ hx₁_in
      exact f_orbits_disjoint_of_notMem hO₁W hO₂W hf_inj e₁ e₂ he₁O he₂O hsurj₁ hsurj₂ hf₁ hf₂ he20_not
    by_cases h2 : O₁ ∪ O₂ = W
    · right
      refine ⟨m₁, m₂, hm₁, hm₂, e₁, e₂,
        fun x => hO₁W (he₁O x), fun y => hO₂W (he₂O y),
        fun x y heq => Finset.disjoint_left.mp hdisj12 (he₁O x) (heq ▸ he₂O y),
        fun w hw => ?_, hf₁, hf₂⟩
      rcases Finset.mem_union.mp (h2.symm ▸ hw) with hw₁ | hw₂
      · exact Or.inl (hsurj₁ w hw₁)
      · exact Or.inr (hsurj₂ w hw₂)
    · -- Third disjoint orbit `O₃` gives `A, C₁, C₂, C₃` = 4 disjoint cycles!
      exfalso
      have hrem2 : (W \ (O₁ ∪ O₂)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact h2 (Finset.Subset.antisymm (Finset.union_subset hO₁W hO₂W)
          (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      obtain ⟨x₂, hx₂⟩ := hrem2
      obtain ⟨hx₂W, hx₂_not12⟩ := Finset.mem_sdiff.mp hx₂
      obtain ⟨m₃, hm₃, e₃, O₃, C₃, hO₃W, hx₂O₃, he₃O, hsurj₃, hf₃, _, hC₃, hC₃O, _⟩ :=
        extract_f_orbit hg6 hfW hf_adj hf_inj hx₂W
      have : NeZero m₃ := ⟨by omega⟩
      have he30_not1 : e₃ 0 ∉ O₁ := by
        intro hmem
        obtain ⟨k, hk⟩ := hsurj₃ x₂ hx₂O₃
        have hiter : ∀ t : ℕ, e₃ (t : ZMod m₃) ∈ O₁ := by
          intro t; induction t with
          | zero => simpa using hmem
          | succ t ih =>
            have : e₃ ((t + 1 : ℕ) : ZMod m₃) = f (e₃ (t : ZMod m₃)) := by
              rw [hf₃]; push_cast; rfl
            rw [this]
            obtain ⟨i, hi⟩ := hsurj₁ _ ih; rw [← hi, hf₁]; exact he₁O _
        exact hx₂_not12 (Finset.mem_union_left O₂ (by simpa [hk] using hiter k.val))
      have he30_not2 : e₃ 0 ∉ O₂ := by
        intro hmem
        obtain ⟨k, hk⟩ := hsurj₃ x₂ hx₂O₃
        have hiter : ∀ t : ℕ, e₃ (t : ZMod m₃) ∈ O₂ := by
          intro t; induction t with
          | zero => simpa using hmem
          | succ t ih =>
            have : e₃ ((t + 1 : ℕ) : ZMod m₃) = f (e₃ (t : ZMod m₃)) := by
              rw [hf₃]; push_cast; rfl
            rw [this]
            obtain ⟨i, hi⟩ := hsurj₂ _ ih; rw [← hi, hf₂]; exact he₂O _
        exact hx₂_not12 (Finset.mem_union_right O₁ (by simpa [hk] using hiter k.val))
      have hdisj13 := f_orbits_disjoint_of_notMem hO₁W hO₃W hf_inj e₁ e₃ he₁O he₃O hsurj₁ hsurj₃ hf₁ hf₃ he30_not1
      have hdisj23 := f_orbits_disjoint_of_notMem hO₂W hO₃W hf_inj e₂ e₃ he₂O he₃O hsurj₂ hsurj₃ hf₂ hf₃ he30_not2
      exact hno4 (four_cycles_of_three_in_W hA hnoAW hC₁ hC₂ hC₃
        (fun v hv => hO₁W (hC₁O v hv)) (fun v hv => hO₂W (hC₂O v hv)) (fun v hv => hO₃W (hC₃O v hv))
        (fun v h1 h2 => Finset.disjoint_left.mp hdisj12 (hC₁O v h1) (hC₂O v h2))
        (fun v h1 h3 => Finset.disjoint_left.mp hdisj13 (hC₁O v h1) (hC₃O v h3))
        (fun v h2 h3 => Finset.disjoint_left.mp hdisj23 (hC₂O v h2) (hC₃O v h3)))

/-! ### 4.2: Complete 1-Orbit Classification (`→ C₁₁(1, 2)`) -/

/-- Partition a 5-element tuple `s : Fin 5 → α` whose image has `≤ 3` elements into one of the
5 exact multiplicity shapes `(5), (4,1), (3,2), (3,1,1), (2,2,1)` (with an ordering on any
symmetric pair of elements using `lt`). -/
private lemma five_tuple_shapes {α : Type*} [DecidableEq α] (key : α → ℕ)
    (hkey_inj : Function.Injective key) (s : Fin 5 → α)
    (hcard : (Finset.univ.image s).card ≤ 3) :
    (∃ a, (∀ k : Fin 5, s k = a) ∧ (∑ _k : Fin 5, 1 = 5)) ∨
    (∃ a b, a ≠ b ∧
      ((Finset.univ.filter fun k : Fin 5 => s k = a).card = 4 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = b).card = 1)) ∨
    (∃ a b, a ≠ b ∧
      ((Finset.univ.filter fun k : Fin 5 => s k = a).card = 3 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = b).card = 2)) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ key b < key c ∧
      ((Finset.univ.filter fun k : Fin 5 => s k = a).card = 3 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = b).card = 1 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = c).card = 1)) ∨
    (∃ a b c, key a < key b ∧ c ≠ a ∧ c ≠ b ∧
      ((Finset.univ.filter fun k : Fin 5 => s k = a).card = 2 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = b).card = 2 ∧
       (Finset.univ.filter fun k : Fin 5 => s k = c).card = 1)) := by
  let S := Finset.univ.image s
  have hSne : S.Nonempty := ⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hsum : ∑ x ∈ S, (Finset.univ.filter fun k : Fin 5 => s k = x).card = 5 := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := s)
      (fun k _ => Finset.mem_image_of_mem s (Finset.mem_univ k))
    simpa using this.symm
  have hpos_m : ∀ x ∈ S, 1 ≤ (Finset.univ.filter fun k : Fin 5 => s k = x).card := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  have hS3 : S.card ≤ 3 := hcard
  have hSc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hSc with h1 | h2 | h3
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    left; refine ⟨a, fun k => ?_, by decide⟩
    have hm : s k ∈ S := Finset.mem_image_of_mem s (Finset.mem_univ k)
    rw [ha, Finset.mem_singleton] at hm; exact hm
  · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
    rw [hSxy, Finset.sum_pair hxy] at hsum
    have hx := hpos_m x (hSxy ▸ Finset.mem_insert_self _ _)
    have hy := hpos_m y (hSxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    set mx := (Finset.univ.filter fun k : Fin 5 => s k = x).card
    set my := (Finset.univ.filter fun k : Fin 5 => s k = y).card
    have hcases : (mx = 4 ∧ my = 1) ∨ (mx = 1 ∧ my = 4) ∨ (mx = 3 ∧ my = 2) ∨ (mx = 2 ∧ my = 3) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨x, y, hxy, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨y, x, hxy.symm, h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, hxy, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨y, x, hxy.symm, h2, h1⟩))
  · obtain ⟨x, y, z, hxy, hxz, hyz, hSxyz⟩ := Finset.card_eq_three.mp h3
    rw [hSxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hsum
    have hx := hpos_m x (hSxyz ▸ by simp)
    have hy := hpos_m y (hSxyz ▸ by simp)
    have hz := hpos_m z (hSxyz ▸ by simp)
    set mx := (Finset.univ.filter fun k : Fin 5 => s k = x).card
    set my := (Finset.univ.filter fun k : Fin 5 => s k = y).card
    set mz := (Finset.univ.filter fun k : Fin 5 => s k = z).card
    have hord2 : ∀ u v : α, u ≠ v → key u < key v ∨ key v < key u := fun u v huv =>
      Nat.lt_or_gt_of_ne fun h => huv (hkey_inj h)
    have hcases :
        (mx = 3 ∧ my = 1 ∧ mz = 1) ∨ (my = 3 ∧ mx = 1 ∧ mz = 1) ∨ (mz = 3 ∧ mx = 1 ∧ my = 1) ∨
        (mx = 2 ∧ my = 2 ∧ mz = 1) ∨ (mx = 2 ∧ mz = 2 ∧ my = 1) ∨ (my = 2 ∧ mz = 2 ∧ mx = 1) := by omega
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases hord2 y z hyz with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, hxy, hxz, hlt, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, z, y, hxz, hxy, hlt, h1, h3, h2⟩)))
    · rcases hord2 x z hxz with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, x, z, hxy.symm, hyz, hlt, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, z, x, hyz, hxy.symm, hlt, h1, h3, h2⟩)))
    · rcases hord2 x y hxy with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x, y, hxz.symm, hyz.symm, hlt, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z, y, x, hyz.symm, hxz.symm, hlt, h1, h3, h2⟩)))
    · rcases hord2 x y hxy with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, z, hlt, hxz.symm, hyz.symm, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, x, z, hlt, hyz.symm, hxz.symm, h2, h1, h3⟩)))
    · rcases hord2 x z hxz with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, z, y, hlt, hxy.symm, hyz, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z, x, y, hlt, hyz, hxy.symm, h2, h1, h3⟩)))
    · rcases hord2 y z hyz with hlt | hlt
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, z, x, hlt, hxy, hxz, h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z, y, x, hlt, hxz, hxy, h2, h1, h3⟩)))

/-- Helper: express `∑ k : Fin 5, s k` from fiber cardinalities over a 1-, 2-, or 3-element set. -/
private lemma sum_fin5_of_fibers2 {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Fin 5 → G) {a b : G} (hab : a ≠ b) {ma mb : ℕ}
    (ha : (Finset.univ.filter fun k : Fin 5 => s k = a).card = ma)
    (hb : (Finset.univ.filter fun k : Fin 5 => s k = b).card = mb) (hsum5 : ma + mb = 5) :
    ∑ k : Fin 5, s k = ma • a + mb • b := by
  let Fa := Finset.univ.filter fun k : Fin 5 => s k = a
  let Fb := Finset.univ.filter fun k : Fin 5 => s k = b
  have hdisj : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]; intro k hka hkb
    exact hab ((Finset.mem_filter.mp hka).2.symm.trans (Finset.mem_filter.mp hkb).2)
  have hunion : Fa ∪ Fb = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, ha, hb, hsum5, Finset.card_univ, Fintype.card_fin]
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
    Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
    Finset.sum_const, Finset.sum_const, ha, hb]

private lemma sum_fin5_of_fibers3 {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Fin 5 → G) {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {ma mb mc : ℕ}
    (ha : (Finset.univ.filter fun k : Fin 5 => s k = a).card = ma)
    (hb : (Finset.univ.filter fun k : Fin 5 => s k = b).card = mb)
    (hc : (Finset.univ.filter fun k : Fin 5 => s k = c).card = mc) (hsum5 : ma + mb + mc = 5) :
    ∑ k : Fin 5, s k = ma • a + mb • b + mc • c := by
  let Fa := Finset.univ.filter fun k : Fin 5 => s k = a
  let Fb := Finset.univ.filter fun k : Fin 5 => s k = b
  let Fc := Finset.univ.filter fun k : Fin 5 => s k = c
  have hd_ab : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hd_ac : Disjoint Fa Fc := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact hac ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hd_bc : Disjoint Fb Fc := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact hbc ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hd_abc : Disjoint (Fa ∪ Fb) Fc := Finset.disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩
  have hunion : Fa ∪ Fb ∪ Fc = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hd_abc, Finset.card_union_of_disjoint hd_ab,
      ha, hb, hc, hsum5, Finset.card_univ, Fintype.card_fin]
  rw [← hunion, Finset.sum_union hd_abc, Finset.sum_union hd_ab,
    Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
    Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
    Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ha, hb, hc]

set_option maxHeartbeats 800000 in
/-- Complete 1-orbit classification: forces `n = 11` with induced `C₁₁(1, 2)`! -/
private theorem one_orbit_classify {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hg6 : ∀ c : List (Fin N), IsDirCycle H c → 6 ≤ c.length)
    (f : Fin N → Fin N) (C : Fin N → List (Fin N))
    (hC_ind : ∀ y : Fin N, IsInducedDirCycle H (C y))
    (hC_len : ∀ y : Fin N, (C y).length = 6)
    (hC_uniq : ∀ y : Fin N, ∀ c : List (Fin N), IsDirCycle H c → (∀ x ∈ c, H.adj x y) →
      c.toFinset = (C y).toFinset)
    (hf_adj : ∀ x : Fin N, H.adj x (f x))
    (hf_nobypass : ∀ x w : Fin N, H.adj x w → ¬ H.adj w (f x))
    (hpred_uniq : ∀ x y : Fin N, H.adj x y → y ≠ f x →
      ∀ p₁ p₂ : Fin N, H.adj p₁ x → H.adj p₁ y → H.adj p₂ x → H.adj p₂ y → p₁ = p₂)
    {A : List (Fin N)} (hA : IsDirCycle H A)
    (hno1 : ¬ ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0)
    {p : ℕ} [NeZero p] (_hp : 0 < p) (b : ZMod p → Fin N)
    (hb_step : ∀ i : ZMod p, H.adj (b (i + 1)) (b i) ∧ b i ≠ f (b (i + 1)))
    (hb_f : ∀ i : ZMod p, f (b i) = b (i + (5 : ZMod p)))
    (hnoAW : ∀ a ∈ A, ∀ w ∈ Finset.univ.image b, ¬ H.adj a w)
    {n : ℕ} (hn6 : 6 ≤ n) (e : ZMod n ≃ {v : Fin N // v ∈ Finset.univ.image b})
    (hfe : ∀ i : ZMod n, f (e i).1 = (e (i + 1)).1) :
    ∃ u : ZMod 11 ↪ Fin N,
      (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
      (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2) ∧
      (∀ a ∈ A, ∀ i : ZMod 11, ¬ H.adj a (u i)) ∧
      (∀ i : ZMod 11, u i ∉ A) := by
  have : NeZero n := ⟨by omega⟩
  let W : Finset (Fin N) := Finset.univ.image b
  let eV : ZMod n ↪ Fin N := ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hfeV : ∀ i : ZMod n, f (eV i) = eV (i + 1) := hfe
  have heW : ∀ i : ZMod n, eV i ∈ W := fun i => (e i).2
  have h1 : ∀ i : ZMod n, H.adj (eV i) (eV (i + 1)) := fun i => by
    rw [← hfeV i]; exact hf_adj (eV i)
  have hW_ne : W.Nonempty := ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0)⟩
  have hW_prop : W ≠ Finset.univ := by
    intro hU
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA.1
    obtain ⟨q, hq, hqa⟩ := dicycle_has_pred hA ha
    exact hnoAW q hq a (show a ∈ W by rw [hU]; exact Finset.mem_univ a) hqa
  -- Extract the 5 selected steps of the window `[b 5, b 4, b 3, b 2, b 1, b 0]`.
  let pos : Fin 6 → ZMod n := fun k => e.symm ⟨b ((5 - k.1 : ℕ) : ZMod p),
    Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
  let st : Fin 5 → ZMod n := fun k => pos ⟨k.1 + 1, by omega⟩ - pos ⟨k.1, by omega⟩
  have hpos_val : ∀ k : Fin 6, eV (pos k) = b ((5 - k.1 : ℕ) : ZMod p) := fun k => by
    dsimp only [eV, pos]; exact congrArg Subtype.val (e.apply_symm_apply _)
  -- `b 5 = f (b 0)` implies `pos 0 = pos 5 + 1`, hence `∑ k : Fin 5, st k = -1`!
  have hpos05 : pos 0 = pos 5 + 1 := by
    apply e.injective; apply Subtype.ext
    change eV (pos 0) = eV (pos 5 + 1)
    rw [← hfeV (pos 5), hpos_val 0, hpos_val 5]
    simpa using (hb_f 0).symm
  have hsum_st : ∑ k : Fin 5, st k = -1 := by
    rw [Fin.sum_univ_five]
    dsimp only [st]
    change (pos 1 - pos 0) + (pos 2 - pos 1) + (pos 3 - pos 2) + (pos 4 - pos 3) + (pos 5 - pos 4) = -1
    have htel : (pos 1 - pos 0) + (pos 2 - pos 1) + (pos 3 - pos 2) + (pos 4 - pos 3) + (pos 5 - pos 4) =
        pos 5 - pos 0 := by ring
    rw [htel, hpos05]; ring
  -- Every `st k` is an `f`-invariant selected step on ALL of `ZMod n`!
  have hst_sel : ∀ (k : Fin 5) (i : ZMod n),
      H.adj (eV i) (eV (i + st k)) ∧ eV (i + st k) ≠ f (eV i) := by
    -- First show `f^[t] (eV x) = eV (x + t)` and `f^[t] (b j) = b (j + 5*t)`.
    have hf_iter_e : ∀ (t : ℕ) (x : ZMod n), f^[t] (eV x) = eV (x + (t : ZMod n)) := by
      intro t; induction t with
      | zero => intro x; simp
      | succ t ih =>
        intro x; rw [Function.iterate_succ_apply', ih x, hfeV]; congr 1; push_cast; ring
    have hf_iter_b : ∀ (t : ℕ) (j : ZMod p), f^[t] (b j) = b (j + (5 * t : ℕ)) := by
      intro t; induction t with
      | zero => intro j; simp
      | succ t ih =>
        intro j; rw [Function.iterate_succ_apply', ih j, hb_f]; congr 1; push_cast; ring
    intro k i
    let j0 : ZMod p := ((4 - k.1 : ℕ) : ZMod p)
    have hstep0 : H.adj (eV (pos ⟨k.1, by omega⟩)) (eV (pos ⟨k.1 + 1, by omega⟩)) := by
      rw [hpos_val, hpos_val]
      have hj1 : ((5 - k.1 : ℕ) : ZMod p) = j0 + 1 := by
        dsimp only [j0]; have hnat : 5 - k.1 = 4 - k.1 + 1 := by omega
        rw [hnat]; push_cast; rfl
      have hj2 : ((5 - (k.1 + 1) : ℕ) : ZMod p) = j0 := by
        dsimp only [j0]; congr 1; omega
      rw [hj1, hj2]; exact (hb_step j0).1
    let t : ℕ := (i - pos ⟨k.1, by omega⟩).val
    have ht_eq : pos ⟨k.1, by omega⟩ + (t : ZMod n) = i := by
      dsimp only [t]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have ht_eq2 : pos ⟨k.1 + 1, by omega⟩ + (t : ZMod n) = i + st k := by
      dsimp only [st]; rw [← ht_eq]; ring
    have he1 : eV i = b (j0 + 1 + (5 * t : ℕ)) := by
      rw [← ht_eq, ← hf_iter_e t, hpos_val]
      have hj1 : ((5 - k.1 : ℕ) : ZMod p) = j0 + 1 := by
        dsimp only [j0]; have hnat : 5 - k.1 = 4 - k.1 + 1 := by omega
        rw [hnat]; push_cast; rfl
      rw [hj1, hf_iter_b t]
    have he2 : eV (i + st k) = b (j0 + (5 * t : ℕ)) := by
      rw [← ht_eq2, ← hf_iter_e t, hpos_val]
      have hj2 : ((5 - (k.1 + 1) : ℕ) : ZMod p) = j0 := by
        dsimp only [j0]; congr 1; omega
      rw [hj2, hf_iter_b t]
    rw [he1, he2]
    have hadd : j0 + 1 + (5 * t : ℕ) = (j0 + (5 * t : ℕ)) + 1 := by ring
    rw [hadd]
    exact hb_step (j0 + (5 * t : ℕ))
  -- Therefore `|S_sel| ≤ 3` by `ExactK3.bermond_thomassen_k3`!
  let Ssel : Finset (ZMod n) := Finset.univ.image st
  have hSsel_sel : ∀ s ∈ Ssel, ∀ i : ZMod n,
      H.adj (eV i) (eV (i + s)) ∧ eV (i + s) ≠ f (eV i) := by
    intro s hs i
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact hst_sel k i
  have hSsel_ge2 : ∀ s ∈ Ssel, 2 ≤ s.val ∧ s.val < n := by
    intro s hs
    have hlt := ZMod.val_lt s
    have h0 : s ≠ 0 := fun h0 => H.loopless (eV 0) (by simpa [h0] using (hSsel_sel s hs 0).1)
    have h1ne : s ≠ 1 := fun h1' => (hSsel_sel s hs 0).2 (by simp [h1', hfeV 0])
    have hv0 : s.val ≠ 0 := fun h => h0 (ZMod.val_injective n (by simpa using h))
    have hv1 : s.val ≠ 1 := fun h => h1ne (ZMod.val_injective n (by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]; exact h))
    omega
  have hSsel_le3 : Ssel.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ Ssel.card := by omega
    have h1_not : (1 : ZMod n) ∉ Ssel := fun h1m => by
      have := (hSsel_ge2 1 h1m).1
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hdeg5 : ∀ v : {x : Fin N // x ∈ W}, 5 ≤ outDeg (H.induce W) v := by
      intro v
      let i := e.symm v
      have hiv : e i = v := e.apply_symm_apply v
      let T : Finset (ZMod n) := insert 1 Ssel
      have hT5 : 5 ≤ T.card := by rw [Finset.card_insert_of_notMem h1_not]; omega
      have hmap : T.image (fun s => e (i + s)) ⊆
          Finset.univ.filter fun w : {x : Fin N // x ∈ W} => (H.induce W).adj v w := by
        intro w hw
        obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hiv]
        rcases Finset.mem_insert.mp hsT with rfl | hsS
        · exact h1 i
        · exact (hSsel_sel s hsS i).1
      have hcard_img : (T.image (fun s => e (i + s))).card = T.card :=
        Finset.card_image_of_injective T fun a b hab => add_left_cancel (e.injective hab)
      have hle := Finset.card_le_card hmap
      rw [hcard_img] at hle
      exact hT5.trans hle
    have : Nonempty {x : Fin N // x ∈ W} := ⟨e 0⟩
    have h3W := bermond_thomassen_k3 (H.induce W) hdeg5
    obtain ⟨C3, hC3_cyc, hC3_inW, hC3_disj⟩ := lift_hasDisjointDirCycles_from_induce h3W
    exact hCE.no_four_cycles (four_cycles_of_three_in_W hA hnoAW
      (hC3_cyc 0) (hC3_cyc 1) (hC3_cyc 2) (hC3_inW 0) (hC3_inW 1) (hC3_inW 2)
      (hC3_disj 0 1 (by decide)) (hC3_disj 0 2 (by decide)) (hC3_disj 1 2 (by decide)))
  -- Helper: prove `step1Ok n s.val = true` and `step2Ok n s1.val s2.val = true` for selected steps!
  have hstep1 : ∀ s ∈ Ssel, step1Ok n s.val = true := by
    intro s hs
    obtain ⟨hge2, hlt⟩ := hSsel_ge2 s hs
    have hsel : ∀ i : ZMod n, H.adj (eV i) (eV (i + (s.val : ZMod n))) ∧
        eV (i + (s.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel s hs i
    have hr1 : ret5One n s.val = false := ret5One_false_of_circ hn6 hg6 eV h1 (fun i => (hsel i).1)
    have h6s : (6 * s.val) % n ≠ 0 := fun h0 =>
      no_circ_sel6_comb hg6 f hnoAW hno1 eV heW hsel hsel hsel (k1 := 6) (k2 := 0) (k3 := 0)
        rfl (by simpa using h0)
    have h2s : (2 * s.val) % n ≠ 1 := fun h1' => by
      have hadj1 := (hsel 0).1
      have hadj2 := (hsel (s.val : ZMod n)).1
      have hf0 : f (eV 0) = eV 1 := by simpa using hfeV 0
      have h2eq : (s.val : ZMod n) + (s.val : ZMod n) = 1 := by
        have : ((2 * s.val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [← ZMod.natCast_mod (2 * s.val) n, h1']
        push_cast at this; linear_combination this
      rw [h2eq, ← hf0] at hadj2
      rw [zero_add] at hadj1
      exact hf_nobypass (eV 0) (eV (s.val : ZMod n)) hadj1 hadj2
    simp only [step1Ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨hge2, hlt⟩, hr1⟩, h6s⟩, h2s⟩
  have hstep2 : ∀ s1 ∈ Ssel, ∀ s2 ∈ Ssel, step2Ok n s1.val s2.val = true := by
    intro s1 hs1 s2 hs2
    have hsel1 : ∀ i : ZMod n, H.adj (eV i) (eV (i + (s1.val : ZMod n))) ∧
        eV (i + (s1.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel s1 hs1 i
    have hsel2 : ∀ i : ZMod n, H.adj (eV i) (eV (i + (s2.val : ZMod n))) ∧
        eV (i + (s2.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel s2 hs2 i
    have hr2 := ret5TwoMix_false_of_circ hn6 hg6 eV h1 (fun i => (hsel1 i).1) (fun i => (hsel2 i).1)
    have h62 := sel6TwoMix_false_of_circ hg6 f hnoAW hno1 eV heW hsel1 hsel2
    have hbp : (s1.val + s2.val) % n ≠ 1 := fun h1' => by
      have hadj1 := (hsel1 0).1
      have hadj2 := (hsel2 (s1.val : ZMod n)).1
      have hf0 : f (eV 0) = eV 1 := by simpa using hfeV 0
      have heq : (s1.val : ZMod n) + (s2.val : ZMod n) = 1 := by
        have : ((s1.val + s2.val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [← ZMod.natCast_mod (s1.val + s2.val) n, h1']
        simpa using this
      rw [heq, ← hf0] at hadj2
      rw [zero_add] at hadj1
      exact hf_nobypass (eV 0) (eV (s1.val : ZMod n)) hadj1 hadj2
    simp only [step2Ok, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    exact ⟨⟨hr2, h62⟩, hbp⟩
  -- Helper: prove `n ≤ 2 * k` when a canonical 5-step sequence with `∑ = -1` has `|S - S| ≤ k`!
  have hgreedy_n : ∀ (s0 s1 s2 s3 s4 : ZMod n) (k : ℕ),
      (∀ t ∈ [s0, s1, s2, s3, s4], t ∈ Ssel) →
      s0 + s1 + s2 + s3 + s4 = -1 →
      let P : Finset (ZMod n) := {0, s0, s0+s1, s0+s1+s2, s0+s1+s2+s3, s0+s1+s2+s3+s4}
      ((P ×ˢ P).image fun q => q.1 - q.2).card ≤ k → n ≤ 2 * k := by
    intro s0 s1 s2 s3 s4 k hmem hsum P hcard
    by_contra hgt
    have hlt : 2 * ((P ×ˢ P).image fun q => q.1 - q.2).card < n := by omega
    obtain ⟨d1, d2, hd1, hd2, hd12⟩ := exists_three_disj_shifts_of_card_lt _ hlt
    have hs_adj : ∀ t ∈ [s0, s1, s2, s3, s4], ∀ i : ZMod n, H.adj (eV i) (eV (i + t)) :=
      fun t ht i => (hSsel_sel t (hmem t ht) i).1
    have hcyc : ∀ d : ZMod n,
        let l := [0, s0, s0+s1, s0+s1+s2, s0+s1+s2+s3, s0+s1+s2+s3+s4].map fun x => eV (d + x)
        IsDirCycle H l ∧ (∀ v ∈ l, v ∈ W) := by
      intro d l
      have hlen : l.length = 6 := rfl
      have hw : IsDirWalk H l := by
        dsimp only [l, List.map, IsDirWalk]
        refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
        · simpa [add_zero] using hs_adj s0 (by simp) d
        · simpa [add_assoc] using hs_adj s1 (by simp) (d + s0)
        · simpa [add_assoc] using hs_adj s2 (by simp) (d + (s0 + s1))
        · simpa [add_assoc] using hs_adj s3 (by simp) (d + (s0 + s1 + s2))
        · simpa [add_assoc] using hs_adj s4 (by simp) (d + (s0 + s1 + s2 + s3))
      have hcl : H.adj (l.getLast (by simp [l])) (l.head (by simp [l])) := by
        simp only [l, List.map, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
        have hstep := h1 (d + (s0 + s1 + s2 + s3 + s4))
        have hcl_eq : d + (s0 + s1 + s2 + s3 + s4) + 1 = d + 0 := by
          rw [add_assoc, hsum, neg_add_cancel]
        rwa [hcl_eq] at hstep
      exact ⟨isDirCycle_of_closed_walk_len6 hg6 hlen hw hcl, fun v hv => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact heW _⟩
    have hdisj_d : ∀ (a b : ZMod n),
        (b - a) ∉ (P ×ˢ P).image (fun q => q.1 - q.2) →
        ∀ v, v ∈ ([0, s0, s0+s1, s0+s1+s2, s0+s1+s2+s3, s0+s1+s2+s3+s4].map fun x => eV (a + x)) →
          v ∉ ([0, s0, s0+s1, s0+s1+s2, s0+s1+s2+s3, s0+s1+s2+s3+s4].map fun x => eV (b + x)) := by
      intro a b hba v hv1 hv2
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv1
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hv2
      have hxy : y + (b - a) = x := by
        have := eV.injective hyEq; linear_combination this
      have hxP : x ∈ P := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton]; simpa using hx
      have hyP : y ∈ P := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton]; simpa using hy
      exact translates_disj_of_diff hba y hyP x hxP hxy
    exact hCE.no_four_cycles (four_cycles_of_three_in_W hA hnoAW
      (hcyc 0).1 (hcyc d1).1 (hcyc d2).1 (hcyc 0).2 (hcyc d1).2 (hcyc d2).2
      (hdisj_d 0 d1 (by simpa using hd1))
      (hdisj_d 0 d2 (by simpa using hd2))
      (hdisj_d d1 d2 hd12))
  -- Helper: `twoPar1/2/3 = false` for distinct selected steps!
  have htwoPar1 : ∀ a ∈ Ssel, twoPar1 n a.val = false := by
    intro a ha
    have ha_lt := (hSsel_ge2 a ha).2; have ha_ge := (hSsel_ge2 a ha).1
    have hsel_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) ∧
        eV (i + (a.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel a ha i
    have hadj_in2 : ∀ x, in2 x 1 a.val = 1 → ∀ i : ZMod n, H.adj (eV i) (eV (i + (x : ZMod n))) := by
      intro x hx i; simp only [in2] at hx
      split_ifs at hx with hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · simpa using h1 i
      · exact (hsel_a i).1
    by_contra h
    have ht : twoPar1 n a.val = true := Bool.eq_true_of_not_eq_false h
    simp only [twoPar1, decide_eq_true_eq] at ht
    have hle1 : in2 ((1 + a.val) % n) 1 a.val ≤ 1 := by dsimp [in2]; split_ifs <;> omega
    have hle2 : in2 ((a.val + a.val) % n) 1 a.val ≤ 1 := by dsimp [in2]; split_ifs <;> omega
    have he1 : in2 ((1 + a.val) % n) 1 a.val = 1 := by omega
    have he2 : in2 ((a.val + a.val) % n) 1 a.val = 1 := by omega
    exact no_two_circ_parents f eV hpred_uniq hsel_a (x₁ := 1) (x₂ := a.val)
      (by omega) ha_lt (by omega) (fun i => by simpa using h1 i) (fun i => (hsel_a i).1)
      (hadj_in2 _ he1) (hadj_in2 _ he2)
  have htwoPar2 : ∀ a ∈ Ssel, ∀ b ∈ Ssel, a ≠ b → twoPar2 n a.val b.val = false := by
    intro a ha b hb hab
    have ha_lt := (hSsel_ge2 a ha).2; have ha_ge := (hSsel_ge2 a ha).1
    have hb_lt := (hSsel_ge2 b hb).2; have hb_ge := (hSsel_ge2 b hb).1
    have hab_v : a.val ≠ b.val := fun h => hab (ZMod.val_injective n h)
    have hsel_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) ∧
        eV (i + (a.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel a ha i
    have hsel_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) ∧
        eV (i + (b.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel b hb i
    have hadj_in3 : ∀ x, in3 x 1 a.val b.val = 1 → ∀ i : ZMod n, H.adj (eV i) (eV (i + (x : ZMod n))) := by
      intro x hx i; simp only [in3] at hx
      split_ifs at hx with hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with (rfl | rfl) | rfl
      · simpa using h1 i
      · exact (hsel_a i).1
      · exact (hsel_b i).1
    have hcheck : ∀ s : ZMod n, (∀ i, H.adj (eV i) (eV (i + (s.val : ZMod n))) ∧
        eV (i + (s.val : ZMod n)) ≠ f (eV i)) →
        1 < in3 ((1 + s.val) % n) 1 a.val b.val + in3 ((a.val + s.val) % n) 1 a.val b.val +
            in3 ((b.val + s.val) % n) 1 a.val b.val → False := by
      intro s hs hgt
      have h1le : in3 ((1 + s.val) % n) 1 a.val b.val ≤ 1 := by dsimp [in3]; split_ifs <;> omega
      have h2le : in3 ((a.val + s.val) % n) 1 a.val b.val ≤ 1 := by dsimp [in3]; split_ifs <;> omega
      have h3le : in3 ((b.val + s.val) % n) 1 a.val b.val ≤ 1 := by dsimp [in3]; split_ifs <;> omega
      by_cases c1 : in3 ((1 + s.val) % n) 1 a.val b.val = 1
      · by_cases c2 : in3 ((a.val + s.val) % n) 1 a.val b.val = 1
        · exact no_two_circ_parents f eV hpred_uniq hs (x₁ := 1) (x₂ := a.val) (by omega) ha_lt (by omega)
            (fun i => by simpa using h1 i) (fun i => (hsel_a i).1) (hadj_in3 _ c1) (hadj_in3 _ c2)
        · have c3 : in3 ((b.val + s.val) % n) 1 a.val b.val = 1 := by omega
          exact no_two_circ_parents f eV hpred_uniq hs (x₁ := 1) (x₂ := b.val) (by omega) hb_lt (by omega)
            (fun i => by simpa using h1 i) (fun i => (hsel_b i).1) (hadj_in3 _ c1) (hadj_in3 _ c3)
      · have c2 : in3 ((a.val + s.val) % n) 1 a.val b.val = 1 := by omega
        have c3 : in3 ((b.val + s.val) % n) 1 a.val b.val = 1 := by omega
        exact no_two_circ_parents f eV hpred_uniq hs (x₁ := a.val) (x₂ := b.val) ha_lt hb_lt hab_v
          (fun i => (hsel_a i).1) (fun i => (hsel_b i).1) (hadj_in3 _ c2) (hadj_in3 _ c3)
    by_contra h
    have ht : twoPar2 n a.val b.val = true := Bool.eq_true_of_not_eq_false h
    simp only [twoPar2, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with hta | htb
    · exact hcheck a hsel_a hta
    · exact hcheck b hsel_b htb
  have htwoPar3 : ∀ a ∈ Ssel, ∀ b ∈ Ssel, ∀ c ∈ Ssel,
      a ≠ b → a ≠ c → b ≠ c → twoPar3 n a.val b.val c.val = false := by
    intro a ha b hb c hc hab hac hbc
    have ha_lt := (hSsel_ge2 a ha).2; have ha_ge := (hSsel_ge2 a ha).1
    have hb_lt := (hSsel_ge2 b hb).2; have hb_ge := (hSsel_ge2 b hb).1
    have hc_lt := (hSsel_ge2 c hc).2; have hc_ge := (hSsel_ge2 c hc).1
    have hab_v : a.val ≠ b.val := fun h => hab (ZMod.val_injective n h)
    have hac_v : a.val ≠ c.val := fun h => hac (ZMod.val_injective n h)
    have hbc_v : b.val ≠ c.val := fun h => hbc (ZMod.val_injective n h)
    have hsel_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) ∧
        eV (i + (a.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel a ha i
    have hsel_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) ∧
        eV (i + (b.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel b hb i
    have hsel_c : ∀ i : ZMod n, H.adj (eV i) (eV (i + (c.val : ZMod n))) ∧
        eV (i + (c.val : ZMod n)) ≠ f (eV i) := fun i => by simpa using hSsel_sel c hc i
    have hadj_in4 : ∀ x, in4 x 1 a.val b.val c.val = 1 →
        ∀ i : ZMod n, H.adj (eV i) (eV (i + (x : ZMod n))) := by
      intro x hx i; simp only [in4] at hx
      split_ifs at hx with hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with ((rfl | rfl) | rfl) | rfl
      · simpa using h1 i
      · exact (hsel_a i).1
      · exact (hsel_b i).1
      · exact (hsel_c i).1
    have hcheck : ∀ s : ZMod n, (∀ i, H.adj (eV i) (eV (i + (s.val : ZMod n))) ∧
        eV (i + (s.val : ZMod n)) ≠ f (eV i)) →
        1 < in4 ((1 + s.val) % n) 1 a.val b.val c.val +
            in4 ((a.val + s.val) % n) 1 a.val b.val c.val +
            in4 ((b.val + s.val) % n) 1 a.val b.val c.val +
            in4 ((c.val + s.val) % n) 1 a.val b.val c.val → False := by
      intro s hs hgt
      have l1 : in4 ((1 + s.val) % n) 1 a.val b.val c.val ≤ 1 := by dsimp [in4]; split_ifs <;> omega
      have l2 : in4 ((a.val + s.val) % n) 1 a.val b.val c.val ≤ 1 := by dsimp [in4]; split_ifs <;> omega
      have l3 : in4 ((b.val + s.val) % n) 1 a.val b.val c.val ≤ 1 := by dsimp [in4]; split_ifs <;> omega
      have l4 : in4 ((c.val + s.val) % n) 1 a.val b.val c.val ≤ 1 := by dsimp [in4]; split_ifs <;> omega
      by_cases c1 : in4 ((1 + s.val) % n) 1 a.val b.val c.val = 1
      · by_cases c2 : in4 ((a.val + s.val) % n) 1 a.val b.val c.val = 1
        · exact no_two_circ_parents f eV hpred_uniq hs (x₁ := 1) (x₂ := a.val) (by omega) ha_lt (by omega)
            (fun i => by simpa using h1 i) (fun i => (hsel_a i).1) (hadj_in4 _ c1) (hadj_in4 _ c2)
        · by_cases c3 : in4 ((b.val + s.val) % n) 1 a.val b.val c.val = 1
          · exact no_two_circ_parents f eV hpred_uniq hs (x₁ := 1) (x₂ := b.val) (by omega) hb_lt (by omega)
              (fun i => by simpa using h1 i) (fun i => (hsel_b i).1) (hadj_in4 _ c1) (hadj_in4 _ c3)
          · have c4 : in4 ((c.val + s.val) % n) 1 a.val b.val c.val = 1 := by omega
            exact no_two_circ_parents f eV hpred_uniq hs (x₁ := 1) (x₂ := c.val) (by omega) hc_lt (by omega)
              (fun i => by simpa using h1 i) (fun i => (hsel_c i).1) (hadj_in4 _ c1) (hadj_in4 _ c4)
      · by_cases c2 : in4 ((a.val + s.val) % n) 1 a.val b.val c.val = 1
        · by_cases c3 : in4 ((b.val + s.val) % n) 1 a.val b.val c.val = 1
          · exact no_two_circ_parents f eV hpred_uniq hs (x₁ := a.val) (x₂ := b.val) ha_lt hb_lt hab_v
              (fun i => (hsel_a i).1) (fun i => (hsel_b i).1) (hadj_in4 _ c2) (hadj_in4 _ c3)
          · have c4 : in4 ((c.val + s.val) % n) 1 a.val b.val c.val = 1 := by omega
            exact no_two_circ_parents f eV hpred_uniq hs (x₁ := a.val) (x₂ := c.val) ha_lt hc_lt hac_v
              (fun i => (hsel_a i).1) (fun i => (hsel_c i).1) (hadj_in4 _ c2) (hadj_in4 _ c4)
        · have c3 : in4 ((b.val + s.val) % n) 1 a.val b.val c.val = 1 := by omega
          have c4 : in4 ((c.val + s.val) % n) 1 a.val b.val c.val = 1 := by omega
          exact no_two_circ_parents f eV hpred_uniq hs (x₁ := b.val) (x₂ := c.val) hb_lt hc_lt hbc_v
            (fun i => (hsel_b i).1) (fun i => (hsel_c i).1) (hadj_in4 _ c3) (hadj_in4 _ c4)
    by_contra h
    have ht : twoPar3 n a.val b.val c.val = true := Bool.eq_true_of_not_eq_false h
    simp only [twoPar3, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with (hta | htb) | htc
    · exact hcheck a hsel_a hta
    · exact hcheck b hsel_b htb
    · exact hcheck c hsel_c htc
  -- Helper: eliminate a non-11 1-orbit survivor `(n, steps)` via `sourceCheckGraph_elim`!
  have helim_circ_src : ∀ (m0 : ℕ) (hm0 : m0 = n) (steps : List Nat)
      (hsteps_adj : ∀ s ∈ steps, ∀ i : ZMod n, H.adj (eV i) (eV (i + (s : ZMod n))))
      (hpair : ∃ c1 c2 : List (ZMod n),
        IsDirCycle H (c1.map eV) ∧ IsDirCycle H (c2.map eV) ∧ ∀ v, v ∈ c1 → v ∉ c2)
      (hchk : sourceCheckGraph m0 (circOut m0 steps) (fun x => (x + 1) % m0) 0 = true), False := by
    intro m0 hm0 steps hsteps_adj hpair hchk
    subst m0
    have hn0 : 0 < n := by omega
    obtain ⟨c1, c2, hc1, hc2, hd12⟩ := hpair
    -- Restrict `c1.map eV` and `c2.map eV` to `H.induce W`!
    obtain ⟨c1', hc1', hm1⟩ := restrict_dirCycle_to_induce (S := W) hc1 (fun v hv => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact heW i)
    obtain ⟨c2', hc2', hm2⟩ := restrict_dirCycle_to_induce (S := W) hc2 (fun v hv => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact heW i)
    have hW_two : HasDisjointDirCycles (H.induce W) 2 := by
      refine ⟨![c1', c2'], fun idx => by fin_cases idx; exact hc1'; exact hc2', ?_⟩
      intro i j hij v hvi hvj
      have hdisj_v : ∀ z, z ∈ c1' → z ∉ c2' := fun z hz1 hz2 => by
        have h1m : z.1 ∈ c1.map eV := hm1 ▸ List.mem_map.mpr ⟨z, hz1, rfl⟩
        have h2m : z.1 ∈ c2.map eV := hm2 ▸ List.mem_map.mpr ⟨z, hz2, rfl⟩
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h1m
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp h2m
        exact hd12 x hx (eV.injective (hye.trans hxe.symm) ▸ hy)
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hdisj_v v hvi hvj
      · exact hdisj_v v hvj hvi
    let φ : Fin n ≃ {v : Fin N // v ∈ W} :=
      { toFun := fun x => e (x.1 : ZMod n)
        invFun := fun v => ⟨(e.symm v).val, ZMod.val_lt _⟩
        left_inv := fun x => Fin.ext (by simp [ZMod.val_natCast_of_lt x.2])
        right_inv := fun v => by simp }
    have hφ_val : ∀ x : Fin n, (φ x).1 = eV (x.1 : ZMod n) := fun _ => rfl
    refine sourceCheckGraph_elim hCE.oriented hCE.arc_dominated hCE.strongly_connected hg6
      (fun h4 => hCE.no_four_cycles ((hasKDisjointDirCycles_iff_hasDisjointDirCycles H 4).mpr h4))
      f C hC_len hC_ind hC_uniq hf_nobypass hA hW_ne hW_prop hnoAW hW_two φ
      (circOut n steps) (fun x => (x + 1) % n)
      (fun x _ z hz => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz; exact Nat.mod_lt _ hn0)
      (fun x _ => Nat.mod_lt _ hn0)
      (fun x z hzx => by
        obtain ⟨s, hs, hzeq⟩ := List.mem_map.mp hzx
        rw [hφ_val x, hφ_val z]
        have hz_mod : (z.1 : ZMod n) = (x.1 : ZMod n) + (s : ZMod n) := by
          rw [← hzeq, ZMod.natCast_mod, Nat.cast_add]
        rw [hz_mod]; exact hsteps_adj s hs _)
      (fun x => by
        rw [hφ_val x, hφ_val ⟨(x.1 + 1) % n, Nat.mod_lt _ hn0⟩, hfeV]
        congr 1; rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]) ?_
    intro w
    let ψ : Equiv.Perm (Fin n) :=
      { toFun := fun x => ⟨(x.1 + n - w.1) % n, Nat.mod_lt _ hn0⟩
        invFun := fun y => ⟨(y.1 + w.1) % n, Nat.mod_lt _ hn0⟩
        left_inv := fun x => Fin.ext (by
          dsimp only
          have hz : (((x.1 + n - w.1) % n + w.1 : ℕ) : ZMod n) = (x.1 : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_mod]
            have hs : x.1 + n - w.1 + w.1 = x.1 + n := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt x.2] at hv)
        right_inv := fun y => Fin.ext (by
          dsimp only
          have hz : (((y.1 + w.1) % n + n - w.1 : ℕ) : ZMod n) = (y.1 : ZMod n) := by
            have h1 : (((y.1 + w.1) % n + n - w.1 : ℕ) : ZMod n) + (w.1 : ZMod n) =
                ((y.1 + w.1 : ℕ) : ZMod n) := by
              have hs : (y.1 + w.1) % n + n - w.1 + w.1 = (y.1 + w.1) % n + n := by omega
              rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
            push_cast at h1; exact add_right_cancel h1
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt y.2] at hv) }
    refine ⟨⟨0, hn0⟩, ψ, Fin.ext (by simp [ψ]), ?_, ?_, hchk⟩
    · intro x z
      simp only [circOut, List.mem_map, ψ, Equiv.coe_fn_mk]
      have hiff : ∀ s : ℕ, (x.1 + s) % n = z.1 ↔
          ((x.1 + n - w.1) % n + s) % n = (z.1 + n - w.1) % n := fun s => by
        have hzx : ∀ p q : ℕ, p % n = q % n ↔ (p : ZMod n) = (q : ZMod n) := fun p q =>
          ⟨fun h => by rw [← ZMod.natCast_mod p n, ← ZMod.natCast_mod q n, h],
           fun h => by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv⟩
        rw [show (x.1 + s) % n = z.1 ↔ (x.1 + s) % n = z.1 % n by rw [Nat.mod_eq_of_lt z.2], hzx, hzx]
        have hx : ((x.1 + n - w.1 : ℕ) : ZMod n) = (x.1 : ZMod n) - (w.1 : ZMod n) := by
          have hs : x.1 + n - w.1 + w.1 = x.1 + n := by omega
          have h1 : ((x.1 + n - w.1 : ℕ) : ZMod n) + (w.1 : ZMod n) = (x.1 : ZMod n) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination h1
        have hz' : ((z.1 + n - w.1 : ℕ) : ZMod n) = (z.1 : ZMod n) - (w.1 : ZMod n) := by
          have hs : z.1 + n - w.1 + w.1 = z.1 + n := by omega
          have h1 : ((z.1 + n - w.1 : ℕ) : ZMod n) + (w.1 : ZMod n) = (z.1 : ZMod n) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination h1
        rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_mod, hx, hz']
        constructor <;> intro h <;> linear_combination h
      constructor
      · rintro ⟨s, hs, heq⟩; exact ⟨s, hs, (hiff s).mp heq⟩
      · rintro ⟨s, hs, heq⟩; exact ⟨s, hs, (hiff s).mpr heq⟩
    · intro x
      simp only [ψ, Equiv.coe_fn_mk]
      have hz : (((x.1 + n - w.1) % n + 1 : ℕ) : ZMod n) = (((x.1 + 1) % n + n - w.1 : ℕ) : ZMod n) := by
        have hx : ((x.1 + n - w.1 : ℕ) : ZMod n) = (x.1 : ZMod n) - (w.1 : ZMod n) := by
          have hs : x.1 + n - w.1 + w.1 = x.1 + n := by omega
          have h1 : ((x.1 + n - w.1 : ℕ) : ZMod n) + (w.1 : ZMod n) = (x.1 : ZMod n) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination h1
        have hx1 : (((x.1 + 1) % n + n - w.1 : ℕ) : ZMod n) = (x.1 : ZMod n) + 1 - (w.1 : ZMod n) := by
          have hs : (x.1 + 1) % n + n - w.1 + w.1 = (x.1 + 1) % n + n := by omega
          have h1 : (((x.1 + 1) % n + n - w.1 : ℕ) : ZMod n) + (w.1 : ZMod n) = (x.1 : ZMod n) + 1 := by
            rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
          linear_combination h1
        rw [Nat.cast_add, ZMod.natCast_mod, hx, hx1]; push_cast; ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  -- Case-split on the 5 shapes of `st : Fin 5 → ZMod n`!
  have h5sh := five_tuple_shapes (ZMod.val (n := n)) (ZMod.val_injective n) st hSsel_le3
  -- Extract individual source tests from `source_tests_cert`!
  have hsrc_all := source_tests_cert
  simp only [checkAllSourceTests, Bool.and_eq_true] at hsrc_all
  obtain ⟨⟨⟨⟨⟨hsrc12, hsrc16⟩, hsrc17⟩, hsrc19⟩, _⟩, _⟩ := hsrc_all
  -- Helper: from `isOneOrbitSurvivor 0 n a.val a.val = true` or `isOneOrbitSurvivor 1 n a.val b.val = true`,
  -- eliminate `n ∈ {12, 16, 17, 19}` and classify `(11, 2)` as induced `C₁₁(1, 2)`!
  have hfinish_n11 : n = 11 → (2 : ZMod n) ∈ Ssel →
      ∃ u : ZMod 11 ↪ Fin N,
        (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
        (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2) ∧
        (∀ a ∈ A, ∀ i : ZMod 11, ¬ H.adj a (u i)) ∧
        (∀ i : ZMod 11, u i ∉ A) := by
    intro hn11 h2mem
    subst hn11
    have h2 : ∀ i : ZMod 11, H.adj (eV i) (eV (i + 2)) := fun i => (hSsel_sel 2 h2mem i).1
    refine ⟨eV, fun i => hfeV i, fun i j => ⟨fun hadj => ?_, fun h => by rcases h with rfl | rfl; exact h1 i; exact h2 i⟩,
      fun a ha i => hnoAW a ha (eV i) (heW i),
      fun i hiA => by
        obtain ⟨q, hq, hqi⟩ := dicycle_has_pred hA hiA
        exact hnoAW q hq (eV i) (heW i) hqi⟩
    by_contra hnot
    push Not at hnot
    have hj_eq : j = i + (j - i) := by ring
    rw [hj_eq] at hadj
    have hd_ne1 : j - i ≠ 1 := fun h => hnot.1 (by linear_combination h)
    have hd_ne2 : j - i ≠ 2 := fun h => hnot.2 (by linear_combination h)
    generalize j - i = d at hadj hd_ne1 hd_ne2
    -- Every `d ∈ ZMod 11 \ {1, 2}` closes a walk of length `≤ 5` using steps `{1, 2}`!
    have hclose_walk : ∀ (l : List (ZMod 11)) (_hlen : l.length ≤ 5) (hne : l ≠ []),
        IsDirWalk H (l.map eV) →
        H.adj (eV (l.getLast hne)) (eV (l.head hne)) → False := fun l hlen hne hw hcl =>
      no_closed_walk_le_five hg6 (l := l.map eV) (by simp [hne]) (by simp [hlen]) hw
        (by rw [List.getLast_map (by simp [hne]), List.head_map (by simp [hne])]; exact hcl)
    fin_cases d
    · exact H.loopless (eV i) (by convert hadj using 2; change i = i + (0 : ZMod 11); ring)
    · exact hd_ne1 rfl
    · exact hd_ne2 rfl
    · -- `d = 3`: `i → i+3 → i+5 → i+7 → i+9 → i` (length 5!)
      exact hclose_walk [i, i+3, i+5, i+7, i+9] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (3 : ZMod 11) + 2 = 5 by decide] using h2 (i + 3),
         by simpa [add_assoc, show (5 : ZMod 11) + 2 = 7 by decide] using h2 (i + 5),
         by simpa [add_assoc, show (7 : ZMod 11) + 2 = 9 by decide] using h2 (i + 7), trivial⟩
        (by simpa [add_assoc, show (9 : ZMod 11) + 2 = 0 by decide] using h2 (i + 9))
    · -- `d = 4`: `i → i+4 → i+6 → i+8 → i+10 → i` (length 5!)
      exact hclose_walk [i, i+4, i+6, i+8, i+10] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (4 : ZMod 11) + 2 = 6 by decide] using h2 (i + 4),
         by simpa [add_assoc, show (6 : ZMod 11) + 2 = 8 by decide] using h2 (i + 6),
         by simpa [add_assoc, show (8 : ZMod 11) + 2 = 10 by decide] using h2 (i + 8), trivial⟩
        (by simpa [add_assoc, show (10 : ZMod 11) + 1 = 0 by decide] using h1 (i + 10))
    · -- `d = 5`: `i → i+5 → i+7 → i+9 → i` (length 4!)
      exact hclose_walk [i, i+5, i+7, i+9] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (5 : ZMod 11) + 2 = 7 by decide] using h2 (i + 5),
         by simpa [add_assoc, show (7 : ZMod 11) + 2 = 9 by decide] using h2 (i + 7), trivial⟩
        (by simpa [add_assoc, show (9 : ZMod 11) + 2 = 0 by decide] using h2 (i + 9))
    · -- `d = 6`: `i → i+6 → i+8 → i+10 → i` (length 4!)
      exact hclose_walk [i, i+6, i+8, i+10] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (6 : ZMod 11) + 2 = 8 by decide] using h2 (i + 6),
         by simpa [add_assoc, show (8 : ZMod 11) + 2 = 10 by decide] using h2 (i + 8), trivial⟩
        (by simpa [add_assoc, show (10 : ZMod 11) + 1 = 0 by decide] using h1 (i + 10))
    · -- `d = 7`: `i → i+7 → i+9 → i` (length 3!)
      exact hclose_walk [i, i+7, i+9] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (7 : ZMod 11) + 2 = 9 by decide] using h2 (i + 7), trivial⟩
        (by simpa [add_assoc, show (9 : ZMod 11) + 2 = 0 by decide] using h2 (i + 9))
    · -- `d = 8`: `i → i+8 → i+10 → i` (length 3!)
      exact hclose_walk [i, i+8, i+10] (by simp) (by simp)
        ⟨hadj,
         by simpa [add_assoc, show (8 : ZMod 11) + 2 = 10 by decide] using h2 (i + 8), trivial⟩
        (by simpa [add_assoc, show (10 : ZMod 11) + 1 = 0 by decide] using h1 (i + 10))
    · -- `d = 9`: `i → i+9 → i` (length 2!)
      exact hclose_walk [i, i+9] (by simp) (by simp) ⟨hadj, trivial⟩
        (by simpa [add_assoc, show (9 : ZMod 11) + 2 = 0 by decide] using h2 (i + 9))
    · -- `d = 10`: `i → i+10 → i` (length 2!)
      exact hclose_walk [i, i+10] (by simp) (by simp) ⟨hadj, trivial⟩
        (by simpa [add_assoc, show (10 : ZMod 11) + 1 = 0 by decide] using h1 (i + 10))
  -- Now dispatch all 5 shapes via `oneOrbit_shape{0..4}_cert`!
  rcases h5sh with ⟨a, hall, _⟩ | ⟨a, b, hab, hfa, hfb⟩ | ⟨a, b, hab, hfa, hfb⟩ |
      ⟨a, b, c, hab, hac, hltbc, hfa, hfb, hfc⟩ | ⟨a, b, c, hltab, hca, hcb, hfa, hfb, hfc⟩
  · -- Shape 0: `(a, a, a, a, a)`
    have haS : a ∈ Ssel := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hall 0⟩
    have hsum5 : 5 * a = -1 := by
      have := hsum_st
      rw [Finset.sum_congr rfl (fun k _ => hall k), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hn22 : n ≤ 22 := by
      refine hgreedy_n a a a a a 11 (by simp [haS]) (by linear_combination hsum5) ?_
      have hset : ({0, a, a + a, a + a + a, a + a + a + a, a + a + a + a + a} : Finset (ZMod n)) =
          {0, a, 2 * a, 3 * a, 4 * a, 5 * a} := by
        rw [show a + a + a + a + a = 5 * a by ring, show a + a + a + a = 4 * a by ring,
          show a + a + a = 3 * a by ring, show a + a = 2 * a by ring]
      rw [hset]; exact (diff_card_le_shape a a a).1
    have hcert0 := forallNat_eq_true.mp oneOrbit_shape0_cert (n - 6) (by omega)
    have hn_eq : n - 6 + 6 = n := by omega
    rw [hn_eq] at hcert0
    have hcert := forallNat_eq_true.mp hcert0 a.val (ZMod.val_lt a)
    have hs1 := hstep1 a haS
    have h5mod : (5 * a.val + 1) % n = 0 := by
      have hz : ((5 * a.val + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, hsum5, neg_add_cancel]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    simp only [hs1, Bool.not_true, h5mod, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, htwoPar1 a haS, Bool.false_or, Bool.or_eq_true] at hcert
    rcases hcert with h3sh | hsurv
    · exfalso
      exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1
        (fun i => by simpa using (hSsel_sel a haS i).1)
        (fun i => by simpa using (hSsel_sel a haS i).1)
        (fun i => by simpa using (hSsel_sel a haS i).1)
        (fun i => by simpa using (hSsel_sel a haS i).1)
        (fun i => by simpa using (hSsel_sel a haS i).1)
        (by simpa [show a.val + a.val + a.val + a.val + a.val = 5 * a.val by omega] using h5mod) h3sh
    · simp only [isOneOrbitSurvivor, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsurv
      rcases hsurv with ((((⟨⟨_, hn11⟩, ha2⟩ | ⟨⟨_, hn12⟩, ha7⟩) | ⟨⟨_, hn16⟩, ha3⟩) | ⟨⟨_, hn17⟩, ha10⟩) | ⟨⟨⟨h01, _⟩, _⟩, _⟩)
      · exact hfinish_n11 hn11 (by subst hn11; have : a = 2 := ZMod.val_injective 11 (by rw [ha2]; rfl); exact this ▸ haS)
      · exfalso; subst hn12
        have ha7' : a = 7 := ZMod.val_injective 12 (by rw [ha7]; rfl)
        have h7 : ∀ i : ZMod 12, H.adj (eV i) (eV (i + 7)) := fun i => by
          have := (hSsel_sel a haS i).1; rwa [ha7'] at this
        refine helim_circ_src 12 rfl [1, 7] (fun s hs i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl; exact h1 i; exact h7 i) ⟨[0,1,2,3,4,5], [6,7,8,9,10,11], ?_, ?_, ?_⟩ hsrc12
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 0, h1 1, h1 2, h1 3, h1 4, trivial⟩ (by simpa [show (5 : ZMod 12) + 7 = 0 by decide] using h7 5)
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 6, h1 7, h1 8, h1 9, h1 10, trivial⟩ (by simpa [show (11 : ZMod 12) + 7 = 6 by decide] using h7 11)
        · decide
      · exfalso; subst hn16
        have ha3' : a = 3 := ZMod.val_injective 16 (by rw [ha3]; rfl)
        have h3 : ∀ i : ZMod 16, H.adj (eV i) (eV (i + 3)) := fun i => by
          have := (hSsel_sel a haS i).1; rwa [ha3'] at this
        refine helim_circ_src 16 rfl [1, 3] (fun s hs i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl; exact h1 i; exact h3 i) ⟨[0,1,4,7,10,13], [2,3,6,9,12,15], ?_, ?_, ?_⟩ hsrc16
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 0, h3 1, h3 4, h3 7, h3 10, trivial⟩ (by simpa [show (13 : ZMod 16) + 3 = 0 by decide] using h3 13)
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 2, h3 3, h3 6, h3 9, h3 12, trivial⟩ (by simpa [show (15 : ZMod 16) + 3 = 2 by decide] using h3 15)
        · decide
      · exfalso; subst hn17
        have ha10' : a = 10 := ZMod.val_injective 17 (by rw [ha10]; rfl)
        have h10 : ∀ i : ZMod 17, H.adj (eV i) (eV (i + 10)) := fun i => by
          have := (hSsel_sel a haS i).1; rwa [ha10'] at this
        refine helim_circ_src 17 rfl [1, 10] (fun s hs i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl; exact h1 i; exact h10 i) ⟨[0,1,11,4,14,7], [2,3,13,6,16,9], ?_, ?_, ?_⟩ hsrc17
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 0, h10 1, h10 11, h10 4, h10 14, trivial⟩ (by simpa [show (7 : ZMod 17) + 10 = 0 by decide] using h10 7)
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 2, h10 3, h10 13, h10 6, h10 16, trivial⟩ (by simpa [show (9 : ZMod 17) + 10 = 2 by decide] using h10 9)
        · decide
      · exact Nat.noConfusion h01
  · -- Shape 1: `(a, a, a, a, b)`
    exfalso
    have haS : a ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = a).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hbS : b ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = b).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hsum5 : 4 * a + b = -1 := by
      have := sum_fin5_of_fibers2 st hab hfa hfb rfl
      rw [hsum_st] at this; simpa [nsmul_eq_mul] using this.symm
    have hn38 : n ≤ 38 := by
      refine hgreedy_n a a a a b 19 (by simp [haS, hbS]) (by linear_combination hsum5) ?_
      have hset : ({0, a, a + a, a + a + a, a + a + a + a, a + a + a + a + b} : Finset (ZMod n)) =
          {0, a, 2 * a, 3 * a, 4 * a, 4 * a + b} := by
        rw [show a + a + a + a = 4 * a by ring, show a + a + a = 3 * a by ring,
          show a + a = 2 * a by ring]
      rw [hset]; exact (diff_card_le_shape a b b).2.1
    have hcert0 := forallNat_eq_true.mp oneOrbit_shape1_cert (n - 6) (by omega)
    have hn_eq : n - 6 + 6 = n := by omega
    rw [hn_eq] at hcert0
    have hcert := forallNat_eq_true.mp hcert0 a.val (ZMod.val_lt a)
    have hb_eq : (n + n - 1 - (4 * a.val) % n) % n = b.val := by
      have hlt4 := Nat.mod_lt (4 * a.val) (by omega : 0 < n)
      have hz : ((n + n - 1 - (4 * a.val) % n : ℕ) : ZMod n) = (b.val : ZMod n) := by
        have hadd : ((n + n - 1 - (4 * a.val) % n : ℕ) : ZMod n) + ((4 * a.val) % n : ℕ) + 1 = 0 := by
          have hs : n + n - 1 - (4 * a.val) % n + (4 * a.val) % n + 1 = n + n := by omega
          rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_mod] at hadd
        have h4z : ((4 * a.val : ℕ) : ZMod n) = 4 * a := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [h4z] at hadd; rw [ZMod.natCast_zmod_val]; linear_combination hadd - hsum5
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (ZMod.val_lt b)] at hv
      exact hv
    have hne_ab : b.val ≠ a.val := fun h => hab (ZMod.val_injective n h.symm)
    have hs1a := hstep1 a haS; have hs1b := hstep1 b hbS; have hs2ab := hstep2 a haS b hbS
    simp only [hs1a, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb_eq, hs1b,
      beq_false_of_ne hne_ab, Bool.or_self, hs2ab, htwoPar2 a haS b hbS hab, Bool.false_or,
      Bool.or_eq_true] at hcert
    have hmod5 : (4 * a.val + b.val + 1) % n = 0 := by
      have hz : ((4 * a.val + b.val + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum5, neg_add_cancel]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    have hadj_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) := fun i => by simpa using (hSsel_sel a haS i).1
    have hadj_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) := fun i => by simpa using (hSsel_sel b hbS i).1
    rcases hcert with h3sh | hsurv
    · simp only [anyPermThreeShifts1, Bool.or_eq_true] at h3sh
      rcases h3sh with (((h | h) | h) | h) | h
      · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_a hadj_a hadj_b
          (by simpa [show a.val+a.val+a.val+a.val+b.val+1 = 4*a.val+b.val+1 by omega] using hmod5) h
      · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_a hadj_b hadj_a
          (by simpa [show a.val+a.val+a.val+b.val+a.val+1 = 4*a.val+b.val+1 by omega] using hmod5) h
      · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_b hadj_a hadj_a
          (by simpa [show a.val+a.val+b.val+a.val+a.val+1 = 4*a.val+b.val+1 by omega] using hmod5) h
      · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_b hadj_a hadj_a hadj_a
          (by simpa [show a.val+b.val+a.val+a.val+a.val+1 = 4*a.val+b.val+1 by omega] using hmod5) h
      · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_b hadj_a hadj_a hadj_a hadj_a
          (by simpa [show b.val+a.val+a.val+a.val+a.val+1 = 4*a.val+b.val+1 by omega] using hmod5) h
    · simp only [isOneOrbitSurvivor, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsurv
      rcases hsurv with ((((⟨⟨h10, _⟩, _⟩ | ⟨⟨h10, _⟩, _⟩) | ⟨⟨h10, _⟩, _⟩) | ⟨⟨h10, _⟩, _⟩) | ⟨⟨⟨_, hn19⟩, ha4⟩, hb2⟩)
      · exact Nat.noConfusion h10
      · exact Nat.noConfusion h10
      · exact Nat.noConfusion h10
      · exact Nat.noConfusion h10
      · subst hn19
        have ha4' : a = 4 := ZMod.val_injective 19 (by rw [ha4]; rfl)
        have hb2' : b = 2 := ZMod.val_injective 19 (by rw [hb2]; rfl)
        have h4 : ∀ i : ZMod 19, H.adj (eV i) (eV (i + 4)) := fun i => by
          have := (hSsel_sel a haS i).1; rwa [ha4'] at this
        have h2 : ∀ i : ZMod 19, H.adj (eV i) (eV (i + 2)) := fun i => by
          have := (hSsel_sel b hbS i).1; rwa [hb2'] at this
        refine helim_circ_src 19 rfl [1, 2, 4] (fun s hs i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl; exact h1 i; exact h2 i; exact h4 i)
          ⟨[0,1,3,7,11,15], [2,4,5,9,13,17], ?_, ?_, ?_⟩ hsrc19
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h1 0, h2 1, h4 3, h4 7, h4 11, trivial⟩ (by simpa [show (15 : ZMod 19) + 4 = 0 by decide] using h4 15)
        · exact isDirCycle_of_closed_walk_len6 hg6 rfl
            ⟨h2 2, h1 4, h4 5, h4 9, h4 13, trivial⟩ (by simpa [show (17 : ZMod 19) + 4 = 2 by decide] using h4 17)
        · decide
  · -- Shape 2: `(a, a, a, b, b)`
    exfalso
    have haS : a ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = a).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hbS : b ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = b).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hsum5 : 3 * a + 2 * b = -1 := by
      have := sum_fin5_of_fibers2 st hab hfa hfb rfl
      rw [hsum_st] at this; simpa [nsmul_eq_mul] using this.symm
    have hn46 : n ≤ 46 := by
      refine hgreedy_n a a a b b 23 (by simp [haS, hbS]) (by linear_combination hsum5) ?_
      have hset : ({0, a, a + a, a + a + a, a + a + a + b, a + a + a + b + b} : Finset (ZMod n)) =
          {0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + 2 * b} := by
        rw [show a + a + a + b + b = 3 * a + 2 * b by ring, show a + a + a = 3 * a by ring,
          show a + a = 2 * a by ring]
      rw [hset]; exact (diff_card_le_shape a b b).2.2.1
    have hcert0 := forallNat_eq_true.mp oneOrbit_shape2_cert (n - 6) (by omega)
    have hn_eq : n - 6 + 6 = n := by omega
    rw [hn_eq] at hcert0
    have ha_opts : a.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt a), hstep1 a haS⟩
    have hb_opts : b.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt b), hstep1 b hbS⟩
    have hcert := List.all_eq_true.mp (List.all_eq_true.mp hcert0 a.val ha_opts) b.val hb_opts
    have hne_ab : b.val ≠ a.val := fun h => hab (ZMod.val_injective n h.symm)
    have hmod5 : (3 * a.val + 2 * b.val + 1) % n = 0 := by
      have hz : ((3 * a.val + 2 * b.val + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum5, neg_add_cancel]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    simp only [beq_false_of_ne hne_ab, hmod5, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hstep2 a haS b hbS, Bool.not_true, htwoPar2 a haS b hbS hab, Bool.false_or] at hcert
    have hadj_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) := fun i => by simpa using (hSsel_sel a haS i).1
    have hadj_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) := fun i => by simpa using (hSsel_sel b hbS i).1
    simp only [anyPermThreeShifts2, Bool.or_eq_true] at hcert
    rcases hcert with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_a hadj_b hadj_b (by simpa [show a.val+a.val+a.val+b.val+b.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_b hadj_a hadj_b (by simpa [show a.val+a.val+b.val+a.val+b.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_a hadj_b hadj_b hadj_a (by simpa [show a.val+a.val+b.val+b.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_b hadj_a hadj_a hadj_b (by simpa [show a.val+b.val+a.val+a.val+b.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_b hadj_a hadj_b hadj_a (by simpa [show a.val+b.val+a.val+b.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_a hadj_b hadj_b hadj_a hadj_a (by simpa [show a.val+b.val+b.val+a.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_b hadj_a hadj_a hadj_a hadj_b (by simpa [show b.val+a.val+a.val+a.val+b.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_b hadj_a hadj_a hadj_b hadj_a (by simpa [show b.val+a.val+a.val+b.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_b hadj_a hadj_b hadj_a hadj_a (by simpa [show b.val+a.val+b.val+a.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
    · exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1 hadj_b hadj_b hadj_a hadj_a hadj_a (by simpa [show b.val+b.val+a.val+a.val+a.val+1=3*a.val+2*b.val+1 by omega] using hmod5) h
  · -- Shape 3: `(a, a, a, b, c)` with `b.val < c.val`
    exfalso
    have hbc : b ≠ c := fun h => by subst h; omega
    have haS : a ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = a).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hbS : b ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = b).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hcS : c ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = c).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hsum5 : 3 * a + b + c = -1 := by
      have := sum_fin5_of_fibers3 st hab hac hbc hfa hfb hfc rfl
      rw [hsum_st] at this; simpa [nsmul_eq_mul] using this.symm
    have hn50 : n ≤ 50 := by
      refine hgreedy_n a a a b c 25 (by simp [haS, hbS, hcS]) (by linear_combination hsum5) ?_
      have hset : ({0, a, a + a, a + a + a, a + a + a + b, a + a + a + b + c} : Finset (ZMod n)) =
          {0, a, 2 * a, 3 * a, 3 * a + b, 3 * a + b + c} := by
        rw [show a + a + a = 3 * a by ring, show a + a = 2 * a by ring]
      rw [hset]; exact (diff_card_le_shape a b c).2.2.2.1
    have hcert0 := forallNat_eq_true.mp oneOrbit_shape3_cert (n - 6) (by omega)
    have hn_eq : n - 6 + 6 = n := by omega
    rw [hn_eq] at hcert0
    have ha_opts : a.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt a), hstep1 a haS⟩
    have hb_opts : b.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt b), hstep1 b hbS⟩
    have hcert := List.all_eq_true.mp (List.all_eq_true.mp hcert0 a.val ha_opts) b.val hb_opts
    have hc_eq : (n + n - 1 - (3 * a.val + b.val) % n) % n = c.val := by
      have hlt := Nat.mod_lt (3 * a.val + b.val) (by omega : 0 < n)
      have hz : ((n + n - 1 - (3 * a.val + b.val) % n : ℕ) : ZMod n) = (c.val : ZMod n) := by
        have hadd : ((n + n - 1 - (3 * a.val + b.val) % n : ℕ) : ZMod n) +
            ((3 * a.val + b.val) % n : ℕ) + 1 = 0 := by
          have hs : n + n - 1 - (3 * a.val + b.val) % n + (3 * a.val + b.val) % n + 1 = n + n := by omega
          rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_mod] at hadd
        have h3z : ((3 * a.val + b.val : ℕ) : ZMod n) = 3 * a + b := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [h3z] at hadd; rw [ZMod.natCast_zmod_val]; linear_combination hadd - hsum5
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (ZMod.val_lt c)] at hv
      exact hv
    have hne_ab : b.val ≠ a.val := fun h => hab (ZMod.val_injective n h.symm)
    have hne_ac : c.val ≠ a.val := fun h => hac (ZMod.val_injective n h.symm)
    have hadj_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) := fun i => by simpa using (hSsel_sel a haS i).1
    have hadj_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) := fun i => by simpa using (hSsel_sel b hbS i).1
    have hadj_c : ∀ i : ZMod n, H.adj (eV i) (eV (i + (c.val : ZMod n))) := fun i => by simpa using (hSsel_sel c hcS i).1
    have hsel_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) ∧ eV (i + (a.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel a haS i
    have hsel_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) ∧ eV (i + (b.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel b hbS i
    have hsel_c : ∀ i : ZMod n, H.adj (eV i) (eV (i + (c.val : ZMod n))) ∧ eV (i + (c.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel c hcS i
    simp only [beq_false_of_ne hne_ab, hstep2 a haS b hbS, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hc_eq, show ¬ c.val ≤ b.val by omega, decide_false,
      beq_false_of_ne hne_ac, hstep1 c hcS, hstep2 a haS c hcS, hstep2 b hbS c hcS,
      ret5ThreeMix_false_of_circ hn6 hg6 eV h1 hadj_a hadj_b hadj_c,
      sel6ThreeMix_false_of_circ hg6 f hnoAW hno1 eV heW hsel_a hsel_b hsel_c,
      htwoPar3 a haS b hbS c hcS hab hac hbc, Bool.false_or] at hcert
    have hmod5 : (3 * a.val + b.val + c.val + 1) % n = 0 := by
      have hz : ((3 * a.val + b.val + c.val + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum5, neg_add_cancel]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    simp only [anyPermThreeShifts3, Bool.or_eq_true] at hcert
    rcases hcert with ((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
      exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by convert hmod5 using 2; omega) h
  · -- Shape 4: `(a, a, b, b, c)` with `a.val < b.val`
    exfalso
    have hab : a ≠ b := fun h => by subst h; omega
    have haS : a ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = a).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hbS : b ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = b).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hcS : c ∈ Ssel := by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 5 => st k = c).card)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
    have hsum5 : 2 * a + 2 * b + c = -1 := by
      have := sum_fin5_of_fibers3 st hab hca.symm hcb.symm hfa hfb hfc rfl
      rw [hsum_st] at this; simpa [nsmul_eq_mul] using this.symm
    have hn54 : n ≤ 54 := by
      refine hgreedy_n a a b b c 27 (by simp [haS, hbS, hcS]) (by linear_combination hsum5) ?_
      have hset : ({0, a, a + a, a + a + b, a + a + b + b, a + a + b + b + c} : Finset (ZMod n)) =
          {0, a, 2 * a, 2 * a + b, 2 * a + 2 * b, 2 * a + 2 * b + c} := by
        rw [show a + a + b + b = 2 * a + 2 * b by ring, show a + a = 2 * a by ring]
      rw [hset]; exact (diff_card_le_shape a b c).2.2.2.2
    have hcert0 := forallNat_eq_true.mp oneOrbit_shape4_cert (n - 6) (by omega)
    have hn_eq : n - 6 + 6 = n := by omega
    rw [hn_eq] at hcert0
    have ha_opts : a.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt a), hstep1 a haS⟩
    have hb_opts : b.val ∈ (List.range n).filter (step1Ok n) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt b), hstep1 b hbS⟩
    have hcert := List.all_eq_true.mp (List.all_eq_true.mp hcert0 a.val ha_opts) b.val hb_opts
    have hc_eq : (n + n - 1 - (2 * a.val + 2 * b.val) % n) % n = c.val := by
      have hlt := Nat.mod_lt (2 * a.val + 2 * b.val) (by omega : 0 < n)
      have hz : ((n + n - 1 - (2 * a.val + 2 * b.val) % n : ℕ) : ZMod n) = (c.val : ZMod n) := by
        have hadd : ((n + n - 1 - (2 * a.val + 2 * b.val) % n : ℕ) : ZMod n) +
            ((2 * a.val + 2 * b.val) % n : ℕ) + 1 = 0 := by
          have hs : n + n - 1 - (2 * a.val + 2 * b.val) % n + (2 * a.val + 2 * b.val) % n + 1 = n + n := by omega
          rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_mod] at hadd
        have h2z : ((2 * a.val + 2 * b.val : ℕ) : ZMod n) = 2 * a + 2 * b := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [h2z] at hadd; rw [ZMod.natCast_zmod_val]; linear_combination hadd - hsum5
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (ZMod.val_lt c)] at hv
      exact hv
    have hne_ca : c.val ≠ a.val := fun h => hca (ZMod.val_injective n h)
    have hne_cb : c.val ≠ b.val := fun h => hcb (ZMod.val_injective n h)
    have hadj_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) := fun i => by simpa using (hSsel_sel a haS i).1
    have hadj_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) := fun i => by simpa using (hSsel_sel b hbS i).1
    have hadj_c : ∀ i : ZMod n, H.adj (eV i) (eV (i + (c.val : ZMod n))) := fun i => by simpa using (hSsel_sel c hcS i).1
    have hsel_a : ∀ i : ZMod n, H.adj (eV i) (eV (i + (a.val : ZMod n))) ∧ eV (i + (a.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel a haS i
    have hsel_b : ∀ i : ZMod n, H.adj (eV i) (eV (i + (b.val : ZMod n))) ∧ eV (i + (b.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel b hbS i
    have hsel_c : ∀ i : ZMod n, H.adj (eV i) (eV (i + (c.val : ZMod n))) ∧ eV (i + (c.val : ZMod n)) ≠ f (eV i) :=
      fun i => by simpa using hSsel_sel c hcS i
    simp only [show ¬ b.val ≤ a.val by omega, decide_false, hstep2 a haS b hbS, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, hc_eq, beq_false_of_ne hne_ca,
      beq_false_of_ne hne_cb, hstep1 c hcS, hstep2 a haS c hcS, hstep2 b hbS c hcS,
      ret5ThreeMix_false_of_circ hn6 hg6 eV h1 hadj_a hadj_b hadj_c,
      sel6ThreeMix_false_of_circ hg6 f hnoAW hno1 eV heW hsel_a hsel_b hsel_c,
      htwoPar3 a haS b hbS c hcS hab hca.symm hcb.symm, Bool.false_or] at hcert
    have hmod5 : (2 * a.val + 2 * b.val + c.val + 1) % n = 0 := by
      have hz : ((2 * a.val + 2 * b.val + c.val + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum5, neg_add_cancel]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    simp only [anyPermThreeShifts4, Bool.or_eq_true] at hcert
    rcases hcert with ((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
      exact threeShiftsSeq_false hn6 hg6 hA hnoAW hCE.no_four_cycles eV heW h1
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by convert hmod5 using 2; omega) h

/-! ### 4.3: Complete 2-Orbit Elimination (`→ False`) -/

set_option maxHeartbeats 4000000 in
/-- Complete 2-orbit elimination: proves `False`! -/
private theorem two_orbit_elim {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hg6 : ∀ c : List (Fin N), IsDirCycle H c → 6 ≤ c.length)
    (f : Fin N → Fin N) (C : Fin N → List (Fin N))
    (hC_ind : ∀ y : Fin N, IsInducedDirCycle H (C y))
    (hC_len : ∀ y : Fin N, (C y).length = 6)
    (hC_uniq : ∀ y : Fin N, ∀ c : List (Fin N), IsDirCycle H c → (∀ x ∈ c, H.adj x y) →
      c.toFinset = (C y).toFinset)
    (hf_adj : ∀ x : Fin N, H.adj x (f x))
    (hf_nobypass : ∀ x w : Fin N, H.adj x w → ¬ H.adj w (f x))
    {A : List (Fin N)} (hA : IsDirCycle H A)
    (hno1 : ¬ ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0)
    {p : ℕ} [NeZero p] (_hp : 0 < p) (b : ZMod p → Fin N)
    (hb_step : ∀ i : ZMod p, H.adj (b (i + 1)) (b i) ∧ b i ≠ f (b (i + 1)))
    (hb_f : ∀ i : ZMod p, f (b i) = b (i + (5 : ZMod p)))
    (hnoAW : ∀ a ∈ A, ∀ w ∈ Finset.univ.image b, ¬ H.adj a w)
    {m₀ n₀ : ℕ} (hm₀6 : 6 ≤ m₀) (hn₀6 : 6 ≤ n₀)
    (eX₀ : ZMod m₀ ↪ Fin N) (eY₀ : ZMod n₀ ↪ Fin N)
    (heX₀W : ∀ x, eX₀ x ∈ Finset.univ.image b) (heY₀W : ∀ y, eY₀ y ∈ Finset.univ.image b)
    (hXY₀_disj : ∀ x y, eX₀ x ≠ eY₀ y)
    (hcov₀ : ∀ w ∈ Finset.univ.image b, (∃ x, eX₀ x = w) ∨ (∃ y, eY₀ y = w))
    (hfX₀ : ∀ x, f (eX₀ x) = eX₀ (x + 1)) (hfY₀ : ∀ y, f (eY₀ y) = eY₀ (y + 1)) : False := by
  set W : Finset (Fin N) := Finset.univ.image b
  have hW_ne : W.Nonempty := ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0)⟩
  have hW_prop : W ≠ Finset.univ := by
    intro hU
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA.1
    obtain ⟨q, hq, hqa⟩ := dicycle_has_pred hA ha
    exact hnoAW q hq a (show a ∈ W by rw [hU]; exact Finset.mem_univ a) hqa
  -- Determine the 5-letter orbit word on `Fin 5` via `k ↦ decide (∃ x, eX₀ x = b (k : ZMod p))`.
  let inX₀ : Fin N → Bool := fun v => decide (∃ x, eX₀ x = v)
  have hinX₀_f : ∀ i : ZMod p, inX₀ (b (i + 5)) = inX₀ (b i) := by
    intro i; rw [← hb_f i]
    simp only [inX₀, decide_eq_decide]
    constructor
    · rintro ⟨x, hx⟩
      rcases hcov₀ (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
      · exact ⟨x', hx'⟩
      · rw [← hy', hfY₀] at hx; exact False.elim (hXY₀_disj x (y' + 1) hx)
    · rintro ⟨x, hx⟩; exact ⟨x + 1, by rw [← hfX₀ x, hx]⟩
  have hinX₀_mod5 : ∀ k : ℕ, inX₀ (b (k : ZMod p)) = inX₀ (b ((k % 5 : ℕ) : ZMod p)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hlt : k < 5
      · rw [Nat.mod_eq_of_lt hlt]
      · have hstep : ((k : ℕ) : ZMod p) = (((k - 5 : ℕ) : ZMod p) + 5) := by
          have hk5 : k = (k - 5) + 5 := by omega
          rw [hk5]; push_cast; rfl
        rw [hstep, hinX₀_f, ih (k - 5) (by omega)]
        have hm : (k - 5) % 5 = k % 5 := by
          have : k = (k - 5) + 5 := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        rw [hm]
  have hw_t : ∃ k : Fin 5, inX₀ (b (k.1 : ZMod p)) = true := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heX₀W 0)
    refine ⟨⟨i.val % 5, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [← hinX₀_mod5 i.val, ZMod.natCast_zmod_val, hi]
    simp [inX₀]
  have hw_f : ∃ k : Fin 5, inX₀ (b (k.1 : ZMod p)) = false := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heY₀W 0)
    refine ⟨⟨i.val % 5, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [← hinX₀_mod5 i.val, ZMod.natCast_zmod_val, hi]
    simp only [inX₀, decide_eq_false_iff_not]
    rintro ⟨x, hx⟩; exact hXY₀_disj x 0 hx
  obtain ⟨flip, k₀, hword⟩ := five_bool_word_norm (fun k : Fin 5 => inX₀ (b (k.1 : ZMod p))) hw_t hw_f
  -- Helper theorem given normalized orbits `(m, n, eX, eY)` and window index `i₀` where
  -- `b (i₀ + 5) ∈ Y`, `b (i₀ + 4) ∈ X`, `b (i₀ + 3) ∈ X`, `b (i₀) ∈ Y` and `(b(i₀+2), b(i₀+1))`
  -- is `(X, X)` (Word 0), `(X, Y)` (Word 1), or `(Y, X)` (Word 2)!
  have helim_norm : ∀ (m n : ℕ) (hm6 : 6 ≤ m) (hn6 : 6 ≤ n)
      (eX : ZMod m ↪ Fin N) (eY : ZMod n ↪ Fin N)
      (heXW : ∀ x, eX x ∈ W) (heYW : ∀ y, eY y ∈ W)
      (hXY_disj : ∀ x y, eX x ≠ eY y)
      (hcov : ∀ w ∈ W, (∃ x, eX x = w) ∨ (∃ y, eY y = w))
      (hfX : ∀ x, f (eX x) = eX (x + 1)) (hfY : ∀ y, f (eY y) = eY (y + 1))
      (i₀ : ZMod p),
      (∃ x, eX x = b (i₀ + 4)) → (∃ x, eX x = b (i₀ + 3)) → (∃ y, eY y = b i₀) →
      ((∃ x, eX x = b (i₀ + 2)) ∧ (∃ x, eX x = b (i₀ + 1))) ∨
      ((∃ x, eX x = b (i₀ + 2)) ∧ (∃ y, eY y = b (i₀ + 1))) ∨
      ((∃ y, eY y = b (i₀ + 2)) ∧ (∃ x, eX x = b (i₀ + 1))) → False := by
    intro m n hm6 hn6 eX eY heXW heYW hXY_disj hcov hfX hfY i₀ hx4 hx3 hy0 hcase
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    -- Build the two `f`-orbit cycles `CX` and `CY`!
    let CX : List (Fin N) := (List.range m).map fun k : ℕ => eX (k : ZMod m)
    let CY : List (Fin N) := (List.range n).map fun k : ℕ => eY (k : ZMod n)
    have hCX_cyc : IsDirCycle H CX := by
      have hnd : CX.Nodup := by
        dsimp only [CX]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb heq
        have hv := congrArg ZMod.val (eX.injective heq)
        rwa [ZMod.val_natCast_of_lt (List.mem_range.mp ha), ZMod.val_natCast_of_lt (List.mem_range.mp hb)] at hv
      have hw : IsDirWalk H CX := isDirWalk_of_getElem_kr fun i hi => by
        simp only [CX, List.getElem_map, List.getElem_range]
        have := hf_adj (eX (i : ZMod m)); rw [hfX] at this; simpa [Nat.cast_add] using this
      have hne : CX ≠ [] := by intro h; have := congrArg List.length h; simp [CX] at this; omega
      have hcl : H.adj (CX.getLast hne) (CX.head hne) := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        simp only [CX, List.length_map, List.length_range, List.getElem_map, List.getElem_range, Nat.cast_zero]
        have := hf_adj (eX ((m - 1 : ℕ) : ZMod m)); rw [hfX] at this
        have h0 : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
          have hs : m - 1 + 1 = m := by omega
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, hs, ZMod.natCast_self]
        rwa [h0] at this
      exact ⟨hne, hnd, hw, hcl⟩
    have hCY_cyc : IsDirCycle H CY := by
      have hnd : CY.Nodup := by
        dsimp only [CY]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb heq
        have hv := congrArg ZMod.val (eY.injective heq)
        rwa [ZMod.val_natCast_of_lt (List.mem_range.mp ha), ZMod.val_natCast_of_lt (List.mem_range.mp hb)] at hv
      have hw : IsDirWalk H CY := isDirWalk_of_getElem_kr fun i hi => by
        simp only [CY, List.getElem_map, List.getElem_range]
        have := hf_adj (eY (i : ZMod n)); rw [hfY] at this; simpa [Nat.cast_add] using this
      have hne : CY ≠ [] := by intro h; have := congrArg List.length h; simp [CY] at this; omega
      have hcl : H.adj (CY.getLast hne) (CY.head hne) := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        simp only [CY, List.length_map, List.length_range, List.getElem_map, List.getElem_range, Nat.cast_zero]
        have := hf_adj (eY ((n - 1 : ℕ) : ZMod n)); rw [hfY] at this
        have h0 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
          have hs : n - 1 + 1 = n := by omega
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, hs, ZMod.natCast_self]
        rwa [h0] at this
      exact ⟨hne, hnd, hw, hcl⟩
    have hCX_W : ∀ v ∈ CX, v ∈ W := fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv; exact heXW _
    have hCY_W : ∀ v ∈ CY, v ∈ W := fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv; exact heYW _
    -- `f`-invariance of `b (i + 1) → b i`!
    have hf_iter_b : ∀ (t : ℕ) (j : ZMod p), f^[t] (b j) = b (j + (5 * t : ℕ)) := by
      intro t; induction t with
      | zero => intro j; simp
      | succ t ih => intro j; rw [Function.iterate_succ_apply', ih j, hb_f]; congr 1; push_cast; ring
    have hf_iter_X : ∀ (t : ℕ) (x : ZMod m), f^[t] (eX x) = eX (x + (t : ZMod m)) := by
      intro t; induction t with
      | zero => intro x; simp
      | succ t ih => intro x; rw [Function.iterate_succ_apply', ih x, hfX]; congr 1; push_cast; ring
    have hf_iter_Y : ∀ (t : ℕ) (y : ZMod n), f^[t] (eY y) = eY (y + (t : ZMod n)) := by
      intro t; induction t with
      | zero => intro y; simp
      | succ t ih => intro y; rw [Function.iterate_succ_apply', ih y, hfY]; congr 1; push_cast; ring
    -- `f`-invariance gives: any `b (j + 1) = eX x₁, b j = eX x₂` gives selected step `s = x₂ - x₁` on ALL of `X`!
    have hX_prop : ∀ (j : ZMod p) (x₁ x₂ : ZMod m), b (j + 1) = eX x₁ → b j = eX x₂ →
        ∀ x : ZMod m, H.adj (eX x) (eX (x + (x₂ - x₁))) ∧ eX (x + (x₂ - x₁)) ≠ f (eX x) := by
      intro j x₁ x₂ h1 h2 x
      let t : ℕ := (x - x₁).val
      have ht1 : x₁ + (t : ZMod m) = x := by dsimp [t]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have ht2 : x₂ + (t : ZMod m) = x + (x₂ - x₁) := by rw [← ht1]; ring
      have he1 : eX x = b (j + 1 + (5 * t : ℕ)) := by rw [← ht1, ← hf_iter_X, ← h1, hf_iter_b]
      have he2 : eX (x + (x₂ - x₁)) = b (j + (5 * t : ℕ)) := by rw [← ht2, ← hf_iter_X, ← h2, hf_iter_b]
      rw [he1, he2, show j + 1 + (5 * t : ℕ) = (j + (5 * t : ℕ)) + 1 by ring]
      exact hb_step (j + (5 * t : ℕ))
    have hY_prop : ∀ (j : ZMod p) (y₁ y₂ : ZMod n), b (j + 1) = eY y₁ → b j = eY y₂ →
        ∀ y : ZMod n, H.adj (eY y) (eY (y + (y₂ - y₁))) ∧ eY (y + (y₂ - y₁)) ≠ f (eY y) := by
      intro j y₁ y₂ h1 h2 y
      let t : ℕ := (y - y₁).val
      have ht1 : y₁ + (t : ZMod n) = y := by dsimp [t]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have ht2 : y₂ + (t : ZMod n) = y + (y₂ - y₁) := by rw [← ht1]; ring
      have he1 : eY y = b (j + 1 + (5 * t : ℕ)) := by rw [← ht1, ← hf_iter_Y, ← h1, hf_iter_b]
      have he2 : eY (y + (y₂ - y₁)) = b (j + (5 * t : ℕ)) := by rw [← ht2, ← hf_iter_Y, ← h2, hf_iter_b]
      rw [he1, he2, show j + 1 + (5 * t : ℕ) = (j + (5 * t : ℕ)) + 1 by ring]
      exact hb_step (j + (5 * t : ℕ))
    -- Uniqueness of internal selected step on `X` (`≤ 1`, by `bermond_thomassen_k2`) and `gcd(u, m) = 1`!
    have hX_uniq_step : ∀ (u₁ u₂ : ZMod m),
        (∀ x, H.adj (eX x) (eX (x + u₁)) ∧ eX (x + u₁) ≠ f (eX x)) →
        (∀ x, H.adj (eX x) (eX (x + u₂)) ∧ eX (x + u₂) ≠ f (eX x)) → u₁ = u₂ := by
      intro u₁ u₂ hu1 hu2
      by_contra hne
      let OX : Finset (Fin N) := Finset.univ.image eX
      have hOX_W : OX ⊆ W := fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact heXW x
      have hdeg3 : ∀ v : {w : Fin N // w ∈ OX}, 3 ≤ outDeg (H.induce OX) v := by
        intro v
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp v.2
        have h1ne1 : (1 : ZMod m) ≠ u₁ := fun h => (hu1 x).2 (by rw [← h, hfX])
        have h1ne2 : (1 : ZMod m) ≠ u₂ := fun h => (hu2 x).2 (by rw [← h, hfX])
        let T : Finset (ZMod m) := {1, u₁, u₂}
        have hT3 : T.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h1ne1, h1ne2]), Finset.card_pair hne]
        have hsub : T.image (fun s => (⟨eX (x + s), Finset.mem_image_of_mem eX (Finset.mem_univ _)⟩ :
            {w : Fin N // w ∈ OX})) ⊆
            Finset.univ.filter fun w : {w : Fin N // w ∈ OX} => (H.induce OX).adj v w := by
          intro w hw
          obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change H.adj v.1 (eX (x + s)); rw [← hx]
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
          rcases hsT with rfl | rfl | rfl
          · rw [← hfX x]; exact hf_adj (eX x)
          · exact (hu1 x).1
          · exact (hu2 x).1
        have hci : (T.image fun s => (⟨eX (x + s), Finset.mem_image_of_mem eX (Finset.mem_univ _)⟩ :
            {w : Fin N // w ∈ OX})).card = 3 := by
          rw [Finset.card_image_of_injective _ fun a b hab => add_left_cancel (eX.injective (congrArg Subtype.val hab)), hT3]
        have hle := Finset.card_le_card hsub; rw [hci] at hle; exact hle
      have : Nonempty {w : Fin N // w ∈ OX} := ⟨⟨eX 0, Finset.mem_image_of_mem eX (Finset.mem_univ 0)⟩⟩
      have h2X := bermond_thomassen_k2 (H.induce OX) hdeg3
      obtain ⟨C2, hC2_cyc, hC2_OX, hC2_disj⟩ := lift_hasDisjointDirCycles_from_induce h2X
      have hOX_disj_CY : ∀ v ∈ OX, v ∉ CY := fun v hvOX hvCY => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvOX
        obtain ⟨k, _, hk⟩ := List.mem_map.mp hvCY
        exact hXY_disj x (k : ZMod n) hk.symm
      exact hCE.no_four_cycles (four_cycles_of_three_in_W hA hnoAW
        (hC2_cyc 0) (hC2_cyc 1) hCY_cyc
        (fun v hv => hOX_W (hC2_OX 0 v hv)) (fun v hv => hOX_W (hC2_OX 1 v hv)) hCY_W
        (hC2_disj 0 1 (by decide))
        (fun v h1 h2 => hOX_disj_CY v (hC2_OX 0 v h1) h2)
        (fun v h1 h2 => hOX_disj_CY v (hC2_OX 1 v h1) h2))
    -- `gcd(u.val, m) = 1` for any internal selected step `u` on `X`!
    have hX_coprime : ∀ (u : ZMod m),
        (∀ x, H.adj (eX x) (eX (x + u)) ∧ eX (x + u) ≠ f (eX x)) → Nat.gcd u.val m = 1 := by
      intro u hu
      have hu_ne0 : u ≠ 0 := fun h0 => H.loopless (eX 0) (by simpa [h0] using (hu 0).1)
      have hu_pos : 0 < u.val := by
        by_contra h0; exact hu_ne0 (ZMod.val_injective m (by rw [ZMod.val_zero]; omega))
      set g := Nat.gcd u.val m
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hu_pos
      have hg_dvd_u : g ∣ u.val := Nat.gcd_dvd_left u.val m
      have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right u.val m
      by_contra hg1
      have hg2 : 2 ≤ g := by omega
      -- Cosets `0` and `1` of `⟨u⟩` inside `ZMod m` give 2 disjoint `+u`-cycles inside `X`!
      set L := m / g
      have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_m) hg_pos
      have hLg : L * g = m := Nat.div_mul_cancel hg_dvd_m
      have hLu_dvd : m ∣ L * u.val := by
        obtain ⟨q, hq⟩ := hg_dvd_u
        refine ⟨q, ?_⟩; rw [hq, ← hLg]; ring
      have hL_min : ∀ k : ℕ, 0 < k → k < L → ¬ (m ∣ k * u.val) := by
        intro k hk0 hkL hdvd
        obtain ⟨q, hq⟩ := hg_dvd_u
        have hcop : Nat.Coprime q L := by
          have hgq : Nat.gcd (g * q) (g * L) = g := by rw [← hq, Nat.mul_comm g L, hLg]
          rw [Nat.gcd_mul_left] at hgq
          have h1 : Nat.gcd q L = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgq)
          exact h1
        have hL_dvd : L ∣ k * q := by
          obtain ⟨r, hr⟩ := hdvd
          refine ⟨r, ?_⟩
          have h1 : g * (k * q) = g * (L * r) := by
            calc g * (k * q) = k * (g * q) := by ring
              _ = k * u.val := by rw [hq]
              _ = m * r := hr
              _ = (L * g) * r := by rw [hLg]
              _ = g * (L * r) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg_pos h1
        have hLk : L ∣ k := hcop.symm.dvd_of_dvd_mul_right hL_dvd
        have := Nat.le_of_dvd hk0 hLk; omega
      have hcoset_cyc : ∀ r : ℕ,
          let cy := (List.range L).map fun k : ℕ => eX ((r : ZMod m) + (k : ZMod m) * u)
          IsDirCycle H cy ∧ ∀ v ∈ cy, v ∈ W := by
        intro r cy
        have hne : cy ≠ [] := by intro h; have := congrArg List.length h; simp [cy] at this; omega
        have hnd : cy.Nodup := by
          dsimp only [cy]
          rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq
          have haL := List.mem_range.mp ha; have hbL := List.mem_range.mp hb
          have hzeq : (a : ZMod m) * u = (b : ZMod m) * u := add_left_cancel (eX.injective heq)
          by_contra hne_ab
          rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
          · have hsub : ((b - a : ℕ) : ZMod m) * u = 0 := by
              have : (b : ZMod m) = (a : ZMod m) + ((b - a : ℕ) : ZMod m) := by
                have hs : a + (b - a) = b := by omega
                rw [← Nat.cast_add, hs]
              rw [this, add_mul] at hzeq; linear_combination -hzeq
            have hcast : (((b - a) * u.val : ℕ) : ZMod m) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val]; exact hsub
            exact hL_min (b - a) (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
          · have hsub : ((a - b : ℕ) : ZMod m) * u = 0 := by
              have : (a : ZMod m) = (b : ZMod m) + ((a - b : ℕ) : ZMod m) := by
                have hs : b + (a - b) = a := by omega
                rw [← Nat.cast_add, hs]
              rw [this, add_mul] at hzeq; linear_combination hzeq
            have hcast : (((a - b) * u.val : ℕ) : ZMod m) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val]; exact hsub
            exact hL_min (a - b) (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
        have hw : IsDirWalk H cy := isDirWalk_of_getElem_kr fun i hi => by
          simp only [cy, List.getElem_map, List.getElem_range]
          have := (hu ((r : ZMod m) + (i : ZMod m) * u)).1
          convert this using 2; push_cast; ring
        have hcl : H.adj (cy.getLast hne) (cy.head hne) := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem]
          simp only [cy, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
            Nat.cast_zero, zero_mul, add_zero]
          have := (hu ((r : ZMod m) + ((L - 1 : ℕ) : ZMod m) * u)).1
          have hLu0 : (L : ZMod m) * u = 0 := by
            have hcast : ((L * u.val : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hLu_dvd
            push_cast at hcast; rwa [ZMod.natCast_zmod_val] at hcast
          have heq : (r : ZMod m) + ((L - 1 : ℕ) : ZMod m) * u + u = (r : ZMod m) := by
            have hL1 : ((L - 1 : ℕ) : ZMod m) + 1 = (L : ZMod m) := by
              have hs : L - 1 + 1 = L := by omega
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, hs]
            calc (r : ZMod m) + ((L - 1 : ℕ) : ZMod m) * u + u
                = (r : ZMod m) + (((L - 1 : ℕ) : ZMod m) + 1) * u := by ring
              _ = (r : ZMod m) + (L : ZMod m) * u := by rw [hL1]
              _ = (r : ZMod m) := by rw [hLu0, add_zero]
          rwa [heq] at this
        exact ⟨⟨hne, hnd, hw, hcl⟩, fun v hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact heXW _⟩
      have hdisj01 : ∀ v, v ∈ (List.range L).map (fun k : ℕ => eX (((0 : ℕ) : ZMod m) + (k : ZMod m) * u)) →
          v ∉ (List.range L).map (fun k : ℕ => eX (((1 : ℕ) : ZMod m) + (k : ZMod m) * u)) := by
        intro v hv0 hv1
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv0
        obtain ⟨b, _, hbe⟩ := List.mem_map.mp hv1
        have hz : (a : ZMod m) * u = 1 + (b : ZMod m) * u := by simpa using (eX.injective hbe).symm
        -- Reduce modulo `g` (since `g ∣ m` and `g ∣ u.val`, both sides give `0 ≡ 1 mod g`!)
        have : NeZero g := ⟨by omega⟩
        have hcast_g : ZMod.castHom hg_dvd_m (ZMod g) ((a : ZMod m) * u) =
            ZMod.castHom hg_dvd_m (ZMod g) (1 + (b : ZMod m) * u) := congrArg _ hz
        have hug : ZMod.castHom hg_dvd_m (ZMod g) u = 0 := by
          have : u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
          rw [this, map_natCast, ZMod.natCast_eq_zero_iff]; exact hg_dvd_u
        simp only [map_mul, map_add, map_one, hug, mul_zero, add_zero] at hcast_g
        have h10 : (1 : ZMod g) = 0 := hcast_g.symm
        have hv1 := congrArg ZMod.val h10
        rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv1
        omega
      have hdisj_Y : ∀ (r : ℕ) v, v ∈ (List.range L).map (fun k : ℕ => eX ((r : ZMod m) + (k : ZMod m) * u)) →
          v ∉ CY := fun r v hvX hvY => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hvX
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hvY
        exact hXY_disj _ _ hj.symm
      exact hCE.no_four_cycles (four_cycles_of_three_in_W hA hnoAW
        (hcoset_cyc 0).1 (hcoset_cyc 1).1 hCY_cyc
        (hcoset_cyc 0).2 (hcoset_cyc 1).2 hCY_W
        hdisj01 (hdisj_Y 0) (hdisj_Y 1))
    -- Same coprimality on `Y` (symmetric argument)!
    have hY_coprime : ∀ (v : ZMod n),
        (∀ y, H.adj (eY y) (eY (y + v)) ∧ eY (y + v) ≠ f (eY y)) → Nat.gcd v.val n = 1 := by
      intro v hv
      have hv_ne0 : v ≠ 0 := fun h0 => H.loopless (eY 0) (by simpa [h0] using (hv 0).1)
      have hv_pos : 0 < v.val := by
        by_contra h0; exact hv_ne0 (ZMod.val_injective n (by rw [ZMod.val_zero]; omega))
      set g := Nat.gcd v.val n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hv_pos
      have hg_dvd_v : g ∣ v.val := Nat.gcd_dvd_left v.val n
      have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right v.val n
      by_contra hg1
      have hg2 : 2 ≤ g := by omega
      set L := n / g
      have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_n) hg_pos
      have hLg : L * g = n := Nat.div_mul_cancel hg_dvd_n
      have hLv_dvd : n ∣ L * v.val := by
        obtain ⟨q, hq⟩ := hg_dvd_v; refine ⟨q, ?_⟩; rw [hq, ← hLg]; ring
      have hL_min : ∀ k : ℕ, 0 < k → k < L → ¬ (n ∣ k * v.val) := by
        intro k hk0 hkL hdvd
        obtain ⟨q, hq⟩ := hg_dvd_v
        have hcop : Nat.Coprime q L := by
          have hgq : Nat.gcd (g * q) (g * L) = g := by rw [← hq, Nat.mul_comm g L, hLg]
          rw [Nat.gcd_mul_left] at hgq
          exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgq)
        have hL_dvd : L ∣ k * q := by
          obtain ⟨r, hr⟩ := hdvd; refine ⟨r, ?_⟩
          exact Nat.eq_of_mul_eq_mul_left hg_pos (by
            calc g * (k * q) = k * (g * q) := by ring
              _ = k * v.val := by rw [hq]
              _ = n * r := hr
              _ = (L * g) * r := by rw [hLg]
              _ = g * (L * r) := by ring)
        have := Nat.le_of_dvd hk0 (hcop.symm.dvd_of_dvd_mul_right hL_dvd); omega
      have hcoset_cyc : ∀ r : ℕ,
          let cy := (List.range L).map fun k : ℕ => eY ((r : ZMod n) + (k : ZMod n) * v)
          IsDirCycle H cy ∧ ∀ w ∈ cy, w ∈ W := by
        intro r cy
        have hne : cy ≠ [] := by intro h; have := congrArg List.length h; simp [cy] at this; omega
        have hnd : cy.Nodup := by
          dsimp only [cy]
          rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb heq
          have haL := List.mem_range.mp ha; have hbL := List.mem_range.mp hb
          have hzeq : (a : ZMod n) * v = (b : ZMod n) * v := add_left_cancel (eY.injective heq)
          by_contra hne_ab
          rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
          · have hsub : ((b - a : ℕ) : ZMod n) * v = 0 := by
              have : (b : ZMod n) = (a : ZMod n) + ((b - a : ℕ) : ZMod n) := by
                have hs : a + (b - a) = b := by omega
                rw [← Nat.cast_add, hs]
              rw [this, add_mul] at hzeq; linear_combination -hzeq
            have hcast : (((b - a) * v.val : ℕ) : ZMod n) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val]; exact hsub
            exact hL_min (b - a) (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
          · have hsub : ((a - b : ℕ) : ZMod n) * v = 0 := by
              have : (a : ZMod n) = (b : ZMod n) + ((a - b : ℕ) : ZMod n) := by
                have hs : b + (a - b) = a := by omega
                rw [← Nat.cast_add, hs]
              rw [this, add_mul] at hzeq; linear_combination hzeq
            have hcast : (((a - b) * v.val : ℕ) : ZMod n) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val]; exact hsub
            exact hL_min (a - b) (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
        have hw : IsDirWalk H cy := isDirWalk_of_getElem_kr fun i hi => by
          simp only [cy, List.getElem_map, List.getElem_range]
          have := (hv ((r : ZMod n) + (i : ZMod n) * v)).1
          convert this using 2; push_cast; ring
        have hcl : H.adj (cy.getLast hne) (cy.head hne) := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem]
          simp only [cy, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
            Nat.cast_zero, zero_mul, add_zero]
          have := (hv ((r : ZMod n) + ((L - 1 : ℕ) : ZMod n) * v)).1
          have hLv0 : (L : ZMod n) * v = 0 := by
            have hcast : ((L * v.val : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hLv_dvd
            push_cast at hcast; rwa [ZMod.natCast_zmod_val] at hcast
          have heq : (r : ZMod n) + ((L - 1 : ℕ) : ZMod n) * v + v = (r : ZMod n) := by
            have hL1 : ((L - 1 : ℕ) : ZMod n) + 1 = (L : ZMod n) := by
              have hs : L - 1 + 1 = L := by omega
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, hs]
            calc (r : ZMod n) + ((L - 1 : ℕ) : ZMod n) * v + v
                = (r : ZMod n) + (((L - 1 : ℕ) : ZMod n) + 1) * v := by ring
              _ = (r : ZMod n) + (L : ZMod n) * v := by rw [hL1]
              _ = (r : ZMod n) := by rw [hLv0, add_zero]
          rwa [heq] at this
        exact ⟨⟨hne, hnd, hw, hcl⟩, fun w hw => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact heYW _⟩
      have hdisj01 : ∀ w, w ∈ (List.range L).map (fun k : ℕ => eY (((0 : ℕ) : ZMod n) + (k : ZMod n) * v)) →
          w ∉ (List.range L).map (fun k : ℕ => eY (((1 : ℕ) : ZMod n) + (k : ZMod n) * v)) := by
        intro w hw0 hw1
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw0
        obtain ⟨b, _, hbe⟩ := List.mem_map.mp hw1
        have hz : (a : ZMod n) * v = 1 + (b : ZMod n) * v := by simpa using (eY.injective hbe).symm
        have : NeZero g := ⟨by omega⟩
        have hcast_g := congrArg (ZMod.castHom hg_dvd_n (ZMod g)) hz
        have hvg : ZMod.castHom hg_dvd_n (ZMod g) v = 0 := by
          have : v = (v.val : ZMod n) := (ZMod.natCast_zmod_val v).symm
          rw [this, map_natCast, ZMod.natCast_eq_zero_iff]; exact hg_dvd_v
        simp only [map_mul, map_add, map_one, hvg, mul_zero, add_zero] at hcast_g
        have hv1 := congrArg ZMod.val hcast_g.symm
        rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv1; omega
      have hdisj_X : ∀ (r : ℕ) w, w ∈ (List.range L).map (fun k : ℕ => eY ((r : ZMod n) + (k : ZMod n) * v)) →
          w ∉ CX := fun r w hwY hwX => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hwY
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hwX
        exact hXY_disj _ _ hj
      exact hCE.no_four_cycles (four_cycles_of_three_in_W hA hnoAW
        (hcoset_cyc 0).1 (hcoset_cyc 1).1 hCX_cyc
        (hcoset_cyc 0).2 (hcoset_cyc 1).2 hCX_W
        hdisj01 (hdisj_X 0) (hdisj_X 1))
    -- Set `h = gcd(m, n)`, `a = m / h`, `b = n / h`!
    set h := Nat.gcd m n
    set a := m / h
    set b_mul := n / h
    have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left n (by omega)
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hh_pos
    have hb_pos : 0 < b_mul := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hh_pos
    have hm_eq : a * h = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
    have hn_eq : b_mul * h = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
    have hcop_ab : Nat.gcd a b_mul = 1 := by
      have h1 : Nat.gcd (a * h) (b_mul * h) = h := by rw [hm_eq, hn_eq]
      rw [Nat.gcd_mul_right] at h1
      exact Nat.eq_of_mul_eq_mul_right hh_pos (by simpa using h1)
    have : NeZero h := ⟨Nat.ne_of_gt hh_pos⟩
    have : NeZero (a * h) := ⟨by rw [hm_eq]; omega⟩
    have : NeZero (b_mul * h) := ⟨by rw [hn_eq]; omega⟩
    -- Prove crossing lifting directly for `m = a * h, n = b_mul * h`!
    have hXY_lift : ∀ (j : ZMod p) (x₀ : ZMod m) (y₀ : ZMod n),
        b (j + 1) = eX x₀ → b j = eY y₀ →
        ∀ (x : ZMod m) (y : ZMod n),
          (y.val + m - x.val) % h = (y₀.val + m - x₀.val) % h → H.adj (eX x) (eY y) := by
      intro j x₀ y₀ h1 h2 x y hmod
      have hcong : (h : ℤ) ∣ (((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ))) := by
        have h1z : (((y.val + m - x.val : ℕ) : ZMod h)) = (((y₀.val + m - x₀.val : ℕ) : ZMod h)) := by
          rw [← ZMod.natCast_mod (y.val + m - x.val) h, ← ZMod.natCast_mod (y₀.val + m - x₀.val) h, hmod]
        have hxlt := ZMod.val_lt x; have hx0lt := ZMod.val_lt x₀
        have hm0 : (m : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff m h).mpr (Nat.gcd_dvd_left m n)
        have h2z : ((y.val : ℤ) - (x.val : ℤ) : ZMod h) = ((y₀.val : ℤ) - (x₀.val : ℤ) : ZMod h) := by
          have ha1 : (((y.val + m - x.val : ℕ) : ZMod h)) + (x.val : ZMod h) = (y.val : ZMod h) := by
            have hs : y.val + m - x.val + x.val = y.val + m := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, hm0, add_zero]
          have ha2 : (((y₀.val + m - x₀.val : ℕ) : ZMod h)) + (x₀.val : ZMod h) = (y₀.val : ZMod h) := by
            have hs : y₀.val + m - x₀.val + x₀.val = y₀.val + m := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, hm0, add_zero]
          simp only [Int.cast_natCast]; linear_combination -ha1 + ha2 + h1z
        have hsub0 : ((((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)) : ℤ) : ZMod h) = 0 := by
          simp only [Int.cast_sub, Int.cast_natCast] at h2z ⊢; linear_combination h2z
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).mp hsub0
      obtain ⟨t, htx, hty⟩ := two_mod_lift x₀ x y₀ y hcong
      have he1 : eX x = b (j + 1 + (5 * t : ℕ)) := by rw [← htx, ← hf_iter_X, ← h1, hf_iter_b]
      have he2 : eY y = b (j + (5 * t : ℕ)) := by rw [← hty, ← hf_iter_Y, ← h2, hf_iter_b]
      rw [he1, he2, show j + 1 + (5 * t : ℕ) = (j + (5 * t : ℕ)) + 1 by ring]
      exact (hb_step (j + (5 * t : ℕ))).1
    have hYX_lift : ∀ (j : ZMod p) (y₀ : ZMod n) (x₀ : ZMod m),
        b (j + 1) = eY y₀ → b j = eX x₀ →
        ∀ (y : ZMod n) (x : ZMod m),
          (x.val + n - y.val) % h = (x₀.val + n - y₀.val) % h → H.adj (eY y) (eX x) := by
      intro j y₀ x₀ h1 h2 y x hmod
      have hcong : (h : ℤ) ∣ (((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ))) := by
        have h1z : (((x.val + n - y.val : ℕ) : ZMod h)) = (((x₀.val + n - y₀.val : ℕ) : ZMod h)) := by
          rw [← ZMod.natCast_mod (x.val + n - y.val) h, ← ZMod.natCast_mod (x₀.val + n - y₀.val) h, hmod]
        have hylt := ZMod.val_lt y; have hy0lt := ZMod.val_lt y₀
        have hn0 : (n : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff n h).mpr (Nat.gcd_dvd_right m n)
        have h2z : ((x.val : ℤ) - (y.val : ℤ) : ZMod h) = ((x₀.val : ℤ) - (y₀.val : ℤ) : ZMod h) := by
          have ha1 : (((x.val + n - y.val : ℕ) : ZMod h)) + (y.val : ZMod h) = (x.val : ZMod h) := by
            have hs : x.val + n - y.val + y.val = x.val + n := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, hn0, add_zero]
          have ha2 : (((x₀.val + n - y₀.val : ℕ) : ZMod h)) + (y₀.val : ZMod h) = (x₀.val : ZMod h) := by
            have hs : x₀.val + n - y₀.val + y₀.val = x₀.val + n := by omega
            rw [← Nat.cast_add, hs, Nat.cast_add, hn0, add_zero]
          simp only [Int.cast_natCast]; linear_combination -ha1 + ha2 + h1z
        have hsub0 : ((((y.val : ℤ) - (y₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)) : ℤ) : ZMod h) = 0 := by
          simp only [Int.cast_sub, Int.cast_natCast] at h2z ⊢; linear_combination -h2z
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).mp hsub0
      obtain ⟨t, htx, hty⟩ := two_mod_lift x₀ x y₀ y hcong
      have he1 : eY y = b (j + 1 + (5 * t : ℕ)) := by rw [← hty, ← hf_iter_Y, ← h1, hf_iter_b]
      have he2 : eX x = b (j + (5 * t : ℕ)) := by rw [← htx, ← hf_iter_X, ← h2, hf_iter_b]
      rw [he1, he2, show j + 1 + (5 * t : ℕ) = (j + (5 * t : ℕ)) + 1 by ring]
      exact (hb_step (j + (5 * t : ℕ))).1
    -- Extract the internal `X`-step `u` from `b (i₀ + 4) → b (i₀ + 3)`!
    obtain ⟨x4, hx4_eq⟩ := hx4
    obtain ⟨x3, hx3_eq⟩ := hx3
    obtain ⟨y0, hy0_eq⟩ := hy0
    have hy5_eq : eY (y0 + 1) = b (i₀ + 5) := by rw [← hfY y0, hy0_eq, hb_f]
    let u : ZMod m := x3 - x4
    have hu_sel : ∀ x : ZMod m, H.adj (eX x) (eX (x + u)) ∧ eX (x + u) ≠ f (eX x) :=
      hX_prop (i₀ + 3) x4 x3 (by rw [show i₀ + 3 + 1 = i₀ + 4 by ring]; exact hx4_eq.symm) hx3_eq.symm
    have hu_cop : Nat.gcd u.val m = 1 := hX_coprime u hu_sel
    have hu_ge2 : 2 ≤ u.val ∧ u.val < m := by
      have hlt := ZMod.val_lt u
      have h0 : u ≠ 0 := fun h0 => H.loopless (eX 0) (by simpa [h0] using (hu_sel 0).1)
      have h1ne : u ≠ 1 := fun h1' => (hu_sel 0).2 (by simp [h1', hfX 0])
      have hv0 : u.val ≠ 0 := fun h => h0 (ZMod.val_injective m (by simpa using h))
      have hv1 : u.val ≠ 1 := fun h => h1ne (ZMod.val_injective m (by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]; exact h))
      omega
    -- Common lifting elimination once we reach one of the 3 surviving quotient templates
    -- `(h, c, yx0) ∈ {(9, 2, 2), (11, 2, 4), (13, 3, 3)}` with `0 ∈ xy` and `yx0 ∈ yx`!
    have helim_lift_template :
        ∀ (c yx0 : ℕ) (eXs : ZMod (a * h) ↪ Fin N) (eYs : ZMod (b_mul * h) ↪ Fin N),
          (∀ x, eXs x ∈ W) → (∀ y, eYs y ∈ W) → (∀ x y, eXs x ≠ eYs y) →
          (∀ w ∈ W, (∃ x, eXs x = w) ∨ (∃ y, eYs y = w)) →
          (∀ x, f (eXs x) = eXs (x + 1)) → (∀ y, f (eYs y) = eYs (y + 1)) →
          (∀ x, H.adj (eXs x) (eXs (x + 1))) →
          (∀ x, H.adj (eXs x) (eXs (x + (u.val : ZMod (a * h)))) ∧
            eXs (x + (u.val : ZMod (a * h))) ≠ f (eXs x)) →
          (∀ y, H.adj (eYs y) (eYs (y + 1))) →
          (∀ x y, (y.val + a * h - x.val) % h = 0 → H.adj (eXs x) (eYs y)) →
          (∀ y x, (x.val + b_mul * h - y.val) % h = yx0 % h → H.adj (eYs y) (eXs x)) →
          u.val % h = c → isQuotSurvivor h c yx0 = true → False := by
      intro c yx0 eXs eYs heXsW heYsW hXYs_disj hcovs hfXs hfYs hXs1 hXsu hYs1 hXYs hYXs hu_c hqs
      -- First prove `a ≤ 6` and `b_mul ≤ 5` by out-degree `7`!
      have ha_le6 : a ≤ 6 := by
        -- `eYs 0` sends to `eYs 1` and to `eXs (yx0 + k*h)` for `k = 0..a-1` (`a + 1` distinct targets)!
        let T : Finset (Fin a) := Finset.univ
        let tgt : Fin a → Fin N := fun k => eXs ((yx0 % h + k.1 * h : ℕ) : ZMod (a * h))
        have htgt_inj : Function.Injective tgt := by
          intro k1 k2 heq
          have hv := congrArg ZMod.val (eXs.injective heq)
          have hlt1 : yx0 % h + k1.1 * h < a * h := by
            have := Nat.mod_lt yx0 hh_pos
            have h1 : (k1.1 + 1) * h ≤ a * h := Nat.mul_le_mul_right h k1.2
            linarith
          have hlt2 : yx0 % h + k2.1 * h < a * h := by
            have := Nat.mod_lt yx0 hh_pos
            have h2 : (k2.1 + 1) * h ≤ a * h := Nat.mul_le_mul_right h k2.2
            linarith
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          have hk : k1.1 * h = k2.1 * h := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hh_pos hk)
        have hsub : insert (eYs 1) (T.image tgt) ⊆ outNeighbors H (eYs 0) := by
          intro w hw
          rw [mem_outNeighbors_iff]
          rcases Finset.mem_insert.mp hw with rfl | himg
          · simpa using hYs1 0
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
            apply hYXs 0
            have hlt : yx0 % h + k.1 * h < a * h := by
              have := Nat.mod_lt yx0 hh_pos
              have h1 : (k.1 + 1) * h ≤ a * h := Nat.mul_le_mul_right h k.2
              linarith
            simp only [ZMod.val_zero, Nat.sub_zero, ZMod.val_natCast_of_lt hlt]
            have hsum_m : yx0 % h + k.1 * h + b_mul * h = yx0 % h + (k.1 + b_mul) * h := by ring
            rw [hsum_m, Nat.add_mul_mod_self_right, Nat.mod_mod]
        have hnot : eYs 1 ∉ T.image tgt := by
          intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm; exact hXYs_disj _ _ hk
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective T htgt_inj,
          Finset.card_univ, Fintype.card_fin] at hle
        have h7 : (outNeighbors H (eYs 0)).card = 7 := hCE.out_regular_seven (eYs 0)
        omega
      have hb_le5 : b_mul ≤ 5 := by
        -- `eXs 0` sends to `eXs 1`, `eXs u.val`, and `eYs (k*h)` for `k = 0..b_mul-1` (`b_mul + 2` targets)!
        let T : Finset (Fin b_mul) := Finset.univ
        let tgt : Fin b_mul → Fin N := fun k => eYs ((k.1 * h : ℕ) : ZMod (b_mul * h))
        have htgt_inj : Function.Injective tgt := by
          intro k1 k2 heq
          have hv := congrArg ZMod.val (eYs.injective heq)
          have hlt1 : k1.1 * h < b_mul * h := Nat.mul_lt_mul_of_pos_right k1.2 hh_pos
          have hlt2 : k2.1 * h < b_mul * h := Nat.mul_lt_mul_of_pos_right k2.2 hh_pos
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hh_pos hv)
        have hsub : insert (eXs 1) (insert (eXs (u.val : ZMod (a * h))) (T.image tgt)) ⊆
            outNeighbors H (eXs 0) := by
          intro w hw
          rw [mem_outNeighbors_iff]
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simpa using hXs1 0
          · rcases Finset.mem_insert.mp hw' with rfl | himg
            · simpa using (hXsu 0).1
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
              apply hXYs 0
              have hlt : k.1 * h < b_mul * h := Nat.mul_lt_mul_of_pos_right k.2 hh_pos
              simp only [ZMod.val_zero, Nat.sub_zero, ZMod.val_natCast_of_lt hlt]
              rw [Nat.add_mod, Nat.mul_mod_left, Nat.mul_mod_left]; simp
        have hne1u : eXs 1 ≠ eXs (u.val : ZMod (a * h)) := fun heq =>
          (hXsu 0).2 (by rw [zero_add, ← heq, hfXs 0, zero_add])
        have hnot1 : eXs 1 ∉ insert (eXs (u.val : ZMod (a * h))) (T.image tgt) := by
          simp only [Finset.mem_insert, not_or]; refine ⟨hne1u, fun hm => ?_⟩
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm; exact hXYs_disj _ _ hk.symm
        have hnotu : eXs (u.val : ZMod (a * h)) ∉ T.image tgt := by
          intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm; exact hXYs_disj _ _ hk.symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnotu,
          Finset.card_image_of_injective T htgt_inj, Finset.card_univ, Fintype.card_fin] at hle
        have h7 : (outNeighbors H (eXs 0)).card = 7 := hCE.out_regular_seven (eXs 0)
        omega
      -- Also `ret5One (a * h) u.val = false` and `(6 * u.val) % (a * h) ≠ 0`!
      have hr5 : ret5One (a * h) u.val = false :=
        ret5One_false_of_circ (by omega) hg6 eXs hXs1 (fun x => (hXsu x).1)
      have h6u : (6 * u.val) % (a * h) ≠ 0 := fun h0 =>
        no_circ_sel6_comb hg6 f hnoAW hno1 eXs heXsW hXsu hXsu hXsu (k1 := 6) (k2 := 0) (k3 := 0)
          rfl (by simpa using h0)
      -- Plug `(h, c, yx0)` + `(a, b_mul, u.val / h)` into `twoOrbit_lift_cert`!
      have hmem_tri : (h, c, yx0) ∈ [(9, 2, 2), (11, 2, 4), (13, 3, 3)] := by
        simp only [isQuotSurvivor, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hqs
        rcases hqs with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩ <;> simp [h1, h2, h3]
      have hyx_lt : yx0 < h := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_tri
        rcases hmem_tri with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
      have hcert1 := List.all_eq_true.mp twoOrbit_lift_cert (h, c, yx0) hmem_tri
      have hcert2 := forallNat_eq_true.mp hcert1 (a - 1) (by omega)
      have hcert3 := forallNat_eq_true.mp hcert2 (b_mul - 1) (by omega)
      have ha_eq : a - 1 + 1 = a := by omega
      have hb_eq : b_mul - 1 + 1 = b_mul := by omega
      rw [ha_eq, hb_eq] at hcert3
      have hgcd_ab : gcdFuel 10 a b_mul = 1 := by rw [gcdFuel_eq_gcd 10 a b_mul (by omega), hcop_ab]
      simp only [hgcd_ab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcert3
      let k := u.val / h
      have hk_lt : k < a := by
        have h1 : u.val < a * h := by rw [hm_eq]; exact hu_ge2.2
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
      have hu_decomp : k * h + c = u.val := by
        have := Nat.div_add_mod u.val h
        rw [hu_c, Nat.mul_comm] at this; exact this
      have hcert4 := forallNat_eq_true.mp hcert3 k hk_lt
      rw [hu_decomp] at hcert4
      have hm_le80 : a * h ≤ 80 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_tri
        rcases hmem_tri with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> rw [h1] <;> omega
      have hgcd_um : gcdFuel 80 u.val (a * h) = 1 := by
        rw [gcdFuel_eq_gcd 80 u.val (a * h) hm_le80, hm_eq, hu_cop]
      simp only [show ¬ u.val < 2 by omega, decide_false, hgcd_um, bne_self_eq_false,
        beq_false_of_ne h6u, hr5, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcert4
      by_cases h11 : h = 11 ∧ a = 1 ∧ b_mul = 1 ∧ u.val = 2
      · -- The SINGLE surviving 2-orbit skeleton `(11, 1, 1, 2, yx0 = 4)`: eliminate by `sourceCheckGraph_elim`!
        obtain ⟨hh11, ha1, hb1, hu2⟩ := h11
        have ha11 : a * h = 11 := by rw [ha1, hh11]
        have hb11 : b_mul * h = 11 := by rw [hb1, hh11]
        have hyx4 : yx0 = 4 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_tri
          rcases hmem_tri with ⟨h1, _⟩ | ⟨_, _, h4⟩ | ⟨h1, _⟩ <;> first | exact h4 | omega
        have hmod11X : ∀ t : ℕ, ((t % 11 : ℕ) : ZMod (a * h)) = (t : ZMod (a * h)) := fun t => by
          rw [show t % 11 = t % (a * h) by rw [ha11], ZMod.natCast_mod]
        have hmod11Y : ∀ t : ℕ, ((t % 11 : ℕ) : ZMod (b_mul * h)) = (t : ZMod (b_mul * h)) := fun t => by
          rw [show t % 11 = t % (b_mul * h) by rw [hb11], ZMod.natCast_mod]
        have hsrc_all := source_tests_cert
        simp only [checkAllSourceTests, Bool.and_eq_true] at hsrc_all
        obtain ⟨⟨_, hsrc22_0⟩, hsrc22_11⟩ := hsrc_all
        -- `W` already has 2 disjoint cycles (`CX` and `CY`)!
        obtain ⟨c1', hc1', hm1⟩ := restrict_dirCycle_to_induce (S := W) hCX_cyc hCX_W
        obtain ⟨c2', hc2', hm2⟩ := restrict_dirCycle_to_induce (S := W) hCY_cyc hCY_W
        have hW_two : HasDisjointDirCycles (H.induce W) 2 := by
          refine ⟨![c1', c2'], fun idx => by fin_cases idx; exact hc1'; exact hc2', ?_⟩
          intro i j hij v hvi hvj
          have hdj : ∀ z, z ∈ c1' → z ∉ c2' := fun z hz1 hz2 => by
            have h1m : z.1 ∈ CX := hm1 ▸ List.mem_map.mpr ⟨z, hz1, rfl⟩
            have h2m : z.1 ∈ CY := hm2 ▸ List.mem_map.mpr ⟨z, hz2, rfl⟩
            obtain ⟨x, _, hxe⟩ := List.mem_map.mp h1m
            obtain ⟨y, _, hye⟩ := List.mem_map.mp h2m
            exact hXY_disj x y (hxe.trans hye.symm)
          fin_cases i <;> fin_cases j <;> simp at hij
          · exact hdj v hvi hvj
          · exact hdj v hvj hvi
        -- Build bijection `φ : Fin 22 ≃ {v // v ∈ W}` sending `0..10` to `eXs` and `11..21` to `eYs`!
        let toW : Fin 22 → {v : Fin N // v ∈ W} := fun x =>
          if x.1 < 11 then ⟨eXs (x.1 : ZMod (a * h)), heXsW _⟩
          else ⟨eYs ((x.1 - 11 : ℕ) : ZMod (b_mul * h)), heYsW _⟩
        have htoW_bij : Function.Bijective toW := by
          refine ⟨fun x y hxy => ?_, fun ⟨w, hwW⟩ => ?_⟩
          · have hv := congrArg Subtype.val hxy
            dsimp only [toW] at hv
            split_ifs at hv with hx hy
            · have hval := congrArg ZMod.val (eXs.injective hv)
              rw [ZMod.val_natCast_of_lt (by rw [ha11]; omega),
                  ZMod.val_natCast_of_lt (by rw [ha11]; omega)] at hval
              exact Fin.ext hval
            · exact False.elim (hXYs_disj _ _ hv)
            · exact False.elim (hXYs_disj _ _ hv.symm)
            · have hval := congrArg ZMod.val (eYs.injective hv)
              rw [ZMod.val_natCast_of_lt (by rw [hb11]; omega),
                  ZMod.val_natCast_of_lt (by rw [hb11]; omega)] at hval
              exact Fin.ext (by omega)
          · rcases hcovs w hwW with ⟨x, rfl⟩ | ⟨y, rfl⟩
            · have hx11 : x.val < 11 := Nat.lt_of_lt_of_eq (ZMod.val_lt x) ha11
              refine ⟨⟨x.val, by omega⟩, Subtype.ext ?_⟩
              simp [toW, hx11]
            · have hy11 : y.val < 11 := Nat.lt_of_lt_of_eq (ZMod.val_lt y) hb11
              refine ⟨⟨11 + y.val, by omega⟩, Subtype.ext ?_⟩
              simp [toW, show ¬ (11 + y.val < 11) by omega]
        let φ : Fin 22 ≃ {v : Fin N // v ∈ W} := Equiv.ofBijective toW htoW_bij
        refine sourceCheckGraph_elim hCE.oriented hCE.arc_dominated hCE.strongly_connected hg6
          (fun h4 => hCE.no_four_cycles ((hasKDisjointDirCycles_iff_hasDisjointDirCycles H 4).mpr h4))
          f C hC_len hC_ind hC_uniq hf_nobypass hA hW_ne hW_prop hnoAW hW_two φ
          ring22Out ring22F
          (fun x hx z hz => by
            simp only [ring22Out] at hz; split_ifs at hz <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false] at hz;
                rcases hz with rfl | rfl | rfl <;> omega))
          (fun x hx => by simp only [ring22F]; split_ifs <;> omega)
          (fun x z hzx => by
            change H.adj (toW x).1 (toW z).1
            simp only [ring22Out] at hzx
            dsimp only [toW]
            by_cases hx11 : x.1 < 11
            · simp only [hx11, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hzx ⊢
              rcases hzx with h1 | h2 | h3
              · have hz11 : z.1 < 11 := by rw [h1]; omega
                simp only [hz11, ↓reduceIte]
                rw [h1, hmod11X, Nat.cast_add, Nat.cast_one]
                exact hXs1 (x.1 : ZMod (a * h))
              · have hz11 : z.1 < 11 := by rw [h2]; omega
                simp only [hz11, ↓reduceIte]
                rw [h2, hmod11X, Nat.cast_add]
                simpa [hu2] using (hXsu (x.1 : ZMod (a * h))).1
              · have hz11 : ¬ z.1 < 11 := by rw [h3]; omega
                simp only [hz11, ↓reduceIte]
                rw [h3, show 11 + x.1 - 11 = x.1 by omega]
                apply hXYs
                rw [ZMod.val_natCast_of_lt (by rw [hb11]; omega),
                    ZMod.val_natCast_of_lt (by rw [ha11]; omega), ha11, hh11]
                have hs : x.1 + 11 - x.1 = 11 := by omega
                rw [hs]
            · simp only [hx11, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hzx ⊢
              rcases hzx with h1 | h2
              · have hz11 : ¬ z.1 < 11 := by rw [h1]; omega
                simp only [hz11, ↓reduceIte]
                rw [h1, show 11 + (x.1 - 11 + 1) % 11 - 11 = (x.1 - 11 + 1) % 11 by omega,
                  hmod11Y, Nat.cast_add, Nat.cast_one]
                exact hYs1 ((x.1 - 11 : ℕ) : ZMod (b_mul * h))
              · have hz11 : z.1 < 11 := by rw [h2]; omega
                simp only [hz11, ↓reduceIte]
                rw [h2]
                apply hYXs
                rw [ZMod.val_natCast_of_lt (by rw [ha11]; omega),
                    ZMod.val_natCast_of_lt (by rw [hb11]; omega), hb11, hh11, hyx4]
                have hj : x.1 - 11 < 11 := by omega
                omega)
          (fun x => by
            change f (toW x).1 = (toW ⟨ring22F x.1, _⟩).1
            dsimp only [toW, ring22F]
            by_cases hx11 : x.1 < 11
            · simp only [hx11, ↓reduceIte, show (x.1 + 1) % 11 < 11 by omega, hfXs]
              congr 1; rw [hmod11X, Nat.cast_add, Nat.cast_one]
            · simp only [hx11, ↓reduceIte, show ¬ (11 + (x.1 - 11 + 1) % 11 < 11) by omega,
                show 11 + (x.1 - 11 + 1) % 11 - 11 = (x.1 - 11 + 1) % 11 by omega, hfYs]
              congr 1; rw [hmod11Y, Nat.cast_add, Nat.cast_one]) ?_
        -- Simultaneous orbit shift by `-s mod 11` sends `w` to `0` (if `w < 11`) or `11` (if `w ≥ 11`)!
        intro w
        let s : ℕ := if w.1 < 11 then w.1 else w.1 - 11
        have hs11 : s < 11 := by dsimp [s]; split_ifs <;> omega
        let shift22 : ℕ → ℕ → ℕ := fun sh x =>
          if x < 11 then (x + sh) % 11 else 11 + (x - 11 + sh) % 11
        have hsh_lt : ∀ sh x, x < 22 → shift22 sh x < 22 := fun sh x _ => by
          dsimp [shift22]; split_ifs <;> omega
        let ψ : Equiv.Perm (Fin 22) :=
          { toFun := fun x => ⟨shift22 (11 - s) x.1, hsh_lt _ _ x.2⟩
            invFun := fun y => ⟨shift22 s y.1, hsh_lt _ _ y.2⟩
            left_inv := fun x => Fin.ext (by
              dsimp only [shift22]; split_ifs with hx <;> omega)
            right_inv := fun y => Fin.ext (by
              dsimp only [shift22]; split_ifs with hy <;> omega) }
        have hψ_f : ∀ x : Fin 22, ring22F (ψ x).1 = (ψ ⟨ring22F x.1, by simp only [ring22F]; split_ifs <;> omega⟩).1 := by
          intro x; dsimp only [ψ, Equiv.coe_fn_mk, shift22, ring22F]
          by_cases hx : x.1 < 11
          · simp only [hx, ↓reduceIte, show (x.1 + (11 - s)) % 11 < 11 by omega,
              show (x.1 + 1) % 11 < 11 by omega]; omega
          · simp only [hx, ↓reduceIte, show ¬ (11 + (x.1 - 11 + (11 - s)) % 11 < 11) by omega,
              show ¬ (11 + (x.1 - 11 + 1) % 11 < 11) by omega]; omega
        have hψ_out : ∀ x z : Fin 22, z.1 ∈ ring22Out x.1 ↔ (ψ z).1 ∈ ring22Out (ψ x).1 := by
          intro x z
          have hsh_iff : ∀ (r t : ℕ), r < 11 → t < 11 →
              ∀ d, (r + d) % 11 = t ↔ ((r + (11 - s)) % 11 + d) % 11 = (t + (11 - s)) % 11 := by
            intro r t hr ht d; omega
          dsimp only [ψ, Equiv.coe_fn_mk, shift22, ring22Out]
          by_cases hx : x.1 < 11 <;> by_cases hz : z.1 < 11
          · simp only [hx, hz, ↓reduceIte, show (x.1 + (11 - s)) % 11 < 11 by omega,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (h | h | h)
              · exact Or.inl ((hsh_iff x.1 z.1 hx hz 1).mp h.symm).symm
              · exact Or.inr (Or.inl ((hsh_iff x.1 z.1 hx hz 2).mp h.symm).symm)
              · omega
            · rintro (h | h | h)
              · exact Or.inl ((hsh_iff x.1 z.1 hx hz 1).mpr h.symm).symm
              · exact Or.inr (Or.inl ((hsh_iff x.1 z.1 hx hz 2).mpr h.symm).symm)
              · omega
          · simp only [hx, hz, ↓reduceIte, show (x.1 + (11 - s)) % 11 < 11 by omega,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (h | h | h) <;> omega
            · rintro (h | h | h) <;> omega
          · simp only [hx, hz, ↓reduceIte, show ¬ (11 + (x.1 - 11 + (11 - s)) % 11 < 11) by omega,
              show 11 + (x.1 - 11 + (11 - s)) % 11 - 11 = (x.1 - 11 + (11 - s)) % 11 by omega,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (h | h) <;> omega
            · rintro (h | h) <;> omega
          · simp only [hx, hz, ↓reduceIte, show ¬ (11 + (x.1 - 11 + (11 - s)) % 11 < 11) by omega,
              show 11 + (x.1 - 11 + (11 - s)) % 11 - 11 = (x.1 - 11 + (11 - s)) % 11 by omega,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (h | h) <;> omega
            · rintro (h | h) <;> omega
        by_cases hw11 : w.1 < 11
        · refine ⟨⟨0, by omega⟩, ψ, Fin.ext (by simp [ψ, shift22, s, hw11]; omega),
            hψ_out, hψ_f, hsrc22_0⟩
        · refine ⟨⟨11, by omega⟩, ψ, Fin.ext (by simp [ψ, shift22, s, hw11]),
            hψ_out, hψ_f, hsrc22_11⟩
      · -- Otherwise `hasLWit h a b_mul u.val yx0 = true`, giving 3 disjoint lifted 6-cycles!
        have hnot11 : (h == 11 && a == 1 && b_mul == 1 && u.val == 2) = false := by
          cases hcond : (h == 11 && a == 1 && b_mul == 1 && u.val == 2)
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact (h11 ⟨hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2⟩).elim
        simp only [hnot11, Bool.false_eq_true, ↓reduceIte, hasLWit, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hcert4
        obtain ⟨r, _, ⟨⟨⟨_, _⟩, _⟩, h3cyc⟩⟩ := hcert4
        exact isThreeDisjSixCycles_liftAdj_false hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj hXs1 (fun x => (hXsu x).1) hYs1 hXYs hYXs hyx_lt h3cyc
    -- Helper: prove `5 ≤ h` given ANY `X → Y` offset `0` and ANY `Y → X` offset `yx0`!
    have h5_of_cross : ∀ (eXs : ZMod (a * h) ↪ Fin N) (eYs : ZMod (b_mul * h) ↪ Fin N)
        (hXs1 : ∀ x, H.adj (eXs x) (eXs (x + 1)))
        (hXsu : ∀ x, H.adj (eXs x) (eXs (x + (u.val : ZMod (a * h)))))
        (hXY0 : ∀ x y, (y.val + a * h - x.val) % h = 0 → H.adj (eXs x) (eYs y))
        (yx0 : ℕ) (hYX0 : ∀ y x, (x.val + b_mul * h - y.val) % h = yx0 % h → H.adj (eYs y) (eXs x)),
        5 ≤ h := by
      intro eXs eYs hXs1 hXsu hXY0 yx0 hYX0
      by_contra hlt5
      let r0 : ℕ := (h - yx0 % h) % h
      have hr0_lt : r0 < h := Nat.mod_lt _ hh_pos
      have hsum0 : (r0 + 0 * (u.val % h) + 0 * (u.val % h) + ([(0, yx0)].map fun q => q.1 + q.2).sum) % h = 0 := by
        simp only [zero_mul, add_zero, List.map_singleton, List.sum_singleton, zero_add]
        have hlt_y := Nat.mod_lt yx0 hh_pos
        dsimp only [r0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hy0 : yx0 % h = 0
        · rw [hy0, Nat.sub_zero, Nat.add_mod, Nat.mod_self, hy0]; simp
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : h - yx0 % h < h),
              show h - yx0 % h + yx0 % h = h by omega, Nat.mod_self]
      obtain ⟨l, hneL, hlenL, hw, hcl, _, _⟩ :=
        two_orbit_mixed_closed_walk (d := 0) (v := 0) hh_pos ha_pos hb_pos eXs eYs rfl (fun h => (h rfl).elim)
          hXs1 hXsu (fun h => (h rfl).elim) (xy := [0]) (yx := [yx0])
          (fun r hr x y hm => by
            simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
          (fun r hr y x hm => by
            simp only [List.mem_singleton] at hr; subst hr; exact hYX0 y x hm)
          r0 0 0 [(0, yx0)] (List.cons_ne_nil _ _) (by simp) (by simpa using hsum0)
      exact no_closed_walk_le_five hg6 hneL (by simp at hlenL; omega) hw hcl
    -- Re-center helper: given shifts `(sx : ZMod m, sy : ZMod n)`, construct `eXs : ZMod (a*h) ↪ Fin N`
    -- and `eYs : ZMod (b_mul*h) ↪ Fin N` satisfying ALL properties!
    have hmk_shifted : ∀ (sx : ZMod m) (sy : ZMod n),
        ∃ (eXs : ZMod (a * h) ↪ Fin N) (eYs : ZMod (b_mul * h) ↪ Fin N),
          (∀ x : ZMod (a * h), eXs x = eX (sx + (x.val : ZMod m))) ∧
          (∀ y : ZMod (b_mul * h), eYs y = eY (sy + (y.val : ZMod n))) ∧
          (∀ x, eXs x ∈ W) ∧ (∀ y, eYs y ∈ W) ∧ (∀ x y, eXs x ≠ eYs y) ∧
          (∀ w ∈ W, (∃ x, eXs x = w) ∨ (∃ y, eYs y = w)) ∧
          (∀ x, f (eXs x) = eXs (x + 1)) ∧ (∀ y, f (eYs y) = eYs (y + 1)) ∧
          (∀ x, H.adj (eXs x) (eXs (x + 1))) ∧
          (∀ x, H.adj (eXs x) (eXs (x + (u.val : ZMod (a * h)))) ∧
            eXs (x + (u.val : ZMod (a * h))) ≠ f (eXs x)) ∧
          (∀ y, H.adj (eYs y) (eYs (y + 1))) := by
      intro sx sy
      let eXs : ZMod (a * h) ↪ Fin N :=
        ⟨fun x => eX (sx + (x.val : ZMod m)), fun x₁ x₂ h12 => by
          have hz := add_left_cancel (eX.injective h12)
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (hm_eq ▸ ZMod.val_lt x₁),
              ZMod.val_natCast_of_lt (hm_eq ▸ ZMod.val_lt x₂)] at hv
          exact ZMod.val_injective (a * h) hv⟩
      let eYs : ZMod (b_mul * h) ↪ Fin N :=
        ⟨fun y => eY (sy + (y.val : ZMod n)), fun y₁ y₂ h12 => by
          have hz := add_left_cancel (eY.injective h12)
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (hn_eq ▸ ZMod.val_lt y₁),
              ZMod.val_natCast_of_lt (hn_eq ▸ ZMod.val_lt y₂)] at hv
          exact ZMod.val_injective (b_mul * h) hv⟩
      have hcast_add_X : ∀ (x : ZMod (a * h)) (t : ℕ),
          ((x + (t : ZMod (a * h))).val : ZMod m) = (x.val : ZMod m) + (t : ZMod m) := fun x t => by
        have h1 : (x + (t : ZMod (a * h))).val = (x.val + t) % (a * h) := by
          rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [h1, show (x.val + t) % (a * h) = (x.val + t) % m from congrArg ((x.val + t) % ·) hm_eq,
          ZMod.natCast_mod, Nat.cast_add]
      have hcast_add_Y : ∀ (y : ZMod (b_mul * h)) (t : ℕ),
          ((y + (t : ZMod (b_mul * h))).val : ZMod n) = (y.val : ZMod n) + (t : ZMod n) := fun y t => by
        have h1 : (y + (t : ZMod (b_mul * h))).val = (y.val + t) % (b_mul * h) := by
          rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [h1, show (y.val + t) % (b_mul * h) = (y.val + t) % n from congrArg ((y.val + t) % ·) hn_eq,
          ZMod.natCast_mod, Nat.cast_add]
      refine ⟨eXs, eYs, fun _ => rfl, fun _ => rfl, fun _ => heXW _, fun _ => heYW _,
        fun _ _ => hXY_disj _ _, fun w hw => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hcov w hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · left; refine ⟨((x - sx).val : ZMod (a * h)), ?_⟩
          change eX (sx + (((x - sx).val : ZMod (a * h)).val : ZMod m)) = eX x
          rw [ZMod.val_natCast_of_lt (by rw [hm_eq]; exact ZMod.val_lt (x - sx)), ZMod.natCast_zmod_val, add_sub_cancel]
        · right; refine ⟨((y - sy).val : ZMod (b_mul * h)), ?_⟩
          change eY (sy + (((y - sy).val : ZMod (b_mul * h)).val : ZMod n)) = eY y
          rw [ZMod.val_natCast_of_lt (by rw [hn_eq]; exact ZMod.val_lt (y - sy)), ZMod.natCast_zmod_val, add_sub_cancel]
      · intro x
        change f (eX (sx + (x.val : ZMod m))) = eX (sx + ((x + 1).val : ZMod m))
        rw [hfX, add_assoc]
        have := hcast_add_X x 1; simpa using congrArg (fun z => eX (sx + z)) this.symm
      · intro y
        change f (eY (sy + (y.val : ZMod n))) = eY (sy + ((y + 1).val : ZMod n))
        rw [hfY, add_assoc]
        have := hcast_add_Y y 1; simpa using congrArg (fun z => eY (sy + z)) this.symm
      · intro x
        have hf1 : f (eXs x) = eXs (x + 1) := by
          change f (eX (sx + (x.val : ZMod m))) = eX (sx + ((x + 1).val : ZMod m))
          rw [hfX, add_assoc]
          have := hcast_add_X x 1; simpa using congrArg (fun z => eX (sx + z)) this.symm
        rw [← hf1]; exact hf_adj _
      · intro x
        have hstep : eXs (x + (u.val : ZMod (a * h))) = eX (sx + (x.val : ZMod m) + u) := by
          change eX (sx + ((x + (u.val : ZMod (a * h))).val : ZMod m)) = eX (sx + (x.val : ZMod m) + u)
          rw [hcast_add_X x u.val, ZMod.natCast_zmod_val, add_assoc]
        have hf1 : f (eXs x) = f (eX (sx + (x.val : ZMod m))) := rfl
        rw [hstep, hf1]; exact hu_sel (sx + (x.val : ZMod m))
      · intro y
        have hf1 : f (eYs y) = eYs (y + 1) := by
          change f (eY (sy + (y.val : ZMod n))) = eY (sy + ((y + 1).val : ZMod n))
          rw [hfY, add_assoc]
          have := hcast_add_Y y 1; simpa using congrArg (fun z => eY (sy + z)) this.symm
        rw [← hf1]; exact hf_adj _
    -- Now dispatch the 3 orbit words: Word 0 (`XXXXY`), Word 1 (`XXXYY`), Word 2 (`XXYXY`)!
    have hcop_ch : Nat.gcd (u.val % h) h = 1 := by
      have hdvd : Nat.gcd (u.val % h) h ∣ Nat.gcd u.val m := by
        rw [← Nat.gcd_rec h u.val, Nat.gcd_comm]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left u.val h) ((Nat.gcd_dvd_right u.val h).trans (Nat.gcd_dvd_left m n))
      rw [hu_cop] at hdvd; exact Nat.dvd_one.mp hdvd
    set c := u.val % h
    have hc_lt : c < h := Nat.mod_lt u.val hh_pos
    rcases hcase with ⟨⟨x2, hx2_eq⟩, ⟨x1, hx1_eq⟩⟩ | ⟨⟨x2, hx2_eq⟩, ⟨y1, hy1_eq⟩⟩ | ⟨⟨y2, hy2_eq⟩, ⟨x1, hx1_eq⟩⟩
    · -- **WORD 0 (`XXXXY`):** `b(i₀+5) = eY(y0+1)`, `b(i₀+4) = eX x4`, `b(i₀+3) = eX x3`,
      -- `b(i₀+2) = eX x2`, `b(i₀+1) = eX x1`, `b(i₀) = eY y0`.
      -- Internal `X`-steps `x4 → x3 → x2 → x1` are all `+u` by `hX_uniq_step`!
      have hx2_u : x2 - x3 = u := hX_uniq_step (x2 - x3) u
        (hX_prop (i₀ + 2) x3 x2 (by rw [show i₀ + 2 + 1 = i₀ + 3 by ring]; exact hx3_eq.symm) hx2_eq.symm) hu_sel
      have hx1_u : x1 - x2 = u := hX_uniq_step (x1 - x2) u
        (hX_prop (i₀ + 1) x2 x1 (by rw [show i₀ + 1 + 1 = i₀ + 2 by ring]; exact hx2_eq.symm) hx1_eq.symm) hu_sel
      have hx1_val : x1 = x4 + 3 * u := by
        have h1 : x3 = x4 + u := by dsimp [u]; ring
        have h2 : x2 = x3 + u := by linear_combination hx2_u
        have h3 : x1 = x2 + u := by linear_combination hx1_u
        rw [h3, h2, h1]; ring
      -- Shift `X` by `sx = x4` (so `x4 ↦ 0, x1 ↦ 3u`), shift `Y` by `sy = y0 - (3*u).val` (so `x1 → y0` has offset `0 mod h`)!
      let sx : ZMod m := x4
      let sy : ZMod n := y0 - ((3 * u.val : ℕ) : ZMod n)
      obtain ⟨eXs, eYs, heXs_eq, heYs_eq, heXsW, heYsW, hXYs_disj, hcovs, hfXs, hfYs, hXs1, hXsu, hYs1⟩ :=
        hmk_shifted sx sy
      -- Crossing `X → Y`: `b(i₀+1) = eX (sx + 3u)` → `b(i₀) = eY y0 = eY (sy + 3u)` has offset `0 mod h`!
      have hXY0 : ∀ (x : ZMod (a * h)) (y : ZMod (b_mul * h)),
          (y.val + a * h - x.val) % h = 0 → H.adj (eXs x) (eYs y) := by
        intro x y hm
        rw [heXs_eq, heYs_eq]
        apply hXY_lift i₀ x1 y0 (by rw [show i₀ + 1 = i₀ + 1 from rfl]; exact hx1_eq.symm) hy0_eq.symm
        -- Check `(sy + y.val).val + m - (sx + x.val).val ≡ y0.val + m - x1.val (mod h)`!
        have hm0 : (m : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff m h).mpr (Nat.gcd_dvd_left m n)
        have hprojX : ∀ z : ZMod m, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hprojY : ∀ z : ZMod n, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hcast_diff : ∀ (p q : ℕ), q < m → (((p + m - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
          have hs : p + m - q + q = p + m := by omega
          have h1 : (((p + m - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, hm0, add_zero]
          linear_combination h1
        have hzyx : (y.val : ZMod h) - (x.val : ZMod h) = 0 := by
          have h1 : (((y.val + a * h - x.val : ℕ) : ZMod h)) = 0 := by
            rw [← ZMod.natCast_mod _ h, hm]; simp
          rw [congrArg (fun k => y.val + k - x.val) hm_eq,
            hcast_diff y.val x.val (Nat.lt_of_lt_of_eq (ZMod.val_lt x) hm_eq)] at h1; exact h1
        have hgoal_z : (((((sy + (y.val : ZMod n)).val + m - (sx + (x.val : ZMod m)).val : ℕ) : ZMod h))) =
            ((((y0.val + m - x1.val : ℕ) : ZMod h))) := by
          rw [hcast_diff _ _ (ZMod.val_lt _), hcast_diff _ _ (ZMod.val_lt _),
            hprojY, hprojX, hprojY, hprojX, map_add, map_add, map_natCast, map_natCast]
          dsimp only [sy, sx]
          rw [map_sub, map_natCast, hx1_val, map_add, map_mul, map_ofNat]
          have huz : ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) u = (u.val : ZMod h) := by
            rw [← hprojX u]
          rw [huz]; simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination hzyx
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      -- Crossing `Y → X`: `b(i₀+5) = eY (y0 + 1)` → `b(i₀+4) = eX x4` has offset `b1 = (-1 - 3c) % h`!
      let b1 : ℕ := (h + h - 1 - (3 * c) % h) % h
      have hYX1 : ∀ (y : ZMod (b_mul * h)) (x : ZMod (a * h)),
          (x.val + b_mul * h - y.val) % h = b1 % h → H.adj (eYs y) (eXs x) := by
        intro y x hm
        rw [heYs_eq, heXs_eq]
        apply hYX_lift (i₀ + 4) (y0 + 1) x4 (by rw [show i₀ + 4 + 1 = i₀ + 5 by ring]; exact hy5_eq.symm) hx4_eq.symm
        have hn0 : (n : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff n h).mpr (Nat.gcd_dvd_right m n)
        have hprojX : ∀ z : ZMod m, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hprojY : ∀ z : ZMod n, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hcast_diff : ∀ (p q : ℕ), q < n → (((p + n - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
          have hs : p + n - q + q = p + n := by omega
          have h1 : (((p + n - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, hn0, add_zero]
          linear_combination h1
        have hb1_z : (b1 : ZMod h) = -1 - 3 * (u.val : ZMod h) := by
          dsimp only [b1]
          rw [ZMod.natCast_mod]
          have hlt3 := Nat.mod_lt (3 * c) hh_pos
          have hs : h + h - 1 - (3 * c) % h + (3 * c) % h + 1 = h + h := by omega
          have h1 : (((h + h - 1 - (3 * c) % h : ℕ) : ZMod h)) + (((3 * c) % h : ℕ) : ZMod h) + 1 = 0 := by
            rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [ZMod.natCast_mod] at h1
          have hc_z : (c : ZMod h) = (u.val : ZMod h) := ZMod.natCast_mod u.val h
          push_cast at h1; rw [hc_z] at h1; linear_combination h1
        have hzxy : (x.val : ZMod h) - (y.val : ZMod h) = (b1 : ZMod h) := by
          have h1 : (((x.val + b_mul * h - y.val : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            rw [← ZMod.natCast_mod _ h, hm, ZMod.natCast_mod]
          rw [congrArg (fun k => x.val + k - y.val) hn_eq,
            hcast_diff x.val y.val (Nat.lt_of_lt_of_eq (ZMod.val_lt y) hn_eq)] at h1; exact h1
        have hgoal_z : (((((sx + (x.val : ZMod m)).val + n - (sy + (y.val : ZMod n)).val : ℕ) : ZMod h))) =
            ((((x4.val + n - (y0 + 1).val : ℕ) : ZMod h))) := by
          rw [hcast_diff _ _ (ZMod.val_lt _), hcast_diff _ _ (ZMod.val_lt _),
            hprojX, hprojY, hprojX, hprojY, map_add, map_add, map_add, map_one, map_natCast, map_natCast]
          dsimp only [sy, sx]
          rw [map_sub, map_natCast]
          simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination hzxy + hb1_z
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hh5 : 5 ≤ h := h5_of_cross eXs eYs hXs1 (fun x => (hXsu x).1) hXY0 b1 hYX1
      have hc_ne0 : c ≠ 0 := by intro hc0; rw [hc0] at hcop_ch; simp at hcop_ch; omega
      have hcr := two_orbit_no_crossRet (d := 0) (v := 0) hh5 ha_pos hb_pos hg6 f hf_nobypass hnoAW hno1
        eXs eYs heXsW heYsW hXYs_disj hfXs hfYs rfl (fun h => (h rfl).elim) hXs1 hXsu (fun h => (h rfl).elim)
        (xy := [0]) (yx := [b1])
        (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
        (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm)
      -- Show `h ≤ 18` via greedy 3-shift bound on `P_X = {0, c, 2c, 3c}, P_Y = {0, 1}`!
      have hbase_cyc : isSixCycleIn (2 * h) (quotAdj h c 0 [0] [b1])
          [0, c, (2 * c) % h, (3 * c) % h, h + (3 * c) % h, h + ((3 * c) % h + 1) % h] = true := by
        have hc2_lt := Nat.mod_lt (2 * c) hh_pos
        have hc3_lt := Nat.mod_lt (3 * c) hh_pos
        have hc31_lt := Nat.mod_lt ((3 * c) % h + 1) hh_pos
        have hnd_x : ([0, c, (2 * c) % h, (3 * c) % h] : List ℕ).Nodup := by
          -- Since `gcd(c, h) = 1` and `5 ≤ h`, `0, c, 2c, 3c` are pairwise distinct mod `h`!
          have hcz_ne : ∀ k : ℕ, 0 < k → k ≤ 3 → (k : ZMod h) * (c : ZMod h) ≠ 0 := by
            intro k hk0 hk3 h0
            have hkc : h ∣ k * c := by
              have : ((k * c : ℕ) : ZMod h) = 0 := by push_cast; exact h0
              exact (ZMod.natCast_eq_zero_iff (k * c) h).mp this
            have hk_dvd : h ∣ k := (Nat.Coprime.symm hcop_ch).dvd_of_dvd_mul_right hkc
            have := Nat.le_of_dvd hk0 hk_dvd; omega
          have hne_z : ∀ k1 k2 : ℕ, k1 < k2 → k2 ≤ 3 → (k1 * c) % h ≠ (k2 * c) % h := by
            intro k1 k2 h12 h2 heq
            have hz : ((k1 * c : ℕ) : ZMod h) = ((k2 * c : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (k1 * c) h, ← ZMod.natCast_mod (k2 * c) h, heq]
            have hdiff : ((k2 - k1 : ℕ) : ZMod h) * (c : ZMod h) = 0 := by
              have hs : k1 + (k2 - k1) = k2 := by omega
              have hkc : (k2 : ZMod h) = (k1 : ZMod h) + ((k2 - k1 : ℕ) : ZMod h) := by rw [← Nat.cast_add, hs]
              push_cast at hz; rw [hkc, add_mul] at hz; linear_combination -hz
            exact hcz_ne (k2 - k1) (by omega) (by omega) hdiff
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨by simpa [Nat.mod_eq_of_lt hc_lt] using hne_z 0 1 (by omega) (by omega),
                  by simpa using hne_z 0 2 (by omega) (by omega),
                  by simpa using hne_z 0 3 (by omega) (by omega)⟩,
                 ⟨by simpa [Nat.mod_eq_of_lt hc_lt] using hne_z 1 2 (by omega) (by omega),
                  by simpa [Nat.mod_eq_of_lt hc_lt] using hne_z 1 3 (by omega) (by omega)⟩,
                 by simpa using hne_z 2 3 (by omega) (by omega)⟩
        have hnd_all : ([0, c, (2 * c) % h, (3 * c) % h, h + (3 * c) % h,
            h + ((3 * c) % h + 1) % h] : List ℕ).Nodup := by
          have hne_y : h + (3 * c) % h ≠ h + ((3 * c) % h + 1) % h := by
            intro heq
            have hmod : (3 * c) % h = ((3 * c) % h + 1) % h := by omega
            have hz : (((3 * c) % h : ℕ) : ZMod h) = ((((3 * c) % h + 1) % h : ℕ) : ZMod h) := by
              congr 1
            rw [ZMod.natCast_mod ((3 * c) % h + 1) h, Nat.cast_add, Nat.cast_one] at hz
            have h10 : (1 : ZMod h) = 0 := by linear_combination -hz
            have hv := congrArg ZMod.val h10
            rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true] at hnd_x ⊢
          exact ⟨⟨hnd_x.1.1, hnd_x.1.2.1, hnd_x.1.2.2, by omega, by omega⟩,
            ⟨hnd_x.2.1.1, hnd_x.2.1.2, by omega, by omega⟩,
            ⟨hnd_x.2.2, by omega, by omega⟩, ⟨by omega, by omega⟩, hne_y⟩
        have hb1_close : (0 + h - ((3 * c) % h + 1) % h) % h = b1 := by
          have h1 : (((0 + h - ((3 * c) % h + 1) % h : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            have hs : 0 + h - ((3 * c) % h + 1) % h + ((3 * c) % h + 1) % h = h := by omega
            have ha1 : (((0 + h - ((3 * c) % h + 1) % h : ℕ) : ZMod h)) +
                ((((3 * c) % h + 1) % h : ℕ) : ZMod h) = 0 := by
              rw [← Nat.cast_add, hs, ZMod.natCast_self]
            have ha2 : (b1 : ZMod h) + (((3 * c) % h : ℕ) : ZMod h) + 1 = 0 := by
              dsimp only [b1]; rw [ZMod.natCast_mod]
              have hs2 : h + h - 1 - (3 * c) % h + (3 * c) % h + 1 = h + h := by omega
              rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs2, Nat.cast_add, ZMod.natCast_self, add_zero]
            rw [ZMod.natCast_mod ((3 * c) % h + 1) h, Nat.cast_add, Nat.cast_one] at ha1
            linear_combination ha1 - ha2
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos : b1 < h)] at hv
          exact hv
        refine isSixCycleIn_mk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hnd_all ?_ ?_ ?_ ?_ ?_ ?_
        · simp [quotAdj, hh_pos, hc_lt, Nat.mod_eq_of_lt hc_lt]
        · simp only [quotAdj, hc_lt, hc2_lt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
          right; congr 1; omega
        · simp only [quotAdj, hc2_lt, hc3_lt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
          right; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        · simp only [quotAdj, hc3_lt, show ¬ (h + (3 * c) % h < h) by omega,
            show h + (3 * c) % h - h = (3 * c) % h by omega, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq,
            true_and]
          rw [(by omega : (3 * c) % h + h - (3 * c) % h = h), Nat.mod_self]
        · simp only [quotAdj, show ¬ (h + (3 * c) % h < h) by omega,
            show ¬ (h + ((3 * c) % h + 1) % h < h) by omega,
            show h + (3 * c) % h - h = (3 * c) % h by omega,
            show h + ((3 * c) % h + 1) % h - h = ((3 * c) % h + 1) % h by omega,
            hc3_lt, hc31_lt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq, true_and]
          exact Or.inl trivial
        · simp only [quotAdj, show ¬ (h + ((3 * c) % h + 1) % h < h) by omega,
            show h + ((3 * c) % h + 1) % h - h = ((3 * c) % h + 1) % h by omega,
            hc31_lt, hh_pos, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false,
            beq_iff_eq, hb1_close]
      -- Helper: any 2 shifts `d1, d2` making `{0, c, 2c, 3c}` and `{0, 1}` (equivalently `{3c, 3c+1}`)
      -- disjoint under `0, d1, d2` give `False` via `shift_mixed_quot_three_disj` + `isThreeDisjMixedQuot_false`!
      have hkill_sh0 : ∀ (d1 d2 : ℕ),
          disj42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 d1 = true →
          disj42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 d2 = true →
          disj42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 (d2 - d1) = true → d1 < d2 → False := by
        intro d1 d2 hd1 hd2 hd12 hlt12
        have hdj_le : ∀ (s t : ℕ), s ≤ t → disj42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 (t - s) = true →
            ∀ u ∈ [0, c, (2 * c) % h, (3 * c) % h, h + (3 * c) % h, h + ((3 * c) % h + 1) % h],
            ∀ v ∈ [0, c, (2 * c) % h, (3 * c) % h, h + (3 * c) % h, h + ((3 * c) % h + 1) % h],
              (if u < h then (u + s) % h else h + (u - h + s) % h) ≠
              (if v < h then (v + t) % h else h + (v - h + t) % h) := by
          intro s t hst hd u hu v hv heq
          obtain ⟨hd_x, hd_y⟩ := (disj42_iff h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 (t - s)).mp hd
          have hts_z : (t : ZMod h) = (s : ZMod h) + ((t - s : ℕ) : ZMod h) := by
            have hs : s + (t - s) = t := by omega
            rw [← Nat.cast_add, hs]
          split_ifs at heq with huh hvh
          · have hu4 : u ∈ [0, c, (2 * c) % h, (3 * c) % h] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hv4 : v ∈ [0, c, (2 * c) % h, (3 * c) % h] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hz : ((u + s : ℕ) : ZMod h) = ((v + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (u + s) h, ← ZMod.natCast_mod (v + t) h, heq]
            have hvu : ((v + (t - s) : ℕ) : ZMod h) = (u : ZMod h) := by
              push_cast at hz ⊢; rw [hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hvu
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt huh] at hval
            exact hd_x v hv4 u hu4 hval
          · have := Nat.mod_lt (u + s) hh_pos; omega
          · have := Nat.mod_lt (v + t) hh_pos; omega
          · have hmod : (u - h + s) % h = (v - h + t) % h := by omega
            have hc2_lt : (2 * c) % h < h := Nat.mod_lt _ hh_pos
            have hc3_lt : (3 * c) % h < h := Nat.mod_lt _ hh_pos
            have hu2 : ∃ ru ∈ ([0, 1] : List ℕ), ((u - h : ℕ) : ZMod h) = ((3 * c : ℕ) : ZMod h) + (ru : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by rw [Nat.add_sub_cancel_left, ZMod.natCast_mod, Nat.cast_zero, add_zero]⟩
              · exact ⟨1, by simp, by rw [Nat.add_sub_cancel_left, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_one]⟩
            have hv2 : ∃ rv ∈ ([0, 1] : List ℕ), ((v - h : ℕ) : ZMod h) = ((3 * c : ℕ) : ZMod h) + (rv : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by rw [Nat.add_sub_cancel_left, ZMod.natCast_mod, Nat.cast_zero, add_zero]⟩
              · exact ⟨1, by simp, by rw [Nat.add_sub_cancel_left, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_one]⟩
            obtain ⟨ru, hru, heq_u⟩ := hu2
            obtain ⟨rv, hrv, heq_v⟩ := hv2
            have hz : ((u - h + s : ℕ) : ZMod h) = ((v - h + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (u - h + s) h, ← ZMod.natCast_mod (v - h + t) h, hmod]
            have hvu : ((rv + (t - s) : ℕ) : ZMod h) = (ru : ZMod h) := by
              push_cast at hz ⊢; rw [heq_u, heq_v, hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hvu
            have hru_lt : ru < h := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
              rcases hru with rfl | rfl <;> omega
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hru_lt] at hval
            exact hd_y rv hrv ru hru hval
        have h3q := shift_mixed_quot_three_disj hh_pos hbase_cyc hh_pos (Nat.le_add_right _ _)
          (d1 := d1) (d2 := d2) (fun s t hst => by
            rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
            · rw [hs, ht]; exact hdj_le 0 d1 (Nat.zero_le _) (by simpa using hd1)
            · rw [hs, ht]; exact hdj_le 0 d2 (Nat.zero_le _) (by simpa using hd2)
            · rw [hs, ht]; exact hdj_le d1 d2 hlt12.le hd12)
        exact isThreeDisjMixedQuot_false (v := 0) hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun h => (h rfl).elim) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun h => (h rfl).elim)
          (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
          (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm) h3q
      -- Bound `h ≤ 18` via greedy 3-shift bound on `D = ({0,c,2c,3c} - {0,c,2c,3c}) ∪ ({0,1} - {0,1})`!
      have hh18 : h ≤ 18 := by
        by_contra hgt
        let PX : Finset (ZMod h) := {0, (c : ZMod h), 2 * (c : ZMod h), 3 * (c : ZMod h)}
        let PY : Finset (ZMod h) := {0, 1}
        let D : Finset (ZMod h) := (PX ×ˢ PX).image (fun q => q.1 - q.2) ∪ (PY ×ˢ PY).image (fun q => q.1 - q.2)
        have hD9 : D.card ≤ 9 := (diff_card_le_two_orbit (c : ZMod h) 0 0 0).1
        obtain ⟨d1, d2, hd1, hd2, hd12⟩ := exists_three_disj_shifts_of_card_lt D (by omega)
        have hdisj_of_notD : ∀ d : ZMod h, d ∉ D →
            disj42 h 0 c ((2 * c) % h) ((3 * c) % h) 0 1 d.val = true := by
          intro d hd
          have hnotX : ∀ x ∈ PX, ∀ y ∈ PX, x + d ≠ y :=
            translates_disj_of_diff (fun h => hd (Finset.mem_union_left _ h))
          have hnotY : ∀ x ∈ PY, ∀ y ∈ PY, x + d ≠ y :=
            translates_disj_of_diff (fun h => hd (Finset.mem_union_right _ h))
          have hstepX : ∀ p q : ℕ, (p : ZMod h) ∈ PX → (q : ZMod h) ∈ PX → (p + d.val) % h ≠ q := by
            intro p q hp hq heq
            apply hnotX (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + d.val : ℕ) : ZMod h) = (q : ZMod h) := by
              rw [← ZMod.natCast_mod (p + d.val) h, heq]
            simpa using hz
          have hstepY : ∀ p q : ℕ, (p : ZMod h) ∈ PY → (q : ZMod h) ∈ PY → (p + d.val) % h ≠ q := by
            intro p q hp hq heq
            apply hnotY (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + d.val : ℕ) : ZMod h) = (q : ZMod h) := by
              rw [← ZMod.natCast_mod (p + d.val) h, heq]
            simpa using hz
          rw [disj42_iff]
          refine ⟨fun p hp q hq => hstepX p q ?_ ?_, fun p hp q hq => hstepY p q ?_ ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> simp [PY]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> simp [PY]
        have hne12 : d1.val ≠ d2.val := fun heq => by
          have hd_eq : d1 = d2 := ZMod.val_injective h heq
          apply hd12; rw [hd_eq, sub_self]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0), by simp [PX], by simp⟩)
        rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
        · have hv_sub : (d2 - d1).val = d2.val - d1.val := by
            have hz : ((d2.val - d1.val : ℕ) : ZMod h) = d2 - d1 := by
              have hs : d1.val + (d2.val - d1.val) = d2.val := by omega
              have h1 : (d1.val : ZMod h) + ((d2.val - d1.val : ℕ) : ZMod h) = (d2.val : ZMod h) := by
                rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d2; omega)]
          exact hkill_sh0 d1.val d2.val (hdisj_of_notD d1 hd1) (hdisj_of_notD d2 hd2)
            (hv_sub ▸ hdisj_of_notD (d2 - d1) hd12) hlt
        · have hd21 : d1 - d2 ∉ D := fun hm => by
            apply hd12
            rcases Finset.mem_union.mp hm with h1 | h2
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h1
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h2
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
          have hv_sub : (d1 - d2).val = d1.val - d2.val := by
            have hz : ((d1.val - d2.val : ℕ) : ZMod h) = d1 - d2 := by
              have hs : d2.val + (d1.val - d2.val) = d1.val := by omega
              have h1 : (d2.val : ZMod h) + ((d1.val - d2.val : ℕ) : ZMod h) = (d1.val : ZMod h) := by
                rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d1; omega)]
          exact hkill_sh0 d2.val d1.val (hdisj_of_notD d2 hd2) (hdisj_of_notD d1 hd1)
            (hv_sub ▸ hdisj_of_notD (d1 - d2) hd21) hgt
      -- Now plug `(h, c)` into `twoOrbit_quot0_cert`!
      have hcert0 := forallNat_eq_true.mp twoOrbit_quot0_cert (h - 5) (by omega)
      have hh_eq : h - 5 + 5 = h := by omega
      rw [hh_eq] at hcert0
      have hcert := forallNat_eq_true.mp hcert0 c hc_lt
      have hgcd_ch : gcdFuel 32 c h = 1 := by rw [gcdFuel_eq_gcd 32 c h (by omega), hcop_ch]
      have hcr_single : crossRetSingle h c 0 b1 = false := by
        have hb1_lt : b1 < h := Nat.mod_lt _ hh_pos
        have hm0 : (0 + b1) % h = b1 := by rw [zero_add]; exact Nat.mod_eq_of_lt hb1_lt
        have h1ne : b1 ≠ 1 := hm0 ▸ hcr.1 0 (by simp) b1 (by simp)
        have h51 : crossRet5One h c c b1 = false := by
          have := hcr.2.1 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hm0] at this; exact this
        have h52 : crossRet5Pair h c c b1 b1 = false := by
          have := hcr.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hm0] at this; exact this
        have h61 : crossRet6One h c c b1 = false := by
          have := hcr.2.2.2.1 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hm0] at this; exact this
        have h62 : crossRet6Pair h c c b1 b1 = false := by
          have := hcr.2.2.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hm0] at this; exact this
        have h63 : (3 * b1) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp)
          rw [hm0, show b1 + b1 + b1 = 3 * b1 by omega] at this; exact this
        simp [crossRetSingle, beq_false_of_ne h1ne, h51, h52, h61, h62, beq_false_of_ne h63]
      dsimp only [b1] at hcr_single
      simp only [beq_false_of_ne hc_ne0, hgcd_ch, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hcr_single, Bool.false_or, Bool.or_eq_true] at hcert
      rcases hcert with (h3sh | hqwit) | hsurv
      · simp only [fastThreeShifts42, Bool.and_eq_true] at h3sh
        obtain ⟨d1, d2, hlt12, hd1, hd2, hd12⟩ := findD1Up42_sound 1 (h - 1) h3sh.2
        exact hkill_sh0 d1 d2 hd1 hd2 hd12 hlt12
      · simp only [hasQWit, List.any_eq_true, Bool.and_eq_true] at hqwit
        obtain ⟨r, _, _, h3q⟩ := hqwit
        exact isThreeDisjMixedQuot_false (v := 0) hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun h => (h rfl).elim) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun h => (h rfl).elim)
          (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
          (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm) h3q
      · exact helim_lift_template c b1 eXs eYs heXsW heYsW hXYs_disj hcovs hfXs hfYs hXs1 hXsu hYs1
          hXY0 hYX1 rfl hsurv
    · -- **WORD 1 (`XXXYY`):** `b(i₀+5) = eY(y0+1)`, `b(i₀+4) = eX x4`, `b(i₀+3) = eX x3`,
      -- `b(i₀+2) = eX x2`, `b(i₀+1) = eY y1`, `b(i₀) = eY y0`.
      have hx2_u : x2 - x3 = u := hX_uniq_step (x2 - x3) u
        (hX_prop (i₀ + 2) x3 x2 (by rw [show i₀ + 2 + 1 = i₀ + 3 by ring]; exact hx3_eq.symm) hx2_eq.symm) hu_sel
      have hx2_val : x2 = x4 + 2 * u := by
        have h1 : x3 = x4 + u := by dsimp [u]; ring
        have h2 : x2 = x3 + u := by linear_combination hx2_u
        rw [h2, h1]; ring
      let v : ZMod n := y0 - y1
      have hv_sel : ∀ y : ZMod n, H.adj (eY y) (eY (y + v)) ∧ eY (y + v) ≠ f (eY y) :=
        hY_prop i₀ y1 y0 hy1_eq.symm hy0_eq.symm
      have hv_cop : Nat.gcd v.val n = 1 := hY_coprime v hv_sel
      have hcop_dh : Nat.gcd (v.val % h) h = 1 := by
        have hdvd : Nat.gcd (v.val % h) h ∣ Nat.gcd v.val n := by
          rw [← Nat.gcd_rec h v.val, Nat.gcd_comm]
          exact Nat.dvd_gcd (Nat.gcd_dvd_left v.val h) ((Nat.gcd_dvd_right v.val h).trans (Nat.gcd_dvd_right m n))
        rw [hv_cop] at hdvd; exact Nat.dvd_one.mp hdvd
      set d := v.val % h
      have hd_lt : d < h := Nat.mod_lt v.val hh_pos
      let sx : ZMod m := x4
      let sy : ZMod n := y1 - ((2 * u.val : ℕ) : ZMod n)
      obtain ⟨eXs, eYs, heXs_eq, heYs_eq, heXsW, heYsW, hXYs_disj, hcovs, hfXs, hfYs, hXs1, hXsu, hYs1⟩ :=
        hmk_shifted sx sy
      have hYsv : ∀ y : ZMod (b_mul * h), H.adj (eYs y) (eYs (y + (v.val : ZMod (b_mul * h)))) ∧
          eYs (y + (v.val : ZMod (b_mul * h))) ≠ f (eYs y) := by
        intro y
        have hstep : eYs (y + (v.val : ZMod (b_mul * h))) = eY (sy + (y.val : ZMod n) + v) := by
          rw [heYs_eq]
          have h1 : (y + (v.val : ZMod (b_mul * h))).val = (y.val + v.val) % (b_mul * h) := by
            rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
          rw [h1, show (y.val + v.val) % (b_mul * h) = (y.val + v.val) % n from congrArg ((y.val + v.val) % ·) hn_eq,
            ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_assoc]
        rw [hstep, heYs_eq]; exact hv_sel (sy + (y.val : ZMod n))
      -- Crossing `X → Y`: `b(i₀+2) = eX (sx + 2u)` → `b(i₀+1) = eY y1 = eY (sy + 2u)` has offset `0 mod h`!
      have hXY0 : ∀ (x : ZMod (a * h)) (y : ZMod (b_mul * h)),
          (y.val + a * h - x.val) % h = 0 → H.adj (eXs x) (eYs y) := by
        intro x y hm
        rw [heXs_eq, heYs_eq]
        apply hXY_lift (i₀ + 1) x2 y1 (by rw [show i₀ + 1 + 1 = i₀ + 2 by ring]; exact hx2_eq.symm) hy1_eq.symm
        have hm0 : (m : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff m h).mpr (Nat.gcd_dvd_left m n)
        have hprojX : ∀ z : ZMod m, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hprojY : ∀ z : ZMod n, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hcast_diff : ∀ (p q : ℕ), q < m → (((p + m - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
          have hs : p + m - q + q = p + m := by omega
          have h1 : (((p + m - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, hm0, add_zero]
          linear_combination h1
        have hzyx : (y.val : ZMod h) - (x.val : ZMod h) = 0 := by
          have h1 : (((y.val + a * h - x.val : ℕ) : ZMod h)) = 0 := by rw [← ZMod.natCast_mod _ h, hm]; simp
          rw [congrArg (fun k => y.val + k - x.val) hm_eq,
            hcast_diff y.val x.val (Nat.lt_of_lt_of_eq (ZMod.val_lt x) hm_eq)] at h1; exact h1
        have hgoal_z : (((((sy + (y.val : ZMod n)).val + m - (sx + (x.val : ZMod m)).val : ℕ) : ZMod h))) =
            ((((y1.val + m - x2.val : ℕ) : ZMod h))) := by
          rw [hcast_diff _ _ (ZMod.val_lt _), hcast_diff _ _ (ZMod.val_lt _),
            hprojY, hprojX, hprojY, hprojX, map_add, map_add, map_natCast, map_natCast]
          dsimp only [sy, sx]; rw [map_sub, map_natCast, hx2_val, map_add, map_mul, map_ofNat]
          have huz : ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) u = (u.val : ZMod h) := by rw [← hprojX u]
          rw [huz]; simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination hzyx
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      -- Crossing `Y → X`: `b(i₀+5) = eY (y0 + 1) = eY (y1 + v + 1)` → `b(i₀+4) = eX x4` has offset `b1 = (-1 - 2c - d) % h`!
      let b1 : ℕ := (h + h - 1 - (2 * c + d) % h) % h
      have hYX1 : ∀ (y : ZMod (b_mul * h)) (x : ZMod (a * h)),
          (x.val + b_mul * h - y.val) % h = b1 % h → H.adj (eYs y) (eXs x) := by
        intro y x hm
        rw [heYs_eq, heXs_eq]
        apply hYX_lift (i₀ + 4) (y0 + 1) x4 (by rw [show i₀ + 4 + 1 = i₀ + 5 by ring]; exact hy5_eq.symm) hx4_eq.symm
        have hn0 : (n : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff n h).mpr (Nat.gcd_dvd_right m n)
        have hprojX : ∀ z : ZMod m, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hprojY : ∀ z : ZMod n, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) z := fun z => by
          conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        have hcast_diff : ∀ (p q : ℕ), q < n → (((p + n - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
          have hs : p + n - q + q = p + n := by omega
          have h1 : (((p + n - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
            rw [← Nat.cast_add, hs, Nat.cast_add, hn0, add_zero]
          linear_combination h1
        have hb1_z : (b1 : ZMod h) = -1 - 2 * (u.val : ZMod h) - (v.val : ZMod h) := by
          dsimp only [b1]; rw [ZMod.natCast_mod]
          have hlt3 := Nat.mod_lt (2 * c + d) hh_pos
          have hs : h + h - 1 - (2 * c + d) % h + (2 * c + d) % h + 1 = h + h := by omega
          have h1 : (((h + h - 1 - (2 * c + d) % h : ℕ) : ZMod h)) + (((2 * c + d) % h : ℕ) : ZMod h) + 1 = 0 := by
            rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [ZMod.natCast_mod] at h1
          have hc_z : (c : ZMod h) = (u.val : ZMod h) := ZMod.natCast_mod u.val h
          have hd_z : (d : ZMod h) = (v.val : ZMod h) := ZMod.natCast_mod v.val h
          push_cast at h1; rw [hc_z, hd_z] at h1; linear_combination h1
        have hzxy : (x.val : ZMod h) - (y.val : ZMod h) = (b1 : ZMod h) := by
          have h1 : (((x.val + b_mul * h - y.val : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            rw [← ZMod.natCast_mod _ h, hm, ZMod.natCast_mod]
          rw [congrArg (fun k => x.val + k - y.val) hn_eq,
            hcast_diff x.val y.val (Nat.lt_of_lt_of_eq (ZMod.val_lt y) hn_eq)] at h1; exact h1
        have hy0_eq' : y0 = y1 + v := by dsimp [v]; ring
        have hgoal_z : (((((sx + (x.val : ZMod m)).val + n - (sy + (y.val : ZMod n)).val : ℕ) : ZMod h))) =
            ((((x4.val + n - (y0 + 1).val : ℕ) : ZMod h))) := by
          rw [hcast_diff _ _ (ZMod.val_lt _), hcast_diff _ _ (ZMod.val_lt _),
            hprojX, hprojY, hprojX, hprojY, map_add, map_add, map_add, map_one, map_natCast, map_natCast]
          dsimp only [sy, sx]; rw [map_sub, map_natCast, hy0_eq', map_add]
          have hvz : ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) v = (v.val : ZMod h) := by rw [← hprojY v]
          rw [hvz]; simp only [Nat.cast_mul, Nat.cast_ofNat]; linear_combination hzxy + hb1_z
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hh5 : 5 ≤ h := h5_of_cross eXs eYs hXs1 (fun x => (hXsu x).1) hXY0 b1 hYX1
      have hc_ne0 : c ≠ 0 := by intro h0; rw [h0] at hcop_ch; simp at hcop_ch; omega
      have hd_ne0 : d ≠ 0 := by intro h0; rw [h0] at hcop_dh; simp at hcop_dh; omega
      have hcr := two_orbit_no_crossRet (d := d) (v := v.val) hh5 ha_pos hb_pos hg6 f hf_nobypass hnoAW hno1
        eXs eYs heXsW heYsW hXYs_disj hfXs hfYs rfl (fun _ => rfl) hXs1 hXsu (fun _ => hYsv)
        (xy := [0]) (yx := [b1])
        (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
        (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm)
      -- Helper: any `d1 < d2` with `disj33` + `nodup` kills Word 1 via `shift_mixed_quot_three_disj`!
      have hkill_sh1 : ∀ (d1 d2 : ℕ),
          (0 ≠ c ∧ 0 ≠ (2 * c) % h ∧ c ≠ (2 * c) % h ∧ 0 ≠ d ∧ 0 ≠ (d + 1) % h ∧ d ≠ (d + 1) % h) →
          disj33 h 0 c ((2 * c) % h) 0 d ((d + 1) % h) d1 = true →
          disj33 h 0 c ((2 * c) % h) 0 d ((d + 1) % h) d2 = true →
          disj33 h 0 c ((2 * c) % h) 0 d ((d + 1) % h) (d2 - d1) = true → d1 < d2 → False := by
        intro d1 d2 hndp hd1 hd2 hd12 hlt12
        set yA := (2 * c) % h
        set yB := (yA + d) % h
        set yC := (yB + 1) % h
        have hyA_lt : yA < h := Nat.mod_lt _ hh_pos
        have hyB_lt : yB < h := Nat.mod_lt _ hh_pos
        have hyC_lt : yC < h := Nat.mod_lt _ hh_pos
        have hy_nd : yA ≠ yB ∧ yA ≠ yC ∧ yB ≠ yC := by
          have hshift : ∀ p q : ℕ, p < h → q < h → p ≠ q → (yA + p) % h ≠ (yA + q) % h := by
            intro p q hp hq hpq heq
            have hz : ((yA + p : ℕ) : ZMod h) = ((yA + q : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (yA + p) h, ← ZMod.natCast_mod (yA + q) h, heq]
            have hpz : (p : ZMod h) = (q : ZMod h) := by push_cast at hz; exact add_left_cancel hz
            have hv := congrArg ZMod.val hpz
            rw [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at hv; exact hpq hv
          have hyC_eq : yC = (yA + (d + 1) % h) % h := by
            have hz : (yC : ZMod h) = (((yA + (d + 1) % h) % h : ℕ) : ZMod h) := by
              simp only [yC, yB, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]; ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast_of_lt hyC_lt, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos)] at hv
          refine ⟨by simpa [Nat.mod_eq_of_lt hyA_lt] using hshift 0 d hh_pos hd_lt hndp.2.2.2.1,
            by rw [hyC_eq]; simpa [Nat.mod_eq_of_lt hyA_lt] using hshift 0 ((d + 1) % h) hh_pos (Nat.mod_lt _ hh_pos) hndp.2.2.2.2.1,
            by rw [hyC_eq]; exact hshift d ((d + 1) % h) hd_lt (Nat.mod_lt _ hh_pos) hndp.2.2.2.2.2⟩
        have hb1_close : (0 + h - yC) % h = b1 := by
          have h1 : (((0 + h - yC : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            have hs : 0 + h - yC + yC = h := by omega
            have ha1 : (((0 + h - yC : ℕ) : ZMod h)) + (yC : ZMod h) = 0 := by
              rw [← Nat.cast_add, hs, ZMod.natCast_self]
            have hyCz : (yC : ZMod h) = 2 * (c : ZMod h) + (d : ZMod h) + 1 := by
              simp only [yC, yB, yA, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            have ha2 : (b1 : ZMod h) + (((2 * c + d) % h : ℕ) : ZMod h) + 1 = 0 := by
              have hlt := Nat.mod_lt (2 * c + d) hh_pos
              have hs2 : h + h - 1 - (2 * c + d) % h + (2 * c + d) % h + 1 = h + h := by omega
              have hb1_eq : (b1 : ZMod h) = ((h + h - 1 - (2 * c + d) % h : ℕ) : ZMod h) := ZMod.natCast_mod _ h
              rw [hb1_eq, ← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs2, Nat.cast_add, ZMod.natCast_self, add_zero]
            rw [ZMod.natCast_mod (2 * c + d) h] at ha2; rw [hyCz] at ha1; push_cast at ha2; linear_combination ha1 - ha2
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos : b1 < h)] at hv
          exact hv
        have hbase_cyc : isSixCycleIn (2 * h) (quotAdj h c d [0] [b1])
            [0, c, yA, h + yA, h + yB, h + yC] = true := by
          have hnd_all : ([0, c, yA, h + yA, h + yB, h + yC] : List ℕ).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hndp.1, hndp.2.1, by omega, by omega, by omega⟩,
              ⟨hndp.2.2.1, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
          refine isSixCycleIn_mk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hnd_all ?_ ?_ ?_ ?_ ?_ ?_
          · simp [quotAdj, hh_pos, hc_lt, Nat.mod_eq_of_lt hc_lt]
          · simp only [quotAdj, hc_lt, hyA_lt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
            right; dsimp [yA]; congr 1; omega
          · simp only [quotAdj, hyA_lt, show ¬ (h + yA < h) by omega, show h + yA - h = yA by omega,
              ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.contains_cons, List.contains_nil,
              Bool.or_false, beq_iff_eq, true_and]
            rw [(by omega : yA + h - yA = h), Nat.mod_self]
          · simp only [quotAdj, show ¬ (h + yA < h) by omega, show ¬ (h + yB < h) by omega,
              show h + yA - h = yA by omega, show h + yB - h = yB by omega, hyA_lt, hyB_lt, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, true_and]
            exact Or.inr ⟨hd_ne0, rfl⟩
          · simp only [quotAdj, show ¬ (h + yB < h) by omega, show ¬ (h + yC < h) by omega,
              show h + yB - h = yB by omega, show h + yC - h = yC by omega, hyB_lt, hyC_lt, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, true_and]
            exact Or.inl rfl
          · simp only [quotAdj, show ¬ (h + yC < h) by omega, show h + yC - h = yC by omega,
              hyC_lt, hh_pos, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false,
              beq_iff_eq, hb1_close]
        have hdj_le : ∀ (s t : ℕ), s ≤ t → disj33 h 0 c yA 0 d ((d + 1) % h) (t - s) = true →
            ∀ x ∈ [0, c, yA, h + yA, h + yB, h + yC], ∀ y ∈ [0, c, yA, h + yA, h + yB, h + yC],
              (if x < h then (x + s) % h else h + (x - h + s) % h) ≠
              (if y < h then (y + t) % h else h + (y - h + t) % h) := by
          intro s t hst hd x hx y hy heq
          obtain ⟨hd_x, hd_y⟩ := (disj33_iff h 0 c yA 0 d ((d + 1) % h) (t - s)).mp hd
          have hts_z : (t : ZMod h) = (s : ZMod h) + ((t - s : ℕ) : ZMod h) := by
            have hs : s + (t - s) = t := by omega
            rw [← Nat.cast_add, hs]
          split_ifs at heq with hxh hyh
          · have hx3 : x ∈ [0, c, yA] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hy3 : y ∈ [0, c, yA] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hz : ((x + s : ℕ) : ZMod h) = ((y + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (x + s) h, ← ZMod.natCast_mod (y + t) h, heq]
            have hyv : ((y + (t - s) : ℕ) : ZMod h) = (x : ZMod h) := by
              push_cast at hz ⊢; rw [hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hyv
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hxh] at hval
            exact hd_x y hy3 x hx3 hval
          · have := Nat.mod_lt (x + s) hh_pos; omega
          · have := Nat.mod_lt (y + t) hh_pos; omega
          · have hmod : (x - h + s) % h = (y - h + t) % h := by omega
            have hx3 : ∃ rx ∈ [0, d, (d + 1) % h], ((x - h : ℕ) : ZMod h) = (yA : ZMod h) + (rx : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by simp⟩
              · exact ⟨d, by simp, by simp [yB, ZMod.natCast_mod]⟩
              · exact ⟨(d + 1) % h, by simp, by simp [yC, yB, ZMod.natCast_mod]; ring⟩
            have hy3 : ∃ ry ∈ [0, d, (d + 1) % h], ((y - h : ℕ) : ZMod h) = (yA : ZMod h) + (ry : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by simp⟩
              · exact ⟨d, by simp, by simp [yB, ZMod.natCast_mod]⟩
              · exact ⟨(d + 1) % h, by simp, by simp [yC, yB, ZMod.natCast_mod]; ring⟩
            obtain ⟨rx, hrx, heqx⟩ := hx3
            obtain ⟨ry, hry, heqy⟩ := hy3
            have hz : ((x - h + s : ℕ) : ZMod h) = ((y - h + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (x - h + s) h, ← ZMod.natCast_mod (y - h + t) h, hmod]
            have hyv : ((ry + (t - s) : ℕ) : ZMod h) = (rx : ZMod h) := by
              push_cast at hz ⊢; rw [heqx, heqy, hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hyv
            have hrx_lt : rx < h := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrx
              rcases hrx with rfl | rfl | rfl <;> first | exact hh_pos | exact hd_lt | exact Nat.mod_lt _ hh_pos
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hrx_lt] at hval
            exact hd_y ry hry rx hrx hval
        have h3q := shift_mixed_quot_three_disj hh_pos hbase_cyc hh_pos (Nat.le_add_right _ _)
          (d1 := d1) (d2 := d2) (fun s t hst => by
            rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
            · rw [hs, ht]; exact hdj_le 0 d1 (Nat.zero_le _) (by simpa using hd1)
            · rw [hs, ht]; exact hdj_le 0 d2 (Nat.zero_le _) (by simpa using hd2)
            · rw [hs, ht]; exact hdj_le d1 d2 hlt12.le hd12)
        exact isThreeDisjMixedQuot_false hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun _ => rfl) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun _ y => (hYsv y).1)
          (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
          (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm) h3q
      -- Also `d ≠ h - 1` (else `y1 = y0 + 1` → `0 + b1 + 2c = -1 - d ≡ 0 mod h`, handled by `crossRet6`! Let's check!)
      have hnd1 : 0 ≠ c ∧ 0 ≠ (2 * c) % h ∧ c ≠ (2 * c) % h ∧ 0 ≠ d ∧ 0 ≠ (d + 1) % h ∧ d ≠ (d + 1) % h := by
        have hne_c : ∀ k1 k2 : ℕ, k1 < k2 → k2 ≤ 2 → (k1 * c) % h ≠ (k2 * c) % h := by
          intro k1 k2 h12 h2 heq
          have hz : ((k1 * c : ℕ) : ZMod h) = ((k2 * c : ℕ) : ZMod h) := by
            rw [← ZMod.natCast_mod (k1 * c) h, ← ZMod.natCast_mod (k2 * c) h, heq]
          have hdiff : ((k2 - k1 : ℕ) : ZMod h) * (c : ZMod h) = 0 := by
            have hs : k1 + (k2 - k1) = k2 := by omega
            have hkc : (k2 : ZMod h) = (k1 : ZMod h) + ((k2 - k1 : ℕ) : ZMod h) := by rw [← Nat.cast_add, hs]
            push_cast at hz; rw [hkc, add_mul] at hz; linear_combination -hz
          have hkc : h ∣ (k2 - k1) * c := (ZMod.natCast_eq_zero_iff ((k2 - k1) * c) h).mp (by push_cast; exact hdiff)
          have := Nat.le_of_dvd (by omega) ((Nat.Coprime.symm hcop_ch).dvd_of_dvd_mul_right hkc); omega
        have hd1_ne0 : 0 ≠ (d + 1) % h := by
          intro h0
          -- If `(d + 1) % h = 0`, then `b1 + 2c ≡ -1 - d ≡ 0 (mod h)`, contradicting `crossRet6One`!
          have h61 := hcr.2.2.2.1 0 (by simp) b1 (by simp)
          have hm0 : (0 + b1) % h = b1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ hh_pos)
          rw [hm0] at h61
          have hsum0 : (b1 + 2 * c) % h = 0 := by
            have h1 : ((b1 + 2 * c : ℕ) : ZMod h) = 0 := by
              have hb1z : (b1 : ZMod h) = -1 - 2 * (c : ZMod h) - (d : ZMod h) := by
                dsimp only [b1]; rw [ZMod.natCast_mod]
                have hlt := Nat.mod_lt (2 * c + d) hh_pos
                have hs : h + h - 1 - (2 * c + d) % h + (2 * c + d) % h + 1 = h + h := by omega
                have ha : (((h + h - 1 - (2 * c + d) % h : ℕ) : ZMod h)) + (((2 * c + d) % h : ℕ) : ZMod h) + 1 = 0 := by
                  rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
                rw [ZMod.natCast_mod] at ha; push_cast at ha; linear_combination ha
              have hd1z : (d : ZMod h) + 1 = 0 := by
                have : ((d + 1 : ℕ) : ZMod h) = 0 := by rw [← ZMod.natCast_mod (d + 1) h, ← h0]; simp
                simpa using this
              push_cast; rw [hb1z]; linear_combination -hd1z
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_zero] at hv
          have htrue : crossRet6One h c (if d == 0 then c else d) b1 = true := by
            simp [crossRet6One, hsum0]
          rw [htrue] at h61; exact Bool.noConfusion h61
        have hdd1 : d ≠ (d + 1) % h := fun heq => by
          have hz : (d : ZMod h) = (d : ZMod h) + 1 := by
            have : (d : ZMod h) = (((d + 1) % h : ℕ) : ZMod h) := by congr 1
            rw [ZMod.natCast_mod (d + 1) h, Nat.cast_add, Nat.cast_one] at this; exact this
          have h10 : (1 : ZMod h) = 0 := by linear_combination -hz
          have hv := congrArg ZMod.val h10
          rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
        exact ⟨hc_ne0.symm, by simpa using hne_c 0 2 (by omega) (by omega),
          by simpa [Nat.mod_eq_of_lt hc_lt] using hne_c 1 2 (by omega) (by omega),
          hd_ne0.symm, hd1_ne0, hdd1⟩
      -- Bound `h ≤ 22` via greedy 3-shift bound!
      have hh22 : h ≤ 22 := by
        by_contra hgt
        let PX : Finset (ZMod h) := {0, (c : ZMod h), 2 * (c : ZMod h)}
        let PY : Finset (ZMod h) := {0, (d : ZMod h), (d : ZMod h) + 1}
        let D : Finset (ZMod h) := (PX ×ˢ PX).image (fun q => q.1 - q.2) ∪ (PY ×ˢ PY).image (fun q => q.1 - q.2)
        have hD11 : D.card ≤ 11 := (diff_card_le_two_orbit (c : ZMod h) (d : ZMod h) 0 0).2.1
        obtain ⟨d1, d2, hd1, hd2, hd12⟩ := exists_three_disj_shifts_of_card_lt D (by omega)
        have hdisj_of_notD : ∀ s : ZMod h, s ∉ D →
            disj33 h 0 c ((2 * c) % h) 0 d ((d + 1) % h) s.val = true := by
          intro s hs
          have hnotX := translates_disj_of_diff (fun hm => hs (Finset.mem_union_left _ hm))
          have hnotY := translates_disj_of_diff (fun hm => hs (Finset.mem_union_right _ hm))
          have hstepX : ∀ p q : ℕ, (p : ZMod h) ∈ PX → (q : ZMod h) ∈ PX → (p + s.val) % h ≠ q := by
            intro p q hp hq heq; apply hnotX (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + s.val : ℕ) : ZMod h) = (q : ZMod h) := by rw [← ZMod.natCast_mod (p + s.val) h, heq]
            simpa using hz
          have hstepY : ∀ p q : ℕ, (p : ZMod h) ∈ PY → (q : ZMod h) ∈ PY → (p + s.val) % h ≠ q := by
            intro p q hp hq heq; apply hnotY (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + s.val : ℕ) : ZMod h) = (q : ZMod h) := by rw [← ZMod.natCast_mod (p + s.val) h, heq]
            simpa using hz
          rw [disj33_iff]
          refine ⟨fun p hp q hq => hstepX p q ?_ ?_, fun p hp q hq => hstepY p q ?_ ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> simp [PY, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp [PY, ZMod.natCast_mod]
        have hne12 : d1.val ≠ d2.val := fun heq => by
          apply hd12; rw [ZMod.val_injective h heq, sub_self]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0), by simp [PX], by simp⟩)
        rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
        · have hv_sub : (d2 - d1).val = d2.val - d1.val := by
            have hz : ((d2.val - d1.val : ℕ) : ZMod h) = d2 - d1 := by
              have hs : d1.val + (d2.val - d1.val) = d2.val := by omega
              have h1 : (d1.val : ZMod h) + ((d2.val - d1.val : ℕ) : ZMod h) = (d2.val : ZMod h) := by rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d2; omega)]
          exact hkill_sh1 d1.val d2.val hnd1 (hdisj_of_notD d1 hd1) (hdisj_of_notD d2 hd2)
            (hv_sub ▸ hdisj_of_notD (d2 - d1) hd12) hlt
        · have hd21 : d1 - d2 ∉ D := fun hm => by
            apply hd12
            rcases Finset.mem_union.mp hm with h1 | h2
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h1
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h2
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
          have hv_sub : (d1 - d2).val = d1.val - d2.val := by
            have hz : ((d1.val - d2.val : ℕ) : ZMod h) = d1 - d2 := by
              have hs : d2.val + (d1.val - d2.val) = d1.val := by omega
              have h1 : (d2.val : ZMod h) + ((d1.val - d2.val : ℕ) : ZMod h) = (d1.val : ZMod h) := by rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d1; omega)]
          exact hkill_sh1 d2.val d1.val hnd1 (hdisj_of_notD d2 hd2) (hdisj_of_notD d1 hd1)
            (hv_sub ▸ hdisj_of_notD (d1 - d2) hd21) hgt
      -- Plug `(h, c, d)` into `twoOrbit_quot1_cert`!
      have hcert0 := forallNat_eq_true.mp twoOrbit_quot1_cert (h - 5) (by omega)
      have hh_eq : h - 5 + 5 = h := by omega
      rw [hh_eq] at hcert0
      have hcert1 := forallNat_eq_true.mp hcert0 c hc_lt
      have hgcd_ch : gcdFuel 32 c h = 1 := by rw [gcdFuel_eq_gcd 32 c h (by omega), hcop_ch]
      have hgcd_dh : gcdFuel 32 d h = 1 := by rw [gcdFuel_eq_gcd 32 d h (by omega), hcop_dh]
      simp only [beq_false_of_ne hc_ne0, hgcd_ch, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hcert1
      have hcert := forallNat_eq_true.mp hcert1 d hd_lt
      have hcr_single : crossRetSingle h c d b1 = false := by
        have hb1_lt : b1 < h := Nat.mod_lt _ hh_pos
        have hm0 : (0 + b1) % h = b1 := by rw [zero_add]; exact Nat.mod_eq_of_lt hb1_lt
        have hd_ite : (if (d == 0) = true then u.val % h else d) = d := by simp [beq_false_of_ne hd_ne0]
        have h1ne : b1 ≠ 1 := hm0 ▸ hcr.1 0 (by simp) b1 (by simp)
        have h51 : crossRet5One h c d b1 = false := by
          have := hcr.2.1 0 (by simp) b1 (by simp); simp only [hd_ite, hm0] at this; exact this
        have h52 : crossRet5Pair h c d b1 b1 = false := by
          have := hcr.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [hd_ite, hm0] at this; exact this
        have h61 : crossRet6One h c d b1 = false := by
          have := hcr.2.2.2.1 0 (by simp) b1 (by simp); simp only [hd_ite, hm0] at this; exact this
        have h62 : crossRet6Pair h c d b1 b1 = false := by
          have := hcr.2.2.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [hd_ite, hm0] at this; exact this
        have h63 : (3 * b1) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp)
          rw [hm0, show b1 + b1 + b1 = 3 * b1 by omega] at this; exact this
        simp [crossRetSingle, hd_ne0, beq_false_of_ne h1ne, h51, h52, h61, h62, beq_false_of_ne h63]
      dsimp only [b1] at hcr_single
      simp only [beq_false_of_ne hd_ne0, hgcd_dh,
        bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcr_single,
        Bool.false_or, Bool.or_eq_true] at hcert
      rcases hcert with (h3sh | hqwit) | hsurv
      · simp only [fastThreeShifts33, Bool.and_eq_true] at h3sh
        obtain ⟨d1, d2, hlt12, hd1, hd2, hd12⟩ := findD1Up33_sound 1 (h - 1) h3sh.2
        exact hkill_sh1 d1 d2 hnd1 hd1 hd2 hd12 hlt12
      · simp only [hasQWit, List.any_eq_true, Bool.and_eq_true] at hqwit
        obtain ⟨r, _, _, h3q⟩ := hqwit
        exact isThreeDisjMixedQuot_false hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun _ => rfl) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun _ y => (hYsv y).1)
          (fun r hr x y hm => by simp only [List.mem_singleton] at hr; subst hr; exact hXY0 x y (by simpa using hm))
          (fun r hr y x hm => by simp only [List.mem_singleton] at hr; subst hr; exact hYX1 y x hm) h3q
      · exact helim_lift_template c b1 eXs eYs heXsW heYsW hXYs_disj hcovs hfXs hfYs hXs1 hXsu hYs1
          hXY0 hYX1 rfl hsurv
    · -- **WORD 2 (`XXYXY`):** `b(i₀+5) = eY(y0+1)`, `b(i₀+4) = eX x4`, `b(i₀+3) = eX x3`,
      -- `b(i₀+2) = eY y2`, `b(i₀+1) = eX x1`, `b(i₀) = eY y0`.
      let sx : ZMod m := x4
      let sy : ZMod n := y2 - (u.val : ZMod n)
      obtain ⟨eXs, eYs, heXs_eq, heYs_eq, heXsW, heYsW, hXYs_disj, hcovs, hfXs, hfYs, hXs1, hXsu, hYs1⟩ :=
        hmk_shifted sx sy
      -- Compute the 3 crossing offsets mod `h` in shifted coordinates `(sx, sy)`:
      -- `b(i₀+4) = eXs 0`, `b(i₀+3) = eXs u`, `b(i₀+2) = eYs u` (since `sy + u = y2`)!
      have hprojX : ∀ z : ZMod m, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) z := fun z => by
        conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      have hprojY : ∀ z : ZMod n, (z.val : ZMod h) = ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) z := fun z => by
        conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      have hm0 : (m : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff m h).mpr (Nat.gcd_dvd_left m n)
      have hn0 : (n : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff n h).mpr (Nat.gcd_dvd_right m n)
      have hcast_diffM : ∀ (p q : ℕ), q < m → (((p + m - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
        have hs : p + m - q + q = p + m := by omega
        have h1 : (((p + m - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
          rw [← Nat.cast_add, hs, Nat.cast_add, hm0, add_zero]
        linear_combination h1
      have hcast_diffN : ∀ (p q : ℕ), q < n → (((p + n - q : ℕ) : ZMod h)) = (p : ZMod h) - (q : ZMod h) := fun p q hq => by
        have hs : p + n - q + q = p + n := by omega
        have h1 : (((p + n - q : ℕ) : ZMod h)) + (q : ZMod h) = (p : ZMod h) := by
          rw [← Nat.cast_add, hs, Nat.cast_add, hn0, add_zero]
        linear_combination h1
      -- Define exact shifted offsets `b_sh, e_sh : ℕ` (`< h`):
      let bZ : ZMod h := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) (x1 - sx) - (u.val : ZMod h)
      let eZ : ZMod h := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod h) (y0 - sy) -
          ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) (x1 - sx)
      let b_sh : ℕ := bZ.val
      let e_sh : ℕ := eZ.val
      have hb_lt : b_sh < h := ZMod.val_lt bZ
      have he_lt : e_sh < h := ZMod.val_lt eZ
      let b1 : ℕ := (h + h - 1 - (c + b_sh + e_sh) % h) % h
      let b2 : ℕ := (h + h - 1 - (c + b_sh) % h) % h
      have hXY0 : ∀ (x : ZMod (a * h)) (y : ZMod (b_mul * h)),
          (y.val + a * h - x.val) % h = 0 → H.adj (eXs x) (eYs y) := by
        intro x y hm
        rw [heXs_eq, heYs_eq]
        apply hXY_lift (i₀ + 2) x3 y2 (by rw [show i₀ + 2 + 1 = i₀ + 3 by ring]; exact hx3_eq.symm) hy2_eq.symm
        have hzyx : (y.val : ZMod h) - (x.val : ZMod h) = 0 := by
          have h1 : (((y.val + a * h - x.val : ℕ) : ZMod h)) = 0 := by rw [← ZMod.natCast_mod _ h, hm]; simp
          rw [congrArg (fun k => y.val + k - x.val) hm_eq,
            hcast_diffM y.val x.val (Nat.lt_of_lt_of_eq (ZMod.val_lt x) hm_eq)] at h1; exact h1
        have hx3_u : x3 = sx + u := by dsimp [sx, u]; ring
        have hgoal_z : (((((sy + (y.val : ZMod n)).val + m - (sx + (x.val : ZMod m)).val : ℕ) : ZMod h))) =
            ((((y2.val + m - x3.val : ℕ) : ZMod h))) := by
          rw [hcast_diffM _ _ (ZMod.val_lt _), hcast_diffM _ _ (ZMod.val_lt _),
            hprojY, hprojX, hprojY, hprojX, map_add, map_add, map_natCast, map_natCast]
          dsimp only [sy]; rw [map_sub, map_natCast, hx3_u, map_add]
          have huz : ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod h) u = (u.val : ZMod h) := by rw [← hprojX u]
          rw [huz]; linear_combination hzyx
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hXYe : ∀ (x : ZMod (a * h)) (y : ZMod (b_mul * h)),
          (y.val + a * h - x.val) % h = e_sh % h → H.adj (eXs x) (eYs y) := by
        intro x y hm
        rw [heXs_eq, heYs_eq]
        apply hXY_lift i₀ x1 y0 hx1_eq.symm hy0_eq.symm
        have hzyx : (y.val : ZMod h) - (x.val : ZMod h) = eZ := by
          have h1 : (((y.val + a * h - x.val : ℕ) : ZMod h)) = eZ := by
            rw [← ZMod.natCast_mod _ h, hm, ZMod.natCast_mod]; simp [e_sh]
          rw [congrArg (fun k => y.val + k - x.val) hm_eq,
            hcast_diffM y.val x.val (Nat.lt_of_lt_of_eq (ZMod.val_lt x) hm_eq)] at h1; exact h1
        have hgoal_z : (((((sy + (y.val : ZMod n)).val + m - (sx + (x.val : ZMod m)).val : ℕ) : ZMod h))) =
            ((((y0.val + m - x1.val : ℕ) : ZMod h))) := by
          rw [hcast_diffM _ _ (ZMod.val_lt _), hcast_diffM _ _ (ZMod.val_lt _),
            hprojY, hprojX, hprojY, hprojX, map_add, map_add, map_natCast, map_natCast]
          dsimp only [eZ, sy] at hzyx ⊢
          simp only [map_sub] at hzyx ⊢
          linear_combination hzyx
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hYXb : ∀ (y : ZMod (b_mul * h)) (x : ZMod (a * h)),
          (x.val + b_mul * h - y.val) % h = b_sh % h → H.adj (eYs y) (eXs x) := by
        intro y x hm
        rw [heYs_eq, heXs_eq]
        apply hYX_lift (i₀ + 1) y2 x1 (by rw [show i₀ + 1 + 1 = i₀ + 2 by ring]; exact hy2_eq.symm) hx1_eq.symm
        have hzxy : (x.val : ZMod h) - (y.val : ZMod h) = bZ := by
          have h1 : (((x.val + b_mul * h - y.val : ℕ) : ZMod h)) = bZ := by
            rw [← ZMod.natCast_mod _ h, hm, ZMod.natCast_mod]; simp [b_sh]
          rw [congrArg (fun k => x.val + k - y.val) hn_eq,
            hcast_diffN x.val y.val (Nat.lt_of_lt_of_eq (ZMod.val_lt y) hn_eq)] at h1; exact h1
        have hgoal_z : (((((sx + (x.val : ZMod m)).val + n - (sy + (y.val : ZMod n)).val : ℕ) : ZMod h))) =
            ((((x1.val + n - y2.val : ℕ) : ZMod h))) := by
          rw [hcast_diffN _ _ (ZMod.val_lt _), hcast_diffN _ _ (ZMod.val_lt _),
            hprojX, hprojY, hprojX, hprojY, map_add, map_add, map_natCast, map_natCast]
          dsimp only [sy, bZ] at hzxy ⊢
          rw [map_sub, map_natCast]
          rw [map_sub] at hzxy
          linear_combination hzxy
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hYXb1 : ∀ (y : ZMod (b_mul * h)) (x : ZMod (a * h)),
          (x.val + b_mul * h - y.val) % h = b1 % h → H.adj (eYs y) (eXs x) := by
        intro y x hm
        rw [heYs_eq, heXs_eq]
        apply hYX_lift (i₀ + 4) (y0 + 1) x4 (by rw [show i₀ + 4 + 1 = i₀ + 5 by ring]; exact hy5_eq.symm) hx4_eq.symm
        have hb1_z : (b1 : ZMod h) = -1 - (u.val : ZMod h) - bZ - eZ := by
          dsimp only [b1]; rw [ZMod.natCast_mod]
          have hlt := Nat.mod_lt (c + b_sh + e_sh) hh_pos
          have hs : h + h - 1 - (c + b_sh + e_sh) % h + (c + b_sh + e_sh) % h + 1 = h + h := by omega
          have h1 : (((h + h - 1 - (c + b_sh + e_sh) % h : ℕ) : ZMod h)) +
              (((c + b_sh + e_sh) % h : ℕ) : ZMod h) + 1 = 0 := by
            rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [ZMod.natCast_mod] at h1
          have hc_z : (c : ZMod h) = (u.val : ZMod h) := ZMod.natCast_mod u.val h
          push_cast at h1; simp only [b_sh, e_sh, ZMod.natCast_zmod_val, hc_z] at h1
          linear_combination h1
        have hzxy : (x.val : ZMod h) - (y.val : ZMod h) = (b1 : ZMod h) := by
          have h1 : (((x.val + b_mul * h - y.val : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            rw [← ZMod.natCast_mod _ h, hm, ZMod.natCast_mod]
          rw [congrArg (fun k => x.val + k - y.val) hn_eq,
            hcast_diffN x.val y.val (Nat.lt_of_lt_of_eq (ZMod.val_lt y) hn_eq)] at h1; exact h1
        have hgoal_z : (((((sx + (x.val : ZMod m)).val + n - (sy + (y.val : ZMod n)).val : ℕ) : ZMod h))) =
            ((((x4.val + n - (y0 + 1).val : ℕ) : ZMod h))) := by
          rw [hcast_diffN _ _ (ZMod.val_lt _), hcast_diffN _ _ (ZMod.val_lt _),
            hprojX, hprojY, hprojX, hprojY, map_add, map_add, map_add, map_one, map_natCast, map_natCast]
          dsimp only [sx, bZ, eZ] at hb1_z ⊢
          rw [map_sub, map_sub] at hb1_z
          linear_combination hzxy + hb1_z
        simpa [ZMod.val_natCast] using congrArg ZMod.val hgoal_z
      have hh5 : 5 ≤ h := h5_of_cross eXs eYs hXs1 (fun x => (hXsu x).1) hXY0 b_sh hYXb
      have hc_ne0 : c ≠ 0 := by intro h0; rw [h0] at hcop_ch; simp at hcop_ch; omega
      have hXY_all : ∀ r ∈ [0, e_sh], ∀ (x : ZMod (a * h)) (y : ZMod (b_mul * h)),
          (y.val + a * h - x.val) % h = r % h → H.adj (eXs x) (eYs y) := by
        intro r hr x y hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hXY0 x y (by simpa using hm)
        · exact hXYe x y hm
      have hYX_all : ∀ r ∈ [b_sh, b1], ∀ (y : ZMod (b_mul * h)) (x : ZMod (a * h)),
          (x.val + b_mul * h - y.val) % h = r % h → H.adj (eYs y) (eXs x) := by
        intro r hr y x hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hYXb y x hm
        · exact hYXb1 y x hm
      have hcr := two_orbit_no_crossRet (d := 0) (v := 0) hh5 ha_pos hb_pos hg6 f hf_nobypass hnoAW hno1
        eXs eYs heXsW heYsW hXYs_disj hfXs hfYs rfl (fun h => (h rfl).elim) hXs1 hXsu (fun h => (h rfl).elim)
        (xy := [0, e_sh]) (yx := [b_sh, b1]) hXY_all hYX_all
      -- Key identity: `(e_sh + b1) % h = b2`!
      have heb1_eq : (e_sh + b1) % h = b2 := by
        have h1 : ((e_sh + b1 : ℕ) : ZMod h) = (b2 : ZMod h) := by
          have hb1z : (b1 : ZMod h) = -1 - (c : ZMod h) - (b_sh : ZMod h) - (e_sh : ZMod h) := by
            dsimp only [b1]; rw [ZMod.natCast_mod]
            have hlt := Nat.mod_lt (c + b_sh + e_sh) hh_pos
            have hs : h + h - 1 - (c + b_sh + e_sh) % h + (c + b_sh + e_sh) % h + 1 = h + h := by omega
            have ha : (((h + h - 1 - (c + b_sh + e_sh) % h : ℕ) : ZMod h)) + (((c + b_sh + e_sh) % h : ℕ) : ZMod h) + 1 = 0 := by
              rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
            rw [ZMod.natCast_mod] at ha; push_cast at ha; linear_combination ha
          have hb2z : (b2 : ZMod h) = -1 - (c : ZMod h) - (b_sh : ZMod h) := by
            dsimp only [b2]; rw [ZMod.natCast_mod]
            have hlt := Nat.mod_lt (c + b_sh) hh_pos
            have hs : h + h - 1 - (c + b_sh) % h + (c + b_sh) % h + 1 = h + h := by omega
            have ha : (((h + h - 1 - (c + b_sh) % h : ℕ) : ZMod h)) + (((c + b_sh) % h : ℕ) : ZMod h) + 1 = 0 := by
              rw [← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
            rw [ZMod.natCast_mod] at ha; push_cast at ha; linear_combination ha
          push_cast; rw [hb1z, hb2z]; ring
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos : b2 < h)] at hv
        exact hv
      -- Helper: any `d1 < d2` with `disj33` + `nodup` kills Word 2 via `shift_mixed_quot_three_disj`!
      let eb : ℕ := (e_sh + b_sh) % h
      have hkill_sh2 : ∀ (d1 d2 : ℕ),
          (0 ≠ c ∧ 0 ≠ (c + b_sh) % h ∧ c ≠ (c + b_sh) % h ∧ 0 ≠ eb ∧ 0 ≠ (eb + 1) % h ∧ eb ≠ (eb + 1) % h) →
          disj33 h 0 c ((c + b_sh) % h) 0 eb ((eb + 1) % h) d1 = true →
          disj33 h 0 c ((c + b_sh) % h) 0 eb ((eb + 1) % h) d2 = true →
          disj33 h 0 c ((c + b_sh) % h) 0 eb ((eb + 1) % h) (d2 - d1) = true → d1 < d2 → False := by
        intro d1 d2 hndp hd1 hd2 hd12 hlt12
        set x2 := (c + b_sh) % h
        set yB := (c + eb) % h
        set yC := (yB + 1) % h
        have hx2_lt : x2 < h := Nat.mod_lt _ hh_pos
        have heb_lt : eb < h := Nat.mod_lt _ hh_pos
        have hyB_lt : yB < h := Nat.mod_lt _ hh_pos
        have hyC_lt : yC < h := Nat.mod_lt _ hh_pos
        have hy_nd : c ≠ yB ∧ c ≠ yC ∧ yB ≠ yC := by
          have hshift : ∀ p q : ℕ, p < h → q < h → p ≠ q → (c + p) % h ≠ (c + q) % h := by
            intro p q hp hq hpq heq
            have hz : ((c + p : ℕ) : ZMod h) = ((c + q : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (c + p) h, ← ZMod.natCast_mod (c + q) h, heq]
            have hpz : (p : ZMod h) = (q : ZMod h) := by push_cast at hz; exact add_left_cancel hz
            have hv := congrArg ZMod.val hpz
            rw [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at hv; exact hpq hv
          have hyC_eq : yC = (c + (eb + 1) % h) % h := by
            have hz : (yC : ZMod h) = (((c + (eb + 1) % h) % h : ℕ) : ZMod h) := by
              simp only [yC, yB, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]; ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast_of_lt hyC_lt, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos)] at hv
          refine ⟨by simpa [Nat.mod_eq_of_lt hc_lt] using hshift 0 eb hh_pos heb_lt hndp.2.2.2.1,
            by rw [hyC_eq]; simpa [Nat.mod_eq_of_lt hc_lt] using hshift 0 ((eb + 1) % h) hh_pos (Nat.mod_lt _ hh_pos) hndp.2.2.2.2.1,
            by rw [hyC_eq]; exact hshift eb ((eb + 1) % h) heb_lt (Nat.mod_lt _ hh_pos) hndp.2.2.2.2.2⟩
        have hb1_close : (0 + h - yC) % h = b1 := by
          have h1 : (((0 + h - yC : ℕ) : ZMod h)) = (b1 : ZMod h) := by
            have hs : 0 + h - yC + yC = h := by omega
            have ha1 : (((0 + h - yC : ℕ) : ZMod h)) + (yC : ZMod h) = 0 := by
              rw [← Nat.cast_add, hs, ZMod.natCast_self]
            have hyCz : (yC : ZMod h) = (c : ZMod h) + (b_sh : ZMod h) + (e_sh : ZMod h) + 1 := by
              simp only [yC, yB, eb, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]; ring
            have ha2 : (b1 : ZMod h) + (((c + b_sh + e_sh) % h : ℕ) : ZMod h) + 1 = 0 := by
              have hlt := Nat.mod_lt (c + b_sh + e_sh) hh_pos
              have hs2 : h + h - 1 - (c + b_sh + e_sh) % h + (c + b_sh + e_sh) % h + 1 = h + h := by omega
              have hb1_eq : (b1 : ZMod h) = ((h + h - 1 - (c + b_sh + e_sh) % h : ℕ) : ZMod h) := ZMod.natCast_mod _ h
              rw [hb1_eq, ← Nat.cast_add, ← Nat.cast_succ, Nat.succ_eq_add_one, hs2, Nat.cast_add, ZMod.natCast_self, add_zero]
            rw [ZMod.natCast_mod (c + b_sh + e_sh) h] at ha2; rw [hyCz] at ha1; push_cast at ha2; linear_combination ha1 - ha2
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hh_pos : b1 < h)] at hv
          exact hv
        have hbase_cyc : isSixCycleIn (2 * h) (quotAdj h c 0 [0, e_sh] [b_sh, b1])
            [0, c, h + c, x2, h + yB, h + yC] = true := by
          have hnd_all : ([0, c, h + c, x2, h + yB, h + yC] : List ℕ).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hndp.1, by omega, hndp.2.1, by omega, by omega⟩,
              ⟨by omega, hndp.2.2.1, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
          refine isSixCycleIn_mk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hnd_all ?_ ?_ ?_ ?_ ?_ ?_
          · simp [quotAdj, hh_pos, hc_lt, Nat.mod_eq_of_lt hc_lt]
          · simp only [quotAdj, hc_lt, show ¬ (h + c < h) by omega, show h + c - h = c by omega,
              ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.contains_cons, Bool.or_eq_true,
              beq_iff_eq, true_and]
            exact Or.inl (by rw [(by omega : c + h - c = h), Nat.mod_self])
          · simp only [quotAdj, show ¬ (h + c < h) by omega, show h + c - h = c by omega,
              hc_lt, hx2_lt, ↓reduceIte, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
            left
            have h1 : (((x2 + h - c : ℕ) : ZMod h)) = (b_sh : ZMod h) := by
              have hs : x2 + h - c + c = x2 + h := by omega
              have ha : (((x2 + h - c : ℕ) : ZMod h)) + (c : ZMod h) = (x2 : ZMod h) := by
                rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
              have hx2z : (x2 : ZMod h) = (c : ZMod h) + (b_sh : ZMod h) := by simp [x2, ZMod.natCast_mod]
              rw [hx2z] at ha; linear_combination ha
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb_lt] at hv
            exact hv
          · simp only [quotAdj, hx2_lt, show ¬ (h + yB < h) by omega, show h + yB - h = yB by omega,
              hyB_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.contains_cons,
              List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, true_and]
            right
            have h1 : (((yB + h - x2 : ℕ) : ZMod h)) = (e_sh : ZMod h) := by
              have hs : yB + h - x2 + x2 = yB + h := by omega
              have ha : (((yB + h - x2 : ℕ) : ZMod h)) + (x2 : ZMod h) = (yB : ZMod h) := by
                rw [← Nat.cast_add, hs, Nat.cast_add, ZMod.natCast_self, add_zero]
              have hx2z : (x2 : ZMod h) = (c : ZMod h) + (b_sh : ZMod h) := by simp [x2, ZMod.natCast_mod]
              have hyBz : (yB : ZMod h) = (c : ZMod h) + (e_sh : ZMod h) + (b_sh : ZMod h) := by
                simp only [yB, eb, ZMod.natCast_mod, Nat.cast_add]; ring
              rw [hx2z, hyBz] at ha; linear_combination ha
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt he_lt] at hv
            exact hv
          · simp only [quotAdj, show ¬ (h + yB < h) by omega, show ¬ (h + yC < h) by omega,
              show h + yB - h = yB by omega, show h + yC - h = yC by omega, hyB_lt, hyC_lt, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, true_and]
            exact Or.inl rfl
          · simp only [quotAdj, show ¬ (h + yC < h) by omega, show h + yC - h = yC by omega,
              hyC_lt, hh_pos, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false,
              Bool.or_eq_true, beq_iff_eq, hb1_close, or_true]
        have hdj_le : ∀ (s t : ℕ), s ≤ t → disj33 h 0 c x2 0 eb ((eb + 1) % h) (t - s) = true →
            ∀ x ∈ [0, c, h + c, x2, h + yB, h + yC], ∀ y ∈ [0, c, h + c, x2, h + yB, h + yC],
              (if x < h then (x + s) % h else h + (x - h + s) % h) ≠
              (if y < h then (y + t) % h else h + (y - h + t) % h) := by
          intro s t hst hd x hx y hy heq
          obtain ⟨hd_x, hd_y⟩ := (disj33_iff h 0 c x2 0 eb ((eb + 1) % h) (t - s)).mp hd
          have hts_z : (t : ZMod h) = (s : ZMod h) + ((t - s : ℕ) : ZMod h) := by
            have hs : s + (t - s) = t := by omega
            rw [← Nat.cast_add, hs]
          split_ifs at heq with hxh hyh
          · have hx3 : x ∈ [0, c, x2] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hy3 : y ∈ [0, c, x2] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hz : ((x + s : ℕ) : ZMod h) = ((y + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (x + s) h, ← ZMod.natCast_mod (y + t) h, heq]
            have hyv : ((y + (t - s) : ℕ) : ZMod h) = (x : ZMod h) := by
              push_cast at hz ⊢; rw [hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hyv
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hxh] at hval
            exact hd_x y hy3 x hx3 hval
          · have := Nat.mod_lt (x + s) hh_pos; omega
          · have := Nat.mod_lt (y + t) hh_pos; omega
          · have hmod : (x - h + s) % h = (y - h + t) % h := by omega
            have hx3 : ∃ rx ∈ [0, eb, (eb + 1) % h], ((x - h : ℕ) : ZMod h) = (c : ZMod h) + (rx : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by simp⟩
              · exact ⟨eb, by simp, by simp [yB, ZMod.natCast_mod]⟩
              · exact ⟨(eb + 1) % h, by simp, by simp [yC, yB, ZMod.natCast_mod]; ring⟩
            have hy3 : ∃ ry ∈ [0, eb, (eb + 1) % h], ((y - h : ℕ) : ZMod h) = (c : ZMod h) + (ry : ZMod h) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
              · exact ⟨0, by simp, by simp⟩
              · exact ⟨eb, by simp, by simp [yB, ZMod.natCast_mod]⟩
              · exact ⟨(eb + 1) % h, by simp, by simp [yC, yB, ZMod.natCast_mod]; ring⟩
            obtain ⟨rx, hrx, heqx⟩ := hx3
            obtain ⟨ry, hry, heqy⟩ := hy3
            have hz : ((x - h + s : ℕ) : ZMod h) = ((y - h + t : ℕ) : ZMod h) := by
              rw [← ZMod.natCast_mod (x - h + s) h, ← ZMod.natCast_mod (y - h + t) h, hmod]
            have hyv : ((ry + (t - s) : ℕ) : ZMod h) = (rx : ZMod h) := by
              push_cast at hz ⊢; rw [heqx, heqy, hts_z] at hz; linear_combination -hz
            have hval := congrArg ZMod.val hyv
            have hrx_lt : rx < h := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrx
              rcases hrx with rfl | rfl | rfl <;> first | exact hh_pos | exact heb_lt | exact Nat.mod_lt _ hh_pos
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hrx_lt] at hval
            exact hd_y ry hry rx hrx hval
        have h3q := shift_mixed_quot_three_disj hh_pos hbase_cyc hh_pos (Nat.le_add_right _ _)
          (d1 := d1) (d2 := d2) (fun s t hst => by
            rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
            · rw [hs, ht]; exact hdj_le 0 d1 (Nat.zero_le _) (by simpa using hd1)
            · rw [hs, ht]; exact hdj_le 0 d2 (Nat.zero_le _) (by simpa using hd2)
            · rw [hs, ht]; exact hdj_le d1 d2 hlt12.le hd12)
        exact isThreeDisjMixedQuot_false (v := 0) hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun h => (h rfl).elim) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun h => (h rfl).elim) hXY_all hYX_all h3q
      -- Check `crossRetTwo h c b_sh b2 = false` and `crossRetFourInc h c b_sh b1 eb b2 = false`!
      have hb_m : (0 + b_sh) % h = b_sh := by rw [zero_add]; exact Nat.mod_eq_of_lt hb_lt
      have hb1_m : (0 + b1) % h = b1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ hh_pos)
      have heb_m : (e_sh + b_sh) % h = eb := rfl
      have hb2_m : (e_sh + b1) % h = b2 := heb1_eq
      have hcr_two : crossRetTwo h c b_sh b2 = false := by
        have h1_0 := hb_m ▸ hcr.1 0 (by simp) b_sh (by simp)
        have h1_3 := hb2_m ▸ hcr.1 e_sh (by simp) b1 (by simp)
        have h51_0 : crossRet5One h c c b_sh = false := by have := hcr.2.1 0 (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m] at this; exact this
        have h51_3 : crossRet5One h c c b2 = false := by have := hcr.2.1 e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m] at this; exact this
        have h52_00 : crossRet5Pair h c c b_sh b_sh = false := by have := hcr.2.2.1 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m] at this; exact this
        have h52_03 : crossRet5Pair h c c b_sh b2 = false := by have := hcr.2.2.1 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, hb2_m] at this; exact this
        have h52_33 : crossRet5Pair h c c b2 b2 = false := by have := hcr.2.2.1 e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m] at this; exact this
        have h61_0 : crossRet6One h c c b_sh = false := by have := hcr.2.2.2.1 0 (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m] at this; exact this
        have h61_3 : crossRet6One h c c b2 = false := by have := hcr.2.2.2.1 e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m] at this; exact this
        have h62_00 : crossRet6Pair h c c b_sh b_sh = false := by have := hcr.2.2.2.2.1 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m] at this; exact this
        have h62_03 : crossRet6Pair h c c b_sh b2 = false := by have := hcr.2.2.2.2.1 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, hb2_m] at this; exact this
        have h62_33 : crossRet6Pair h c c b2 b2 = false := by have := hcr.2.2.2.2.1 e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m] at this; exact this
        have h3_000 : (3 * b_sh) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp)
          rw [hb_m, show b_sh + b_sh + b_sh = 3 * b_sh by omega] at this; exact this
        have h3_003 : (2 * b_sh + b2) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp)
          rw [hb_m, hb2_m, show b_sh + b_sh + b2 = 2 * b_sh + b2 by omega] at this; exact this
        have h3_033 : (b_sh + 2 * b2) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp)
          rw [hb_m, hb2_m, show b_sh + b2 + b2 = b_sh + 2 * b2 by omega] at this; exact this
        have h3_333 : (3 * b2) % h ≠ 0 := by
          have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp)
          rw [hb2_m, show b2 + b2 + b2 = 3 * b2 by omega] at this; exact this
        simp [crossRetTwo, beq_false_of_ne h1_0, beq_false_of_ne h1_3, h51_0, h51_3,
          h52_00, h52_03, h52_33, h61_0, h61_3, h62_00, h62_03, h62_33,
          beq_false_of_ne h3_000, beq_false_of_ne h3_003, beq_false_of_ne h3_033, beq_false_of_ne h3_333]
      have hcr_four : crossRetFourInc h c b_sh b1 eb b2 = false := by
        have h1_1 := hb1_m ▸ hcr.1 0 (by simp) b1 (by simp)
        have h1_2 := heb_m ▸ hcr.1 e_sh (by simp) b_sh (by simp)
        have h51_1 : crossRet5One h c c b1 = false := by have := hcr.2.1 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m] at this; exact this
        have h51_2 : crossRet5One h c c eb = false := by have := hcr.2.1 e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have h52_11 : crossRet5Pair h c c b1 b1 = false := by have := hcr.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m] at this; exact this
        have h52_22 : crossRet5Pair h c c eb eb = false := by have := hcr.2.2.1 e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have h52_12 : crossRet5Pair h c c b1 eb = false := by have := hcr.2.2.1 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m, heb_m] at this; exact this
        have h52_01 : crossRet5Pair h c c b_sh b1 = false := by have := hcr.2.2.1 0 (by simp) b_sh (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, hb1_m] at this; exact this
        have h52_02 : crossRet5Pair h c c b_sh eb = false := by have := hcr.2.2.1 0 (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, heb_m] at this; exact this
        have h52_31 : crossRet5Pair h c c b2 b1 = false := by have := hcr.2.2.1 e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m, hb1_m] at this; exact this
        have h52_32 : crossRet5Pair h c c b2 eb = false := by have := hcr.2.2.1 e_sh (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m, heb_m] at this; exact this
        have h61_1 : crossRet6One h c c b1 = false := by have := hcr.2.2.2.1 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m] at this; exact this
        have h61_2 : crossRet6One h c c eb = false := by have := hcr.2.2.2.1 e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have h62_11 : crossRet6Pair h c c b1 b1 = false := by have := hcr.2.2.2.2.1 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m] at this; exact this
        have h62_22 : crossRet6Pair h c c eb eb = false := by have := hcr.2.2.2.2.1 e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have h62_12 : crossRet6Pair h c c b1 eb = false := by have := hcr.2.2.2.2.1 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb1_m, heb_m] at this; exact this
        have h62_01 : crossRet6Pair h c c b_sh b1 = false := by have := hcr.2.2.2.2.1 0 (by simp) b_sh (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, hb1_m] at this; exact this
        have h62_02 : crossRet6Pair h c c b_sh eb = false := by have := hcr.2.2.2.2.1 0 (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m, heb_m] at this; exact this
        have h62_31 : crossRet6Pair h c c b2 b1 = false := by have := hcr.2.2.2.2.1 e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m, hb1_m] at this; exact this
        have h62_32 : crossRet6Pair h c c b2 eb = false := by have := hcr.2.2.2.2.1 e_sh (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb2_m, heb_m] at this; exact this
        have h3_111 : (3 * b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); rw [hb1_m, show b1+b1+b1=3*b1 by omega] at this; exact this
        have h3_222 : (3 * eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); rw [heb_m, show eb+eb+eb=3*eb by omega] at this; exact this
        have h3_112 : (2 * b1 + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); rw [hb1_m, heb_m, show b1+b1+eb=2*b1+eb by omega] at this; exact this
        have h3_122 : (b1 + 2 * eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); rw [hb1_m, heb_m, show b1+eb+eb=b1+2*eb by omega] at this; exact this
        have h3_001 : (2 * b_sh + b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp) 0 (by simp) b1 (by simp); rw [hb_m, hb1_m, show b_sh+b_sh+b1=2*b_sh+b1 by omega] at this; exact this
        have h3_002 : (2 * b_sh + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); rw [hb_m, heb_m, show b_sh+b_sh+eb=2*b_sh+eb by omega] at this; exact this
        have h3_331 : (2 * b2 + b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp); rw [hb2_m, hb1_m, show b2+b2+b1=2*b2+b1 by omega] at this; exact this
        have h3_332 : (2 * b2 + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) e_sh (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); rw [hb2_m, heb_m, show b2+b2+eb=2*b2+eb by omega] at this; exact this
        have h3_011 : (b_sh + 2 * b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); rw [hb_m, hb1_m, show b_sh+b1+b1=b_sh+2*b1 by omega] at this; exact this
        have h3_022 : (b_sh + 2 * eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); rw [hb_m, heb_m, show b_sh+eb+eb=b_sh+2*eb by omega] at this; exact this
        have h3_311 : (b2 + 2 * b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp) 0 (by simp) b1 (by simp); rw [hb2_m, hb1_m, show b2+b1+b1=b2+2*b1 by omega] at this; exact this
        have h3_322 : (b2 + 2 * eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp) e_sh (by simp) b_sh (by simp); rw [hb2_m, heb_m, show b2+eb+eb=b2+2*eb by omega] at this; exact this
        have h3_012 : (b_sh + b1 + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); rw [hb_m, hb1_m, heb_m] at this; exact this
        have h3_312 : (b2 + b1 + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); rw [hb2_m, hb1_m, heb_m] at this; exact this
        have h3_031 : (b_sh + b2 + b1) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp) 0 (by simp) b1 (by simp); rw [hb_m, hb2_m, hb1_m] at this; exact this
        have h3_032 : (b_sh + b2 + eb) % h ≠ 0 := by have := hcr.2.2.2.2.2 0 (by simp) b_sh (by simp) e_sh (by simp) b1 (by simp) e_sh (by simp) b_sh (by simp); rw [hb_m, hb2_m, heb_m] at this; exact this
        simp [crossRetFourInc, beq_false_of_ne h1_1, beq_false_of_ne h1_2,
          h51_1, h51_2, h52_11, h52_22, h52_12, h52_01, h52_02, h52_31, h52_32,
          h61_1, h61_2, h62_11, h62_22, h62_12, h62_01, h62_02, h62_31, h62_32,
          beq_false_of_ne h3_111, beq_false_of_ne h3_222, beq_false_of_ne h3_112, beq_false_of_ne h3_122,
          beq_false_of_ne h3_001, beq_false_of_ne h3_002, beq_false_of_ne h3_331, beq_false_of_ne h3_332,
          beq_false_of_ne h3_011, beq_false_of_ne h3_022, beq_false_of_ne h3_311, beq_false_of_ne h3_322,
          beq_false_of_ne h3_012, beq_false_of_ne h3_312, beq_false_of_ne h3_031, beq_false_of_ne h3_032]
      -- Verify nodup of `[0, c, (c + b_sh) % h]` and `[0, eb, (eb + 1) % h]` from `hcr`!
      have hnd2 : 0 ≠ c ∧ 0 ≠ (c + b_sh) % h ∧ c ≠ (c + b_sh) % h ∧ 0 ≠ eb ∧ 0 ≠ (eb + 1) % h ∧ eb ≠ (eb + 1) % h := by
        have h61_0 : crossRet6One h c c b_sh = false := by have := hcr.2.2.2.1 0 (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, hb_m] at this; exact this
        have h61_2 : crossRet6One h c c eb = false := by have := hcr.2.2.2.1 e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have h51_2 : crossRet5One h c c eb = false := by have := hcr.2.1 e_sh (by simp) b_sh (by simp); simp only [beq_self_eq_true, ↓reduceIte, heb_m] at this; exact this
        have hne_cb0 : 0 ≠ (c + b_sh) % h := by
          intro h0
          have hm : (b_sh + c) % h = 0 := by rw [Nat.add_comm]; exact h0.symm
          have ht : crossRet6One h c c b_sh = true := by simp [crossRet6One, hm]
          rw [ht] at h61_0; exact Bool.noConfusion h61_0
        have hne_cbc : c ≠ (c + b_sh) % h := by
          intro heq
          have hb0 : b_sh % h = 0 := by
            have hz : (c : ZMod h) = (c : ZMod h) + (b_sh : ZMod h) := by
              have : (c : ZMod h) = (((c + b_sh) % h : ℕ) : ZMod h) := by congr 1
              rw [ZMod.natCast_mod (c + b_sh) h, Nat.cast_add] at this; exact this
            have hbz : (b_sh : ZMod h) = 0 := by linear_combination -hz
            have hv := congrArg ZMod.val hbz
            rwa [ZMod.val_natCast, ZMod.val_zero] at hv
          have ht : crossRet6One h c c b_sh = true := by simp [crossRet6One, hb0]
          rw [ht] at h61_0; exact Bool.noConfusion h61_0
        have hne_eb0 : 0 ≠ eb := by
          intro h0
          have ht : crossRet6One h c c eb = true := by simp [crossRet6One, ← h0]
          rw [ht] at h61_2; exact Bool.noConfusion h61_2
        have hne_eb10 : 0 ≠ (eb + 1) % h := by
          intro h0
          have hhit : hitRange h 3 (eb % h) = true := by
            have hlt : eb < h := Nat.mod_lt _ hh_pos
            rw [Nat.mod_eq_of_lt hlt]
            have heb_h1 : eb = h - 1 := by
              have h1 : eb + 1 = h := by
                by_contra hne
                have hlt1 : eb + 1 < h := by omega
                rw [Nat.mod_eq_of_lt hlt1] at h0; omega
              omega
            simp [hitRange, heb_h1]; omega
          have ht : crossRet5One h c c eb = true := by simp [crossRet5One, hhit]
          rw [ht] at h51_2; exact Bool.noConfusion h51_2
        have hne_ebeb1 : eb ≠ (eb + 1) % h := fun heq => by
          have hz : (eb : ZMod h) = (eb : ZMod h) + 1 := by
            have : (eb : ZMod h) = (((eb + 1) % h : ℕ) : ZMod h) := by congr 1
            rw [ZMod.natCast_mod (eb + 1) h, Nat.cast_add, Nat.cast_one] at this; exact this
          have h10 : (1 : ZMod h) = 0 := by linear_combination -hz
          have hv := congrArg ZMod.val h10
          rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
        exact ⟨hc_ne0.symm, hne_cb0, hne_cbc, hne_eb0, hne_eb10, hne_ebeb1⟩
      -- Bound `h ≤ 26` via greedy 3-shift bound!
      have hh26 : h ≤ 26 := by
        by_contra hgt
        let PX : Finset (ZMod h) := {0, (c : ZMod h), (c : ZMod h) + (b_sh : ZMod h)}
        let PY : Finset (ZMod h) := {0, (b_sh : ZMod h) + (e_sh : ZMod h), (b_sh : ZMod h) + (e_sh : ZMod h) + 1}
        let D : Finset (ZMod h) := (PX ×ˢ PX).image (fun q => q.1 - q.2) ∪ (PY ×ˢ PY).image (fun q => q.1 - q.2)
        have hD13 : D.card ≤ 13 := (diff_card_le_two_orbit (c : ZMod h) 0 (b_sh : ZMod h) (e_sh : ZMod h)).2.2
        obtain ⟨d1, d2, hd1, hd2, hd12⟩ := exists_three_disj_shifts_of_card_lt D (by omega)
        have hdisj_of_notD : ∀ s : ZMod h, s ∉ D →
            disj33 h 0 c ((c + b_sh) % h) 0 eb ((eb + 1) % h) s.val = true := by
          intro s hs
          have hnotX := translates_disj_of_diff (fun hm => hs (Finset.mem_union_left _ hm))
          have hnotY := translates_disj_of_diff (fun hm => hs (Finset.mem_union_right _ hm))
          have hstepX : ∀ p q : ℕ, (p : ZMod h) ∈ PX → (q : ZMod h) ∈ PX → (p + s.val) % h ≠ q := by
            intro p q hp hq heq; apply hnotX (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + s.val : ℕ) : ZMod h) = (q : ZMod h) := by rw [← ZMod.natCast_mod (p + s.val) h, heq]
            simpa using hz
          have hstepY : ∀ p q : ℕ, (p : ZMod h) ∈ PY → (q : ZMod h) ∈ PY → (p + s.val) % h ≠ q := by
            intro p q hp hq heq; apply hnotY (p : ZMod h) hp (q : ZMod h) hq
            have hz : ((p + s.val : ℕ) : ZMod h) = (q : ZMod h) := by rw [← ZMod.natCast_mod (p + s.val) h, heq]
            simpa using hz
          rw [disj33_iff]
          refine ⟨fun p hp q hq => hstepX p q ?_ ?_, fun p hp q hq => hstepY p q ?_ ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp [PX, ZMod.natCast_mod]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> simp [PY, eb, ZMod.natCast_mod, add_comm]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> simp [PY, eb, ZMod.natCast_mod, add_comm]
        have hne12 : d1.val ≠ d2.val := fun heq => by
          apply hd12; rw [ZMod.val_injective h heq, sub_self]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0), by simp [PX], by simp⟩)
        rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
        · have hv_sub : (d2 - d1).val = d2.val - d1.val := by
            have hz : ((d2.val - d1.val : ℕ) : ZMod h) = d2 - d1 := by
              have hs : d1.val + (d2.val - d1.val) = d2.val := by omega
              have h1 : (d1.val : ZMod h) + ((d2.val - d1.val : ℕ) : ZMod h) = (d2.val : ZMod h) := by rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d2; omega)]
          exact hkill_sh2 d1.val d2.val hnd2 (hdisj_of_notD d1 hd1) (hdisj_of_notD d2 hd2)
            (hv_sub ▸ hdisj_of_notD (d2 - d1) hd12) hlt
        · have hd21 : d1 - d2 ∉ D := fun hm => by
            apply hd12
            rcases Finset.mem_union.mp hm with h1 | h2
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h1
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
            · obtain ⟨⟨x, y⟩, hxy, hsub⟩ := Finset.mem_image.mp h2
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by linear_combination -hsub⟩)
          have hv_sub : (d1 - d2).val = d1.val - d2.val := by
            have hz : ((d1.val - d2.val : ℕ) : ZMod h) = d1 - d2 := by
              have hs : d2.val + (d1.val - d2.val) = d1.val := by omega
              have h1 : (d2.val : ZMod h) + ((d1.val - d2.val : ℕ) : ZMod h) = (d1.val : ZMod h) := by rw [← Nat.cast_add, hs]
              simp only [ZMod.natCast_zmod_val] at h1; linear_combination h1
            rw [← hz, ZMod.val_natCast_of_lt (by have := ZMod.val_lt d1; omega)]
          exact hkill_sh2 d2.val d1.val hnd2 (hdisj_of_notD d2 hd2) (hdisj_of_notD d1 hd1)
            (hv_sub ▸ hdisj_of_notD (d1 - d2) hd21) hgt
      -- Plug `(h, c, b_sh, e_sh)` into `twoOrbit_quot2_cert`!
      have hcert0 := forallNat_eq_true.mp twoOrbit_quot2_cert (h - 5) (by omega)
      have hh_eq : h - 5 + 5 = h := by omega
      rw [hh_eq] at hcert0
      have hcert1 := forallNat_eq_true.mp hcert0 c hc_lt
      have hgcd_ch : gcdFuel 32 c h = 1 := by rw [gcdFuel_eq_gcd 32 c h (by omega), hcop_ch]
      simp only [beq_false_of_ne hc_ne0, hgcd_ch, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hcert1
      have hcert := forallNat_eq_true.mp hcert1 b_sh hb_lt
      dsimp only [b2] at hcr_two
      simp only [hcr_two, Bool.false_eq_true, ↓reduceIte] at hcert
      have hcert_e := forallNat_eq_true.mp hcert e_sh he_lt
      dsimp only [b1, eb, b2] at hcr_four
      simp only [hcr_four, Bool.false_or, Bool.or_eq_true] at hcert_e
      rcases hcert_e with (h3sh | hqwit) | hsurv
      · simp only [fastThreeShifts33, Bool.and_eq_true] at h3sh
        obtain ⟨d1, d2, hlt12, hd1, hd2, hd12⟩ := findD1Up33_sound 1 (h - 1) h3sh.2
        exact hkill_sh2 d1 d2 hnd2 hd1 hd2 hd12 hlt12
      · simp only [hasQWit, List.any_eq_true, Bool.and_eq_true] at hqwit
        obtain ⟨r, _, _, h3q⟩ := hqwit
        exact isThreeDisjMixedQuot_false (v := 0) hh_pos ha_pos hb_pos hA hnoAW hCE.no_four_cycles
          eXs eYs heXsW heYsW hXYs_disj rfl (fun h => (h rfl).elim) hXs1 (fun x => (hXsu x).1)
          hYs1 (fun h => (h rfl).elim) hXY_all hYX_all h3q
      · exact helim_lift_template c b_sh eXs eYs heXsW heYsW hXYs_disj hcovs hfXs hfYs hXs1 hXsu hYs1
          hXY0 hYXb rfl hsurv
  -- Now dispatch `flip = false` (keep `(eX₀, eY₀)`) vs `flip = true` (swap `(eY₀, eX₀)`)!
  let i₀ : ZMod p := (k₀.1 : ZMod p)
  have hshift_in : ∀ (d : Fin 5),
      inX₀ (b (i₀ + (d.1 : ZMod p))) = inX₀ (b (((k₀ + d).1 : ℕ) : ZMod p)) := by
    intro d
    have h1 : i₀ + (d.1 : ZMod p) = ((k₀.1 + d.1 : ℕ) : ZMod p) := by dsimp [i₀]; push_cast; rfl
    rw [h1, hinX₀_mod5 (k₀.1 + d.1)]
    congr 2
  have hmemX_iff : ∀ v ∈ W, inX₀ v = true ↔ ∃ x, eX₀ x = v := fun v _ => by simp [inX₀]
  have hmemY_iff : ∀ v ∈ W, inX₀ v = false ↔ ∃ y, eY₀ y = v := fun v hv => by
    simp only [inX₀, decide_eq_false_iff_not]
    constructor
    · intro hno; exact (hcov₀ v hv).resolve_left hno
    · rintro ⟨y, rfl⟩ ⟨x, hx⟩; exact hXY₀_disj x y hx
  cases flip
  · -- `flip = false`: `w' k = inX₀ (b k)`
    simp only [Bool.xor_false] at hword
    have htoX : ∀ d : Fin 5, inX₀ (b (((k₀ + d).1 : ℕ) : ZMod p)) = true →
        ∃ x, eX₀ x = b (i₀ + (d.1 : ZMod p)) := fun d hd =>
      (hmemX_iff _ (Finset.mem_image_of_mem b (Finset.mem_univ _))).mp (by rw [hshift_in d]; exact hd)
    have htoY : ∀ d : Fin 5, inX₀ (b (((k₀ + d).1 : ℕ) : ZMod p)) = false →
        ∃ y, eY₀ y = b (i₀ + (d.1 : ZMod p)) := fun d hd =>
      (hmemY_iff _ (Finset.mem_image_of_mem b (Finset.mem_univ _))).mp (by rw [hshift_in d]; exact hd)
    rcases hword with ⟨h4, h3, h2, h1, h0⟩ | ⟨h4, h3, h2, h1, h0⟩ | ⟨h4, h3, h2, h1, h0⟩
    · exact helim_norm m₀ n₀ hm₀6 hn₀6 eX₀ eY₀ heX₀W heY₀W hXY₀_disj hcov₀ hfX₀ hfY₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inl ⟨by simpa using htoX 2 h2, by simpa using htoX 1 h1⟩)
    · exact helim_norm m₀ n₀ hm₀6 hn₀6 eX₀ eY₀ heX₀W heY₀W hXY₀_disj hcov₀ hfX₀ hfY₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inr (Or.inl ⟨by simpa using htoX 2 h2, by simpa using htoY 1 h1⟩))
    · exact helim_norm m₀ n₀ hm₀6 hn₀6 eX₀ eY₀ heX₀W heY₀W hXY₀_disj hcov₀ hfX₀ hfY₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inr (Or.inr ⟨by simpa using htoY 2 h2, by simpa using htoX 1 h1⟩))
  · -- `flip = true`: swap `eX₀` and `eY₀`!
    simp only [Bool.xor_true, Bool.not_eq_true', Bool.not_eq_false'] at hword
    have htoX : ∀ d : Fin 5, inX₀ (b (((k₀ + d).1 : ℕ) : ZMod p)) = false →
        ∃ y, eY₀ y = b (i₀ + (d.1 : ZMod p)) := fun d hd =>
      (hmemY_iff _ (Finset.mem_image_of_mem b (Finset.mem_univ _))).mp (by rw [hshift_in d]; exact hd)
    have htoY : ∀ d : Fin 5, inX₀ (b (((k₀ + d).1 : ℕ) : ZMod p)) = true →
        ∃ x, eX₀ x = b (i₀ + (d.1 : ZMod p)) := fun d hd =>
      (hmemX_iff _ (Finset.mem_image_of_mem b (Finset.mem_univ _))).mp (by rw [hshift_in d]; exact hd)
    rcases hword with ⟨h4, h3, h2, h1, h0⟩ | ⟨h4, h3, h2, h1, h0⟩ | ⟨h4, h3, h2, h1, h0⟩
    · exact helim_norm n₀ m₀ hn₀6 hm₀6 eY₀ eX₀ heY₀W heX₀W (fun y x h => hXY₀_disj x y h.symm)
        (fun w hw => (hcov₀ w hw).symm) hfY₀ hfX₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inl ⟨by simpa using htoX 2 h2, by simpa using htoX 1 h1⟩)
    · exact helim_norm n₀ m₀ hn₀6 hm₀6 eY₀ eX₀ heY₀W heX₀W (fun y x h => hXY₀_disj x y h.symm)
        (fun w hw => (hcov₀ w hw).symm) hfY₀ hfX₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inr (Or.inl ⟨by simpa using htoX 2 h2, by simpa using htoY 1 h1⟩))
    · exact helim_norm n₀ m₀ hn₀6 hm₀6 eY₀ eX₀ heY₀W heX₀W (fun y x h => hXY₀_disj x y h.symm)
        (fun w hw => (hcov₀ w hw).symm) hfY₀ hfX₀ i₀
        (by simpa using htoX 4 h4) (by simpa using htoX 3 h3) (by simpa using htoY 0 (by simpa using h0))
        (Or.inr (Or.inr ⟨by simpa using htoY 2 h2, by simpa using htoX 1 h1⟩))

/-! ### 4.4: Headline Theorems (`minCEK4_girth6_rotation_trichotomy` & `minCEK4_girth6_rotation_ring`) -/

/-- **Unconditional Girth-6 Rotation Trichotomy (Exact `A`-Avoiding `C₁₁(1, 2)` Classification):**
Strengthening of `minCEK4_girth6_rotation_trichotomy` exposing that the induced `C₁₁(1, 2)` ring
`u : ZMod 11 ↪ Fin N` in Alternative 3 is disjoint from `A` and receives zero arcs from `A`. -/
theorem minCEK4_girth6_rotation_trichotomy_avoiding {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hg6 : ∀ c : List (Fin N), IsDirCycle H c → 6 ≤ c.length)
    (hacyc : ∀ x : Fin N, AcyclicOn H (outNeighbors H x))
    {A : List (Fin N)} (hA : IsDirCycle H A)
    (hex : ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B) :
    ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
      (∀ y : Fin N, IsInducedDirCycle H (C y) ∧ (C y).length = 6 ∧ ∀ u ∈ C y, H.adj u y) ∧
      (∀ x : Fin N, f x ∈ outNeighbors H x ∧ (∀ w ∈ outNeighbors H x, ¬ H.adj w (f x)) ∧
        ∀ y ∈ outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
      ((∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0) ∨
       (∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧
         (∀ B', IsAdmissibleCycle H 6 A B' → unselectedCount f B ≤ unselectedCount f B') ∧
         ∃ x w : Fin N, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q) ∨
       (∃ u : ZMod 11 ↪ Fin N,
         (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
         (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2) ∧
         (∀ a ∈ A, ∀ i : ZMod 11, ¬ H.adj a (u i)) ∧
         (∀ i : ZMod 11, u i ∉ A))) := by
  obtain ⟨f, C, hC_all, hf_all, hf_disj, _, hC_uniq, hpred_uniq_set, _⟩ :=
    selected_tree_of_girth_saturation (g := 6) (by omega) hCE.oriented hCE.arc_dominated hg6
      hCE.out_regular_seven hacyc
  have hf_adj : ∀ x : Fin N, H.adj x (f x) := fun x => mem_outNeighbors_iff.mp (hf_all x).1
  have hf_sel : ∀ x y : Fin N, H.adj x y → (x ∈ C y ↔ y ≠ f x) := fun x y hxy =>
    (hf_all x).2.2.2 y (mem_outNeighbors_iff.mpr hxy)
  have hf_nobypass : ∀ x w : Fin N, H.adj x w → ¬ H.adj w (f x) := fun x w hxw hwf =>
    Finset.disjoint_left.mp (hf_disj x) (mem_outNeighbors_iff.mpr hxw) (mem_inNeighbors_iff.mpr hwf)
  have hpred_uniq : ∀ x y : Fin N, H.adj x y → y ≠ f x →
      ∀ p₁ p₂ : Fin N, H.adj p₁ x → H.adj p₁ y → H.adj p₂ x → H.adj p₂ y → p₁ = p₂ := by
    intro x y hxy hne p₁ p₂ h1x h1y h2x h2y
    obtain ⟨p₀, _, hset⟩ := hpred_uniq_set x y hxy hne
    have hp1 : p₁ ∈ ({p₀} : Finset (Fin N)) := hset ▸ Finset.mem_inter.mpr
      ⟨mem_inNeighbors_iff.mpr h1x, mem_inNeighbors_iff.mpr h1y⟩
    have hp2 : p₂ ∈ ({p₀} : Finset (Fin N)) := hset ▸ Finset.mem_inter.mpr
      ⟨mem_inNeighbors_iff.mpr h2x, mem_inNeighbors_iff.mpr h2y⟩
    exact (Finset.mem_singleton.mp hp1).trans (Finset.mem_singleton.mp hp2).symm
  refine ⟨f, C, hC_all, fun x => ⟨(hf_all x).1, (hf_all x).2.1, (hf_all x).2.2.2⟩, ?_⟩
  by_cases h1 : ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0
  · exact Or.inl h1
  by_cases h2 : ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧
      (∀ B', IsAdmissibleCycle H 6 A B' → unselectedCount f B ≤ unselectedCount f B') ∧
      ∃ x w : Fin N, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q
  · exact Or.inr (Or.inl h2)
  right; right
  have hrot := minimum_unselected_rotation (g := 6) (by omega) hCE.oriented hCE.arc_dominated hg6
    C (fun y => (hC_all y).1) (fun y => (hC_all y).2.2) f hf_adj hf_sel hf_nobypass
    (fun h4 => hCE.no_four_cycles ((hasKDisjointDirCycles_iff_hasDisjointDirCycles H 4).mpr h4))
    hA hex
  rcases hrot with h1' | h2' | ⟨_, p, hp, b, hb_step, hb_f, _, hb_noA⟩
  · exact (h1 h1').elim
  · exact (h2 h2').elim
  · have : NeZero p := ⟨by omega⟩
    let W : Finset (Fin N) := Finset.univ.image b
    have hW_ne : W.Nonempty := ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0)⟩
    have hfW : ∀ w ∈ W, f w ∈ W := fun w hw => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hb_f i]; exact Finset.mem_image_of_mem b (Finset.mem_univ _)
    have hf_surj : Function.Surjective (fun w : {v : Fin N // v ∈ W} => (⟨f w.1, hfW w.1 w.2⟩ : {v : Fin N // v ∈ W})) := by
      rintro ⟨w, hw⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨⟨b (i - (5 : ZMod p)), Finset.mem_image_of_mem b (Finset.mem_univ _)⟩, Subtype.ext ?_⟩
      simp [hb_f, sub_add_cancel]
    have hf_inj_sub := Finite.injective_iff_surjective.mpr hf_surj
    have hf_inj : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x = y := fun x hx y hy hxy =>
      congrArg Subtype.val (hf_inj_sub (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
    have hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ H.adj a w := fun a ha w hw => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact (hb_noA i a ha).1
    rcases f_orbit_one_or_two hg6 hA hW_ne hnoAW hCE.no_four_cycles hfW hf_adj hf_inj with
        ⟨n, hn6, e, hfe⟩ | ⟨m₀, n₀, hm₀6, hn₀6, eX₀, eY₀, heX₀W, heY₀W, hXY₀_disj, hcov₀, hfX₀, hfY₀⟩
    · exact one_orbit_classify hCE hg6 f C (fun y => (hC_all y).1) (fun y => (hC_all y).2.1)
        hC_uniq hf_adj hf_nobypass hpred_uniq hA h1 hp b hb_step (by simpa using hb_f) hnoAW hn6 e hfe
    · exact False.elim (two_orbit_elim hCE hg6 f C (fun y => (hC_all y).1) (fun y => (hC_all y).2.1)
        hC_uniq hf_adj hf_nobypass hA h1 hp b hb_step (by simpa using hb_f) hnoAW hm₀6 hn₀6
        eX₀ eY₀ heX₀W heY₀W hXY₀_disj hcov₀ hfX₀ hfY₀)

/-- **Unconditional Girth-6 Rotation Trichotomy (Exact `C₁₁(1, 2)` Classification):**
In any `MinCEK4 N H` of directed girth at least `6` with acyclic open out-neighborhoods `O_H(x)`,
and for any directed cycle `A` having an admissible `6`-cycle `B` receiving zero arcs from `A`,
there exist unique omitted exits `f : Fin N → Fin N` and induced in-cycles `C : Fin N → List (Fin N)`
from `selected_tree_of_girth_saturation` such that at least one of the following holds:
1. Some admissible `6`-cycle `B` uses zero unselected edges (`unselectedCount f B = 0`);
2. Some minimizing admissible `6`-cycle `B` has an unselected step `x → w = f x` with a length-2
   path `A → C w → w`;
3. `H` contains an induced embedding `u : ZMod 11 ↪ Fin N` of `C₁₁(1, 2)` on which `f (u i) = u (i + 1)`
   and `H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2`. -/
theorem minCEK4_girth6_rotation_trichotomy {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hg6 : ∀ c : List (Fin N), IsDirCycle H c → 6 ≤ c.length)
    (hacyc : ∀ x : Fin N, AcyclicOn H (outNeighbors H x))
    {A : List (Fin N)} (hA : IsDirCycle H A)
    (hex : ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B) :
    ∃ (f : Fin N → Fin N) (C : Fin N → List (Fin N)),
      (∀ y : Fin N, IsInducedDirCycle H (C y) ∧ (C y).length = 6 ∧ ∀ u ∈ C y, H.adj u y) ∧
      (∀ x : Fin N, f x ∈ outNeighbors H x ∧ (∀ w ∈ outNeighbors H x, ¬ H.adj w (f x)) ∧
        ∀ y ∈ outNeighbors H x, x ∈ C y ↔ y ≠ f x) ∧
      ((∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0) ∨
       (∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧
         (∀ B', IsAdmissibleCycle H 6 A B' → unselectedCount f B ≤ unselectedCount f B') ∧
         ∃ x w : Fin N, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q) ∨
       (∃ u : ZMod 11 ↪ Fin N,
         (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
         (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2))) := by
  obtain ⟨f, C, hC, hf, htri⟩ := minCEK4_girth6_rotation_trichotomy_avoiding hCE hg6 hacyc hA hex
  refine ⟨f, C, hC, hf, ?_⟩
  rcases htri with h1 | h2 | ⟨u, hfu, hadj, _, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨u, hfu, hadj⟩)

/-- **Exact All-`N` Girth-6 Perpetual Rotation Classification (`C₁₁(1, 2)`):**
Under `MinCEK4 N H`, directed girth `≥ 6`, and acyclic open out-neighborhoods `O_H(x)`, for the
unique omitted-exit map `f` (the unique source of each `O_H(x)`) and in-cycles `C y ⊆ I_H(y)`, if
an admissible `6`-cycle exists for `A` and both Alternative 1 (`m = 0`) and Alternative 2
(length-2 path `A → C w → w`) fail, then `H` contains an induced copy `u : ZMod 11 ↪ Fin N` of
`C₁₁(1, 2)` satisfying `f (u i) = u (i + 1)` and `H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2`. -/
theorem minCEK4_girth6_rotation_ring {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hg6 : ∀ c : List (Fin N), IsDirCycle H c → 6 ≤ c.length)
    (hacyc : ∀ x : Fin N, AcyclicOn H (outNeighbors H x))
    {A : List (Fin N)} (hA : IsDirCycle H A)
    (hex : ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B)
    (f : Fin N → Fin N) (C : Fin N → List (Fin N))
    (hf_src : ∀ x : Fin N, f x ∈ outNeighbors H x ∧ ∀ w ∈ outNeighbors H x, ¬ H.adj w (f x))
    (hC_cyc : ∀ y : Fin N, IsDirCycle H (C y) ∧ ∀ u ∈ C y, H.adj u y)
    (hno1 : ¬ ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧ unselectedCount f B = 0)
    (hno2 : ¬ ∃ B : List (Fin N), IsAdmissibleCycle H 6 A B ∧
      (∀ B', IsAdmissibleCycle H 6 A B' → unselectedCount f B ≤ unselectedCount f B') ∧
      ∃ x w : Fin N, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, H.adj a q) :
    ∃ u : ZMod 11 ↪ Fin N,
      (∀ i : ZMod 11, f (u i) = u (i + 1)) ∧
      (∀ i j : ZMod 11, H.adj (u i) (u j) ↔ j = i + 1 ∨ j = i + 2) := by
  obtain ⟨f₀, C₀, hC₀_all, hf₀_all, _, _, hC₀_uniq, _, _⟩ :=
    selected_tree_of_girth_saturation (g := 6) (by omega) hCE.oriented hCE.arc_dominated hg6
      hCE.out_regular_seven hacyc
  -- By uniqueness of source in `O_H(x)` and uniqueness of in-cycle in `I_H(y)`, `f = f₀` and `(C y).toFinset = (C₀ y).toFinset`!
  have hf_eq : f = f₀ := funext fun x => (hf₀_all x).2.2.1 (f x) (hf_src x).1 (hf_src x).2
  have hC_eq : ∀ y : Fin N, (C y).toFinset = (C₀ y).toFinset := fun y =>
    hC₀_uniq y (C y) (hC_cyc y).1 (hC_cyc y).2
  obtain ⟨f₁, C₁, hC₁_all, hf₁_all, htri⟩ := minCEK4_girth6_rotation_trichotomy hCE hg6 hacyc hA hex
  have hf1_eq : f₁ = f₀ := funext fun x => (hf₀_all x).2.2.1 (f₁ x) (hf₁_all x).1 (hf₁_all x).2.1
  have hC1_eq : ∀ y : Fin N, (C₁ y).toFinset = (C₀ y).toFinset := fun y =>
    hC₀_uniq y (C₁ y) (hC₁_all y).1.1 (hC₁_all y).2.2
  have hf_1 : f₁ = f := hf1_eq.trans hf_eq.symm
  have hC_mem : ∀ y q, q ∈ C₁ y ↔ q ∈ C y := fun y q => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, hC1_eq y, hC_eq y]
  rcases htri with h1 | h2 | ⟨u, hfu, hadj⟩
  · rw [hf_1] at h1; exact (hno1 h1).elim
  · exfalso; apply hno2
    obtain ⟨B, hB, hmin, x, w, hxw, hwf, a, ha, q, hq, haq⟩ := h2
    rw [hf_1] at hmin hwf
    exact ⟨B, hB, hmin, x, w, hxw, hwf, a, ha, q, (hC_mem w q).mp hq, haq⟩
  · rw [hf_1] at hfu; exact ⟨u, hfu, hadj⟩

end MainRotationClassification

end DATG.Targets.BT.K4Rotation
